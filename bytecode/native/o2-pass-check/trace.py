"""Capture pinned Vyper's O2 pass boundaries without changing the compiler walk."""
from __future__ import annotations

import argparse
import gzip
import os
import signal
import sys
from collections import Counter
from collections.abc import Callable
from concurrent.futures import ProcessPoolExecutor
from contextlib import ExitStack
from dataclasses import dataclass
from functools import partial
from itertools import chain
from pathlib import Path
from types import FrameType
from unittest.mock import patch

import vyper.venom as venom
from vyper import codegen_venom
from vyper.compiler.settings import OptimizationLevel, VenomOptimizationFlags
from vyper.venom.analysis import IRAnalysesCache
from vyper.venom.analysis.fcg import FCGGlobalAnalysis
from vyper.venom.basicblock import IRInstruction, IRLabel, IRLiteral, IROperand, IRVariable
from vyper.venom.context import IRContext
from vyper.venom.function import IRFunction
from vyper.venom.memory_location import Allocation
from vyper.venom.passes import (
    DretDesugarPass,
    FunctionInlinerPass,
    MakeSSA,
    InternalReturnCopyForwardingPass,
    ReadonlyInvokeArgCopyForwardingPass,
    SimplifyCFGPass,
)
from vyper.venom.passes.base_pass import IRPass

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tools"))
from native_export_parity import Contract, collect, compile_contract
from venom_make_ssa import MakeSSACheck
from vyper_oracle_installation import require_patched_vyper

__all__ = ["main"]

RUN_PASSES = venom._run_passes
RUN_GLOBAL = venom._run_global_passes
RUN_WALK = venom._run_fn_passes
INLINER = FunctionInlinerPass.run_pass
PREFIX = (
    ("g1", SimplifyCFGPass),
    ("g2", InternalReturnCopyForwardingPass),
    ("g3", ReadonlyInvokeArgCopyForwardingPass),
    ("g4", DretDesugarPass),
)


class ExcludedCreate(Exception):
    pass


def _field(value: bool | int | None) -> str:
    return "-" if value is None else str(int(value))


def _operand(operand: IROperand) -> str:
    match operand:
        case IRVariable():
            return "v" + operand.value.removeprefix("%")
        case IRLabel():
            return "l" + operand.value
        case IRLiteral():
            return "n" + str(operand.value % (1 << 256))
    raise TypeError(operand)


def _row(*fields: str) -> str:
    if any("\t" in field or "\n" in field for field in fields):
        raise ValueError(f"invalid TSV field in {fields!r}")
    return "\t".join(fields) + "\n"


def _function(func: IRFunction) -> str:
    fmp = func._fmp_signature
    rows = [_row(
        "F", func.name.value, _field(func.noinline), _field(func._has_memory_return_buffer_param),
        _field(func._return_value_count), _field(fmp.has_fmp_param if fmp else None),
        _field(fmp.publishes if fmp else None),
    )]
    memory = func.ctx.mem_allocator
    rows.append(_row("M", _field(memory.fn_eom.get(func))))
    if memory.global_allocation:
        for index, inst in enumerate(chain.from_iterable(
            block.instructions for block in func.get_basic_blocks()
        )):
            if inst.opcode != "alloca":
                continue
            allocation = Allocation(inst)
            position = memory.allocated.get(allocation)
            if (position, allocation.alloca_size) in memory.global_allocation:
                rows.append(_row("A", str(index), str(position)))
    for block in func.get_basic_blocks():
        rows.append(_row("B", block.label.value))
        if block in memory.bb_eom:
            rows.append(_row("Q", str(memory.bb_eom[block])))
        for inst in block.instructions:
            outputs = [value.value.removeprefix("%") for value in inst.get_outputs()]
            rows.append(_row("I", inst.opcode, str(len(outputs)), *outputs,
                             *map(_operand, inst.operands)))
    return "".join(rows)


def _context(ctx: IRContext) -> str:
    entry = ctx.entry_function
    rows = [_row("X", entry.name.value if entry else "-")]
    rows.extend(_row("R", str(start), str(size))
                for start, size in sorted(ctx.mem_allocator.global_allocation))
    for section in ctx.data_segment:
        rows.append(_row("D", section.label.value))
        for item in section.data_items:
            if isinstance(item.data, IRLabel):
                rows.append(_row("J", item.data.value))
            else:
                rows.append(_row("H", item.data.hex()))
    return "".join(rows) + "".join(map(_function, ctx.get_functions()))


@dataclass
class Capture:
    status: str
    unit: str
    position: str
    inputs: str
    outputs: str
    phi_hits: Counter[int]
    test: str


class _Trace:
    def __init__(self, fixture: str) -> None:
        self.fixture = fixture
        self.unit = "compiler"
        self.position = "frontend"
        self.inputs: list[str] = []
        self.outputs: list[str] = []
        self.prune_input = ""
        self.ssa = MakeSSACheck()

    def record(self, name: str, function: str, before: str, after: str) -> None:
        key = _row("C", self.fixture, self.unit, self.position, name, function)
        self.inputs.append(key + before)
        self.outputs.append(key + after)

    def local(
        self, position: str, pass_type: type[IRPass],
    ) -> Callable[[IRPass], None]:
        original = pass_type.run_pass

        def observe(instance: IRPass) -> None:
            self.position = position
            func = instance.function
            before = _function(func)
            original(instance)
            self.record(pass_type.__name__, func.name.value, before, _function(func))

        return observe

    def globals(
        self, ctx: IRContext, flags: VenomOptimizationFlags,
        analyses: dict[IRFunction, IRAnalysesCache],
    ) -> None:
        if any(inst.opcode in {"create", "create2"} for block in ctx.get_basic_blocks()
               for inst in block.instructions):
            raise ExcludedCreate
        self.position = "g0"
        initial = _context(ctx)
        self.record("Input", "*", initial, initial)
        with ExitStack() as stack:
            for position, pass_type in PREFIX:
                stack.enter_context(
                    patch.object(pass_type, "run_pass", self.local(position, pass_type))
                )

            def inline(instance: FunctionInlinerPass) -> None:
                self.position = "g5"
                before = _context(instance.ctx)
                INLINER(instance)
                self.record(type(instance).__name__, "*", before, _context(instance.ctx))

            stack.enter_context(patch.object(FunctionInlinerPass, "run_pass", inline))
            RUN_GLOBAL(ctx, flags, analyses)
        self.prune_input = _context(ctx)
        self.position = "g6"

    def walk(
        self, ctx: IRContext, fcg: FCGGlobalAnalysis, entry: IRFunction,
        pipeline: list[venom.PassRunConfig], analyses: dict[IRFunction, IRAnalysesCache],
    ) -> None:
        if len(pipeline) != 60:
            raise ValueError(f"expected the 60-position O2 walk, got {len(pipeline)}")
        self.record("PruneUnreachable", "*", self.prune_input, _context(ctx))
        RUN_WALK(ctx, fcg, entry, pipeline, analyses)
        self.position = "post-walk"

    def steps(
        self, func: IRFunction, pipeline: list[venom.PassRunConfig], cache: IRAnalysesCache,
    ) -> None:
        for position, config in enumerate(pipeline, 1):
            self.position = str(position)
            before = _function(func)
            if config[0] is MakeSSA:
                with self.ssa.observe(position):
                    RUN_PASSES(func, [config], cache)
            else:
                RUN_PASSES(func, [config], cache)
            self.record(config[0].__name__, func.name.value, before, _function(func))

    def compile(self, contract: Contract) -> None:
        runtime = codegen_venom.generate_venom_runtime
        deploy = codegen_venom.generate_venom_deploy

        def generate_runtime(*args, **kwargs) -> IRContext:
            self.unit, self.position = "runtime", "codegen"
            return runtime(*args, **kwargs)

        def generate_deploy(*args, **kwargs) -> IRContext:
            self.unit, self.position = "deploy", "codegen"
            return deploy(*args, **kwargs)

        with (
            patch.object(venom, "_run_global_passes", self.globals),
            patch.object(venom, "_run_fn_passes", self.walk),
            patch.object(venom, "_run_passes", self.steps),
            patch.object(codegen_venom, "generate_venom_runtime", generate_runtime),
            patch.object(codegen_venom, "generate_venom_deploy", generate_deploy),
        ):
            compile_contract(contract, optimization=OptimizationLevel.O2)


def _timeout(_signum: int, _frame: FrameType | None) -> None:
    raise TimeoutError("pin compile exceeded its deadline")


def _capture(contract: Contract, *, timeout: int) -> Capture:
    trace = _Trace(contract.id)
    signal.signal(signal.SIGALRM, _timeout)
    signal.alarm(timeout)
    try:
        trace.compile(contract)
        if not trace.inputs:
            raise ValueError("pin emitted no O2 trace")
    except ExcludedCreate:
        return Capture("excluded create/create2", trace.unit, trace.position, "", "", Counter(), contract.test)
    except Exception as error:
        reason = " ".join(str(error).splitlines()[:1])
        return Capture(f"{type(error).__name__}: {reason}", trace.unit, trace.position,
                       "", "", Counter(), contract.test)
    finally:
        signal.alarm(0)
    hits = Counter({position: counts.removed + counts.kept_phi_with_self_removed
                    for position, counts in trace.ssa.counts.items()
                    if counts.removed or counts.kept_phi_with_self_removed})
    return Capture("compiled", "", "", "".join(trace.inputs), "".join(trace.outputs), hits, contract.test)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--exports", type=Path)
    parser.add_argument("--source", action="append", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--timeout", type=int, default=120)
    args = parser.parse_args()
    require_patched_vyper()
    if os.environ.get("PYTHONHASHSEED") != "0":
        parser.error("run with PYTHONHASHSEED=0")
    if args.exports and args.source:
        parser.error("--exports and --source are mutually exclusive")
    if args.exports:
        contracts, skipped = collect(args.exports)
        print(f"Selected {len(contracts)} contracts, skipped deployment counts: {skipped}", flush=True)
    else:
        native = ROOT / "bytecode/python-o1-no-asm-opt-sources"
        sources = args.source or sorted(native.glob("*.vy"))
        contracts = [Contract(source.stem, str(source), source.read_text()) for source in sources]
    args.out.mkdir(parents=True)
    with (
        ProcessPoolExecutor(max_workers=args.jobs) as pool,
        gzip.open(args.out / "inputs.tsv.gz", "wt", compresslevel=1) as inputs,
        gzip.open(args.out / "python.tsv.gz", "wt", compresslevel=1) as expected,
        (args.out / "fixtures.tsv").open("w") as status,
        (args.out / "makessa-hits.tsv").open("w") as hits,
    ):
        status.write(_row("fixture", "status", "unit", "position", "test"))
        hits.write(_row("fixture", "position", "phi cleanup hits"))
        for contract, result in zip(
            contracts, pool.map(partial(_capture, timeout=args.timeout), contracts), strict=True,
        ):
            inputs.write(result.inputs)
            expected.write(result.outputs)
            status.write(_row(contract.id, result.status, result.unit, result.position, result.test))
            for position, count in result.phi_hits.items():
                hits.write(_row(contract.id, str(position), str(count)))


if __name__ == "__main__":
    main()
