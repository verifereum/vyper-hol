"""Capture pinned Vyper's O2 pass boundaries without changing the compiler walk."""
from __future__ import annotations

import argparse
import gzip
import io
import sys
from contextlib import ExitStack
from copy import deepcopy
from dataclasses import dataclass
from pathlib import Path, PurePath
from typing import TextIO
from unittest.mock import patch

import vyper
import vyper.venom as venom
from vyper import codegen_venom
from vyper.compiler.input_bundle import JSONInputBundle
from vyper.compiler.settings import OptimizationLevel, Settings
from vyper.exceptions import CompilerPanic, VyperException
from vyper.semantics.analysis import imports
from vyper.venom.analysis import IRAnalysesCache, LivenessAnalysis
from vyper.venom.analysis.variable_range.analysis import VariableRangeAnalysis
from vyper.venom.analysis.variable_range.value_range import ValueRange
from vyper.venom.basicblock import IRInstruction, IRLabel, IRLiteral, IROperand, IRVariable
from vyper.venom.context import IRContext
from vyper.venom.function import IRFunction
from vyper.venom.memory_location import Allocation
from vyper.venom.passes import (
    FunctionInlinerPass,
    InternalReturnCopyForwardingPass,
    ReadonlyInvokeArgCopyForwardingPass,
)
from vyper.venom.passes.base_pass import IRPass

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tools"))
from native_export_parity import Contract, collect

from passes import NOT_SERVED, OWNERS

__all__ = ["Trace"]

RUN_PASSES = venom._run_passes
RUN_GLOBAL_PASSES = venom._run_global_passes
INLINER = FunctionInlinerPass.run_pass
FULL_SETTINGS = Settings(
    optimize=OptimizationLevel.O2, evm_version="prague", experimental_codegen=True,
    enable_decimals=True,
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
    for block in func.get_basic_blocks():
        rows.append(_row("B", block.label.value))
        for inst in block.instructions:
            outputs = [value.value.removeprefix("%") for value in inst.get_outputs()]
            pin = (func.ctx.mem_allocator.allocated.get(Allocation(inst))
                   if inst.opcode == "alloca" and func.ctx is not None else None)
            rows.append(_row("I", inst.opcode, str(len(outputs)), _field(pin), *outputs,
                             *map(_operand, inst.operands)))
    return "".join(rows)


def _context(funcs: list[IRFunction], entry: IRFunction | None) -> str:
    return _row("X", entry.name.value if entry else "-") + "".join(map(_function, funcs))


def _layout_metadata(ctx: IRContext, funcs: list[IRFunction]) -> str:
    allocator = ctx.mem_allocator
    instructions = [inst for fn in funcs for bb in fn.get_basic_blocks() for inst in bb.instructions]
    ids = {inst: index for index, inst in enumerate(instructions)}
    foreign_ids = {alloc.inst: len(ids) + index for index, alloc in enumerate(allocator.allocated)
                   if alloc.inst not in ids}
    ids.update(foreign_ids)
    rows = [_row("J", str(pos), str(size)) for pos, size in sorted(allocator.global_allocation)]
    for fn in funcs:
        if fn in allocator.fn_eom:
            name = fn.name.value
            rows.append(_row("U", name, str(allocator.fn_eom[fn])))
            rows.extend(_row("M", name, str(ids[alloc.inst]),
                             str(allocator.allocated[alloc]), str(alloc.alloca_size))
                        for alloc in allocator.mems_used[fn])
    return "".join(rows)


def _without_ranges(
    analysis: VariableRangeAnalysis, operand: IROperand, inst: IRInstruction,
) -> ValueRange:
    if isinstance(operand, IRVariable):
        return ValueRange.top()
    return _GET_RANGE(analysis, operand, inst)


_GET_RANGE = VariableRangeAnalysis.get_range


@dataclass
class Trace:
    fixture: str
    inputs: TextIO
    expected: TextIO
    alternative: TextIO
    unit: str = "runtime"

    def _write(self, name: str, position: str, target: str, before: str,
               after: str, alternative: str | None = None) -> None:
        key = _row("C", self.fixture, self.unit, position, name, target)
        self.inputs.write(key + before)
        self.expected.write(key + after)
        self.alternative.write(key + (alternative if alternative is not None else ""))

    def walk(
        self, func: IRFunction, pipeline: list[venom.PassRunConfig], cache: IRAnalysesCache,
    ) -> None:
        for position, config in enumerate(pipeline, 1):
            if config[0].__name__ in OWNERS or config[0].__name__ in NOT_SERVED:
                self.observe(func, config, cache, str(position))
            else:
                RUN_PASSES(func, [config], cache)

    def observe(
        self, func: IRFunction, config: venom.PassRunConfig, cache: IRAnalysesCache, position: str,
    ) -> None:
        name = config[0].__name__
        before = _context([func], func)
        live = ""
        if name == "ConcretizeMemLocPass":
            funcs = list(func.ctx.get_functions())
            before = _context(funcs, func.ctx.entry_function) + _layout_metadata(func.ctx, funcs)
        if name == "BranchOptimizationPass":
            liveness = cache.request_analysis(LivenessAnalysis)
            live = "".join(_row("L", block.label.value,
                               str(len(liveness.live_vars_at(block.instructions[0]))))
                           for block in func.get_basic_blocks())

        alt = None
        if name == "AlgebraicOptimizationPass":
            copy = deepcopy(func, {id(func.ctx): func.ctx})
            with patch.object(VariableRangeAnalysis, "get_range", _without_ranges):
                RUN_PASSES(copy, [config], IRAnalysesCache(copy))
            alt = _context([copy], copy)
        elif name == "AssertCombinerPass":
            tags = {inst.error_msg for block in func.get_basic_blocks()
                    for inst in block.instructions if inst.opcode == "assert"}
            if len(tags) > 1:
                copy = deepcopy(func, {id(func.ctx): func.ctx})
                for block in copy.get_basic_blocks():
                    for inst in block.instructions:
                        if inst.opcode == "assert":
                            inst.error_msg = None
                RUN_PASSES(copy, [config], IRAnalysesCache(copy))
                alt = _context([copy], copy)

        RUN_PASSES(func, [config], cache)
        after = _context([func], func)
        end = before.index("\n") + 1
        self._write(name, position, func.name.value, before[:end] + live + before[end:], after, alt)
        if live:
            self._write("BranchOptimizationHOL", position, func.name.value, before, after)

    def inline(self, instance: FunctionInlinerPass) -> None:
        ctx = instance.ctx
        before = _context(list(ctx.get_functions()), ctx.entry_function)
        INLINER(instance)
        self._write("FunctionInlinerPass", "G", "*", before,
                    _context(list(ctx.get_functions()), ctx.entry_function))

    def _global_copy_method(self, pass_type: type[IRPass]):
        original = pass_type.run_pass

        def observe(instance: IRPass) -> None:
            func = instance.function
            before = _context([func], func)
            original(instance)
            self._write(pass_type.__name__, "G", func.name.value, before, _context([func], func))

        return observe

    def compile(self, contract: Contract) -> None:
        def runtime(*args, **kwargs) -> IRContext:
            self.unit = "runtime"
            return generate_runtime(*args, **kwargs)

        def deploy(*args, **kwargs) -> IRContext:
            self.unit = "deploy"
            return generate_deploy(*args, **kwargs)

        def global_passes(ctx: IRContext, *args, **kwargs) -> None:
            if any(inst.opcode in {"create", "create2"} for block in ctx.get_basic_blocks()
                   for inst in block.instructions):
                raise ExcludedCreate()
            with ExitStack() as patches:
                for pass_type in (InternalReturnCopyForwardingPass, ReadonlyInvokeArgCopyForwardingPass):
                    patches.enter_context(
                        patch.object(pass_type, "run_pass", self._global_copy_method(pass_type))
                    )
                RUN_GLOBAL_PASSES(ctx, *args, **kwargs)

        def inline(instance: FunctionInlinerPass) -> None:
            self.inline(instance)

        generate_runtime = codegen_venom.generate_venom_runtime
        generate_deploy = codegen_venom.generate_venom_deploy
        bundle = JSONInputBundle(
            {PurePath(path): {"content": source} for path, source in contract.imports.items()},
            [PurePath(".")],
        )
        imports._builtins_cache.clear()
        with (
            patch.object(venom, "_run_passes", self.walk),
            patch.object(venom, "_run_global_passes", global_passes),
            patch.object(codegen_venom, "generate_venom_runtime", runtime),
            patch.object(codegen_venom, "generate_venom_deploy", deploy),
            patch.object(FunctionInlinerPass, "run_pass", inline),
        ):
            vyper.compile_code(
                contract.source, contract_path=Path(f"{contract.id}.vy"), settings=FULL_SETTINGS,
                input_bundle=bundle, output_formats=("bytecode_runtime", "bytecode"),
                no_bytecode_metadata=True,
            )


def _run(contract: Contract, outputs: tuple[TextIO, TextIO, TextIO]) -> str:
    with io.StringIO() as inputs, io.StringIO() as expected, io.StringIO() as alternative:
        trace = Trace(contract.id, inputs, expected, alternative)
        try:
            trace.compile(contract)
        except ExcludedCreate:
            return "excluded create/create2"
        except (VyperException, CompilerPanic) as error:
            return f"{type(error).__name__} {str(error).splitlines()[0]}"
        for target, buffered in zip(outputs, (inputs, expected, alternative), strict=True):
            target.write(buffered.getvalue())
    return "compiled"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    corpus = parser.add_mutually_exclusive_group()
    corpus.add_argument("--exports", type=Path)
    corpus.add_argument("--source", type=Path)
    args = parser.parse_args()
    if args.exports:
        contracts, _ = collect(args.exports)
    else:
        native = ROOT / "bytecode/python-o1-no-asm-opt-sources"
        sources = [args.source] if args.source else sorted(native.glob("*.vy"))
        contracts = [Contract(source.stem, str(source), source.read_text()) for source in sources]

    args.out.mkdir(parents=True, exist_ok=True)
    path = args.out
    with ExitStack() as stack:
        inputs = stack.enter_context(gzip.open(path / "inputs.tsv.gz", "wt", compresslevel=1))
        expected = stack.enter_context(gzip.open(path / "python.tsv.gz", "wt", compresslevel=1))
        alt = stack.enter_context(gzip.open(path / "alternative.tsv.gz", "wt", compresslevel=1))
        status = stack.enter_context((path / "fixtures.tsv").open("w"))
        for contract in contracts:
            result = _run(contract, (inputs, expected, alt))
            status.write(_row(contract.id, result, contract.test))


if __name__ == "__main__":
    main()
