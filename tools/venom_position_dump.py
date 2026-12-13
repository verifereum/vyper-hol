#!/usr/bin/env python3
"""Dump the pinned Vyper's raw Venom alongside its native parity witnesses."""

import argparse
import csv
import gzip
import json
import os
import re
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from pathlib import Path
from unittest.mock import patch

import vyper
import vyper.venom as venom
from vyper.compiler.settings import OptimizationLevel, VenomOptimizationFlags
from vyper.venom.analysis.analysis import IRAnalysesCache
from vyper.venom.analysis.base_ptr_analysis import BasePtrAnalysis, escaping_operands
from vyper.venom.basicblock import IRLabel, IRLiteral, IROperand, IRVariable
from vyper.venom.context import DataItem, IRContext
from vyper.venom.function import IRFunction
from vyper.venom.passes import MakeSSA

from native_export_parity import ROOT, Contract, collect, compile_contract, write_fixture
from venom_make_ssa import MakeSSACheck, MakeSSACounts
from vyper_oracle_installation import require_patched_vyper

__all__ = ["main"]

Operand = tuple[str, str | int]
Instruction = tuple[str, list[Operand], list[str]]
Block = tuple[str, list[Instruction]]
Function = tuple[str, list[Block]]
Section = tuple[str, list[tuple[str, str]]]
Unit = tuple[int, str, list[Function], list[Section]]
TaggedFunction = tuple[str, list[Block], list[list[bool]]]
O1_WALK = (
    "MakeSSA", "LowerDloadPass", "ConcretizeMemLocPass", "FmpLoweringPass",
    "MakeSSA", "SimplifyCFGPass", "SingleUseExpansion", "DFTPass", "CFGNormalization",
)


def _sections(ctx: IRContext) -> list[Section]:
    return [(section.label.value, [_data_item(item) for item in section.data_items])
            for section in ctx.data_segment]


def _allocation_escapes(fn: IRFunction) -> list[list[bool]]:
    analysis = IRAnalysesCache(fn, isolated=True).request_analysis(BasePtrAnalysis)
    result = []
    for block in fn.get_basic_blocks():
        row = []
        for inst in block.instructions:
            tracked = {op: analysis.get_possible_ptrs(op) for op in escaping_operands(inst)}
            bases = {ptr.base_alloca for ptrs in tracked.values() for ptr in ptrs}
            row.append(inst.opcode not in {"invoke", "ret", "retfmp"} and
                       sum(bool(ptrs) for ptrs in tracked.values()) >= 2 and len(bases) >= 2)
        result.append(row)
    return result


def _operand(operand: IROperand) -> Operand:
    if isinstance(operand, IRLiteral):
        return ("lit", operand.value)
    if isinstance(operand, IRVariable):
        return ("var", operand.value)
    if isinstance(operand, IRLabel):
        return ("label", operand.value)
    raise TypeError(type(operand))


def _data_item(item: DataItem) -> tuple[str, str]:
    if isinstance(item.data, IRLabel):
        return ("label", item.data.value)
    return ("bytes", item.data.hex())


def _function(fn: IRFunction) -> Function:
    return (fn.name.value, [
        (block.label.value, [
            (inst.opcode, [_operand(op) for op in inst.operands],
             [out.value for out in inst.get_outputs()])
            for inst in block.instructions
        ])
        for block in fn.get_basic_blocks()
    ])


class _Trace:
    def __init__(self) -> None:
        self.events: list[Unit | Function | TaggedFunction] = []
        self.walk_data: list[Section] = []
        self.walk_started = False
        self.original_global = venom._run_global_passes
        self.original_dret = venom._run_pre_inline_dret_desugar
        self.original_fn = venom._run_passes
        self.hooks = patch.multiple(
            venom,
            _run_global_passes=self.run_global,
            _run_pre_inline_dret_desugar=self.run_dret,
            _run_passes=self.run_fn,
        )

    def unit(self, position: int, ctx: IRContext) -> None:
        assert ctx.entry_function is not None
        self.events.append((
            position,
            ctx.entry_function.name.value,
            [_function(fn) for fn in ctx.get_functions()],
            _sections(ctx),
        ))

    def run_global(
        self, ctx: IRContext, flags: VenomOptimizationFlags,
        analyses: dict[IRFunction, IRAnalysesCache],
    ) -> None:
        self.walk_started = False
        self.unit(0, ctx)
        self.original_global(ctx, flags, analyses)

    def run_dret(self, ctx: IRContext, analyses: dict[IRFunction, IRAnalysesCache]) -> None:
        self.unit(1, ctx)
        self.original_dret(ctx, analyses)
        self.unit(2, ctx)

    def run_fn(
        self, fn: IRFunction, pipeline: list[venom.PassRunConfig], analyses: IRAnalysesCache,
    ) -> None:
        if not self.walk_started:
            names = tuple(pass_type.__name__ for pass_type, _ in pipeline)
            if names != O1_WALK:
                raise ValueError(f"O1 positions changed: {names!r}")
            self.unit(3, fn.ctx)
            self.walk_started = True
            self.walk_data = _sections(fn.ctx)
        for position, pass_run in enumerate(pipeline, start=4):
            self.original_fn(fn, [pass_run], analyses)
            snap = _function(fn)
            self.events.append((*snap, _allocation_escapes(fn)) if position == 5 else snap)
            if position < 12:
                assert _sections(fn.ctx) == self.walk_data, (fn.name, position)
        if fn is fn.ctx.entry_function:
            self.unit(12, fn.ctx)


def _native_sources(log: Path) -> list[Contract]:
    lines = log.read_text().splitlines()
    records: list[Path] = []
    for line in lines:
        if line.startswith(("FAIL ", "REJECT ")):
            raise SystemExit(f"{log}: native fixture did not pass: {line}")
        if line.startswith("PASS "):
            records.append(Path(line.split()[1]))
    summary = re.fullmatch(r"(\d+)/(\d+) fixtures match, \d+\.\d+s", lines[-1]) if lines else None
    if summary is None or not (
        int(summary[1]) == int(summary[2]) == len(records) == len(set(records))
    ):
        raise SystemExit(f"{log}: expected an all-success native summary matching unique PASS rows")
    sources: dict[Path, Contract] = {}
    for oracle in records:
        parent = oracle.parent
        if parent.name == "oracle":
            source_dir = parent.with_name("sources")
        else:
            suite = parent.name.replace("python-o1-asm-opt", "python-o1-no-asm-opt")
            source_dir = parent.with_name(f"{suite}-sources")
        source = (ROOT / "bytecode" / source_dir / oracle.with_suffix(".vy").name).resolve()
        if source in sources:
            continue
        relative = source.relative_to(ROOT).with_suffix("")
        name = "__".join(relative.parts[1:])
        sources[source] = Contract(name, str(relative), source.read_text())
    return list(sources.values())


def _dump(contract: Contract, witnesses: Path, dumps: Path | None) -> str | None:
    if dumps is None:
        return write_fixture(contract, witnesses)
    trace = _Trace()
    with trace.hooks:
        error = write_fixture(contract, witnesses)
    if error is None:
        with gzip.open(dumps / f"{contract.id}.json.gz", "wt", encoding="utf-8") as output:
            json.dump(trace.events, output, separators=(",", ":"))
    return error


class _ExcludedCreate(Exception):
    pass


def _o2_counts(contract: Contract) -> tuple[str, dict[int, MakeSSACounts]]:
    check = MakeSSACheck()
    original_walk = venom._run_passes
    original_global = venom._run_global_passes

    def walk(fn: IRFunction, pipeline: list[venom.PassRunConfig], cache: IRAnalysesCache) -> None:
        for position, config in enumerate(pipeline, 1):
            if config[0] is MakeSSA:
                with check.observe(position):
                    original_walk(fn, [config], cache)
            else:
                original_walk(fn, [config], cache)

    def run_global(ctx: IRContext, flags: VenomOptimizationFlags,
                   analyses: dict[IRFunction, IRAnalysesCache]) -> None:
        if any(inst.opcode in {"create", "create2"} for block in ctx.get_basic_blocks()
               for inst in block.instructions):
            raise _ExcludedCreate
        original_global(ctx, flags, analyses)

    try:
        with (patch.object(venom, "_run_passes", walk),
              patch.object(venom, "_run_global_passes", run_global)):
            compile_contract(contract, optimization=OptimizationLevel.O2)
    except _ExcludedCreate:
        return "excluded create/create2", check.counts
    return "compiled", check.counts


def _check_o2(contracts: list[Contract], out: Path, jobs: int) -> None:
    totals: dict[int, MakeSSACounts] = {}
    outcomes: Counter[str] = Counter()
    with (ProcessPoolExecutor(max_workers=jobs) as pool,
          (out / "makessa-hits.tsv").open("w", encoding="utf-8") as hits,
          (out / "makessa-coverage.tsv").open("w", encoding="utf-8") as coverage):
        rows = csv.writer(hits, delimiter="\t", lineterminator="\n")
        rows.writerow(("contract", "position", "removed all-self phi", "kept phi after dropping self"))
        manifest = csv.writer(coverage, delimiter="\t", lineterminator="\n")
        manifest.writerow(("contract", "status", "test"))
        for contract, (status, counts) in zip(contracts, pool.map(_o2_counts, contracts), strict=True):
            outcomes[status] += 1
            manifest.writerow((contract.id, status, contract.test))
            for position, count in counts.items():
                totals.setdefault(position, MakeSSACounts()).add(count)
                if count.removed or count.kept_phi_with_self_removed:
                    rows.writerow((contract.id, position, count.removed, count.kept_phi_with_self_removed))
    with (out / "makessa-counts.tsv").open("w", encoding="utf-8") as table:
        rows = csv.writer(table, delimiter="\t", lineterminator="\n")
        rows.writerow(("position", "runs", "removed all-self phi", "kept phi after dropping self"))
        for position, count in sorted(totals.items()):
            rows.writerow((position, count.runs, count.removed, count.kept_phi_with_self_removed))
    if any(count.removed or count.kept_phi_with_self_removed for count in totals.values()):
        raise SystemExit(f"Unexpected MakeSSA phi cleanup. Stop the comparison and inspect {out / 'makessa-hits.tsv'}")
    if not totals or not outcomes["compiled"]:
        raise SystemExit("O2 count did not observe MakeSSA on any completed inputs")
    print(f"Checked O2 MakeSSA at {', '.join(map(str, sorted(totals)))}. "
          f"{outcomes['compiled']} contracts compiled. "
          f"{outcomes['excluded create/create2']} lack full coverage (CREATE/CREATE2).", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    corpus = parser.add_mutually_exclusive_group(required=True)
    corpus.add_argument("--native-log", type=Path)
    corpus.add_argument("--exports", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--untraced", action="store_true", help="write witnesses without tracing")
    mode.add_argument("--check-o2-makessa", action="store_true",
                      help="count the two O2 MakeSSA cleanup branches and fail if either fires")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    pin = (ROOT / "VYPER_PIN").read_text().strip()
    if not pin.startswith(vyper.__commit__) or len(vyper.__commit__) < 8:
        raise SystemExit(f"Vyper {vyper.__commit__} does not match {pin}")
    require_patched_vyper()
    seed = os.environ["PYTHONHASHSEED"]
    if args.exports:
        contracts, skipped = collect(args.exports)
        print(f"Skipped deployments by reason: {dict(skipped)}", flush=True)
    else:
        contracts = _native_sources(args.native_log)
    if not contracts:
        parser.error("the selected corpus contains no contracts")
    args.out.mkdir(parents=True)
    print(f"Seed {seed}: compiling {len(contracts)} contracts", flush=True)
    with (args.out / "contracts.tsv").open("w", encoding="utf-8") as manifest:
        for contract in contracts:
            print(contract.id, contract.test, sep="\t", file=manifest)
    if args.check_o2_makessa:
        _check_o2(contracts, args.out, args.jobs)
        return

    witnesses = args.out / "witnesses"
    witnesses.mkdir()
    dumps = None if args.untraced else args.out / "dumps"
    if dumps is not None:
        dumps.mkdir()
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        rejected = 0
        with (args.out / "vyper-rejections.tsv").open("w", encoding="utf-8") as rejects:
            dump = partial(_dump, witnesses=witnesses, dumps=dumps)
            for contract, error in zip(contracts, pool.map(dump, contracts), strict=True):
                if error is not None:
                    rejected += 1
                    print(contract.id, error, sep="\t", file=rejects)
    print(f"Seed {seed}: dumped {len(contracts) - rejected}, rejected {rejected}", flush=True)


if __name__ == "__main__":
    main()
