#!/usr/bin/env python3
"""Dump the pinned Vyper's raw Venom alongside its native parity witnesses."""

import argparse
import gzip
import json
import os
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import vyper
import vyper.venom as venom
from vyper.compiler.settings import VenomOptimizationFlags
from vyper.venom.analysis.analysis import IRAnalysesCache
from vyper.venom.analysis.base_ptr_analysis import BasePtrAnalysis, escaping_operands
from vyper.venom.basicblock import IRLabel, IRLiteral, IROperand, IRVariable
from vyper.venom.context import DataItem, IRContext
from vyper.venom.function import IRFunction

from native_export_parity import ROOT, Contract, collect, write_fixture

__all__ = ["main"]

Operand = tuple[str, str | int]
Instruction = tuple[str, list[Operand], list[str]]
Block = tuple[str, list[Instruction]]
Function = tuple[str, list[Block]]
Section = tuple[str, list[tuple[str, str]]]
Unit = tuple[int, str, list[Function], list[Section]]
TaggedFunction = tuple[str, list[Block], list[list[bool]]]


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
        venom._run_global_passes = self.run_global
        venom._run_pre_inline_dret_desugar = self.run_dret
        venom._run_passes = self.run_fn

    def close(self) -> None:
        venom._run_global_passes = self.original_global
        venom._run_pre_inline_dret_desugar = self.original_dret
        venom._run_passes = self.original_fn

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
    sources: dict[Path, Contract] = {}
    for line in log.read_text().splitlines():
        if not line.startswith("PASS "):
            continue
        oracle = Path(line.split()[1])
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


def _dump(contract: Contract, witnesses: Path, dumps: Path) -> str | None:
    trace = _Trace()
    try:
        error = write_fixture(contract, witnesses)
    finally:
        trace.close()
    if error is None:
        with gzip.open(dumps / f"{contract.id}.json.gz", "wt", encoding="utf-8") as output:
            json.dump(trace.events, output, separators=(",", ":"))
    return error


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    corpus = parser.add_mutually_exclusive_group(required=True)
    corpus.add_argument("--native-log", type=Path)
    corpus.add_argument("--exports", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    pin = (ROOT / "VYPER_PIN").read_text().strip()
    if not pin.startswith(vyper.__commit__) or len(vyper.__commit__) < 8:
        raise SystemExit(f"Vyper {vyper.__commit__} does not match {pin}")
    seed = os.environ["PYTHONHASHSEED"]
    witnesses = args.out / "witnesses"
    dumps = args.out / "dumps"
    witnesses.mkdir(parents=True)
    dumps.mkdir()
    if args.exports:
        contracts, skipped = collect(args.exports)
        print(f"Skipped deployments by reason: {dict(skipped)}", flush=True)
    else:
        contracts = _native_sources(args.native_log)
    print(f"Seed {seed}: compiling {len(contracts)} contracts", flush=True)
    with (args.out / "contracts.tsv").open("w", encoding="utf-8") as manifest:
        for contract in contracts:
            print(contract.id, contract.test, sep="\t", file=manifest)
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(_dump, contract, witnesses, dumps) for contract in contracts]
        rejected = 0
        with (args.out / "vyper-rejections.tsv").open("w", encoding="utf-8") as rejects:
            for contract, future in zip(contracts, futures, strict=True):
                error = future.result()
                if error is not None:
                    rejected += 1
                    print(contract.id, error, sep="\t", file=rejects)
    print(f"Seed {seed}: dumped {len(contracts) - rejected}, rejected {rejected}", flush=True)


if __name__ == "__main__":
    main()
