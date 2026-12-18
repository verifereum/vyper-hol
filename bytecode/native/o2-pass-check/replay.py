"""Replay the pin's captured O2 cuts and report first differences and stops per function."""
from __future__ import annotations

import argparse
import csv
import gzip
import subprocess
from collections import Counter
from collections.abc import Iterable, Iterator
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from dataclasses import astuple, dataclass, field
from functools import partial
from itertools import groupby, islice
from pathlib import Path

from compare import Cut, Key, classify, cuts, function_rows
from passes import OWNERS

__all__ = ["main"]


@dataclass(frozen=True)
class Function:
    fixture: str
    unit: str
    name: str


@dataclass(frozen=True)
class Boundary:
    position: str
    pass_name: str
    owner: str

    @classmethod
    def from_key(cls, key: Key) -> Boundary:
        owner = ("D17" if key.position == "29" else "D18") if (
            key.pass_name == "DeadStoreElimination"
        ) else OWNERS[key.pass_name]
        return cls(key.position, key.pass_name, owner)


@dataclass(frozen=True)
class Difference:
    boundary: Boundary
    result_class: str

    def columns(self) -> tuple[str, ...]:
        return (*astuple(self.boundary), self.result_class)


@dataclass
class Segment:
    start: str
    end: str
    first: Difference | None = None
    comparisons: int = 0
    names_only: bool = True

    def record(self, boundary: Boundary, verdict: str) -> None:
        self.end = boundary.position
        self.comparisons += 1
        if verdict != "exact":
            self.first = self.first or Difference(boundary, verdict)
            self.names_only &= verdict == "names only"

    def outcome(self) -> str:
        if self.first is None:
            return "exact"
        return "names only" if self.names_only else "different"


@dataclass
class FunctionRun:
    first: Difference | None = None
    first_walk: Difference | None = None
    walk_positions: int = 0
    walk_stops: int = 0
    stops: int = 0
    seed: str = "initial"
    segments: dict[str, Segment] = field(default_factory=dict)

    def record(self, boundary: Boundary, result: str, reason: str) -> None:
        in_walk = boundary.position.isdecimal()
        self.walk_positions += int(in_walk)
        if reason:
            self.stops += 1
            self.walk_stops += int(in_walk)
            self.seed = boundary.position
            return
        segment = self.segments.setdefault(self.seed, Segment(boundary.position, boundary.position))
        segment.record(boundary, result)
        if result == "exact":
            return
        diff = Difference(boundary, result)
        self.first = self.first or diff
        if in_walk:
            self.first_walk = self.first_walk or diff

    def columns(self) -> tuple[str | int, ...]:
        if not self.walk_positions:
            walk = "pruned before walk"
        elif self.walk_positions != 60:
            raise ValueError(f"incomplete function walk: {self.walk_positions} positions")
        elif self.walk_stops:
            walk = "interrupted"
        else:
            walk = "different" if self.first_walk else "exact"
        first_any = self.first.columns() if self.first else ("", "", "", "")
        first_walk = self.first_walk.columns() if self.first_walk else ("", "", "", "")
        return (*first_any, *first_walk, walk, self.walk_stops, self.stops)


def _input(pairs: Iterable[tuple[Cut, Cut]]) -> str:
    lines: list[str] = []
    for before, expected in pairs:
        if before.key != expected.key:
            raise ValueError(f"pin input/output order differs at {before.key}")
        lines.extend((before.key.header(), *before.rows, "P", *expected.rows))
    return "\n".join(lines) + "\n"


def _run(
    pairs: list[tuple[Cut, Cut]], runner: Path, timeout: int, *, isolated: bool,
) -> Iterator[tuple[Cut, Cut, Cut]]:
    args = [str(runner.resolve())]
    if isolated:
        args.append("--per-position")
    result = subprocess.run(
        args, input=_input(pairs), capture_output=True, text=True, timeout=timeout, check=True,
    )
    for (before, expected), actual in zip(pairs, cuts(result.stdout.splitlines()), strict=True):
        if expected.key != actual.key:
            raise ValueError(f"native output order differs at {expected.key}")
        yield before, expected, actual


def _replay_contract(
    pairs: list[tuple[Cut, Cut]], runner: Path, timeout: int,
) -> list[tuple[Cut, Cut, Cut]]:
    try:
        return list(_run(pairs, runner, timeout, isolated=False))
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as error:
        fixture = pairs[0][0].key.fixture
        raise RuntimeError(f"native runner failed for fixture {fixture}: {error.stderr}") from error


def _replay_corpus(
    contracts: Iterator[tuple[str, Iterator[tuple[Cut, Cut]]]], runner: Path,
    timeout: int, jobs: int,
) -> Iterator[list[tuple[Cut, Cut, Cut]]]:
    replay = partial(_replay_contract, runner=runner, timeout=timeout)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while batch := [list(group) for _, group in islice(contracts, jobs * 2)]:
            yield from pool.map(replay, batch)


def _findings(
    before: Cut, expected: Cut, actual: Cut,
) -> Iterator[tuple[Function, str, str]]:
    fixture, unit, _, name, target = astuple(before.key)
    error = next((row[2:] for row in actual.rows if row.startswith("E\t")), "")
    left = dict(function_rows(expected.code()))
    right = dict(function_rows(actual.code()))
    source = dict(function_rows(before.code()))
    if target != "*":
        names = [target]
    elif error:
        names = sorted(source.keys() | left.keys())
    else:
        names = sorted(left.keys() | right.keys())
    for function in names:
        row = Function(fixture, unit, function)
        if error:
            yield row, "stop", error
        else:
            result = classify(source.get(function, []), left.get(function, []),
                              right.get(function, []), name)
            yield row, result, ""


def _control(pairs: list[tuple[Cut, Cut]], runner: Path, timeout: int) -> tuple[bool, int, int]:
    independent = list(_run(pairs, runner, timeout, isolated=True))
    observed = changed = 0
    for before, expected, actual in independent:
        if before.key.position == "g0":
            continue
        for _, verdict, _ in _findings(before, expected, actual):
            observed += verdict != "stop"
            changed += verdict not in {"stop", "exact"}
    if changed:
        return False, observed, changed
    for (_, _, isolated), (_, _, chained) in zip(
        independent, _run(pairs, runner, timeout, isolated=False), strict=True,
    ):
        if isolated.rows != chained.rows:
            raise ValueError(f"exact per-position control diverged in chain at {isolated.key!r}")
    return True, observed, changed


def _segment_controls(
    pairs: list[tuple[Cut, Cut]], runner: Path, timeout: int,
) -> Iterator[tuple[str, str, str, int, bool]]:
    isolated = _run(pairs, runner, timeout, isolated=True)
    chain = _run(pairs, runner, timeout, isolated=False)
    controls = zip(isolated, chain, strict=True)
    for unit, group in groupby(controls, lambda result: result[0][0].key.unit):
        def stopped(result: tuple[tuple[Cut, Cut, Cut], tuple[Cut, Cut, Cut]]) -> bool:
            return any(row.startswith("E\t") for row in result[0][2].rows)

        for is_stop, batch in groupby(group, stopped):
            rows = list(batch)
            if is_stop or len(rows) < 2:
                continue
            exact = all(
                verdict == "exact"
                for (before, after, independent), _ in rows
                if before.key.position != "g0"
                for _, verdict, _ in _findings(before, after, independent)
            )
            if exact:
                yield (unit, rows[0][0][0].key.position, rows[-1][0][0].key.position, len(rows),
                       all(independent.rows == chained.rows
                           for (_, _, independent), (_, _, chained) in rows))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("capture", type=Path)
    parser.add_argument("runner", type=Path)
    parser.add_argument("out", type=Path)
    control = parser.add_mutually_exclusive_group()
    control.add_argument("--controls", type=int, help="require this many exact per-position contracts")
    control.add_argument("--segment-controls", action="store_true",
                         help="check exact uninterrupted fixture segments")
    parser.add_argument("--timeout", type=int, default=120)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    args.out.mkdir(parents=True)
    with ExitStack() as stack:
        before = stack.enter_context(gzip.open(args.capture / "inputs.tsv.gz", "rt"))
        expected = stack.enter_context(gzip.open(args.capture / "python.tsv.gz", "rt"))
        pairs = zip(cuts(before), cuts(expected), strict=True)
        contracts = groupby(pairs, lambda pair: pair[0].key.fixture)

        def table(name: str, header: tuple[str, ...]) -> csv.writer:
            stream = stack.enter_context((args.out / f"{name}.tsv").open("w"))
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            writer.writerow(header)
            return writer

        if args.controls:
            controls = table("controls", ("fixture", "agrees", "executed", "differing per-position"))
            agreed = 0
            for fixture, group in contracts:
                same, observed, changed = _control(list(group), args.runner, args.timeout)
                controls.writerow((fixture, same, observed, changed))
                agreed += same
                if agreed == args.controls:
                    return
            raise SystemExit(f"found {agreed} exact per-position controls, required {args.controls}")

        if args.segment_controls:
            checks = table("segment-controls", ("fixture", "unit", "start", "end", "cuts"))
            count = 0
            disagreements: list[str] = []
            for fixture, group in contracts:
                for unit, start, end, size, agreement in _segment_controls(
                    list(group), args.runner, args.timeout,
                ):
                    checks.writerow((fixture, unit, start, end, size))
                    count += 1
                    if not agreement:
                        disagreements.append(f"{fixture} {unit} {start}–{end}")
            if count == 0:
                raise SystemExit("no uninterrupted exact segments with more than one cut")
            if disagreements:
                raise SystemExit(f"exact segment controls diverged: {', '.join(disagreements)}")
            print(f"{count} exact uninterrupted segment controls agreed")
            return

        fn_cols = ("fixture", "unit", "function")
        cut_cols = ("position", "pass", "owner")
        diff_cols = (*cut_cols, "class")
        stops = table("stops", (*fn_cols, *cut_cols, "segment seeded after", "reason"))
        functions = table("functions", (
            *fn_cols, *("first " + x for x in diff_cols), *("first walk " + x for x in diff_cols),
            "walk", "walk stops", "stops",
        ))
        segments = table("segments", (
            *fn_cols, "seeded after", "start", "end", "comparisons", "outcome",
            *("first " + x for x in diff_cols),
        ))
        segment_totals: Counter[tuple[str, ...]] = Counter()
        totals: Counter[tuple[str, ...]] = Counter()
        walk_outcome: Counter[str] = Counter()
        for contract in _replay_corpus(contracts, args.runner, args.timeout, args.jobs):
            runs: dict[Function, FunctionRun] = {}
            for pin_before, pin_after, native in contract:
                if pin_before.key.position == "g0":
                    continue
                boundary = Boundary.from_key(pin_before.key)
                for function, verdict, reason in _findings(pin_before, pin_after, native):
                    run = runs.setdefault(function, FunctionRun())
                    totals[("comparison", *astuple(boundary), verdict)] += 1
                    if reason:
                        stops.writerow((*astuple(function), *astuple(boundary), run.seed, reason))
                        totals[("stop reason", *astuple(boundary), reason)] += 1
                    run.record(boundary, verdict, reason)
            for function, run in sorted(runs.items(), key=lambda item: astuple(item[0])):
                columns = run.columns()
                functions.writerow((*astuple(function), *columns))
                walk_outcome[str(columns[-3])] += 1
                if run.first:
                    totals[("first", *run.first.columns())] += 1
                if run.first_walk:
                    totals[("first walk", *run.first_walk.columns())] += 1
                for seed, segment in run.segments.items():
                    outcome = segment.outcome()
                    segment_totals[(seed, segment.start, segment.end, outcome)] += 1
                    segments.writerow((
                        *astuple(function), seed, segment.start, segment.end, segment.comparisons,
                        outcome, *(segment.first.columns() if segment.first else ("", "", "", "")),
                    ))

        segment_summary = table("segment-summary", ("seeded after", "start", "end", "outcome", "functions"))
        for key, count in sorted(segment_totals.items()):
            segment_summary.writerow((*key, count))

        summary = table("summary", ("metric", *diff_cols, "count"))
        for outcome, count in sorted(walk_outcome.items()):
            summary.writerow(("function walk", "", "", "", outcome, count))
        for key, count in sorted(totals.items()):
            summary.writerow((*key, count))


if __name__ == "__main__":
    main()
