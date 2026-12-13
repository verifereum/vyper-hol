"""Compare streamed O2 cuts and report coverage by pass and position."""
from __future__ import annotations

import argparse
import csv
import gzip
from collections import Counter
from collections.abc import Iterator
from dataclasses import astuple, dataclass, field
from difflib import SequenceMatcher
from itertools import groupby
from pathlib import Path

from passes import D1_ONLY, NOP_CLEANUP_OWNERS, NOT_SERVED, OWNERS


@dataclass(frozen=True)
class Key:
    fixture: str
    unit: str
    position: str
    pass_name: str
    function: str


@dataclass(frozen=True)
class Cut:
    key: Key
    rows: list[str]


@dataclass(frozen=True)
class Names:
    variables: frozenset[str]
    labels: frozenset[str]


@dataclass
class Totals:
    cuts: int = 0
    rewrites: int = 0
    results: Counter[str] = field(default_factory=Counter)


@dataclass(frozen=True)
class SeedCut:
    before: list[str]
    after: list[str]


def _cuts(path: Path) -> Iterator[Cut]:
    key = None
    rows: list[str] = []
    with gzip.open(path, "rt") as stream:
        for record in stream:
            row = record.rstrip("\n")
            if row.startswith("C\t"):
                if key is not None:
                    yield Cut(key, rows)
                key = Key(*row.split("\t")[1:])
                rows = []
            else:
                rows.append(row)
    if key is not None:
        yield Cut(key, rows)


def _instructions(
    row: str, *, normalized: bool = False,
) -> tuple[list[str], list[str], list[str]]:
    tag, op, n, *fields = row.split("\t")
    if not normalized:
        fields = fields[1:]
    count = int(n)
    return [tag, op, n], fields[:count], fields[count:]


def _function_rows(rows: list[str]) -> Iterator[tuple[str, list[str]]]:
    function = None
    section: list[str] = []
    for row in rows:
        if row.startswith("F\t"):
            if function is not None:
                yield function, section
            function = row.split("\t")[1]
            section = []
        if function is not None:
            section.append(row)
    if function is not None:
        yield function, section


def _names(rows: list[str]) -> Names:
    variables: set[str] = set()
    labels: set[str] = set()
    for row in rows:
        if row.startswith("B\t"):
            labels.add(row[2:])
        if row.startswith("I\t"):
            _, outputs, args = _instructions(row)
            variables.update(outputs)
            variables.update(arg[1:] for arg in args if arg.startswith("v"))
    return Names(frozenset(variables), frozenset(labels))


def _normalize(rows: list[str], source: dict[str, Names], *,
               skip_nops: bool, keep_original: bool = True) -> list[str]:
    result = [row for row in rows if row.startswith(("X\t", "E\t"))]
    empty = Names(frozenset(), frozenset())
    for function, body in _function_rows(rows):
        known = source[function] if keep_original and function in source else empty
        variables: dict[str, str] = {}
        labels: dict[str, str] = {}
        block_index = -1
        inst_index = 0
        for row in body:
            if row.startswith("B\t"):
                block_index += 1
                inst_index = 0
                label = row[2:]
                if label not in known.labels:
                    labels[label] = f"@block{block_index}"
            elif row.startswith("I\t") and not (skip_nops and row.startswith("I\tnop\t")):
                _, outputs, _ = _instructions(row)
                for idx, output in enumerate(outputs):
                    if output not in known.variables:
                        variables.setdefault(output, f"@def{block_index}.{inst_index}.{idx}")
                inst_index += 1
        for row in body:
            if row.startswith("B\t"):
                result.append("B\t" + labels.get(row[2:], row[2:]))
            elif row.startswith("I\t"):
                fields, outputs, args = _instructions(row)
                if skip_nops and fields[1] == "nop":
                    continue
                args = [
                    "v" + variables.get(arg[1:], arg[1:]) if arg.startswith("v") else
                    "l" + labels.get(arg[1:], arg[1:]) if arg.startswith("l") else arg
                    for arg in args
                ]
                result.append("\t".join([*fields, *(variables.get(x, x) for x in outputs), *args]))
            else:
                result.append(row)
    return result


def _seed_fixtures(path: Path) -> Iterator[tuple[str, dict[Key, SeedCut]]]:
    cuts = zip(_cuts(path / "inputs.tsv.gz"), _cuts(path / "python.tsv.gz"), strict=True)
    groups = groupby(cuts, key=lambda pair: pair[0].key.fixture)
    upcoming = next(groups, None)
    with (path / "fixtures.tsv").open() as manifest:
        for fixture, _, _ in csv.reader(manifest, delimiter="\t"):
            result = {}
            if upcoming is not None and upcoming[0] == fixture:
                for before, after in upcoming[1]:
                    if before.key != after.key:
                        raise ValueError(f"cut order diverged at {before.key!r}")
                    result[before.key] = SeedCut(
                        _normalize(before.rows, {}, skip_nops=False, keep_original=False),
                        _normalize(after.rows, {}, skip_nops=False, keep_original=False),
                    )
                upcoming = next(groups, None)
            yield fixture, result
    if upcoming is not None:
        raise ValueError(f"fixture missing from manifest or out of order: {upcoming[0]}")


def _seed_control(path: Path, seed: Path) -> None:
    with (path / "unstable.tsv").open("w") as stream:
        rows = csv.writer(stream, delimiter="\t", lineterminator="\n")
        fixtures = zip(_seed_fixtures(path), _seed_fixtures(seed), strict=True)
        for (fixture, left), (other, right) in fixtures:
            if fixture != other:
                raise ValueError(f"fixture selection diverged at {fixture!r}, {other!r}")
            for key in sorted(left.keys() | right.keys(), key=astuple):
                if key not in left or key not in right:
                    rows.writerow([*astuple(key), "cut present under one seed"])
                elif left[key] != right[key]:
                    rows.writerow([*astuple(key), "normalized input or output differs"])


def _new_opcodes(left: list[str], right: list[str]) -> set[str]:
    matcher = SequenceMatcher(None, left, right, autojunk=False)
    words: set[str] = set()
    for tag, i, j, a, b in matcher.get_opcodes():
        if tag != "equal":
            words.update(row.split("\t")[1] for row in left[i:j] + right[a:b]
                         if row.startswith("I\t"))
    return words


def _owner(key: Key, before: list[str], expected: list[str], actual: list[str]) -> str:
    name = key.pass_name
    if name == "DeadStoreElimination":
        return "D17" if key.position == "29" else "D18"
    if name == "LoadElimination" and expected != actual:
        words = _new_opcodes(expected, actual)
        load_ops = {"mload", "sload", "tload"}
        changed_outputs = {
            outputs[0] for row in set(expected) ^ set(actual) if row.startswith("I\t")
            for fields, outputs, _ in [_instructions(row, normalized=True)]
            if fields[1] == "assign" and len(outputs) == 1
        }
        words.update(
            fields[1] for row in before if row.startswith("I\t")
            for fields, outputs, _ in [_instructions(row, normalized=True)]
            if fields[1] in load_ops and outputs[0] in changed_outputs
        )
        memory = bool(words & {"mload", "mstore", "mstore8", "mcopy"})
        storage = bool(words & {"sload", "sstore", "tload", "tstore"})
        if memory != storage:
            return "D15" if memory else "D16"
    return OWNERS[name] if name in OWNERS else NOT_SERVED[name]


def _compare(path: Path, d1: bool) -> None:
    input_cuts = _cuts(path / "inputs.tsv.gz")
    python_cuts = _cuts(path / "python.tsv.gz")
    native_cuts = _cuts(path / "hol.tsv.gz")
    alternate_cuts = _cuts(path / "alternative.tsv.gz")
    counts: dict[tuple[str, str], Totals] = {}
    with (path / "compare.tsv").open("w") as stream:
        rows = csv.writer(stream, delimiter="\t", lineterminator="\n")
        rows.writerow(["fixture", "unit", "position", "pass", "function", "result_class",
                       "python_rewrite", "owner"])
        for before, expected, actual, alt in zip(
            input_cuts, python_cuts, native_cuts, alternate_cuts, strict=True,
        ):
            key = before.key
            if key != expected.key or key != actual.key or key != alt.key:
                raise ValueError(f"cut order diverged at {key!r}")
            source = {name: _names(body) for name, body in _function_rows(before.rows)}
            initial = _normalize(before.rows, source, skip_nops=True)
            py = _normalize(expected.rows, source, skip_nops=True)
            hol = _normalize(actual.rows, source, skip_nops=True)
            changed = initial != py
            owner = _owner(key, initial, py, hol)
            served = (
                key.pass_name in OWNERS
                or (key.pass_name == "DeadStoreElimination" and key.position == "29")
                or (d1 and key.pass_name in D1_ONLY)
            )
            if not served:
                result = "not-served"
            elif any(row.startswith("E\t") for row in actual.rows):
                result = "native-stop"
            elif expected.rows == actual.rows:
                result = "exact"
            elif _normalize(expected.rows, source, skip_nops=False) == _normalize(
                actual.rows, source, skip_nops=False,
            ):
                result = "alpha-equivalent"
            elif py == hol:
                if key.pass_name in NOP_CLEANUP_OWNERS:
                    result = "NOP-only"
                    owner = NOP_CLEANUP_OWNERS[key.pass_name]
                else:
                    result = "NOP-only-other"
            elif alt.rows and hol == _normalize(alt.rows, source, skip_nops=True):
                result, owner = ("D3", "D3a") if key.pass_name == "AssertCombinerPass" else (
                    "D12", "D12",
                )
            else:
                result = "unexplained"
            rows.writerow([*astuple(key), result, int(changed), owner])
            totals = counts.setdefault((key.pass_name, key.position), Totals())
            totals.cuts += 1
            totals.rewrites += int(changed)
            totals.results[result] += 1
    with (path / "summary.tsv").open("w") as stream:
        rows = csv.writer(stream, delimiter="\t", lineterminator="\n")
        rows.writerow(["pass", "position", "metric", "count"])
        for (name, position), totals in sorted(counts.items()):
            rows.writerow([name, position, "cuts", totals.cuts])
            rows.writerow([name, position, "python_rewrites", totals.rewrites])
            for metric, count in sorted(totals.results.items()):
                rows.writerow([name, position, metric, count])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--d1", action="store_true")
    parser.add_argument("--seed", type=Path)
    parser.add_argument("--seed-only", action="store_true")
    args = parser.parse_args()
    if args.seed_only and args.seed is None:
        parser.error("--seed-only requires --seed")
    if args.seed:
        _seed_control(args.out, args.seed)
    if not args.seed_only:
        _compare(args.out, args.d1)


if __name__ == "__main__":
    main()
