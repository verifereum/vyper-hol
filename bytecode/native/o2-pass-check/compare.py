"""The equal-input harness's instruction and name comparison for O2 cuts."""
from __future__ import annotations

from collections.abc import Iterable, Iterator
from dataclasses import dataclass

__all__ = ["Cut", "Key", "classify", "cuts", "function_rows"]

@dataclass(frozen=True)
class Key:
    fixture: str
    unit: str
    position: str
    pass_name: str
    function: str

    def header(self) -> str:
        return "\t".join(("C", self.fixture, self.unit, self.position,
                          self.pass_name, self.function))


@dataclass(frozen=True)
class Cut:
    key: Key
    rows: list[str]

    def code(self) -> list[str]:
        return [row for row in self.rows if row.startswith(("X\t", "F\t", "B\t", "I\t"))]


@dataclass(frozen=True)
class Names:
    variables: frozenset[str]
    labels: frozenset[str]


def cuts(lines: Iterable[str]) -> Iterator[Cut]:
    key = None
    rows: list[str] = []
    for record in lines:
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


def _instructions(row: str) -> tuple[list[str], list[str], list[str]]:
    tag, op, n, *fields = row.split("\t")
    count = int(n)
    return [tag, op, n], fields[:count], fields[count:]


def function_rows(rows: list[str]) -> Iterator[tuple[str, list[str]]]:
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
               skip_nops: bool) -> list[str]:
    result = [row for row in rows if row.startswith(("X\t", "E\t"))]
    empty = Names(frozenset(), frozenset())
    for function, body in function_rows(rows):
        known = source.get(function, empty)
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


def classify(before: list[str], expected: list[str], actual: list[str], pass_name: str) -> str:
    if expected == actual:
        return "exact"
    source = {name: _names(body) for name, body in function_rows(before)}
    if pass_name == "MakeSSA":
        source = {name: Names(frozenset(), names.labels) for name, names in source.items()}
    if _normalize(expected, source, skip_nops=False) == _normalize(actual, source, skip_nops=False):
        return "names only"
    if _normalize(expected, source, skip_nops=True) == _normalize(actual, source, skip_nops=True):
        return "NOP only"
    return "other"
