"""Replay one saved pass column with its block label order reversed."""
from __future__ import annotations

import argparse
import csv
import gzip
import re
import subprocess
import sys
from collections import Counter
from collections.abc import Callable, Iterator
from dataclasses import astuple, dataclass
from itertools import islice
from pathlib import Path

from compare import Cut


@dataclass(frozen=True)
class LabelMap:
    by_function: dict[str, dict[str, str]]
    reverse: dict[str, str]
    prefix: str

    @classmethod
    def from_input(cls, cut: Cut) -> LabelMap:
        blocks: dict[str, list[str]] = {}
        for row in cut.rows:
            fields = row.split("\t")
            if fields[0] == "F":
                function = fields[1]
                blocks[function] = []
            elif fields[0] == "B":
                blocks[function].append(fields[1])

        prefix = "$block"
        while any(prefix in row for row in cut.rows):
            prefix += "_"
        width = len(str(sum(map(len, blocks.values()))))
        forward: dict[str, dict[str, str]] = {}
        reverse: dict[str, str] = {}
        offset = 0
        for function, labels in blocks.items():
            if len(set(labels)) != len(labels):
                raise ValueError(f"duplicate input block labels at {cut.key}")
            mapping = {}
            for index, label in enumerate(sorted(labels, reverse=True), offset):
                renamed = f"{prefix}{index:0{width}d}"
                mapping[label] = renamed
                reverse[renamed] = label
            forward[function] = mapping
            offset += len(labels)
        return cls(forward, reverse, prefix)

    def rename(self, cut: Cut, *, context: bool) -> Cut:
        def rename_label(function: str, label: str) -> str:
            if function:
                return self.by_function[function].get(label, label)
            candidates = [mapping[label] for mapping in self.by_function.values()
                          if label in mapping]
            if len(candidates) > 1:
                raise ValueError(f"ambiguous context label at {cut.key}")
            return candidates[0] if candidates else label

        return Cut(cut.key, _rewrite(cut.rows, rename_label, context=context))

    def pullback(self, cut: Cut, *, context: bool) -> PulledBack:
        token = re.escape(self.prefix) + r"\d+"
        clones = re.compile(rf"((?:inl\d+_)+)({token})")
        splits = re.compile(rf"({token})_split_({token})")
        built = {}
        for row in cut.rows:
            if not row.startswith("B\t"):
                continue
            label = row.split("\t")[1]
            if cut.key.pass_name == "FunctionInlinerPass" and (match := clones.fullmatch(label)):
                prefix, source = match.groups()
                built[label] = prefix + self.reverse[source]
            if cut.key.pass_name == "CFGNormalization" and (match := splits.fullmatch(label)):
                pred, target = match.groups()
                built[label] = self.reverse[pred] + "_split_" + self.reverse[target]

        inverse = self.reverse | built

        def restore_variable(name: str) -> str:
            split, sep, original = name.partition("_fwd_")
            if sep and split in built:
                return built[split] + sep + original
            return name

        variable = restore_variable if cut.key.pass_name == "CFGNormalization" else None
        rows = _rewrite(cut.rows, lambda _, label: inverse.get(label, label),
                        context=context, variable=variable)
        return PulledBack(rows, bool(built))


@dataclass(frozen=True)
class PulledBack:
    rows: list[str]
    extended: bool


@dataclass(frozen=True)
class ColumnSummary:
    pass_name: str
    position: str
    equal: int
    different: int
    extended: int
    stopped: int


def _rewrite(rows: list[str], label: Callable[[str, str], str], *, context: bool,
             variable: Callable[[str], str] | None = None) -> list[str]:
    result = []
    function = ""
    opcode_index = 2 if context else 1
    for row in rows:
        fields = row.split("\t")
        match fields[0]:
            case "F":
                function = fields[1]
            case "B" | "L":
                fields[1] = label(function, fields[1])
            case "J" if context and fields[1].startswith("l"):
                fields[1] = "l" + label("", fields[1][1:])
            case "I":
                start = opcode_index + 2
                args = start + int(fields[opcode_index + 1])
                if variable is not None:
                    fields[start:args] = map(variable, fields[start:args])
                for index in range(args, len(fields)):
                    operand = fields[index]
                    if operand.startswith("l"):
                        if fields[opcode_index] == "invoke" and index == args:
                            continue
                        fields[index] = "l" + label(function, operand[1:])
                    elif variable is not None and operand.startswith("v"):
                        fields[index] = "v" + variable(operand[1:])
        result.append("\t".join(fields))
    return result


def run(runner: Path, inputs: list[Cut]) -> Iterator[Cut]:
    result = subprocess.run(
        [runner.resolve()], input="".join(cut.serialize() for cut in inputs),
        capture_output=True, text=True, timeout=120,
    )
    if result.returncode:
        raise RuntimeError(f"HOL runner exited with status {result.returncode}")
    for source, actual in zip(inputs, Cut.read(result.stdout.splitlines()), strict=True):
        if source.key != actual.key:
            raise ValueError(f"HOL runner changed cut order at {source.key}")
        yield actual


def verdict(labels: LabelMap, original: Cut, renamed: Cut, *, context: bool) -> str:
    original_stop = any(row.startswith("E\t") for row in original.rows)
    renamed_stop = any(row.startswith("E\t") for row in renamed.rows)
    if original_stop and renamed_stop:
        return "stopped"
    if original_stop or renamed_stop:
        return "different"
    pulled = labels.pullback(renamed, context=context)
    if pulled.rows != original.rows:
        return "different"
    return "extended" if pulled.extended else "equal"


def replay(runner: Path, inputs: Iterator[Cut], *, context: bool) -> ColumnSummary:
    first = next(inputs, None)
    if first is None:
        raise ValueError("no saved cuts")
    column = (first.key.pass_name, first.key.position)
    counts: Counter[str] = Counter()
    batch = [first, *islice(inputs, 63)]
    while batch:
        if any((cut.key.pass_name, cut.key.position) != column for cut in batch):
            raise ValueError("expected one pass and position")
        maps = [LabelMap.from_input(cut) for cut in batch]
        renamed = [labels.rename(cut, context=context)
                   for cut, labels in zip(batch, maps, strict=True)]
        for labels, left, right in zip(maps, run(runner, batch), run(runner, renamed), strict=True):
            counts[verdict(labels, left, right, context=context)] += 1
        batch = list(islice(inputs, 64))
    return ColumnSummary(*column, counts["equal"] + counts["extended"], counts["different"],
                         counts["extended"], counts["stopped"])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("runner", type=Path)
    parser.add_argument("inputs", type=Path, help="one already-selected pass column, gzip TSV")
    parser.add_argument("--context", action="store_true",
                        help="full-context stream with instruction IDs and data sections")
    parser.epilog = "TSV output: pass, position, equal, different, extended (of equal), stopped."
    args = parser.parse_args()
    with gzip.open(args.inputs, "rt") as stream:
        result = replay(args.runner, Cut.read(stream), context=args.context)
    csv.writer(sys.stdout, delimiter="\t", lineterminator="\n").writerow(astuple(result))
    if result.different:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
