#!/usr/bin/env python3
"""Compare the native and pinned Vyper Venom traces, one contract at a time."""

import argparse
import csv
import gzip
import hashlib
import json
from bisect import bisect_left
from collections import Counter, defaultdict, deque
from collections.abc import Hashable, Iterator, Sequence
from dataclasses import dataclass, field, replace
from itertools import zip_longest
from pathlib import Path

from native_export_parity import ROOT, known_mismatches

__all__ = ["main"]

POSITIONS = (
    "codegen", "global SimplifyCFG", "DretDesugar", "function input",
    "MakeSSA", "LowerDload", "ConcretizeMemLoc", "FmpLowering",
    "MakeSSA", "SimplifyCFG", "SingleUseExpansion", "DFT", "CFGNormalization",
)
WORD = 1 << 256
COMMUTATIVE = {"add", "mul", "smul", "and", "or", "xor", "eq"}
Atom = tuple[str, str | int]


@dataclass(frozen=True)
class _Instruction:
    opcode: str
    operands: tuple[Atom, ...]
    outputs: tuple[str, ...]

    def display(self) -> str:
        return json.dumps((self.opcode, self.operands, self.outputs), separators=(",", ":"))


@dataclass(frozen=True)
class _Block:
    name: str
    instructions: tuple[_Instruction, ...]


@dataclass(frozen=True)
class _Section:
    name: str
    items: tuple[Atom, ...]


@dataclass
class _Position:
    functions: dict[str, list[_Block]]
    sections: list[_Section]


@dataclass
class _Unit:
    entry: str
    positions: dict[int, _Position]
    postorder: dict[str, int]
    escapes: dict[str, list[list[bool]]] = field(default_factory=dict)

    @property
    def names(self) -> set[str]:
        return {name for pos in self.positions.values() for name in pos.functions}

    @classmethod
    def read(cls, entry: str, events: list) -> "_Unit":
        unit = cls(entry, {}, {})
        per_function: Counter[str] = Counter()
        for event in events:
            if len(event) == 4:
                position, _, functions, sections = event
                unit.positions[position] = _Position(
                    {name: _blocks(blocks) for name, blocks in functions},
                    [_Section(name, tuple(map(tuple, items))) for name, items in sections],
                )
            else:
                name, blocks, *tags = event
                if tags:
                    (unit.escapes[name],) = tags
                unit.postorder.setdefault(name, len(unit.postorder))
                per_function[name] += 1
                position = per_function[name] + 3
                if position < 12:
                    state = unit.positions.setdefault(
                        position, _Position({}, unit.positions[3].sections))
                    state.functions[name] = _blocks(blocks)
        assert set(unit.positions) == set(range(len(POSITIONS))), unit.positions.keys()
        assert set(per_function) == set(unit.positions[3].functions), per_function
        assert set(per_function.values()) == {9}, per_function
        assert unit.positions[3].sections == unit.positions[12].sections, (
            "data changed during the function walk", unit.entry)
        return unit

    def function_keys(self, common: set[str]) -> dict[str, str]:
        keys = {self.entry: "<entry>"}
        for name in self.names - {self.entry}:
            if name in common:
                keys[name] = name
            elif name in self.postorder:
                keys[name] = f"<postorder:{self.postorder[name]}>"
        for index, name in enumerate(self.positions[0].functions):
            keys.setdefault(name, f"<pruned:{index}>")
        return keys


def _blocks(blocks: list) -> list[_Block]:
    return [
        _Block(name, tuple(_Instruction(opcode, tuple(map(tuple, operands)), tuple(outputs))
                           for opcode, operands, outputs in instructions))
        for name, instructions in blocks
    ]


def _read_units(events: list) -> dict[str, _Unit]:
    starts = [i for i, event in enumerate(events) if len(event) == 4 and event[0] == 0]
    assert len(starts) == 2 and starts[0] == 0, starts
    runtime, deploy = starts
    return {
        "runtime": _Unit.read(events[runtime][1], events[runtime:deploy]),
        "deploy": _Unit.read(events[deploy][1], events[deploy:]),
    }


def _lcs(left: Sequence[Hashable], right: Sequence[Hashable]) -> list[tuple[int, int]]:
    """Return index pairs in a longest common subsequence."""
    occurrences: dict[Hashable, list[int]] = defaultdict(list)
    for j, value in enumerate(right):
        occurrences[value].append(j)
    tails: list[int] = []
    links: list[tuple[int, int, int]] = []
    ends: list[int] = []
    for i, value in enumerate(left):
        for j in reversed(occurrences[value]):
            k = bisect_left(tails, j)
            if k < len(tails) and tails[k] == j:
                continue
            links.append((i, j, ends[k - 1] if k else -1))
            if k == len(tails):
                tails.append(j)
                ends.append(len(links) - 1)
            else:
                tails[k] = j
                ends[k] = len(links) - 1
    result = []
    link = ends[-1] if ends else -1
    while link >= 0:
        i, j, link = links[link]
        result.append((i, j))
    return list(reversed(result))


@dataclass
class _Graph:
    blocks: dict[str, _Block]
    reachable: list[str]
    targets: dict[str, list[str]]

    @classmethod
    def read(cls, blocks: list[_Block]) -> "_Graph":
        by_name = {b.name: b for b in blocks}
        targets = {}
        for block in blocks:
            tail = block.instructions[-1] if block.instructions else None
            targets[block.name] = (
                [str(value) for kind, value in tail.operands if kind == "label" and value in by_name]
                if tail and tail.opcode in {"jmp", "jnz", "djmp"} else []
            )
        reached = {}
        todo = [blocks[0].name] if blocks else []
        while todo:
            name = todo.pop()
            if name not in reached:
                reached[name] = None
                todo.extend(reversed(targets[name]))
        return cls(by_name, list(reached), targets)

    def branch_keys(self, keys: dict[str, str], paired: set[str]) -> dict[str, str]:
        labels = dict(keys)
        for label in self.blocks.keys() - paired:
            seen = set()
            target = label
            while target not in seen and target not in paired and self.trampoline(target):
                seen.add(target)
                target = self.targets[target][0]
            if target in paired:
                labels[label] = keys[target]
        return labels

    def trampoline(self, name: str) -> bool:
        return (len(self.blocks[name].instructions) == 1 and
                self.blocks[name].instructions[0].opcode == "jmp" and
                len(self.targets[name]) == 1)

    def shape(self, name: str) -> tuple[str, ...]:
        return tuple(inst.opcode for inst in self.blocks[name].instructions)


@dataclass
class _CFGMatch:
    left: _Graph
    right: _Graph
    pairs: dict[str, str] = field(default_factory=dict)
    right_paired: set[str] = field(default_factory=set)

    def pair(self, a: str, b: str) -> None:
        self.pairs[a] = b
        self.right_paired.add(b)

    def walk(self) -> None:
        if not self.left.reachable or not self.right.reachable:
            return
        todo = [(self.left.reachable[0], self.right.reachable[0])]
        visited = set()
        while todo:
            a, b = todo.pop()
            if (a, b) in visited or a in self.pairs or b in self.right_paired:
                continue
            visited.add((a, b))
            if len(visited) > 1 and self.left.trampoline(a) != self.right.trampoline(b):
                if self.left.trampoline(a):
                    todo.append((self.left.targets[a][0], b))
                else:
                    todo.append((a, self.right.targets[b][0]))
                continue
            self.pair(a, b)
            todo.extend(reversed(list(zip(self.left.targets[a], self.right.targets[b]))))

    def pair_remaining(self, left: Sequence[str], right: Sequence[str]) -> None:
        a = [name for name in left if name not in self.pairs]
        b = [name for name in right if name not in self.right_paired]
        for i, j in _lcs([self.left.shape(n) for n in a], [self.right.shape(n) for n in b]):
            self.pair(a[i], b[j])

    def keys(self, graph: _Graph, *, right: bool) -> dict[str, str]:
        if right:
            matched = {b: a for a, b in self.pairs.items()}
        else:
            matched = {a: a for a in self.pairs}
        left_order = self.left.reachable + [
            n for n in self.left.blocks if n not in self.left.reachable]
        shared = {n: f"b{i}" for i, n in enumerate(left_order) if n in self.pairs}
        order = graph.reachable + [n for n in graph.blocks if n not in graph.reachable]
        side = "hol" if right else "py"
        return {n: shared[matched[n]] if n in matched else f"{side}:b{i}"
                for i, n in enumerate(order)}


def _match_blocks(left: list[_Block], right: list[_Block]) -> _CFGMatch:
    match = _CFGMatch(_Graph.read(left), _Graph.read(right))
    match.walk()
    match.pair_remaining(match.left.reachable, match.right.reachable)
    match.pair_remaining(
        [n for n in match.left.blocks if n not in match.left.reachable],
        [n for n in match.right.blocks if n not in match.right.reachable],
    )
    return match


def _label(label: str, blocks: dict[str, str], functions: dict[str, str],
           sections: dict[str, str]) -> str:
    if label in blocks:
        return blocks[label]
    if label in functions:
        return f"fn:{functions[label]}"
    if label in sections:
        return sections[label]
    return f"symbol:{label}"


def _shape(inst: _Instruction) -> tuple[Hashable, ...]:
    operands = tuple((kind, "" if kind == "var" else value) for kind, value in inst.operands)
    return inst.opcode, operands, len(inst.outputs)


@dataclass
class _Alignment:
    pairs: dict[int, int]
    moved: set[int]

    @classmethod
    def read(cls, left: list[_Instruction], right: list[_Instruction]) -> "_Alignment":
        a = [i for i, inst in enumerate(left) if inst.opcode != "nop"]
        b = [j for j, inst in enumerate(right) if inst.opcode != "nop"]
        live = cls.align_instructions([left[i] for i in a], [right[j] for j in b])
        pairs = {a[i]: b[j] for i, j in live.pairs.items()}

        def nops(code: list[_Instruction]) -> dict[int, list[int]]:
            following = len(code)
            result = defaultdict(list)
            for index in reversed(range(len(code))):
                if code[index].opcode == "nop":
                    result[following].append(index)
                else:
                    following = index
            return result

        before, after = nops(left), nops(right)
        for i, j in [*pairs.items(), (len(left), len(right))]:
            pairs.update(zip(reversed(before[i]), reversed(after[j])))
        return cls(pairs, {a[i] for i in live.moved})

    @classmethod
    def align_instructions(cls, left: list[_Instruction], right: list[_Instruction]) -> "_Alignment":
        a, b = [_shape(i) for i in left], [_shape(i) for i in right]
        common = _lcs(a, b)
        pairs = dict(common)
        used = set(pairs.values())
        unmatched: dict[Hashable, deque[int]] = defaultdict(deque)
        for j, key in enumerate(b):
            if j not in used:
                unmatched[key].append(j)
        moved = set()
        for i, key in enumerate(a):
            if i not in pairs and unmatched[key]:
                j = unmatched[key].popleft()
                pairs[i] = j
                used.add(j)
                moved.add(i)
        previous_i = previous_j = -1
        for end_i, end_j in [*common, (len(a), len(b))]:
            gap_i = [i for i in range(previous_i + 1, end_i) if i not in pairs]
            gap_j = [j for j in range(previous_j + 1, end_j) if j not in used]
            weak = _lcs([(left[i].opcode, len(left[i].outputs)) for i in gap_i],
                        [(right[j].opcode, len(right[j].outputs)) for j in gap_j])
            prev_k = prev_l = -1
            for k, l in [*weak, (len(gap_i), len(gap_j))]:
                ai, bj = gap_i[prev_k + 1:k], gap_j[prev_l + 1:l]
                if len(ai) == len(bj):
                    pairs.update(zip(ai, bj))
                if k < len(gap_i):
                    pairs[gap_i[k]] = gap_j[l]
                prev_k, prev_l = k, l
            previous_i, previous_j = end_i, end_j
        return cls(pairs, moved)


def _partially_normalize(block: _Block, labels: dict[str, str], fn_keys: dict[str, str],
                         sections: dict[str, str],
                         branches: dict[str, str]) -> list[_Instruction]:
    return [
        _Instruction(i.opcode, tuple(
            (kind, int(value) % WORD) if kind == "lit" else
            (kind, _label(str(value), branches if i.opcode in {"jmp", "jnz", "djmp"}
                          else labels, fn_keys, sections)) if kind == "label" else
            (kind, value)
            for kind, value in i.operands
        ), i.outputs)
        for i in block.instructions
    ]


def _instruction_change(a: _Instruction, b: _Instruction, *, moved: bool) -> str:
    if (a.opcode == b.opcode and a.opcode in COMMUTATIVE and len(a.operands) == 2 and
        a.operands != b.operands and a.operands == b.operands[::-1] and a.outputs == b.outputs):
        return "mirrored-commutative"
    if a != b and _shape(a) == _shape(b):
        return "names-only"
    if moved:
        return "moved" if a == b else "moved-and-changed"
    return "changed"


@dataclass(frozen=True)
class _Row:
    unit: str
    function: str
    position: int
    kind: str
    block: str
    python_index: int | None
    other_index: int | None
    python: _Instruction | None
    other: _Instruction | None
    fact: str = ""
    allocator: str = ""
    first_seen: str = "new"

    @property
    def occurrence(self) -> tuple[str, str, str, str, str]:
        return self.function, self.block, self.kind, self.group, self.allocator

    @property
    def group(self) -> str:
        if self.fact:
            return self.fact
        names: dict[str, str] = {}

        def rename(i: _Instruction | None) -> str:
            if i is None:
                return "<absent>"
            def var(name: str) -> str:
                return names.setdefault(name, f"v{len(names)}")
            return _Instruction(
                i.opcode,
                tuple((kind, var(str(value)) if kind == "var" else value)
                      for kind, value in i.operands),
                tuple(var(out) for out in i.outputs),
            ).display()
        return f"{rename(self.python)} / {rename(self.other)}"


@dataclass
class _BlockComparison:
    key: str
    left: list[_Instruction]
    right: list[_Instruction]
    alignment: _Alignment

    def names(self, *, right: bool) -> dict[str, str]:
        code = self.right if right else self.left
        pairs = (dict((b, a) for a, b in self.alignment.pairs.items())
                 if right else self.alignment.pairs)
        names = {}
        for index, inst in enumerate(code):
            site = ((pairs[index] if right else index) if index in pairs
                    else f"{'hol' if right else 'py'}{index}")
            for j, output in enumerate(inst.outputs):
                names.setdefault(output, f"v:{self.key}:{site}:{j}")
        return names


@dataclass
class _FunctionComparison:
    unit: str
    fn: str
    position: int
    match: _CFGMatch
    left_keys: dict[str, str]
    right_keys: dict[str, str]
    samples: dict[str, tuple[list[str], list[str]]]
    blocks: list[_BlockComparison]
    python_data: list[_Section]
    other_data: list[_Section]
    left_fn_keys: dict[str, str]
    right_fn_keys: dict[str, str]

    @classmethod
    def read(cls, unit: str, fn: str, position: int, match: _CFGMatch,
             python_data: list[_Section], other_data: list[_Section],
             left_fn_keys: dict[str, str], right_fn_keys: dict[str, str]) -> "_FunctionComparison":
        left_keys, right_keys = match.keys(match.left, right=False), match.keys(match.right, right=True)
        data_left = {s.name: f"data:{i}" for i, s in enumerate(python_data)}
        data_right = {s.name: f"data:{i}" for i, s in enumerate(other_data)}
        left_branches = match.left.branch_keys(left_keys, set(match.pairs))
        right_branches = match.right.branch_keys(right_keys, match.right_paired)
        blocks = []
        for a, b in match.pairs.items():
            key = left_keys[a]
            x = _partially_normalize(match.left.blocks[a], left_keys, left_fn_keys, data_left, left_branches)
            y = _partially_normalize(match.right.blocks[b], right_keys, right_fn_keys, data_right, right_branches)
            blocks.append(_BlockComparison(key, x, y, _Alignment.read(x, y)))
        return cls(unit, fn, position, match, left_keys, right_keys, {}, blocks,
                   python_data, other_data, left_fn_keys, right_fn_keys)

    def _fact(self, kind: str, block: str, text: str) -> _Row:
        return _Row(self.unit, self.fn, self.position, kind, block, None, None, None, None, text)

    def _names(self, *, right: bool) -> dict[str, str]:
        names = {}
        for block in self.blocks:
            for var, site in block.names(right=right).items():
                names.setdefault(var, site)
        graph = self.match.right if right else self.match.left
        keys = self.right_keys if right else self.left_keys
        for name, block in graph.blocks.items():
            for index, inst in enumerate(block.instructions):
                for output, var in enumerate(inst.outputs):
                    names.setdefault(var, f"v:{keys[name]}:{index}:{output}")
        return names

    @staticmethod
    def _normalized(code: list[_Instruction], names: dict[str, str]) -> list[_Instruction]:
        def var(n: str) -> str:
            return names.setdefault(n, f"unbound:{len(names)}")
        return [_Instruction(i.opcode,
                tuple((k, var(str(v)) if k == "var" else v) for k, v in i.operands),
                tuple(var(out) for out in i.outputs)) for i in code]

    def rows(self, allocator: dict[str, dict[str, dict[int, str]]]) -> Iterator[_Row]:
        left, right = self.match.left, self.match.right
        a = [self.left_keys[n] for n in left.blocks if n in self.match.pairs]
        b = [self.right_keys[n] for n in right.blocks if n in self.match.right_paired]
        if a != b:
            yield self._fact("block-list-order", "-", "matched blocks appear in a different list order")
        if len(left.blocks) != len(right.blocks):
            yield self._fact("block-count", "-", f"{len(left.blocks)} / {len(right.blocks)} blocks")
        left_names, right_names = self._names(right=False), self._names(right=True)
        for side, graph, pairs, keys, fn_keys, data, names in (
            ("python", left, set(self.match.pairs), self.left_keys, self.left_fn_keys, self.python_data, left_names),
            ("other", right, self.match.right_paired, self.right_keys, self.right_fn_keys, self.other_data, right_names),
        ):
            for name in graph.blocks:
                if name in pairs:
                    continue
                key = keys[name]
                sections = {s.name: f"data:{i}" for i, s in enumerate(data)}
                code = self._normalized(
                    _partially_normalize(graph.blocks[name], keys, fn_keys, sections, keys), names)
                sample = [i.display() for i in code]
                self.samples[key] = (sample, []) if side == "python" else ([], sample)
                reach = "reachable" if name in graph.reachable else "unreachable"
                yield self._fact("extra-block", key, f"{side} has an extra {reach} block")
        for block in self.blocks:
            a = self._normalized(block.left, left_names)
            b = self._normalized(block.right, right_names)
            self.samples[block.key] = [i.display() for i in a], [i.display() for i in b]
            nop_only = ([i for i in a if i.opcode != "nop"] ==
                        [i for i in b if i.opcode != "nop"])
            aligned = block.alignment.pairs
            other_matched = set(aligned.values())
            for i, x in enumerate(a):
                j = aligned.get(i)
                y = b[j] if j is not None else None
                moved = i in block.alignment.moved
                if y is None:
                    kind = "nop-only" if nop_only and x.opcode == "nop" else "python-only"
                elif moved or x != y:
                    kind = _instruction_change(x, y, moved=moved)
                else:
                    continue
                tag = allocator["python"].get(block.key, {}).get(i, "") or (
                    allocator["other"].get(block.key, {}).get(j, "") if j is not None else "")
                yield _Row(self.unit, self.fn, self.position, kind, block.key, i, j, x, y, allocator=tag)
            for j, y in enumerate(b):
                if j not in other_matched:
                    tag = allocator["other"].get(block.key, {}).get(j, "")
                    kind = "nop-only" if nop_only and y.opcode == "nop" else "other-only"
                    yield _Row(self.unit, self.fn, self.position, kind, block.key,
                               None, j, None, y, allocator=tag)


def _units(path: Path) -> dict[str, _Unit] | None:
    if path.suffix == ".gz":
        with gzip.open(path, "rt", encoding="utf-8") as f:
            data = json.load(f)
    else:
        data = json.loads(path.read_text())
    if isinstance(data, dict):
        return _read_units(data["events"]) if data["complete"] else None
    return _read_units(data)


def _files(directory: Path) -> dict[str, Path]:
    return {p.name.split(".", 1)[0]: p for p in directory.glob("*.json*")}


def _display(inst: _Instruction | None) -> str:
    if inst is None:
        return ""
    if inst.opcode == "data" and inst.operands[0][0] == "bytes":
        raw = bytes.fromhex(str(inst.operands[0][1]))
        return f"data bytes len={len(raw)} sha256={hashlib.sha256(raw).hexdigest()}"
    return inst.display()


def _main_registry(manifest: Path) -> dict[str, str]:
    text = (ROOT / "bytecode/native/compilerNativeParity.sml").read_text()
    paths = text.split("val decoder_divergent = [", 1)[1].split("]", 1)[0]
    names = {Path(line.strip().strip(",").strip('"')).stem
             for line in paths.splitlines() if line.strip()}
    with manifest.open() as f:
        return {contract: "decode-guards" for contract, source in csv.reader(f, delimiter="\t")
                if Path(source).name in names}


def _same_bytes(log: Path | None) -> set[str]:
    if log is None:
        return set()
    return {line.split()[1] for line in log.read_text().splitlines() if line.startswith("PASS ")}


def _escape_sites(unit: _Unit, key: str, labels: dict[str, str]) -> dict[str, dict[int, str]]:
    blocks = unit.positions[5].functions.get(key, [])
    escapes = unit.escapes.get(key, [])
    changed = {}
    for b, block in enumerate(blocks):
        sites = {}
        for i, inst in enumerate(block.instructions):
            if inst.opcode == "alloca" and inst.operands == (("lit", 0),):
                sites[i] = "allocator:zero-size"
            elif escapes and escapes[b][i]:
                sites[i] = "allocator:two-escaping-pointers"
        if block.name in labels and sites:
            changed[labels[block.name]] = sites
    return changed


@dataclass
class _Boundary:
    unit: str
    position: int
    first: _Unit
    second: _Unit
    first_keys: dict[str, str]
    second_keys: dict[str, str]

    def comparisons(self) -> Iterator[_FunctionComparison]:
        a, b = self.first.positions[self.position], self.second.positions[self.position]
        left_fns = {self.first_keys[n]: n for n in a.functions}
        right_fns = {self.second_keys[n]: n for n in b.functions}
        for fn in sorted(left_fns.keys() | right_fns.keys()):
            left = a.functions.get(left_fns.get(fn, ""), [])
            right = b.functions.get(right_fns.get(fn, ""), [])
            yield _FunctionComparison.read(
                self.unit, fn, self.position, _match_blocks(left, right), a.sections, b.sections,
                self.first_keys, self.second_keys)

    def data(self, comparisons: list[_FunctionComparison]) -> Iterator[_Row]:
        a, b = self.first.positions[self.position], self.second.positions[self.position]
        left_labels = {n: f"{c.fn}:{key}" for c in comparisons for n, key in c.left_keys.items()}
        right_labels = {n: f"{c.fn}:{key}" for c in comparisons for n, key in c.right_keys.items()}
        left_sections = {section.name: f"data:{i}" for i, section in enumerate(a.sections)}
        right_sections = {section.name: f"data:{i}" for i, section in enumerate(b.sections)}

        def data_item(value: Atom | None, *, right: bool) -> _Instruction | None:
            if value is None:
                return None
            kind, item = value
            if kind == "label":
                item = _label(str(item), right_labels, self.second_keys, right_sections) if right else (
                    _label(str(item), left_labels, self.first_keys, left_sections))
            return _Instruction("data", ((kind, item),), ())

        for i, (l, r) in enumerate(zip_longest(a.sections, b.sections)):
            tag = "runtime-embedded" if l and r and l.name == r.name == "runtime_begin" else ""
            empty = _Section("", ())
            for n, (x, y) in enumerate(zip_longest((l or empty).items, (r or empty).items)):
                p, q = data_item(x, right=False), data_item(y, right=True)
                if p != q:
                    yield _Row(self.unit, "<data>", self.position, "data", f"d{i}", n, n,
                               p, q, "embedded runtime differs" if tag else f"data item {n} differs")
            if (l is None or r is None) and not ((l or r).items):
                yield _Row(self.unit, "<data>", self.position, "data", f"d{i}", None, None,
                           None, None, "empty data section missing")


def _compare(first: dict[str, _Unit], second: dict[str, _Unit]) -> Iterator[
    tuple[_Row, list[str], list[str]]
]:
    for unit, left in first.items():
        right = second[unit]
        common = left.names & right.names
        left_keys, right_keys = left.function_keys(common), right.function_keys(common)
        previous = set()
        for pos in range(len(POSITIONS)):
            current = set()
            boundary = _Boundary(unit, pos, left, right, left_keys, right_keys)
            comparisons = list(boundary.comparisons())
            for cmp in comparisons:
                allocator: dict[str, dict[str, dict[int, str]]] = {"python": {}, "other": {}}
                if pos == 6:
                    lf = next((n for n, key in left_keys.items() if key == cmp.fn), "")
                    rf = next((n for n, key in right_keys.items() if key == cmp.fn), "")
                    allocator["python"] = _escape_sites(left, lf, cmp.left_keys)
                    allocator["other"] = _escape_sites(right, rf, cmp.right_keys)
                for row in cmp.rows(allocator):
                    current.add(row.occurrence)
                    if row.occurrence in previous:
                        row = replace(row, first_seen="carried")
                    x, y = cmp.samples.get(row.block, ([], []))
                    if row.block == "-":
                        x = [str([cmp.left_keys[n] for n in cmp.match.left.blocks])]
                        y = [str([cmp.right_keys[n] for n in cmp.match.right.blocks])]
                        yield row, x, y
                    else:
                        yield row, x, y
            for row in boundary.data(comparisons):
                current.add(row.occurrence)
                if row.occurrence in previous:
                    row = replace(row, first_seen="carried")
                yield row, [_display(row.python)], [_display(row.other)]
            previous = current


@dataclass
class _Group:
    ordinal: int
    contracts: set[str] = field(default_factory=set)
    final_byte_matches: set[str] = field(default_factory=set)
    tags: set[str] = field(default_factory=set)
    new_contracts: set[str] = field(default_factory=set)


def _excerpt(block: list[str], index: int | None) -> list[str]:
    if index is None:
        return block[:12] + ([f"... {len(block) - 12} more instructions"] if len(block) > 12 else [])
    start, end = max(0, index - 3), min(len(block), index + 4)
    return ([f"... {start} earlier instructions"] if start else []) + block[start:end] + (
        [f"... {len(block) - end} later instructions"] if end < len(block) else [])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("python", type=Path)
    parser.add_argument("other", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--seed", type=Path)
    parser.add_argument("--main-manifest", type=Path)
    parser.add_argument("--byte-log", type=Path)
    parser.add_argument("--self", action="store_true", help="also check Python dumps against themselves")
    args = parser.parse_args()
    python, other = _files(args.python), _files(args.other)
    seed = _files(args.seed) if args.seed else {}
    passes = _same_bytes(args.byte_log)
    registry = {key: row.reason for key, row in known_mismatches().items()}
    if args.main_manifest:
        registry.update(_main_registry(args.main_manifest))
    args.output.mkdir(parents=True, exist_ok=True)
    groups: dict[tuple[int, str, str], _Group] = {}
    coverage: Counter[str] = Counter()
    finals: set[str] = set()
    no_output = []
    names_only: Counter[tuple[str, str, str, int, str, int | None]] = Counter()
    nop_contracts: dict[tuple[str, int], set[str]] = defaultdict(set)
    nop_blocks: dict[tuple[str, int], set[tuple[str, str, str]]] = defaultdict(set)
    nop_directions: Counter[tuple[str, int, str]] = Counter()
    with (
        (args.output / "hits.tsv").open("w") as out,
        (args.output / "samples.jsonl").open("w") as samples,
    ):
        hits = csv.writer(out, delimiter="\t", lineterminator="\n")
        hits.writerow(["group", "contract", "unit", "function", "position", "pass", "kind", "block",
                       "python index", "other index", "python", "other", "first_seen", "tags"])
        for name in sorted(python.keys() & other.keys()):
            first = _units(python[name])
            assert first is not None
            if args.self:
                coverage["self_hits"] += sum(1 for _ in _compare(first, first))
            second = _units(other[name])
            if second is None:
                no_output.append(name)
                continue
            unstable = set()
            if name in seed:
                alternative = _units(seed[name])
                assert alternative is not None
                unstable = {(r.unit, r.position) for r, _, _ in _compare(first, alternative)}
            coverage["compared"] += 1
            diff = list(_compare(first, second))
            runtime_differs = any(r.unit == "runtime" for r, _, _ in diff)
            earlier: dict[tuple[str, str, int, str], int] = {}
            for row, x, y in diff:
                slot = (row.unit, row.function, row.position, row.block)
                if row.kind == "names-only":
                    parent = earlier.get(slot)
                    names_only[(name, *slot, parent)] += 1
                    coverage["names_only_rows"] += 1
                    hits.writerow([parent, name, row.unit, row.function, f"{row.position:02}",
                                   POSITIONS[row.position], row.kind, row.block, row.python_index,
                                   row.other_index, _display(row.python), _display(row.other),
                                   row.first_seen, "names-only"])
                    continue
                tags = []
                if name in registry:
                    tags.append("expected:" + registry[name])
                if (row.unit, row.position) in unstable:
                    tags.append("unstable")
                if row.allocator:
                    tags.append(row.allocator)
                if row.fact == "embedded runtime differs" and runtime_differs:
                    tags.append("deploy-data")
                if row.kind == "nop-only":
                    nop_contracts[row.unit, row.position].add(name)
                    nop_blocks[row.unit, row.position].add((name, row.function, row.block))
                    nop_directions[row.unit, row.position, "python" if row.python else "other"] += 1
                key = row.position, row.kind, row.group
                if key not in groups:
                    groups[key] = _Group(len(groups) + 1)
                    sample = (groups[key].ordinal, name, row.unit, row.function, row.block,
                              _excerpt(x, row.python_index), _excerpt(y, row.other_index))
                    print(json.dumps(sample, separators=(",", ":")), file=samples)
                group = groups[key]
                if row.kind in {"moved", "moved-and-changed", "python-only", "other-only"}:
                    earlier[slot] = group.ordinal
                group.contracts.add(name)
                group.tags.update(tags or ("unexplained",))
                if row.first_seen == "new":
                    group.new_contracts.add(name)
                if row.position == 12 and name in passes:
                    group.final_byte_matches.add(name)
                    finals.add(name)
                coverage[f"{row.first_seen}_rows"] += 1
                hits.writerow([group.ordinal, name, row.unit, row.function, f"{row.position:02}",
                               POSITIONS[row.position], row.kind, row.block, row.python_index,
                               row.other_index, _display(row.python), _display(row.other),
                               row.first_seen, ",".join(tags) or "unexplained"])
    columns = ["group", "position", "pass", "kind", "normalized instruction pair or block fact",
               "contracts", "new contracts", "tags", "final equal bytes contracts"]
    with (args.output / "summary.tsv").open("w") as out:
        summary = csv.writer(out, delimiter="\t", lineterminator="\n")
        summary.writerow(columns)
        for (position, kind, description), group in sorted(groups.items()):
            summary.writerow([group.ordinal, f"{position:02}", POSITIONS[position], kind, description,
                              len(group.contracts), len(group.new_contracts),
                              ",".join(sorted(group.tags)), len(group.final_byte_matches)])
    with (args.output / "names-only.tsv").open("w") as out:
        counts = csv.writer(out, delimiter="\t", lineterminator="\n")
        counts.writerow(["contract", "unit", "function", "position", "block",
                         "preceding move or insertion group", "rows"])
        for (name, unit, fn, pos, block, parent), count in names_only.items():
            counts.writerow([name, unit, fn, f"{pos:02}", block, parent, count])
    with (args.output / "nop-only.tsv").open("w") as out:
        counts = csv.writer(out, delimiter="\t", lineterminator="\n")
        counts.writerow(["unit", "position", "pass", "contracts", "blocks", "python NOPs", "other NOPs"])
        for unit in ("runtime", "deploy"):
            for pos, name in enumerate(POSITIONS):
                counts.writerow([unit, f"{pos:02}", name, len(nop_contracts[unit, pos]),
                                 len(nop_blocks[unit, pos]), nop_directions[unit, pos, "python"],
                                 nop_directions[unit, pos, "other"]])
    (args.output / "hol-no-output.txt").write_text("".join(f"{name}\n" for name in no_output))
    (args.output / "python-only.txt").write_text(
        "".join(f"{name}\n" for name in sorted(python.keys() - other.keys())))
    coverage.update(python=len(python), other=len(other), other_no_output=len(no_output),
                    byte_pass=len(passes), final_ir_diff_with_byte_pass=len(finals),
                    groups=len(groups), unit_positions=coverage["compared"] * 2 * len(POSITIONS))
    (args.output / "coverage.json").write_text(json.dumps(dict(coverage), indent=2) + "\n")


if __name__ == "__main__":
    main()
