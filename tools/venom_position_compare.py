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
from itertools import chain, zip_longest
from pathlib import Path

from native_export_parity import ROOT, classify, known_mismatches, outcome

__all__ = ["main"]

POSITIONS = (
    "codegen", "global SimplifyCFG", "DretDesugar", "function input",
    "MakeSSA", "LowerDload", "ConcretizeMemLoc", "FmpLowering",
    "MakeSSA", "SimplifyCFG", "SingleUseExpansion", "DFT", "CFGNormalization",
)
WORD = 1 << 256
COMMUTATIVE = {"add", "mul", "smul", "and", "or", "xor", "eq"}
PARAMETERS = {"param", "retpc_param", "fmp_param"}
UNIT_POSITIONS = (0, 1, 2, 3, 12)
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
    def read(cls, entry: str, events: list, *, hol: bool) -> "_Unit":
        unit = cls(entry, {}, {})
        per_function: Counter[str] = Counter()
        unit_positions = iter(UNIT_POSITIONS)
        walk_end = {}
        for event in events:
            if len(event) == 4:
                position, event_entry, functions, sections = event
                expected = next(unit_positions, None)
                if position != expected:
                    raise ValueError(f"{entry}: expected unit position {expected}, got {position}")
                if event_entry != entry:
                    raise ValueError(f"{entry}: entry changed to {event_entry} at position {position}")
                code = {name: _blocks(blocks, hol=hol) for name, blocks in functions}
                if len(code) != len(functions):
                    raise ValueError(f"{entry}: duplicate function at position {position}")
                unit.positions[position] = _Position(
                    code,
                    [_Section(name, tuple(map(tuple, items))) for name, items in sections],
                )
            else:
                name, blocks, *tags = event
                if 3 not in unit.positions or 12 in unit.positions:
                    raise ValueError(f"{entry}: function {name} outside the walk")
                if tags:
                    (unit.escapes[name],) = tags
                per_function[name] += 1
                position = per_function[name] + 3
                if position == 12:
                    walk_end[name] = _blocks(blocks, hol=hol)
                elif position < 12:
                    state = unit.positions.setdefault(
                        position, _Position({}, unit.positions[3].sections))
                    state.functions[name] = _blocks(blocks, hol=hol)
                else:
                    raise ValueError(f"{entry}: extra snapshot of function {name}")
        if set(unit.positions) != set(range(len(POSITIONS))):
            raise ValueError(f"{entry}: incomplete positions {sorted(unit.positions)}")
        if (set(per_function.values()) != {9}
                or per_function.keys() != unit.positions[3].functions.keys()):
            raise ValueError(f"{entry}: incomplete function walk {dict(per_function)}")
        if walk_end != unit.positions[12].functions:
            raise ValueError(f"{entry}: final unit differs from the final function snapshots")
        if unit.positions[3].sections != unit.positions[12].sections:
            raise ValueError(f"{entry}: data changed during the function walk")
        unit.postorder = {name: index for index, name in enumerate(per_function)}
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


def _read_block(name: str, instructions: list, *, implicit_slots: bool) -> _Block:
    code = []
    slot = 0
    for opcode, operands, outputs in instructions:
        args = tuple(map(tuple, operands))
        if implicit_slots and opcode in PARAMETERS:
            # Python's parameter order supplies HOL's explicit slot. FmpPrune
            # shifts the return PC's slot when it removes FMP_PARAM.
            if not args:
                args = (("lit", slot),)
            slot += 1
        code.append(_Instruction(opcode, args, tuple(outputs)))
    return _Block(name, tuple(code))


def _blocks(blocks: list, *, hol: bool) -> list[_Block]:
    seen: set[str] = set()
    result = []
    for index, (name, instructions) in enumerate(blocks):
        if name in seen:
            raise ValueError(f"duplicate block label {name}")
        seen.add(name)
        result.append(_read_block(name, instructions, implicit_slots=not hol and index == 0))
    return result


def _read_units(events: list, *, hol: bool) -> dict[str, _Unit]:
    starts = [i for i, event in enumerate(events) if len(event) == 4 and event[0] == 0]
    if len(starts) != 2 or starts[0] != 0:
        raise ValueError(f"expected runtime and deploy starts, got {starts}")
    runtime, deploy = starts
    return {
        "runtime": _Unit.read(events[runtime][1], events[runtime:deploy], hol=hol),
        "deploy": _Unit.read(events[deploy][1], events[deploy:], hol=hol),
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

        def block_order(cfg: _Graph) -> list[str]:
            return cfg.reachable + [n for n in cfg.blocks if n not in cfg.reachable]

        left_order = block_order(self.left)
        shared = {n: f"b{i}" for i, n in enumerate(left_order) if n in self.pairs}
        order = block_order(graph)
        side = "hol" if right else "py"
        return {n: shared[matched[n]] if n in matched else f"{side}:b{i}"
                for i, n in enumerate(order)}


def _match_blocks(left: list[_Block], right: list[_Block]) -> _CFGMatch:
    match = _CFGMatch(_Graph.read(left), _Graph.read(right))
    match.walk()
    match.pair_remaining(match.left.reachable, match.right.reachable)
    left_reachable = set(match.left.reachable)
    right_reachable = set(match.right.reachable)
    match.pair_remaining(
        [n for n in match.left.blocks if n not in left_reachable],
        [n for n in match.right.blocks if n not in right_reachable],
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
        if len(a) == len(left) and len(b) == len(right):
            return cls.align_instructions(left, right)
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
    code = []
    for inst in block.instructions:
        operands: list[Atom] = []
        for kind, value in inst.operands:
            if kind == "lit" and inst.opcode not in PARAMETERS:
                value = int(value) % WORD
            elif kind == "label":
                label_keys = branches if inst.opcode in {"jmp", "jnz", "djmp"} else labels
                value = _label(str(value), label_keys, fn_keys, sections)
            operands.append((kind, value))
        code.append(_Instruction(inst.opcode, tuple(operands), inst.outputs))
    return code


def _rename_variables(code: list[_Instruction], names: dict[str, str]) -> list[_Instruction]:
    def var(name: str) -> str:
        return names.get(name, f"free:{name}")

    return [
        _Instruction(inst.opcode,
                     tuple((kind, var(str(value)) if kind == "var" else value)
                           for kind, value in inst.operands),
                     tuple(var(output) for output in inst.outputs))
        for inst in code
    ]


@dataclass(frozen=True)
class _OrderedCut:
    entry: str
    functions: tuple[tuple[_Block, ...], ...]
    sections: tuple[_Section, ...]

    @classmethod
    def read(cls, entry: str, position: _Position, order: dict[str, list[_Block]]) -> "_OrderedCut":
        functions = {name: str(index) for index, name in enumerate(order)}
        sections = {section.name: f"data:{index}" for index, section in enumerate(position.sections)}
        blocks = {
            name: {block.name: f"block:{index}:{i}" for i, block in enumerate(position.functions[name])}
            for index, name in enumerate(order)
        }
        occurrences = Counter(label for labels in blocks.values() for label in labels)
        global_blocks = {label: key for labels in blocks.values() for label, key in labels.items()
                         if occurrences[label] == 1}
        code = []
        for name, keys in blocks.items():
            function = position.functions[name]
            variables: dict[str, str] = {}
            for block in function:
                for inst in block.instructions:
                    for output in inst.outputs:
                        variables.setdefault(output, f"v:{len(variables)}")
            labels = global_blocks | keys
            code.append(tuple(
                _Block(keys[block.name], tuple(_rename_variables(
                    _partially_normalize(block, labels, functions, sections, keys), variables)))
                for block in function
            ))
        data = tuple(
            _Section(sections[section.name], tuple(
                (kind, _label(str(value), global_blocks, functions, sections)
                 if kind == "label" else value)
                for kind, value in section.items
            ))
            for section in position.sections
        )
        return cls(_label(entry, {}, functions, {}), tuple(code), data)


def _instruction_change(a: _Instruction, b: _Instruction, *, moved: bool) -> str:
    if (a.opcode == b.opcode and a.opcode in COMMUTATIVE and len(a.operands) == 2 and
        a.operands != b.operands and a.operands == b.operands[::-1] and a.outputs == b.outputs):
        return "mirrored-commutative"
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
        if right:
            code = self.right
            side = "hol"
            left_indices = {b: a for a, b in self.alignment.pairs.items()}
        else:
            code = self.left
            side = "py"
            left_indices = {a: a for a in self.alignment.pairs}
        names = {}
        for index, inst in enumerate(code):
            left_index = left_indices.get(index)
            site = left_index if left_index is not None else f"{side}{index}"
            for j, output in enumerate(inst.outputs):
                names.setdefault(output, f"v:{self.key}:{site}:{j}")
        return names


@dataclass(frozen=True)
class _AllocationSites:
    python: dict[str, dict[int, str]] = field(default_factory=dict)
    other: dict[str, dict[int, str]] = field(default_factory=dict)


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

    def rows(self, allocator: _AllocationSites) -> Iterator[_Row]:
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
                code = _rename_variables(
                    _partially_normalize(graph.blocks[name], keys, fn_keys, sections, keys), names)
                sample = [i.display() for i in code]
                self.samples[key] = (sample, []) if side == "python" else ([], sample)
                reach = "reachable" if name in graph.reachable else "unreachable"
                yield self._fact("extra-block", key, f"{side} has an extra {reach} block")
        for block in self.blocks:
            a = _rename_variables(block.left, left_names)
            b = _rename_variables(block.right, right_names)
            self.samples[block.key] = [i.display() for i in a], [i.display() for i in b]
            nop_only = ([i for i in a if i.opcode != "nop"] ==
                        [i for i in b if i.opcode != "nop"])
            aligned = block.alignment.pairs
            other_matched = set(aligned.values())
            left_tags = allocator.python.get(block.key, {})
            right_tags = allocator.other.get(block.key, {})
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
                tag = left_tags.get(i, "") or (right_tags.get(j, "") if j is not None else "")
                yield _Row(self.unit, self.fn, self.position, kind, block.key, i, j, x, y, allocator=tag)
            for j, y in enumerate(b):
                if j not in other_matched:
                    tag = right_tags.get(j, "")
                    kind = "nop-only" if nop_only and y.opcode == "nop" else "other-only"
                    yield _Row(self.unit, self.fn, self.position, kind, block.key,
                               None, j, None, y, allocator=tag)


def _units(path: Path, *, hol: bool) -> dict[str, _Unit] | None:
    opener = gzip.open if path.suffix == ".gz" else open
    try:
        with opener(path, "rt", encoding="utf-8") as f:
            data = json.load(f)
        match data:
            case {"complete": True, "events": list(events)} if hol:
                return _read_units(events, hol=True)
            case {"complete": False, "events": list()} if hol:
                return None
            case list(events) if not hol:
                return _read_units(events, hol=False)
        raise ValueError(f"expected a {'native trace envelope' if hol else 'Python event list'}")
    except ValueError as e:
        raise SystemExit(f"{path}: {e}") from e


def _files(directory: Path) -> dict[str, Path]:
    paths = {}
    for path in chain(directory.glob("*.json"), directory.glob("*.json.gz")):
        if not path.is_file():
            continue
        name = path.name.removesuffix(".gz").removesuffix(".json")
        if name in paths:
            raise SystemExit(f"Ambiguous trace for {name} in {directory}")
        paths[name] = path
    return paths


def _require_python_traces(paths: dict[str, Path], selected: set[str], label: str) -> None:
    missing = selected - paths.keys()
    if missing:
        examples = ", ".join(sorted(missing)[:5])
        raise SystemExit(f"{label} missing {len(missing)} selected traces, including {examples}")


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


@dataclass
class _ByteLog:
    matches: set[str] = field(default_factory=set)
    accepted_without_output: set[str] = field(default_factory=set)

    @classmethod
    def read(cls, log: Path | None) -> "_ByteLog":
        result = cls()
        if log is None:
            return result
        known = known_mismatches()
        for line in log.read_text().splitlines():
            if not line.startswith(("PASS ", "REJECT ", "FAIL ")):
                continue
            contract, verdict, detail = classify(line)
            if line.startswith("PASS "):
                result.matches.add(contract)
            expected = known.get(contract)
            if verdict == "rejected" or (
                verdict == "mismatch" and expected is not None
                and outcome(detail) == expected.outcome == "none"
            ):
                result.accepted_without_output.add(contract)
        return result


def _escape_sites(unit: _Unit, key: str, labels: dict[str, str]) -> dict[str, dict[int, str]]:
    before = unit.positions[5].functions.get(key, [])
    after = {b.name: b for b in unit.positions[6].functions.get(key, [])}
    escapes = unit.escapes.get(key, [])
    changed = {}
    for b, block in enumerate(before):
        if block.name not in labels or block.name not in after:
            continue
        tags = {}
        for i, inst in enumerate(block.instructions):
            if inst.opcode == "alloca" and inst.operands == (("lit", 0),):
                tags[i] = "allocator:zero-size"
            elif escapes and escapes[b][i]:
                tags[i] = "allocator:two-escaping-pointers"
        if not tags:
            continue
        output = after[block.name].instructions
        index_map = _Alignment.read(list(block.instructions), list(output)).pairs
        by_output = {inst.outputs: index for index, inst in enumerate(output) if inst.outputs}
        sites = {}
        for i, tag in tags.items():
            target = index_map.get(i, by_output.get(block.instructions[i].outputs))
            if target is not None:
                sites[target] = tag
        if sites:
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

    def rows(self) -> Iterator[tuple[_Row, list[str], list[str]]]:
        # The per-function snapshots follow the traversal. The context order
        # stays the same through the walk.
        order_position = 3 if 4 <= self.position < 12 else self.position
        rows = self.aligned_rows(order_position)
        first = next(rows, None)
        if first is not None:
            yield first
            yield from rows
            return
        left, right = (
            _OrderedCut.read(unit.entry, unit.positions[self.position],
                             unit.positions[order_position].functions)
            for unit in (self.first, self.second)
        )
        if left != right:
            yield (_Row(self.unit, "-", self.position, "ordered-cut", "-", None, None, None,
                        None, "ordered cut differs after renaming"), [], [])

    def aligned_rows(self, order_position: int) -> Iterator[tuple[_Row, list[str], list[str]]]:
        left_order, right_order = (
            [keys[name] for name in unit.positions[order_position].functions]
            for unit, keys in ((self.first, self.first_keys), (self.second, self.second_keys))
        )
        shared = set(left_order).intersection(right_order)
        if [name for name in left_order if name in shared] != [
            name for name in right_order if name in shared
        ]:
            row = _Row(self.unit, "-", self.position, "function-list-order", "-", None, None,
                       None, None, "matched functions appear in a different list order")
            yield row, [str(left_order)], [str(right_order)]

        comparisons = list(self.comparisons())
        for compare in comparisons:
            sites = _AllocationSites()
            if self.position == 6:
                left = next((n for n, key in self.first_keys.items() if key == compare.fn), "")
                right = next((n for n, key in self.second_keys.items() if key == compare.fn), "")
                sites = _AllocationSites(
                    _escape_sites(self.first, left, compare.left_keys),
                    _escape_sites(self.second, right, compare.right_keys),
                )
            for row in compare.rows(sites):
                if row.block == "-":
                    yield (row, [str([compare.left_keys[n] for n in compare.match.left.blocks])],
                           [str([compare.right_keys[n] for n in compare.match.right.blocks])])
                else:
                    x, y = compare.samples.get(row.block, ([], []))
                    yield row, x, y
        for row in self.data(comparisons):
            yield row, [_display(row.python)], [_display(row.other)]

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
        previous: Counter[tuple[str, str, str, str, str]] = Counter()
        for pos in range(len(POSITIONS)):
            current: Counter[tuple[str, str, str, str, str]] = Counter()
            boundary = _Boundary(unit, pos, left, right, left_keys, right_keys)
            for row, x, y in boundary.rows():
                key = row.occurrence
                current[key] += 1
                if current[key] <= previous[key]:
                    row = replace(row, first_seen="carried")
                yield row, x, y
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
    parser.add_argument("--manifest", type=Path,
                        help="selected contracts (defaults to contracts.tsv beside the Python dumps folder)")
    parser.add_argument("--main-manifest", type=Path)
    parser.add_argument("--byte-log", type=Path)
    parser.add_argument("--allow-export-rejections", action="store_true",
                        help="accept logged frontend rejects and registered NONE results in the full export corpus")
    parser.add_argument("--self", action="store_true", help="also check Python dumps against themselves")
    parser.add_argument("--position", type=int, action="append", choices=range(len(POSITIONS)),
                        help="report only this position (repeatable)")
    parser.add_argument("--contract", action="append", help="compare only this contract ID (repeatable)")
    args = parser.parse_args()
    if args.allow_export_rejections and (not args.byte_log or args.contract):
        parser.error("--allow-export-rejections requires --byte-log and a full corpus")
    manifest = args.manifest or args.python.parent / "contracts.tsv"
    with manifest.open(encoding="utf-8") as f:
        corpus = {contract for contract, _ in csv.reader(f, delimiter="\t")}
    selected = set(args.contract) if args.contract else corpus
    if unknown := selected - corpus:
        parser.error(f"contract IDs absent from {manifest}: {', '.join(sorted(unknown))}")
    python, other = _files(args.python), _files(args.other)
    _require_python_traces(python, selected, "Python")
    seed = _files(args.seed) if args.seed else {}
    if args.seed:
        _require_python_traces(seed, selected, "Alternate Python seed")
    other = {name: other[name] for name in selected & other.keys()}
    if not other:
        parser.error("no Python and other traces share a contract ID")
    byte_log = _ByteLog.read(args.byte_log)
    passes = byte_log.matches & selected
    registry = {key: row.reason for key, row in known_mismatches().items()}
    if args.main_manifest:
        registry.update(_main_registry(args.main_manifest))
    args.output.mkdir(parents=True, exist_ok=True)
    groups: dict[tuple[int, str, str], _Group] = {}
    coverage: Counter[str] = Counter()
    finals: set[str] = set()
    no_output = []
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
        for name in sorted(selected):
            first = _units(python[name], hol=False)
            assert first is not None
            alternative = None
            if args.seed:
                alternative = _units(seed[name], hol=False)
                assert alternative is not None
            if args.self:
                coverage["self_hits"] += sum(1 for _ in _compare(first, first))
            if name not in other:
                continue
            second = _units(other[name], hol=True)
            if second is None:
                no_output.append(name)
                continue
            unstable = set()
            if alternative is not None:
                unstable = {(r.unit, r.position) for r, _, _ in _compare(first, alternative)}
            coverage["compared"] += 1
            diff = list(_compare(first, second))
            runtime_differs = any(r.unit == "runtime" for r, _, _ in diff)
            for row, x, y in diff:
                if args.position is not None and row.position not in args.position:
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
                    left, right = (x, y) if row.kind == "data" else (
                        _excerpt(x, row.python_index), _excerpt(y, row.other_index))
                    sample = (groups[key].ordinal, name, row.unit, row.function, row.block,
                              left, right)
                    print(json.dumps(sample, separators=(",", ":")), file=samples)
                group = groups[key]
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
    with (args.output / "nop-only.tsv").open("w") as out:
        counts = csv.writer(out, delimiter="\t", lineterminator="\n")
        counts.writerow(["unit", "position", "pass", "contracts", "blocks", "python NOPs", "other NOPs"])
        for unit in ("runtime", "deploy"):
            for pos, name in enumerate(POSITIONS):
                if args.position is not None and pos not in args.position:
                    continue
                counts.writerow([unit, f"{pos:02}", name, len(nop_contracts[unit, pos]),
                                 len(nop_blocks[unit, pos]), nop_directions[unit, pos, "python"],
                                 nop_directions[unit, pos, "other"]])
    (args.output / "hol-no-output.txt").write_text("".join(f"{name}\n" for name in no_output))
    missing = selected - other.keys()
    (args.output / "python-only.txt").write_text("".join(f"{name}\n" for name in sorted(missing)))
    coverage.update(python=len(selected), other=len(other), other_no_output=len(no_output),
                    byte_pass=len(passes), final_ir_diff_with_byte_pass=len(finals),
                    groups=len(groups), unit_positions=coverage["compared"] * 2 * len(POSITIONS))
    (args.output / "coverage.json").write_text(json.dumps(dict(coverage), indent=2) + "\n")
    if coverage["self_hits"]:
        raise SystemExit(f"Python self-comparison produced {coverage['self_hits']} hits")
    allowed = byte_log.accepted_without_output if args.allow_export_rejections else set()
    incomplete = set(no_output) - allowed
    if missing or incomplete or not coverage["compared"]:
        raise SystemExit(f"Incomplete HOL comparison: {len(missing)} missing files, "
                         f"{len(incomplete)} unexpected incomplete traces, "
                         f"{coverage['compared']} compared")


if __name__ == "__main__":
    main()
