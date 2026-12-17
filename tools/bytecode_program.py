"""Seeded Vyper source and execution-plan generation shared by both fuzzers."""
from __future__ import annotations

from dataclasses import dataclass
import random
import re

import bytecode_program_bytes as byte_builtins
import bytecode_program_contract as contract
import bytecode_program_defaults as defaults
import bytecode_program_control_flow as control_flow
import bytecode_program_numeric as numeric
import bytecode_program_sequence as sequence
import bytecode_program_shapes as shapes
import bytecode_program_stress as stress


# (name, bits, signed) for the integer types the generator uses.
INTS = [("uint256", 256, False), ("uint8", 8, False), ("uint16", 16, False),
        ("uint64", 64, False), ("uint128", 128, False), ("int256", 256, True),
        ("int128", 128, True), ("int8", 8, True), ("int32", 32, True), ("int200", 200, True)]
INT_TYPES = {name: (bits, signed) for name, bits, signed in INTS}
SCALARS = list(INT_TYPES) + ["bool", "address", "bytes32"]
SARRAY, DARRAY = "uint256[2]", "DynArray[uint256, 3]"
TYPES = SCALARS + [SARRAY, DARRAY]
MAX_AGGREGATE_LEAVES = 32
ABIValue = bool | int | str | list["ABIValue"]
# Generated names (a0, v3, s1, i4, m2) and the non-literal addresses.
VARIABLE = re.compile(r"\b[avsim]\d+\b|msg\.(?:sender|value)|\bself\b")
LEAF = re.compile(r"-?\d+|True|False|0x[0-9a-f]+|empty\(.*\)|\[[-\d, ]*\]|(self\.)?[avsim]\d+|msg\.(?:sender|value)|self")


SNAPSHOT_ARRAY = "DynArray[uint256[2], 3]"
WITNESS_SHAPES = (
    "+", "-", "*", "//", "%", "&", "|", "^",
    "<", "<=", ">", ">=", "==", "!=", "and", "or",
    "min", "max", "unsafe_add", "unsafe_sub", "unsafe_mul",
    "len", "keccak256", "convert",
    "aggregate_field", "aggregate_element", "aggregate_pop", "aggregate_copy",
)


def root_base(text: str) -> str:
    prefix, name = ("self.", text[5:]) if text.startswith("self.") else ("", text)
    return prefix + re.split(r"[.\[]", name, 1)[0]


def is_dynarray(ty: str) -> bool:
    return ty.startswith("DynArray[")


def is_aggregate(ty: str) -> bool:
    return ty not in SCALARS and not ty.startswith("HashMap[")


@dataclass(frozen=True)
class Array:
    element: str
    length: int
    dynamic: bool


def array_info(ty: str) -> Array | None:
    dynamic = re.fullmatch(r"DynArray\[(.*), ([0-9]+)\]", ty)
    if dynamic:
        return Array(dynamic[1], int(dynamic[2]), True)
    static = re.fullmatch(r"(.+)\[([0-9]+)\]", ty)
    return Array(static[1], int(static[2]), False) if static else None


@dataclass(frozen=True)
class Argument:
    name: str
    ty: str
    default: str | None = None

    def declaration(self) -> str:
        default = f" = {self.default}" if self.default is not None else ""
        return f"{self.name}: {self.ty}{default}"


@dataclass(frozen=True)
class Map:
    key: str
    value: str | Map

    @property
    def value_type(self) -> str:
        return self.value.ty if isinstance(self.value, Map) else self.value

    @property
    def ty(self) -> str:
        return f"HashMap[{self.key}, {self.value_type}]"


@dataclass(frozen=True)
class Index:
    text: str
    literal: bool


@dataclass(frozen=True)
class Target:
    text: str
    ty: str
    literal_index: bool = True


@dataclass(frozen=True)
class Iterator:
    text: str
    element: str
    frozen: str | None


@dataclass(frozen=True)
class Write:
    target: str
    value_type: str
    append: bool = False
    container_type: str = ""

    @property
    def base(self) -> str:
        return root_base(self.target)

    def read(self) -> str:
        return f"{self.target}[0]" if self.append else self.target


@dataclass(frozen=True)
class Internal:
    name: str
    args: list[Argument]
    returns: list[str]
    write: Write
    write_bases: frozenset[str]
    expose: int | None = None

    @property
    def read_type(self) -> str:
        if self.write.append:
            return self.write.container_type
        return self.write.value_type

    @property
    def read(self) -> str:
        return self.write.target if is_dynarray(self.read_type) else self.write.read()


class Program:
    """A random program; every expression is generated at a known type."""

    def __init__(self, rng: random.Random):
        self.rng = rng
        self.storage: dict[str, str] = {}
        self.maps: dict[str, Map] = {}
        self.structs: dict[str, list[Argument]] = {}
        self.types = list(TYPES)
        self.internals: list[Internal] = []
        self.lines: list[str] = []
        self.active_writes: set[str] = set()
        self.frozen_roots: frozenset[str] = frozenset()
        self.snapshot_var: str | None = None
        self.witness = ((self.rng.choice(WITNESS_SHAPES), self.rng.random() < 0.5)
                        if self.rng.random() < 0.25 else None)
        self.witness_prefix: list[str] = []
        self.fresh = 0

    def name(self, prefix: str) -> str:
        self.fresh += 1
        return f"{prefix}{self.fresh}"

    def effect_allowed(self, writes: frozenset[str] = frozenset(), *, base: str | None = None,
                       exclude_base: str | None = None) -> bool:
        excluded = self.frozen_roots | ({root_base(exclude_base)} if exclude_base else set())
        if base is not None and root_base(base) in excluded:
            return False
        return all(root_base(write) not in excluded for write in writes)

    def _literal_leaves(self, ty: str) -> int:
        if ty in self.structs:
            return sum(self._literal_leaves(field.ty) for field in self.structs[ty])
        info = array_info(ty)
        return info.length * self._literal_leaves(info.element) if info else 1

    def _base_types(self, budget: int) -> list[str]:
        return SCALARS + [ty for ty in self.structs if self._literal_leaves(ty) <= budget]

    def aggregate_type(self, depth: int = 2, *, budget: int = MAX_AGGREGATE_LEAVES) -> str:
        bases = self._base_types(budget)
        if depth == 0:
            return self.rng.choice(bases)
        ty = (self.rng.choice(bases) if self.rng.random() < 0.55
              else self.aggregate_type(depth - 1, budget=budget))
        capacity = budget // self._literal_leaves(ty)
        if (is_dynarray(ty) or self.rng.random() < 0.45) and budget >= 3:
            if capacity < 3:
                ty = self.aggregate_type(depth - 1, budget=budget // 3)
            return f"DynArray[{ty}, 3]"
        return f"{ty}[{self.rng.randint(1, min(4, capacity))}]"

    def declare_types(self) -> None:
        for index in range(self.rng.randint(1, 3)):
            fields = [Argument("f0", "uint256")] if index == 0 else []
            field_count = self.rng.randint(1, 3) - len(fields)
            for remaining in range(field_count - 1, -1, -1):
                budget = MAX_AGGREGATE_LEAVES - remaining
                budget -= sum(self._literal_leaves(field.ty) for field in fields)
                choices = self._base_types(budget)
                choices.append(self.aggregate_type(budget=budget))
                fields.append(Argument(f"f{len(fields)}", self.rng.choice(choices)))
            name = f"Struct{index + 1}"
            self.structs[name] = fields
            self.lines.append(f"struct {name}:")
            self.lines += [f"    {field.declaration()}" for field in fields]
            self.lines.append("")
            self.types.append(name)
        for _ in range(self.rng.randint(2, 4)):
            ty = self.aggregate_type()
            if ty not in self.types:
                self.types.append(ty)

    def parts(self, base: str, ty: str, depth: int = 3) -> list[Target]:
        out = [Target(base, ty)]
        if depth == 0:
            return out
        if ty in self.structs:
            for field in self.structs[ty]:
                out += self.parts(f"{base}.{field.name}", field.ty, depth - 1)
        info = array_info(ty)
        if info:
            for index in range(1 if info.dynamic else info.length):
                out += self.parts(f"{base}[{index}]", info.element, depth - 1)
        return out

    def map_accesses(self, ty: str) -> list[Target]:
        out = []

        def visit(base: str, mapping: Map) -> None:
            key = self.literal(mapping.key, constant=True)
            target = f"{base}[{key}]"
            if isinstance(mapping.value, Map):
                visit(target, mapping.value)
            else:
                out.extend(part for part in self.parts(target, mapping.value)
                           if part.ty == ty)

        for name, mapping in self.maps.items():
            visit(f"self.{name}", mapping)
        return out

    def _local_and_storage_parts(self, env: dict[str, str], *,
                                 writable: bool) -> list[Target]:
        parts = [part for name, ty in env.items() if not writable or name.startswith("v")
                 for part in self.parts(name, ty)]
        parts += [part for name, ty in self.storage.items()
                  for part in self.parts(f"self.{name}", ty)]
        return parts

    def accesses(self, ty: str, env: dict[str, str], *, writable: bool = False) -> list[Target]:
        parts = self._local_and_storage_parts(env, writable=writable)
        out = [part for part in parts
               if part.ty == ty and (not writable or self.effect_allowed(base=part.text))]
        out += [part for part in self.map_accesses(ty)
                if not writable or self.effect_allowed(base=part.text)]
        return out

    def arrays(self, env: dict[str, str], *, element: str | None = None,
               dynamic: bool | None = None, writable: bool = False) -> list[Target]:
        out = []
        for part in self._local_and_storage_parts(env, writable=writable):
            info = array_info(part.ty)
            if info and (element is None or info.element == element) \
                    and (dynamic is None or info.dynamic == dynamic) \
                    and (not writable or self.effect_allowed(base=part.text)):
                out.append(part)
        return out

    def root_type(self, base: str, env: dict[str, str]) -> str:
        root = root_base(base)
        if root.startswith("self."):
            name = root[5:]
            return self.storage[name] if name in self.storage else self.maps[name].ty
        return env[root]

    def literal(self, ty: str, *, constant: bool = False) -> str:
        rng = self.rng
        if ty in INT_TYPES:
            bits, signed = INT_TYPES[ty]
            low, high = (-(2 ** (bits - 1)), 2 ** (bits - 1) - 1) if signed else (0, 2 ** bits - 1)
            value = rng.choice([0, 1, 2, 3, 7, 255, high, low, rng.randint(low, high)])
            return str(max(low, min(high, value)))
        if ty == "bool":
            return rng.choice(["True", "False"])
        if ty == "address":
            return "empty(address)" if constant else rng.choice(["msg.sender", "self", "empty(address)"])
        if ty in self.structs:
            fields = ", ".join(f"{field.name}={self.literal(field.ty)}"
                               for field in self.structs[ty])
            return f"{ty}({fields})"
        info = array_info(ty)
        if info:
            length = self.rng.randint(0, info.length) if info.dynamic else info.length
            if length == 0:
                return f"empty({ty})"
            return "[" + ", ".join(self.literal(info.element) for _ in range(length)) + "]"
        return "0x" + "".join(rng.choice("0123456789abcdef") for _ in range(64))

    def expr(self, ty: str, env: dict[str, str], depth: int) -> str:
        """An expression of type ty that Vyper does not constant-fold: the
        frontend ignores Vyper's folded values (vyper-hol#543), so folding
        is a known divergence, not one to look for."""
        for _ in range(5):
            e = self.unfolded_expr(ty, env, depth)
            if LEAF.fullmatch(e) or VARIABLE.search(e) or is_aggregate(ty):
                return e
        return self.literal(ty)

    def internal_call(self, function: Internal, env: dict[str, str], depth: int,
                      *, arguments: list[str] | None = None,
                      simple_arguments: bool = False) -> str:
        if arguments is None:
            required = sum(arg.default is None for arg in function.args)
            supplied = self.rng.randint(required, len(function.args))
            arguments = [self.expr(arg.ty, env, 0) if simple_arguments
                         else self.call_argument(arg.ty, env, depth - 1)
                         for arg in function.args[:supplied]]
        return f"self.{function.name}({', '.join(arguments)})"

    def effect_call(self, ty: str, env: dict[str, str], depth: int,
                    *, exclude_base: str | None = None) -> str | None:
        if depth < 0:
            return None
        calls = [f for f in self.internals if f.returns == [ty]
                 and self.effect_allowed(f.write_bases, exclude_base=exclude_base)]
        return self.internal_call(self.rng.choice(calls), env, depth,
                                  simple_arguments=exclude_base is not None) if calls else None

    def call_argument(self, ty: str, env: dict[str, str], depth: int) -> str:
        choice = self.rng.random()
        if ty == "uint256" and choice < 0.05:
            dyns = self.arrays(env, element="uint256", dynamic=True, writable=True)
            if dyns:
                dynamic = self.rng.choice(dyns).text
                self.record_write(dynamic)
                return f"{dynamic}.pop()"
        if choice < 0.3:
            read = self.storage_read(ty, env, depth)
            if read is not None:
                return read
        if choice < 0.55:
            call = self.effect_call(ty, env, depth)
            if call is not None:
                return call
        return self.expr(ty, env, max(0, depth))

    def storage_read(self, ty: str, env: dict[str, str], depth: int) -> str | None:
        reads = [part.text for part in self.accesses(ty, env) if part.text.startswith("self.")]
        indexed = {f"self.{name}": mapping.key for name, mapping in self.maps.items()
                   if not isinstance(mapping.value, Map) and mapping.value == ty}
        if ty == "uint256":
            indexed.update({f"self.{name}": "uint256"
                            for name, array_type in self.storage.items()
                            if array_type in (SARRAY, DARRAY)})
        reads += list(indexed)
        if not reads:
            return None
        base = self.rng.choice(reads)
        if base not in indexed:
            return base
        key = indexed[base]
        array_type = self.storage[base[5:]] if base[5:] in self.storage else None
        capacity = (2 if array_type == SARRAY else 3) if array_type in (SARRAY, DARRAY) else None
        if depth > 0:
            index = self.subscript(base, key, env, depth - 1, capacity=capacity)
        elif capacity is None:
            index = Index(self.literal(key), True)
        else:
            index = Index(str(self.rng.randrange(capacity)), True)
        return f"{base}[{index.text}]"

    def subscript(self, base: str, ty: str, env: dict[str, str], depth: int,
                  *, target: bool = False, capacity: int | None = None) -> Index:
        calls = [f for f in self.internals if f.returns == [ty]
                 and self.effect_allowed(f.write_bases, exclude_base=base if target else None)]
        if calls and self.rng.random() < 0.3:
            return Index(self.internal_call(self.rng.choice(calls), env, depth,
                                            simple_arguments=target), False)
        if ty == "uint256":
            dyns = [part.text for part in self.arrays(env, element="uint256", dynamic=True,
                                                       writable=True)
                    if self.effect_allowed(base=part.text, exclude_base=base if target else None)]
            if dyns and self.rng.random() < 0.01:
                dynamic = self.rng.choice(dyns)
                self.record_write(dynamic)
                return Index(f"{dynamic}.pop()", False)
        if target:
            index = (str(self.rng.randrange(capacity)) if capacity is not None
                     else self.literal(ty, constant=True))
            return Index(index, True)
        index = self.expr(ty, env, depth)
        if capacity is not None and index.isdigit():
            index = str(int(index) % capacity)
        return Index(index, False)

    def int_operator(self, ty: str) -> str:
        bits, signed = INT_TYPES[ty]
        ops = ["+", "-", "*", "//", "%", "min", "max", "**"]
        if not signed:
            ops += ["&", "|", "^"]
        if bits == 256:
            ops += ["<<", ">>"]
        if ty == "uint256":
            ops += ["pow_mod256", "uint256_addmod", "uint256_mulmod"]
        return self.rng.choice(ops)

    def int_operation(self, ty: str, left: str, right: str,
                      divisor: str | None = None, *, op: str | None = None) -> str:
        op = self.int_operator(ty) if op is None else op
        if op in ("min", "max", "pow_mod256"):
            return f"{op}({left}, {right})"
        if op in ("uint256_addmod", "uint256_mulmod"):
            return f"{op}({left}, {right}, {divisor})"
        if op == "**":
            return f"({right} ** {self.rng.randint(0, 3)})"
        if op in ("+", "-", "*", "//") and self.rng.random() < 0.2:
            fn = {"+": "unsafe_add", "-": "unsafe_sub", "*": "unsafe_mul", "//": "unsafe_div"}[op]
            return f"{fn}({left}, {right})"
        if op in ("//", "%"):
            right = divisor if divisor is not None else right
        return f"({left} {op} {right})"

    def comparison(self, ty: str, left: str, right: str) -> str:
        ops = ["==", "!="] if ty in ("bool", "address", "bytes32") else ["<", "<=", ">", ">=", "==", "!="]
        return f"({left} {self.rng.choice(ops)} {right})"

    def bool_operation(self, left: str, right: str) -> str:
        return f"({left} {self.rng.choice(['and', 'or'])} {right})"

    def unfolded_expr(self, ty: str, env: dict[str, str], depth: int) -> str:
        rng = self.rng
        names = [part.text for part in self.accesses(ty, env)]
        maps = [n for n, mapping in self.maps.items()
                if not isinstance(mapping.value, Map) and mapping.value == ty]
        if depth <= 0 or rng.random() < 0.3:
            if names and rng.random() < 0.7:
                return rng.choice(names)
            return self.literal(ty)
        if maps and rng.random() < 0.15:
            m = rng.choice(maps)
            base = f"self.{m}"
            return f"{base}[{self.subscript(base, self.maps[m].key, env, depth - 1).text}]"
        sub = lambda t=ty: self.expr(t, env, depth - 1)
        if rng.random() < 0.15:
            call = self.effect_call(ty, env, depth - 1)
            if call is not None:
                return call
        # Aggregate ternaries place their branch buffers unlike Vyper
        # (vyper-hol#933, #936), a held byte-only gap.
        if not is_aggregate(ty) and rng.random() < 0.1:
            return f"({sub()} if {self.expr('bool', env, depth - 1)} else {sub()})"
        if ty == "uint256" and rng.random() < 0.25:
            arrays = self.arrays(env, element="uint256")
            if arrays:
                array = rng.choice(arrays)
                a = array.text
                info = array_info(array.ty)
                if info.dynamic:
                    mutable = a in {part.text for part in self.arrays(
                        env, element="uint256", dynamic=True, writable=True)}
                    if mutable and rng.random() < 0.001:
                        self.record_write(a)
                        return f"{a}[{a}.pop()]"
                    if mutable and rng.random() < 0.25:
                        self.record_write(a)
                        return f"{a}.pop()"
                    if rng.random() < 0.4:
                        return f"len({a})"
                index = (Index(str(self.rng.randrange(info.length)), True)
                         if root_base(a) != a else
                         self.subscript(a, "uint256", env, depth - 1, capacity=info.length))
                return f"{a}[{index.text}]"
        info = array_info(ty)
        if info:
            n = self.rng.randint(0, info.length) if info.dynamic else info.length
            if n == 0:
                return f"empty({ty})"
            return "[" + ", ".join(self.expr(info.element, env, depth - 1)
                                    for _ in range(n)) + "]"
        if ty in INT_TYPES:
            # Vyper folds literal-only arithmetic and types the result as a
            # literal, which rarely fits ty; anchor each operation on a name.
            if not names:
                return self.literal(ty)
            anchor = rng.choice(names)
            if INT_TYPES[ty][1] and rng.random() < 0.1:
                return f"abs({anchor})" if ty == "int256" and rng.random() < 0.5 else f"-{anchor}"
            divisor = rng.choice(["1", "3", "7"] + names)
            op = self.int_operator(ty)
            if op in ("<<", ">>"):
                right = self.expr("uint256", env, depth - 1)
            else:
                right = divisor if op == "%" else sub()
            return self.int_operation(ty, anchor, right, divisor, op=op)
        if ty == "bool":
            choice = rng.randrange(4)
            if choice == 0:
                t = rng.choice(list(INT_TYPES))
                return self.comparison(t, self.expr(t, env, depth - 1),
                                       self.expr(t, env, depth - 1))
            if choice == 1:
                return self.bool_operation(sub(), sub())
            if choice == 2:
                return f"(not {sub()})"
            t = rng.choice(["address", "bytes32"])
            return self.comparison(t, self.expr(t, env, depth - 1),
                                   self.expr(t, env, depth - 1))
        if ty == "bytes32":
            if rng.random() < 0.5:
                return f"keccak256({sub()})"
            return f"convert({self.expr('uint256', env, depth - 1)}, bytes32)"
        return names[0] if names else self.literal(ty)

    def record_write(self, target: str) -> None:
        if target.startswith("self."):
            self.active_writes.add(root_base(target))

    def assignables(self, env: dict[str, str]) -> list[Target]:
        targets = [part for ty in dict.fromkeys(self.types)
                   for part in self.accesses(ty, env, writable=True)]
        targets += [Target(f"self.{name}", mapping.value)
                    for name, mapping in self.maps.items()
                    if not isinstance(mapping.value, Map)
                    and self.effect_allowed(base=f"self.{name}")]
        targets += [Target(f"self.{name}", "uint256")
                    for name, array_type in self.storage.items()
                    if array_type in (SARRAY, DARRAY)
                    and self.effect_allowed(base=f"self.{name}")]
        return targets

    def assignable(self, targets: list[Target], env: dict[str, str], depth: int) -> Target:
        target = self.rng.choice(targets)
        if not target.text.startswith("self."):
            return target
        name = target.text[5:]
        if name in self.maps:
            mapping = self.maps[name]
            index = (Index(self.literal(mapping.key, constant=True), True)
                     if is_aggregate(target.ty) else
                     self.subscript(target.text, mapping.key, env, depth, target=True))
            return Target(f"{target.text}[{index.text}]", target.ty, index.literal)
        if name in self.storage and self.storage[name] in (SARRAY, DARRAY) \
                and target.ty == "uint256":
            capacity = 2 if self.storage[name] == SARRAY else 3
            index = self.subscript(target.text, "uint256", env, depth,
                                   target=True, capacity=capacity)
            return Target(f"{target.text}[{index.text}]", target.ty, index.literal)
        return target

    def overlapping_assignment(self, env: dict[str, str], depth: int) -> str | None:
        def compatible(function: Internal, base: str, key: str, value: str) -> bool:
            return (not function.write.append and function.returns == [key]
                    and function.write.value_type == value
                    and self.effect_allowed(function.write_bases, exclude_base=base))

        candidates: dict[str, list[Internal]] = {}
        for name, mapping in self.maps.items():
            value = mapping.value
            if isinstance(value, Map) or is_aggregate(value):
                continue
            base = f"self.{name}"
            if not self.effect_allowed(base=base):
                continue
            functions = [f for f in self.internals
                         if compatible(f, base, mapping.key, value)]
            if functions:
                candidates[name] = functions
        if not candidates:
            return None
        name = self.rng.choice(list(candidates))
        base = f"self.{name}"
        function = self.rng.choice(candidates[name])
        self.record_write(base)
        call = self.internal_call(function, env, depth, simple_arguments=True)
        return f"{base}[{call}] = {function.read}"

    def target_rhs(self, target: Target, env: dict[str, str]) -> str:
        base = root_base(target.text)
        non_primitive = self.root_type(base, env) not in SCALARS
        effect = (self.effect_call(target.ty, env, 1, exclude_base=base)
                  if non_primitive and target.literal_index else None)
        return effect or self.expr(target.ty, env, 0 if non_primitive else 2)

    def block(self, env: dict[str, str], indent: int, depth: int,
              ret: list[str] | None) -> list[str]:
        rng = self.rng
        pad = "    " * indent
        out = []
        for _ in range(rng.randint(1, 4)):
            choice = rng.randrange(10)
            if choice == 0 or not env:
                ty = rng.choice(self.types)
                n = self.name("v")
                out.append(f"{pad}{n}: {ty} = {self.expr(ty, env, 2)}")
                env = {**env, n: ty}
            elif choice in (1, 9):
                targets = self.assignables(env)
                if targets:
                    target = self.assignable(targets, env, 1)
                    self.record_write(target.text)
                    out.append(f"{pad}{target.text} = {self.target_rhs(target, env)}")
            elif choice == 2:
                targets = [t for t in self.assignables(env) if t.ty in INT_TYPES]
                if targets:
                    target = self.assignable(targets, env, 1)
                    self.record_write(target.text)
                    _, signed = INT_TYPES[target.ty]
                    ops = ["+=", "-=", "*=", "//=", "%="]
                    ops += [] if signed else ["&=", "|=", "^="]
                    ops += ["<<=", ">>="] if target.ty == "uint256" else []
                    op = rng.choice(ops)
                    rhs = self.target_rhs(target, env)
                    if op in ("//=", "%=") and rhs == "0":
                        rhs = "1"
                    out.append(f"{pad}{target.text} {op} {rhs}")
            elif choice == 3:
                assignment = self.overlapping_assignment(env, 1)
                if assignment is not None:
                    out.append(pad + assignment)
            elif choice == 4 and depth > 0:
                out.append(f"{pad}if {self.expr('bool', env, 2)}:")
                out += self.block(env, indent + 1, depth - 1, ret)
                if rng.random() < 0.5:
                    out.append(f"{pad}else:")
                    out += self.block(env, indent + 1, depth - 1, ret)
            elif choice == 5 and depth > 0:
                iterators = [Iterator(part.text, array_info(part.ty).element,
                                      root_base(part.text)) for part in self.arrays(env)]
                for ty in self.types:
                    info = array_info(ty)
                    if info and not is_dynarray(info.element):
                        values = ", ".join(self.literal(info.element)
                                           for _ in range(self.rng.randint(1, 3)))
                        iterators.append(Iterator(f"[{values}]", info.element, None))
                i = self.name("i")
                if iterators and rng.random() < 0.8:
                    iterator = rng.choice(iterators)
                else:
                    iterator = Iterator(f"range({rng.randint(1, 4)})", "uint256", None)
                out.append(f"{pad}for {i}: {iterator.element} in {iterator.text}:")
                previous = self.frozen_roots
                self.frozen_roots = previous | ({iterator.frozen} if iterator.frozen else set())
                out += self.block({**env, i: iterator.element}, indent + 1, depth - 1, ret)
                self.frozen_roots = previous
            elif choice == 6:
                # A condition that folds to False is a compile-time error.
                ints = [n for n, t in env.items() if t in INT_TYPES]
                if ints:
                    n = rng.choice(ints)
                    op = rng.choice(["<", "<=", ">", ">=", "==", "!="])
                    out.append(f"{pad}assert {n} {op} {self.expr(env[n], env, 2)}")
            elif choice == 7:
                dyns = self.arrays(env, dynamic=True, writable=True)
                if dyns:
                    dynamic = rng.choice(dyns)
                    d = dynamic.text
                    element = array_info(dynamic.ty).element
                    self.record_write(d)
                    if rng.random() < 0.3:
                        out.append(f"{pad}{d}.pop()")
                    else:
                        argument = (self.literal(element) if is_aggregate(element) else
                                    self.target_rhs(Target(d, element, dynamic.literal_index), env))
                        out.append(f"{pad}{d}.append({argument})")
            elif choice == 8:
                tuples = [f for f in self.internals if len(f.returns) == 2
                          and self.effect_allowed(f.write_bases)]
                storage = {t: n for n, t in self.storage.items() if t in SCALARS}
                tuples = [f for f in tuples if f.returns[1] in storage]
                if tuples:
                    function = rng.choice(tuples)
                    first, second = function.returns
                    local = self.name("v")
                    self.record_write(f"self.{storage[second]}")
                    out.append(f"{pad}{local}: {first} = {self.literal(first)}")
                    out.append(f"{pad}{local}, self.{storage[second]} = "
                               f"{self.internal_call(function, env, 1)}")
                    env = {**env, local: first}
            elif ret and depth < 2:
                out.append(f"{pad}return {self.return_expr(ret, env, 2)}")
                break
        return out or [f"{pad}pass"]

    def return_expr(self, returns: list[str], env: dict[str, str], depth: int) -> str:
        values = [self.expr(ty, env, depth) for ty in returns]
        return values[0] if len(values) == 1 else f"({', '.join(values)})"

    def ended(self, body: list[str], returns: list[str], args: dict[str, str],
              expose: int | None = None) -> list[str]:
        if body[-1].startswith("    return "):
            return body
        result = f"a{expose}" if expose is not None else self.return_expr(returns, args, 2)
        return body + [f"    return {result}"]

    def choose_write(self, *, exclude: str | None = None) -> Write:
        writes = [Write(f"self.{n}", t) for n, t in self.storage.items()]
        for ty in dict.fromkeys(self.types):
            writes += [Write(part.text, ty) for part in self.map_accesses(ty)]
        for name, array_type in self.storage.items():
            info = array_info(array_type)
            if info and info.dynamic:
                writes.append(Write(f"self.{name}", info.element, append=True,
                                    container_type=array_type))
            elif info:
                writes.append(Write(f"self.{name}[0]", info.element))
        writes = [w for w in writes if w.base != exclude]
        return self.rng.choice(writes)

    def make_args(self, primary: str | None, selector: str | None) -> list[Argument]:
        if selector is not None:
            types = [selector, selector]
        else:
            types = [primary if index == 0 and primary is not None else self.rng.choice(self.types)
                     for index in range(self.rng.randint(0, 2))]
        args = [Argument(f"a{index}", ty) for index, ty in enumerate(types)]
        if args and args[-1].ty in SCALARS and self.rng.random() < 0.4:
            last = args[-1]
            default = "empty(address)" if last.ty == "address" else self.literal(last.ty)
            args[-1] = Argument(last.name, last.ty, default)
        return args

    def add_internal(self, *, selector_for: Internal | None = None,
                     tuple_return: bool = False) -> None:
        previous = self.internals[-1] if self.internals else None
        write = self.choose_write(exclude=selector_for.write.base if selector_for else None)
        self.active_writes = {write.base}
        if selector_for is not None:
            returns = [selector_for.read_type]
            args = self.make_args(None, selector_for.read_type)
            expose = self.rng.randrange(2)
        else:
            returns = [write.container_type] if write.append else [write.value_type]
            if tuple_return:
                second = self.rng.choice([t for t in self.storage.values() if t in SCALARS])
                returns = [self.rng.choice(SCALARS), second]
            args = self.make_args(returns[0], None)
            expose = None
        fname = self.name("g")
        signature = ", ".join(arg.declaration() for arg in args)
        result = f"({', '.join(returns)})" if len(returns) == 2 else returns[0]
        self.lines += ["", "@internal", f"def {fname}({signature}) -> {result}:"]
        env = {arg.name: arg.ty for arg in args}
        value = (self.literal(write.value_type) if write.append and is_aggregate(write.value_type)
                 else self.target_rhs(Target(write.target, write.value_type), env))
        statement = f"{write.target}.append({value})" if write.append else f"{write.target} = {value}"
        body = [f"    {statement}"]
        if previous is not None and len(previous.returns) == 1:
            local = self.name("v")
            body.append(f"    {local}: {previous.returns[0]} = "
                        f"{self.internal_call(previous, env, 1)}")
            env = {**env, local: previous.returns[0]}
        body += self.block(env, 1, 1, None if expose is not None else returns)
        body = self.ended(body, returns, env, expose)
        self.lines += body
        called = [f for f in self.internals if f"self.{f.name}(" in "\n".join(body)]
        write_bases = frozenset(self.active_writes.union(*(f.write_bases for f in called)))
        self.internals.append(Internal(fname, args, returns, write, write_bases, expose))

    def aggregate_witness(self, token: str, call_first: bool) -> None:
        def add_storage(ty: str) -> str:
            name = self.name("s")
            self.storage[name] = ty
            self.lines.insert(self.lines.index("@internal"), f"{name}: {ty}")
            return f"self.{name}"

        writer = self.name("g")
        call = f"self.{writer}()"
        if token in ("aggregate_field", "aggregate_copy"):
            struct_type = "Struct1"
            base = add_storage(struct_type)
            initial = "Struct1(" + ", ".join(
                f"{field.name}={'1' if field.name == 'f0' else self.literal(field.ty)}"
                for field in self.structs[struct_type]) + ")"
            if token == "aggregate_field":
                self.lines += ["", "@internal", f"def {writer}() -> uint256:",
                               f"    {base}.f0 = 2", "    return 2"]
                left, right = (call, f"{base}.f0") if call_first else (f"{base}.f0", call)
                expression = f"unsafe_add({left}, {right})"
                self.witness_prefix = [f"    {base} = {initial}",
                                       f"    self.state_witness_uint = {expression}"]
                return
            copied = add_storage(struct_type)
            selector = self.name("g")
            arguments = [call, base] if call_first else [base, call]
            self.lines += ["", "@internal", f"def {writer}() -> {struct_type}:",
                           f"    {base}.f0 = 2", f"    return {base}",
                           "", "@internal",
                           f"def {selector}(a0: {struct_type}, a1: {struct_type}) -> {struct_type}:",
                           f"    return a{int(call_first)}"]
            self.witness_prefix = [f"    {base} = {initial}",
                                   f"    {copied} = self.{selector}({', '.join(arguments)})",
                                   f"    self.state_witness_uint = {copied}.f0"]
            return
        if token == "aggregate_element":
            base = add_storage("uint256[3][2]")
            read = f"{base}[0][0]"
            self.lines += ["", "@internal", f"def {writer}() -> uint256:",
                           f"    {read} = 2", "    return 2"]
            left, right = (call, read) if call_first else (read, call)
            self.witness_prefix = [f"    {base} = [[1, 1, 1], [1, 1, 1]]",
                                   f"    self.state_witness_uint = unsafe_add({left}, {right})"]
            return
        rows = add_storage("DynArray[DynArray[uint256, 3], 3]")
        other = add_storage("uint256[4]")
        effects = [f"len({rows}[0])", f"{rows}[0].pop()"]
        left, right = list(reversed(effects)) if call_first else effects
        self.witness_prefix = [f"    {rows} = [[0, 1]]",
                               f"    {other} = [10, 11, 12, 13]",
                               f"    self.state_witness_uint = {other}[unsafe_add({left}, {right})]"]

    def make_witness(self) -> None:
        if self.witness is None:
            return
        token, call_first = self.witness
        if token.startswith("aggregate_"):
            self.aggregate_witness(token, call_first)
            return
        source_type = (DARRAY if token == "len" else
                       "bytes32" if token == "keccak256" else
                       "bool" if token in ("and", "or") else "uint256")
        candidates = [name for name, ty in self.storage.items() if ty == source_type]
        if candidates:
            name = self.rng.choice(candidates)
        else:
            name = self.name("s")
            self.storage[name] = source_type
            self.lines.insert(self.lines.index("@internal"), f"{name}: {source_type}")
        base = f"self.{name}"
        if token == "len":
            initial, statement, returned = "[1]", f"{base}.append(2)", base
        elif token in ("and", "or"):
            initial = "True" if token == "and" else "False"
            returned = initial
            statement = f"{base} = {'False' if token == 'and' else 'True'}"
        elif token == "keccak256":
            initial = "0x" + "0" * 63 + "1"
            statement = f"{base} = 0x{'0' * 63}2"
            returned = "0x" + "0" * 63 + "3"
        else:
            initial = "1"
            statement = f"{base} = 2"
            second = (token == "min" or (not call_first and token in ("%", "<", ">="))
                      or (call_first and token in ("<=", ">")))
            returned = ("3" if call_first and token in ("-", "unsafe_sub")
                        else "2" if second else "1")
        if token == "convert":
            returned = "3"
        writer = self.name("g")
        self.lines += ["", "@internal", f"def {writer}() -> {source_type}:",
                       f"    {statement}", f"    return {returned}"]
        call = f"self.{writer}()"
        if token in ("len", "keccak256", "convert"):
            selector = self.name("g")
            expose = int(call_first)
            arguments = [call, base] if call_first else [base, call]
            self.lines += ["", "@internal",
                           f"def {selector}(a0: {source_type}, a1: {source_type}) -> {source_type}:",
                           f"    return a{expose}"]
            selected = f"self.{selector}({', '.join(arguments)})"
            expression = (f"len({selected})" if token == "len" else
                          f"keccak256({selected})" if token == "keccak256" else
                          f"convert({selected}, bytes32)")
            result_type = "uint256" if token == "len" else "bytes32"
        else:
            left, right = (call, base) if call_first else (base, call)
            expression = (f"{token}({left}, {right})"
                          if token in ("min", "max", "unsafe_add", "unsafe_sub", "unsafe_mul")
                          else f"({left} {token} {right})")
            result_type = "bool" if token in ("<", "<=", ">", ">=", "==", "!=", "and", "or") \
                else "uint256"
        slot = ("state_witness_bool" if result_type == "bool" else
                "state_witness_bytes" if result_type == "bytes32" else "state_witness_uint")
        self.witness_prefix = [f"    {base} = {initial}", f"    self.{slot} = {expression}"]

    def generate(self, *, parity: bool = False, payable_external: int | None = None) -> str:
        rng = self.rng
        self.declare_types()
        for index in range(rng.randint(2, 4)):
            ty = rng.choice(SCALARS if index == 0 else self.types)
            self.storage[self.name("s")] = ty
            self.lines.append(f"s{self.fresh}: {ty}")
        snapshot_name = None
        if rng.random() < 0.02:
            snapshot_name = self.name("s")
            self.storage[snapshot_name] = SNAPSHOT_ARRAY
            self.lines.append(f"{snapshot_name}: {SNAPSHOT_ARRAY}")
        for _ in range(rng.randint(0, 2)):
            key, value = rng.choice(SCALARS), rng.choice(self.types)
            mapping = Map(key, Map(rng.choice(SCALARS), value) if rng.random() < 0.3 else value)
            self.maps[self.name("m")] = mapping
            self.lines.append(f"m{self.fresh}: {mapping.ty}")
        self.add_internal()
        self.add_internal(selector_for=self.internals[0])
        for _ in range(rng.randint(0, 2)):
            self.add_internal(tuple_return=rng.random() < 0.35)
        self.make_witness()
        external_count = rng.randint(1, 3)
        if self.witness_prefix:
            external_count = max(external_count, 2)
        snapshot_prefix = []
        for external in range(external_count):
            args = {f"a{j}": rng.choice(self.types) for j in range(rng.randint(0, 3))}
            ret = rng.choice(self.types + [None])
            signature = ", ".join(f"{n}: {t}" for n, t in args.items())
            self.lines += ["", "@external"]
            payable = external == payable_external and not (external == 0 and self.witness_prefix)
            if payable:
                self.lines.append("@payable")
            self.lines.append(f"def {self.name('f')}({signature})" + (f" -> {ret}:" if ret else ":"))
            env = args
            prefix = list(self.witness_prefix) if external == 0 else []
            if external == 0 and snapshot_name:
                local = self.name("v")
                self.snapshot_var = local
                snapshot_prefix = [f"    self.{snapshot_name} = [[1, 2]]",
                                   f"    {local}: uint256 = self.{snapshot_name}[0][self.{snapshot_name}.pop()[0]]"]
                env = {**env, local: "uint256"}
            if self.witness_prefix and external == 0:
                if ret:
                    prefix.append(f"    return {self.literal(ret)}")
                self.lines += prefix
                continue
            prefix += snapshot_prefix
            snapshot_prefix = []
            if payable:
                env = {**env, "msg.value": "uint256"}
            returns = [ret] if ret else None
            body = prefix + self.block(env, 1, 2, returns)
            self.lines += self.ended(body, returns, env) if returns else body
        self.lines += byte_builtins.external(rng, self.name("f"), include_abi_decode=not parity)
        self.lines += numeric.external(rng, self.name("f"), parity=parity)
        return "\n".join(self.lines) + "\n"


def generated_source(seed: str, *, parity: bool = False) -> str:
    witness = contract.shape(seed) if not parity else None
    payable_external = (random.Random(f"{seed}:payable").randrange(3)
                        if witness else None)
    random_contract = Program(random.Random(seed)).generate(
        parity=parity, payable_external=payable_external)
    constructor = witness.constructor if witness else ""
    return f"""state_initial: uint256
state_creations: uint256
state_witness_uint: uint256
state_witness_bool: bool
state_witness_bytes: bytes32

@deploy
@payable
def __init__(initial: uint256):
    assert initial <= 32
    assert msg.value <= 128
    self.state_initial = initial
{constructor}
""" + random_contract + """
@external
@payable
def state_fund():
    assert msg.value <= 32

@external
def state_send(recipient: address, amount: uint256):
    assert amount <= 16
    send(recipient, amount)

@external
@payable
def state_create(amount: uint256) -> address:
    assert msg.value <= 32
    assert amount <= 16
    assert self.state_creations < 2
    self.state_creations += 1
    return create_copy_of(self, value=amount)

""" + control_flow.source(seed) + family(seed).source(seed) + (
        witness.source + defaults.source(seed) if witness else "")


def generated_deployment(seed: str) -> dict:
    """Endow every generated deployment enough for its successful call prefix."""
    rng = random.Random(f"{seed}:deployment")
    return {"constructor_args": [rng.randint(1, 32)],
            "deployment_value": rng.randint(64, 128)}


def abi_value(item: dict, rng: random.Random, addresses: tuple[str, ...]) -> ABIValue:
    """Mix small execution-friendly values with integer/array boundaries."""
    ty = item["type"]
    array = re.fullmatch(r"(.+)\[([0-9]*)\]", ty)
    if array:
        element = {**item, "type": array[1]}
        length = int(array[2]) if array[2] else rng.randrange(4)
        return [abi_value(element, rng, addresses) for _ in range(length)]
    integer = re.fullmatch(r"(u?int)([0-9]+)", ty)
    if integer:
        bits = int(integer[2])
        low, high = ((0, 2**bits - 1) if integer[1] == "uint"
                     else (-2**(bits - 1), 2**(bits - 1) - 1))
        if rng.random() < 0.5:
            return rng.randint(max(low, -8), min(high, 8))
        return rng.choice([low, low + 1, 0, 1, high - 1, high,
                           rng.randint(low, high)])
    if ty == "tuple":
        return [abi_value(component, rng, addresses) for component in item["components"]]
    if ty == "bool":
        return bool(rng.getrandbits(1))
    if ty == "address":
        return rng.choice(addresses)
    if ty == "bytes":
        return byte_builtins.byte_argument(rng)
    if ty == "string":
        return byte_builtins.string_argument(rng)
    fixed_bytes = re.fullmatch(r"bytes([0-9]+)", ty)
    if fixed_bytes:
        return "0x" + rng.randbytes(int(fixed_bytes[1])).hex()
    raise ValueError(f"unsupported generated ABI type: {ty}")


FAMILIES = (sequence, stress, shapes)


def family(seed: str):
    """Rotate one template family per program evenly over a campaign's seeds."""
    base, _, index = seed.rpartition(":")
    return FAMILIES[(int(base) + int(index)) % len(FAMILIES)]


def plan_calls(abi: list[dict], seed: str, count: int, addresses: tuple,
               *, generated: bool = False, call_seed: str | None = None,
               sequence_index: int = 0) -> list[dict]:
    call_seed = seed if call_seed is None else call_seed
    rng = random.Random(call_seed)
    functions = [item for item in abi if item.get("type") == "function"]
    if not functions:
        raise ValueError("generated program has no external functions")
    prefix = []
    contract_call = []
    default_calls = []
    witness = None
    payment_rng = random.Random(f"{call_seed}:payment")
    if generated:
        # ReferenceRun lists its funded EOAs first and the deployed contract last.
        # These small values succeed independently of Program's random arithmetic
        # and assertions, rather than hoping a full-width amount is affordable.
        amount = rng.randint(1, 16)
        prefix = [
            {"function": "state_fund", "args": [], "value": rng.randint(1, 32)},
            {"function": "state_send",
             "args": [rng.choice(addresses[:-1]), rng.randint(1, 16)]},
            {"function": "state_create", "args": [amount], "value": amount},
        ]
        prefix = (prefix + family(seed).calls(call_seed))[:count]
        witness = next((item for item in functions if item["name"] == contract.ENTRY), None)
        if witness is not None and len(prefix) < count:
            contract_call.append({
                "function": contract.ENTRY,
                "args": [abi_value(arg, payment_rng, addresses) for arg in witness["inputs"]],
                "value": payment_rng.randint(0, 32) if witness["stateMutability"] == "payable" else 0,
            })
        if any(item["name"] == defaults.ENTRY for item in functions):
            slots = count - len(prefix) - len(contract_call)
            witness_count = min(2, max(0, slots - 1))
            default_calls = [{"function": defaults.ENTRY, "args": [selector]}
                             for selector in defaults.selectors(seed, sequence_index, witness_count)]
        functions = [item for item in functions
                     if not item["name"].startswith("state_")]
    rng.shuffle(functions)
    return prefix + [
        {"function": item["name"],
         "args": [abi_value(arg, rng, addresses) for arg in item["inputs"]],
         **({"value": payment_rng.randint(0, 32)}
            if witness is not None and item["stateMutability"] == "payable" else {})}
        for item in (functions[index % len(functions)]
                     for index in range(count - len(prefix) - len(contract_call) - len(default_calls)))
    ] + contract_call + default_calls
