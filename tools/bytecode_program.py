"""Seeded Vyper source and execution-plan generation shared by both fuzzers."""
from __future__ import annotations

from dataclasses import dataclass
import random
import re

import bytecode_program_sequence as sequence
import bytecode_program_shapes as shapes
import bytecode_program_stress as stress


# (name, bits, signed) for the integer types the generator uses.
INTS = [("uint256", 256, False), ("uint8", 8, False), ("uint128", 128, False),
        ("int256", 256, True), ("int128", 128, True), ("int8", 8, True)]
INT_TYPES = {name: (bits, signed) for name, bits, signed in INTS}
SCALARS = list(INT_TYPES) + ["bool", "address", "bytes32"]
SARRAY, DARRAY = "uint256[2]", "DynArray[uint256, 3]"
TYPES = SCALARS + [SARRAY, DARRAY]
# Generated names (a0, v3, s1, i4, m2) and the non-literal addresses.
VARIABLE = re.compile(r"\b[avsim]\d+\b|msg\.sender|\bself\b")
LEAF = re.compile(r"-?\d+|True|False|0x[0-9a-f]+|empty\(.*\)|\[[-\d, ]*\]|(self\.)?[avsim]\d+|msg\.sender|self")


SNAPSHOT_ARRAY = "DynArray[uint256[2], 3]"
WITNESS_OPERATORS = (
    "+", "-", "*", "//", "%", "&", "|", "^",
    "<", "<=", ">", ">=", "==", "!=", "and", "or",
    "min", "max", "unsafe_add", "unsafe_sub", "unsafe_mul",
    "len", "keccak256", "convert",
)


@dataclass(frozen=True)
class Argument:
    name: str
    ty: str
    default: str | None = None

    def declaration(self) -> str:
        default = f" = {self.default}" if self.default is not None else ""
        return f"{self.name}: {self.ty}{default}"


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
class Write:
    target: str
    value_type: str
    append: bool = False

    @property
    def base(self) -> str:
        return self.target.split("[", 1)[0]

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
        return DARRAY if self.write.append or self.write.value_type == DARRAY else self.write.value_type

    @property
    def read(self) -> str:
        return self.write.target if self.read_type == DARRAY else self.write.read()


class Program:
    """A random program; every expression is generated at a known type."""

    def __init__(self, rng: random.Random):
        self.rng = rng
        self.storage: dict[str, str] = {}
        self.maps: dict[str, tuple[str, str]] = {}
        self.internals: list[Internal] = []
        self.lines: list[str] = []
        self.active_writes: set[str] = set()
        self.witness = ((self.rng.choice(WITNESS_OPERATORS), self.rng.random() < 0.5)
                        if self.rng.random() < 0.25 else None)
        self.witness_prefix: list[str] = []
        self.fresh = 0

    def name(self, prefix: str) -> str:
        self.fresh += 1
        return f"{prefix}{self.fresh}"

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
        if ty == SARRAY:
            return f"[{rng.choice([0, 1, 7])}, {rng.choice([0, 2, 9])}]"
        if ty == DARRAY:
            return rng.choice([f"empty({DARRAY})", "[]", "[5]", "[1, 2]"])
        if ty == SNAPSHOT_ARRAY:
            return rng.choice([f"empty({SNAPSHOT_ARRAY})", "[[1, 2]]", "[[0, 1], [2, 3]]"])
        return "0x" + "".join(rng.choice("0123456789abcdef") for _ in range(64))

    def expr(self, ty: str, env: dict[str, str], depth: int) -> str:
        """An expression of type ty that Vyper does not constant-fold: the
        frontend ignores Vyper's folded values (vyper-hol#543), so folding
        is a known divergence, not one to look for."""
        for _ in range(5):
            e = self.unfolded_expr(ty, env, depth)
            if LEAF.fullmatch(e) or VARIABLE.search(e):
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
                 and (exclude_base is None or exclude_base not in f.write_bases)]
        return self.internal_call(self.rng.choice(calls), env, depth,
                                  simple_arguments=exclude_base is not None) if calls else None

    def call_argument(self, ty: str, env: dict[str, str], depth: int) -> str:
        choice = self.rng.random()
        if ty == "uint256" and choice < 0.05:
            dyns = [f"self.{n}" for n, t in self.storage.items() if t == DARRAY]
            dyns += [n for n, t in env.items() if t == DARRAY and n.startswith("v")]
            if dyns:
                dynamic = self.rng.choice(dyns)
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
        reads = [f"self.{n}" for n, t in self.storage.items() if t == ty]
        indexed = {f"self.{name}": key for name, (key, value) in self.maps.items()
                   if value == ty}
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
        calls = [f for f in self.internals
                 if f.returns == [ty] and (not target or base not in f.write_bases)]
        if calls and self.rng.random() < 0.3:
            return Index(self.internal_call(self.rng.choice(calls), env, depth,
                                            simple_arguments=target), False)
        if ty == "uint256":
            dyns = [f"self.{n}" for n, t in self.storage.items() if t == DARRAY]
            dyns += [n for n, t in env.items() if t == DARRAY and n.startswith("v")]
            dyns = [d for d in dyns if not target or d != base]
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
        _, signed = INT_TYPES[ty]
        ops = ["+", "-", "*", "//", "%", "min", "max"]
        ops += [] if signed else ["&", "|", "^"]
        return self.rng.choice(ops)

    def int_operation(self, ty: str, left: str, right: str,
                      divisor: str | None = None, *, op: str | None = None) -> str:
        op = self.int_operator(ty) if op is None else op
        if op in ("min", "max"):
            return f"{op}({left}, {right})"
        if op in ("//", "%"):
            right = divisor if divisor is not None else right
        elif op in ("+", "-", "*") and self.rng.random() < 0.2:
            fn = {"+": "unsafe_add", "-": "unsafe_sub", "*": "unsafe_mul"}[op]
            return f"{fn}({left}, {right})"
        return f"({left} {op} {right})"

    def comparison(self, ty: str, left: str, right: str) -> str:
        ops = ["==", "!="] if ty in ("bool", "address", "bytes32") else ["<", "<=", ">", ">=", "==", "!="]
        return f"({left} {self.rng.choice(ops)} {right})"

    def bool_operation(self, left: str, right: str) -> str:
        return f"({left} {self.rng.choice(['and', 'or'])} {right})"

    def unfolded_expr(self, ty: str, env: dict[str, str], depth: int) -> str:
        rng = self.rng
        names = [n for n, t in env.items() if t == ty]
        names += [f"self.{n}" for n, t in self.storage.items() if t == ty]
        maps = [n for n, (_, v) in self.maps.items() if v == ty]
        if depth <= 0 or rng.random() < 0.3:
            if names and rng.random() < 0.7:
                return rng.choice(names)
            return self.literal(ty)
        if maps and rng.random() < 0.15:
            m = rng.choice(maps)
            base = f"self.{m}"
            return f"{base}[{self.subscript(base, self.maps[m][0], env, depth - 1).text}]"
        sub = lambda t=ty: self.expr(t, env, depth - 1)
        if rng.random() < 0.15:
            call = self.effect_call(ty, env, depth - 1)
            if call is not None:
                return call
        # Aggregate ternaries place their branch buffers unlike Vyper
        # (vyper-hol#933, #936), a held byte-only gap.
        if ty not in (SARRAY, DARRAY, SNAPSHOT_ARRAY) and rng.random() < 0.1:
            return f"({sub()} if {self.expr('bool', env, depth - 1)} else {sub()})"
        if ty == "uint256" and rng.random() < 0.25:
            arrays = [n for n, t in env.items() if t in (SARRAY, DARRAY)]
            arrays += [f"self.{n}" for n, t in self.storage.items() if t in (SARRAY, DARRAY)]
            if arrays:
                a = rng.choice(arrays)
                if self.type_of(a, env) == DARRAY:
                    mutable = a.startswith("self.") or a.startswith("v")
                    if mutable and rng.random() < 0.001:
                        self.record_write(a)
                        return f"{a}[{a}.pop()]"
                    if mutable and rng.random() < 0.25:
                        self.record_write(a)
                        return f"{a}.pop()"
                    if rng.random() < 0.4:
                        return f"len({a})"
                capacity = 2 if self.type_of(a, env) == SARRAY else 3
                return f"{a}[{self.subscript(a, 'uint256', env, depth - 1, capacity=capacity).text}]"
        if ty in (SARRAY, DARRAY):
            n = 2 if ty == SARRAY else rng.randint(0, 3)
            return "[" + ", ".join(self.expr("uint256", env, depth - 1) for _ in range(n)) + "]"
        if ty in INT_TYPES:
            # Vyper folds literal-only arithmetic and types the result as a
            # literal, which rarely fits ty; anchor each operation on a name.
            if not names:
                return self.literal(ty)
            anchor = rng.choice(names)
            if INT_TYPES[ty][1] and rng.random() < 0.1:
                return f"-{anchor}"
            divisor = rng.choice(["1", "3", "7"] + names)
            op = self.int_operator(ty)
            right = divisor if op in ("//", "%") else sub()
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

    def type_of(self, name: str, env: dict[str, str]) -> str:
        return self.storage[name[5:]] if name.startswith("self.") else env[name]

    def record_write(self, target: str) -> None:
        if target.startswith("self."):
            self.active_writes.add(target.split("[", 1)[0])

    def assignables(self, env: dict[str, str]) -> list[Target]:
        targets = [Target(n, t) for n, t in env.items() if n.startswith("v")]
        targets += [Target(f"self.{n}", t) for n, t in self.storage.items()]
        targets += [Target(f"self.{name}", value)
                    for name, (_, value) in self.maps.items()]
        targets += [Target(f"self.{name}", "uint256")
                    for name, array_type in self.storage.items()
                    if array_type in (SARRAY, DARRAY)]
        return targets

    def assignable(self, targets: list[Target], env: dict[str, str], depth: int) -> Target:
        target = self.rng.choice(targets)
        if not target.text.startswith("self."):
            return target
        name = target.text[5:]
        if name in self.maps:
            key, _ = self.maps[name]
            index = (Index(self.literal(key, constant=True), True) if target.ty in (SARRAY, DARRAY)
                     else self.subscript(target.text, key, env, depth, target=True))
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
            return (not function.write.append and base not in function.write_bases
                    and function.returns == [key] and function.write.value_type == value)

        names = [name for name, (key, value) in self.maps.items()
                 if value not in (SARRAY, DARRAY)
                 and any(compatible(f, f"self.{name}", key, value) for f in self.internals)]
        if not names:
            return None
        name = self.rng.choice(names)
        base = f"self.{name}"
        key, value = self.maps[name]
        functions = [f for f in self.internals if compatible(f, base, key, value)]
        function = self.rng.choice(functions)
        self.record_write(base)
        call = self.internal_call(function, env, depth, simple_arguments=True)
        return f"{base}[{call}] = {function.read}"

    def block(self, env: dict[str, str], indent: int, depth: int,
              ret: list[str] | None) -> list[str]:
        rng = self.rng
        pad = "    " * indent
        out = []
        for _ in range(rng.randint(1, 4)):
            choice = rng.randrange(10)
            if choice == 0 or not env:
                ty = rng.choice(TYPES)
                n = self.name("v")
                out.append(f"{pad}{n}: {ty} = {self.expr(ty, env, 2)}")
                env = {**env, n: ty}
            elif choice in (1, 9):
                target = self.assignable(self.assignables(env), env, 1)
                self.record_write(target.text)
                out.append(f"{pad}{target.text} = {self.expr(target.ty, env, 2)}")
            elif choice == 2:
                targets = [t for t in self.assignables(env) if t.ty in INT_TYPES]
                if targets:
                    target = self.assignable(targets, env, 1)
                    self.record_write(target.text)
                    _, signed = INT_TYPES[target.ty]
                    ops = ["+=", "-=", "*=", "//=", "%="]
                    ops += [] if signed else ["&=", "|=", "^="]
                    base = target.text.split("[", 1)[0]
                    storage_element = base.startswith("self.") and (
                        base[5:] in self.maps or
                        (base[5:] in self.storage and
                         self.storage[base[5:]] in (SARRAY, DARRAY, SNAPSHOT_ARRAY)))
                    rhs_call = (self.effect_call(target.ty, env, 1, exclude_base=base)
                                if storage_element and target.literal_index else None)
                    rhs = rhs_call or self.expr(target.ty, env, 0 if storage_element else 2)
                    out.append(f"{pad}{target.text} {rng.choice(ops)} {rhs}")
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
                i = self.name("i")
                out.append(f"{pad}for {i}: uint256 in range({rng.randint(1, 4)}):")
                out += self.block({**env, i: "uint256"}, indent + 1, depth - 1, ret)
            elif choice == 6:
                # A condition that folds to False is a compile-time error.
                ints = [n for n, t in env.items() if t in INT_TYPES]
                if ints:
                    n = rng.choice(ints)
                    op = rng.choice(["<", "<=", ">", ">=", "==", "!="])
                    out.append(f"{pad}assert {n} {op} {self.expr(env[n], env, 2)}")
            elif choice == 7:
                dyns = [n for n, t in env.items() if t == DARRAY and n.startswith("v")]
                dyns += [f"self.{n}" for n, t in self.storage.items() if t == DARRAY]
                if dyns:
                    d = rng.choice(dyns)
                    self.record_write(d)
                    if rng.random() < 0.3:
                        out.append(f"{pad}{d}.pop()")
                    else:
                        effect = self.effect_call("uint256", env, 1)
                        argument = effect or self.expr("uint256", env, 1)
                        out.append(f"{pad}{d}.append({argument})")
            elif choice == 8:
                tuples = [f for f in self.internals if len(f.returns) == 2]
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
        writes = [Write(f"self.{n}", t) for n, t in self.storage.items()
                  if t not in (SARRAY, DARRAY, SNAPSHOT_ARRAY)]
        for name, (key, value) in self.maps.items():
            writes.append(Write(f"self.{name}[{self.literal(key)}]", value))
        for name, array_type in self.storage.items():
            if array_type == SARRAY:
                writes.append(Write(f"self.{name}[0]", "uint256"))
            elif array_type == DARRAY:
                writes.append(Write(f"self.{name}", "uint256", append=True))
        writes = [w for w in writes if w.base != exclude]
        return self.rng.choice(writes)

    def make_args(self, primary: str | None, selector: str | None) -> list[Argument]:
        if selector is not None:
            types = [selector, selector]
        else:
            types = [primary if index == 0 and primary is not None else self.rng.choice(TYPES)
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
            returns = [DARRAY] if write.append else [write.value_type]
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
        value = self.expr(write.value_type, env, 1)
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

    def make_witness(self) -> None:
        if self.witness is None:
            return
        token, call_first = self.witness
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

    def generate(self) -> str:
        rng = self.rng
        for index in range(rng.randint(2, 4)):
            ty = rng.choice(SCALARS if index == 0 else TYPES)
            self.storage[self.name("s")] = ty
            self.lines.append(f"s{self.fresh}: {ty}")
        if rng.random() < 0.02:
            self.storage[self.name("s")] = SNAPSHOT_ARRAY
            self.lines.append(f"s{self.fresh}: {SNAPSHOT_ARRAY}")
        for _ in range(rng.randint(0, 2)):
            k, v = rng.choice(SCALARS), rng.choice(TYPES)
            self.maps[self.name("m")] = (k, v)
            self.lines.append(f"m{self.fresh}: HashMap[{k}, {v}]")
        self.add_internal()
        self.add_internal(selector_for=self.internals[0])
        for _ in range(rng.randint(0, 2)):
            self.add_internal(tuple_return=rng.random() < 0.35)
        self.make_witness()
        for external in range(rng.randint(1, 3)):
            args = {f"a{j}": rng.choice(TYPES) for j in range(rng.randint(0, 3))}
            ret = rng.choice(TYPES + [None])
            signature = ", ".join(f"{n}: {t}" for n, t in args.items())
            self.lines += ["", "@external",
                           f"def {self.name('f')}({signature})" +
                           (f" -> {ret}:" if ret else ":")]
            env = args
            prefix = list(self.witness_prefix) if external == 0 else []
            rows = [n for n, t in self.storage.items() if t == SNAPSHOT_ARRAY]
            if external == 0 and rows:
                local = self.name("v")
                prefix.append(f"    self.{rows[0]} = [[1, 2]]")
                prefix.append(f"    {local}: uint256 = self.{rows[0]}[0][self.{rows[0]}.pop()[0]]")
                env = {**env, local: "uint256"}
            returns = [ret] if ret else None
            body = prefix + self.block(env, 1, 2, returns)
            self.lines += self.ended(body, returns, env) if returns else body
        return "\n".join(self.lines) + "\n"


def generated_source(seed: str) -> str:
    """Generate the same seeded contract for parity and full-state execution."""
    return """state_initial: uint256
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

""" + Program(random.Random(seed)).generate() + """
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

""" + family(seed).source(seed)


def generated_deployment(seed: str) -> dict:
    """Endow every generated deployment enough for its successful call prefix."""
    rng = random.Random(f"{seed}:deployment")
    return {"constructor_args": [rng.randint(1, 32)],
            "deployment_value": rng.randint(64, 128)}


def abi_value(item: dict, rng: random.Random, addresses: tuple) -> object:
    """Mix small execution-friendly values with integer/array boundaries."""
    ty = item["type"]
    array = re.fullmatch(r"(.+)\[([0-9]*)\]", ty)
    if array:
        element = {**item, "type": array[1]}
        # Program's only dynamic array type is DynArray[uint256, 3].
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
    if ty == "bool":
        return bool(rng.getrandbits(1))
    if ty == "address":
        return rng.choice(addresses)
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
               *, generated: bool = False, call_seed: str | None = None) -> list[dict]:
    call_seed = seed if call_seed is None else call_seed
    rng = random.Random(call_seed)
    functions = [item for item in abi if item.get("type") == "function"]
    if not functions:
        raise ValueError("generated program has no external functions")
    prefix = []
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
        functions = [item for item in functions
                     if not item["name"].startswith("state_")]
    rng.shuffle(functions)
    return prefix + [
        {"function": item["name"],
         "args": [abi_value(arg, rng, addresses) for arg in item["inputs"]]}
        for item in (functions[index % len(functions)]
                     for index in range(count - len(prefix)))
    ]
