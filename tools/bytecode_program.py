"""Seeded Vyper source and execution-plan generation shared by both fuzzers."""
from __future__ import annotations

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


class Program:
    """A random program; every expression is generated at a known type."""

    def __init__(self, rng: random.Random):
        self.rng = rng
        self.storage = {}   # name -> type
        self.maps = {}      # name -> (key type, value type)
        self.internals = [] # (name, argument types, return type) callable so far
        self.lines = []
        self.fresh = 0

    def name(self, prefix):
        self.fresh += 1
        return f"{prefix}{self.fresh}"

    # ---- expressions ----
    def literal(self, ty):
        rng = self.rng
        if ty in INT_TYPES:
            bits, signed = INT_TYPES[ty]
            low, high = (-(2 ** (bits - 1)), 2 ** (bits - 1) - 1) if signed else (0, 2 ** bits - 1)
            value = rng.choice([0, 1, 2, 3, 7, 255, high, low, rng.randint(low, high)])
            return str(max(low, min(high, value)))
        if ty == "bool":
            return rng.choice(["True", "False"])
        if ty == "address":
            return rng.choice(["msg.sender", "self", "empty(address)"])
        if ty == SARRAY:
            return f"[{rng.choice([0, 1, 7])}, {rng.choice([0, 2, 9])}]"
        if ty == DARRAY:
            return rng.choice([f"empty({DARRAY})", "[]", "[5]", "[1, 2]"])
        return "0x" + "".join(rng.choice("0123456789abcdef") for _ in range(64))

    def expr(self, ty, env, depth):
        """An expression of type ty that Vyper does not constant-fold: the
        frontend ignores Vyper's folded values (vyper-hol#543), so folding
        is a known divergence, not one to look for."""
        for _ in range(5):
            e = self.unfolded_expr(ty, env, depth)
            if LEAF.fullmatch(e) or VARIABLE.search(e):
                return e
        return self.literal(ty)

    def unfolded_expr(self, ty, env, depth):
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
            return f"self.{m}[{self.expr(self.maps[m][0], env, depth - 1)}]"
        sub = lambda t=ty: self.expr(t, env, depth - 1)
        calls = [f for f in self.internals if f[2] == ty]
        if calls and rng.random() < 0.15:
            fname, argtys, _ = rng.choice(calls)
            return f"self.{fname}({', '.join(self.expr(t, env, depth - 1) for t in argtys)})"
        # Aggregate ternaries place their branch buffers unlike Vyper
        # (vyper-hol#933, #936), a held byte-only gap.
        if ty not in (SARRAY, DARRAY) and rng.random() < 0.1:
            return f"({sub()} if {self.expr('bool', env, depth - 1)} else {sub()})"
        if ty == "uint256" and rng.random() < 0.2:
            arrays = [n for n, t in env.items() if t in (SARRAY, DARRAY)]
            arrays += [f"self.{n}" for n, t in self.storage.items() if t in (SARRAY, DARRAY)]
            if arrays:
                a = rng.choice(arrays)
                if self.type_of(a, env) == DARRAY and rng.random() < 0.4:
                    return f"len({a})"
                return f"{a}[{rng.choice(['0', '1', self.expr('uint256', env, 0)])}]"
        if ty in (SARRAY, DARRAY):
            n = 2 if ty == SARRAY else rng.randint(0, 3)
            return "[" + ", ".join(self.expr("uint256", env, depth - 1) for _ in range(n)) + "]"
        if ty in INT_TYPES:
            # Vyper folds literal-only arithmetic and types the result as a
            # literal, which rarely fits ty; anchor each operation on a name.
            if not names:
                return self.literal(ty)
            anchor = rng.choice(names)
            bits, signed = INT_TYPES[ty]
            ops = ["+", "-", "*", "//", "%", "min", "max"]
            ops += ["neg"] if signed else ["&", "|", "^"]
            op = rng.choice(ops)
            if op in ("min", "max"):
                return f"{op}({anchor}, {sub()})"
            if op == "neg":
                return f"-{anchor}"
            if op in ("//", "%"):
                # A literal zero divisor is a compile-time error.
                return f"({anchor} {op} {rng.choice(['1', '3', '7'] + names)})"
            if rng.random() < 0.2 and op in ("+", "-", "*"):
                fn = {"+": "unsafe_add", "-": "unsafe_sub", "*": "unsafe_mul"}[op]
                return f"{fn}({anchor}, {sub()})"
            return f"({anchor} {op} {sub()})"
        if ty == "bool":
            choice = rng.randrange(4)
            if choice == 0:
                t = rng.choice(list(INT_TYPES))
                op = rng.choice(["<", "<=", ">", ">=", "==", "!="])
                return f"({self.expr(t, env, depth - 1)} {op} {self.expr(t, env, depth - 1)})"
            if choice == 1:
                return f"({sub()} {rng.choice(['and', 'or'])} {sub()})"
            if choice == 2:
                return f"(not {sub()})"
            t = rng.choice(["address", "bytes32"])
            return f"({self.expr(t, env, depth - 1)} {rng.choice(['==', '!='])} {self.expr(t, env, depth - 1)})"
        if ty == "bytes32":
            if rng.random() < 0.5:
                return f"keccak256({sub()})"
            return f"convert({self.expr('uint256', env, depth - 1)}, bytes32)"
        return names[0] if names else self.literal(ty)

    def type_of(self, name, env):
        return self.storage[name[5:]] if name.startswith("self.") else env[name]

    # ---- statements ----
    def block(self, env, indent, depth, ret):
        rng = self.rng
        pad = "    " * indent
        out = []
        for _ in range(rng.randint(1, 4)):
            choice = rng.randrange(8)
            if choice == 0 or not env:
                ty = rng.choice(TYPES)
                n = self.name("v")
                out.append(f"{pad}{n}: {ty} = {self.expr(ty, env, 2)}")
                env = {**env, n: ty}
            elif choice == 1:
                n, ty = rng.choice(list(env.items()))
                if n.startswith("v"):  # arguments and loop variables are immutable
                    out.append(f"{pad}{n} = {self.expr(ty, env, 2)}")
            elif choice == 2 and self.storage:
                n, ty = rng.choice(list(self.storage.items()))
                out.append(f"{pad}self.{n} = {self.expr(ty, env, 2)}")
            elif choice == 3 and self.maps:
                n, (k, v) = rng.choice(list(self.maps.items()))
                out.append(f"{pad}self.{n}[{self.expr(k, env, 1)}] = {self.expr(v, env, 2)}")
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
            elif choice == 7 and rng.random() < 0.5:
                dyns = [n for n, t in env.items() if t == DARRAY and n.startswith("v")]
                dyns += [f"self.{n}" for n, t in self.storage.items() if t == DARRAY]
                if dyns:
                    d = rng.choice(dyns)
                    out.append(f"{pad}{d}.pop()" if rng.random() < 0.3
                               else f"{pad}{d}.append({self.expr('uint256', env, 1)})")
            elif choice == 6:
                # A condition that folds to False is a compile-time error.
                ints = [n for n, t in env.items() if t in INT_TYPES]
                if ints:
                    n = rng.choice(ints)
                    op = rng.choice(["<", "<=", ">", ">=", "==", "!="])
                    out.append(f"{pad}assert {n} {op} {self.expr(env[n], env, 2)}")
            elif ret and depth < 2:
                out.append(f"{pad}return {self.expr(ret, env, 2)}")
                break
        return out or [f"{pad}pass"]

    def ended(self, body, ret, args):
        """body, with a final return unless it already ends with one."""
        if body[-1].startswith("    return "):
            return body
        return body + [f"    return {self.expr(ret, args, 2)}"]

    def generate(self):
        rng = self.rng
        for _ in range(rng.randint(0, 3)):
            ty = rng.choice(TYPES)
            self.storage[self.name("s")] = ty
            self.lines.append(f"s{self.fresh}: {ty}")
        for _ in range(rng.randint(0, 2)):
            k, v = rng.choice(SCALARS), rng.choice(TYPES)
            self.maps[self.name("m")] = (k, v)
            self.lines.append(f"m{self.fresh}: HashMap[{k}, {v}]")
        for _ in range(rng.randint(0, 2)):
            args = {f"a{j}": rng.choice(TYPES) for j in range(rng.randint(0, 2))}
            ret = rng.choice(TYPES)
            fname = self.name("g")
            signature = ", ".join(f"{n}: {t}" for n, t in args.items())
            self.lines += ["", "@internal", f"def {fname}({signature}) -> {ret}:"]
            self.lines += self.ended(self.block(args, 1, 1, ret), ret, args)
            # Declared after its body, so internal calls cannot recurse.
            self.internals.append((fname, list(args.values()), ret))
        for _ in range(rng.randint(1, 3)):
            args = {f"a{j}": rng.choice(TYPES) for j in range(rng.randint(0, 3))}
            ret = rng.choice(TYPES + [None])
            signature = ", ".join(f"{n}: {t}" for n, t in args.items())
            self.lines += ["", "@external",
                           f"def {self.name('f')}({signature})" +
                           (f" -> {ret}:" if ret else ":")]
            body = self.block(args, 1, 2, ret)
            self.lines += self.ended(body, ret, args) if ret else body
        return "\n".join(self.lines) + "\n"


def generated_source(seed: str) -> str:
    """Generate the same seeded contract for parity and full-state execution."""
    return """state_initial: uint256
state_creations: uint256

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
