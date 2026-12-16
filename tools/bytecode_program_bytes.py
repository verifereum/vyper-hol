"""Observable byte, string and ABI expressions for seeded programs."""
from __future__ import annotations

from dataclasses import dataclass
import random
from string import ascii_letters

__all__ = ["byte_argument", "string_argument", "external"]

_INPUT_BOUND = 64
_BYTES = f"Bytes[{_INPUT_BOUND}]"
_STRING = f"String[{_INPUT_BOUND}]"
_BOUNDARY_LENGTHS = (0, 1, 2, 4, 8, 31, 32, 33, 63, _INPUT_BOUND)


def byte_argument(rng: random.Random) -> str:
    return "0x" + rng.randbytes(rng.choice(_BOUNDARY_LENGTHS)).hex()


def string_argument(rng: random.Random) -> str:
    return "".join(rng.choices(ascii_letters, k=rng.choice(_BOUNDARY_LENGTHS)))


@dataclass(frozen=True)
class _Case:
    inputs: str
    output: str
    expression: str
    mutability: str = "pure"
    has_abi_decode: bool = False
    declarations: tuple[str, ...] = ()


def external(rng: random.Random, name: str, *, include_abi_decode: bool) -> list[str]:
    suffix = rng.choice(("a", "xyz", "hello"))
    start, length = rng.randrange(6), rng.randrange(1, 8)
    cases = (
        _Case(f"a0: {_BYTES}, a1: {_BYTES}", "Bytes[133]",
              f"concat(a0, b{suffix!r}, a1)"),
        _Case(f"a0: {_STRING}, a1: {_STRING}", "String[133]",
              f"concat(a0, {suffix!r}, a1)"),
        _Case(f"a0: {_BYTES}", f"Bytes[{length}]", f"slice(a0, {start}, {length})"),
        _Case(f"a0: {_STRING}", f"String[{length}]", f"slice(a0, {start}, {length})"),
        _Case(f"a0: {_BYTES}", "bytes32", "keccak256(a0)"),
        _Case(f"a0: {_STRING}", "bytes32", "keccak256(a0)"),
        _Case(f"a0: {_BYTES}", "bytes32", "sha256(a0)"),
        _Case(f"a0: {_STRING}", "bytes32", "sha256(a0)"),
        _Case(f"a0: {_STRING}", _BYTES, f"convert(a0, {_BYTES})"),
        _Case(f"a0: {_BYTES}", "bytes32", f"keccak256(convert(a0, {_STRING}))"),
        _Case(f"a0: {_STRING}", "bool", f"convert(slice(a0, 0, {length}), bool)"),
        _Case(f"a0: {_BYTES}", "Bytes[32]", "convert(a0, Bytes[32])"),
        _Case(f"a0: {_BYTES}", "bytes32", f"extract32(a0, {start})"),
        _Case("a0: uint256", "String[78]", "uint2str(a0)"),
        _Case(f"a0: {_BYTES}, a1: {_BYTES}", "bool", "a0 == a1"),
        _Case(f"a0: {_STRING}, a1: {_STRING}", "bool", "a0 != a1"),
        _Case(f"a0: {_BYTES}", _BYTES, f"abi_decode(abi_encode(a0), {_BYTES})",
              has_abi_decode=True),
        _Case(f"a0: {_STRING}", _STRING,
              f"abi_decode(abi_encode(a0, ensure_tuple=False), {_STRING}, unwrap_tuple=False)",
              has_abi_decode=True),
        _Case(f"a0: {_STRING}, a1: {_BYTES}, a2: address", f"({_STRING}, {_BYTES}, address)",
              f"abi_decode(abi_encode(a0, a1, a2), ({_STRING}, {_BYTES}, address))",
              has_abi_decode=True),
        _Case(f"a0: DynArray[{_BYTES}, 3]", f"DynArray[{_BYTES}, 3]",
              f"abi_decode(abi_encode(a0), DynArray[{_BYTES}, 3])", has_abi_decode=True),
        _Case(f"a0: {_STRING}", "bytes32",
              "keccak256(abi_encode(empty(Struct0[1]), empty((Bytes[32], uint256)), a0, "
              "method_id=0x11223344))",
              declarations=("struct Struct0:", "    pair: (Bytes[32], uint256)", "")),
        _Case(f"a0: {_BYTES}", "(uint256, uint256)", "abi_decode(a0, (uint256, uint256))",
              has_abi_decode=True),
        _Case("a0: bytes32", f"Bytes[{length}]", f"slice(msg.data, {start}, {length})",
              mutability="view"),
        _Case(f"a0: ({_STRING}, {_BYTES}, uint8)", _BYTES, "a0[1]"),
        _Case("a0: (uint8, address)", "address", "a0[1]"),
        _Case("a0: DynArray[Struct0, 3]", "DynArray[Struct0, 3]", "a0",
              declarations=("struct Struct0:", "    pair: (uint8, address)", "")),
        _Case(f"a0: {_BYTES}", "", "raw_revert(a0)"),
    )
    case = rng.choice(cases)
    if case.has_abi_decode and not include_abi_decode:
        case = rng.choice(tuple(candidate for candidate in cases if not candidate.has_abi_decode))
    returns = f" -> {case.output}" if case.output else ""
    statement = f"return {case.expression}" if case.output else case.expression
    return ["", *case.declarations, "@external", f"@{case.mutability}",
            f"def {name}({case.inputs}){returns}:", f"    {statement}"]
