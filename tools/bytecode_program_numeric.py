"""Observable integer, decimal and numeric-conversion expressions for seeded programs."""
from __future__ import annotations

from dataclasses import dataclass
import random

__all__ = ["external"]

_DENOMINATIONS = ("wei", "kwei", "mwei", "gwei", "szabo", "finney", "ether", "kether")
_COMPARISONS = ("<", "<=", ">", ">=", "==", "!=")


def _int_type(rng: random.Random, *, signed: bool | None = None, exclude: str = "") -> str:
    while True:
        sign = rng.choice((True, False)) if signed is None else signed
        ty = ("int" if sign else "uint") + str(8 * rng.randint(1, 32))
        if ty != exclude:
            return ty


@dataclass(frozen=True)
class _Case:
    inputs: str
    output: str
    expression: str
    parity: bool = True


def _cases(rng: random.Random) -> tuple[_Case, ...]:
    source = _int_type(rng)
    target = _int_type(rng, exclude=source)
    signed, unsigned = _int_type(rng, signed=True), _int_type(rng, signed=False)
    fixed = f"bytes{rng.randint(1, 31)}"
    word = rng.choice(("uint256", "int256", "bytes32"))
    from_address = rng.choice(("uint160", "uint256", "bytes20", "bytes32"))
    to_decimal = rng.choice(("bytes32", "bool", source))
    literal = rng.choice(("2.5", "0.0000000001", "7.0", "-3.25"))
    decimal_target = rng.choice((target, "bool", "bytes32"))
    return (
        _Case(f"a0: {source}", target, f"convert(a0, {target})"),
        _Case("a0: bool", target, f"convert(a0, {target})"),
        _Case(f"a0: {source}", "bool", "convert(a0, bool)"),
        _Case(f"a0: {fixed}", target, f"convert(a0, {target})"),
        _Case("a0: Bytes[32]", target, f"convert(a0, {target})"),
        _Case("a0: bytes32", fixed, f"convert(a0, {fixed})"),
        _Case(f"a0: {fixed}", "bytes32", "convert(a0, bytes32)"),
        _Case("a0: address", from_address, f"convert(a0, {from_address})"),
        _Case("a0: uint256", "address", "convert(a0, address)"),
        _Case(f"a0: {unsigned}", unsigned, f"max_value({unsigned}) - a0"),
        _Case(f"a0: {signed}", "bool", f"a0 == max_value({signed}) or a0 == min_value({signed})"),
        _Case(f"a0: {word}, a1: uint256", word, rng.choice(("a0 << (a1 % 257)", "a0 >> a1"))),
        _Case(f"a0: {fixed}, a1: {fixed}", fixed, f"a0 {rng.choice('&|^')} a1"),
        _Case(f"a0: {source}", source, f"a0 ** {rng.randint(0, 4)}"),
        _Case(f"a0: {source}", source, f"{rng.choice((2, 3, 10))} ** a0"),
        _Case(f"a0: {source}, a1: {source}", source, "unsafe_div(a0, a1)"),
        _Case("a0: uint256, a1: uint256", "uint256", "pow_mod256(a0, a1)"),
        _Case("a0: uint256, a1: uint256, a2: uint256", "uint256",
              f"{rng.choice(('uint256_addmod', 'uint256_mulmod'))}(a0, a1, a2)"),
        _Case("a0: int256", "int256", "abs(a0)"),
        _Case(f"a0: {unsigned}", "uint256", f"as_wei_value(a0, {rng.choice(_DENOMINATIONS)!r})"),
        # The HOL type checker accepts only unsigned as_wei_value arguments, so parity skips signed ones.
        _Case(f"a0: {signed}", "uint256", f"as_wei_value(a0, {rng.choice(_DENOMINATIONS)!r})",
              parity=False),
        _Case("a0: int128, a1: int128", "decimal",
              f"convert(a0, decimal) {rng.choice('+-*/%')} convert(a1, decimal)", parity=False),
        _Case("a0: int128", "decimal",
              f"{rng.choice(('min', 'max'))}(-convert(a0, decimal), {literal})", parity=False),
        _Case("a0: int128", "int256",
              f"{rng.choice(('floor', 'ceil'))}(convert(a0, decimal) / {literal})", parity=False),
        _Case("a0: int128", "decimal",
              f"convert(a0, decimal) + {rng.choice(('epsilon', 'max_value', 'min_value'))}(decimal)",
              parity=False),
        _Case("a0: int128", decimal_target,
              f"convert(convert(a0, decimal) / {literal}, {decimal_target})", parity=False),
        _Case(f"a0: {to_decimal}", "decimal", "convert(a0, decimal)", parity=False),
        _Case("a0: int128, a1: int128", "bool",
              f"convert(a0, decimal) {rng.choice(_COMPARISONS)} convert(a1, decimal) * {literal}",
              parity=False),
        _Case("a0: int128", "uint256",
              f"as_wei_value(convert(a0, decimal) / {literal}, {rng.choice(_DENOMINATIONS)!r})",
              parity=False),
    )


def external(rng: random.Random, name: str, *, parity: bool) -> list[str]:
    case = rng.choice([case for case in _cases(rng) if case.parity or not parity])
    return ["", "@external", "@pure", f"def {name}({case.inputs}) -> {case.output}:",
            f"    return {case.expression}"]
