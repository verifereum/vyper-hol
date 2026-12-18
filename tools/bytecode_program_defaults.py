"""Seeded internal default arguments, exercised at every supplied arity."""
from __future__ import annotations

import random

__all__ = ["ENTRY", "selectors", "source"]

ENTRY = "state_defaults_case"


def selectors(seed: str, sequence_index: int, count: int) -> list[int]:
    arities = list(range(5))
    random.Random(f"{seed}:default-arities").shuffle(arities)
    start = sequence_index * count
    return [arities[index % len(arities)] for index in range(start, start + count)]


def source(seed: str) -> str:
    rng = random.Random(f"{seed}:default-arguments")
    names = ("a", "b", "c", "d")
    defaults = ", ".join(f"{name}: uint256 = {rng.randint(1, 9)}" for name in names)
    supplied = [str(rng.randint(10, 19)) for _ in names]
    result = " + ".join(f"{name} * {100 ** index}" for index, name in enumerate(names))
    branches = [
        f"    if selector == {arity}:\n"
        f"        return self.state_defaults_internal({', '.join(supplied[:arity])})\n"
        for arity in range(len(names))
    ]
    return f"""
@internal
@pure
def state_defaults_internal({defaults}) -> uint256:
    return {result}

@external
@pure
def {ENTRY}(selector: uint8) -> uint256:
{''.join(branches)}    return self.state_defaults_internal({', '.join(supplied)})
"""
