"""Seeded control-flow and failure forms for the shared Vyper generator."""
from __future__ import annotations

import random

__all__ = ["source"]


def _loop(arguments: str, endpoints: str, first: str) -> str:
    return f"""
@external
@pure
def cf_loop({arguments}) -> uint256:
    total: uint256 = 0
    for i0: uint256 in range({endpoints}):
        if i0 == {first}:
            continue
        elif i0 == {first} + 3:
            break
        total += i0
    return total
"""


def source(seed: str) -> str:
    rng = random.Random(f"{seed}:control-flow")
    start, bound = rng.randint(1, 4), rng.randint(4, 6)
    # The interpreter materializes the span before checking the declared bound.
    second = f"convert(a1, uint256) % {bound + 3}"
    first = "convert(a0, uint256) % 3"
    return rng.choice((
        _loop("", f"{start}, {start + bound}", str(start)),
        _loop("a0: uint8", f"convert(a0, uint256) % {bound + 3}, bound={bound}", "0"),
        _loop("a0: uint8, a1: uint8", f"{first}, {second}, bound={bound}", first),
        """
@internal
@pure
def cf_index(fail: bool, reason: String[64]) -> uint256:
    for i1: uint256 in range(2):
        if fail:
            raise reason
    return 0

@external
@pure
def cf_reason(fail: bool, reason: String[64], item: uint8) -> uint8:
    values: uint8[2] = [item, 0]
    total: uint8 = 0
    for i0: uint256 in range(1):
        total += values[self.cf_index(fail, reason)]
    return total
""",
        """
@external
@pure
def cf_assert(accept: bool, reason: String[64]):
    assert accept, reason
""",
        """
@external
@pure
def cf_raise(fail: bool):
    if fail:
        raise
""",
        """
@external
@pure
def cf_unreachable(fail: bool, accept: bool):
    if fail:
        raise UNREACHABLE
    assert accept, UNREACHABLE
""",
        f"""
error FlowError:
    item: uint8

@external
@pure
def cf_custom(fail: bool, item: uint8):
    if fail:
        raise FlowError(item=item)
    assert item < {bound}, FlowError(item=item)
""",
        """
cf_value: uint8

@external
@nonreentrant
def cf_store(skip: bool, item: uint8):
    if skip:
        return
    self.cf_value = item
""",
        """
@external
@view
@nonreentrant
def cf_read() -> uint256:
    return self.state_initial
""",
    ))
