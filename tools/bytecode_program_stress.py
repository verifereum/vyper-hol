"""Seeded, bounded legacy expression and aggregate-storage stress cases.

The order trace records internal operand side effects without asserting which
operand an execution engine must evaluate first.
"""
from __future__ import annotations

import random


def source(seed: str) -> str:
    """Return declarations to append to the shared generated Vyper program."""
    rng = random.Random(f"{seed}:legacy-stress:source")
    left_step, right_step = rng.sample(range(1, 4), 2)
    operand_op = rng.choice(("+", "-", "*"))
    signed_op = rng.choice(("//", "%"))
    factor = rng.randint(2, 5)
    offset = rng.randint(1, 9)
    divisor = rng.randint(2, 7)
    bias = rng.randint(1, 5)
    weight = rng.randint(2, 5)
    rotate = rng.choice(((1, 2, 0), (2, 0, 1)))
    opposite = (2, 0, 1) if rotate == (1, 2, 0) else (1, 2, 0)
    # Both assignments read from the same aggregate they overwrite. Keep the
    # reads in the expression rather than copying through a disjoint temporary.
    forward = ", ".join(f"self.state_stress_overlap[{i}]" for i in rotate)
    backward = ", ".join(f"self.state_stress_overlap[{i}]" for i in opposite)
    return f"""
state_stress_counter: int128
state_stress_trace: uint256
state_stress_operand: int128
state_stress_overlap: int128[3]
state_stress_nested: int128[2]
state_stress_checksum: int128
state_stress_signed: int128

@internal
def state_stress_tick(state_stress_step: int128, state_stress_tag: uint256) -> int128:
    self.state_stress_counter += state_stress_step
    self.state_stress_trace = self.state_stress_trace * 10 + state_stress_tag
    return self.state_stress_counter

@internal
@pure
def state_stress_pair(state_stress_values: int128[2], state_stress_bias: int128) -> (int128[2], int128):
    state_stress_result: int128[2] = [state_stress_values[1] + state_stress_bias, state_stress_values[0] - state_stress_bias]
    return state_stress_result, state_stress_result[0] * {weight} + state_stress_result[1]

@internal
@pure
def state_stress_nest(state_stress_values: int128[2], state_stress_bias: int128) -> (int128[2], int128):
    return self.state_stress_pair(self.state_stress_pair(state_stress_values, state_stress_bias)[0], state_stress_bias + {bias})

@external
def state_stress_run(state_stress_input: int128, state_stress_reverse: bool) -> (int128, uint256, int128, int128[3], int128[2], int128, int128):
    assert state_stress_input >= -32 and state_stress_input <= 32
    # Reset per call: operand order remains observable and repeated calls cannot
    # grow either the counter or the decimal trace without bound.
    self.state_stress_counter = 0
    self.state_stress_trace = 0
    self.state_stress_overlap = [state_stress_input, state_stress_input + {offset}, state_stress_input - {bias}]
    state_stress_wide: int256 = convert(state_stress_input, int256)
    if state_stress_reverse:
        self.state_stress_operand = self.state_stress_tick({right_step}, 2) {operand_op} self.state_stress_tick({left_step}, 1)
        self.state_stress_overlap = [{backward}]
        self.state_stress_signed = convert((state_stress_wide * {factor} - {offset}) {signed_op} {divisor}, int128)
    else:
        self.state_stress_operand = self.state_stress_tick({left_step}, 1) {operand_op} self.state_stress_tick({right_step}, 2)
        self.state_stress_overlap = [{forward}]
        self.state_stress_signed = convert((state_stress_wide * {factor} + {offset}) {signed_op} {divisor}, int128)
    self.state_stress_nested, self.state_stress_checksum = self.state_stress_nest([self.state_stress_overlap[0], self.state_stress_overlap[2]], self.state_stress_operand)
    return self.state_stress_counter, self.state_stress_trace, self.state_stress_operand, self.state_stress_overlap, self.state_stress_nested, self.state_stress_checksum, self.state_stress_signed
"""


def calls(seed: str) -> list[dict]:
    """Exercise both branches and operand arrangements with bounded inputs."""
    rng = random.Random(f"{seed}:legacy-stress:calls")
    reverse = bool(rng.getrandbits(1))
    return [
        {"function": "state_stress_run", "args": [rng.randint(8, 32), reverse]},
        {"function": "state_stress_run", "args": [-rng.randint(8, 32), not reverse]},
    ]
