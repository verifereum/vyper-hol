"""Seeded state-building and rollback sequences for the generated programs."""
from __future__ import annotations

import random


def source(seed: str) -> str:
    """Storage-building updates, a pop and two rolled-back writes."""
    return """
state_sequence_values: DynArray[uint256, 4]
state_sequence_totals: HashMap[uint256, uint256]
state_sequence_key: uint256

@external
def state_sequence_seed(key: uint256, values: DynArray[uint256, 4]):
    self.state_sequence_key = key
    self.state_sequence_values = values
    self.state_sequence_totals[key] = 0

@external
def state_sequence_update(key: uint256, index: uint256, new_value: uint256):
    assert key == self.state_sequence_key
    self.state_sequence_totals[key] += new_value
    self.state_sequence_values[index] = new_value

@external
def state_sequence_pop(key: uint256) -> (uint256, uint256):
    assert key == self.state_sequence_key
    value: uint256 = self.state_sequence_values.pop()
    return value, self.state_sequence_totals[key]

@external
def state_sequence_write(key: uint256, new_value: uint256, fail: bool):
    self.state_sequence_values[0] = new_value
    self.state_sequence_totals[key] = new_value
    assert not fail

@external
@view
def state_sequence_read(key: uint256) -> (DynArray[uint256, 4], uint256):
    return self.state_sequence_values, self.state_sequence_totals[key]
"""


def calls(seed: str) -> list[dict]:
    """Choose indices/keys from a model of the successful state-building prefix."""
    rng = random.Random(f"{seed}:sequence")
    key = rng.randrange(1, 1000)
    values = [rng.randrange(1, 100) for _ in range(rng.randint(2, 4))]
    index = rng.randrange(len(values))
    value = rng.randrange(1, 100)
    calls = [
        {"function": "state_sequence_seed", "args": [key, values.copy()]},
        {"function": "state_sequence_update", "args": [key, index, value]},
        {"function": "state_sequence_pop", "args": [key]},
    ]
    values[index] = value
    values.pop()
    # The next update writes a mapping before failing its array bound check.
    # Neither that write nor the following explicit revert changes the model.
    calls.extend([
        {"function": "state_sequence_update", "args": [key, len(values), value]},
        {"function": "state_sequence_write", "args": [key, value + 1, True]},
        {"function": "state_sequence_read", "args": [key]},
        {"function": "state_sequence_update",
         "args": [key, rng.randrange(len(values)), value + 2]},
        {"function": "state_sequence_read", "args": [key]},
    ])
    return calls
