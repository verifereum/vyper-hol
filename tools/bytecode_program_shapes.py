"""Seeded bounded aggregate roundtrips for both bytecode generators."""
from __future__ import annotations

import random


def source(seed: str) -> str:
    """Append independent aggregate storage and internal tuple-passing functions."""
    rng = random.Random(f"{seed}:shape-source")
    salt = rng.randint(1, 65535)
    return f"""

struct state_shape_Leaf:
    state_shape_data: Bytes[65]
    state_shape_text: String[65]
    state_shape_numbers: uint256[2]

struct state_shape_Packet:
    state_shape_leaf: state_shape_Leaf
    state_shape_items: DynArray[state_shape_Leaf, 2]
    state_shape_grid: DynArray[DynArray[uint256, 3], 2]

state_shape_salt: constant(uint256) = {salt}
state_shape_saved: state_shape_Packet
state_shape_blob: Bytes[65]
state_shape_label: String[65]
state_shape_tag: uint256

@internal
@pure
def state_shape_pass(
    state_shape_packet: state_shape_Packet,
    state_shape_data: Bytes[65],
    state_shape_text: String[65]
) -> (state_shape_Packet, Bytes[65], String[65]):
    state_shape_copy: state_shape_Packet = state_shape_packet
    state_shape_bytes_copy: Bytes[65] = state_shape_data
    state_shape_text_copy: String[65] = state_shape_text
    return state_shape_copy, state_shape_bytes_copy, state_shape_text_copy

@external
def state_shape_roundtrip(
    state_shape_packet: state_shape_Packet,
    state_shape_data: Bytes[65],
    state_shape_text: String[65]
) -> (state_shape_Packet, Bytes[65], String[65], uint256):
    state_shape_local: state_shape_Packet = state_shape_packet
    state_shape_local_data: Bytes[65] = state_shape_data
    state_shape_local_text: String[65] = state_shape_text
    state_shape_local, state_shape_local_data, state_shape_local_text = self.state_shape_pass(
        state_shape_local, state_shape_local_data, state_shape_local_text
    )
    self.state_shape_saved = state_shape_local
    self.state_shape_blob = state_shape_local_data
    self.state_shape_label = state_shape_local_text
    self.state_shape_tag = (
        state_shape_salt
        + len(state_shape_local_data)
        + len(state_shape_local_text) * 128
        + len(state_shape_local.state_shape_items) * 16384
        + len(state_shape_local.state_shape_grid) * 65536
    )
    return self.state_shape_saved, self.state_shape_blob, self.state_shape_label, self.state_shape_tag

@external
@view
def state_shape_read() -> (state_shape_Packet, Bytes[65], String[65], uint256):
    return self.state_shape_saved, self.state_shape_blob, self.state_shape_label, self.state_shape_tag
"""


def calls(seed: str) -> list[dict]:
    """Write every byte boundary, shrinking full storage before reading it back.

    Structs use positional ABI arrays: Leaf is [bytes, string, uint256[2]],
    and Packet is [Leaf, Leaf[], uint256[][]]. The first three writes shrink
    both byte/string tails and nested containers from full to short to empty.
    """
    rng = random.Random(f"{seed}:shape-calls")

    def data(length: int) -> str:
        return "0x" + rng.randbytes(length).hex()

    def text(length: int) -> str:
        return "".join(rng.choice("abcdefghijklmnopqrstuvwxyz0123456789")
                       for _ in range(length))

    def leaf(length: int) -> list:
        return [data(length), text(length),
                [rng.randrange(65536), rng.randrange(65536)]]

    plan = []
    # All lengths occur for standalone and nested bytes AND strings. Capacity
    # 65 additionally exercises the third storage word, then 65 -> 1 -> 0
    # overwrites ensure stale tails are exposed in storage and ABI returns.
    lengths = (65, 1, 0, 31, 32, 33)
    row_lengths = ((3, 3), (1,), (), (0, 2), (3, 0), (2, 3))
    item_counts = (2, 1, 0, 2, 1, 2)
    for length, rows, item_count in zip(lengths, row_lengths, item_counts):
        packet = [
            leaf(length),
            [leaf(length) for _ in range(item_count)],
            [[rng.randrange(65536) for _ in range(width)] for width in rows],
        ]
        plan.append({"function": "state_shape_roundtrip",
                     "args": [packet, data(length), text(length)], "value": 0})
    plan.append({"function": "state_shape_read", "args": [], "value": 0})
    return plan
