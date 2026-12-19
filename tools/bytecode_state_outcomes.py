"""Record outcomes at the first EVM call or creation boundary below each entry."""
from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

from eth.vm import opcode_values
from eth.vm.forks.prague.computation import PragueComputation

from bytecode_state_snapshot import Snapshot, capture

__all__ = ["Outcome", "instrument_outcomes"]

_ADDRESS_MASK = (1 << 160) - 1


def _number(item: int | bytes) -> int:
    return item if isinstance(item, int) else int.from_bytes(item, "big")


@dataclass(frozen=True)
class Outcome:
    kind: str
    target: str
    value: int
    data: str
    static: bool
    salt: str | None
    created: str
    success: bool
    return_data: str
    state: Snapshot
    deletions: tuple[str, ...]


@dataclass(frozen=True)
class _Opcode:
    mnemonic: str
    operands: int
    creation: bool = False
    salted: bool = False
    delegate: bool = False
    static: bool = False

    def wrap(self, original: Callable[..., None], outcomes: list[Outcome]) -> Callable[..., None]:
        def wrapped(computation: PragueComputation) -> None:
            stack = computation._stack.values
            if computation.msg.depth or len(stack) < self.operands:
                original(computation=computation)
                return

            args = [_number(item) for item in reversed(stack[-self.operands:])]
            if self.creation:
                value, start, size = args[:3]
                target = 0
            else:
                target = args[1] & _ADDRESS_MASK
                value, start, size = (0, *args[2:4]) if self.delegate or self.static else args[2:5]
            # The opcode can overwrite its input when it copies the return bytes.
            data = computation.memory_read_bytes(start, size)
            before = len(computation.children)
            original(computation=computation)
            result = _number(stack[-1])
            child = computation.children[-1] if len(computation.children) > before else None
            static = self.static or computation.msg.is_static
            if self.creation or (result and not static):
                logs = child.get_log_entries() if child is not None else ()
                snapshot = capture(computation.state, logs)
            else:
                snapshot = Snapshot(1, [], [], [])
            deletions = child.get_accounts_for_deletion() if child is not None else ()
            kind = "call" if self.static else self.mnemonic.lower()
            outcomes.append(Outcome(
                kind, f"0x{target:040x}", value, data.ljust(size, b"\x00").hex(), static,
                f"{args[-1]:064x}" if self.salted else None,
                f"0x{result if self.creation else 0:040x}", bool(result),
                computation.return_data.hex(), snapshot,
                tuple("0x" + address.hex() for address in deletions),
            ))

        wrapped.mnemonic = self.mnemonic
        return wrapped


_OPCODES = {
    opcode_values.CALL: _Opcode("CALL", 7),
    opcode_values.STATICCALL: _Opcode("STATICCALL", 6, static=True),
    opcode_values.DELEGATECALL: _Opcode("DELEGATECALL", 6, delegate=True),
    opcode_values.CREATE: _Opcode("CREATE", 3, creation=True),
    opcode_values.CREATE2: _Opcode("CREATE2", 4, creation=True, salted=True),
}


def instrument_outcomes(computation: type[PragueComputation],
                        outcomes: list[Outcome]) -> type[PragueComputation]:
    opcodes = dict(computation.opcodes)
    for code, shape in _OPCODES.items():
        opcodes[code] = shape.wrap(opcodes[code], outcomes)
    return computation.configure(opcodes=opcodes)
