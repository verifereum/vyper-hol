"""Observe degenerate-phi cleanup during the pinned Python compiler's MakeSSA."""

from collections.abc import Iterator
from contextlib import contextmanager
from dataclasses import dataclass
from unittest.mock import patch

from vyper.venom.basicblock import IRBasicBlock, IRInstruction
from vyper.venom.passes import MakeSSA

__all__ = ["MakeSSACheck", "MakeSSACounts"]


@dataclass
class MakeSSACounts:
    runs: int = 0
    removed: int = 0
    kept_phi_with_self_removed: int = 0

    def add(self, other: "MakeSSACounts") -> None:
        self.runs += other.runs
        self.removed += other.removed
        self.kept_phi_with_self_removed += other.kept_phi_with_self_removed


@dataclass(frozen=True)
class _Phi:
    inst: IRInstruction
    operands: int
    self_inputs: int


class MakeSSACheck:
    def __init__(self) -> None:
        self.counts: dict[int, MakeSSACounts] = {}

    @contextmanager
    def observe(self, position: int) -> Iterator[None]:
        counts = self.counts.setdefault(position, MakeSSACounts())
        counts.runs += 1
        cleanup = MakeSSA._remove_degenerate_phis

        def count(ssa: MakeSSA, block: IRBasicBlock) -> None:
            phis = [
                _Phi(inst, len(inst.operands),
                     sum(operand == inst.output for _, operand in inst.phi_operands))
                for inst in block.instructions if inst.opcode == "phi"
            ]
            cleanup(ssa, block)
            if not phis:
                return
            remaining = {id(inst) for inst in block.instructions}
            for phi in phis:
                if id(phi.inst) not in remaining:
                    counts.removed += phi.operands == 2 * phi.self_inputs
                elif phi.self_inputs and phi.inst.opcode == "phi" and len(phi.inst.operands) < phi.operands:
                    counts.kept_phi_with_self_removed += 1

        with patch.object(MakeSSA, "_remove_degenerate_phis", count):
            yield
