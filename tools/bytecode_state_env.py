"""Pinned py-evm fixture with full-world capture and message finalization."""

from collections.abc import Iterator
from contextlib import contextmanager
from dataclasses import asdict
from functools import cached_property
from typing import Literal
from unittest.mock import patch

from eth._utils import headers
from eth.abc import ComputationAPI, VirtualMachineAPI
from eth.exceptions import InsufficientFunds, OutOfGas
from eth_keys.datatypes import PrivateKey
from eth_typing import Address
from tests.evm_backends.base_env import DeploymentOrigin, EvmError
from tests.evm_backends.pyevm_env import PyEvmEnv
from tests.exports import TestExporter

from bytecode_state_outcomes import Outcome, instrument_outcomes
from bytecode_state_snapshot import SnapshotAccountDB, capture

__all__ = ["SnapshotPyEvmEnv"]

_GENESIS_TIMESTAMP = 1_700_000_000 - 12


class SnapshotPyEvmEnv(PyEvmEnv):
    def __init__(self, gas_limit: int, account_keys: list[PrivateKey], tracing: bool,
                 block_number: int, evm_version: str, exporter: TestExporter,
                 *, supplied_outcomes: bool = False) -> None:
        self._logs: list[tuple[Address, tuple[int, ...], bytes]] = []
        self._outcomes: list[Outcome] | None = [] if supplied_outcomes else None
        self._operation_computation = None
        self._operation_exception = None
        self._operation_checkpoint = None
        # py-evm uses the wall clock when the fixture omits the genesis timestamp.
        with patch.object(headers, "eth_now", return_value=_GENESIS_TIMESTAMP):
            super().__init__(gas_limit, account_keys, tracing, block_number, evm_version, exporter)

    @cached_property
    def _vm(self) -> VirtualMachineAPI:
        # Upstream creates the empty genesis chain in __init__, but builds
        # this VM's state lazily. Configure its class before even the first
        # balance, code, storage or fork-initialization write can occur.
        vm = self._chain.get_vm()
        state_class = vm.get_state_class().configure(account_db_class=SnapshotAccountDB)
        if self._outcomes is not None:
            state_class = state_class.configure(computation_class=instrument_outcomes(
                state_class.computation_class, self._outcomes))
        vm_class = type(vm).configure(_state_class=state_class)
        return vm_class(
            header=vm.get_header(),
            chaindb=vm.chaindb,
            chain_context=vm.chain_context,
            consensus_context=vm.consensus_context,
        )

    def full_state_snapshot(self):
        return asdict(capture(self._state, self._logs))

    def record_checkpoint(self, boundary: Literal["deployment", "call"], index: int) -> None:
        """Append a checkpoint to the current export item using the same read as its deployed code."""
        snapshot = self.full_state_snapshot()
        del snapshot["schema_version"]
        traces = self.exporter.current_item.traces
        if self._outcomes is not None:
            if boundary == "deployment":
                # Replay consumes the top-level deployer's nonce after the constructor.
                sender = self.deployer.lower()
                for outcome in self._outcomes:
                    for account in outcome.state.accounts:
                        if account.address == sender:
                            account.nonce -= 1
            traces[-1]["outcomes"] = [asdict(outcome) for outcome in self._outcomes]
        if boundary == "deployment":
            deployment = traces[-1]
            address = deployment["deployed_address"].lower()
            deployment["runtime_bytecode"] = next(
                (account["code"] for account in snapshot["accounts"] if account["address"] == address),
                "",
            )
            if deployment["deployment_type"] in (str(DeploymentOrigin.RAW_BYTECODE), str(DeploymentOrigin.IR)):
                deployment["deployer_nonce"] = self._deployment_nonce
        snapshot.update(trace_type="state_checkpoint", boundary=boundary, call_index=index)
        traces.append(snapshot)

    def is_execution_failure(self, error: BaseException) -> bool:
        """Recognize only this operation's non-resource EVM failure.

        last_result intentionally retains the upstream fixture semantics: it
        can still describe an earlier operation when apply_message rejects
        insufficient funds before returning any computation.
        """
        return (
            error is self._operation_exception
            and not isinstance(error.__cause__, OutOfGas)
        )

    @contextmanager
    def _execution_operation(self) -> Iterator[None]:
        if self._outcomes is not None:
            self._outcomes.clear()
        self._operation_computation = None
        self._operation_exception = None
        self._operation_checkpoint = self._state.snapshot()
        try:
            yield
        except BaseException as error:
            # apply_message/create_message can raise before returning a
            # computation, leaving their own journal checkpoint open.
            self._state.revert(self._operation_checkpoint)
            computation = self._operation_computation
            if isinstance(error, EvmError) and (
                (computation is not None
                 and computation.is_error
                 and error.__cause__ is computation.error)
                or (computation is None
                    and isinstance(error.__cause__, InsufficientFunds))
            ):
                self._operation_exception = error
            raise
        else:
            self._state.commit(self._operation_checkpoint)
        finally:
            self._operation_checkpoint = None

    def _message_call(self, to: str, sender: str, data: bytes, value: int, gas: int,
                      gas_price: int, is_modifying: bool, blob_hashes: list[bytes] | None) -> bytes:
        with self._execution_operation():
            return super()._message_call(to, sender, data, value, gas, gas_price, is_modifying, blob_hashes)

    def _deploy(self, code: bytes, value: int, gas: int | None = None) -> str:
        with self._execution_operation():
            return super()._deploy(code, value, gas)

    def _generate_contract_address(self, sender: Address) -> Address:
        self._deployment_nonce = self._state.get_nonce(sender)
        address = super()._generate_contract_address(sender)
        # The fixture consumes this nonce before attempting CREATE. Keep it
        # on failure, but roll back the new account's nonce and all init writes.
        if self._operation_checkpoint is not None:
            self._state.commit(self._operation_checkpoint)
            self._operation_checkpoint = self._state.snapshot()
        return address

    def _check_computation(self, computation: ComputationAPI) -> None:
        self._operation_computation = computation
        if not computation.is_error:
            # Direct message helpers commit writes but leave SELFDESTRUCT
            # deletion to the transaction executor. Apply only that missing
            # transition, using py-evm's fork-specific deletion list (including
            # EIP-6780). Do not charge fees or reset transient storage here.
            for address in computation.get_accounts_for_deletion():
                self._state.delete_account(address)
            self._logs.extend(computation.get_log_entries())
        # Retain pinned error/revert parsing and last_result. Infrastructure
        # and ABI/compiler errors must never be converted to EVM reverts.
        super()._check_computation(computation)

    @contextmanager
    def anchor(self) -> Iterator[None]:
        length = len(self._logs)
        try:
            with super().anchor():
                # Branch state and cumulative logs remain visible until exit.
                yield
        finally:
            del self._logs[length:]
