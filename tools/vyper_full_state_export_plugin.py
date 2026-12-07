"""Capture full state at each operation in an upstream py-evm test export."""

from __future__ import annotations

import sys
from collections.abc import Callable, Iterator
from contextlib import ExitStack, contextmanager
from dataclasses import dataclass
from functools import cached_property, partial
from pathlib import Path
from typing import Literal, ParamSpec
from unittest.mock import patch

import pytest
from eth_utils import to_canonical_address
from tests.evm_backends.base_env import DeploymentOrigin
from tests.exports import TestExporter

from bytecode_state_env import SnapshotPyEvmEnv
from bytecode_state_oracle import verify_vyper

__all__ = ["pytest_configure", "pytest_fixture_setup", "pytest_runtest_call"]

_Params = ParamSpec("_Params")
_Json = str | int | float | bool | None | list["_Json"] | dict[str, "_Json"]
_Boundary = Literal["deployment", "call"]


def _reads_gas(value: _Json) -> bool:
    # Matches reads_gas_source_json in the native trace decoder.
    if isinstance(value, list):
        return any(_reads_gas(child) for child in value)
    if isinstance(value, dict):
        return any(
            key == "source_code" and isinstance(child, str)
            and ("msg.gas" in child or "msg.mana" in child)
            or _reads_gas(child)
            for key, child in value.items()
        )
    return False


class _CaptureEnv(SnapshotPyEvmEnv):
    @cached_property
    def _gas_readers(self) -> set[str]:
        return set()

    @contextmanager
    def anchor(self) -> Iterator[None]:
        readers = self._gas_readers.copy()
        try:
            with super().anchor():
                yield
        finally:
            self._gas_readers = readers

    def record_checkpoint(self, boundary: _Boundary, index: int) -> None:
        if boundary == "deployment":
            deployment = self.exporter.current_item.traces[-1]
            if (deployment["deployment_type"] == str(DeploymentOrigin.SOURCE)
                    and deployment["deployment_succeeded"]
                    and _reads_gas(deployment)):
                self._gas_readers.add(deployment["deployed_address"].lower())
        super().record_checkpoint(boundary, index)

    @contextmanager
    def _transaction_frame(self, to: str, sender: str, data: bytes, value: int,
                           gas: int, gas_price: int) -> Iterator[int]:
        target, caller = to_canonical_address(to), to_canonical_address(sender)
        transaction = self._vm.get_transaction_builder().create_unsigned_transaction(
            nonce=self._state.get_nonce(caller),
            gas_price=gas_price,
            gas=min(gas, 2**24),
            to=target,
            value=value,
            data=data,
        )
        account_db = self._state._account_db
        previous = account_db._journal_accessed_state
        account_db._reset_access_counters()
        try:
            self._state.mark_address_warm(caller)
            self._state.mark_address_warm(target)
            yield transaction.gas - transaction.intrinsic_gas
        finally:
            account_db._journal_accessed_state = previous

    def _message_call(self, to: str, sender: str, data: bytes, value: int, gas: int,
                      gas_price: int, is_modifying: bool, blob_hashes: list[bytes] | None) -> bytes:
        if to.lower() in self._gas_readers:
            with self._transaction_frame(to, sender, data, value, gas, gas_price) as frame_gas:
                return super()._message_call(to, sender, data, value, frame_gas, gas_price,
                                             is_modifying, blob_hashes)
        return super()._message_call(to, sender, data, value, gas, gas_price, is_modifying, blob_hashes)


@dataclass
class _Capture:
    env: _CaptureEnv
    index: int = 0

    def _after(
        self, record: Callable[_Params, None], boundary: _Boundary
    ) -> Callable[_Params, None]:
        def capture(*args: _Params.args, **kwargs: _Params.kwargs) -> None:
            record(*args, **kwargs)
            self.env.record_checkpoint(boundary, self.index)
            self.index += 1

        return capture

    def install(self, request: pytest.FixtureRequest) -> None:
        exporter = self.env.exporter
        stack = ExitStack()
        # The standard export plugin installs a revm-specific deployment callback.
        stack.enter_context(patch.multiple(
            exporter,
            trace_deployment=self._after(partial(TestExporter.trace_deployment, exporter),
                                         "deployment"),
            trace_call=self._after(exporter.trace_call, "call"),
        ))
        request.config.stash[_CAPTURE] = self
        stack.callback(request.config.stash.__delitem__, _CAPTURE)
        request.addfinalizer(stack.close)

    def anchor(self, item: pytest.Item) -> None:
        if _ANCHORED in item.stash or "env" not in item.fixturenames:
            return
        blob_hashes, index = list(self.env.blob_hashes), self.index
        stack = ExitStack()

        def restore() -> None:
            self.env.blob_hashes = blob_hashes
            self.index = index

        stack.callback(restore)
        stack.enter_context(self.env.anchor())
        item.addfinalizer(stack.close)
        item.stash[_ANCHORED] = True


_CAPTURE = pytest.StashKey[_Capture]()
_ANCHORED = pytest.StashKey[bool]()


def pytest_configure(config: pytest.Config) -> None:
    if config.getoption("evm_backend") != "py-evm" or not config.getoption("export"):
        raise pytest.UsageError("Full-state export requires --evm-backend py-evm and --export")


@pytest.hookimpl(wrapper=True, tryfirst=True)
def pytest_fixture_setup(
    fixturedef: pytest.FixtureDef, request: pytest.FixtureRequest
) -> Iterator:
    if fixturedef.argname == "evm_backend":
        verify_vyper(request.config.rootpath, Path(__file__).resolve().parents[1])
        conftest = sys.modules[fixturedef.func.__module__]
        with patch.object(conftest, "PyEvmEnv", _CaptureEnv):
            return (yield)

    capture = request.config.stash.get(_CAPTURE, None)
    if fixturedef.scope == "function" and capture is not None:
        capture.anchor(request.node)
    result = yield
    if fixturedef.argname == "env":
        _Capture(result).install(request)
    return result


@pytest.hookimpl(wrapper=True, tryfirst=True)
def pytest_runtest_call(item: pytest.Item) -> Iterator:
    capture = item.config.stash.get(_CAPTURE, None)
    if capture is not None:
        capture.anchor(item)
    return (yield)
