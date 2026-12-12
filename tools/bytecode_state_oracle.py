"""Pinned upstream Vyper compilation and complete py-evm execution traces.

The upstream test exporter remains the source/ABI/AST and call-trace producer;
only full-world checkpoints and JSON argument decoding are added here.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
import importlib
import importlib.metadata
import os
from functools import cache
from itertools import count
from pathlib import Path
from random import Random
import re
import subprocess
import sys
import tempfile
from threading import RLock
from typing import TYPE_CHECKING, TypeAlias
from unittest.mock import patch

if TYPE_CHECKING:
    from tests.evm_backends.abi_contract import ABIContract

    from bytecode_state_env import SnapshotPyEvmEnv

__all__ = [
    "CompilerRejected", "OracleError", "ReferenceProgram", "ReferenceRun", "verify_vyper",
    "working_tree",
]

JsonArgument: TypeAlias = str | int | float | bool | list["JsonArgument"] | None
Deploy: TypeAlias = Callable[["SnapshotPyEvmEnv"], "ABIContract"]


class OracleError(RuntimeError):
    """Reference configuration/provenance failure, not an EVM outcome."""


class CompilerRejected(Exception):
    """The stock compiler rejected the input, rather than failing internally."""


_CHECKOUT: Path | None = None
_LOCK = RLock()
_BACKEND_VERSION = "0.12.1b1"


@cache
def _account_keys():
    """Cache deterministic identities, never chain state or execution results."""
    from eth_keys.datatypes import PrivateKey

    random = Random(b"vyper")
    return tuple(PrivateKey(random.randbytes(32)) for _ in range(10))


def _git(checkout: Path, *args: str, index: Path | None = None) -> str:
    try:
        result = subprocess.run(
            ["git", "--no-optional-locks", "-C", str(checkout), *args],
            check=True,
            capture_output=True,
            text=True,
            env=None if index is None else {**os.environ, "GIT_INDEX_FILE": str(index)},
        )
    except (OSError, subprocess.CalledProcessError) as exc:
        detail = exc.stderr if isinstance(exc, subprocess.CalledProcessError) else str(exc)
        raise OracleError(f"Cannot inspect Vyper checkout {checkout}: {detail}") from exc
    return result.stdout.strip()


def working_tree(checkout: Path) -> str:
    """Git tree id of the checkout's files as they are, untracked ones and the
    ignored but imported vyper/version.py included."""
    with tempfile.TemporaryDirectory() as scratch:
        index = Path(scratch) / "index"
        _git(checkout, "read-tree", "HEAD", index=index)
        _git(checkout, "add", "-A", index=index)
        _git(checkout, "add", "-f", "vyper/version.py", index=index)
        return _git(checkout, "write-tree", index=index)


def _check_loaded_paths(checkout: Path) -> None:
    for name, module in tuple(sys.modules.items()):
        if name not in ("vyper", "tests") and not name.startswith(("vyper.", "tests.")):
            continue
        if module is None:
            continue
        origin = getattr(module, "__file__", None)
        expected = checkout / name.split(".")[0]
        package_paths = tuple(getattr(module, "__path__", ()))
        if ((origin is None and not package_paths) or
                (origin is not None and not Path(origin).resolve().is_relative_to(expected))):
            raise OracleError(
                f"Module {name!r} is already loaded from {origin!r}; expected {expected}. "
                "Run the oracle in a fresh Python process with the pinned checkout."
            )
        for package_path in package_paths:
            if not Path(package_path).resolve().is_relative_to(expected):
                raise OracleError(f"Module {name!r} has an external package path: {package_path}")


def verify_vyper(checkout: Path, hol_root: Path, *, tree: str | None = None) -> dict:
    """Require the clean authoritative compiler pin and supported backend version.

    With a tree, require instead exactly that working tree (from working_tree) on
    the pin: the pin with bytecode/patches applied, as the fuzzer staged it.

    A checkout may live anywhere. Imported compiler and upstream test modules must
    all come from that checkout; changing compiler identity needs a fresh process.
    """
    global _CHECKOUT
    with _LOCK:
        _CHECKOUT = None
        checkout = checkout.resolve()
        pin = (hol_root / "VYPER_PIN").read_text().strip()
        commit = _git(checkout, "rev-parse", "HEAD")
        if commit != pin:
            raise OracleError(f"Vyper HEAD {commit} does not match VYPER_PIN {pin}")
        if _git(checkout, "rev-parse", "--show-toplevel") != str(checkout):
            raise OracleError(f"Not a standalone Vyper checkout: {checkout}")
        if tree is None:
            dirty = _git(checkout, "status", "--porcelain", "--untracked-files=no")
            if dirty:
                raise OracleError(f"Vyper tracked working tree is not clean:\n{dirty}")
        elif working_tree(checkout) != tree:
            raise OracleError(f"Vyper working tree is not the staged patched tree {tree}")
        versions = {}
        for distribution in ("py-evm", "eth-keys", "eth-utils", "eth-abi", "trie", "rlp"):
            try:
                versions[distribution] = importlib.metadata.version(distribution)
            except importlib.metadata.PackageNotFoundError:
                versions[distribution] = None
        if versions["py-evm"] != _BACKEND_VERSION:
            raise OracleError(
                f"Full-state capture requires py-evm=={_BACKEND_VERSION}; "
                f"found {versions['py-evm']!r}"
            )
        _check_loaded_paths(checkout)
        # In particular, the HOL repository's tests directory must not supply the
        # upstream exporter/backend, even when the compiler itself is pinned.
        sys.path.insert(0, str(checkout))
        importlib.invalidate_caches()
        old_bytecode = sys.dont_write_bytecode
        sys.dont_write_bytecode = True
        modules = {}
        try:
            for name in (
                "vyper",
                "tests.exports",
                "tests.evm_backends.base_env",
                "tests.evm_backends.pyevm_env",
                "tests.evm_backends.abi_contract",
                "vyper.compiler.input_bundle",
                "vyper.compiler.settings",
                "vyper.exceptions",
                "eth",
                "eth.db.account",
                "eth.vm.forks.prague",
            ):
                module = importlib.import_module(name)
                modules[name] = str(Path(module.__file__).resolve())
        except ImportError as exc:
            raise OracleError(f"Cannot load pinned Vyper/backend dependencies: {exc}") from exc
        finally:
            sys.dont_write_bytecode = old_bytecode
        _check_loaded_paths(checkout)
        _CHECKOUT = checkout
        provenance = {
            "commit": commit,
            "compiler_version": sys.modules["vyper"].__version__,
            "checkout": str(checkout),
            "compiler_module": modules["vyper"],
            "modules": modules,
            "backend": "PyEvmEnv",
            "evm_version": "prague",
            "state_comparison": "full-world-state-v1",
            "backend_versions": versions,
        }
        if tree is not None:
            provenance["patched_tree"] = tree
        return provenance


def _decode_argument(parameter: dict, value):
    """Decode JSON bytes only where the ABI calls for bytes, including containers."""
    kind = parameter["type"]
    if kind.endswith("]"):
        base, _, dimension = kind.rpartition("[")
        if not isinstance(value, (list, tuple)):
            raise TypeError(f"Expected an array for ABI type {kind}")
        length = dimension[:-1]
        if length and len(value) != int(length):
            raise ValueError(f"Expected {length} elements for ABI type {kind}")
        element = {**parameter, "type": base}
        return [_decode_argument(element, item) for item in value]
    if kind == "tuple":
        components = parameter["components"]
        if not isinstance(value, (list, tuple)):
            raise TypeError("Expected a positional sequence for ABI tuple")
        return tuple(_decode_arguments(components, value))
    if re.fullmatch(r"bytes(?:[0-9]+)?", kind) and isinstance(value, str):
        return bytes.fromhex(value.removeprefix("0x"))
    return value


def _decode_arguments(parameters: list[dict], values) -> list:
    if len(parameters) != len(values):
        raise TypeError(f"Expected {len(parameters)} ABI arguments, got {len(values)}")
    return [_decode_argument(parameter, value) for parameter, value in zip(parameters, values)]


def _reset_compiler_state() -> None:
    from vyper.codegen import core
    from vyper.compiler import settings
    from vyper.semantics import namespace
    from vyper.semantics.analysis import imports

    imports._builtins_cache.clear()
    namespace._namespace = namespace.Namespace()
    core.reset_names()
    settings.set_global_settings(None)


class ReferenceProgram:
    """Deploy the pinned test compiler's one result into independent worlds."""

    def __init__(
        self,
        source: str,
        *,
        source_dir: Path,
        constructor_args: Sequence[JsonArgument] = (),
        value: int = 0,
        optimize: str = "none",
        experimental_codegen: bool = True,
    ) -> None:
        self._source = source
        self._source_dir = source_dir.resolve()
        self._constructor_args = constructor_args
        self._value = value
        self._optimize = optimize
        self._experimental_codegen = experimental_codegen
        self._deployment: Deploy | None = None

    def deploy(self, name: str) -> ReferenceRun:
        with _LOCK:
            if _CHECKOUT is None:
                raise OracleError("verify_vyper(checkout, hol_root) must succeed before deployment")
            from tests.exports import TestExporter, TracedItem

            from bytecode_state_env import SnapshotPyEvmEnv

            if self._deployment is None:
                _reset_compiler_state()
            source_dir = self._source_dir
            checkout = _CHECKOUT

            class MemoryExporter(TestExporter):
                def __init__(self):
                    super().__init__(source_dir, checkout / "tests")
                    self.item = TracedItem(name, [], [], "test")

                @property
                def current_item(self):
                    return self.item

            env = SnapshotPyEvmEnv(
                gas_limit=10**10,
                account_keys=_account_keys(),
                tracing=False,
                block_number=1,
                evm_version="prague",
                exporter=MemoryExporter(),
            )
            env.timestamp = 1_700_000_000
            env.blob_hashes = []
            for account in env.accounts:
                env.set_balance(account, 10**30)
            return ReferenceRun(env, self._deployment or self._compile_and_deploy)

    def _compile_and_deploy(self, env: SnapshotPyEvmEnv) -> ABIContract:
        from tests.evm_backends import base_env
        from vyper.compiler.input_bundle import FilesystemInputBundle
        from vyper.compiler.settings import OptimizationLevel, Settings
        from vyper.exceptions import ParserException, VyperException

        from vyper_annotated_ast import install_annotated_ast_export

        install_annotated_ast_export()

        settings = Settings(
            optimize=OptimizationLevel.from_string(self._optimize),
            experimental_codegen=self._experimental_codegen,
            evm_version="prague",
            enable_decimals=True,
            debug=False,
        )
        formats = dict.fromkeys(("abi", "bytecode", "annotated_ast_dict", "metadata"), True)
        compile_source = base_env._compile
        deploy = type(env).deploy

        def checked_compile(*args, **kwargs):
            # CompilerPanic is not a VyperException.
            try:
                return compile_source(*args, **kwargs)
            except (VyperException, ParserException) as exc:
                raise CompilerRejected(str(exc)) from exc

        def deploy_with_json_args(abi: list[dict], bytecode: bytes, *args: JsonArgument,
                                  export_metadata: dict, value: int) -> ABIContract:
            constructor = next((item for item in abi if item["type"] == "constructor"), None)
            decoded = _decode_arguments(constructor["inputs"] if constructor else [], args)

            def deploy_again(fresh_env: SnapshotPyEvmEnv) -> ABIContract:
                return deploy(fresh_env, abi, bytecode, *decoded, export_metadata=export_metadata,
                              value=value)

            self._deployment = deploy_again
            return deploy_again(env)

        with patch.object(base_env, "_path_index", count()), \
                patch.object(base_env, "_compile", checked_compile), \
                patch.object(env, "deploy", deploy_with_json_args):
            return env.deploy_source(
                self._source, formats, *self._constructor_args, value=self._value,
                compiler_settings=settings, input_bundle=FilesystemInputBundle([self._source_dir]),
            )


class ReferenceRun:
    """One deterministic deployment followed by explicitly planned messages."""

    def __init__(self, env: SnapshotPyEvmEnv, deploy: Deploy) -> None:
        from tests.evm_backends.base_env import EvmError

        self.env = env
        self.traces = env.exporter.current_item.traces
        try:
            self.contract = deploy(env)
        except EvmError as error:
            if not env.is_execution_failure(error):
                raise
            self.contract = None
        self.abi = (self.contract.abi if self.contract is not None
                    else self.traces[-1]["contract_abi"])
        self.addresses = tuple(env.accounts) + (
            (self.contract.address,) if self.contract is not None else ()
        )
        self._call_index = 0
        env.record_checkpoint("deployment", 0)

    def call(self, plan: dict) -> None:
        """Checkpoint non-resource EVM failures, never setup or backend errors."""
        with _LOCK:
            from tests.evm_backends.base_env import EvmError
            if self.contract is None:
                raise ValueError("Cannot call a contract whose deployment failed")

            function_name = plan["function"]
            arguments = plan.get("args", [])
            candidates = [
                item for item in self.abi
                if item["type"] == "function" and item["name"] == function_name
                and len(item["inputs"]) == len(arguments)
            ]
            if len(candidates) != 1:
                raise ValueError(f"Expected one ABI entry for {function_name!r} with {len(arguments)} arguments")
            decoded = _decode_arguments(candidates[0]["inputs"], arguments)
            function = getattr(self.contract, function_name)
            self.env.clear_transient_storage()
            try:
                function(*decoded, value=plan.get("value", 0))
            except EvmError as error:
                if not self.env.is_execution_failure(error):
                    raise
                # Upstream BaseEnv already exported call_succeeded=False.
            self.env.record_checkpoint("call", self._call_index)
            self._call_index += 1
