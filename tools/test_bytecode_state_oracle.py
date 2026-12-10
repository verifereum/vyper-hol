"""Dependency-free regressions for ABI decoding and reference checkpoint fidelity."""

from __future__ import annotations

import subprocess
import tempfile
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import bytecode_state_oracle as oracle


class JsonArgumentTests(unittest.TestCase):
    def test_bytes_arrays_and_nested_tuples_follow_the_abi(self):
        parameters = [
            {"type": "bytes2[2][]"},
            {"type": "tuple[1]", "components": [
                {"name": "label", "type": "string"},
                {"name": "payload", "type": "bytes"},
                {"name": "nested", "type": "tuple[]", "components": [
                    {"type": "bytes1[2]"}, {"type": "uint256"},
                ]},
            ]},
        ]
        values = [
            [["0x0102", "0304"], ["0000", "ffff"]],
            [["0xkeep-as-text", "0x", [[["0x01", "02"], 7]]]],
        ]
        self.assertEqual(oracle._decode_arguments(parameters, values), [
            [[b"\x01\x02", b"\x03\x04"], [b"\x00\x00", b"\xff\xff"]],
            [("0xkeep-as-text", b"", [([b"\x01", b"\x02"], 7)])],
        ])
        # Decoding must not mutate the report's JSON-safe input plan.
        self.assertEqual(values[0][0][0], "0x0102")
        self.assertEqual(values[1][0][1], "0x")

    def test_bad_container_shapes_do_not_drop_arguments(self):
        with self.assertRaises(TypeError):
            oracle._decode_arguments([{"type": "bytes"}], [])
        with self.assertRaises(TypeError):
            oracle._decode_argument({"type": "bytes[]"}, "0x00")
        with self.assertRaises(ValueError):
            oracle._decode_argument({"type": "bytes[2]"}, ["00"])
        with self.assertRaises(TypeError):
            oracle._decode_argument({"type": "tuple", "components": [{"type": "bytes"}]}, [])
        with self.assertRaises(ValueError):
            oracle._decode_argument({"type": "bytes"}, "not hex")


class ProvenanceTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.checkout = self.root / "compiler"
        self.pin = "a" * 40
        (self.root / "VYPER_PIN").write_text(self.pin)
        checkout_state = patch.object(oracle, "_CHECKOUT", None)
        checkout_state.start()
        self.addCleanup(checkout_state.stop)

    def test_wrong_commit_is_rejected_before_imports(self):
        with patch.object(oracle, "_git", return_value="b" * 40):
            with self.assertRaises(oracle.OracleError):
                oracle.verify_vyper(self.checkout, self.root)
        self.assertIsNone(oracle._CHECKOUT)

    def test_dirty_stock_checkout_is_rejected(self):
        with patch.object(oracle, "_git", side_effect=[
            self.pin, str(self.checkout), " M vyper/compiler/__init__.py",
        ]):
            with self.assertRaises(oracle.OracleError):
                oracle.verify_vyper(self.checkout, self.root)
        self.assertIsNone(oracle._CHECKOUT)

    def test_other_patched_tree_is_rejected_before_imports(self):
        with patch.object(oracle, "_git", side_effect=[self.pin, str(self.checkout)]), \
                patch.object(oracle, "working_tree", return_value="c" * 40):
            with self.assertRaises(oracle.OracleError):
                oracle.verify_vyper(self.checkout, self.root, tree="d" * 40)
        self.assertIsNone(oracle._CHECKOUT)

    def test_unsupported_backend_is_rejected_before_loading_compiler(self):
        with patch.object(oracle, "_git", side_effect=[self.pin, str(self.checkout), ""]), \
                patch.object(oracle.importlib.metadata, "version", return_value="0.12.0b1"):
            with self.assertRaises(oracle.OracleError):
                oracle.verify_vyper(self.checkout, self.root)
        self.assertIsNone(oracle._CHECKOUT)

    def test_external_test_namespace_is_rejected(self):
        outside = self.root / "other" / "tests"
        module = SimpleNamespace(__file__=str(outside / "__init__.py"), __path__=[str(outside)])
        with patch.dict(oracle.sys.modules, {"tests": module}):
            with self.assertRaises(oracle.OracleError):
                oracle._check_loaded_paths(self.checkout)

    def test_external_namespace_package_search_path_is_rejected(self):
        inside = self.checkout / "tests"
        module = SimpleNamespace(__file__=None, __path__=[str(inside), str(self.root / "other")])
        # Isolate the package namespace from any actual compiler modules loaded by
        # another test; no compiler import or checkout is needed for this check.
        # Other modules stay loaded, since the check itself imports lazily.
        unrelated = {
            name: loaded for name, loaded in oracle.sys.modules.items()
            if name not in ("vyper", "tests") and not name.startswith(("vyper.", "tests."))
        }
        with patch.dict(oracle.sys.modules, {**unrelated, "tests": module}, clear=True):
            with self.assertRaises(oracle.OracleError):
                oracle._check_loaded_paths(self.checkout)


class WorkingTreeTests(unittest.TestCase):
    def test_tree_covers_untracked_files_and_the_version_module(self):
        with tempfile.TemporaryDirectory() as temporary:
            checkout = Path(temporary)

            def git(*args: str) -> str:
                return subprocess.run(
                    ["git", "-c", "user.name=t", "-c", "user.email=t", "-C", str(checkout), *args],
                    check=True, capture_output=True, text=True,
                ).stdout.strip()

            git("init", "-q")
            (checkout / ".gitignore").write_text("__pycache__/\nvyper/version.py\n")
            (checkout / "vyper").mkdir()
            (checkout / "vyper/compiler.py").write_text("x = 1\n")
            git("add", "-A")
            git("commit", "-qm", "pin")
            (checkout / "vyper/version.py").write_text("version = '1'\n")
            pinned = oracle.working_tree(checkout)
            self.assertNotEqual(pinned, git("rev-parse", "HEAD^{tree}"))
            (checkout / "__pycache__").mkdir()
            (checkout / "__pycache__/compiler.pyc").write_bytes(b"cache")
            self.assertEqual(oracle.working_tree(checkout), pinned)
            trees = {pinned}
            for path, text in (("vyper/version.py", "version = '2'\n"),
                               ("vyper/compiler.py", "x = 2\n"), ("vyper/added.py", "")):
                with self.subTest(path=path):
                    (checkout / path).write_text(text)
                    tree = oracle.working_tree(checkout)
                    self.assertNotIn(tree, trees)
                    trees.add(tree)
            self.assertEqual(git("diff", "--cached", "--name-only"), "")


if __name__ == "__main__":
    unittest.main()
