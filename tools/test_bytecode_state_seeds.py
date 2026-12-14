"""Check which exported upstream tests become state-fuzzer seeds, and how."""

import importlib.util
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

ADDRESS = "0x" + "ab" * 20
DEPLOYMENT = {
    "trace_type": "deployment", "deployment_type": "source", "deployment_succeeded": True,
    "deployed_address": ADDRESS, "source_code": "# store\n", "annotated_ast": {"ast": {"body": []}},
    "solc_json": {"sources": {"main.vy": {}}},
    "contract_abi": [{"type": "function", "name": "store", "inputs": [{"type": "uint256"},
                                                                     {"type": "bytes"}]}],
    "calldata": "", "value": 0,
}

GAS_AST = {"ast": {"body": [{"ast_type": "FunctionDef", "decorator_list": [], "body": [
    {"ast_type": "Return", "value": {"ast_type": "Attribute", "attr": "gas",
                                     "value": {"ast_type": "Name", "id": "msg"}}}]}]}}
RAW_RETURN_AST = {"ast": {"body": [{"ast_type": "FunctionDef", "body": [],
                                    "decorator_list": [{"ast_type": "Name", "id": "raw_return"}]}]}}


def call(calldata: bytes, value: int = 0) -> dict:
    return {"trace_type": "call", "call_args": {"to": ADDRESS, "calldata": calldata.hex(), "value": value}}


@unittest.skipUnless(importlib.util.find_spec("eth_abi"), "needs the pinned Vyper test environment")
class ExtractSeedsTests(unittest.TestCase):
    def test_fixture_deps_resolve_across_files_and_skips_are_counted(self) -> None:
        from eth_abi import encode
        from eth_utils import keccak

        from bytecode_state_seeds import SeedCall, Skip, extract_seeds

        store = call(keccak(text="store(uint256,bytes)")[:4]
                     + encode(["uint256", "bytes"], [7, b"\x01\x02"]), 3)
        with TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "a.json").write_text(json.dumps({
                "contract": {"item_type": "fixture", "traces": [DEPLOYMENT]},
                "test_store": {"item_type": "test", "deps": ["contract"], "traces": [store]},
                "test_fallback": {"item_type": "test", "deps": ["contract"], "traces": [call(b"")]},
            }))
            (root / "b.json").write_text(json.dumps({
                "test_again": {"item_type": "test", "deps": ["vyper-test-exports/a.json/contract"],
                               "traces": [store]},
                "test_two": {"item_type": "test", "traces": [DEPLOYMENT, DEPLOYMENT]},
                "test_gas": {"item_type": "test", "traces": [DEPLOYMENT | {"annotated_ast": GAS_AST}]},
                "test_raw_return": {"item_type": "test",
                                    "traces": [DEPLOYMENT | {"annotated_ast": RAW_RETURN_AST}]},
            }))
            seeds, skipped = extract_seeds(root)
        self.assertEqual([seed.test for seed in seeds], ["vyper-test-exports/a.json/test_store"])
        self.assertEqual(seeds[0].calls, (SeedCall(function="store", args=[7, "0x0102"], value=3),))
        self.assertEqual(skipped, {Skip.RAW_CALL: 1, Skip.DUPLICATE: 1, Skip.SEVERAL_DEPLOYMENTS: 1,
                                   Skip.READS_GAS: 1, Skip.RAW_RETURN: 1})


if __name__ == "__main__":
    unittest.main()
