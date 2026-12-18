"""Behavior regressions for the built native runner's JSON input boundary.

Build tests/.emit/run-test first, then run: python3 tools/test_run_test_cli.py
"""

from __future__ import annotations

import copy
import json
import subprocess
import tempfile
import unittest
from pathlib import Path


RUNNER = Path(__file__).resolve().parents[1] / "tests/.emit/run-test"


class NativeInputTests(unittest.TestCase):
    def run_document(self, document: str, source: str) -> subprocess.CompletedProcess[str]:
        command = [str(RUNNER), "--dump-input"]
        if source == "stdin":
            return subprocess.run(command, input=document, text=True, capture_output=True,
                                  check=False)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "case.json"
            path.write_text(document)
            return subprocess.run(command + [str(path)], text=True, capture_output=True,
                                  check=False)

    def passed_input(self, traces: list[dict], source: str) -> str:
        result = self.run_document(json.dumps(traces), source)
        self.assertEqual(result.returncode, 0, result.stderr or result.stdout)
        records = [json.loads(line) for line in result.stdout.splitlines()]
        self.assertEqual(len(records), 1)
        self.assertEqual(records[0]["status"], "passed")
        return records[0]["input"]

    def rejected(self, document: str, source: str) -> None:
        result = self.run_document(document, source)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "", "invalid input must not execute any cases")

    @staticmethod
    def balance(address: str) -> list[dict]:
        return [{"trace_type": "set_balance", "address": address, "value": 1}]

    @staticmethod
    def empty_call() -> dict:
        # An unknown target with empty expected output passes without
        # deployment: as a zero-value transfer, or, with calldata, as a raw
        # EVM call to empty code. The dumped input still exposes all imported
        # byte strings and hashes.
        return {
            "trace_type": "call",
            "call_args": {
                "is_modifying": True, "calldata": "", "value": 0, "to": "0x100",
            },
            "env": {
                "tx": {"gas_price": 0, "gas": 1000000, "origin": "0x200",
                       "blob_hashes": []},
                "block": {"block_hashes": {}, "timestamp": 1, "number": 1,
                          "blob_basefee": 1},
            },
            "output": "",
        }

    def test_unicode_case_name_round_trip(self) -> None:
        name = "test_café_λ"
        document = json.dumps({
            name: {"item_type": "test", "deps": [],
                   "traces": [{"trace_type": "clear_transient_storage"}]},
        })
        for source in ("stdin", "file"):
            with self.subTest(source=source):
                result = self.run_document(document, source)
                self.assertEqual(result.returncode, 0, result.stderr)
                record = json.loads(result.stdout)
                self.assertEqual(record["name"], name)
                self.assertEqual(record["status"], "passed")

    def test_export_runs_siblings_after_decode_error(self) -> None:
        fixture = RUNNER.parents[1] / "fixtures/run_test_json/basic.json"
        exported = json.loads(fixture.read_text())
        passing = exported["test_basic_code"]
        deployment = copy.deepcopy(exported["setup"]["traces"][0])
        function = deployment["annotated_ast"]["ast"]["body"][0]
        product = function["body"][0]["value"]
        rejected_call = {
            "ast_type": "Call",
            "func": {"ast_type": "Name", "id": "shift"},
            "args": [],
            "keywords": [],
            "type": product["type"],
        }
        function["args"]["defaults"] = [{**product, "left": rejected_call}]
        document = json.dumps({
            "setup": exported["setup"],
            "before": passing,
            "refused": {**passing, "traces": [deployment, *passing["traces"]]},
            "after": passing,
        })
        result = self.run_document(document, "file")
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stderr, "")
        records = [json.loads(line) for line in result.stdout.splitlines()]
        self.assertEqual([(row["name"], row["status"]) for row in records],
                         [("before", "passed"), ("refused", "decode-error"),
                          ("after", "passed")])
        self.assertIn("frontend rejected an expression", records[1]["error"])
        self.assertNotIn("input", records[1])
        self.assertNotIn("result", records[1])

    def test_dump_input_requires_raw_storage(self) -> None:
        result = subprocess.run(
            [str(RUNNER), "--live-storage", "--dump-input"],
            input='[{"trace_type":"clear_transient_storage"}]',
            text=True, capture_output=True, check=False,
        )
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout, "")
        self.assertIn("--dump-input requires raw storage comparison", result.stderr)

    def test_single_document_and_json_whitespace(self) -> None:
        document = json.dumps([{"trace_type": "clear_transient_storage"}])
        for source in ("stdin", "file"):
            for suffix in ("", " \t\r\n", "\n" * 16384):
                with self.subTest(source=source, suffix_length=len(suffix)):
                    result = self.run_document(document + suffix, source)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    records = [json.loads(line) for line in result.stdout.splitlines()]
                    self.assertEqual(len(records), 1)
                    self.assertEqual(records[0]["status"], "passed")

    def test_trailing_content_is_rejected_before_execution(self) -> None:
        document = json.dumps([{"trace_type": "clear_transient_storage"}])
        for source in ("stdin", "file"):
            for suffix in (" NOT_JSON", " {}", " " + document,
                           "\n" * 16384 + "null", "\v", "\f", "\x00",
                           " /* not JSON whitespace */"):
                with self.subTest(source=source, suffix=suffix[-40:]):
                    self.rejected(document + suffix, source)

    def test_address_hex_scanning(self) -> None:
        for source in ("stdin", "file"):
            expected = self.passed_input(self.balance("01"), source)
            for address in ("0x01", "0X01", "1"):
                with self.subTest(source=source, address=address):
                    self.assertEqual(self.passed_input(self.balance(address), source), expected)
            for address in ("", "0x", "0X", "0x01junk", "01 ",
                            "-1", "+1", "~1", "-0x01", "+0X01",
                            " -1", "\t+1", "\n~1"):
                with self.subTest(source=source, address=address):
                    self.rejected(json.dumps(self.balance(address)), source)

    def test_bytes32_hex_scanning_and_empty_hash_normalization(self) -> None:
        for source in ("stdin", "file"):
            for field in ("block_hashes", "blob_hashes"):
                def trace(word: str) -> dict:
                    call = self.empty_call()
                    if field == "block_hashes":
                        call["env"]["block"][field] = {"0": word}
                    else:
                        call["env"]["tx"][field] = [word]
                    return call

                expected = self.passed_input([trace("01")], source)
                for word in ("0x01", "0X01", "1"):
                    with self.subTest(source=source, field=field, word=word):
                        self.assertEqual(self.passed_input([trace(word)], source), expected)
                for word in ("0x", "0X", "01junk", "01 ",
                             "-1", "+1", "~1", "-0x01", "+0X01",
                             " -1", "\t+1", "\n~1"):
                    with self.subTest(source=source, field=field, word=word):
                        self.rejected(json.dumps([trace(word)]), source)
                # The trace schema explicitly normalizes empty hashes to zero.
                with self.subTest(source=source, field=field, word=""):
                    self.assertEqual(self.passed_input([trace("")], source),
                                     self.passed_input([trace("0")], source))

    def test_block_hash_keys_are_unbounded_and_sorted(self) -> None:
        for source in ("stdin", "file"):
            for block_number in (2147483649, 2**63 + 1):
                with self.subTest(source=source, block_number=block_number):
                    call = self.empty_call()
                    block = call["env"]["block"]
                    block["number"] = block_number
                    block["block_hashes"] = {str(block_number - 1): "01"}
                    expected = copy.deepcopy(call)
                    # Only descending hash values, not their keys, are encoded.
                    expected["env"]["block"]["block_hashes"] = {"0": "01"}
                    self.assertEqual(self.passed_input([call], source),
                                     self.passed_input([expected], source))
                    block["block_hashes"] = {
                        str(block_number - 2): "02",
                        str(block_number - 1): "01",
                    }
                    expected["env"]["block"]["block_hashes"] = {"1": "01", "0": "02"}
                    self.assertEqual(self.passed_input([call], source),
                                     self.passed_input([expected], source))
                    block["block_hashes"] = {
                        str(block_number - 3): "02",
                        str(block_number - 1): "01",
                    }
                    self.rejected(json.dumps([call]), source)

    def test_frontend_refusal_and_builtin_arity_have_distinct_outcomes(self) -> None:
        fixture = RUNNER.parents[1] / "fixtures/run_test_json/basic.json"
        exported = json.loads(fixture.read_text())
        deployment = exported["setup"]["traces"][0]
        call = exported["test_basic_code"]["traces"][0]
        function = deployment["annotated_ast"]["ast"]["body"][0]
        returned = function["body"][0]
        result_type = returned["value"]["type"]

        for name in ("shift", "as_wei_value", "abs"):
            with self.subTest(builtin=name):
                returned["value"] = {
                    "ast_type": "Call",
                    "func": {"ast_type": "Name", "id": name},
                    "args": [],
                    "keywords": [],
                    "type": result_type,
                }
                result = self.run_document(json.dumps([deployment, call]), "stdin")
                self.assertEqual(result.returncode, 1, result.stderr or result.stdout)
                if name != "abs":
                    self.assertEqual(result.stdout, "")
                    self.assertTrue(result.stderr.startswith("Fail: trace 0: "))
                else:
                    self.assertEqual(result.stderr, "")
                    record = json.loads(result.stdout)
                    self.assertEqual(record["status"], "failed")
                    self.assertIn("Builtin args", record["error"])

    def test_non_utf8_assertion_reason_is_valid_json(self) -> None:
        fixture = RUNNER.parents[1] / "fixtures/run_test_json/basic.json"
        exported = json.loads(fixture.read_text())
        deployment = exported["setup"]["traces"][0]
        function = deployment["annotated_ast"]["ast"]["body"][0]
        string_type = {"name": "String", "length": 32}
        function["args"]["args"][0]["annotation"] = {
            "ast_type": "Subscript",
            "value": {"ast_type": "Name", "id": "String"},
            "slice": {"ast_type": "Int", "value": 32},
        }
        function["func_type"]["argument_types"] = [string_type]
        function["func_type"]["return_type"] = None
        function["returns"] = None
        function["body"] = [{
            "ast_type": "Raise",
            "exc": {"ast_type": "Name", "id": "x", "type": string_type},
        }]
        deployment["source_code"] = "@external\ndef foo(x: String[32]):\n    raise x\n"
        abi = deployment["contract_abi"][0]
        abi["inputs"][0]["type"] = "string"
        abi["outputs"] = []
        call = exported["test_basic_code"]["traces"][0]
        # foo(string), followed by an ABI string containing invalid UTF-8.
        reason = b'\xff\x80"\\\n'
        call["call_args"]["calldata"] = (
            "f31a6969" + f"{32:064x}" + f"{len(reason):064x}"
            + reason.hex() + "00" * (32 - len(reason))
        )
        call["output"] = ""
        document = json.dumps([deployment, call])
        for source in ("stdin", "file"):
            with self.subTest(source=source):
                result = self.run_document(document, source)
                self.assertEqual(result.returncode, 1, result.stderr)
                record = json.loads(result.stdout)
                self.assertEqual(record["status"], "failed")
                self.assertEqual(record["error"],
                                 "AssertException: " + reason.decode("latin-1"))

    def test_byte_strings_keep_permissive_semantics(self) -> None:
        # Flat trace bytes strip lowercase 0x once per HOL/cache layer, not
        # recursively; small values traverse three layers. Odd inputs and
        # invalid nibbles retain keccak's permissive semantics.
        for source in ("stdin", "file"):
            for text, canonical in (("", ""), ("0x", ""), ("a", "0a"),
                                    ("abc", "ab0c"), ("0X01", "0001"),
                                    ("g1", "01"), ("1g", "10"),
                                    ("0x0x01", "01"), ("0x0x0x01", "01"),
                                    ("0x0x0x0x01", "0001"),
                                    ("0x0x0x0x0x01", "000001"),
                                    ("0x0x0x", ""), ("0x0x0xa", "0a"),
                                    ("0x0X01", "0001")):
                with self.subTest(source=source, text=text):
                    call = self.empty_call()
                    call["call_args"]["calldata"] = text
                    expected = copy.deepcopy(call)
                    expected["call_args"]["calldata"] = canonical
                    self.assertEqual(self.passed_input([call], source),
                                     self.passed_input([expected], source))

    def test_flat_byte_prefixes_follow_cache_chunk_boundaries(self) -> None:
        # Sizes are measured after the HOL wrapper's first prefix removal.
        # Medium values use 8 KiB chunks directly; large values enter the
        # cached-flat helper, whose own threshold is checked after stripping.
        cases = (
            ("small_limit", "0x" * 3 + "01" + "00" * (8192 - 3),
             "01" + "00" * (8192 - 3)),
            ("medium_start", "0x" * 3 + "01" + "00" * (8193 - 3),
             "0001" + "00" * (8193 - 3)),
            ("medium_limit", "0x" * 3 + "01" + "00" * (65536 - 3),
             "0001" + "00" * (65536 - 3)),
            ("cached_small_limit", "0x" * 4 + "01" + "00" * (65537 - 4),
             "0001" + "00" * (65537 - 4)),
            ("cached_chunks_start", "0x" * 4 + "01" + "00" * (65538 - 4),
             "01" + "00" * (65538 - 4)),
            ("cached_bounded_prefixes", "0x" * 5 + "01" + "00" * (65539 - 5),
             "0001" + "00" * (65539 - 5)),
            ("medium_later_chunk", "0x" + "aa" * 8192 + "0x01",
             "aa" * 8192 + "01"),
            ("cached_later_chunk", "0x" * 3 + "aa" * 8192 + "0x01" +
             "aa" * (65538 - 8192 - 4),
             "aa" * 8192 + "01" + "aa" * (65538 - 8192 - 4)),
        )
        for source in ("stdin", "file"):
            for name, text, canonical in cases:
                with self.subTest(source=source, case=name):
                    call = self.empty_call()
                    call["call_args"]["calldata"] = text
                    expected = copy.deepcopy(call)
                    expected["call_args"]["calldata"] = canonical
                    self.assertEqual(self.passed_input([call], source),
                                     self.passed_input([expected], source))
            with self.subTest(source=source, case="cached_partial_byte"):
                call = self.empty_call()
                call["call_args"]["calldata"] = "11" * 65536 + "1"
                self.rejected(json.dumps([call]), source)


if __name__ == "__main__":
    unittest.main()
