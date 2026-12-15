"""Checks of native_export_parity's corpus selection and runner verdicts."""

from __future__ import annotations

import json
from collections import Counter
import importlib.util
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
import unittest.mock
from unittest.mock import patch

import native_export_parity as nep
from hol_script import HolScript


def deployment(source: str, **changes: object) -> dict:
    trace = {"trace_type": "deployment", "deployment_type": "source",
             "deployment_succeeded": True, "compiler_settings": nep.ORACLE_SETTINGS,
             "solc_json": {"sources": {"a.vy": {}}}, "source_code": source}
    return trace | changes


class CollectTests(unittest.TestCase):
    def test_keeps_one_contract_per_source_and_counts_the_rest(self) -> None:
        traces = [deployment("x: uint256"), deployment("x: uint256"),
                  deployment("y: uint256", compiler_settings={"optimize": "gas"}),
                  deployment("z: uint256", deployment_type="ir"),
                  deployment("v: uint256", deployment_succeeded=False),
                  {"trace_type": "call"}]
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "t.json").write_text(json.dumps({"test_a": {"traces": traces}}))
            contracts, skipped = nep.collect(Path(d))
        self.assertEqual([(c.test, c.source) for c in contracts],
                         [("t::test_a", "x: uint256"), ("t::test_a", "v: uint256")])
        self.assertEqual(skipped, {"deployments at other compiler settings": 1,
                                   "ir deployments": 1})

    @staticmethod
    def linked(main: str, search: str, lib: str) -> dict:
        prefix = "" if search == "." else search + "/"
        return deployment("import lib\nx: uint256", solc_json={
            "sources": {main: {"content": "import lib\nx: uint256"},
                        prefix + "lib.vy": {"content": lib}},
            "settings": {"search_paths": [search], "outputSelection": {main: ["*"]}}})

    def test_a_deployment_of_several_files_keeps_them_under_an_id_of_their_text(self) -> None:
        traces = [self.linked("unknown_1.vy", ".", "y: uint256"),
                  self.linked("tmp/unknown_7.vy", "tmp", "y: uint256"),
                  self.linked("unknown_2.vy", ".", "z: uint256")]
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "t.json").write_text(json.dumps({"test_a": {"traces": traces}}))
            contracts, _ = nep.collect(Path(d))
        self.assertEqual([c.imports for c in contracts],
                         [{"lib.vy": "y: uint256"}, {"lib.vy": "z: uint256"}])
        self.assertNotEqual(contracts[0].id, contracts[1].id)

    def test_a_source_outside_the_search_path_is_refused(self) -> None:
        trace = self.linked("tmp/unknown_1.vy", "tmp", "y: uint256")
        trace["solc_json"]["sources"]["other/lib.vy"] = trace["solc_json"]["sources"].pop("tmp/lib.vy")
        with self.assertRaises(SystemExit):
            nep.deployed_contract(trace, "t::test_a")


class ClassifyTests(unittest.TestCase):
    def test_verdicts(self) -> None:
        self.assertEqual(nep.classify("PASS a 0.1s sp=T"), ("a", "match", ""))
        self.assertEqual(nep.classify("FAIL a 0.1s sp=T: deploy differs"),
                         ("a", "mismatch", "deploy differs"))
        self.assertEqual(nep.classify("FAIL a 0.1s sp=F: deploy differs"),
                         ("a", "outside", "deploy differs"))
        self.assertEqual(nep.classify("PASS a 0.1s sp=F"), ("a", "outside", "bytes equal"))
        self.assertEqual(nep.classify("PASS a 0.1s sp=F modules=2"), ("a", "match", ""))
        self.assertEqual(nep.classify("FAIL a 0.1s sp=F modules=2: deploy differs"),
                         ("a", "mismatch", "deploy differs"))
        self.assertEqual(nep.classify("REJECT a 0.1s: frontend"), ("a", "rejected", "frontend"))
        self.assertEqual(nep.classify("FAIL a 0.1s: exception: Bind"),
                         ("a", "error", "exception: Bind"))

    def test_gate(self) -> None:
        self.assertEqual(nep.gate("FAIL a 0.1s sp=T: deploy differs"), "T")
        self.assertEqual(nep.gate("PASS a 0.1s sp=F"), "F")
        self.assertEqual(nep.gate("FAIL a 0.1s sp=F modules=2: deploy differs"), "unit")
        self.assertEqual(nep.gate("REJECT a 0.1s: frontend"), "-")


@unittest.skipUnless(nep.RUNNER.is_file(), "needs the native JSON runner")
class NativeFrontendTests(unittest.TestCase):
    @unittest.skipUnless(importlib.util.find_spec("vyper"), "needs the pinned Vyper")
    def test_runtime_shift_matches_oracle_with_shadowed_name(self) -> None:
        name = "builtin_shadow_shift"
        fixture = nep.ROOT / "tests/fixtures/check_contract" / (name + ".json")
        source = fixture.with_suffix(".vy").read_text()
        contract = nep.Contract(name, f"t::{name}", source)
        with tempfile.TemporaryDirectory() as d:
            fixture_dir = Path(d)
            self.assertIsNone(nep.write_fixture(contract, fixture_dir))
            for stale_annotation in (False, True):
                with self.subTest(stale_annotation=stale_annotation):
                    frontend = json.loads(fixture.read_text())
                    if stale_annotation:
                        call = frontend["ast"]["body"][-1]["body"][0]["value"]
                        call["folded_value"] = json.loads('{"ast_type":"Int","value":8}')
                    (fixture_dir / fixture.name).write_text(json.dumps(frontend))
                    result = subprocess.run([nep.RUNNER, fixture_dir, name], capture_output=True,
                                            text=True, check=False)
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    self.assertRegex(result.stdout, rf"^PASS {name} ")

    @unittest.skipUnless(importlib.util.find_spec("vyper"), "needs the pinned Vyper")
    def test_compiles_folded_shift_without_annotation(self) -> None:
        source = "@external\ndef f() -> uint256:\n    return shift(1, 3)\n"
        contract = nep.Contract("folded_shift", "t::folded_shift", source)
        with tempfile.TemporaryDirectory() as d:
            fixture_dir = Path(d)
            self.assertIsNone(nep.write_fixture(contract, fixture_dir))
            fixture = fixture_dir / (contract.id + ".json")
            frontend = json.loads(fixture.read_text())
            call = frontend["ast"]["body"][0]["body"][0]["value"]
            del call["folded_value"]
            fixture.write_text(json.dumps(frontend))
            result = subprocess.run([nep.RUNNER, fixture_dir, contract.id],
                                    capture_output=True, text=True, check=False)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


class CheckerTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("holbuild") and not os.getenv("HOLBUILD_REMOTE_EXEC_CURL_CONFIG"),
                         "requires standalone holbuild")
    def test_real_cli_without_a_coordinator_selects_local_run(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            session = HolScript(nep.ROOT, Path(directory))
            driver = session.inputs / "probe.sml"
            driver.write_text("val _ = ();")
            result = subprocess.run(
                ["holbuild", "run-action", "--script", str(driver), "--streams",
                 "--outputs-dir", str(session.outputs), "hol:bool"],
                cwd=nep.ROOT, capture_output=True, text=True, timeout=30,
            )
            local = subprocess.CompletedProcess([], 0, "", "")
            with patch.object(subprocess, "run", side_effect=[None, result, local]) as calls:
                session.run("val _ = ();", support=[], loads=[], timeout=1)
            self.assertEqual(calls.call_args.args[0][:2], ["holbuild", "run"], result.stderr)

    def test_check_kind(self) -> None:
        self.assertEqual(nep.check_kind('Fail "check_contract returned NONE"'), "reject")
        self.assertEqual(nep.check_kind('Fail "check_contract returned if x then SOME a else NONE"'),
                         "undecided")
        self.assertEqual(nep.check_kind('frontend: Fail "vyperCheckContractFrontendLib: rejected"'),
                         "frontend")
        self.assertEqual(nep.check_kind("HOL_ERR"), "error")

    def test_check_contracts_reads_the_checker_output(self) -> None:
        out = ("CHECKED /w/a.json\n"
               "CHECKER-REJECT /w/b.json: Fail \"check_contract returned NONE\"\n"
               "CHECKER-REJECT /w/c.json: frontend: JSONError\n")
        done = unittest.mock.Mock(stdout=out, stderr="", returncode=0)
        with tempfile.TemporaryDirectory() as d, patch.object(nep, "check_programs", return_value=done):
            self.assertEqual(nep.check_contracts(Path(d), ["a", "b", "c"]),
                             {"a": "accept", "b": "reject", "c": "frontend"})
            with self.assertRaises(SystemExit):
                nep.check_contracts(Path(d), ["a", "b", "c", "d"])
            done.returncode = 1
            with self.assertRaises(SystemExit):
                nep.check_contracts(Path(d), ["a", "b", "c"])

    def test_write_fixture_drops_an_earlier_runs_files(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "x.hex").write_text("deploy=60\nruntime=00\n")
            with patch.object(nep, "compile_contract", side_effect=ImportError("boom")):
                with self.assertRaises(ImportError):
                    nep.write_fixture(nep.Contract("x", "t::x", "y: uint256"), Path(d))
            self.assertFalse((Path(d) / "x.hex").exists())

    @unittest.skipUnless(importlib.util.find_spec("vyper"), "needs the pinned Vyper")
    def test_compile_contract_ignores_earlier_compiles(self) -> None:
        sqrt = "import math\n@external\ndef f() -> decimal:\n    return math.sqrt(2.0)\n"
        isqrt = "import math\n@external\ndef f() -> uint256:\n    return math.isqrt(2)\n"
        alone = nep.compile_contract(nep.Contract("a", "t::a", sqrt))
        nep.compile_contract(nep.Contract("b", "t::b", isqrt))
        self.assertEqual(nep.compile_contract(nep.Contract("a", "t::a", sqrt)), alone)

    @unittest.skipUnless(importlib.util.find_spec("vyper"), "needs the pinned Vyper")
    def test_compile_contract_resolves_the_recorded_files(self) -> None:
        main = "import lib\n@external\ndef f() -> uint256:\n    return lib.g()\n"
        lib = "@internal\ndef g() -> uint256:\n    return 7\n"
        frontend, _ = nep.compile_contract(nep.Contract("a", "t::a", main, {"lib.vy": lib}))
        self.assertIn("lib.vy", frontend)

    @unittest.skipUnless(importlib.util.find_spec("vyper"), "needs the pinned Vyper")
    def test_sparse_selector_applies_to_its_compile_only(self) -> None:
        def contract(n: int) -> str:
            return "".join(f"@external\ndef f{i}() -> uint256:\n    return {i}\n" for i in range(n))
        four, three = nep.Contract("a", "t::a", contract(4)), nep.Contract("b", "t::b", contract(3))
        linear = nep.compile_contract(four)
        self.assertNotEqual(nep.compile_contract(four, sparse=True), linear)
        with self.assertRaises(nep.KeptLinearSelector):
            nep.compile_contract(three, sparse=True)
        self.assertEqual(nep.compile_contract(four), linear)

    @unittest.skipUnless(importlib.util.find_spec("vyper"), "needs the pinned Vyper")
    def test_write_fixture_reports_a_kept_linear_selector(self) -> None:
        with tempfile.TemporaryDirectory() as d, \
                patch.object(nep, "compile_contract", side_effect=nep.KeptLinearSelector):
            self.assertEqual(nep.write_fixture(nep.Contract("x", "t::x", "y: uint256"), Path(d),
                                               sparse=True), nep.LINEAR)
            self.assertFalse((Path(d) / "x.hex").exists())

    def test_sparse_check_runs_the_sparse_runner_without_the_known_list_and_leaves_units_out(self) -> None:
        contracts = [nep.Contract("a", "t::a", ""), nep.Contract("b", "t::b", ""),
                     nep.Contract("c", "t::c", "", {"lib.vy": ""})]
        done = unittest.mock.Mock(stdout="PASS b 0.1s sp=T\nFAIL c 0.1s sp=F modules=2: "
                                         "exception: no sparse selector\n", stderr="", returncode=0)
        with tempfile.TemporaryDirectory() as d, \
                patch.object(nep, "compile_all",
                             return_value=(contracts, [nep.LINEAR, None, None], Counter())), \
                patch.object(nep, "KNOWN", Path(d) / "absent.txt"), \
                patch.object(nep.subprocess, "run", return_value=done) as run:
            verdicts, _ = nep.check(Path(d), Path(d), 1, None, False, sparse=True)
        self.assertEqual(run.call_args.kwargs["env"]["NATIVE_PARITY_SELECTOR"], "sparse")
        self.assertEqual([(v.contract.id, v.verdict) for v in verdicts], [("a", "linear"), ("b", "match"), ("c", "outside")])

    def test_linear_check_drops_an_inherited_selector(self) -> None:
        contracts = [nep.Contract("b", "t::b", "")]
        done = unittest.mock.Mock(stdout="PASS b 0.1s sp=T\n", stderr="", returncode=0)
        with tempfile.TemporaryDirectory() as d, \
                patch.dict(nep.os.environ, {"NATIVE_PARITY_SELECTOR": "sparse"}), \
                patch.object(nep, "compile_all", return_value=(contracts, [None], Counter())), \
                patch.object(nep, "KNOWN", Path(d) / "absent.txt"), \
                patch.object(nep.subprocess, "run", return_value=done) as run:
            Path(d, "absent.txt").write_text("")
            nep.check(Path(d), Path(d), 1, None, False)
        self.assertNotIn("NATIVE_PARITY_SELECTOR", run.call_args.kwargs["env"])

    def test_swapped_check_drops_an_inherited_selector_and_dump(self) -> None:
        contracts = [nep.Contract("b", "t::b", "")]
        done = unittest.mock.Mock(stdout="PASS b 0.1s sp=T\n", stderr="", returncode=0)
        with tempfile.TemporaryDirectory() as d, \
                patch.dict(nep.os.environ, {"NATIVE_PARITY_SELECTOR": "sparse",
                                            "NATIVE_PARITY_DUMP": d}), \
                patch.object(nep, "known_mismatches", return_value={"b": nep.Known("bytes", "decode-guards")}), \
                patch.object(nep, "compile_all", return_value=(contracts, [None], Counter())), \
                patch.object(nep.subprocess, "run", return_value=done) as run:
            _, ok = nep.check_swapped(Path(d), Path(d), 1)
        self.assertTrue(ok)
        self.assertNotIn("NATIVE_PARITY_SELECTOR", run.call_args.kwargs["env"])
        self.assertNotIn("NATIVE_PARITY_DUMP", run.call_args.kwargs["env"])

    def test_swapped_check_needs_one_verdict_per_contract_and_exit_0(self) -> None:
        contracts = [nep.Contract("a", "t::a", ""), nep.Contract("b", "t::b", "")]
        known = {"a": nep.Known("bytes", "decode-guards"), "b": nep.Known("bytes", "decode-guards")}
        repeated = unittest.mock.Mock(stdout="PASS a 0.1s\nPASS a 0.1s\n", stderr="", returncode=0)
        failed = unittest.mock.Mock(stdout="PASS a 0.1s\nPASS b 0.1s\n", stderr="", returncode=1)
        with tempfile.TemporaryDirectory() as d, \
                patch.object(nep, "known_mismatches", return_value=known), \
                patch.object(nep, "compile_all", return_value=(contracts, [None, None], Counter())):
            with patch.object(nep.subprocess, "run", return_value=repeated), \
                    self.assertRaises(SystemExit):
                nep.check_swapped(Path(d), Path(d), 1)
            with patch.object(nep.subprocess, "run", return_value=failed):
                text, ok = nep.check_swapped(Path(d), Path(d), 1)
        self.assertFalse(ok)
        self.assertIn("runner exited 1", text)

    def test_swapped_check_fails_with_no_decode_guards_rows(self) -> None:
        with tempfile.TemporaryDirectory() as d, \
                patch.object(nep, "known_mismatches", return_value={"a": nep.Known("bytes", "other")}), \
                patch.object(nep, "compile_all") as compile_all, \
                patch.object(nep.subprocess, "run") as run:
            text, ok = nep.check_swapped(Path(d), Path(d), 1)
        compile_all.assert_not_called()
        run.assert_not_called()
        self.assertFalse(ok)
        self.assertIn("no decode-guards rows", text)

    def test_swapped_check_with_nothing_compiled_skips_the_runner(self) -> None:
        contracts = [nep.Contract("b", "t::b", "")]
        with tempfile.TemporaryDirectory() as d, \
                patch.object(nep, "known_mismatches", return_value={"b": nep.Known("bytes", "decode-guards")}), \
                patch.object(nep, "compile_all", return_value=(contracts, ["vyper error"], Counter())), \
                patch.object(nep.subprocess, "run") as run:
            text, ok = nep.check_swapped(Path(d), Path(d), 1)
        run.assert_not_called()
        self.assertFalse(ok)
        self.assertIn("not compiled  b t::b: vyper error", text)

    def test_sparse_check_with_only_linear_contracts_skips_the_runner(self) -> None:
        contracts = [nep.Contract("a", "t::a", "")]
        with tempfile.TemporaryDirectory() as d, \
                patch.object(nep, "compile_all", return_value=(contracts, [nep.LINEAR], Counter())), \
                patch.object(nep.subprocess, "run") as run:
            verdicts, _ = nep.check(Path(d), Path(d), 1, None, False, sparse=True)
        run.assert_not_called()
        self.assertEqual([(v.contract.id, v.verdict) for v in verdicts], [("a", "linear")])


class BytesTests(unittest.TestCase):
    def test_sameness(self) -> None:
        a = {"deploy": "60", "runtime": "00"}
        self.assertEqual(nep.sameness(a, dict(a)), "same")
        self.assertEqual(nep.sameness(a, {"deploy": "61", "runtime": "00"}), "deploy")
        self.assertEqual(nep.sameness(a, {"deploy": "60", "runtime": "01"}), "runtime")
        self.assertEqual(nep.sameness(a, {"deploy": "61", "runtime": "01"}), "both")
        self.assertEqual(nep.sameness(a, None), "n/a")

    def test_code(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "a.hex"
            self.assertIsNone(nep.code(path))
            path.write_text("deploy=60\nruntime=00\n")
            self.assertEqual(nep.code(path), {"deploy": "60", "runtime": "00"})


class ReportTests(unittest.TestCase):
    def verdicts(self) -> list:
        same = {f"{a}/{b}": "same" for a, b in nep.PAIRS}
        return [
            nep.Verdict(nep.Contract("a", "t::a", ""), "match", "", "T", "accept", same),
            nep.Verdict(nep.Contract("b", "t::b", ""), "outside", "deploy differs", "F", "reject",
                        same | {"patched/HOL": "deploy", "stock/HOL": "deploy"}),
            nep.Verdict(nep.Contract("c", "t::c", ""), "vyper-error", "StructureException: x")]

    def test_totals_and_lines(self) -> None:
        text = nep.report(self.verdicts(), Counter())
        self.assertIn("supported_program: 1 sp=T, 1 sp=F, 0 units of several modules, 1 not reached\n", text)
        self.assertIn("check_contract: 1 accept, 1 reject, 0 undecided, 0 frontend, 0 error, "
                      "1 not checked\n", text)
        self.assertIn("patched vs HOL bytes: 1 same, 1 deploy, 0 runtime, 0 both, 1 n/a\n", text)
        self.assertIn("outside     b sp=F chk=reject stock/patched=same patched/HOL=deploy "
                      "stock/HOL=deploy t::b: deploy differs\n", text)
        self.assertIn("vyper-error c sp=- chk=- t::c: StructureException: x\n", text)

    def test_cross_table(self) -> None:
        self.assertEqual(nep.cross_table(self.verdicts())[1:], [
            "             vyper-error     outside       match",
            "accept                 0           0           1",
            "reject                 0           1           0",
            "not checked            1           0           0"])

    def test_without_the_checker(self) -> None:
        verdicts = self.verdicts()
        for v in verdicts:
            v.checker = "-"
        text = nep.report(verdicts, Counter())
        self.assertNotIn("check_contract", text)
        self.assertIn("match       a sp=T stock/patched=same", text)


class KnownTests(unittest.TestCase):
    def test_reasons_may_start_with_a_hash(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            known = Path(d) / "known.txt"
            known.write_text("# header\nabc bytes #543  # some::test\ndef none decode-guards\n")
            with patch.object(nep, "KNOWN", known):
                self.assertEqual(nep.known_mismatches(), {"abc": nep.Known("bytes", "#543"),
                                                          "def": nep.Known("none", "decode-guards")})

    def test_outcomes(self) -> None:
        self.assertEqual(nep.outcome("deploy differs at byte 3 (expected 1 bytes, got 2)"), "bytes")
        self.assertEqual(nep.outcome("runtime differs at byte 3"), "bytes")
        self.assertEqual(nep.outcome("compiler returned NONE"), "none")
        self.assertEqual(nep.outcome("stuck: FAPPLY"), "stuck")
        self.assertEqual(nep.outcome("exception: Bind"), "exception")


if __name__ == "__main__":
    unittest.main()
