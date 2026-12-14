"""Opt-in checks of --mutate against the pinned compiler and both emitted runners."""
from __future__ import annotations

from collections import Counter
import csv
import json
import os
from pathlib import Path
from shutil import which
import subprocess
import sys
import tempfile
import unittest

from bytecode_state_fuzz import PROFILED_RUNNER, ROOT, RUNNER, main, replay
from hol_coverage import ProfileIndex

NAMES = PROFILED_RUNNER.with_suffix(".names.tsv")
LOOPING = """total: public(uint256)

@external
def run(x: uint256, flag: bool) -> uint256:
    acc: uint256 = x % 7
    for i: uint256 in range(x, bound=8):
        acc += i % 3
    if acc > 3 and flag:
        acc += 2
    assert acc <= 9 or flag
    self.total = acc if flag else x // 3
    return acc
"""
# The HOL frontend refuses unbounded dynamic arrays, a pinned-compiler feature.
UNBOUNDED = """struct Batch:
    owner: address
    values: DynArray[uint256, INF]

@external
def echo(b: Batch) -> Batch:
    copy: Batch = b
    return copy
"""


def deployment(case: Path) -> dict:
    traces = json.loads((case / "traces.json").read_text())
    return next(trace for trace in traces if trace["trace_type"] == "deployment")

SLOW_RUNNER = """#!/usr/bin/env python3
import pathlib, sys, time
time.sleep(0.6)
pathlib.Path("mlmon.out").write_text("")
print('{"name": "case", "status": "passed"}')
"""


class ProfiledReplayTests(unittest.TestCase):
    def test_profiled_replay_gets_more_time_than_a_plain_one(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            runner = Path(directory) / "runner"
            runner.write_text(SLOW_RUNNER)
            runner.chmod(0o755)
            traces = Path(directory) / "case" / "traces.json"
            traces.parent.mkdir()
            traces.write_text("[]")
            self.assertEqual(replay(runner, traces, 0.3)["status"], "native-timeout")
            self.assertEqual(replay(runner, traces, 0.3, save_profile=True)["status"], "passed")

@unittest.skipUnless(os.environ.get("VYPER_STATE_VYPER") and PROFILED_RUNNER.is_file()
                     and RUNNER.is_file() and which("mlprof"),
                     "set VYPER_STATE_VYPER and build both runners (tools/emit_run_test.py [--profile])")
class MutateIntegrationTests(unittest.TestCase):
    def setUp(self) -> None:
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)

    def test_reached_counters_match_the_report_cli(self) -> None:
        # The fixture's unexpected-storage case fails on purpose, so the exit code is 1.
        subprocess.run([str(PROFILED_RUNNER),
                        str(ROOT / "tests/fixtures/run_test_json/checkpoint_message_calls.json")],
                       cwd=self.directory, capture_output=True)
        profile = self.directory / "mlmon.out"
        report = subprocess.run([sys.executable, str(ROOT / "tools/hol_coverage.py"),
                                 str(PROFILED_RUNNER), str(NAMES), str(profile)],
                                check=True, capture_output=True, text=True).stdout
        rows = list(csv.DictReader(report.splitlines(), delimiter="\t"))
        theories = frozenset(row["hol_constant"].partition(".")[0] for row in rows)
        index = ProfileIndex.from_runner(PROFILED_RUNNER, NAMES, theories)
        hit = Counter(f"{row['hol_constant']} {row['site']} {row['file']}:{row['line']}"
                      for row in rows if row["hits"] not in ("", "0"))
        self.assertTrue(hit)
        self.assertEqual(Counter(index.sites[counter] for counter in index.reached(profile)), hit)

    def test_campaign_keeps_abi_and_reports_frontend_refusals(self) -> None:
        seeds = self.directory / "seeds"
        for name, source, calls in (("looping", LOOPING, [{"function": "run", "args": [3, True]}]),
                                    ("unbounded", UNBOUNDED, [])):
            (seeds / name).mkdir(parents=True)
            (seeds / name / "source.vy").write_text(source)
            (seeds / name / "calls.json").write_text(json.dumps({"calls": calls}))
        out = self.directory / "run"
        code = main(["--vyper", os.environ["VYPER_STATE_VYPER"], "--mutate", str(seeds),
                     "--count", "6", "--jobs", "2", "--sequences-per-program", "2",
                     "--out", str(out)])
        report = json.loads((out / "report.json").read_text())
        self.assertEqual(code, 0, report)
        self.assertEqual(report["exitcode"], 0)
        self.assertEqual(report["corpus"][0]["name"], "candidate_000000")
        self.assertTrue(report["covered"])
        (refusal,) = report["unsupported"]
        self.assertRegex(refusal, r"^Fail: trace \d+: ")
        self.assertFalse((out / "candidate_000001_venom").exists())

        seed = out / "candidate_000000_venom"
        self.assertEqual(json.loads((seed / "calls.json").read_text())["calls"],
                         [{"function": "run", "args": [3, True]}])
        self.assertNotEqual(json.loads((seed / "sequence_001/calls.json").read_text())["calls"],
                            json.loads((seed / "calls.json").read_text())["calls"])
        abi = deployment(seed)["contract_abi"]
        for entry in report["corpus"]:
            case = out / f"{entry['name']}_venom"
            self.assertTrue((case / "mlmon.out").is_file())
            self.assertEqual(deployment(case)["contract_abi"], abi)
            self.assertTrue((out / f"{entry['name']}_legacy" / "report.json").is_file())


if __name__ == "__main__":
    unittest.main()
