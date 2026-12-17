"""Protocol guards and opt-in real compiler/py-evm/native integration checks."""
from __future__ import annotations

import json
import os
from pathlib import Path
from shutil import copytree
import subprocess
import sys
import tempfile
import unittest

from bytecode_state_fuzz import ROOT, RUNNER, native_outcome, replay


class NativeProtocolTests(unittest.TestCase):
    def test_contradictory_process_results_are_not_semantic_mismatches(self):
        passed = json.dumps({"name": "case", "status": "passed"})
        failed = json.dumps({"name": "case", "status": "failed", "error": "different state"})
        for code, stdout, stderr in (
            (1, passed, ""), (0, failed, ""), (2, failed, ""),
            (1, failed, "decoder error"), (0, passed, "unexpected warning"),
        ):
            with self.subTest(code=code, stdout=stdout, stderr=stderr):
                self.assertEqual(native_outcome(code, stdout, stderr), "native-error")

    def test_incomplete_and_malformed_results_are_operational_errors(self):
        for output in (
            "", "not json", '{"name":"case"}',
            '{"name":"case","status":"passed"}\n{"name":"case","status":"passed"}',
        ):
            with self.subTest(output=output):
                self.assertEqual(native_outcome(1, output, ""), "native-error")


@unittest.skipUnless(os.environ.get("VYPER_STATE_VYPER"),
                     "set VYPER_STATE_VYPER to a clean VYPER_PIN checkout for real integration")
class StateDriverIntegrationTests(unittest.TestCase):
    def test_supplied_outcomes_include_failed_calls_and_creation_collision(self) -> None:
        source = self.directory / "outcomes.vy"
        source.write_text(r"""
stored: public(uint256)
deployed_child: address

@deploy
def __init__():
    self.deployed_child = raw_create(b"\x60\x00\x60\x00\xf3")

@external
def change(fail: bool):
    self.stored += 1
    assert not fail

@external
@view
def reject():
    assert self.stored == 0

@external
def run(payload: Bytes[32], nonce: uint256, fail: bool) -> bytes32:
    target: address = create_copy_of(self)
    ok: Bytes[36] = abi_encode(False, method_id=method_id("change(bool)"))
    bad: Bytes[36] = abi_encode(True, method_id=method_id("change(bool)"))
    assert raw_call(target, ok, revert_on_failure=False)
    assert not raw_call(target, bad, revert_on_failure=False)
    assert raw_call(target, ok, is_delegate_call=True, revert_on_failure=False)
    assert not raw_call(target, bad, is_delegate_call=True, revert_on_failure=False)
    assert raw_call(target, method_id("stored()"), is_static_call=True, revert_on_failure=False)
    assert not raw_call(target, method_id("reject()"), is_static_call=True, revert_on_failure=False)
    initcode: Bytes[5] = b"\x60\x00\x60\x00\xf3"
    salt: bytes32 = convert(nonce, bytes32)
    assert raw_create(initcode, salt=salt) != empty(address)
    assert raw_create(initcode, salt=salt, revert_on_failure=False) == empty(address)
    assert not fail
    return sha256(payload)

@external
@view
def elliptic(point: uint256[2]) -> uint256[2]:
    return ecadd(point, [0, 0])

@external
@view
def reject_elliptic():
    point: uint256[4] = [1, 3, 0, 0]
    raw_call(convert(6, address), abi_encode(point), is_static_call=True)

@external
@view
def validate_elliptic(payload: Bytes[32], point: uint256[2]) -> uint256[2]:
    assert sha256(payload) != empty(bytes32)
    return ecadd(point, [0, 0])
""")
        calls = self.directory / "outcomes.json"
        calls.write_text(json.dumps({"calls": [
            {"function": "run", "args": ["0x6162", 1, False]},
            {"function": "run", "args": ["0x6162", 2, True]},
            {"function": "elliptic", "args": [[1, 2]]},
            {"function": "reject_elliptic"},
            {"function": "validate_elliptic", "args": ["0x6162", [1, 3]]},
        ]}))
        completed = self.fuzz("--source", str(source), "--calls", str(calls),
                              "--out", str(self.output), "--supplied-outcomes")
        self.assertEqual(completed.returncode, 0, completed.stdout + completed.stderr)
        traces = json.loads((self.output / "state_000000/traces.json").read_text())
        deploy, run, failed_run, ec_ok, ec_bad, rejected_early = [
            trace for trace in traces if "outcomes" in trace
        ]

        def operations(trace: dict) -> list[tuple[str, bool, bool]]:
            return [(row["kind"], row["static"], row["success"]) for row in trace["outcomes"]]

        self.assertEqual(operations(deploy), [("create", False, True)])
        self.assertEqual(operations(run), [
            ("create", False, True), ("call", False, True), ("call", False, False),
            ("delegatecall", False, True), ("delegatecall", False, False),
            ("call", True, True), ("call", True, False), ("create2", False, True),
            ("create2", False, False), ("call", True, True),
        ])
        self.assertEqual(operations(failed_run), operations(run)[:-1])
        self.assertFalse(failed_run["call_succeeded"])
        for trace, success in ((ec_ok, True), (ec_bad, False)):
            self.assertEqual(operations(trace), [("call", True, success)])
            self.assertEqual(int(trace["outcomes"][0]["target"], 16), 6)
            self.assertEqual(trace["call_succeeded"], success)
        self.assertEqual(operations(rejected_early), [
            ("call", True, True), ("call", True, False),
        ])
        self.assertFalse(rejected_early["call_succeeded"])

        outcomes = run["outcomes"]
        wrong = outcomes.copy()
        wrong[1] = wrong[1] | {"target": "0x" + "12" * 20}
        rejected_outcomes = rejected_early["outcomes"]
        wrong_prefix = [rejected_outcomes[0] | {"data": ""}, rejected_outcomes[1]]
        for label, trace, rows in (
            ("changed request", run, wrong),
            ("extra outcome", run, outcomes + outcomes[-1:]),
            ("missing outcome", run, outcomes[:-1]),
            ("changed request before early rejection", rejected_early, wrong_prefix),
            ("missing outcome in a failed frame", rejected_early, []),
        ):
            with self.subTest(label=label):
                original = trace["outcomes"]
                trace["outcomes"] = rows
                rejected = subprocess.run([str(self.binary), "--live-storage"], input=json.dumps(traces),
                                          cwd=self.directory, text=True, capture_output=True, timeout=10)
                trace["outcomes"] = original
                self.assertEqual(rejected.returncode, 1, rejected.stdout + rejected.stderr)
                self.assertEqual(json.loads(rejected.stdout)["error"],
                                 "RuntimeError: call outcome requests mismatch")

    def test_empty_raw_return_reaches_native_replay(self) -> None:
        source = self.directory / "raw.vy"
        source.write_text(
            "@external\n@raw_return\ndef echo(data: Bytes[33]) -> Bytes[33]:\n    return data\n"
        )
        calls = self.directory / "raw.json"
        calls.write_text(json.dumps({"calls": [
            {"function": "echo", "args": ["0x"]},
            {"function": "echo", "args": ["0x61"]},
        ]}))
        traces = json.loads(self.run_native_calls(source, calls, self.output).read_text())
        self.assertEqual([trace["output"] for trace in traces
                          if trace["trace_type"] == "call"], ["", "61"])

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        self.output = self.directory / "run"
        self.binary = Path(os.environ.get("VYPER_STATE_RUNNER", str(RUNNER))).resolve()
        self.command = [
            sys.executable, str(ROOT / "tools/bytecode_state_fuzz.py"),
            "--vyper", os.environ["VYPER_STATE_VYPER"], "--runner", str(self.binary),
        ]

    def fuzz(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(self.command + list(args), capture_output=True, text=True, timeout=300)

    def run_native_calls(self, source: Path, plan: Path, output: Path) -> Path:
        result = self.fuzz("--source", str(source), "--calls", str(plan),
                           "--timeout", "1", "--out", str(output))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return output / "state_000000/traces.json"

    def test_native_left_shift_at_and_above_word_width(self) -> None:
        source = self.directory / "shift.vy"
        plan = self.directory / "calls.json"
        for value_type, value in (("int256", -1), ("bytes32", f"0x{1:064x}")):
            with self.subTest(value_type=value_type):
                source.write_text(
                    f"@external\ndef shl(x: {value_type}, amount: uint256) -> {value_type}:\n"
                    "    return x << amount\n"
                )
                calls = [dict(function="shl", args=[value, amount])
                         for amount in (255, 256, 2**256 - 1)]
                plan.write_text(json.dumps(dict(calls=calls)))
                output = self.output / value_type
                traces = json.loads(self.run_native_calls(source, plan, output).read_text())
                outputs = [trace["output"] for trace in traces
                           if trace["trace_type"] == "call" and trace["call_succeeded"]]
                self.assertEqual(outputs, [f"{1 << 255:064x}", "0" * 64, "0" * 64])

    def test_native_range_checks_bound_before_allocating_results(self) -> None:
        source = self.directory / "bounded_range.vy"
        source.write_text("""\
@external
def unsigned_range(stop: uint256) -> uint256:
    count: uint256 = 0
    for i: uint256 in range(stop, bound=4):
        count += 1
    return count

@external
def signed_range(start: int256, stop: int256) -> uint256:
    count: uint256 = 0
    for i: int256 in range(start, stop, bound=4):
        count += 1
    return count
""")
        minimum, maximum = -(2**255), 2**255 - 1
        calls = [dict(function="unsigned_range", args=[stop])
                 for stop in (0, 4, 5, 2**256 - 1)]
        calls.extend(dict(function="signed_range", args=[start, stop])
                     for start, stop in ((minimum, minimum + 4),
                                         (minimum, maximum), (maximum, minimum)))
        plan = self.directory / "calls.json"
        plan.write_text(json.dumps(dict(calls=calls)))
        traces = json.loads(self.run_native_calls(source, plan, self.output).read_text())
        self.assertEqual(
            [trace["call_succeeded"] for trace in traces if trace["trace_type"] == "call"],
            [True, True, False, False, True, False, False],
        )

    def test_profile_capture_requires_runner_to_write_a_profile(self) -> None:
        result = self.fuzz("--runner", str(RUNNER), "--smoke", "--save-profiles",
                           "--out", str(self.output))
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        case = json.loads((self.output / "state_000000/report.json").read_text())
        self.assertEqual(case["status"], "native-error")
        self.assertIn("mlmon.out", case["native"]["stderr"])

    def test_pin_patches_reference_replays_only_on_the_same_tree(self) -> None:
        # Stock Venom at the pin reads the RHS after the target's call; vyper#5282 fixes it.
        source = ROOT / "tests/fixtures/load_timing/sources/pop_refill.vy"
        plan = self.directory / "calls.json"
        plan.write_text(json.dumps({"calls": [{"function": "f"}]}))
        patched = self.fuzz("--source", str(source), "--calls", str(plan), "--pin-patches",
                            "--out", str(self.output))
        self.assertEqual(patched.returncode, 0, patched.stdout + patched.stderr)
        case = self.output / "state_000000"
        tree = json.loads((case / "case.json").read_text())["patched_tree"]
        report = json.loads((case / "report.json").read_text())
        self.assertEqual(report["provenance"]["patched_tree"], tree)

        replayed = self.fuzz("--replay-case", str(case / "case.json"),
                             "--out", str(self.directory / "replay"))
        self.assertEqual(replayed.returncode, 0, replayed.stdout + replayed.stderr)
        replay_case = self.directory / "replay/state_000000/case.json"
        self.assertEqual(json.loads(replay_case.read_text())["patched_tree"], tree)

        altered = self.directory / "altered"
        copytree(case, altered)
        saved = json.loads((altered / "case.json").read_text())
        (altered / "case.json").write_text(json.dumps(dict(saved, patched_tree="0" * 40)))
        stock = self.directory / "stock"
        self.fuzz("--source", str(source), "--calls", str(plan), "--out", str(stock))
        for index, refused in enumerate((
                ["--replay-case", str(altered / "case.json")],
                ["--replay-case", str(stock / "state_000000/case.json"), "--pin-patches"])):
            with self.subTest(refused=refused):
                result = self.fuzz(*refused, "--out", str(self.directory / f"refused-{index}"))
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)

    def test_parallel_campaign_matches_serial_artifacts_and_progress(self) -> None:
        command = self.command + ["--seed", "20261202", "--count", "6"]
        parallel = self.directory / "parallel"
        serial_run = subprocess.run(
            command + ["--out", str(self.output)], capture_output=True, text=True, timeout=120
        )
        parallel_run = subprocess.run(
            command + ["--out", str(parallel), "--jobs", "2"],
            capture_output=True, text=True, timeout=120,
        )
        self.assertIn(serial_run.returncode, (0, 1), serial_run.stdout + serial_run.stderr)
        self.assertEqual(parallel_run.returncode, serial_run.returncode,
                         parallel_run.stdout + parallel_run.stderr)
        self.assertEqual(parallel_run.stdout.splitlines()[:-1], serial_run.stdout.splitlines()[:-1])
        serial_summary = json.loads(serial_run.stdout.splitlines()[-1])
        parallel_summary = json.loads(parallel_run.stdout.splitlines()[-1])
        self.assertEqual(parallel_summary["summary"], serial_summary["summary"])
        summary = serial_summary["summary"]
        rows = [json.loads(line) for line in serial_run.stdout.splitlines()[:-1]]
        self.assertEqual(summary["programs"], len(rows))
        accepted = [row for row in rows if row["reference_failure"] is None]
        self.assertTrue(accepted)
        self.assertEqual(summary["sequences"], len(accepted) * 4)
        for row in accepted:
            with self.subTest(program=row["program"]):
                cases = [self.output / sequence["case"] for sequence in row["sequences"]]
                self.assertEqual(len(cases), 4)
                self.assertEqual(len({(case / "calls.json").read_bytes() for case in cases}), 4)
                for case, sequence in zip(cases, row["sequences"]):
                    report = json.loads((case / "report.json").read_text())
                    self.assertEqual(report["native"]["status"], sequence["status"])
        self.assertEqual(
            {path.relative_to(parallel): path.read_bytes()
             for path in parallel.rglob("*") if path.is_file()},
            {path.relative_to(self.output): path.read_bytes()
             for path in self.output.rglob("*") if path.is_file()},
        )

    def test_bad_native_encoding_only_fails_one_sequence(self) -> None:
        runner = self.directory / "bad-output-once"
        runner.write_text(f"#!{sys.executable}\n" + """
from pathlib import Path
import sys

first = Path(__file__).with_suffix(".seen")
if first.exists():
    print('{"name":"case","status":"passed"}')
else:
    first.touch()
    sys.stdout.buffer.write(bytes([255]))
""")
        runner.chmod(0o700)
        result = subprocess.run(
            self.command + ["--runner", str(runner), "--seed", "20261202", "--count", "1",
                            "--out", str(self.output)],
            capture_output=True, text=True, timeout=120,
        )
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        summary = json.loads((self.output / "report.json").read_bytes())
        self.assertEqual(summary["counts"], {"native-error": 1, "passed": 3})

    def test_full_state_and_reverts_replay_and_corrupted_storage_fails(self):
        command = self.command + ["--smoke", "--out", str(self.output)]
        result = subprocess.run(command, capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        report = json.loads((self.output / "report.json").read_text())
        self.assertEqual(report["compared"], 1)
        self.assertEqual(report["counts"], {"passed": 1})
        self.assertEqual((report["programs"], report["sequences"]), (1, 1))
        case = self.output / "state_000000"
        traces = json.loads((case / "traces.json").read_text())
        deployment = next(trace for trace in traces if trace["trace_type"] == "deployment")
        contract = deployment["deployed_address"].lower()
        checkpoints = [trace for trace in traces if trace["trace_type"] == "state_checkpoint"]
        self.assertEqual([trace["boundary"] for trace in checkpoints],
                         ["deployment", "call", "call", "call"])
        accounts = [next(account for account in trace["accounts"]
                         if account["address"] == contract) for trace in checkpoints]
        self.assertEqual([account["storage"] for account in accounts], [
            [{"slot": 0, "value": 3}], [{"slot": 0, "value": 9}],
            [{"slot": 0, "value": 9}], [],
        ])
        self.assertEqual(checkpoints[1]["transient_storage"],
                         [{"address": contract, "slot": 1, "value": 10}])
        self.assertEqual(checkpoints[2]["transient_storage"], [])
        self.assertEqual(checkpoints[3]["transient_storage"],
                         [{"address": contract, "slot": 1, "value": 1}])
        self.assertEqual(checkpoints[2]["logs"], checkpoints[1]["logs"])
        self.assertEqual([int(log["data"], 16) for log in checkpoints[3]["logs"]], [9, 0])
        calls = [trace for trace in traces if trace["trace_type"] == "call"]
        self.assertEqual([trace["call_succeeded"] for trace in calls], [True, False, True])

        accounts[-1]["storage"] = [{"slot": 0, "value": 42}]
        corrupted = self.directory / "corrupted.json"
        corrupted.write_text(json.dumps(traces))
        self.assertEqual(replay(self.binary, corrupted, 30)["status"], "mismatch")

        original = (self.output / "report.json").read_bytes()
        repeated = subprocess.run(command, capture_output=True, text=True, timeout=120)
        self.assertEqual(repeated.returncode, 2)
        self.assertEqual((self.output / "report.json").read_bytes(), original)

    def test_explicit_nested_bytes_and_reverting_constructor(self):
        source = self.directory / "case.vy"
        source.write_text("""struct Pair:
    tag: bytes2
    amount: uint256

saved: bytes2
total: uint256

@deploy
def __init__(tag: bytes2, fail: bool):
    self.saved = tag
    assert not fail

@external
def apply(items: DynArray[bytes2, 3], entry: Pair) -> bytes2:
    self.saved = items[0]
    self.total = entry.amount
    return entry.tag

@external
@view
def read() -> bytes2:
    return self.saved
""")
        for fail in (False, True):
            with self.subTest(constructor_reverts=fail):
                output = self.directory / f"explicit-{fail}"
                plan = self.directory / f"calls-{fail}.json"
                plan.write_text(json.dumps({
                    "constructor_args": ["0x0102", fail],
                    "calls": [] if fail else [
                        {"function": "apply", "args": [["0x0304"], ["0x0506", 17]]},
                        {"function": "read"},
                    ],
                }))
                command = self.command + [
                    "--source", str(source), "--calls", str(plan), "--out", str(output),
                ]
                result = subprocess.run(command, capture_output=True, text=True, timeout=120)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                traces = json.loads((output / "state_000000/traces.json").read_text())
                deployment = next(trace for trace in traces if trace["trace_type"] == "deployment")
                self.assertEqual(deployment["deployment_succeeded"], not fail)
                calls = [trace for trace in traces if trace["trace_type"] == "call"]
                if fail:
                    self.assertEqual(calls, [])
                    world = traces[-1]
                    self.assertEqual(world["boundary"], "deployment")
                    self.assertEqual(sorted(account["nonce"] for account in world["accounts"]),
                                     [0] * 9 + [1])
                    self.assertEqual([account["storage"] for account in world["accounts"]],
                                     [[]] * 10)
                else:
                    self.assertEqual([call["output"] for call in calls],
                                     ["0506" + "00" * 30, "0304" + "00" * 30])


if __name__ == "__main__":
    unittest.main()
