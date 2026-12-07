"""Exercises optional checkpoint capture through the pinned upstream pytest fixtures."""

import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

_ROOT = Path(__file__).resolve().parents[1]
_CHECKOUT = os.environ.get("VYPER_STATE_VYPER")
_FIXTURE = """
import pytest

SOURCE = '''
values: HashMap[uint256, uint256]

@external
def observed(index: uint256) -> uint256:
    value: uint256 = self.values[index]
    assert index != 2
    return value + msg.gas
'''

@pytest.fixture
def contract(get_contract):
    return get_contract(SOURCE)

def test_call(contract, tx_failed):
    first = contract.observed(1, gas=50000)
    assert 25000 < first < 29000
    assert contract.observed(1, gas=50000) == first
    with tx_failed():
        contract.observed(2, gas=50000)
    assert contract.observed(1, gas=50000) == first

def test_second(contract):
    assert 25000 < contract.observed(1, gas=50000) < 29000
"""


@unittest.skipUnless(_CHECKOUT and importlib.util.find_spec("eth"), "requires pinned Vyper and py-evm")
class TestCheckpointExport(unittest.TestCase):
    def test_isolated_transactions_with_checkpoints_after_success_and_revert(self) -> None:
        checkout = Path(_CHECKOUT).resolve()
        with tempfile.TemporaryDirectory(dir=checkout / "tests") as fixtures, tempfile.TemporaryDirectory() as output:
            fixture = Path(fixtures) / "test_checkpoint_export.py"
            fixture.write_text(_FIXTURE)
            result = subprocess.run(
                [sys.executable, "-m", "pytest", "-q", "-n0", "-p", "vyper_test_export_plugin",
                 "-p", "vyper_full_state_export_plugin", "--evm-version", "prague", "--evm-backend", "py-evm",
                 "--optimize", "gas", "--export", output, str(fixture)],
                cwd=checkout,
                env=os.environ | {"PYTHONPATH": str(_ROOT / "tools")},
                capture_output=True, text=True, timeout=90,
            )
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            path, = Path(output).rglob("test_checkpoint_export.json")
            items = json.loads(path.read_text())
        cases = [
            [row for dep in item["deps"] for row in items[dep.rsplit("/", 1)[-1]]["traces"]]
            + item["traces"]
            for item in items.values() if item["item_type"] == "test"
        ]
        deployments = [next(row for row in case if row["trace_type"] == "deployment") for case in cases]
        self.assertEqual(len(deployments), 2)
        self.assertEqual(deployments[0]["deployed_address"], deployments[1]["deployed_address"])
        calls = [[row for row in case if row["trace_type"] == "call"] for case in cases]
        self.assertEqual(sorted(len(case) for case in calls), [1, 4])
        self.assertEqual(sum(not row["call_succeeded"] for case in calls for row in case), 1)
        for case in cases:
            for index, row in enumerate(case):
                if row["trace_type"] in ("deployment", "call"):
                    checkpoint = case[index + 1]
                    self.assertEqual(checkpoint["trace_type"], "state_checkpoint")
                    self.assertEqual(checkpoint["boundary"], row["trace_type"])
            snapshots = [row for row in case if row["trace_type"] == "state_checkpoint"]
            self.assertEqual([row["call_index"] for row in snapshots], list(range(len(snapshots))))
            self.assertTrue(all(row["accounts"] == snapshots[0]["accounts"] for row in snapshots))
