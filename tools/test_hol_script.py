from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from hol_script import HolScript


class HolScriptTests(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        self.script = HolScript(root, root / "stage")
        self.published = self.script.outputs / "HOL/boolTheory"
        self.published.mkdir(parents=True)

    def test_standalone_and_older_cli_use_the_staged_script_locally(self) -> None:
        for diagnostic in (
            "run-action runs scripts only on remote workers: pass --remote-exec URL",
            "unknown build option: --streams",
            "unknown build option: --stage",
        ):
            with self.subTest(diagnostic=diagnostic):
                unavailable = subprocess.CompletedProcess([], 1, "", f"holbuild: {diagnostic}\n")
                local = subprocess.CompletedProcess([], 0, "local", "")
                with patch.object(subprocess, "run", side_effect=[None, unavailable, local]) as run:
                    result = self.script.run("val _ = ();", support=[], loads=[], timeout=1)
                self.assertEqual(result.stdout, "local")
                args, kwargs = run.call_args
                self.assertEqual(args[0], ["holbuild", "run", str(self.script.inputs / "run.sml")])
                self.assertEqual(Path(kwargs["env"]["HOLBUILD_RUN_ROOT"]), self.script.directory)
                self.assertEqual(Path(kwargs["env"]["HOLBUILD_RUN_OUTPUT_DIR"]), self.script.outputs)

    def test_fleet_error_does_not_start_hol_locally(self) -> None:
        for code, stdout, stderr in (
            (75, "", "run-action runs scripts only on remote workers: pass --remote-exec URL"),
            (1, "holbuild: unknown build option: --streams", "worker failed"),
        ):
            with self.subTest(code=code, stdout=stdout):
                failed = subprocess.CompletedProcess([], code, stdout, stderr)
                with patch.object(subprocess, "run", side_effect=[None, failed]) as run:
                    result = self.script.run("val _ = ();", support=[], loads=[], timeout=1)
                self.assertEqual(result.returncode, code)
                self.assertEqual(run.call_count, 2)

    def test_stream_status_is_the_script_status(self) -> None:
        (self.published / "STDOUT").write_text("verdict")
        (self.published / "STDERR").write_text("diagnostics")
        for status, code in (("exit 75", 75), ("exit 0", 0), ("timeout", 1), ("queued-timeout", 1)):
            with self.subTest(status=status):
                (self.published / "STATUS").write_text(status)
                fleet = subprocess.CompletedProcess([], 0, "", "")
                with patch.object(subprocess, "run", side_effect=[None, fleet]):
                    result = self.script.run("val _ = ();", support=[], loads=[], timeout=1)
                self.assertEqual(result.returncode, code)
                self.assertEqual(result.stdout, "verdict")
                self.assertIn("diagnostics", result.stderr)

    def test_output_mode_checks_the_job_result_even_on_client_success(self) -> None:
        for status in ("done", "cached", "failed script", "missing"):
            with self.subTest(status=status):
                (self.published / "witnesses.tar").write_text("witness bytes")
                fleet = subprocess.CompletedProcess([], 0, f"HOL:boolTheory key {status}\n", "")
                with patch.object(subprocess, "run", side_effect=[None, fleet]):
                    result = self.script.run("val _ = ();", support=[], loads=[],
                                             outputs=["witnesses.tar"], timeout=1)
                if status in ("done", "cached"):
                    self.assertEqual(result.returncode, 0)
                    artifact = self.script.outputs / "witnesses.tar"
                    self.assertEqual(artifact.read_text(), "witness bytes")
                    artifact.unlink()
                else:
                    self.assertEqual(result.returncode, 1)
                    self.assertIn(status, result.stderr)
