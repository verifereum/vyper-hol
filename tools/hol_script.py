"""Run a staged SML script using holbuild's fleet or standalone runner."""

from collections.abc import Sequence
import os
from pathlib import Path
import subprocess

__all__ = ["HolScript"]

_LOCAL_DIAGNOSTICS = (
    "run-action runs scripts only on remote workers: pass --remote-exec URL",
    "unknown build option: --streams",
    "unknown build option: --stage",
)
_PATHS = """val holInputDir = OS.Path.concat
  (valOf (OS.Process.getEnv "HOLBUILD_RUN_ROOT"), ".holbuild/run-src");
val holOutputDir = valOf (OS.Process.getEnv "HOLBUILD_RUN_OUTPUT_DIR");
"""


def _needs_local_run(result: subprocess.CompletedProcess[str]) -> bool:
    return result.returncode == 1 and any(
        line.removeprefix("holbuild: ") in _LOCAL_DIAGNOSTICS
        for line in result.stderr.splitlines()
    )


class HolScript:
    def __init__(self, repo: Path, directory: Path) -> None:
        self.repo = repo
        self.directory = directory
        self.inputs = directory / ".holbuild/run-src"
        self.outputs = directory / "outputs"
        self.inputs.mkdir(parents=True)
        self.outputs.mkdir()

    def run(self, source: str, *, support: Sequence[Path],
            loads: Sequence[str], stages: Sequence[str] = (),
            outputs: Sequence[str] = (), timeout: int) -> subprocess.CompletedProcess[str]:
        script = self.inputs / "run.sml"
        script.write_text(_PATHS + source, encoding="utf-8")
        subprocess.run(["holbuild", "-j4", "build", *stages, *loads], cwd=self.repo,
                       stdin=subprocess.DEVNULL, check=True)
        args = ["holbuild", "run-action", "--script", str(script),
                "--outputs-dir", str(self.outputs), "--option", f"timeout={timeout}"]
        for option, values in (("--support", map(str, support)), ("--load", loads),
                               ("--stage", stages), ("--output", outputs)):
            for value in values:
                args.extend((option, value))
        if not outputs:
            args.append("--streams")
        args.append("hol:bool")
        result = subprocess.run(args, cwd=self.repo, stdin=subprocess.DEVNULL,
                                capture_output=True, text=True)
        if _needs_local_run(result):
            return subprocess.run(
                ["holbuild", "run", str(script)], cwd=self.repo, stdin=subprocess.DEVNULL,
                capture_output=True, text=True,
                env={**os.environ, "HOLBUILD_RUN_ROOT": str(self.directory),
                     "HOLBUILD_RUN_OUTPUT_DIR": str(self.outputs)},
            )
        if result.returncode or "run-action: omitting staged theory " in result.stderr:
            return subprocess.CompletedProcess(args, result.returncode or 1, result.stdout, result.stderr)
        return self._result(result, outputs)

    def _result(self, result: subprocess.CompletedProcess[str],
                outputs: Sequence[str]) -> subprocess.CompletedProcess[str]:
        files = self.outputs / "HOL/boolTheory"
        if outputs:
            status = next((line.split(maxsplit=2)[2] for line in result.stdout.splitlines()
                           if line.startswith("HOL:boolTheory ")), "missing")
            if status in ("done", "cached"):
                for name in outputs:
                    (files / name).replace(self.outputs / name)
                return result
            log = files / "LOG"
            stderr = result.stderr + (log.read_text(errors="replace") if log.exists() else "")
            return subprocess.CompletedProcess(result.args, 1, result.stdout,
                                               f"{stderr}\nHOL run: {status}\n")

        status_file = files / "STATUS"
        if not status_file.exists():
            return subprocess.CompletedProcess(result.args, 1, result.stdout,
                                               f"{result.stderr}\nHOL run: missing streams\n")
        status = status_file.read_text().strip()
        stdout = (files / "STDOUT").read_text(errors="replace")
        stderr = (files / "STDERR").read_text(errors="replace")
        if status.startswith("exit "):
            return subprocess.CompletedProcess(result.args, int(status.removeprefix("exit ")), stdout, stderr)
        return subprocess.CompletedProcess(result.args, 1, stdout, f"{stderr}\nHOL run: {status}\n")
