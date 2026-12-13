"""Run the pinned Vyper CLI and annotated AST exporter in one environment."""

from dataclasses import dataclass
from pathlib import Path
import subprocess
import sys

__all__ = ["PinnedVyper"]


@dataclass(frozen=True)
class PinnedVyper:
    repo: Path
    commit: str
    version: str

    @classmethod
    def from_current_python(cls, repo: Path) -> "PinnedVyper":
        commit = (repo / "VYPER_PIN").read_text().strip()
        result = subprocess.run([sys.executable, "-m", "vyper", "--version"],
                                capture_output=True, text=True)
        version = result.stdout.strip()
        abbreviated = version.rpartition("commit.")[2]
        if result.returncode or len(abbreviated) < 7 or not commit.startswith(abbreviated):
            raise ValueError(
                f"{sys.executable} must import Vyper at VYPER_PIN {commit}: "
                f"{result.stderr.strip() or version}"
            )
        return cls(repo, commit, version)

    def command(self, *arguments: str) -> list[str]:
        return [sys.executable, "-m", "vyper", *arguments]

    def annotated_ast_command(self, source: Path) -> list[str]:
        return [sys.executable, str(self.repo / "tools/vyper_annotated_ast.py"),
                "-f", "annotated_ast,layout", str(source)]
