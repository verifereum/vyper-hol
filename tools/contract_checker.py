"""Run the HOL contract checker on a batch of annotated ASTs."""

from collections.abc import Sequence
from pathlib import Path
import subprocess
import tempfile

from hol_script import HolScript

__all__ = ["check_programs"]


def check_programs(repo: Path, paths: Sequence[Path]) -> subprocess.CompletedProcess[str]:
    source = (repo / "bytecode/native/check_programs.sml").read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="vyper-checker-") as directory:
        script = HolScript(repo, Path(directory))
        files = []
        for path in paths:
            staged = script.inputs / path.name
            staged.symlink_to(path.resolve())
            files.append(staged)
        listing = script.inputs / "check-list.txt"
        listing.write_text("".join(f"{path.name}\n" for path in files), encoding="utf-8")
        return script.run(source, support=[listing, *files], loads=["vyperCheckContractFrontendLib"],
                          timeout=7200)
