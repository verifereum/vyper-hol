from contextlib import chdir
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from pinned_vyper import PinnedVyper


class PinnedVyperTests(unittest.TestCase):
    def test_commands_use_the_same_compiler_from_a_vyper_checkout(self) -> None:
        commit = "0123456789abcdef0123456789abcdef01234567"
        version = f"0.5.0b3+commit.{commit[:8]}"
        with TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "VYPER_PIN").write_text(commit)
            package_dir = root / "packages"
            package_dir.mkdir()
            (package_dir / "vyper.py").write_text(
                f"version = {version!r}\n"
                "if __name__ == '__main__':\n    print(version)\n"
            )
            checkout = root / "checkout"
            tools = root / "tools"
            for shadow_dir in (checkout, tools):
                shadow_dir.mkdir()
                (shadow_dir / "vyper.py").write_text("raise ImportError('shadowed Vyper')\n")
            (tools / "vyper_annotated_ast.py").write_text("from vyper import version\nprint(version)\n")

            with chdir(checkout), patch.dict(os.environ, PYTHONPATH=str(package_dir), PYTHONSAFEPATH=""):
                compiler = PinnedVyper.from_current_python(root)
                self.assertEqual(compiler.version, version)
                command = compiler.annotated_ast_command(root / "source.vy")
                result = subprocess.run(command, check=True, capture_output=True, text=True)
                self.assertEqual(result.stdout.strip(), version)
