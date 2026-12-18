"""Checks for direct admission attribution from theory data and proof text."""

import argparse
import contextlib
import io
import tempfile
import unittest
from pathlib import Path

from cheat_audit import cmd_dependents, cmd_deps


DAT = """(theory
 ("t")
 (core-data
  (tables (string-table "t" "A" "B" "C" "D" "E" "F"))
  exports (nil) (nil)
  ((1 (((0 0)) "cheat") (2 0) ("x"))
   (2 (((0 1) (0 0)) "cheat") (2 0) ("x"))
   (3 (((0 2) (0 0)) "cheat") (2 0) ("x"))
   (4 (((0 3) (0 0)) "cheat") (2 0) ("x"))
   (5 (((0 4) (0 0)) "cheat") (2 0) ("x"))
   (6 (((0 5) (0 0 1 2 3 4)) "cheat") (2 0) ("x")))))
"""

SCRIPT = r'''Theory t

Theorem A:
  T
Proof
  cheat
QED

Theorem B[simp]:
  T /\ T
Proof
  CONJ_TAC >- ACCEPT_TAC A >- cheat
QED

Theorem C:
  T
Proof
  let val _ = "cheat (*"
      val _ = `cheat`
  in ACCEPT_TAC A end
QED

Theorem D:
  T
Proof
  (* Nested (* cheat *) comment containing cheat *)
  ACCEPT_TAC A
QED

val E = save_thm("E", A);

Theorem F:
  T
Proof
  metis_tac[A, B, C, D, E]
QED
'''


class TestCheatAudit(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        obj = self.root / ".holbuild" / "obj"
        obj.mkdir(parents=True)
        (obj / "tTheory.dat").write_text(DAT)
        (self.root / "tScript.sml").write_text(SCRIPT)

    def test_deps_lists_direct_admissions(self) -> None:
        out = io.StringIO()
        with contextlib.chdir(self.root), contextlib.redirect_stdout(out):
            cmd_deps(argparse.Namespace(theorems=["t.F"]))
        lines = out.getvalue().splitlines()
        self.assertIn("direct-cheat-deps=2", lines[0])
        self.assertEqual(lines[1:3], ["    t.A [tag alone]", "    t.B [source text]"])
        self.assertIn("source not found", lines[3])
        self.assertEqual(lines[4:], ["    t.E"])

    def test_dependents_lists_direct_admissions(self) -> None:
        out = io.StringIO()
        with contextlib.chdir(self.root), contextlib.redirect_stdout(out):
            cmd_dependents(argparse.Namespace())
        lines = out.getvalue().splitlines()
        self.assertIn("direct-cheats=2", lines[0])
        self.assertEqual([line.split("\t")[0] for line in lines[1:3]],
                         ["t.A [tag alone]", "t.B [source text]"])
        self.assertIn("source not found", lines[3])
        self.assertEqual(lines[4:], ["    t.E"])


if __name__ == "__main__":
    unittest.main()
