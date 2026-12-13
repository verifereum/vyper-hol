"""Check that the coverage parser preserves distinct MLton counter rows."""

from hashlib import sha256
import os
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from hol_coverage import CoverageCorpus, ProfileIndex, _profile_sites, _read_translations

# Counters 1 and 3 belong to the counted theory, counter 0 to another one.
FAKE_MLPROF = """#!/usr/bin/env python3
import sys
counts = open(sys.argv[-1]).read().split("\\n")[-5:-1]
print("10 ticks\\n function cur raw\\n ---")
print(f"Example.eval  Model.sml: 4  0.0%  ({counts[1]})")
print(f"Example.eval.<case false>  Model.sml: 8  0.0%  ({counts[3]})")
print(f"Other.fn  Other.sml: 2  0.0%  ({counts[0]})")
"""


class NameTableTests(unittest.TestCase):
    def test_only_a_table_bound_to_the_runner_is_accepted(self) -> None:
        rows = "sml_symbol\tcv_constant\thol_constant\nExample.eval\tcv_eval\teval\n"
        with TemporaryDirectory() as directory:
            runner = Path(directory) / "runner"
            names = runner.with_suffix(".names.tsv")
            runner.write_bytes(b"first build")
            names.write_text(rows)
            with self.assertRaises(ValueError):
                _read_translations(names, runner)

            digest = sha256(b"first build").hexdigest()
            names.write_text(f"runner_sha256\t{digest}\n{rows}")
            self.assertEqual(_read_translations(names, runner)[0].hol_constant, "eval")
            runner.write_bytes(b"next build")
            with self.assertRaises(ValueError):
                _read_translations(names, runner)


class ProfileSitesTests(unittest.TestCase):
    def test_raw_counts_and_coincident_branches(self) -> None:
        profile = """1,203 ticks
                function                        cur      raw
        ------------------------------------  -----  -------
Example.eval  Model.sml: 4                     99.8%  (1,200)
Example.eval.<case false>  Model.sml: 8          0.1%      (1)
Example.eval.fn.<case SOME x>  Model.sml: 9     0.1%      (1)
Example.eval_extra  Model.sml: 13               0.1%      (1)
Example.eval.<case false>  Model.sml: 8          0.0%      (0)
"""
        sites = _profile_sites(profile, {"Example.eval", "Example.missing"})
        self.assertEqual(list(sites), ["Example.eval"])
        matched = sites["Example.eval"]
        self.assertEqual([site.hits for site in matched], [1200, 1, 1, 0])
        self.assertEqual([site.line for site in matched], [4, 8, 9, 8])
        self.assertEqual(matched[1].name, matched[-1].name)


class ProfileIndexTests(unittest.TestCase):
    def test_counted_theories_map_to_counters_read_from_profiles(self) -> None:
        with TemporaryDirectory() as directory:
            root = Path(directory)
            runner = root / "runner"
            runner.write_text("#!/bin/sh\nprintf 'feed\\n4\\na\\nb\\nc\\nd\\n1\\n'\n")
            mlprof = root / "mlprof"
            mlprof.write_text(FAKE_MLPROF)
            for program in (runner, mlprof):
                program.chmod(0o755)
            names = root / "runner.names.tsv"
            names.write_text(f"runner_sha256\t{sha256(runner.read_bytes()).hexdigest()}\n"
                             "sml_symbol\tcv_constant\thol_constant\n"
                             "Example.eval\tcv_eval\tsemantics.eval\nOther.fn\tcv_fn\tother.fn\n")
            with patch.dict(os.environ, {"PATH": f"{root}{os.pathsep}{os.environ['PATH']}"}):
                index = ProfileIndex.from_runner(runner, names, frozenset({"semantics"}))
            self.assertEqual(index.sites, {1: "semantics.eval Example.eval Model.sml:4",
                                           3: "semantics.eval Example.eval.<case false> Model.sml:8"})
            profile = root / "mlmon.out"
            profile.write_text("MLton prof\ncount\ncurrent\nfeed\n12 0\n1\n0\n4\n5\n0\n0\n7\n")
            self.assertEqual(index.reached(profile), {3})


class CoverageCorpusTests(unittest.TestCase):
    def test_only_entries_reaching_a_new_site_are_kept(self) -> None:
        corpus: CoverageCorpus[str] = CoverageCorpus()
        self.assertTrue(corpus.offer("first", frozenset({1, 2})))
        self.assertFalse(corpus.offer("subset", frozenset({2})))
        self.assertTrue(corpus.offer("wider", frozenset({2, 3})))
        self.assertEqual(corpus.entries, ["first", "wider"])
        self.assertEqual(corpus.covered, {1, 2, 3})
        self.assertIn(corpus.pick(Random(0)), corpus.entries)


if __name__ == "__main__":
    unittest.main()
