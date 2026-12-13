"""Check that the coverage parser preserves distinct MLton counter rows."""

from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from hol_coverage import _profile_sites, _read_translations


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


if __name__ == "__main__":
    unittest.main()
