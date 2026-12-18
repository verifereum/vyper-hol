from io import StringIO
import unittest

from vyper_coverage import _Result, _summarize


class TypeErrorCoverageTests(unittest.TestCase):
    def test_counts_direct_raises_and_typed_results_separately(self) -> None:
        source = """else cvfun8 (Pair(Num(ZERO),Pair(Num(ONE),text))) st
else cvfun9 cx (Pair(Num(ZERO),Pair(Num(ONE),text))) st k
else Pair(Num(ONE),Pair(Num(ONE),text))
else Pair(Pair(Num(ONE),Pair(Num(ZERO),Pair(Num(ONE),text))),st)
else Pair(Num(ONE),Pair(Num(ZERO),Pair(Num(ONE),text)))
else Pair(cx,Pair(Pair(Num(ONE),Pair(Num(ZERO),Pair(Num(ONE),text))),Pair(st,k)))
else Pair(Num(ONE),Pair(Num(ONE),text))
else cvfun8 (Pair(Num(ZERO),Pair(Num(ZERO),text))) st
"""
        header = "sml_symbol\tcv_constant\thol_constant\tsite\tfile\tline\thits\n"
        lowering = (
            "RunTestML.cvfun8\tcv_raise\tvyperState.raise\tx\t\t\t\n"
            "RunTestML.cvfun9\tcv_apply_exc\tvyperSmallStep.apply_exc\tx\t\t\t\n"
        )
        rows = "".join(
            f"RunTestML.cvfun{number}\tcv\ttheory.f{number}\t"
            f"RunTestML.cvfun{number}.<case false>\tRunTestML.sml\t{number}\t{int(number >= 6)}\n"
            for number in range(1, 9)
        )
        results = {
            "RunTestML.cvfun3": _Result.ERROR_SUM,
            "RunTestML.cvfun4": _Result.EXCEPTION_STATE,
            "RunTestML.cvfun5": _Result.EXCEPTION_STATE,
            "RunTestML.cvfun6": _Result.CONTINUATION,
        }
        report = _summarize(StringIO(header + lowering + rows), source,
                            frozenset({"theory"}), results)
        self.assertEqual((report.sites.reached, report.sites.total), (3, 8))
        self.assertEqual((report.reachable_sites.reached, report.reachable_sites.total), (2, 2))
        self.assertEqual((report.type_error_sites.reached, report.type_error_sites.total), (1, 6))
        self.assertEqual((report.reachable_definitions.reached, report.reachable_definitions.total),
                         (2, 2))
