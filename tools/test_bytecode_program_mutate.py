"""Check that body mutations land on the annotated AST's sites and keep signatures."""

import json
from pathlib import Path
from random import Random
import unittest

from bytecode_program_mutate import _MAX_BOUND, ContractSites, _Bound, _Edit, _Function, _Span, mutate

FIXTURE = json.loads((Path(__file__).resolve().parents[1]
                      / "tests/fixtures/mutate/branches.json").read_text())
SOURCE = FIXTURE["source"]
SITES = ContractSites.parse(SOURCE, FIXTURE["annotated_ast"])
(FUNCTION,) = SITES.functions
BODY = SOURCE.index("    acc: uint256 = x")


def text(span) -> str:
    return SOURCE[span.start:span.end]


def apply(edits: list[_Edit]) -> str:
    source = SOURCE
    for edit in sorted(edits, key=lambda edit: edit.start, reverse=True):
        source = source[:edit.start] + edit.text + source[edit.end:]
    return source


class SiteTests(unittest.TestCase):
    def test_sites_use_character_offsets_after_multibyte_text(self) -> None:
        self.assertIn("é", SOURCE[:BODY])
        self.assertEqual([text(span) for span in FUNCTION.conditions],
                         ["x > LIMIT and flag", "x == 0", "acc >= x or not flag", "flag"])
        self.assertEqual([[text(span) for span in operator.tokens] for operator in FUNCTION.operators],
                         [["and"], [">"], ["+"], ["*"], ["=="], ["|"], ["or"], [">="]])
        self.assertEqual([(text(bound.span), bound.value) for bound in FUNCTION.bounds], [("4", 4)])

    def test_targets_type_arguments_and_exits_are_not_sites(self) -> None:
        expressions = {(expression.span.start, text(expression.span))
                       for expression in FUNCTION.expressions}
        target = SOURCE.index("acc = convert") + 8
        self.assertNotIn((SOURCE.index("acc = convert"), "acc"), expressions)
        self.assertNotIn((SOURCE.index("uint256", target), "uint256"), expressions)
        self.assertIn((SOURCE.index("flag", target), "flag"), expressions)
        statements = [text(statement.lines).strip() for statement in FUNCTION.statements]
        self.assertNotIn("pass", statements)
        self.assertNotIn("return acc", statements)
        self.assertFalse(any(statement.startswith("elif") for statement in statements))
        self.assertNotIn("acc: uint256 = x", statements)
        self.assertIn("acc += x * 2", statements)


    def test_literal_range_bounds_are_not_expression_sites(self) -> None:
        loop = SOURCE.index("range(x, bound=4)")
        spans = {text(expression.span) for expression in FUNCTION.expressions
                 if loop <= expression.span.start < loop + len("range(x, bound=4)")}
        self.assertEqual(spans, {"x"})

class MutationTests(unittest.TestCase):
    def edits(self, kind: str) -> list[_Edit]:
        for seed in range(100):
            edits = getattr(FUNCTION, kind)(SOURCE, Random(seed))
            if edits:
                return edits
        raise AssertionError(f"{kind} proposed nothing")

    def test_each_mutation_rewrites_its_site_in_kind(self) -> None:
        expressions = {(expression.span.start, expression.span.end): expression
                       for expression in FUNCTION.expressions}
        for kind in ("_swap", "_constant", "_negate", "_operator", "_bound", "_drop", "_duplicate"):
            with self.subTest(kind=kind):
                edits = self.edits(kind)
                self.assertTrue(all(edit.start >= BODY for edit in edits))
                edit = edits[0]
                old = SOURCE[edit.start:edit.end]
                if kind == "_swap":
                    target = expressions[edit.start, edit.end]
                    self.assertIn(edit.text[1:-1], {text(donor.span) for donor in FUNCTION.expressions
                                                    if donor.type == target.type} - {old})
                elif kind == "_constant":
                    self.assertIn(edit.text[1:-1], expressions[edit.start, edit.end].type.constants)
                elif kind == "_negate":
                    self.assertEqual(edit.text, f"not ({old})")
                elif kind == "_operator":
                    family = next(operator.family for operator in FUNCTION.operators
                                  if operator.tokens[0].start == edit.start)
                    self.assertIn(edit.text, set(family) - {old})
                elif kind == "_bound":
                    self.assertIn(int(edit.text), {0, 1, 3, 5, 8})
                elif kind == "_drop":
                    self.assertTrue(old.endswith("\n") and SOURCE[edit.start - 1] == "\n")
                    self.assertIn(edit.text, {"", old[:len(old) - len(old.lstrip())] + "pass\n"})
                else:
                    self.assertEqual(edit.start, edit.end)
                    self.assertTrue(SOURCE[:edit.start].endswith(edit.text))
                self.assertNotEqual(apply(edits), SOURCE)

    def test_bound_mutation_never_exceeds_the_cap(self) -> None:
        for value in (0, 1, _MAX_BOUND - 1, _MAX_BOUND, 4 * _MAX_BOUND):
            function = _Function((), (), (), (_Bound(_Span(0, 1), value),), ())
            with self.subTest(value=value):
                edits = {function._bound("", Random(seed))[0].text for seed in range(50)}
                self.assertTrue(all(0 <= int(edit) <= _MAX_BOUND and int(edit) != value for edit in edits))

    def test_mutants_keep_signatures_and_replay_from_their_seed(self) -> None:
        mutants = set()
        for seed in range(200):
            mutant = mutate(SOURCE, SITES, Random(seed))
            self.assertEqual(mutant, mutate(SOURCE, SITES, Random(seed)))
            self.assertTrue(mutant.startswith(SOURCE[:BODY]))
            mutants.add(mutant)
        self.assertNotIn(SOURCE, mutants)
        self.assertGreater(len(mutants), 150)

    def test_touching_edits_overlap_so_a_drop_and_its_copy_cannot_cancel(self) -> None:
        insertion = _Edit(10, 10, "x")
        self.assertTrue(insertion.overlaps(_Edit(10, 14, "")))
        self.assertTrue(_Edit(4, 10, "").overlaps(insertion))
        self.assertTrue(_Edit(8, 12, "").overlaps(_Edit(11, 13, "")))
        self.assertFalse(_Edit(4, 9, "").overlaps(insertion))


if __name__ == "__main__":
    unittest.main()
