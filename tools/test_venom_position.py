"""Checks of trace comparison and Python's two MakeSSA branch counts."""

import importlib.util
import json
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from venom_position_compare import (
    _AllocationSites,
    _Block,
    _Boundary,
    _FunctionComparison,
    _OrderedCut,
    _Position,
    _Unit,
    _blocks,
    _files,
    _match_blocks,
    _units,
    main,
)


class TraceComparisonTest(unittest.TestCase):
    def test_parameter_slots_track_removed_fmp(self) -> None:
        for opcodes in (("param", "fmp_param", "retpc_param"), ("param", "retpc_param")):
            with self.subTest(opcodes=opcodes):
                python = [(opcode, [], [f"%{slot}"]) for slot, opcode in enumerate(opcodes)]
                hol = [(opcode, [("lit", slot)], [f"%{slot}"]) for slot, opcode in enumerate(opcodes)]
                self.assertEqual(_blocks([("entry", python)], hol=False),
                                 _blocks([("entry", hol)], hol=True))
                opcode, _, outputs = hol[-1]
                hol[-1] = (opcode, [("lit", len(opcodes))], outputs)
                self.assertNotEqual(_blocks([("entry", python)], hol=False),
                                    _blocks([("entry", hol)], hol=True))

    def test_different_aligned_definition_is_a_changed_binding(self) -> None:
        python = _blocks([("entry", [
            ("assign", [("lit", 1)], ["%x"]),
            ("assign", [("lit", 2)], ["%y"]),
            ("sub", [("var", "%y"), ("var", "%x")], ["%z"]),
        ])], hol=False)
        for first, kind in (("%b", None), ("%a", "changed"), ("%missing", "changed")):
            with self.subTest(first=first):
                hol = _blocks([("entry", [
                    ("assign", [("lit", 1)], ["%a"]),
                    ("assign", [("lit", 2)], ["%b"]),
                    ("sub", [("var", first), ("var", "%a")], ["%z"]),
                ])], hol=True)
                comparison = _FunctionComparison.read(
                    "runtime", "<entry>", 12, _match_blocks(python, hol), [], [], {}, {})
                self.assertEqual([row.kind for row in comparison.rows(_AllocationSites())],
                                 [kind] if kind else [])

    def test_redirect_to_inserted_definition_is_reported(self) -> None:
        def block(*, inserted: bool) -> list[_Block]:
            instructions = [("assign", [("lit", 1)], ["%x"])]
            if inserted:
                instructions.append(("assign", [("lit", 3)], ["%y"]))
            instructions.append(("mstore", [("var", "%y" if inserted else "%x"), ("lit", 0)], []))
            return _blocks([("entry", instructions)], hol=False)

        comparison = _FunctionComparison.read(
            "runtime", "<entry>", 0, _match_blocks(block(inserted=False), block(inserted=True)),
            [], [], {}, {},
        )
        self.assertCountEqual([row.kind for row in comparison.rows(_AllocationSites())],
                              ["other-only", "changed"])

    def test_ordered_cut_preserves_bindings_and_branch_targets(self) -> None:
        def cut(entry: str, target: str, other: str, variable: str, *,
                branch_to_other: bool = False, free: str = "%free") -> _OrderedCut:
            functions = {entry: _blocks([
                (entry, [
                    ("assign", [("var", free)], [variable]),
                    ("jnz", [("var", variable), ("label", other if branch_to_other else target),
                             ("label", other)], []),
                ]),
                (target, [("stop", [], [])]),
                (other, [("revert", [], [])]),
            ], hol=False)}
            return _OrderedCut.read(entry, _Position(functions, []), functions)

        expected = cut("entry", "target", "other", "%written")
        self.assertEqual(expected, cut("main", "then", "else", "%renamed"))
        self.assertNotEqual(expected, cut("main", "then", "else", "%renamed", branch_to_other=True))
        self.assertNotEqual(expected, cut("main", "then", "else", "%renamed", free="%different"))

    def test_second_write_to_a_different_variable_is_a_changed_binding(self) -> None:
        def stores(destination: str, *, other_definition: bool) -> list[_Block]:
            instructions = [
                ("assign", [("lit", 1)], ["%x"]),
                ("assign", [("lit", 3)], [destination]),
                ("mstore", [("var", "%x"), ("lit", 0)], []),
            ]
            if other_definition:
                instructions.insert(1, ("assign", [("lit", 2)], ["%y"]))
            return _blocks([("entry", instructions)], hol=False)

        for other_definition in (True, False):
            with self.subTest(other_definition=other_definition):
                python = stores("%x", other_definition=other_definition)
                hol = stores("%y", other_definition=other_definition)
                comparison = _FunctionComparison.read(
                    "runtime", "<entry>", 0, _match_blocks(python, hol), [], [], {}, {})
                self.assertEqual([row.kind for row in comparison.rows(_AllocationSites())], ["changed"])

    def test_manifest_requires_primary_and_alternate_traces(self) -> None:
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            python, hol, seed = (root / side for side in ("dumps", "hol", "alternate"))
            for path in (python, hol, seed):
                path.mkdir()
                (path / "available.json").touch()
            (root / "contracts.tsv").write_text("available\tfirst\nmissing\tsecond\n")
            args = ["compare", str(python), str(hol), str(root / "report"), "--seed", str(seed)]
            with patch.object(sys, "argv", args):
                with self.assertRaisesRegex(SystemExit, "Python missing.*missing"):
                    main()
                (python / "missing.json").touch()
                with self.assertRaisesRegex(SystemExit, "Alternate Python seed missing.*missing"):
                    main()

    def test_context_order_is_independent_of_the_function_walk(self) -> None:
        def unit(context: list[str], walk: list[str]) -> _Unit:
            return _Unit("entry", {
                3: _Position({name: [] for name in context}, []),
                4: _Position({name: [] for name in walk}, []),
            }, {})

        context = ["entry", "callee"]
        reversed_order = context[::-1]
        python = unit(context, reversed_order)
        keys = {"entry": "<entry>", "callee": "callee"}
        for hol, expected in ((unit(context, context), []),
                              (unit(reversed_order, reversed_order), ["function-list-order"])):
            for position in (3, 4):
                with self.subTest(hol=hol, position=position):
                    boundary = _Boundary("runtime", position, python, hol, keys, keys)
                    self.assertEqual([row.kind for row, _, _ in boundary.rows()], expected)

    def test_trace_discovery_ignores_backups_and_rejects_duplicates(self) -> None:
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / "trace.json.bak").touch()
            compressed = directory / "trace.json.gz"
            compressed.touch()
            self.assertEqual(_files(directory), {"trace": compressed})
            (directory / "trace.json").touch()
            with self.assertRaisesRegex(SystemExit, "Ambiguous trace for trace"):
                _files(directory)

    def test_trace_reader_requires_the_expected_producer(self) -> None:
        with TemporaryDirectory() as tmp:
            trace = Path(tmp) / "trace.json"
            trace.write_text("[]")
            with self.assertRaisesRegex(SystemExit, "expected a native trace envelope"):
                _units(trace, hol=True)
            trace.write_text(json.dumps(dict(complete=False, events=[])))
            self.assertIsNone(_units(trace, hol=True))
            with self.assertRaisesRegex(SystemExit, "expected a Python event list"):
                _units(trace, hol=False)

    def test_trace_reader_rejects_duplicate_block_labels(self) -> None:
        blocks = [("entry", [("revert", [], [])]), ("entry", [("stop", [], [])])]
        with self.assertRaisesRegex(ValueError, "duplicate block label entry"):
            _blocks(blocks, hol=True)

    def test_trace_reader_rejects_inconsistent_snapshots(self) -> None:
        function = ("entry", [("entry", [("stop", [], [])])])
        pre = [(position, "entry", [function], []) for position in range(4)]
        final = (12, "entry", [function], [])
        walk = [function] * 9
        _Unit.read("entry", [*pre, *walk, final], hol=False)
        cases = (
            ([*pre[:2], pre[1], *pre[2:], *walk, final], "expected unit position"),
            ([*pre, *walk, (12, "other", [function], [])], "entry changed"),
            ([*pre, *walk, (12, "entry", [("entry", [])], [])], "final unit differs"),
        )
        for events, reason in cases:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                _Unit.read("entry", events, hol=False)


@unittest.skipUnless(importlib.util.find_spec("vyper"), "needs the pinned Vyper")
class NativeFixtureLogTest(unittest.TestCase):
    def test_pass_rows_must_match_the_terminal_summary(self) -> None:
        from venom_position_dump import _native_sources

        row = "PASS upstream-fixes/oracle/uf5298_int_to_decimal_bound.hex 0.001s\n"
        summary = "1/1 fixtures match, 0.00s\n"
        with TemporaryDirectory() as tmp:
            log = Path(tmp) / "native.log"
            log.write_text(row + summary)
            self.assertEqual(len(_native_sources(log)), 1)
            for text in (row, row + summary.replace("1/1", "2/2"),
                         row * 2 + summary.replace("1/1", "2/2")):
                with self.subTest(text=text), self.assertRaisesRegex(SystemExit, "all-success"):
                    log.write_text(text)
                    _native_sources(log)


@unittest.skipUnless(importlib.util.find_spec("vyper"), "needs the pinned Vyper")
class MakeSSACheckTest(unittest.TestCase):
    def test_cleanup_counts_only_removal_and_phis_that_stay_phis(self) -> None:
        from vyper.venom.analysis import DominatorTreeAnalysis, IRAnalysesCache
        from vyper.venom.basicblock import IRInstruction, IRLabel, IRVariable
        from vyper.venom.context import IRContext
        from vyper.venom.passes import MakeSSA

        from venom_make_ssa import MakeSSACheck, MakeSSACounts

        fn = IRContext().create_function("entry")
        removed, kept, assigned = map(IRVariable, ["removed", "kept", "assigned"])
        a, b, c = map(IRLabel, ["a", "b", "c"])
        left, right = map(IRVariable, ["left", "right"])
        phis = (
            IRInstruction("phi", [a, removed], [removed]),
            IRInstruction("phi", [a, kept, b, left, c, right], [kept]),
            IRInstruction("phi", [a, assigned, b, left], [assigned]),
        )
        fn.entry.append_instruction("stop")
        for phi in reversed(phis):
            fn.entry.insert_instruction(phi, 0)
        cache = IRAnalysesCache(fn)
        ssa = MakeSSA(cache, fn)
        ssa.dom = cache.request_analysis(DominatorTreeAnalysis)
        check = MakeSSACheck()
        with check.observe(10):
            ssa._remove_degenerate_phis(fn.entry)
        self.assertEqual(check.counts, {10: MakeSSACounts(1, 1, 1)})
        self.assertEqual([inst.opcode for inst in fn.entry.instructions], ["phi", "assign", "stop"])
