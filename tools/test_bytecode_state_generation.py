"""Seeded generation and opt-in real pinned-compiler/py-evm state regressions."""
from __future__ import annotations

from argparse import Namespace
import ast
from hashlib import file_digest
import json
import os
from pathlib import Path
import random
import re
import signal
import subprocess
import tempfile
import unittest

from bytecode_program import SARRAY, SCALARS, Argument, Internal, Map, Program, Write, abi_value, array_info, generated_deployment, generated_source, is_aggregate, is_dynarray, plan_calls
from bytecode_state_fuzz import ROOT, RUNNER, ReferenceClient, run_program


FAMILY_PREFIXES = ("state_sequence_", "state_stress_", "state_shape_")
HELLO_SOURCE = "@external\ndef hello() -> uint256:\n    return 17\n"
NATIVE_RUNNER = Path(os.environ.get("VYPER_STATE_RUNNER", str(RUNNER))).resolve()
BINARY_TOKENS = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "//",
                 ast.Mod: "%", ast.BitAnd: "&", ast.BitOr: "|", ast.BitXor: "^"}
COMPARISON_TOKENS = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=",
                     ast.Eq: "==", ast.NotEq: "!="}
BOOLEAN_TOKENS = {ast.And: "and", ast.Or: "or"}
WRAPPED_INTERACTIONS = {"min", "max", "unsafe_add", "unsafe_sub", "unsafe_mul"}
UNARY_INTERACTIONS = {"len", "keccak256", "convert"}


def python_tree(source: str) -> ast.Module:
    lines = source.splitlines()
    kept = []
    in_declaration = False
    for line in lines:
        if not line.startswith(" "):
            in_declaration = line.startswith(("struct ", "error ", "event ", "flag ", "interface "))
        kept.append("" if in_declaration else line)
    normalized = "\n".join(kept)
    normalized = re.sub(r"(?m)^(\s*for\s+[a-z]\d+):\s*.*?(\s+in\s+)", r"\1\2", normalized)
    normalized = re.sub(r"(?m)^([ \t]*)log ", r"\1", normalized)
    normalized = re.sub(r"\b(?:extcall|staticcall) ", "", normalized)
    return ast.parse(normalized)


def mutation_root(node: ast.AST, *, storage_only: bool = False) -> str | None:
    while type(node) is ast.Subscript:
        node = node.value
    if type(node) is ast.Name:
        return None if storage_only else node.id
    if type(node) is not ast.Attribute:
        return None
    if type(node.value) is ast.Name and node.value.id == "self":
        return f"self.{node.attr}"
    return mutation_root(node.value, storage_only=storage_only)


def storage_root(node: ast.AST) -> str | None:
    return mutation_root(node, storage_only=True)


def target_places(node: ast.AST):
    if type(node) in (ast.Tuple, ast.List):
        for element in node.elts:
            yield from target_places(element)
    else:
        yield node


def place_dump(node: ast.AST) -> str:
    return re.sub(r"ctx=(?:Store|Del)\(\)", "ctx=Load()", ast.dump(node))


def place_chain(node: ast.AST):
    while type(node) in (ast.Subscript, ast.Attribute):
        yield node
        node = node.value


def target_prefixes(tree: ast.AST) -> set[int]:
    return {id(place) for node in ast.walk(tree)
            if type(node) in (ast.Assign, ast.AugAssign, ast.AnnAssign)
            for target in (node.targets if type(node) is ast.Assign else [node.target])
            for leaf in target_places(target) for place in place_chain(leaf)}


def call_function_nodes(tree: ast.AST) -> set[int]:
    return {id(part) for call in ast.walk(tree)
            if type(call) is ast.Call for part in ast.walk(call.func)}


def place_type(node: ast.AST, program: Program, variables: dict[str, str]) -> str | Map | None:
    if type(node) is ast.Name:
        return variables.get(node.id)
    if type(node) is ast.Attribute and type(node.value) is ast.Name and node.value.id == "self":
        if node.attr in program.storage:
            return program.storage[node.attr]
        return program.maps.get(node.attr)
    if type(node) is ast.Subscript:
        parent = place_type(node.value, program, variables)
        if isinstance(parent, Map):
            return parent.value
        if isinstance(parent, str) and (info := array_info(parent)) is not None:
            return info.element
        return None
    if type(node) is ast.Attribute:
        parent = place_type(node.value, program, variables)
        if isinstance(parent, str) and parent in program.structs:
            return next(field.ty for field in program.structs[parent] if field.name == node.attr)
    return None


def map_depth(node: ast.AST, program: Program, variables: dict[str, str]) -> int:
    return sum(1 for place in place_chain(node) if type(place) is ast.Subscript
               and isinstance(place_type(place.value, program, variables), Map))


def function_variables(function: ast.FunctionDef) -> dict[str, str]:
    variables = {arg.arg: ast.unparse(arg.annotation) for arg in function.args.args}
    variables.update({node.target.id: ast.unparse(node.annotation)
                      for node in ast.walk(function)
                      if type(node) is ast.AnnAssign and type(node.target) is ast.Name})
    return variables


class FamilyRotationTests(unittest.TestCase):
    def test_bytecode_parity_skips_explicit_abi_decode_decimals_and_signed_wei(self) -> None:
        seeds = [f"20261202:{index}" for index in range(100)]
        parity_sources = [generated_source(seed, parity=True) for seed in seeds]
        for left_out in (r"abi_decode\(", r"decimal\)", r"\(a0: int\d+\) -> uint256:\n    return as_wei_value"):
            with self.subTest(left_out=left_out):
                self.assertTrue(any(re.search(left_out, generated_source(seed)) for seed in seeds))
                self.assertFalse(any(re.search(left_out, source) for source in parity_sources))

    def test_each_program_has_one_family_and_seeds_rotate_all_three(self):
        abi = [{"type": "function", "name": "f1", "inputs": []}]
        for base in (0, 20261202):
            chosen = []
            for index in range(6):
                seed = f"{base}:{index}"
                source = generated_source(seed)
                present = [prefix for prefix in FAMILY_PREFIXES if prefix in source]
                self.assertEqual(len(present), 1, seed)
                planned = {call["function"] for call in plan_calls(abi, seed, 15, ("0x01", "0x02"),
                                                                   generated=True)}
                self.assertTrue(any(name.startswith(present[0]) for name in planned), seed)
                self.assertFalse(any(name.startswith(prefix) for name in planned
                                     for prefix in FAMILY_PREFIXES if prefix != present[0]), seed)
                chosen.append(present[0])
            self.assertEqual(chosen[:3], chosen[3:])
            self.assertEqual(set(chosen), set(FAMILY_PREFIXES))
        firsts = {prefix for base in range(3) for prefix in FAMILY_PREFIXES
                  if prefix in generated_source(f"{base}:0")}
        self.assertEqual(firsts, set(FAMILY_PREFIXES))

    def test_calls_per_case_truncates_the_family_prefix(self):
        abi = [{"type": "function", "name": "f1", "inputs": []}]
        plan = plan_calls(abi, "0:0", 5, ("0x01", "0x02"), generated=True)
        self.assertEqual([call["function"] for call in plan],
                         ["state_fund", "state_send", "state_create",
                          "state_sequence_seed", "state_sequence_update"])

    def test_contract_witness_is_called_once_with_bounded_value(self) -> None:
        abi = [
            {"type": "function", "name": "f1", "inputs": [], "stateMutability": "payable"},
            {"type": "function", "name": "state_contract_case", "stateMutability": "payable",
             "inputs": [{"type": "uint8"}]},
            {"type": "function", "name": "state_contract_write", "inputs": [],
             "stateMutability": "payable"},
        ]
        plan = plan_calls(abi, "0:0", 15, ("0x01", "0x02"), generated=True)
        self.assertEqual(len(plan), 15)
        self.assertEqual([call["function"] for call in plan].count("state_contract_case"), 1)
        self.assertEqual(plan[-1]["function"], "state_contract_case")
        self.assertLessEqual(plan[-1]["value"], 32)
        self.assertNotIn("state_contract_write", [call["function"] for call in plan])
        self.assertTrue(all(0 <= call["value"] <= 32
                            for call in plan if call["function"] == "f1"))

    def test_default_argument_witness_rotates_arities_and_keeps_random_calls(self) -> None:
        abi = [
            {"type": "function", "name": "f1", "inputs": [], "stateMutability": "pure"},
            {"type": "function", "name": "state_contract_case",
             "inputs": [], "stateMutability": "pure"},
            {"type": "function", "name": "state_defaults_case",
             "inputs": [{"type": "uint8"}], "stateMutability": "pure"},
        ]
        for index in range(3):
            seed = f"20261202:{index}"
            arities: set[int] = set()
            for sequence_index in range(4):
                plan = plan_calls(abi, seed, 15, ("0x01", "0x02"), generated=True,
                                  call_seed=f"{seed}:calls:{sequence_index}",
                                  sequence_index=sequence_index)
                self.assertEqual(len(plan), 15)
                names = [call["function"] for call in plan]
                self.assertIn("f1", names)
                self.assertEqual(names.count("state_contract_case"), 1)
                self.assertEqual(names.count("state_defaults_case"), 2)
                arities.update(call["args"][0] for call in plan
                               if call["function"] == "state_defaults_case")
            self.assertEqual(arities, set(range(5)), seed)

    def test_seeded_programs_include_control_flow_and_failure_entries(self) -> None:
        required = {
            "cf_loop": {("continue", None), ("break", None), ("elif", None)},
            "cf_reason": {("indexed raise", "reason")},
            "cf_assert": {("assert", "reason")},
            "cf_raise": {("raise", None)},
            "cf_unreachable": {("raise", "UNREACHABLE"), ("assert", "UNREACHABLE")},
            "cf_custom": {("raise", "FlowError(item=item)"), ("assert", "FlowError(item=item)")},
            "cf_store": {("decorator", "nonreentrant"), ("return", None)},
            "cf_read": {("decorator", "nonreentrant"), ("decorator", "view")},
        }
        entry_names = set()
        range_forms = set()
        for index in range(64):
            tree = python_tree(generated_source(f"20261202:{index}"))
            functions = [node for node in tree.body
                         if type(node) is ast.FunctionDef and node.name.startswith("cf_")]
            external, = (node for node in functions
                         if any(type(decorator) is ast.Name and decorator.id == "external"
                                for decorator in node.decorator_list))
            entry_names.add(external.name)
            shapes = {("decorator", decorator.id) for decorator in external.decorator_list}
            for node in (child for function in functions for child in ast.walk(function)):
                match node:
                    case ast.Raise(exc=exc):
                        shapes.add(("raise", exc and ast.unparse(exc)))
                    case ast.Assert(msg=msg):
                        shapes.add(("assert", msg and ast.unparse(msg)))
                    case ast.Return(value=None):
                        shapes.add(("return", None))
                    case ast.Break() | ast.Continue():
                        shapes.add((type(node).__name__.lower(), None))
                    case ast.If(orelse=[ast.If()]):
                        shapes.add(("elif", None))
            helpers = {function.name: function for function in functions}
            for loop in (node for node in ast.walk(external) if type(node) is ast.For):
                for node in ast.walk(loop):
                    match node:
                        case ast.Subscript(value=ast.Name(),
                                           slice=ast.Call(func=ast.Attribute(attr=name))):
                            shapes.update(("indexed raise", ast.unparse(child.exc))
                                          for child in ast.walk(helpers[name])
                                          if type(child) is ast.Raise and child.exc)
            self.assertLessEqual(required[external.name], shapes, external.name)
            if external.name == "cf_loop":
                loop, = (node for node in external.body if type(node) is ast.For)
                range_forms.add((len(loop.iter.args), tuple(arg.arg for arg in loop.iter.keywords)))
        self.assertEqual(range_forms, {(2, ()), (1, ("bound",)), (2, ("bound",))})
        self.assertEqual(entry_names, set(required))


class RandomProgramShapeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.seeds = [f"20261202:{index}" for index in range(5000)]
        programs = [Program(random.Random(seed)) for seed in cls.seeds]
        cls.programs = programs
        cls.sources = [program.generate() for program in programs]
        cls.trees = [python_tree(source) for source in cls.sources]
        cls.interactions = [cls.find_interactions(source) for source in cls.sources]

    def assert_pattern(self, pattern):
        self.assertTrue(any(re.search(pattern, source, re.MULTILINE) for source in self.sources),
                        pattern)

    @staticmethod
    def internal_bodies(source: str) -> list[str]:
        return [ast.unparse(node) for node in python_tree(source).body
                if type(node) is ast.FunctionDef
                and any(type(decorator) is ast.Name and decorator.id == "internal"
                        for decorator in node.decorator_list)]

    @staticmethod
    def writers(source):
        result = {}
        for function in python_tree(source).body:
            if type(function) is not ast.FunctionDef or not re.fullmatch(r"g\d+", function.name):
                continue
            statement = function.body[0]
            target = None
            if type(statement) in (ast.Assign, ast.AugAssign):
                targets = statement.targets if type(statement) is ast.Assign else [statement.target]
                if len(targets) == 1 and storage_root(targets[0]) is not None:
                    target = targets[0]
            elif type(statement) is ast.Expr and type(statement.value) is ast.Call \
                    and type(statement.value.func) is ast.Attribute \
                    and statement.value.func.attr == "append":
                target = statement.value.func.value
            if target is not None and (type(statement) is not ast.Assign
                                       or ast.dump(statement.value) != ast.dump(target)):
                result[function.name] = place_dump(target)
        return result

    @staticmethod
    def transitive_writes(source):
        writes, calls = {}, {}
        for function in python_tree(source).body:
            if type(function) is not ast.FunctionDef or not re.fullmatch(r"g\d+", function.name):
                continue
            writes[function.name], calls[function.name] = set(), set()
            for node in ast.walk(function):
                if type(node) in (ast.Assign, ast.AugAssign):
                    targets = node.targets if type(node) is ast.Assign else [node.target]
                    writes[function.name].update(root for target in targets
                                                 for place in target_places(target)
                                                 if (root := storage_root(place)) is not None)
                if type(node) is not ast.Call or type(node.func) is not ast.Attribute:
                    continue
                if node.func.attr in ("append", "pop") \
                        and (root := storage_root(node.func.value)) is not None:
                    writes[function.name].add(root)
                name = RandomProgramShapeTests.internal_call_name(node)
                if name is not None:
                    calls[function.name].add(name)
        for _ in range(len(writes)):
            for name, callees in calls.items():
                for callee in callees:
                    writes[name] |= writes[callee]
        return writes

    @staticmethod
    def has_overlapping_read(source, snapshot_var=None):
        writes = RandomProgramShapeTests.transitive_writes(source)
        tree = python_tree(source)
        snapshot = {node for function in tree.body if type(function) is ast.FunctionDef
                    for statement in function.body
                    if type(statement) is ast.AnnAssign and type(statement.target) is ast.Name
                    and statement.target.id == snapshot_var
                    for node in ast.walk(statement)}
        for node in ast.walk(tree):
            if node in snapshot or type(node) is not ast.Subscript or type(node.ctx) is not ast.Load:
                continue
            name = mutation_root(node)
            if name is None:
                continue
            for effect in ast.walk(node.slice):
                callee = RandomProgramShapeTests.internal_call_name(effect)
                if callee is not None and name in writes[callee]:
                    return True
                if type(effect) is ast.Call and type(effect.func) is ast.Attribute \
                        and effect.func.attr == "pop" \
                        and mutation_root(effect.func.value) == name:
                    return True
        return False

    @staticmethod
    def witness_result_target(node):
        if type(node) is ast.Name:
            return node.id.startswith("state_witness_")
        return (type(node) is ast.Attribute and node.attr.startswith("state_witness_")
                and type(node.value) is ast.Name and node.value.id == "self")

    @staticmethod
    def internal_call_name(node):
        if type(node) is not ast.Call:
            return None
        function = node.func
        if type(function) is ast.Attribute and type(function.value) is ast.Name \
                and function.value.id == "self" and re.fullmatch(r"g\d+", function.attr):
            return function.attr
        return None

    @staticmethod
    def interaction_operands(node, selectors):
        if type(node) is ast.BinOp and type(node.op) in BINARY_TOKENS:
            return BINARY_TOKENS[type(node.op)], node.left, node.right, None
        if type(node) is ast.Compare and len(node.ops) == 1 \
                and type(node.ops[0]) in COMPARISON_TOKENS:
            return COMPARISON_TOKENS[type(node.ops[0])], node.left, node.comparators[0], None
        if type(node) is ast.BoolOp and len(node.values) == 2:
            return BOOLEAN_TOKENS[type(node.op)], *node.values, None
        if type(node) is not ast.Call or type(node.func) is not ast.Name:
            return None
        token = node.func.id
        if token in WRAPPED_INTERACTIONS and len(node.args) == 2:
            return token, *node.args, None
        if token not in UNARY_INTERACTIONS or not node.args:
            return None
        selected = node.args[0]
        selector = RandomProgramShapeTests.internal_call_name(selected)
        if selector not in selectors or len(selected.args) != 2:
            return None
        return token, *selected.args, selectors[selector]

    @staticmethod
    def selector_returns(tree):
        selectors = {}
        for node in tree.body:
            if type(node) is not ast.FunctionDef or len(node.body) != 1 \
                    or type(node.body[0]) is not ast.Return:
                continue
            value = node.body[0].value
            if type(value) is ast.Name and re.fullmatch(r"a\d+", value.id):
                selectors[node.name] = int(value.id[1:])
        return selectors

    @staticmethod
    def find_interactions(source):
        reads = RandomProgramShapeTests.writers(source)
        found = set()
        tree = python_tree(source)
        selectors = RandomProgramShapeTests.selector_returns(tree)
        external = next(node for node in tree.body if type(node) is ast.FunctionDef
                        and any(type(decorator) is ast.Name and decorator.id == "external"
                                for decorator in node.decorator_list))
        for statement in external.body:
            if type(statement) is not ast.Assign or not any(
                    RandomProgramShapeTests.witness_result_target(target)
                    for target in statement.targets):
                continue
            for node in ast.walk(statement.value):
                interaction = RandomProgramShapeTests.interaction_operands(node, selectors)
                if interaction is None:
                    continue
                token, left, right, required_read = interaction
                pairs = ((True, left, right, 1), (False, right, left, 0))
                for call_first, call, read, read_position in pairs:
                    if required_read is not None and read_position != required_read:
                        continue
                    name = RandomProgramShapeTests.internal_call_name(call)
                    if name is None:
                        continue
                    target = reads.get(name)
                    if target is not None and place_dump(read) == target:
                        found.add((token, call_first))
        return found

    def assert_interaction(self, token, call_first):
        self.assertTrue(any((token, call_first) in found for found in self.interactions),
                        (token, call_first))

    def test_augmented_assignment_operators_and_targets(self):
        for operator in ("+=", "-=", "*=", "//=", "%=", "&=", "|=", "^="):
            with self.subTest(operator=operator):
                self.assert_pattern(rf"^\s+\S+.*{re.escape(operator)} ")
        for pattern in (r"^\s+v\d+ [+*%/,&|^|-]+= ",
                        r"^\s+self\.s\d+ [+*%/,&|^|-]+= ",
                        r"^\s+self\.m\d+\[.*\] [+*%/,&|^|-]+= ",
                        r"^\s+self\.s\d+\[.*\] [+*%/,&|^|-]+= ",
                        r"^\s+self\.m\d+\[.*\] [+*%/,&|^|-]+= self\.g\d+\(",
                        r"^\s+self\.s\d+\[.*\] [+*%/,&|^|-]+= self\.g\d+\("):
            self.assert_pattern(pattern)
        dynamic_augmented = False
        for source in self.sources:
            dynamic = set(re.findall(r"(?m)^(s\d+): DynArray\[", source))
            write_bases = self.transitive_writes(source)
            for line in source.splitlines():
                target = re.match(
                    r"\s+(self\.([ms]\d+)\[.*\]) "
                    r"(?:\+=|-=|\*=|//=|%=|&=|\|=|\^=) (.*)", line)
                if target:
                    base, rhs = f"self.{target[2]}", target[3]
                    dynamic_augmented |= target[2] in dynamic
                    callees = re.findall(r"self\.(g\d+)\(", rhs)
                    if callees:
                        self.assertNotRegex(target[1], r"self\.g\d+\(|\.pop\(\)")
                    for callee in callees:
                        self.assertNotIn(base, write_bases[callee], line)
        self.assertTrue(dynamic_augmented, "no storage DynArray augmented element target")

    def test_calls_in_subscripts_arguments_and_nested_calls(self):
        self.assert_pattern(r"^\s+self\.[ms]\d+\[self\.g\d+\(.*\)\] =")
        self.assert_pattern(r"= .*self\.[ms]\d+\[self\.g\d+\(")
        self.assert_pattern(r"self\.g\d+\([^)]*self\.[sm]\d+")
        self.assert_pattern(r"self\.g\d+\([^)]*self\.g\d+\(")

    def test_order_interactions_cover_operators_in_both_positions(self):
        operators = ["+", "-", "*", "//", "%", "&", "|", "^",
                     "<", "<=", ">", ">=", "==", "!=", "and", "or"]
        wrapped = ["min", "max", "unsafe_add", "unsafe_sub", "unsafe_mul",
                   "len", "keccak256", "convert"]
        for token in operators + wrapped:
            for call_first in (True, False):
                with self.subTest(token=token, call_first=call_first):
                    self.assert_interaction(token, call_first)

    def test_aggregate_witnesses_cover_shapes_in_both_orders(self):
        expected = {(token, call_first)
                    for token in ("aggregate_field", "aggregate_element",
                                  "aggregate_pop", "aggregate_copy")
                    for call_first in (True, False)}
        actual = {program.witness for program in self.programs
                  if program.witness in expected}
        self.assertEqual(actual, expected)
        for program in self.programs:
            if program.witness in expected:
                self.assertTrue(program.witness_prefix, program.witness)

    def test_pop_append_and_snapshot_read(self):
        self.assert_pattern(r"self\.s\d+.*\.pop\(\).*[-+*/%&|^]")
        self.assert_pattern(r"self\.s\d+\[[^]]*\.pop\(\)")
        self.assert_pattern(r"self\.g\d+\([^)]*self\.s\d+[^)]*\.pop\(\)")
        self.assert_pattern(r"self\.s\d+\.append\(self\.g\d+\(")
        self.assert_pattern(r"self\.(s\d+)\[0\]\[self\.\1\.pop\(\)\[0\]\]")
        for source in self.sources:
            self.assertNotRegex(source, r"\ba\d+\.pop\(\)")
        self.assert_pattern(r"len\(a\d+\)|a\d+\[")
        overlap_reads = sum(self.has_overlapping_read(source, program.snapshot_var)
                            for program, source in zip(self.programs, self.sources))
        self.assertLessEqual(overlap_reads, len(self.sources) // 20)

    def test_exhausted_depth_storage_reads_use_leaf_indices(self):
        program = Program(random.Random(0))
        program.maps["m1"] = Map("uint256", "uint256")
        program.internals = [Internal("g2", [], ["uint256"], Write("self.s1", "uint256"),
                                      frozenset({"self.s1"}))]
        for seed in range(100):
            program.rng.seed(seed)
            read = program.storage_read("uint256", {}, 0)
            self.assertTrue(read.startswith("self.m1["), read)
            self.assertNotIn("self.g2(", read)

    def test_target_subscript_allows_nonoverlapping_internal_call(self):
        program = Program(random.Random(0))
        program.internals = [
            Internal("g0", [], ["uint256"], Write("self.s1", "uint256"),
                     frozenset({"self.s1"})),
            Internal("g1", [], ["uint256"], Write("self.s0", "uint256"),
                     frozenset({"self.s0"})),
        ]
        indices = []
        for seed in range(100):
            program.rng.seed(seed)
            index = program.subscript("self.s0", "uint256", {}, 1, target=True)
            indices.append(index.text)
        self.assertIn("self.g0()", indices)
        self.assertNotIn("self.g1()", indices)

    def test_interaction_audit_requires_direct_operands_and_a_load(self):
        source = """@internal
def g3() -> uint256:
    self.s1 = 1
    return self.s1
@external
def f4():
    state_witness_uint = (len(self.s2) + (self.g3() + self.s1))
    self.s1 = (3 + self.g3())
    state_witness_uint = len(self.g6(self.g3(), self.s1))
@internal
def g6(a0: uint256, a1: uint256) -> uint256:
    if a0 == 0:
        return a1
    v7: uint256 = 0
    return a0
"""
        found = self.find_interactions(source)
        self.assertIn(("+", True), found)
        self.assertNotIn(("len", True), found)
        self.assertNotIn(("+", False), found)

    def test_aggregate_shape_coverage(self):
        storage_types = {ty for program in self.programs for ty in program.storage.values()}
        annotations = []
        external_args, external_returns, internal_args, internal_returns = [], [], [], []
        local_types = []
        for tree in self.trees:
            annotations += [ast.unparse(node.annotation) for node in tree.body
                            if type(node) is ast.AnnAssign]
            for function in (node for node in tree.body if type(node) is ast.FunctionDef):
                args = [ast.unparse(arg.annotation) for arg in function.args.args]
                returns = ast.unparse(function.returns) if function.returns else ""
                internal = any(type(decorator) is ast.Name and decorator.id == "internal"
                               for decorator in function.decorator_list)
                external = any(type(decorator) is ast.Name and decorator.id == "external"
                               for decorator in function.decorator_list)
                if internal:
                    internal_args += args
                    internal_returns.append(returns)
                if external:
                    external_args += args
                    external_returns.append(returns)
                local_types += [ast.unparse(node.annotation) for node in ast.walk(function)
                                if type(node) is ast.AnnAssign]
        for group in (storage_types, local_types, internal_args, internal_returns,
                      external_args, external_returns):
            self.assertTrue(any(ty in group for program in self.programs for ty in program.structs),
                            "struct missing from a required declaration position")
        self.assertTrue(any(info and is_dynarray(info.element)
                            for ty in annotations + local_types
                            for info in [array_info(ty)]))
        for length in (1, 3, 4):
            self.assertTrue(any(info and not info.dynamic and info.length == length
                                for ty in annotations + local_types
                                for info in [array_info(ty)]))
        struct_static_lengths = {info.length for ty in annotations + local_types
                                 for info in [array_info(ty)]
                                 if info and not info.dynamic and "Struct" in info.element}
        self.assertEqual(struct_static_lengths, {1, 2, 3, 4})
        self.assertTrue(any(ty.startswith("DynArray[Struct") for ty in annotations + local_types))
        self.assertTrue(any((info := array_info(ty)) and not info.dynamic
                            and info.element != "uint256" for ty in annotations + local_types))
        for pattern in (r"self\.s\d+ = self\.s\d+", r"self\.s\d+ = [av]\d+",
                        r"[av]\d+: (?:Struct\d+|DynArray\[|[A-Za-z0-9_]+\[\d+\]) = self\.s\d+",
                        r"for i\d+: .* in \[", r"for i\d+: .* in self\.s\d+",
                        r"for i\d+: .* in [av]\d+"):
            self.assert_pattern(pattern)

    def test_witness_return_cannot_call_random_code(self):
        regression = Program(random.Random("0:2348"))
        regression_tree = python_tree(regression.generate())
        for program, tree in zip(self.programs + [regression], self.trees + [regression_tree]):
            if not program.witness_prefix:
                continue
            external = next(node for node in tree.body if type(node) is ast.FunctionDef
                            and any(type(decorator) is ast.Name and decorator.id == "external"
                                    for decorator in node.decorator_list))
            if external.returns is None:
                continue
            returned = external.body[-1]
            self.assertTrue(type(returned) is ast.Return, ast.unparse(external))
            self.assertFalse(any(self.internal_call_name(node) is not None
                                 for node in ast.walk(returned.value)), ast.unparse(returned))
            self.assertFalse(any(storage_root(node) is not None
                                 for node in ast.walk(returned.value)), ast.unparse(returned))

    def test_witness_external_contains_only_witness(self):
        regression = Program(random.Random("0:3454"))
        regression_tree = python_tree(regression.generate())
        for program, tree in zip(self.programs + [regression], self.trees + [regression_tree]):
            if not program.witness_prefix:
                continue
            external = next(node for node in tree.body if type(node) is ast.FunctionDef
                            and any(type(decorator) is ast.Name and decorator.id == "external"
                                    for decorator in node.decorator_list))
            expected = python_tree("@external\ndef witness():\n"
                                   + "\n".join(program.witness_prefix) + "\n").body[0]
            count = len(expected.body)
            self.assertEqual([ast.dump(node) for node in external.body[:count]],
                             [ast.dump(node) for node in expected.body])
            self.assertEqual(len(external.body), count + (external.returns is not None),
                             ast.unparse(external))

    def test_witness_programs_keep_random_external(self):
        checked = 0
        random_calls = 0
        for program, tree in zip(self.programs, self.trees):
            if not program.witness_prefix:
                continue
            checked += 1
            externals = [node for node in tree.body if type(node) is ast.FunctionDef
                         and any(type(decorator) is ast.Name and decorator.id == "external"
                                 for decorator in node.decorator_list)]
            self.assertGreaterEqual(len(externals), 2)
            random_calls += sum(self.internal_call_name(node) is not None
                                for external in externals[1:] for statement in external.body
                                for node in ast.walk(statement))
        self.assertGreater(checked, 0)
        self.assertGreater(random_calls, 0)

    def test_external_aggregate_array_signatures(self):
        arguments, returns = [], []
        for tree in self.trees:
            for function in (node for node in tree.body if type(node) is ast.FunctionDef
                             and any(type(decorator) is ast.Name and decorator.id == "external"
                                     for decorator in node.decorator_list)):
                arguments += [ast.unparse(arg.annotation) for arg in function.args.args]
                if function.returns:
                    returns.append(ast.unparse(function.returns))
        for group in (arguments, returns):
            self.assertTrue(any((info := array_info(ty)) and info.dynamic
                                and is_dynarray(info.element) for ty in group))
            self.assertTrue(any((info := array_info(ty)) and info.dynamic
                                and any(info.element in program.structs for program in self.programs)
                                for ty in group))
            self.assertTrue(any((info := array_info(ty)) and not info.dynamic
                                and (info.element != "uint256" or info.length != 2) for ty in group))

    def test_struct_field_and_map_value_types(self):
        self.assertTrue(any(is_dynarray(field.ty) for program in self.programs
                            for fields in program.structs.values() for field in fields))
        self.assertTrue(any(field.ty in SCALARS for program in self.programs
                            for fields in program.structs.values() for field in fields))
        self.assertTrue(any(field.ty in program.structs for program in self.programs
                            for fields in program.structs.values() for field in fields))
        self.assertTrue(any((info := array_info(field.ty)) and not info.dynamic
                            for program in self.programs for fields in program.structs.values()
                            for field in fields))
        self.assertTrue(any(isinstance(mapping.value, Map) for program in self.programs
                            for mapping in program.maps.values()))
        self.assertTrue(any(mapping.value in program.structs
                            for program in self.programs for mapping in program.maps.values()))
        self.assertTrue(any(isinstance(mapping.value, str) and array_info(mapping.value)
                            for program in self.programs for mapping in program.maps.values()))

    def aggregate_map_accesses(self, program, function):
        variables = function_variables(function)
        target_nodes = target_prefixes(function)
        call_functions = call_function_nodes(function)
        seen = set()
        for node in ast.walk(function):
            if type(node) is not ast.Subscript or id(node) in call_functions:
                continue
            depth = map_depth(node, program, variables)
            if depth == 0:
                continue
            ty = place_type(node, program, variables)
            if depth >= 2:
                kind = "nested"
            elif not isinstance(ty, str):
                continue
            elif ty in program.structs:
                kind = "struct"
            elif array_info(ty):
                kind = "array"
            else:
                continue
            seen.add((kind, "write" if id(node) in target_nodes else "read"))
        return seen

    def test_random_aggregate_map_accesses(self):
        seen = set()
        for program, tree in zip(self.programs, self.trees):
            names = {function.name for function in program.internals}
            for function in (node for node in tree.body if type(node) is ast.FunctionDef
                             and node.name in names):
                seen |= self.aggregate_map_accesses(program, function)
        self.assertEqual(seen, {(kind, access) for kind in ("nested", "struct", "array")
                                for access in ("read", "write")})

    def test_aggregate_map_read_coverage_ignores_target_prefixes(self):
        program = Program(random.Random(0))
        program.structs["Struct1"] = []
        program.maps["m0"] = Map("uint256", "Struct1")
        function = python_tree("@internal\ndef g0():\n    self.m0[0].f0 = 1\n").body[0]
        seen = self.aggregate_map_accesses(program, function)
        self.assertIn(("struct", "write"), seen)
        self.assertNotIn(("struct", "read"), seen)

    def test_aggregate_map_read_coverage_ignores_mutation_receivers(self):
        program = Program(random.Random(0))
        program.maps["m0"] = Map("uint256", "DynArray[uint256, 3]")
        cases = (
            ("self.m0[0].append(1)", set()),
            ("self.m0[0].pop()", set()),
            ("v0: uint256 = self.m0[0][0]", {("array", "read")}),
        )
        for statement, expected in cases:
            with self.subTest(statement=statement):
                function = python_tree(f"@internal\ndef g0():\n    {statement}\n").body[0]
                self.assertEqual(self.aggregate_map_accesses(program, function), expected)

    def test_aggregate_literal_values(self):
        literals = set()
        for program, tree in zip(self.programs, self.trees):
            names = {function.name for function in program.internals}
            for function in (node for node in tree.body if type(node) is ast.FunctionDef
                             and node.name in names):
                variables = function_variables(function)
                for node in ast.walk(function):
                    if type(node) is not ast.Assign or len(node.targets) != 1:
                        continue
                    ty = place_type(node.targets[0], program, variables)
                    if not isinstance(ty, str) or not is_aggregate(ty):
                        continue
                    value = node.value
                    if type(value) is ast.List:
                        literals.add("array")
                    elif type(value) is ast.Call and type(value.func) is ast.Name \
                            and value.func.id in program.structs:
                        literals.add("struct")
        self.assertEqual(literals, {"array", "struct"})

    def test_whole_aggregate_storage_copies(self):
        copies = set()
        for program, tree in zip(self.programs, self.trees):
            for function in (node for node in tree.body if type(node) is ast.FunctionDef):
                variables = function_variables(function)
                for node in ast.walk(function):
                    if type(node) is not ast.Assign or len(node.targets) != 1:
                        continue
                    target, value = node.targets[0], node.value
                    ty = place_type(target, program, variables)
                    if not isinstance(ty, str) or not is_aggregate(ty):
                        continue
                    if storage_root(target) is not None and storage_root(value) is not None \
                            and place_dump(target) != place_dump(value):
                        copies.add("storage-storage")
                    elif storage_root(target) is not None and type(value) is ast.Name:
                        copies.add("memory-storage")
                    elif type(target) is ast.Name and storage_root(value) is not None:
                        copies.add("storage-memory")
        self.assertEqual(copies, {"storage-storage", "memory-storage", "storage-memory"})

    def struct_field_accesses(self, program, function):
        variables = function_variables(function)
        target_nodes = target_prefixes(function)
        call_functions = call_function_nodes(function)
        seen = set()
        for node in ast.walk(function):
            if type(node) is ast.Attribute and type(node.ctx) is ast.Load \
                    and id(node) not in target_nodes and id(node) not in call_functions \
                    and place_type(node.value, program, variables) in program.structs:
                seen.add("read")
            if type(node) not in (ast.Assign, ast.AugAssign):
                continue
            targets = node.targets if type(node) is ast.Assign else [node.target]
            for place in (place for target in targets for place in target_places(target)):
                if type(place) is ast.Attribute \
                        and place_type(place.value, program, variables) in program.structs:
                    seen.add("augmented-write" if type(node) is ast.AugAssign else "write")
        return seen

    def test_random_struct_field_access(self):
        seen = set()
        for program, tree in zip(self.programs, self.trees):
            names = {function.name for function in program.internals}
            functions = (node for node in tree.body if type(node) is ast.FunctionDef
                         and node.name in names)
            for function in functions:
                seen |= self.struct_field_accesses(program, function)
        self.assertEqual(seen, {"read", "write", "augmented-write"})

    def test_struct_field_read_coverage_ignores_target_prefixes(self):
        program = Program(random.Random(0))
        program.storage["s0"] = "Struct1"
        program.structs["Struct1"] = [Argument("f0", "Struct2")]
        program.structs["Struct2"] = [Argument("f0", "uint256")]
        function = python_tree("@internal\ndef g0():\n    self.s0.f0.f0 = 1\n").body[0]
        self.assertEqual(self.struct_field_accesses(program, function), {"write"})

    def test_struct_field_read_coverage_ignores_mutation_receivers(self):
        program = Program(random.Random(0))
        program.storage["s0"] = "Struct1"
        program.structs["Struct1"] = [Argument("f0", "DynArray[uint256, 3]")]
        cases = (
            ("self.s0.f0.append(1)", set()),
            ("self.s0.f0.pop()", set()),
            ("v0: uint256 = self.s0.f0[0]", {"read"}),
        )
        for statement, expected in cases:
            with self.subTest(statement=statement):
                function = python_tree(f"@internal\ndef g0():\n    {statement}\n").body[0]
                self.assertEqual(self.struct_field_accesses(program, function), expected)

    def test_internal_aggregate_call_values(self):
        seen = set()
        for program, tree in zip(self.programs, self.trees):
            internals = {function.name: function for function in program.internals}
            for node in ast.walk(tree):
                name = self.internal_call_name(node)
                if name not in internals:
                    continue
                internal = internals[name]
                if any(is_aggregate(arg.ty) for arg, _ in zip(internal.args, node.args)):
                    seen.add("argument")
                if any(is_aggregate(ty) for ty in internal.returns):
                    seen.add("return")
        self.assertEqual(seen, {"argument", "return"})

    def array_loop_interactions(self, node):
        seen = set()
        frozen = storage_root(node.iter)
        target_nodes = target_prefixes(node)
        call_functions = call_function_nodes(node)
        for effect in (effect for statement in node.body for effect in ast.walk(statement)):
            if type(effect) in (ast.Attribute, ast.Subscript) \
                    and type(effect.ctx) is ast.Load and id(effect) not in target_nodes \
                    and id(effect) not in call_functions and storage_root(effect) is not None:
                seen.add("read")
            if type(effect) in (ast.Assign, ast.AugAssign):
                targets = effect.targets if type(effect) is ast.Assign else [effect.target]
                if any((root := storage_root(place)) is not None and root != frozen
                       for target in targets for place in target_places(target)):
                    seen.add("write")
            if type(effect) is ast.Call and type(effect.func) is ast.Attribute \
                    and effect.func.attr in ("append", "pop") \
                    and (root := storage_root(effect.func.value)) is not None \
                    and root != frozen:
                seen.add("write")
        return seen

    def test_array_loop_storage_interactions(self):
        seen = set()
        for tree in self.trees:
            for node in ast.walk(tree):
                if type(node) is not ast.For or (type(node.iter) is ast.Call
                                                 and type(node.iter.func) is ast.Name
                                                 and node.iter.func.id == "range"):
                    continue
                seen |= self.array_loop_interactions(node)
        self.assertEqual(seen, {"read", "write"})

    def test_array_loop_read_coverage_requires_value_reads(self):
        cases = (
            ("        self.s2[0] = 1\n", {"write"}),
            ("        self.g0()\n", set()),
            ("        self.s2.append(1)\n", {"write"}),
        )
        for statement, expected in cases:
            with self.subTest(statement=statement):
                function = python_tree("@external\ndef f0():\n    for i0: uint256 in self.s1:\n"
                                       + statement).body[0]
                self.assertEqual(self.array_loop_interactions(function.body[0]), expected)

    def test_aggregate_append_arguments_have_no_storage_reads(self):
        for program, tree in zip(self.programs, self.trees):
            for function in (node for node in tree.body if type(node) is ast.FunctionDef):
                variables = function_variables(function)
                for node in ast.walk(function):
                    if type(node) is not ast.Call or type(node.func) is not ast.Attribute \
                            or node.func.attr != "append" or not node.args:
                        continue
                    receiver_ty = place_type(node.func.value, program, variables)
                    info = array_info(receiver_ty) if isinstance(receiver_ty, str) else None
                    if info and is_aggregate(info.element):
                        self.assertTrue(all(storage_root(effect) is None
                                            for effect in ast.walk(node.args[0])),
                                        ast.unparse(node))

    def test_nested_tuple_abi_values(self):
        rng = random.Random(0)
        addresses = ("0x01", "0x02")
        item = {"type": "tuple", "components": [
            {"name": "f0", "type": "uint256"},
            {"name": "f1", "type": "tuple[]", "components": [
                {"name": "b", "type": "bool"}, {"name": "a", "type": "address"}]}]}
        for _ in range(20):
            value = abi_value(item, rng, addresses)
            self.assertEqual(len(value), 2)
            self.assertIsInstance(value[0], int)
            self.assertLessEqual(len(value[1]), 3)
            for nested in value[1]:
                self.assertEqual(len(nested), 2)
                self.assertIsInstance(nested[0], bool)
                self.assertIn(nested[1], addresses)

    def test_dynamic_abi_arguments_include_empty_and_boundary_lengths(self) -> None:
        rng = random.Random(0)
        for abi_type, decode in (("bytes", lambda value: bytes.fromhex(value[2:])),
                                 ("string", lambda value: value.encode("ascii"))):
            with self.subTest(abi_type=abi_type):
                lengths = {len(decode(abi_value({"type": abi_type}, rng, ())))
                           for _ in range(100)}
                self.assertTrue({0, 31, 32, 33, 64} <= lengths)
                self.assertLessEqual(max(lengths), 64)

    def test_seeded_bytes_and_string_builtins_use_call_arguments(self) -> None:
        builtins = {"concat", "slice", "keccak256", "sha256", "convert", "abi_encode"}
        reached: set[tuple[str, str]] = set()
        for tree in self.trees[:256]:
            function = tree.body[-2]
            parameters = function_variables(function)
            for call in ast.walk(function):
                if type(call) is not ast.Call or type(call.func) is not ast.Name:
                    continue
                if call.func.id not in builtins or not call.args or type(call.args[0]) is not ast.Name:
                    continue
                argument = parameters[call.args[0].id].split("[")[0]
                reached.add((call.func.id, argument))
        self.assertLessEqual({(builtin, argument) for builtin in builtins
                              for argument in ("Bytes", "String")}, reached)

    def test_seeded_numeric_operations_use_call_arguments(self) -> None:
        builtins = {"convert", "max_value", "min_value", "unsafe_div", "pow_mod256",
                    "uint256_addmod", "uint256_mulmod", "abs", "as_wei_value", "floor", "ceil",
                    "epsilon", "min", "max"}
        operators = {ast.LShift, ast.RShift, ast.BitAnd, ast.BitOr, ast.BitXor, ast.Pow,
                     ast.Div, ast.Mod, ast.Add, ast.Sub, ast.Mult}
        family = lambda ty: ty if ty in ("bytes20", "bytes32") else re.sub(r"\d+|\[.*", "", ty)
        reached: set[str | type[ast.operator]] = set()
        converted: set[tuple[str, str]] = set()
        for tree in self.trees[:512]:
            function = tree.body[-1]
            parameters = function_variables(function)
            self.assertTrue({node.id for node in ast.walk(function.body[0])
                             if type(node) is ast.Name} & set(parameters))
            for node in ast.walk(function):
                if type(node) is ast.BinOp:
                    reached.add(type(node.op))
                    if type(node.op) is ast.LShift:
                        self.assertEqual(ast.unparse(node.right), "a1")
                    if type(node.op) is ast.Pow:
                        reached.add("literal base" if type(node.left) is ast.Constant else "literal exponent")
                if type(node) is not ast.Call or type(node.func) is not ast.Name:
                    continue
                reached.add(node.func.id)
                if node.func.id == "convert":
                    value = node.args[0]
                    source = family(parameters[value.id]) if type(value) is ast.Name else "decimal"
                    converted.add((source, family(ast.unparse(node.args[1]))))
        self.assertLessEqual(builtins | operators | {"literal base", "literal exponent"}, reached)
        self.assertLessEqual({("int", "uint"), ("uint", "int"), ("bool", "int"), ("int", "bool"),
                              ("bytes", "uint"), ("Bytes", "int"), ("bytes32", "bytes"),
                              ("bytes", "bytes32"), ("address", "uint"), ("address", "bytes20"),
                              ("address", "bytes32"), ("uint", "address"),
                              ("decimal", "int"), ("decimal", "uint"), ("decimal", "bool"),
                              ("decimal", "bytes32"), ("int", "decimal"), ("uint", "decimal"),
                              ("bool", "decimal"), ("bytes32", "decimal")},
                             converted)

    def test_random_unsafe_division_takes_side_effecting_divisors(self) -> None:
        divisors = (call.args[1] for tree in self.trees[:512] for call in ast.walk(tree)
                    if type(call) is ast.Call and type(call.func) is ast.Name
                    and call.func.id == "unsafe_div")
        self.assertTrue(any(type(node) is ast.Call and type(node.func) is ast.Attribute
                            for divisor in divisors for node in ast.walk(divisor)))

    def test_random_integer_code_uses_wider_operators_and_widths(self) -> None:
        random_code = [source.rsplit("\n@external", 1)[0] for source in self.sources[:512]]
        for pattern in (r" \*\* [0-3]\)", r"\w << \(", r"\w >> (?!\d)", r" <<= ", r" >>= ",
                        r"unsafe_div\(", r"pow_mod256\(", r"uint256_addmod\(", r"uint256_mulmod\(",
                        r"abs\(", r": uint16\b", r": uint64\b", r": int32\b", r": int200\b"):
            with self.subTest(pattern=pattern):
                self.assertTrue(any(re.search(pattern, source) for source in random_code))

    def test_random_left_shifts_use_amounts_above_word_width(self) -> None:
        oversized: set[type[ast.BinOp] | type[ast.AugAssign]] = set()
        for tree in self.trees[:512]:
            for node in ast.walk(tree):
                if type(node) not in (ast.BinOp, ast.AugAssign) or type(node.op) is not ast.LShift:
                    continue
                amount = node.right if type(node) is ast.BinOp else node.value
                if type(amount) is ast.Constant and amount.value > 256:
                    oversized.add(type(node))
        self.assertEqual(oversized, {ast.BinOp, ast.AugAssign})

    def test_generated_aggregate_types_bound_literal_expansion(self) -> None:
        def leaves(ty: str, program: Program) -> int:
            if ty in program.structs:
                return sum(leaves(field.ty, program) for field in program.structs[ty])
            info = array_info(ty)
            return info.length * leaves(info.element, program) if info else 1

        largest = max(leaves(ty, program)
                      for program in self.programs for ty in program.types)
        self.assertLessEqual(largest, 32)

    def test_array_literal_indices_are_in_bounds(self):
        for source, tree in zip(self.sources, self.trees):
            arrays = {name: 2 if ty == SARRAY else 3
                      for name, ty in re.findall(r"(?m)^(s\d+): (uint256\[2\]|DynArray\[uint256, 3\])$",
                                                 source)}
            for node in ast.walk(tree):
                if type(node) is not ast.Subscript or type(node.value) is not ast.Attribute \
                        or type(node.value.value) is not ast.Name or node.value.value.id != "self" \
                        or node.value.attr not in arrays or type(node.slice) is not ast.Constant \
                        or type(node.slice.value) is not int:
                    continue
                self.assertTrue(0 <= node.slice.value < arrays[node.value.attr],
                                f"out-of-range index in {ast.unparse(node)}")

    def test_write_bases_match_emitted_body(self):
        for seed, program, source in zip(self.seeds, self.programs, self.sources):
            actual = self.transitive_writes(source)
            for function in program.internals:
                self.assertEqual(function.write_bases, frozenset(actual[function.name]),
                                 f"{seed} {function.name}")

    def test_witness_writers_are_fixed_shape(self):
        for tree in self.trees:
            functions = {node.name: node for node in tree.body if type(node) is ast.FunctionDef}
            for node in ast.walk(tree):
                if type(node) is not ast.Assign or not any(
                        RandomProgramShapeTests.witness_result_target(target)
                        for target in node.targets):
                    continue
                for call in ast.walk(node.value):
                    name = self.internal_call_name(call)
                    if name is None:
                        continue
                    body = functions[name].body
                    if len(body) == 1 and type(body[0]) is ast.Return:
                        continue
                    self.assertEqual(len(body), 2, name)
                    self.assertNotIn(".pop()", ast.unparse(functions[name]), name)

    def test_internal_writes_tuples_and_defaults(self):
        self.assert_pattern(r"@internal\ndef g\d+\([^)]*\) -> \([^)]*,[^)]*\):")
        self.assert_pattern(r"^\s+v\d+, self\.s\d+ = self\.g\d+\(")
        bodies = [body for source in self.sources for body in self.internal_bodies(source)]
        for pattern in (r"self\.m\d+\[.*\] =", r"self\.s\d+\[0\] =",
                        r"self\.s\d+\.append\(", r"v\d+: .* = self\.g\d+\("):
            self.assertTrue(any(re.search(pattern, body) for body in bodies), pattern)
        self.assert_pattern(r"^\s+self\.m\d+\[self\.g\d+\(.*\)\] = self\.[sm]\d+")
        default = re.compile(r"def (g\d+)\(a0: [^,]+ = [^)]+\):")
        for source in self.sources:
            function = default.search(source)
            if function and re.search(rf"self\.{function[1]}\(\)", source) \
                    and re.search(rf"self\.{function[1]}\([^)]+", source):
                break
        else:
            self.fail("no defaulted internal function called with and without its default")

    def test_internal_shape_audit_ignores_external_bodies(self):
        source = """@internal
def g0() -> uint256:
    return 0
@external
def f1():
    self.m0[0] = 1
    self.s0[0] = 1
    self.s0.append(1)
    v2: uint256 = self.g0()
"""
        bodies = self.internal_bodies(source)
        self.assertEqual(len(bodies), 1)
        for pattern in (r"self\.m\d+\[.*\] =", r"self\.s\d+\[0\] =",
                        r"self\.s\d+\.append\(", r"v\d+: .* = self\.g\d+\("):
            self.assertFalse(re.search(pattern, bodies[0]), pattern)


@unittest.skipUnless(os.environ.get("VYPER_STATE_VYPER"),
                     "set VYPER_STATE_VYPER to a clean VYPER_PIN checkout for real integration")
class GeneratedStateIntegrationTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        self.case_index = 0
        self.client = ReferenceClient()
        self.addCleanup(self.client.close)

    def make_case(self, source, *, seed="explicit", generated=False, calls=None,
                  constructor_args=(), deployment_value=0, calls_per_case=6):
        directory = self.directory / str(self.case_index)
        self.case_index += 1
        directory.mkdir()
        (directory / "source.vy").write_text(source)
        config = {
            "name": "generation_regression", "seed": seed,
            "vyper": os.environ["VYPER_STATE_VYPER"], "source_dir": str(ROOT),
            "optimize": "none", "experimental_codegen": True,
            "generated": generated, "constructor_args": list(constructor_args),
            "deployment_value": deployment_value, "calls": calls,
            "calls_per_case": calls_per_case,
            "python_hash_seed": "0",
        }
        (directory / "case.json").write_text(json.dumps(config))
        return directory, config

    def worker(self, source, **options):
        directory, config = self.make_case(source, **options)
        response, = self.client.capture(directory, config, 120)
        self.assertIn(response["status"], ("passed", "compiler-rejected"), response)
        return directory, response

    def test_worker_reuses_process_after_compiler_reject_and_restarts_after_failures(self):
        source = HELLO_SOURCE
        self.assertEqual(self.worker(source, calls=[])[1]["status"], "passed")
        previous = self.client.process
        self.assertEqual(self.worker("this is not valid Vyper")[1]["status"], "compiler-rejected")
        self.assertIs(self.client.process, previous)

        directory, config = self.make_case(source)
        previous.send_signal(signal.SIGSTOP)
        with self.assertRaises(subprocess.TimeoutExpired):
            tuple(self.client.capture(directory, config, 0.1))
        self.assertIsNotNone(previous.returncode)

        self.assertEqual(self.worker(source, calls=[])[1]["status"], "passed")
        previous = self.client.process
        directory, config = self.make_case(source)
        (directory / "case.json").write_text("{")
        with self.assertRaises(OSError):
            tuple(self.client.capture(directory, config, 120))
        self.assertIsNotNone(previous.returncode)

        self.assertEqual(self.worker(source, calls=[])[1]["status"], "passed")
        previous = self.client.process
        directory, config = self.make_case(source, calls=[{"function": "missing", "args": []}])
        response, = self.client.capture(directory, config, 120)
        self.assertEqual(response["status"], "reference-error")
        self.assertIsNotNone(previous.returncode)
        self.assertEqual(self.worker(source, calls=[])[1]["status"], "passed")

    def generated_case(self, seed, **options):
        return self.worker(generated_source(seed), seed=seed, generated=True,
                           **generated_deployment(seed), **options)

    @unittest.skipUnless(NATIVE_RUNNER.is_file(), "requires the emitted native runner")
    def test_later_archive_failure_keeps_first_replay_and_replaces_worker(self) -> None:
        args = Namespace(reference_timeout=120, timeout=30, runner=NATIVE_RUNNER)
        with NATIVE_RUNNER.open("rb") as stream:
            digest = file_digest(stream, "sha256").hexdigest()
        control, config = self.make_case(HELLO_SOURCE, calls=[])
        baseline = run_program(control, config, args, digest, client=self.client)
        self.assertIsNone(baseline.reference_failure)
        previous = self.client.process
        directory, config = self.make_case(HELLO_SOURCE, calls=[])
        obstruction = directory / "sequence_001"
        obstruction.write_text("not a sequence directory")
        result = run_program(directory, config, args, digest, client=self.client, sequences=4)
        self.assertIsNotNone(result.reference_failure)
        self.assertEqual(result.reference_failure.status, "reference-error")
        self.assertEqual(result.reference_failure.case, f"{directory.name}/sequence_001")
        self.assertEqual([seq.status for seq in result.sequences], ["passed"])
        failure = json.loads((directory / "reference-failure.json").read_bytes())
        self.assertEqual(failure["status"], result.reference_failure.status)
        self.assertEqual(obstruction.read_text(), "not a sequence directory")
        for path in control.iterdir():
            self.assertEqual(path.read_bytes(), (directory / path.name).read_bytes(), path.name)
        self.assertIsNotNone(previous.returncode)
        self.assertEqual(self.worker(HELLO_SOURCE, calls=[])[1]["status"], "passed")

    @staticmethod
    def execution(directory):
        traces = json.loads((directory / "traces.json").read_text())
        worlds = [trace for trace in traces if trace["trace_type"] == "state_checkpoint"]
        calls = [trace for trace in traces if trace["trace_type"] == "call"]
        deployment = next(trace for trace in traces if trace["trace_type"] == "deployment")
        return deployment, worlds, calls

    @staticmethod
    def accounts(world):
        return {account["address"]: account for account in world["accounts"]}

    def accepted_case(self):
        # Program may intentionally hit stock compiler rejections. Do not replace
        # it with a fixed source: require a real accepted seeded program instead.
        for index in range(10):
            directory, response = self.generated_case(f"0:{index}")
            if response["status"] == "passed":
                return directory
            self.assertEqual(response["status"], "compiler-rejected", response)
        self.fail("no compiler-accepted generated program among ten deterministic seeds")

    def test_default_seeds_execute_funding_transfer_and_endowed_self_copy(self):
        accepted = 0
        for index in range(8):
            with self.subTest(seed=f"0:{index}"):
                directory, response = self.generated_case(f"0:{index}")
                if response["status"] == "compiler-rejected":
                    continue
                self.assertEqual(response["status"], "passed", response)
                accepted += 1
                deployment, worlds, calls = self.execution(directory)
                plan = json.loads((directory / "calls.json").read_text())
                self.assertTrue(deployment["deployment_succeeded"])
                self.assertEqual(response["checkpoints"], 7)
                self.assertEqual([call["call_succeeded"] for call in calls[:3]], [True] * 3)
                contract = deployment["deployed_address"].lower()
                accounts = [self.accounts(world) for world in worlds]
                endowment = plan["deployment_value"]
                self.assertEqual(accounts[0][contract]["balance"], endowment)
                self.assertEqual(accounts[0][contract]["storage"],
                                 [{"slot": 0, "value": plan["constructor_args"][0]}])
                self.assertEqual(accounts[1][contract]["balance"], endowment + plan["calls"][0]["value"])
                recipient, amount = plan["calls"][1]["args"]
                recipient = recipient.lower()
                self.assertEqual(accounts[2][contract]["balance"], accounts[1][contract]["balance"] - amount)
                self.assertEqual(accounts[2][recipient]["balance"], accounts[1][recipient]["balance"] + amount)
                self.assertEqual(accounts[1][recipient]["code"], "")
                self.assertGreater(accounts[0][recipient]["balance"], 0)
                created = set(accounts[3]) - set(accounts[2])
                self.assertEqual(len(created), 1)
                child = accounts[3][created.pop()]
                self.assertEqual(child["balance"], plan["calls"][2]["args"][0])
                self.assertEqual(child["nonce"], 1)
                self.assertEqual(child["code"], accounts[0][contract]["code"])
                self.assertTrue(child["code"])
                self.assertEqual(child["storage"], [])  # Copy runtime, not constructor state.
                self.assertEqual(accounts[3][contract]["nonce"], accounts[2][contract]["nonce"] + 1)
                self.assertEqual(accounts[3][contract]["balance"], accounts[2][contract]["balance"])
        self.assertGreater(accepted, 0, "all seeded programs were compiler-rejected")

    def test_saved_plan_replay_and_bounds_preserve_real_state(self):
        directory = self.accepted_case()
        original_deployment, original_worlds, original_calls = self.execution(directory)
        source = (directory / "source.vy").read_text()
        scenario = json.loads((directory / "calls.json").read_text())
        # This is the explicit-source path: saved calls/constructor/endowment win,
        # and no generated prefix is injected when calls are already supplied.
        replay, response = self.worker(source, **scenario)
        self.assertEqual(response["status"], "passed", response)
        deployment, worlds, calls = self.execution(replay)
        self.assertEqual(worlds, original_worlds)
        self.assertEqual([call["call_succeeded"] for call in calls],
                         [call["call_succeeded"] for call in original_calls])
        self.assertEqual(deployment["deployment_succeeded"], original_deployment["deployment_succeeded"])
        contract = deployment["deployed_address"].lower()

        extra = [
            {"function": "state_create", "args": [2], "value": 2},
            {"function": "state_create", "args": [3], "value": 3},
            {"function": "state_fund", "args": [], "value": 33},
            {"function": "state_send", "args": [scenario["calls"][1]["args"][0], 17]},
            {"function": "state_create", "args": [17], "value": 17},
        ]
        bounded, response = self.worker(source, **{**scenario, "calls": scenario["calls"] + extra})
        self.assertEqual(response["status"], "passed", response)
        _, worlds, calls = self.execution(bounded)
        self.assertEqual([call["call_succeeded"] for call in calls[-5:]],
                         [True, False, False, False, False])
        before = self.accounts(worlds[-6])
        after = self.accounts(worlds[-5])
        self.assertEqual(len(set(after) - set(before)), 1)
        self.assertEqual(after[contract]["nonce"], before[contract]["nonce"] + 1)
        for world in worlds[-4:]:
            self.assertEqual(self.accounts(world), after)

    def test_planned_sequence_checks_rollback_then_recovers(self):
        from eth_abi import decode

        directory, response = self.generated_case("20261202:0", calls_per_case=11)
        self.assertEqual(response["status"], "passed", response)
        _, worlds, calls = self.execution(directory)
        plan = json.loads((directory / "calls.json").read_text())["calls"][3:]
        sequence = calls[3:]
        self.assertEqual([call["call_succeeded"] for call in sequence],
                         [True, True, True, False, False, True, True, True])
        # Both failures follow real mutations in the contract and must preserve
        # the complete post-pop world, not just the value returned by a getter.
        self.assertEqual(worlds[6]["accounts"], worlds[7]["accounts"])
        self.assertEqual(worlds[6]["accounts"], worlds[8]["accounts"])
        values = plan[0]["args"][1].copy()
        _, index, value = plan[1]["args"]
        values[index] = value
        popped = values.pop()
        self.assertEqual(decode(["uint256", "uint256"],
                                bytes.fromhex(sequence[2]["output"])), (popped, value))
        self.assertEqual(decode(["uint256[]", "uint256"],
                                bytes.fromhex(sequence[5]["output"])), (tuple(values), value))
        _, index, recovered = plan[6]["args"]
        values[index] = recovered
        self.assertEqual(decode(["uint256[]", "uint256"],
                                bytes.fromhex(sequence[7]["output"])),
                         (tuple(values), value + recovered))

    def test_nested_aggregate_roundtrips_shrink_and_cross_word_boundaries(self):
        from eth_abi import decode
        from bytecode_program_shapes import calls as shape_calls

        seed = "20261202:2"
        plan = shape_calls(seed)
        directory, response = self.worker(
            generated_source(seed), calls=plan, **generated_deployment(seed))
        self.assertEqual(response["status"], "passed", response)
        _, _, calls = self.execution(directory)
        self.assertTrue(all(call["call_succeeded"] for call in calls))
        leaf_type = "(bytes,string,uint256[2])"
        types = [f"({leaf_type},{leaf_type}[],uint256[][])", "bytes", "string", "uint256"]

        def leaf(value):
            return bytes.fromhex(value[0][2:]), value[1], tuple(value[2])

        for operation, call in zip(plan[:-1], calls[:-1]):
            packet, blob, text = operation["args"]
            expected = (leaf(packet[0]), tuple(map(leaf, packet[1])),
                        tuple(tuple(row) for row in packet[2]))
            actual = decode(types, bytes.fromhex(call["output"]))
            self.assertEqual(actual[:3], (expected, bytes.fromhex(blob[2:]), text))
        self.assertEqual(calls[-1]["output"], calls[-2]["output"])

    @unittest.skipUnless(NATIVE_RUNNER.is_file(), "requires the emitted native runner")
    def test_seeded_explicit_abi_roundtrip_replays_byte_and_string_values(self) -> None:
        seed = "20261202:9"
        source = generated_source(seed)
        match = re.search(r"def (f\d+)\(a0: String\[64\], a1: Bytes\[64\], a2: address\)", source)
        self.assertIsNotNone(match)
        address = "0x" + "11" * 20
        calls = [{"function": match[1], "args": [text, "0x" + "ab" * length, address]}
                 for text, length in (("", 0), ("a" * 33, 64), ("b" * 64, 31))]
        actual = self.replay_calls(source, seed, calls)
        self.assertEqual([call["call_succeeded"] for call in actual], [True] * len(calls))

    def replay_calls(self, source: str, seed: str, calls: list[dict]) -> list[dict]:
        directory, config = self.make_case(source, calls=calls, **generated_deployment(seed))
        runner = Namespace(reference_timeout=120, timeout=30, runner=NATIVE_RUNNER)
        with NATIVE_RUNNER.open("rb") as stream:
            digest = file_digest(stream, "sha256").hexdigest()
        result = run_program(directory, config, runner, digest, client=self.client)
        self.assertIsNone(result.reference_failure)
        self.assertEqual([sequence.status for sequence in result.sequences], ["passed"])
        _, _, actual = self.execution(directory)
        return actual

    @unittest.skipUnless(NATIVE_RUNNER.is_file(), "requires the emitted native runner")
    def test_seeded_bounded_range_replays_loop_control_and_reverts(self) -> None:
        seed = "20261202:0"
        calls = json.loads('''[
            {"function": "cf_loop", "args": [1, 5]},
            {"function": "cf_loop", "args": [0, 6]},
            {"function": "cf_loop", "args": [2, 1]},
            {"function": "cf_loop", "args": [2, 2]}
        ]''')
        actual = self.replay_calls(generated_source(seed), seed, calls)
        self.assertEqual([call["call_succeeded"] for call in actual], [True, False, False, True])
        self.assertEqual([int(call["output"], 16) for call in actual if call["call_succeeded"]],
                         [5, 0])


    @unittest.skipUnless(NATIVE_RUNNER.is_file(), "requires the emitted native runner")
    def test_seeded_decimal_product_replays_including_overflow(self) -> None:
        seed = "20261202:20"
        source = generated_source(seed)
        match = re.search(r"def (f\d+)\(a0: int128, a1: int128\) -> decimal:\n"
                          r"    return convert\(a0, decimal\) \* convert\(a1, decimal\)", source)
        self.assertIsNotNone(match)
        bound = 2**127 - 1
        calls = [{"function": match[1], "args": args}
                 for args in ([-7, 3], [0, -bound], [bound, bound])]
        actual = self.replay_calls(source, seed, calls)
        self.assertEqual([call["call_succeeded"] for call in actual], [True, True, False])
        self.assertEqual(int(actual[0]["output"], 16) - 2**256, -21 * 10**10)

if __name__ == "__main__":
    unittest.main()
