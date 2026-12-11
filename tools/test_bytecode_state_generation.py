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

from bytecode_program import DARRAY, SARRAY, Internal, Program, Write, generated_deployment, generated_source, plan_calls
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


class FamilyRotationTests(unittest.TestCase):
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


class RandomProgramShapeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.seeds = [f"20261202:{index}" for index in range(5000)]
        programs = [Program(random.Random(seed)) for seed in cls.seeds]
        cls.programs = programs
        cls.sources = [program.generate() for program in programs]
        cls.interactions = [cls.find_interactions(source) for source in cls.sources]

    def assert_pattern(self, pattern):
        self.assertTrue(any(re.search(pattern, source, re.MULTILINE) for source in self.sources),
                        pattern)

    @staticmethod
    def internal_bodies(source: str) -> list[str]:
        python_source = re.sub(r"(?m)^(\s*for\s+[a-z]\d+):\s*uint256(\s+in\s+)",
                               r"\1\2", source)
        return [ast.unparse(node) for node in ast.parse(python_source).body
                if type(node) is ast.FunctionDef
                and any(type(decorator) is ast.Name and decorator.id == "internal"
                        for decorator in node.decorator_list)]

    @staticmethod
    def writers(source):
        result = {}
        lines = source.splitlines()
        for index, line in enumerate(lines):
            function = re.search(r"def (g\d+)\(", line)
            if function is None:
                continue
            statement = next(line.strip() for line in lines[index + 1:] if line.strip())
            if ".append(" in statement:
                target = statement.split(".append(", 1)[0]
            else:
                target = statement.split(" = ", 1)[0]
                if not target.startswith("self.") or statement == f"{target} = {target}":
                    continue
            result[function[1]] = target
        return result

    @staticmethod
    def transitive_writes(source):
        writes, calls = {}, {}
        current = None
        for line in source.splitlines():
            function = re.match(r"def (g\d+)\(", line)
            if function:
                current = function[1]
                writes[current], calls[current] = set(), set()
                continue
            if current is None:
                continue
            if line and not line.startswith(" "):
                current = None
                continue
            calls[current].update(re.findall(r"self\.(g\d+)\(", line))
            assignment = re.match(
                r"\s*(?:v\d+,\s*)?self\.([ms]\d+)(?:\[.*\])?\s+"
                r"(?:=|\+=|-=|\*=|//=|%=|&=|\|=|\^=)", line)
            if assignment:
                writes[current].add(f"self.{assignment[1]}")
            for dynamic in re.finditer(r"self\.([ms]\d+)\.(?:append|pop)\(", line):
                writes[current].add(f"self.{dynamic[1]}")
        for _ in range(len(writes)):
            for name, callees in calls.items():
                for callee in callees:
                    writes[name] |= writes[callee]
        return writes

    @staticmethod
    def has_overlapping_read(source):
        writes = RandomProgramShapeTests.transitive_writes(source)
        python_source = re.sub(r"(?m)^(\s*for\s+[a-z]\d+):\s*uint256(\s+in\s+)",
                               r"\1\2", source)
        for node in ast.walk(ast.parse(python_source)):
            if type(node) is not ast.Subscript or type(node.ctx) is not ast.Load:
                continue
            base = node.value
            while type(base) is ast.Subscript:
                base = base.value
            if type(base) is not ast.Attribute or type(base.value) is not ast.Name \
                    or base.value.id != "self":
                continue
            name = f"self.{base.attr}"
            for effect in ast.walk(node.slice):
                callee = RandomProgramShapeTests.internal_call_name(effect)
                if callee is not None and name in writes[callee]:
                    return True
                if type(effect) is ast.Call and type(effect.func) is ast.Attribute \
                        and effect.func.attr == "pop" \
                        and ast.dump(effect.func.value) == ast.dump(base):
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
            if type(node) is not ast.FunctionDef or type(node.body[-1]) is not ast.Return \
                    or sum(type(statement) is ast.Return for statement in ast.walk(node)) != 1:
                continue
            value = node.body[-1].value
            if type(value) is ast.Name and re.fullmatch(r"a\d+", value.id):
                selectors[node.name] = int(value.id[1:])
        return selectors

    @staticmethod
    def find_interactions(source):
        reads = {name: ast.dump(ast.parse(target, mode="eval").body)
                 for name, target in RandomProgramShapeTests.writers(source).items()}
        found = set()
        python_source = re.sub(r"(?m)^(\s*for\s+[a-z]\d+):\s*uint256(\s+in\s+)",
                               r"\1\2", source)
        tree = ast.parse(python_source)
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
                    if target is not None and ast.dump(read) == target:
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

    def test_pop_append_and_snapshot_read(self):
        self.assert_pattern(r"self\.s\d+.*\.pop\(\).*[-+*/%&|^]")
        self.assert_pattern(r"self\.s\d+\[[^]]*\.pop\(\)")
        self.assert_pattern(r"self\.g\d+\([^)]*self\.s\d+[^)]*\.pop\(\)")
        self.assert_pattern(r"self\.s\d+\.append\(self\.g\d+\(")
        self.assert_pattern(r"self\.(s\d+)\[0\]\[self\.\1\.pop\(\)\[0\]\]")
        for source in self.sources:
            self.assertNotRegex(source, r"\ba\d+\.pop\(\)")
        self.assert_pattern(r"len\(a\d+\)|a\d+\[")
        overlap_reads = sum(self.has_overlapping_read(source) for source in self.sources)
        self.assertLessEqual(overlap_reads, len(self.sources) // 20)

    def test_exhausted_depth_storage_reads_use_leaf_indices(self):
        program = Program(random.Random(0))
        program.maps["m1"] = ("uint256", "uint256")
        program.internals = [Internal("g2", [], ["uint256"], Write("self.s1", "uint256"),
                                      frozenset({"self.s1"}))]
        for seed in range(100):
            program.rng.seed(seed)
            read = program.storage_read("uint256", {}, 0)
            self.assertTrue(read.startswith("self.m1["), read)
            self.assertNotIn("self.g2(", read)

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

    def test_array_literal_indices_are_in_bounds(self):
        for source in self.sources:
            arrays = {name: 2 if ty == SARRAY else 3
                      for name, ty in re.findall(r"(?m)^(s\d+): (uint256\[2\]|DynArray\[uint256, 3\])$",
                                                 source)}
            python_source = re.sub(r"(?m)^(\s*for\s+[a-z]\d+):\s*uint256(\s+in\s+)",
                                   r"\1\2", source)
            for node in ast.walk(ast.parse(python_source)):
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
        for source in self.sources:
            python_source = re.sub(r"(?m)^(\s*for\s+[a-z]\d+):\s*uint256(\s+in\s+)",
                                   r"\1\2", source)
            tree = ast.parse(python_source)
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

    def test_order_interactions_are_external_and_targets_do_not_overlap_their_base(self):
        for program, source in zip(self.programs, self.sources):
            aggregate_maps = {name for name, (_, value) in program.maps.items()
                              if value in (SARRAY, DARRAY)}
            write_bases = self.transitive_writes(source)
            for line in source.splitlines():
                target = re.match(
                    r"\s+self\.([ms]\d+)\[(.*)\] "
                    r"(?:=|\+=|-=|\*=|//=|%=|&=|\|=|\^=)", line)
                if target:
                    base, index = f"self.{target[1]}", target[2]
                    if target[1] in aggregate_maps:
                        self.assertNotRegex(index, r"self\.g\d+\(|\.pop\(\)")
                    for callee in re.findall(r"self\.(g\d+)\(", index):
                        self.assertNotIn(base, write_bases[callee], line)
                    self.assertNotIn(f"{base}.pop()", index)
                self.assertIsNone(re.match(r"\s*self\.(s\d+)\[[^]]*self\.\1\.pop\(\)", line))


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


if __name__ == "__main__":
    unittest.main()
