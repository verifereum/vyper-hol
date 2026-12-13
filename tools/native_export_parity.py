#!/usr/bin/env python3
"""Check compile_vyper's bytecode on every contract of the Vyper test exports.

The upstream test exports (tools/vyper_test_exports.py) are made with stock
VYPER_PIN, and their recorded bytes carry metadata, constructor arguments and
immutables. So the bytes compared here are not the exported ones: each
distinct contract deployed at the oracle's profile (Venom, -O none, prague)
is compiled again, in this interpreter, by the patched pinned Vyper that
bytecode/python-o1-bytecode-fixtures installs, as
python_o1_bytecode_oracle.py --frontend writes a witness: annotated AST and
layout as <id>.json, deploy and runtime bytes without metadata as <id>.hex
(and the main source as <id>.vy).  A deployment of several source files
(user modules, interfaces) is compiled from its main file with the other
files the export recorded.  Deployments at other settings are counted, not
compared.

bytecode/native/bytecode_parity_json.exe (tools/build_native_json_parity.py)
then compiles each JSON natively, and each contract gets a verdict:

  match        the bytes are equal
  mismatch     they differ, or compile_vyper failed, on a program in
               supported_program or on a unit of several modules (an
               imported user, stdlib or interface module), which the
               module-list top theorems cover; fails the check unless
               listed in bytecode/native/export-known-mismatches.txt
  known        a listed mismatch with its listed outcome: `bytes` (the bytes
               differ) or a failure (`none`: compile_vyper returned NONE;
               `stuck`; `exception`)
  seed         a mismatch, but Vyper produces HOL's bytes under another
               PYTHONHASHSEED (the compile runs with seed 0)
  outside      the program is a single module outside supported_program
               (with --selector sparse, also a unit of several modules);
               the detail gives the runner's result, which doesn't fail
               the check
  rejected     the HOL frontend rejected the program
  vyper-error  the patched pin doesn't compile the source at this profile
  linear       with --selector sparse, the pin kept its linear selector (3 or
               fewer external functions); not compared
  error        the runner gave no supported_program verdict, the patched
               pin doesn't compile a deployment of several source files,
               or the known list is stale (a listed contract no longer
               mismatches, has another outcome, or is gone); fails the check

Each line also gives, without changing the verdict, the program's
supported_program verdict (sp=T|F, sp=unit modules=N for a unit of N
modules, - if not reached), and how the deploy and
runtime bytes of three compilations compare pairwise (same, deploy, runtime,
both, or n/a without one of them): the patched pin's, HOL's, and, given
--stock-python (the Python of the pinned Vyper without the patches, from
python-o1-bytecode-fixtures --install DIR --stock), the stock pin's of the
same source at the same settings.  The stock pin lacks the #5248 backport,
so its memory allocation order, and with it the bytes of a few contracts,
can change between processes even at a fixed hash seed.  If the stock
compile fails, its comparisons are n/a; it fails nothing.  With --checker, it also gives
check_contract's verdict in runtime and deploy mode by the kernel evaluator
(bytecode/native/check_programs.sml; chk=accept, reject, undecided when the
evaluator left the result open, frontend when the JSON was not translated,
error, or - when not compiled), which takes about half a second a contract.
The report starts with the totals of each, and with --checker a table of
check_contract's verdicts against the parity verdicts.

With --selector sparse, both sides compile with the selector the pinned Vyper
emits at O2 for contracts with more than 3 external functions, the sparse
(jump-table) one, and everything else as before: the pin's Venom codegen is
made to skip its lowering-only selector choice (no patch: the codegen module's
own binding of _opt_lowering_only_ir is replaced for each compile, still at
-O none), and the runner compiles with compile_vyper_dispatch_for_testing
Sparse.  The known list is not read, since it lists the linear selector's
mismatches; compare with the ordinary run's report.  A unit of several modules
is reported outside: HOL has no sparse entry for one.

With --decoder-swapped it checks instead that the decode-guards rows of the
known list differ only through the bounded decode: it compiles just those
contracts, runs them on bytecode_parity_json_pindecode.exe (the compiler
with only the decoder swapped for a test copy in the pinned compiler's order,
tools/build_native_json_parity.py --pin-decode), and fails unless each one's
bytes equal the patched pin's; it lists any other with the runner's detail.

Run it with the patched pin's Python and PYTHONHASHSEED=0 (not with -I,
which ignores PYTHONHASHSEED; -P -s isolate the imports instead):

  PYTHONHASHSEED=0 VENV/bin/python -P -s tools/native_export_parity.py \\
      tests/vyper-test-exports WORKDIR [--report FILE] [--stock-python STOCK/bin/python]
"""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from contextlib import contextmanager, nullcontext
from dataclasses import asdict, dataclass, field
from functools import partial
import hashlib
import json
import os
from pathlib import Path, PurePath
import re
import subprocess
import sys
from typing import TYPE_CHECKING, Iterator
import warnings

if TYPE_CHECKING:
    from vyper.compiler.input_bundle import InputBundle
    from vyper.compiler.settings import OptimizationLevel

ROOT = Path(__file__).resolve().parents[1]
RUNNER = ROOT / "bytecode/native/bytecode_parity_json.exe"
SWAPPED_RUNNER = ROOT / "bytecode/native/bytecode_parity_json_pindecode.exe"
CHECKER = ROOT / "bytecode/native/check_programs.sml"
KNOWN = ROOT / "bytecode/native/export-known-mismatches.txt"
# The resolved compiler settings of a deployment at the oracle's profile.
ORACLE_SETTINGS = {"debug": False, "enable_decimals": True, "evm_version": "prague",
                   "experimental_codegen": True, "optimize": "none"}
OTHER_SEEDS = range(1, 8)
FAILING = ("mismatch", "error")
ORDER = FAILING + ("known", "seed", "vyper-error", "linear", "rejected", "outside", "match")
# The three byte comparisons, each of deploy and runtime code, and their results.
PAIRS = (("stock", "patched"), ("patched", "HOL"), ("stock", "HOL"))
SAMENESS = ("same", "deploy", "runtime", "both", "n/a")
# check_contract's verdicts: undecided when the evaluator left the result open,
# frontend when the JSON was not translated, error for any other failure.
CHECKS = ("accept", "reject", "undecided", "frontend", "error")


@dataclass
class Contract:
    id: str
    test: str
    source: str  # the main file's
    # The deployment's other source files, by path relative to its search path.
    imports: dict[str, str] = field(default_factory=dict)


@dataclass
class Known:
    outcome: str
    reason: str


@dataclass
class Verdict:
    contract: Contract
    verdict: str
    detail: str
    gate: str = "-"  # supported_program: T, F, unit (several modules), or - when the runner didn't say
    checker: str = "-"  # check_contract's verdict (CHECKS), or - when not run
    bytes: dict[str, str] = field(default_factory=dict)  # "stock/patched": same, ...
    modules: int = 0  # the module count of a unit, else 0


def deployed_contract(trace: dict, test: str) -> Contract:
    """A deployment's contract: its main source and the other source files.
    The main file's name is generated from the test run's order, so the id
    hashes only the sources; a single source's id is the hash of its text."""
    source = trace["source_code"]
    sources = trace["solc_json"]["sources"]
    if len(sources) == 1:
        return Contract(hashlib.sha256(source.encode()).hexdigest()[:16], test, source)
    settings = trace["solc_json"]["settings"]
    (search,), (main,) = settings["search_paths"], settings["outputSelection"]
    prefix = "" if search == "." else search + "/"
    if not main.startswith(prefix) or "/" in main.removeprefix(prefix):
        raise SystemExit(f"{test}: main file {main} is not in search path {search}")
    imports = {}
    for path, item in sources.items():
        if path != main:
            if not path.startswith(prefix):
                raise SystemExit(f"{test}: source {path} is not in search path {search}")
            imports[path.removeprefix(prefix)] = item["content"]
    key = json.dumps([source, sorted(imports.items())])
    return Contract(hashlib.sha256(key.encode()).hexdigest()[:16], test, source, imports)


def collect(exports: Path) -> tuple[list[Contract], Counter]:
    """The distinct contracts deployed at the oracle profile, and counts of
    the deployments left out, by reason."""
    contracts: dict[str, Contract] = {}
    skipped: Counter = Counter()
    for path in sorted(exports.rglob("*.json")):
        for item, export in json.loads(path.read_text()).items():
            for trace in export["traces"]:
                if trace["trace_type"] != "deployment":
                    continue
                if trace["deployment_type"] not in ("source", "blueprint"):
                    skipped[f"{trace['deployment_type']} deployments"] += 1
                elif trace["compiler_settings"] != ORACLE_SETTINGS:
                    skipped["deployments at other compiler settings"] += 1
                else:
                    test = f"{path.relative_to(exports).with_suffix('')}::{item}"
                    contract = deployed_contract(trace, test)
                    contracts.setdefault(contract.id, contract)
    return list(contracts.values()), skipped


class KeptLinearSelector(Exception):
    """The pin chose its linear selector although sparse_selector() was on."""


@contextmanager
def sparse_selector() -> Iterator[None]:
    """Within it, the pinned Vyper's Venom codegen chooses its selector as at
    O2: the sparse jump table for more than 3 external functions.  At the pin
    vyper/codegen_venom/module.py imports _opt_lowering_only_ir by name and
    reads it only for that choice, so replacing its binding there moves
    nothing else.  Raises KeptLinearSelector if the pin still chose the
    linear selector."""
    from vyper.codegen_venom import module

    lowering_only, generate = module._opt_lowering_only_ir, module._generate_selector_section_sparse
    generated = []

    def generate_sparse(*args):
        generated.append(True)
        return generate(*args)

    module._opt_lowering_only_ir = lambda: False
    module._generate_selector_section_sparse = generate_sparse
    try:
        yield
    finally:
        module._opt_lowering_only_ir = lowering_only
        module._generate_selector_section_sparse = generate
    if not generated:
        raise KeptLinearSelector


def compile_witness(source: str, path: Path, input_bundle: InputBundle | None = None, *,
                    sparse: bool = False, asm_opt: bool = False,
                    optimization: OptimizationLevel | None = None) -> tuple[dict, str, str]:
    """The frontend JSON (annotated AST and layout), deploy and runtime hex
    of source, by the Vyper in this interpreter at the oracle's profile;
    imports resolve in input_bundle (Vyper's default when None); with
    sparse, under sparse_selector(). With asm_opt, use the O1 finalizer.
    An explicit optimization level overrides the oracle's default profile."""
    import vyper
    from vyper.compiler.settings import OptimizationLevel, Settings
    from vyper.semantics.analysis import imports
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    try:
        from vyper_annotated_ast import install_annotated_ast_export
    finally:
        sys.path.pop(0)

    install_annotated_ast_export()

    # Vyper keeps one parsed AST per stdlib module (math.vy, the ercs) for the
    # whole process, and type checking annotates it in place, so without this
    # an imported module's JSON would carry annotations from whichever
    # contracts this process compiled before.  Clearing it gives every
    # contract the JSON a compile on its own gives.
    imports._builtins_cache.clear()
    level = optimization if optimization is not None else (
        OptimizationLevel.O1 if asm_opt else OptimizationLevel.NONE)
    settings = Settings(optimize=level, evm_version="prague",
                        experimental_codegen=True, enable_decimals=True)
    with sparse_selector() if sparse else nullcontext():
        result = vyper.compile_code(
            source, contract_path=path, input_bundle=input_bundle,
            output_formats=("bytecode", "bytecode_runtime", "annotated_ast_dict", "layout"),
            settings=settings, no_bytecode_metadata=True)
    return (result["annotated_ast_dict"] | result["layout"],
            result["bytecode"].removeprefix("0x"), result["bytecode_runtime"].removeprefix("0x"))


def witness_text(frontend: dict, deploy: str, runtime: str) -> tuple[str, str]:
    """The <id>.json and <id>.hex text of a compile_witness result."""
    return (json.dumps(frontend, separators=(",", ":"), sort_keys=True) + "\n",
            f"deploy={deploy}\nruntime={runtime}\n")


def compile_contract(contract: Contract, *, sparse: bool = False,
                     optimization: OptimizationLevel | None = None) -> tuple[str, str]:
    """The witness JSON and .hex text of a contract, its main file compiled
    as <id>.vy, as python_o1_bytecode_oracle.py --frontend writes them; with
    sparse, under sparse_selector()."""
    bundle = None
    if contract.imports:
        from vyper.compiler.input_bundle import JSONInputBundle

        bundle = JSONInputBundle({PurePath(p): {"content": text}
                                  for p, text in contract.imports.items()}, [PurePath(".")])
    return witness_text(*compile_witness(contract.source, Path(contract.id + ".vy"), bundle,
                                         sparse=sparse, optimization=optimization))


def write_fixture(contract: Contract, work: Path, *, sparse: bool = False) -> str | None:
    """Write <id>.vy, <id>.json and <id>.hex; the Vyper error if it doesn't
    compile, or LINEAR if sparse and the pin kept its linear selector."""
    for suffix in (".json", ".hex"):  # an earlier run's, which this one may not replace
        (work / (contract.id + suffix)).unlink(missing_ok=True)
    from vyper.exceptions import VyperException

    (work / (contract.id + ".vy")).write_text(contract.source)
    try:
        with warnings.catch_warnings():  # deprecations in the upstream tests
            warnings.simplefilter("ignore")
            frontend, code = compile_contract(contract, sparse=sparse)
    except KeptLinearSelector:
        return LINEAR
    except VyperException as e:
        return f"{type(e).__name__}: {str(e).splitlines()[0][:200]}"
    (work / (contract.id + ".json")).write_text(frontend)
    (work / (contract.id + ".hex")).write_text(code)
    return None


LINEAR = "the pin kept its linear selector"


def code(path: Path) -> dict[str, str] | None:
    """The deploy and runtime hex of a .hex file, or None if there is none."""
    if not path.exists():
        return None
    return dict(line.split("=", 1) for line in path.read_text().split())


def sameness(a: dict[str, str] | None, b: dict[str, str] | None) -> str:
    """Which of deploy and runtime code differ between two compilations."""
    if a is None or b is None:
        return "n/a"
    deploy, runtime = a["deploy"] != b["deploy"], a["runtime"] != b["runtime"]
    return "both" if deploy and runtime else "deploy" if deploy else "runtime" if runtime else "same"


def seed_dependent(contract: Contract, native: Path, *, sparse: bool = False) -> bool:
    """Whether Vyper produces the native bytes under another hash seed."""
    script = ("import json, sys; sys.path.insert(0, sys.argv[1]);"
              "import native_export_parity as n;"
              "print(n.compile_contract(n.Contract(**json.load(sys.stdin)),"
              " sparse=sys.argv[2] == 'sparse')[1], end='')")
    for seed in OTHER_SEEDS:
        code = subprocess.run(
            [sys.executable, "-P", "-s", "-c", script, str(ROOT / "tools"),
             "sparse" if sparse else "linear"],
            input=json.dumps(asdict(contract)), capture_output=True, text=True, check=True,
            env={**os.environ, "PYTHONHASHSEED": str(seed)})
        if code.stdout == native.read_text():
            return True
    return False


def known_mismatches() -> dict[str, Known]:
    """{contract id: its listed outcome and reason} from export-known-mismatches.txt."""
    known = {}
    for line in KNOWN.read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            key, outcome, reason = line.split()[:3]
            known[key] = Known(outcome, reason)
    return known


def outcome(detail: str) -> str:
    """The kind of a mismatch's runner detail: bytes, none, stuck or exception."""
    if re.match(r"(deploy|runtime) differs", detail):
        return "bytes"
    if detail == "compiler returned NONE":
        return "none"
    return "stuck" if detail.startswith("stuck: ") else "exception"


def classify(line: str) -> tuple[str, str, str]:
    """(id, verdict, detail) of a runner line, before the known list.  A unit
    of several modules is inside the gate, as sp=T is."""
    tag, rest = line.split(" ", 1)
    head, _, detail = rest.partition(": ")
    fields = head.split()
    supported = fields[2] if len(fields) > 2 else ""
    if tag == "REJECT":
        return fields[0], "rejected", detail
    if modules(line):
        supported = "sp=T"
    elif supported == "sp=F":
        return fields[0], "outside", detail or "bytes equal"
    if tag == "PASS":
        return fields[0], "match", ""
    if supported == "sp=T":
        return fields[0], "mismatch", detail
    return fields[0], "error", detail


def modules(line: str) -> int:
    """The module count of a unit of several modules, which the runner prints
    as sp=F modules=N, or 0 for any other runner line."""
    fields = line.split(" ", 1)[1].partition(": ")[0].split()
    return next((int(f.removeprefix("modules=")) for f in fields if f.startswith("modules=")), 0)


def gate(line: str) -> str:
    """A runner line's supported_program verdict: T, F, unit (a unit of
    several modules), or -."""
    if modules(line):
        return "unit"
    fields = line.split(" ", 1)[1].partition(": ")[0].split()
    return next((f.removeprefix("sp=") for f in fields if f.startswith("sp=")), "-")


def check_kind(reason: str) -> str:
    """The kind of a check_programs.sml rejection reason (CHECKS)."""
    if reason.startswith("frontend: "):
        return "frontend"
    if "check_contract returned NONE" in reason:
        return "reject"
    return "undecided" if "check_contract returned " in reason else "error"


def check_contracts(work: Path, ids: list[str]) -> dict[str, str]:
    """check_contract's verdict on each <id>.json in work, in runtime and
    deploy mode, by the kernel evaluator (check_programs.sml)."""
    listing = work / "check-list.txt"
    listing.write_text("".join(f"{(work / i).resolve()}.json\n" for i in ids))
    result = subprocess.run(["holbuild", "run", str(CHECKER)], cwd=ROOT, capture_output=True,
                            stdin=subprocess.DEVNULL, text=True,
                            env={**os.environ, "CHECK_LIST": str(listing.resolve())})
    verdicts = {}
    for line in result.stdout.splitlines():
        tag, _, rest = line.partition(" ")
        if tag in ("CHECKED", "CHECKER-REJECT"):
            path, _, reason = rest.partition(": ")
            verdicts[Path(path).stem] = "accept" if tag == "CHECKED" else check_kind(reason)
    if result.returncode != 0 or len(verdicts) != len(ids):
        raise SystemExit(f"checker gave {len(verdicts)} verdicts for {len(ids)} contracts "
                         f"(exit {result.returncode}):\n{result.stderr[-2000:]}")
    return verdicts


def compile_all(exports: Path, work: Path, jobs: int, ids: set[str] | None = None, *,
                sparse: bool = False) -> tuple[list[Contract], list[str | None], Counter]:
    """The exported contracts (those in ids, if given), compiled into work by
    this Python's Vyper: each one's Vyper error (or LINEAR) or None, and the
    deployments left out."""
    contracts, skipped = collect(exports)
    if ids is not None:
        contracts = [c for c in contracts if c.id in ids]
    work.mkdir(parents=True, exist_ok=True)
    with ProcessPoolExecutor(jobs) as pool:
        errors = list(pool.map(partial(write_fixture, sparse=sparse),
                               contracts, [work] * len(contracts)))
    return contracts, errors, skipped


def check(exports: Path, work: Path, jobs: int, stock: Path | None,
          checker: bool, *, sparse: bool = False) -> tuple[list[Verdict], Counter]:
    """Each exported contract's verdict, and the deployments left out.  stock
    holds the stock pin's compilations, if any; with checker, check_contract's
    verdict too; with sparse, under the sparse selector."""
    contracts, errors, skipped = compile_all(exports, work, jobs, sparse=sparse)
    # A deployment of several files that the pin can't compile again means
    # the replay of its imports broke, which would hide it from the gate.
    verdicts = [Verdict(c, "linear" if e == LINEAR else "error" if c.imports else "vyper-error",
                        "" if e == LINEAR else e)
                for c, e in zip(contracts, errors) if e]
    compiled = {c.id: c for c, e in zip(contracts, errors) if not e}
    native = work / "native"
    native.mkdir(exist_ok=True)
    for c in contracts:
        (native / (c.id + ".hex")).unlink(missing_ok=True)
    env = {**os.environ, "NATIVE_PARITY_DUMP": str(native)}
    env.pop("NATIVE_PARITY_SELECTOR", None)
    if sparse:
        env["NATIVE_PARITY_SELECTOR"] = "sparse"
    lines = []
    # With no names the runner checks every pair in work, stale ones included.
    if compiled:
        runner = subprocess.run([str(RUNNER), str(work), *sorted(compiled)],
                                capture_output=True, text=True, env=env)
        lines = [l for l in runner.stdout.splitlines()
                 if l.startswith(("PASS ", "FAIL ", "REJECT "))]
        if len(lines) != len(compiled):
            raise SystemExit(f"runner gave {len(lines)} verdicts for {len(compiled)} contracts "
                             f"(exit {runner.returncode}):\n{runner.stderr[-2000:]}")
    known = {} if sparse else known_mismatches()
    for line in lines:
        key, verdict, detail = classify(line)
        if sparse and modules(line) and verdict != "rejected":
            verdict, detail = "outside", "no sparse selector for a unit of several modules"
        contract = compiled[key]
        dump = native / (key + ".hex")
        listed = known.get(key)
        if verdict == "mismatch" and listed and outcome(detail) == listed.outcome:
            verdict, detail = "known", f"{listed.reason}: {detail}"
        elif verdict == "mismatch" and listed:
            verdict, detail = "error", (f"listed as {listed.outcome} ({listed.reason}) but "
                                        f"{outcome(detail)}: {detail}")
        elif verdict == "mismatch" and dump.exists() and seed_dependent(contract, dump,
                                                                         sparse=sparse):
            verdict = "seed"
        elif listed:
            verdict, detail = "error", f"listed ({listed.reason}) but {verdict}; remove it from the list"
        verdicts.append(Verdict(contract, verdict, detail, gate(line), modules=modules(line)))
    checks = check_contracts(work, sorted(compiled)) if checker else {}
    for v in verdicts:
        v.checker = checks.get(v.contract.id, "-")
        codes = {"stock": code(stock / (v.contract.id + ".hex")) if stock else None,
                 "patched": code(work / (v.contract.id + ".hex")),
                 "HOL": code(native / (v.contract.id + ".hex"))}
        v.bytes = {f"{a}/{b}": sameness(codes[a], codes[b]) for a, b in PAIRS}
    for key in sorted(known.keys() - compiled.keys()):
        verdicts.append(Verdict(Contract(key, "-", ""), "error",
                                "listed but not exported; remove it from the list"))
    return verdicts, skipped


def check_swapped(exports: Path, work: Path, jobs: int) -> tuple[str, bool]:
    """The report of the decode-guards rows on the swapped-decoder runner, and
    whether each one's bytes equal the patched pin's."""
    ids = {k for k, v in known_mismatches().items() if v.reason == "decode-guards"}
    if not ids:
        return "decoder swapped: the known list has no decode-guards rows to check\n", False
    contracts, errors, _ = compile_all(exports, work, jobs, ids)
    others = [f"not compiled  {c.id} {c.test}: {e}" for c, e in zip(contracts, errors) if e]
    others += [f"not exported  {k}" for k in sorted(ids - {c.id for c in contracts})]
    compiled = {c.id: c for c, e in zip(contracts, errors) if not e}
    # The known list is for the linear selector, which the pin side used; a
    # dump directory would overwrite the standing run's dumps.
    env = {k: v for k, v in os.environ.items()
           if k not in ("NATIVE_PARITY_SELECTOR", "NATIVE_PARITY_DUMP")}
    lines = []
    runner_ok = True
    # With no names the runner checks every pair in work, stale ones included.
    if compiled:
        runner = subprocess.run([str(SWAPPED_RUNNER), str(work), *sorted(compiled)],
                                capture_output=True, text=True, env=env)
        lines = [l for l in runner.stdout.splitlines() if l.startswith(("PASS ", "FAIL ", "REJECT "))]
        if sorted(l.split(" ", 2)[1] for l in lines) != sorted(compiled):
            raise SystemExit(f"swapped runner did not give one verdict for each of {len(compiled)} contracts "
                             f"(exit {runner.returncode}):\n{runner.stdout[-2000:]}{runner.stderr[-2000:]}")
        runner_ok = runner.returncode == 0
        if not runner_ok:
            others.append(f"runner exited {runner.returncode}")
    exact = 0
    for line in lines:
        tag, rest = line.split(" ", 1)
        key, detail = rest.split(" ", 1)[0], rest.partition(": ")[2]
        if tag == "PASS":
            exact += 1
        else:
            others.append(f"differs       {key} {compiled[key].test}: {detail}")
    text = (f"decoder swapped: {exact} of {len(ids)} decode-guards rows equal the "
            f"patched pin's bytes\n" + "".join(l + "\n" for l in others))
    return text, exact == len(ids) and runner_ok


def cross_table(verdicts: list[Verdict]) -> list[str]:
    """Contracts by check_contract's verdict (rows) and the parity verdict
    (columns), as text."""
    cols = [k for k in ORDER if any(v.verdict == k for v in verdicts)]
    cells = Counter((v.checker, v.verdict) for v in verdicts)
    rows = [c for c in CHECKS + ("-",) if any(v.checker == c for v in verdicts)]
    width = max(len(c) for c in cols + ["not checked"]) + 1
    lines = ["check_contract (rows) by parity verdict (columns; match and known are "
             "in supported_program or units of several modules, outside is not; "
             "with --selector sparse, units are outside):",
             " " * width + "".join(f"{c:>{width}}" for c in cols)]
    for r in rows:
        name = "not checked" if r == "-" else r
        lines.append(f"{name:<{width}}" + "".join(f"{cells[r, c]:>{width}}" for c in cols))
    return lines


def report(verdicts: list[Verdict], skipped: Counter) -> str:
    """The per-contract report: counts, then one line per contract."""
    counts = Counter(v.verdict for v in verdicts)
    lines = [f"{len(verdicts)} contracts: "
             + ", ".join(f"{counts[k]} {k}" for k in ORDER if counts[k])]
    lines += [f"not compared: {n} {reason}" for reason, n in skipped.most_common()]
    several = [v for v in verdicts if v.contract.imports]
    lines.append(f"deployments of several source files: {len(several)}, "
                 f"{sum(v.verdict == 'rejected' for v in several)} rejected by the HOL frontend")
    gates = Counter(v.gate for v in verdicts)
    lines.append("supported_program: " + ", ".join(
        f"{gates[g]} {name}" for g, name in
        (("T", "sp=T"), ("F", "sp=F"), ("unit", "units of several modules"), ("-", "not reached"))))
    checked = any(v.checker != "-" for v in verdicts)
    if checked:
        checks = Counter(v.checker for v in verdicts)
        lines.append("check_contract: " + ", ".join(
            f"{checks[c]} {c}" for c in CHECKS) + f", {checks['-']} not checked")
        lines += cross_table(verdicts)
    for a, b in PAIRS:
        pair = f"{a}/{b}"
        same = Counter(v.bytes.get(pair, "n/a") for v in verdicts)
        lines.append(f"{a} vs {b} bytes: " + ", ".join(f"{same[k]} {k}" for k in SAMENESS))
    for v in sorted(verdicts, key=lambda v: (ORDER.index(v.verdict), v.contract.test)):
        extras = " ".join([f"sp={v.gate}"] + ([f"modules={v.modules}"] if v.modules else [])
                          + ([f"chk={v.checker}"] if checked else [])
                          + [f"{p}={s}" for p, s in v.bytes.items()])
        lines.append(f"{v.verdict:<11} {v.contract.id} {extras} {v.contract.test}"
                     + (f": {v.detail}" if v.detail else ""))
    return "\n".join(lines) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("exports", type=Path, help="the test exports directory")
    parser.add_argument("work", type=Path, help="directory for the generated witnesses")
    parser.add_argument("--report", type=Path, help="also write the report here")
    parser.add_argument("--jobs", type=int, default=os.cpu_count())
    parser.add_argument("--stock-python", type=Path,
                        help="the Python of the pinned Vyper without the patches, to compare its bytes too")
    parser.add_argument("--checker", action="store_true",
                        help="also run check_contract on each contract, by the kernel evaluator")
    parser.add_argument("--report-only", action="store_true",
                        help="exit 0 whatever the verdicts, once the report is written")
    parser.add_argument("--selector", choices=("linear", "sparse"), default="linear",
                        help="the selector both sides compile with (sparse: the pin's O2 jump table)")
    parser.add_argument("--decoder-swapped", action="store_true",
                        help="check that the decode-guards rows match on the swapped-decoder runner")
    parser.add_argument("--compile-only", action="store_true",
                        help="only compile the contracts into WORK (how --stock-python is run)")
    args = parser.parse_args()
    if args.decoder_swapped and (args.compile_only or args.selector == "sparse"):
        # The swapped check runs its own compile, of known-list rows, which are
        # linear-selector.
        parser.error("--decoder-swapped excludes --compile-only and --selector sparse")
    if os.environ.get("PYTHONHASHSEED") != "0" or sys.flags.hash_randomization:
        raise SystemExit("run with PYTHONHASHSEED=0, and without -I or -E, which ignore it: "
                         "Vyper's bytes depend on it")
    import vyper
    pin = (ROOT / "VYPER_PIN").read_text().strip()
    if len(vyper.__commit__) < 8 or not pin.startswith(vyper.__commit__):
        raise SystemExit(f"this Python's Vyper is commit {vyper.__commit__}, not VYPER_PIN {pin}")
    sparse = args.selector == "sparse"
    if args.compile_only:
        contracts, errors, _ = compile_all(args.exports, args.work, args.jobs, sparse=sparse)
        print(f"compiled {sum(e is None for e in errors)} of {len(contracts)} contracts")
        return
    if args.decoder_swapped:
        if not SWAPPED_RUNNER.exists():
            raise SystemExit(f"missing {SWAPPED_RUNNER}; run tools/build_native_json_parity.py --pin-decode")
        text, ok = check_swapped(args.exports, args.work, args.jobs)
        print(text, end="")
        if args.report:
            args.report.write_text(text)
        if not ok:
            raise SystemExit(1)
        return
    if not RUNNER.exists():
        raise SystemExit(f"missing {RUNNER}; run tools/build_native_json_parity.py")
    stock = None
    if args.stock_python:
        stock = args.work / "stock"
        try:
            failure = subprocess.run([str(args.stock_python), "-P", "-s",
                                      str(Path(__file__).resolve()), str(args.exports), str(stock),
                                      "--compile-only", "--jobs", str(args.jobs),
                                      "--selector", args.selector]).returncode
        except OSError as e:
            failure = e
        if failure:  # the stock comparisons are reported, never a failure
            print(f"the stock pin's compile failed ({failure}); its comparisons are n/a",
                  file=sys.stderr)
            stock = None
    verdicts, skipped = check(args.exports, args.work, args.jobs, stock, args.checker,
                              sparse=sparse)
    text = report(verdicts, skipped)
    print(text, end="")
    if args.report:
        args.report.write_text(text)
    if not args.report_only and any(v.verdict in FAILING for v in verdicts):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
