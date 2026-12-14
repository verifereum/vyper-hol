#!/usr/bin/env python3
"""Generate Vyper programs, capture py-evm state, and replay native HOL semantics.

The compiler checkout must be clean and match VYPER_PIN. This is independent of
bytecode parity: the reference is unmodified Vyper executing in pinned py-evm.
With --pin-patches the reference is instead VYPER_PIN with bytecode/patches
applied, staged from that checkout into the output directory; each case records
the staged tree, and --replay-case restages and requires the same tree.

Use --source FILE --calls PLAN for an explicit scenario, or --replay-case
CASE/case.json to rerun its saved source and calls with the recorded import
directory, compiler settings and Python hash seed. External imports must remain
unchanged; traces.json remains the canonical exact native replay input.
Public runs launch the compiler worker with PYTHONHASHSEED=0 and retain
python_hash_seed in case.json and reference provenance. Saved-case replay honors
that seed, defaulting to 0 for older artifacts without the metadata.

--mutate SEED_DIR... runs a coverage-guided campaign: every direct child folder
holding source.vy and calls.json is a seed, and mutants edit function bodies
only. Each candidate runs Venom/none on the profiled --runner and legacy/gas on
--plain-runner. Sequence 0 replays the parent's recorded calls and later
sequences plan random ABI calls. A candidate that passes both modes and reaches
a semantics branch site no corpus entry reached joins the corpus.
"""
from __future__ import annotations

import argparse
from collections import Counter
from collections.abc import Callable, Iterable, Iterator
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, closing
from dataclasses import asdict, dataclass, field
from functools import cache
import hashlib
import json
import os
from pathlib import Path
from queue import SimpleQueue
from random import Random
import re
import selectors
from shutil import copyfile, rmtree
import subprocess
import sys
import traceback
from typing import TYPE_CHECKING, TypeVar
import warnings

from bytecode_program import generated_deployment, generated_source, plan_calls
from bytecode_program_mutate import ContractSites, mutate
from hol_coverage import CoverageCorpus, ProfileIndex

if TYPE_CHECKING:
    from bytecode_state_oracle import ReferenceProgram

Item = TypeVar("Item")
Result = TypeVar("Result")

__all__ = [
    "PROFILED_RUNNER", "ROOT", "RUNNER", "Reference", "ReferenceClient", "main", "native_outcome",
    "replay", "run_program",
]

ROOT = Path(__file__).resolve().parents[1]
RUNNER = ROOT / "tests/.emit/run-test"
PROFILED_RUNNER = RUNNER.with_name("run-test-profiled")
# The runner's per-trace decoder prefixes AST, ABI and frontend refusals so.
DECODE_REFUSAL = re.compile(r"Fail: trace \d+: ")
# A runaway replay fails fast instead of exhausting the shared host's memory.
NATIVE_HEAP = ["@MLton", "max-heap", "4g", "--"]
# Branch counting costs about 3.5 times the replay CPU.
PROFILED_SLOWDOWN = 4
SMOKE_SOURCE = """event Changed:
    value: uint256

stored: uint256
scratch: transient(uint256)

@deploy
def __init__():
    self.stored = 3

@external
def update(x: uint256, fail: bool):
    self.stored = x
    self.scratch = x + 1
    log Changed(value=x)
    assert not fail
"""
SMOKE_CALLS = [
    {"function": "update", "args": [9, False]},
    {"function": "update", "args": [12, True]},
    {"function": "update", "args": [0, False]},
]


def write_json(path: Path, value, *, compact: bool = False) -> None:
    if compact:
        text = json.dumps(value, separators=(",", ":"))
    else:
        text = json.dumps(value, indent=2)
    path.write_text(text + "\n")


def load_scenario(path: Path) -> dict:
    scenario = json.loads(path.read_text())
    if not isinstance(scenario, dict) or not isinstance(scenario.get("calls"), list):
        raise ValueError("scenario must be an object containing a calls array")
    if not isinstance(scenario.get("constructor_args", []), list):
        raise ValueError("constructor_args must be an array")
    for call in scenario["calls"]:
        if (not isinstance(call, dict) or not isinstance(call.get("function"), str)
                or not isinstance(call.get("args", []), list)):
            raise ValueError("each call needs a function name and optional args array")
    return scenario


@dataclass(frozen=True)
class Reference:
    """A clean VYPER_PIN checkout, or with tree the staged pin plus bytecode/patches."""
    checkout: str
    tree: str | None = None

    @classmethod
    def stock(cls, config: dict) -> Reference:
        return cls(str(Path(config["vyper"]).resolve()))


def stage_patched(vyper: Path, stage: Path) -> Reference:
    from bytecode_state_oracle import working_tree

    subprocess.run(["sh", str(ROOT / "bytecode/python-o1-bytecode-fixtures"), "--stage", str(stage),
                    "--vyper-repo", str(vyper)], check=True, stdout=subprocess.DEVNULL)
    checkout = stage / "vyper-src"
    copyfile(vyper / "vyper/version.py", checkout / "vyper/version.py")
    return Reference(str(checkout), working_tree(checkout))


@dataclass(frozen=True)
class _CaptureRequest:
    program_dir: str
    sequences: int
    reference: Reference

    @classmethod
    def parse(cls, line: str) -> _CaptureRequest:
        fields = json.loads(line)
        return cls(fields["program_dir"], fields["sequences"], Reference(**fields["reference"]))

    def directory(self, index: int) -> Path:
        root = Path(self.program_dir)
        return root / f"sequence_{index:03d}" if index else root

    def config(self, program: dict, index: int) -> dict:
        if not index:
            return program
        planned = {"calls": None} if program.get("mixed_sequences", False) else {}
        return dict(program, name=f"{program['name']}_sequence_{index:03d}",
                    seed=f"{program['seed']}:calls:{index}", **planned)


class ReferenceWorker:
    def __init__(self) -> None:
        self.provenance: dict | None = None

    def serve(self) -> int:
        # Keep the acknowledgment pipe separate from Python and native output.
        with (os.fdopen(os.dup(1), "wb", buffering=0) as protocol,
              os.fdopen(os.dup(2), "wb") as idle):
            for line in sys.stdin:
                request = _CaptureRequest.parse(line)
                for status in self._capture_program(request, idle.fileno()):
                    if status == "passed":
                        protocol.write(b"0")
                    elif status == "compiler-rejected":
                        protocol.write(b"1")
                    else:
                        protocol.write(b"2")
                        return 2
        return 0

    def _capture_program(self, request: _CaptureRequest, idle: int) -> Iterator[str]:
        from bytecode_state_oracle import ReferenceProgram

        root = request.directory(0)
        config = json.loads((root / "case.json").read_text())

        @cache
        def program() -> ReferenceProgram:
            return ReferenceProgram(
                (root / "source.vy").read_text(), source_dir=Path(config["source_dir"]),
                constructor_args=config.get("constructor_args", []),
                value=config.get("deployment_value", 0), optimize=config["optimize"],
                experimental_codegen=config["experimental_codegen"],
            )

        for index in range(request.sequences):
            directory = request.directory(index)
            sequence = request.config(config, index)
            if index:
                directory.mkdir()
            with ((directory / "reference.stdout").open("wb") as stdout,
                  (directory / "reference.stderr").open("wb") as stderr,
                  warnings.catch_warnings()):
                os.dup2(stdout.fileno(), 1)
                os.dup2(stderr.fileno(), 2)
                if index:
                    copyfile(root / "source.vy", directory / "source.vy")
                    write_json(directory / "case.json", sequence)
                status = self._capture(directory, sequence, config["seed"], program,
                                       request.reference)
            os.dup2(idle, 1)
            os.dup2(idle, 2)
            yield status
            if status != "passed":
                return

    def _capture(self, directory: Path, config: dict, program_seed: str,
                 program: Callable[[], ReferenceProgram], reference: Reference) -> str:
        from bytecode_state_oracle import CompilerRejected, verify_vyper

        response = {"status": "reference-error", "checkpoints": 0}
        run = None
        try:
            if self.provenance is None:
                self.provenance = verify_vyper(Path(reference.checkout), ROOT, tree=reference.tree)
                self.provenance["python_hash_seed"] = os.environ.get("PYTHONHASHSEED", "random")
            response["provenance"] = self.provenance
            run = program().deploy(config["name"])
            calls = config["calls"]
            if calls is None:
                functions = any(item["type"] == "function" for item in run.abi)
                calls = ([] if run.contract is None or not functions else
                         plan_calls(run.abi, program_seed, config["calls_per_case"],
                                    run.addresses, generated=config.get("generated", False),
                                    call_seed=config["seed"]))
            write_json(directory / "calls.json", {
                "constructor_args": config.get("constructor_args", []),
                "deployment_value": config.get("deployment_value", 0), "calls": calls,
            })
            # A failed deployment is an observed outcome, not a reference failure.
            # Keep any explicit plan as evidence, but compare only its constructor.
            if run.contract is not None:
                for call in calls:
                    run.call(call)
            response["status"] = "passed"
        except CompilerRejected as error:
            response.update(status="compiler-rejected", error=str(error))
        except Exception:
            response["error"] = traceback.format_exc()
        finally:
            if run is not None:
                write_json(directory / "traces.json", run.traces, compact=True)
                response["checkpoints"] = sum(
                    trace.get("trace_type") == "state_checkpoint" for trace in run.traces
                )
            write_json(directory / "reference.json", response)
        return response["status"]


class ReferenceClient:
    def __init__(self) -> None:
        self.process: subprocess.Popen | None = None
        self.key: tuple[Reference, str] | None = None

    def close(self) -> None:
        if self.process is not None:
            with self.process as process:
                process.kill()
            self.process = None
            self.key = None

    def capture(self, directory: Path, config: dict, timeout: float, *, sequences: int = 1,
                reference: Reference | None = None) -> Iterator[dict]:
        reference = reference or Reference.stock(config)
        key = (reference, str(config["python_hash_seed"]))
        if self.process is None or self.process.poll() is not None or self.key != key:
            self.close()
            self.process = subprocess.Popen(
                [sys.executable, "-u", str(Path(__file__).resolve()), "--_reference-worker"],
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                bufsize=0, env={**os.environ, "PYTHONHASHSEED": key[1]},
            )
            self.key = key
        process = self.process
        request = _CaptureRequest(str(directory.resolve()), sequences, reference)
        try:
            process.stdin.write((json.dumps(asdict(request)) + "\n").encode())
            with selectors.DefaultSelector() as selector:
                selector.register(process.stdout, selectors.EVENT_READ)
                for index in range(sequences):
                    if not selector.select(timeout):
                        raise subprocess.TimeoutExpired(process.args, timeout)
                    acknowledgment = process.stdout.read(1)
                    if acknowledgment not in (b"0", b"1", b"2"):
                        raise OSError("reference worker exited or returned an invalid acknowledgment")
                    response = json.loads((request.directory(index) / "reference.json").read_text())
                    if acknowledgment == b"2":
                        self.close()
                    yield response
                    if acknowledgment != b"0":
                        return
        except (OSError, ValueError, subprocess.TimeoutExpired):
            self.close()
            raise


def native_outcome(returncode: int, stdout: str, stderr: str, *, unsupported: bool = False) -> str:
    """Reject process/protocol failures rather than reporting semantic mismatches.

    With unsupported, a decoder refusal of the input program is "unsupported".
    """
    if unsupported and returncode == 1 and not stdout and DECODE_REFUSAL.match(stderr):
        return "unsupported"
    try:
        rows = [json.loads(line) for line in stdout.splitlines()]
        if len(rows) == 1 and isinstance(rows[0], dict) and rows[0].get("name") == "case":
            if (rows[0].get("status") == "passed" and returncode == 0
                    and "error" not in rows[0] and not stderr):
                return "passed"
            if (rows[0].get("status") == "failed" and returncode == 1
                    and isinstance(rows[0].get("error"), str) and not stderr):
                return "mismatch"
    except (ValueError, TypeError):
        pass
    return "native-error"


def captured_text(value) -> str:
    return value.decode(errors="replace") if isinstance(value, bytes) else value or ""


def replay(binary: Path, traces: Path, timeout: float, *, save_profile: bool = False,
           unsupported: bool = False) -> dict:
    try:
        profile = traces.parent / "mlmon.out" if save_profile else None
        if profile is not None:
            binary = binary.resolve()
            timeout *= PROFILED_SLOWDOWN
        with traces.open() as stream:
            if profile is not None:
                profile.unlink(missing_ok=True)
            result = subprocess.run([str(binary), *NATIVE_HEAP, "--live-storage"], stdin=stream,
                                    capture_output=True,
                                    cwd=profile.parent if profile is not None else None,
                                    text=True, timeout=timeout)
        status = native_outcome(result.returncode, result.stdout, result.stderr,
                                unsupported=unsupported)
        stderr = result.stderr
        if profile is not None and status in {"passed", "mismatch"} and not profile.is_file():
            status = "native-error"
            stderr = f"{binary} did not write {profile}. Build the runner with --profile."
        return {"status": status, "returncode": result.returncode,
                "stdout": result.stdout, "stderr": stderr}
    except subprocess.TimeoutExpired as error:
        return {"status": "native-timeout", "returncode": None,
                "stdout": captured_text(error.stdout), "stderr": captured_text(error.stderr)}
    except (OSError, UnicodeDecodeError) as error:
        return {"status": "native-error", "returncode": None, "stdout": "", "stderr": str(error)}


def _case_report(directory: Path, config: dict, args: argparse.Namespace, binary_digest: str,
                 response: dict, *, save_profile: bool, unsupported: bool) -> dict:
    report = {"schema_version": 1, "name": config["name"], "seed": config["seed"],
              "settings": {key: config[key] for key in ("optimize", "experimental_codegen")},
              "native_sha256": binary_digest, "status": "reference-error", "checkpoints": 0}
    report.update(response)
    if response["status"] == "passed":
        report["native"] = replay(args.runner, directory / "traces.json", args.timeout,
                                  save_profile=save_profile, unsupported=unsupported)
        report["status"] = report["native"]["status"]
    return report


@dataclass(frozen=True)
class SequenceResult:
    case: str
    status: str
    checkpoints: int


@dataclass(frozen=True)
class ProgramResult:
    program: str
    sequences: tuple[SequenceResult, ...]
    reference_failure: SequenceResult | None


def run_program(directory: Path, config: dict, args: argparse.Namespace, binary_digest: str, *,
                sequences: int = 1, client: ReferenceClient | None = None,
                reference: Reference | None = None, save_profiles: bool = False,
                unsupported: bool = False) -> ProgramResult:
    config = dict(config, python_hash_seed=config.get("python_hash_seed", "0"))
    write_json(directory / "case.json", config)
    reference = reference or Reference.stock(config)
    request = _CaptureRequest(str(directory), sequences, reference)
    responses: list[dict] = []
    own_client = client is None
    client = client or ReferenceClient()
    try:
        responses.extend(client.capture(directory, config, args.reference_timeout,
                                        sequences=sequences, reference=reference))
    except subprocess.TimeoutExpired:
        if not responses:
            (directory / "reference.stdout").touch(exist_ok=True)
            (directory / "reference.stderr").touch(exist_ok=True)
        responses.append(dict(status="reference-timeout", error="reference process exceeded timeout"))
    except (OSError, ValueError, KeyError) as error:
        responses.append(dict(status="reference-error", error=str(error)))
    finally:
        if own_client:
            client.close()
    outcomes = []
    for index, response in enumerate(responses):
        case_dir = request.directory(index)
        report = _case_report(case_dir, request.config(config, index), args, binary_digest,
                              response, save_profile=save_profiles, unsupported=unsupported)
        reference_failed = response["status"] != "passed"
        report_path = (directory / "reference-failure.json" if index and reference_failed
                       else case_dir / "report.json")
        write_json(report_path, report)
        case = case_dir.relative_to(directory.parent).as_posix()
        outcome = SequenceResult(case, report["status"], report["checkpoints"])
        if reference_failed:
            return ProgramResult(directory.name, tuple(outcomes), outcome)
        outcomes.append(outcome)
    return ProgramResult(directory.name, tuple(outcomes), None)


@dataclass(frozen=True)
class Campaign:
    count: int
    jobs: int
    run_program: Callable[[int, ReferenceClient], ProgramResult]

    def run(self, out: Path) -> int:
        counts = Counter()
        sequences = 0
        checkpoints = 0
        with closing(self._results()) as results:
            for result in results:
                if result.reference_failure is not None:
                    outcomes = (result.reference_failure,)
                else:
                    outcomes = result.sequences
                    sequences += len(outcomes)
                counts.update(outcome.status for outcome in outcomes)
                checkpoints += sum(outcome.checkpoints for outcome in outcomes)
                print(json.dumps(asdict(result)), flush=True)
        compared = counts["passed"] + counts["mismatch"]
        operational = set(counts) - {"passed", "mismatch", "compiler-rejected"}
        exitcode = 2 if operational or not compared else 1 if counts["mismatch"] else 0
        summary = {"schema_version": 1, "programs": self.count, "sequences": sequences,
                   "counts": dict(counts), "compared": compared,
                   "checkpoints": checkpoints, "exitcode": exitcode}
        write_json(out / "report.json", summary)
        print(json.dumps({"summary": summary, "out": str(out)}))
        return exitcode

    def _results(self) -> Iterator[ProgramResult]:
        with ExitStack() as stack:
            yield from ClientPool(stack, min(self.jobs, self.count)).map(
                self.run_program, range(self.count))


class ClientPool:
    """Threads that each hold one reference worker for the life of the stack."""

    def __init__(self, stack: ExitStack, jobs: int) -> None:
        self._clients: SimpleQueue[ReferenceClient] = SimpleQueue()
        for _ in range(jobs):
            client = ReferenceClient()
            stack.callback(client.close)
            self._clients.put(client)
        self._pool = ThreadPoolExecutor(max_workers=jobs)
        stack.callback(self._pool.shutdown, cancel_futures=True)

    def map(self, function: Callable[[Item, ReferenceClient], Result],
            items: Iterable[Item]) -> Iterator[Result]:
        def execute(item: Item) -> Result:
            client = self._clients.get_nowait()
            try:
                return function(item, client)
            finally:
                self._clients.put(client)

        return self._pool.map(execute, items)


@dataclass(frozen=True)
class Candidate:
    name: str
    origin: str
    source: str
    scenario: dict


@dataclass(frozen=True)
class CandidateResult:
    candidate: Candidate
    venom: ProgramResult
    legacy: ProgramResult | None
    reached: frozenset[int]
    unsupported: str | None

    @property
    def statuses(self) -> list[str]:
        return [status for result in (self.venom, self.legacy) if result is not None
                for status in _statuses(result)]

    @property
    def status(self) -> str:
        return next((status for status in self.statuses if status != "passed"), "passed")


def _statuses(result: ProgramResult) -> list[str]:
    failure = [result.reference_failure] if result.reference_failure is not None else []
    return [outcome.status for outcome in (*result.sequences, *failure)]


@dataclass(frozen=True)
class CorpusEntry:
    candidate: Candidate
    sites: ContractSites


@dataclass(frozen=True)
class CandidateRecord:
    candidate: str
    origin: str
    venom: ProgramResult
    legacy: ProgramResult | None
    new_sites: int
    kept: bool


@dataclass(frozen=True)
class KeptEntry:
    name: str
    origin: str
    new_sites: int


@dataclass
class _Tally:
    statuses: Counter[str] = field(default_factory=Counter)
    unsupported: Counter[str] = field(default_factory=Counter)
    corpus: list[KeptEntry] = field(default_factory=list)


@dataclass(frozen=True)
class MutationReport:
    runner_sha256: str
    seeds: int
    mutants: int
    statuses: dict[str, int]
    unsupported: dict[str, int]
    corpus: list[KeptEntry]
    covered: list[int]
    exitcode: int
    schema_version: int = 1


@dataclass(frozen=True)
class Mode:
    name: str
    optimize: str
    experimental_codegen: bool
    settings: argparse.Namespace
    digest: str
    profile: bool


@dataclass(frozen=True)
class CandidateRunner:
    """Run one candidate in both modes; the Venom mode's profiles give coverage."""
    out: Path
    venom: Mode
    legacy: Mode
    index: ProfileIndex
    config: dict
    sequences: int
    reference: Reference | None

    def run(self, candidate: Candidate, client: ReferenceClient) -> CandidateResult:
        venom = self._program(candidate, self.venom, client)
        compiled = not {"compiler-rejected", "unsupported"} & set(_statuses(venom))
        legacy = self._program(candidate, self.legacy, client) if compiled else None
        reached = frozenset().union(*(self.index.reached(profile) for profile
                                      in self._directory(candidate, self.venom).rglob("mlmon.out")))
        refusal = next((outcome.case for outcome in venom.sequences if outcome.status == "unsupported"),
                       None)
        if refusal is not None:
            report = json.loads((self.out / refusal / "report.json").read_text())
            refusal = report["native"]["stderr"].splitlines()[0]
        return CandidateResult(candidate, venom, legacy, reached, refusal)

    def sites(self, result: CandidateResult) -> ContractSites:
        traces = json.loads((self._directory(result.candidate, self.venom) / "traces.json").read_text())
        deployment = next(trace for trace in traces if trace["trace_type"] == "deployment")
        return ContractSites.parse(result.candidate.source, deployment["annotated_ast"])

    def discard(self, result: CandidateResult) -> None:
        for mode in (self.venom, self.legacy):
            directory = self._directory(result.candidate, mode)
            if directory.exists():
                rmtree(directory)

    def _directory(self, candidate: Candidate, mode: Mode) -> Path:
        return self.out / f"{candidate.name}_{mode.name}"

    def _program(self, candidate: Candidate, mode: Mode, client: ReferenceClient) -> ProgramResult:
        directory = self._directory(candidate, mode)
        directory.mkdir()
        (directory / "source.vy").write_text(candidate.source)
        config = dict(
            self.config, name=directory.name, seed=f"{self.config['seed']}:{candidate.name}",
            origin=candidate.origin, optimize=mode.optimize,
            experimental_codegen=mode.experimental_codegen, mixed_sequences=True,
            calls=candidate.scenario["calls"],
            constructor_args=candidate.scenario.get("constructor_args", []),
            deployment_value=candidate.scenario.get("deployment_value", 0),
        )
        return run_program(directory, config, mode.settings, mode.digest, client=client,
                           reference=self.reference, save_profiles=mode.profile,
                           sequences=self.sequences, unsupported=True)


@dataclass(frozen=True)
class MutationCampaign:
    """Seeds first, then mutants of corpus entries in reproducible batches of jobs."""
    seeds: list[Candidate]
    mutants: int
    jobs: int
    seed: int
    runner: CandidateRunner

    def run(self, out: Path, runner_sha256: str) -> int:
        corpus: CoverageCorpus[CorpusEntry] = CoverageCorpus()
        tally = _Tally()
        with ExitStack() as stack:
            pool = ClientPool(stack, self.jobs)
            for batch in self._batches(corpus):
                for result in pool.map(self.runner.run, batch):
                    self._record(result, corpus, tally)
        statuses = tally.statuses
        compared = statuses["passed"] + statuses["mismatch"]
        operational = set(statuses) - {"passed", "mismatch", "compiler-rejected", "unsupported"}
        exitcode = 2 if operational or not compared else 1 if statuses["mismatch"] else 0
        report = MutationReport(runner_sha256, len(self.seeds), self.mutants, dict(statuses),
                                dict(tally.unsupported), tally.corpus, sorted(corpus.covered), exitcode)
        write_json(out / "report.json", asdict(report))
        print(json.dumps({"statuses": report.statuses, "corpus": len(report.corpus),
                          "covered": len(report.covered), "exitcode": exitcode, "out": str(out)}))
        return exitcode

    def _batches(self, corpus: CoverageCorpus[CorpusEntry]) -> Iterator[list[Candidate]]:
        for start in range(0, len(self.seeds), self.jobs):
            yield self.seeds[start:start + self.jobs]
        if not corpus.entries:
            return
        rng = Random(self.seed)
        for start in range(0, self.mutants, self.jobs):
            batch = []
            for index in range(start, min(start + self.jobs, self.mutants)):
                parent = corpus.pick(rng)
                source = mutate(parent.candidate.source, parent.sites, Random(rng.getrandbits(64)))
                batch.append(Candidate(f"candidate_{len(self.seeds) + index:06d}", parent.candidate.name,
                                       source, parent.candidate.scenario))
            yield batch

    def _record(self, result: CandidateResult, corpus: CoverageCorpus[CorpusEntry],
                tally: _Tally) -> None:
        tally.statuses.update(result.statuses)
        if result.unsupported is not None:
            tally.unsupported[result.unsupported] += 1
        new_sites = len(result.reached - corpus.covered)
        kept = (result.status == "passed"
                and corpus.offer(CorpusEntry(result.candidate, self.runner.sites(result)), result.reached))
        if kept:
            tally.corpus.append(KeptEntry(result.candidate.name, result.candidate.origin, new_sites))
        elif result.status in {"passed", "compiler-rejected", "unsupported"}:
            self.runner.discard(result)
        print(json.dumps(asdict(CandidateRecord(result.candidate.name, result.candidate.origin,
                                                result.venom, result.legacy, new_sites, kept))),
              flush=True)


def _seeds(directories: list[Path]) -> list[Candidate]:
    folders = [folder for directory in directories for folder in sorted(directory.iterdir())
               if (folder / "source.vy").is_file() and (folder / "calls.json").is_file()]
    if not folders:
        raise ValueError("no seed folder with source.vy and calls.json in --mutate")
    return [Candidate(f"candidate_{index:06d}", f"{folder.parent.name}/{folder.name}",
                      (folder / "source.vy").read_text(), load_scenario(folder / "calls.json"))
            for index, folder in enumerate(folders)]


def _candidate_runner(args: argparse.Namespace, binary_digest: str,
                      reference: Reference | None) -> CandidateRunner:
    theories = frozenset(path.name.removesuffix("Script.sml")
                         for directory in ("semantics", "semantics/cv")
                         for path in (ROOT / directory).glob("*Script.sml"))
    index = ProfileIndex.from_runner(args.runner, args.runner.with_suffix(".names.tsv"), theories)
    with args.plain_runner.open("rb") as stream:
        plain_digest = hashlib.file_digest(stream, "sha256").hexdigest()
    timeouts = {"reference_timeout": args.reference_timeout, "timeout": args.timeout}
    return CandidateRunner(
        args.out,
        Mode("venom", "none", True, argparse.Namespace(**timeouts, runner=args.runner),
             binary_digest, profile=True),
        Mode("legacy", "gas", False, argparse.Namespace(**timeouts, runner=args.plain_runner),
             plain_digest, profile=False),
        index,
        {"vyper": str(args.vyper), "source_dir": str(ROOT), "seed": str(args.seed),
         "calls_per_case": args.calls_per_case, "generated": False,
         **({"patched_tree": reference.tree} if reference is not None else {})},
        args.sequences_per_program, reference,
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--_reference-worker", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--vyper", type=Path,
                        help="clean compiler checkout matching VYPER_PIN")
    parser.add_argument("--pin-patches", action="store_true",
                        help="compare against VYPER_PIN with bytecode/patches, staged from --vyper")
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--plain-runner", type=Path, default=RUNNER,
                        help="unprofiled runner for the legacy/gas half of --mutate")
    parser.add_argument("--save-profiles", action="store_true",
                        help="use run-test-profiled by default and save mlmon.out beside each trace")
    parser.add_argument("--out", type=Path, help="new output directory (never overwrites a run)")
    parser.add_argument("--count", type=int, default=100,
                        help="programs, or with --mutate mutants after the seeds (default: 100)")
    parser.add_argument("--jobs", type=int, default=1,
                        help="run up to N programs in parallel (default: 1)", metavar="N")
    parser.add_argument("--sequences-per-program", type=int, default=4, metavar="N",
                        help="run N independent call sequences per generated program (default: 4)")
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--calls-per-case", type=int, default=15,
                        help="truncate the planned prefix, then fill with ABI calls (default: 15)")
    parser.add_argument("--timeout", type=float, default=30, help="native timeout per case in seconds, times 4 for a profiled replay")
    parser.add_argument("--reference-timeout", type=float, default=60)
    parser.add_argument("--optimize", choices=("none", "gas", "codesize"))
    parser.add_argument("--codegen", choices=("venom", "legacy"))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--smoke", action="store_true", help="exercise storage, transient state, logs and rollback")
    mode.add_argument("--source", type=Path, help="explicit Vyper source instead of generated programs")
    mode.add_argument("--replay-case", type=Path,
                      help="rerun saved case.json with sibling source.vy/calls.json and recorded settings")
    mode.add_argument("--mutate", type=Path, nargs="+", metavar="SEED_DIR",
                      help="coverage-guided mutation of the seed folders in each SEED_DIR")
    parser.add_argument("--calls", type=Path, help="JSON scenario for --source")
    args = parser.parse_args(argv)
    if args._reference_worker:
        return ReferenceWorker().serve()
    if args.out is None:
        parser.error("--out is required")
    if min(args.count, args.calls_per_case, args.sequences_per_program,
           args.jobs, args.timeout, args.reference_timeout) <= 0:
        parser.error("counts and timeouts must be positive")
    if bool(args.source) != bool(args.calls):
        parser.error("--source and --calls must be supplied together")
    if args.mutate and (args.optimize or args.codegen):
        parser.error("--mutate runs Venom/none and legacy/gas; drop --optimize and --codegen")
    args.optimize = args.optimize or "none"
    args.codegen = args.codegen or "venom"
    profiled = args.save_profiles or bool(args.mutate)
    args.runner = (args.runner or (PROFILED_RUNNER if profiled else RUNNER)).resolve()
    args.plain_runner = args.plain_runner.resolve()
    saved = None
    for runner, flags in ((args.runner, " --profile" if profiled else ""),
                          *(((args.plain_runner, ""),) if args.mutate else ())):
        if not runner.is_file():
            parser.error(f"native runner missing: {runner}. Run tools/emit_run_test.py{flags} first.")
    try:
        if args.replay_case:
            case_path = args.replay_case.resolve()
            saved = json.loads(case_path.read_text())
            scenario = load_scenario(case_path.parent / "calls.json")
            source = (case_path.parent / "source.vy").read_text()
        elif args.mutate:
            seeds = _seeds(args.mutate)
        else:
            scenario = load_scenario(args.calls) if args.calls else {}
            source = args.source.read_text() if args.source else SMOKE_SOURCE if args.smoke else None
        saved_tree = saved["patched_tree"] if saved and "patched_tree" in saved else None
        if saved and args.pin_patches and saved_tree is None:
            parser.error("--pin-patches cannot replay a case saved against the stock pin")
        args.vyper = (args.vyper or Path(saved["vyper"] if saved else ROOT / "vyper-ref")).resolve()
        with args.runner.open("rb") as stream:
            binary_digest = hashlib.file_digest(stream, "sha256").hexdigest()
        args.out = args.out.resolve()
        args.out.mkdir(parents=True, exist_ok=False)
        reference = None
        if args.pin_patches or saved_tree:
            reference = stage_patched(args.vyper, args.out / "vyper-patched")
            if saved_tree and reference.tree != saved_tree:
                parser.error(f"patched reference tree {reference.tree} differs from "
                             f"the case's {saved_tree}")
        if args.mutate:
            runner = _candidate_runner(args, binary_digest, reference)
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        parser.error(str(error))

    if args.mutate:
        return MutationCampaign(seeds, args.count, args.jobs, args.seed, runner).run(
            args.out, binary_digest)

    def execute_program(index: int, client: ReferenceClient) -> ProgramResult:
        seed = f"{args.seed}:{index}"
        name = f"state_{index:06d}"
        directory = args.out / name
        directory.mkdir()
        (directory / "source.vy").write_text(
            source if source is not None else generated_source(seed)
        )
        config = {
            "name": name, "seed": seed, "vyper": str(args.vyper),
            "source_dir": str(args.source.resolve().parent if args.source else ROOT),
            "optimize": args.optimize, "experimental_codegen": args.codegen == "venom",
            "calls_per_case": args.calls_per_case,
            "generated": source is None,
            "calls": scenario.get("calls", SMOKE_CALLS if args.smoke else None),
            **(generated_deployment(seed) if source is None else {
                "constructor_args": scenario.get("constructor_args", []),
                "deployment_value": scenario.get("deployment_value", 0),
            }),
        }
        if saved is not None:
            config = {
                **saved, "vyper": str(args.vyper),
                "calls": scenario["calls"],
                "constructor_args": scenario.get("constructor_args", saved.get("constructor_args", [])),
                "deployment_value": scenario.get("deployment_value", saved.get("deployment_value", 0)),
                "python_hash_seed": saved.get("python_hash_seed", "0"),
            }
        elif reference is not None:
            config["patched_tree"] = reference.tree
        return run_program(directory, config, args, binary_digest, client=client,
                           reference=reference,
                           save_profiles=args.save_profiles,
                           sequences=args.sequences_per_program if source is None else 1)

    count = 1 if args.source or args.smoke or args.replay_case else args.count
    campaign = Campaign(count, args.jobs, execute_program)
    return campaign.run(args.out)


if __name__ == "__main__":
    raise SystemExit(main())
