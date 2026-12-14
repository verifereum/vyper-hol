#!/usr/bin/env python3
"""Generate, probe and execute the differential witnesses of one corpus.

A corpus is a sibling directory (`memory-stores`, `external-calls`) with
`sources/`, `oracle/` and `parity-fixtures.txt`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
from importlib.metadata import version
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from hol_script import HolScript
from pinned_vyper import PinnedVyper

WITNESS_TIMEOUT = 900
ARTIFACT_EXTENSIONS = (".hex", ".term", ".residual")

def run(arguments: list[str], *, cwd: Path | None = None) -> str:
    return subprocess.run(arguments, cwd=cwd, check=True, text=True,
                          capture_output=True).stdout


def names(path: Path) -> list[str]:
    return [line for line in path.read_text().splitlines()
            if line and not line.startswith("#")]


def first_difference(left: bytes, right: bytes) -> int | None:
    for index, (a, b) in enumerate(zip(left, right)):
        if a != b:
            return index
    return min(len(left), len(right)) if len(left) != len(right) else None


def prepare(repo: Path, corpus: Path, output: Path, *, check: bool) -> None:
    """Export independent pinned-Vyper AST, layout and bytecode inputs."""
    compiler = PinnedVyper.from_current_python(repo)
    output.mkdir(parents=True, exist_ok=True)
    # Sources the pinned compiler rejects keep oracles from another version.
    rejects_file = corpus / "compiler-rejects.txt"
    rejects = set(names(rejects_file)) if rejects_file.exists() else set()
    for source in sorted((corpus / "sources").glob("*.vy")):
        stem = source.stem
        if stem in rejects:
            if subprocess.run(compiler.command(
                    "--experimental-codegen", "--evm-version",
                    "prague", "-O", "none", str(source)),
                    capture_output=True).returncode == 0:
                raise ValueError(f"{source.name} now compiles: regenerate it "
                                 f"and remove it from {rejects_file.name}")
            continue
        raw = output / (stem + ".raw.json")
        raw.write_text(run(compiler.annotated_ast_command(source)))
        run([sys.executable, str(repo / "tests/sanitize_check_contract_json.py"),
             str(raw), str(output / (stem + ".json")), "--replace",
             str(source.parent) + "/="])
        raw.unlink()
        deploy, runtime = run(compiler.command(
            "--experimental-codegen", "--evm-version", "prague",
            "-O", "none", "--disable-bytecode-metadata", "-f",
            "bytecode,bytecode_runtime", str(source))).splitlines()
        (output / (stem + ".hex")).write_text(
            f"deploy={deploy.removeprefix('0x')}\n"
            f"runtime={runtime.removeprefix('0x')}\n")
    if check:
        for stem in names(corpus / "parity-fixtures.txt"):
            for extension in (".json", ".hex"):
                expected = corpus / "oracle" / (stem + extension)
                if expected.read_bytes() != (output / expected.name).read_bytes():
                    raise ValueError(f"independent oracle changed: {expected.name}")
    provenance = {
        "producer": "pinned Python Vyper",
        "vyper_commit": compiler.commit,
        "vyper_version": compiler.version,
        "python_version": platform.python_version(),
        "dependencies": {
            package: version(package)
            for package in ("cbor2", "immutables", "lark", "packaging",
                            "pycryptodome", "wheel")
        },
        "settings": {
            "experimental_codegen": True, "optimization_level": "NONE",
            "evm_version": "prague", "bytecode_metadata": False,
        },
        "sources": {
            source.name: hashlib.sha256(source.read_bytes()).hexdigest()
            for source in sorted((corpus / "sources").glob("*.vy"))
        },
        "outputs": {
            path.name: hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(output.iterdir())
            if path.suffix in (".hex", ".json") and path.name != "provenance.json"
        },
    }
    (output / "provenance.json").write_text(json.dumps(provenance, indent=2) + "\n")
    if check:
        expected = json.loads((corpus / "oracle/provenance.json").read_text())
        # A corpus can retain diagnostic oracles for known residuals as well as
        # exact-parity fixtures. Reproduce every output named by its receipt.
        expected["outputs"] = {
            name: digest for name, digest in expected["outputs"].items()
            if Path(name).stem not in rejects
        }
        retained = set(expected["outputs"])
        provenance["outputs"] = {
            name: digest for name, digest in provenance["outputs"].items()
            if name in retained
        }
        if provenance != expected:
            raise ValueError("independent oracle provenance changed")


def _probe_source(probe_id: str, selected: list[str]) -> str:
    helper = Path(__file__).with_name("eval")
    # Include the attempt ID in the script so cached results cannot mask fresh timeouts or errors.
    return f"""(* {probe_id} *)
fun tar args =
  if OS.Process.isSuccess (Unix.reap (Unix.execute ("/bin/tar", args))) then ()
  else raise Fail "tar failed for witness probe";
val fixtures = OS.Path.concat (holInputDir, "fixtures");
val artifacts = OS.Path.concat (holOutputDir, "artifacts");
val () = OS.FileSys.mkDir fixtures;
val () = OS.FileSys.mkDir artifacts;
val () = tar ["-xf", OS.Path.concat (holInputDir, "fixtures.tar"), "-C", fixtures];
val probeLog = TextIO.openOut (OS.Path.concat (holOutputDir, "probe.log"));
fun report text = List.app (fn stream =>
  (TextIO.output (stream, text ^ "\\n"); TextIO.flushOut stream))
  [TextIO.stdErr, probeLog];
fun loading name = (report ("LOAD " ^ name); load name);
val _ = List.app loading ["compileVyperTheory", "supportedProgramTheory",
  "concretizeMemLocDefsTheory", "codegenReadyComputeTheory", "byteTheory", "optionTheory",
  "vyperCheckContractFrontendLib", "jsonASTLib", "finite_mapLib", "wordsLib", "Timeout"];
open HolKernel Parse boolLib bossLib;
val _ = Theory.new_theory "memory_store_probe";
val _ = computeLib.upd_compset finite_mapLib.add_finite_map_compset;
val _ = computeLib.upd_compset (computeLib.add_thms
  [alistTheory.fmap_to_alist_FEMPTY, integer_wordTheory.i2w_pos]);
{(helper / "evalCompilerBytecodeLib.sml").read_text()};
{(helper / "memoryStoreWitnessLib.sml").read_text()};
fun bounded name =
  (Timeout.apply (Time.fromSeconds {WITNESS_TIMEOUT})
   (memoryStoreWitnessLib.probe report fixtures artifacts) name
   handle exn => report ("WITNESS " ^ name ^ " ERROR=" ^ General.exnMessage exn));
val _ = List.app bounded {json.dumps(selected)};
val () = TextIO.closeOut probeLog;
val () = tar ["-cf", OS.Path.concat (holOutputDir, "witnesses.tar"), "-C", artifacts, "."];
"""


def _run_probe(repo: Path, fixtures: Path, output: Path, selected: list[str]) -> None:
    with tempfile.TemporaryDirectory(prefix="vyper-witness-") as directory:
        session = HolScript(repo, Path(directory))
        inputs = session.inputs / "fixtures.tar"
        paths = (fixtures / (name + extension) for name in selected for extension in (".json", ".hex"))
        with tarfile.open(inputs, "w", dereference=True) as bundle:
            for path in paths:
                if path.exists():
                    bundle.add(path, arcname=path.name)
        result = session.run(
            _probe_source(session.directory.name, selected),
            support=[inputs], loads=["vyperCheckContractFrontendLib"],
            stages=["compileVyperTheory", "supportedProgramTheory",
                    "concretizeMemLocDefsTheory", "codegenReadyComputeTheory"],
            outputs=["probe.log", "witnesses.tar"],
            timeout=WITNESS_TIMEOUT * len(selected) + 300,
        )
        log = output / "probe.log"
        if result.returncode:
            log.write_text(result.stdout + result.stderr)
            raise RuntimeError(f"HOL probe failed: {log}")
        report = (session.outputs / log.name).read_text()
        progress_lines = set(report.splitlines(keepends=True))
        diagnostics = "".join(line for line in result.stderr.splitlines(keepends=True)
                              if line not in progress_lines)
        log.write_text(report + result.stdout + diagnostics)
        expected = {name + extension for name in selected for extension in ARTIFACT_EXTENSIONS}
        with tarfile.open(session.outputs / "witnesses.tar") as bundle:
            for artifact in bundle:
                filename = artifact.name.removeprefix("./")
                if filename not in expected or not artifact.isfile():
                    continue
                with bundle.extractfile(artifact) as data, (output / filename).open("wb") as target:
                    shutil.copyfileobj(data, target)


def probe(repo: Path, corpus: Path, fixtures: Path, output: Path,
          selected: list[str]) -> None:
    """Evaluate stock checker/compiler libraries and retain every outcome."""
    if output.resolve() == fixtures.resolve():
        raise ValueError("probe output must differ from the oracle fixture directory")
    output.mkdir(parents=True, exist_ok=True)
    if not selected:
        available = {path.stem for path in fixtures.glob("*.json")
                     if path.name != "provenance.json"}
        parity = names(corpus / "parity-fixtures.txt")
        selected = [stem for stem in parity if stem in available]
        selected += sorted(available - set(selected))
    for stem in selected:
        if not stem or Path(stem).name != stem:
            raise ValueError(f"witness name must be a file stem: {stem}")
        for extension in ARTIFACT_EXTENSIONS:
            (output / (stem + extension)).unlink(missing_ok=True)
    for filename in ("probe.log", "status.json", "summary.txt"):
        (output / filename).unlink(missing_ok=True)
    metadata = {
        "commit": run(["git", "rev-parse", "HEAD"], cwd=repo).strip(),
        "dirty_diff_sha256": hashlib.sha256(
            run(["git", "diff"], cwd=repo).encode()).hexdigest(),
        "lowering_sha256": {
            name: hashlib.sha256((repo / "lowering/defs" / name).read_bytes()).hexdigest()
            for name in ("contextScript.sml", "exprLoweringScript.sml",
                         "stmtLoweringScript.sml")
        },
        "diagnostic_timeout_seconds": WITNESS_TIMEOUT,
        "fixtures": selected,
    }
    (output / "run.json").write_text(json.dumps(metadata, indent=2) + "\n")
    _run_probe(repo, fixtures, output, selected)
    _summarize_probe(fixtures, output, selected)


def _summarize_probe(fixtures: Path, output: Path, selected: list[str]) -> None:
    statuses: dict[str, list[str]] = {}
    for line in (output / "probe.log").read_text().splitlines():
        if line.startswith("WITNESS "):
            _, stem, status = line.split(" ", 2)
            statuses.setdefault(stem, []).append(status)
    (output / "status.json").write_text(json.dumps(statuses, indent=2) + "\n")
    lines = []
    for stem in selected:
        stages = "; ".join(statuses.get(stem, ["NO_RESULT"]))
        bytecode = output / (stem + ".hex")
        detail = ""
        if bytecode.exists():
            actual = read_runtime(bytecode)
            expected = read_runtime(fixtures / bytecode.name)
            detail = (f"; runtime bytes HOL={len(actual)} Vyper={len(expected)}"
                      f" first_diff={first_difference(actual, expected)}")
        line = stem + " " + stages + detail
        lines.append(line)
        print(line)
    (output / "summary.txt").write_text("\n".join(lines) + "\n")


def read_runtime(path: Path) -> bytes:
    line = next(line for line in path.read_text().splitlines()
                if line.startswith("runtime="))
    return bytes.fromhex(line.removeprefix("runtime="))


def execute(fixtures: Path, hol_output: Path) -> None:
    """Execute the two tuple-unpacking witnesses in py-evm's Prague VM."""
    from eth.chains.base import MiningChain
    from eth.db.atomic import AtomicDB
    from eth.vm.forks.prague import PragueVM
    from eth_abi import decode
    from eth_utils import keccak

    chain_type = MiningChain.configure(
        __name__="MemoryStoreWitnessChain", vm_configuration=((0, PragueVM),))
    cases = [
        ("t07_tuple_assign_string_elems", ["string"], ("ab",)),
        ("t08_tuple_assign_ret_type_mismatch", ["string", "uint256"], ("x", 3)),
    ]
    failed = False
    for stem, types, expected in cases:
        for label, root in [("Vyper", fixtures), ("HOL", hol_output)]:
            chain = chain_type.from_genesis(
                AtomicDB(), {"difficulty": 0, "gas_limit": 10_000_000,
                             "timestamp": 1}, {})
            computation = chain.get_vm().execute_bytecode(
                origin=b"\x01" * 20, sender=b"\x01" * 20,
                to=b"\x02" * 20, gas_price=0, gas=1_000_000, value=0,
                data=keccak(text="f()")[:4],
                code=read_runtime(root / (stem + ".hex")))
            if computation.is_error:
                print(stem, label, "ERROR", str(computation.error))
                failed = True
                continue
            actual = decode(types, computation.output)
            print(stem, label, actual)
            failed |= actual != expected
    if failed:
        raise ValueError("tuple-unpacking execution differed from the expected result")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["prepare", "probe", "execute"])
    parser.add_argument("--corpus", default="memory-stores",
                        help="corpus directory next to this script")
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--fixtures", type=Path, required=True)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--only", action="append", default=[])
    args = parser.parse_args()
    corpus = Path(__file__).with_name(args.corpus)
    if Path(args.corpus).name != args.corpus or not (corpus / "sources").is_dir():
        parser.error(f"unknown corpus: {args.corpus}")
    if args.mode == "prepare":
        prepare(args.repo.resolve(), corpus, args.fixtures.resolve(),
                check=args.check)
    elif args.output is None:
        parser.error("--output is required for probe and execute")
    elif args.mode == "probe":
        probe(args.repo.resolve(), corpus, args.fixtures.resolve(),
              args.output.resolve(), args.only)
    else:
        execute(args.fixtures.resolve(), args.output.resolve())


if __name__ == "__main__":
    main()
