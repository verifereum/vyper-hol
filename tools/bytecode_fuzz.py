#!/usr/bin/env python3
"""Fuzz compile_vyper's bytecode against the pinned Python Vyper compiler.

Generates small random Vyper programs, exports each one as the bytecode
witness suites do (the pinned annotated AST/layout export, merged by
tests/sanitize_check_contract_json.py, and the oracle bytecode from the same
flags as bytecode/memory_store_witnesses.py), then compiles the
JSON with the native runner (tools/build_native_json_parity.py) and compares.

Run it with the canonical oracle venv's Python interpreter (see
bytecode/README.md). Programs Python Vyper rejects are
discarded; programs the HOL frontend, check_contract or the compiler rejects
are coverage gaps, counted separately from divergences, and so are
mismatches on programs outside supported_program ("outside"). check_contract runs
through `holbuild run` on bytecode/native/check_programs.sml,
after the driver brings vyperCheckContractFrontendLib up to date with
`holbuild build`. Every program that is not a PASS is kept in the output
directory with its JSON, oracle, native bytes and verdict. The exit status
is non-zero if any program is a divergence or a runner error.

Vyper's bytecode at the pin depends on PYTHONHASHSEED for some programs, so
the oracle uses seed 0, and a mismatch counts as a divergence only if seeds
1-7 do not produce the native bytes either ("seed-dependent" otherwise).
With --minimize, each divergence is also reduced, by deleting statements and
unwrapping blocks, to <name>.min.vy; the reduced program is not rechecked
with check_contract.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from bytecode_program import generated_source
from pinned_vyper import PinnedVyper

ROOT = Path(__file__).resolve().parents[1]
RUNNER = ROOT / "bytecode/native/bytecode_parity_json.exe"
SANITIZER = ROOT / "tests/sanitize_check_contract_json.py"
CHECKER = ROOT / "bytecode/native/check_programs.sml"
ORACLE_FLAGS = ["--experimental-codegen", "--evm-version", "prague", "-O", "none",
                "--disable-bytecode-metadata", "-f", "bytecode,bytecode_runtime"]
# The hash seeds tried before a mismatch counts as a divergence.
OTHER_SEEDS = range(1, 8)


def run(args, seed=0, env=()):
    """Run a command; PYTHONHASHSEED is fixed because Vyper's bytecode at the
    pin depends on Python's string hashing (set iteration order)."""
    env = {**os.environ, "PYTHONHASHSEED": str(seed), **dict(env)}
    return subprocess.run(args, capture_output=True, text=True, env=env)


def run_native(work: Path):
    """Runner output lines for the exports in work, and its exit status; native
    bytes go to work/native."""
    (work / "native").mkdir(exist_ok=True)
    result = run([str(RUNNER), str(work)], env={"NATIVE_PARITY_DUMP": str(work / "native")})
    lines = [l for l in result.stdout.splitlines() if l.split(" ", 1)[0] in ("PASS", "FAIL", "REJECT")]
    return lines, result.returncode


def checker_rejects(paths):
    """{stem: reason} for the JSON files check_contract rejects, in runtime or
    deploy mode."""
    listing = paths[0].parent / f"check-{paths[0].stem}.txt"
    listing.write_text("".join(f"{p}\n" for p in paths))
    result = subprocess.run(["holbuild", "run", str(CHECKER)], cwd=ROOT, capture_output=True,
                            stdin=subprocess.DEVNULL, text=True,
                            env={**os.environ, "CHECK_LIST": str(listing)})
    listing.unlink()
    lines = [l.split(" ", 1) for l in result.stdout.splitlines() if l.startswith("CHECK")]
    if len(lines) != len(paths):
        raise SystemExit(f"checker gave {len(lines)} results for {len(paths)} programs:\n"
                         + result.stderr[-2000:])
    return {Path(rest.split(": ", 1)[0]).stem: rest.partition(": ")[2]
            for tag, rest in lines if tag == "CHECKER-REJECT"}


def checked_verdict(line, work: Path, compiler: PinnedVyper):
    """(name, category, detail) of a runner line, where a mismatch that Vyper
    itself produces under another hash seed is "seed-dependent"."""
    name, category, detail = classify(line)
    if category == "divergence" and seed_dependent(
            work / (name + ".vy"), work / "native" / (name + ".hex"), compiler):
        category = "seed-dependent"
    return name, category, detail


def hex_entries(path: Path):
    return dict(line.split("=", 1) for line in path.read_text().split())


def seed_dependent(source: Path, native: Path, compiler: PinnedVyper):
    """Whether Vyper produces the native bytes under some other hash seed."""
    want = hex_entries(native)
    for seed in OTHER_SEEDS:
        code = run(compiler.command(*ORACLE_FLAGS, str(source.resolve())), seed=seed)
        if code.returncode == 0:
            deploy, runtime = code.stdout.split()
            if (deploy.removeprefix("0x"), runtime.removeprefix("0x")) == (want["deploy"], want["runtime"]):
                return True
    return False


def vyper_error(stderr):
    """The exception line of a Vyper failure (it precedes the source excerpt)."""
    lines = [l for l in stderr.splitlines() if l.startswith("vyper.exceptions.")]
    line = (lines or stderr.strip().splitlines()[-1:] or ["vyper failed"])[0]
    return line.removeprefix("vyper.exceptions.")[:100]


def export(source: Path, compiler: PinnedVyper):
    """The witness-suite export of one source, or None if Vyper rejects it."""
    source = source.resolve()  # the sanitizer strips the absolute directory
    stem = source.with_suffix("")
    raw = run(compiler.annotated_ast_command(source))
    if raw.returncode != 0:
        return [vyper_error(raw.stderr)]
    raw_path = stem.with_suffix(".raw.json")
    raw_path.write_text(raw.stdout)
    merged = run([sys.executable, str(SANITIZER), str(raw_path), str(stem.with_suffix(".json")),
                  "--replace", str(source.parent) + "/="])
    raw_path.unlink()
    if merged.returncode != 0:
        return [merged.stderr.strip()]
    code = run(compiler.command(*ORACLE_FLAGS, str(source)))
    if code.returncode != 0:
        return [vyper_error(code.stderr)]
    deploy, runtime = code.stdout.split()
    stem.with_suffix(".hex").write_text(
        f"deploy={deploy.removeprefix('0x')}\nruntime={runtime.removeprefix('0x')}\n")
    return None


def classify(line):
    """Map a runner line to (name, category, detail)."""
    tag, rest = line.split(" ", 1)
    head, _, detail = rest.partition(": ")
    name, *fields = head.split(" ")
    if tag == "PASS":
        return name, "pass", ""
    if tag == "REJECT":
        return name, "frontend-gap", detail
    if detail == "compiler returned NONE":
        return name, "compiler-gap", detail
    if detail.startswith(("deploy differs", "runtime differs")):
        # Outside supported_program the bytes carry no proof obligation.
        return name, "outside" if "sp=F" in fields else "divergence", detail
    return name, "runner-error", detail


def verdict(source: Path, work: Path, compiler: PinnedVyper):
    """The runner's (category, detail) for one source, or None if Vyper rejects it."""
    shutil.rmtree(work, ignore_errors=True)
    work.mkdir(parents=True)
    copy = work / source.name
    copy.write_text(source.read_text())
    if export(copy, compiler) is not None:
        return None
    lines, _ = run_native(work)
    return checked_verdict(lines[0], work, compiler)[1:] if lines else None


def minimize(source: Path, compiler: PinnedVyper):
    """Delete statements (a line and the block under it) and unwrap if/for/else
    blocks while the program stays a divergence; write <name>.min.vy."""
    work = source.parent / (source.stem + "_minwork")
    lines = source.read_text().splitlines()
    indent = lambda l: len(l) - len(l.lstrip())
    def still_diverges(candidate):
        trial = work.parent / (source.stem + "_trial.vy")  # export() uses with_suffix
        trial.write_text("\n".join(candidate) + "\n")
        v = verdict(trial, work, compiler)
        trial.unlink()
        return v is not None and v[0] == "divergence"
    changed = True
    while changed:
        changed = False
        i = 0
        while i < len(lines):
            # A decorator goes with the function under it.
            head = i + 1 if lines[i].startswith("@") and i + 1 < len(lines) else i
            end = head + 1
            while end < len(lines) and (not lines[end].strip() or indent(lines[end]) > indent(lines[head])):
                end += 1
            body = lines[head + 1:end]
            candidates = [lines[:i] + lines[end:]]
            if body and lines[i].rstrip().endswith(":") and indent(lines[i]) > 0:
                candidates.append(lines[:i] + [l[4:] for l in body] + lines[end:])
            for candidate in candidates:
                if still_diverges(candidate):
                    lines, changed = candidate, True
                    break
            else:
                i += 1
    shutil.rmtree(work, ignore_errors=True)
    source.with_suffix(".min.vy").write_text("\n".join(lines) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=100)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--out", type=Path, required=True,
                        help="directory for the programs that do not pass")
    parser.add_argument("--minimize", action="store_true",
                        help="also reduce each divergence to <name>.min.vy")
    args = parser.parse_args()
    args.out = args.out.resolve()  # the checker runs from the repository root
    if not RUNNER.exists():
        raise SystemExit(f"missing {RUNNER}; run tools/build_native_json_parity.py")
    try:
        compiler = PinnedVyper.from_current_python(ROOT)
    except ValueError as exc:
        raise SystemExit(str(exc)) from exc
    # holbuild run loads the checker's theories as built; stale ones fail to load.
    subprocess.run(["holbuild", "build", "--skip-checkpoints", "--skip-proof-steps",
                    "vyperCheckContractFrontendLib"], cwd=ROOT, check=True,
                   stdin=subprocess.DEVNULL)
    args.out.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="work-", dir=args.out))  # private to this run
    sources = []
    for i in range(args.count):
        source = work / f"p{args.seed}_{i:05d}.vy"
        # HOL's bounded-decode guards are a known bytecode parity difference.
        source.write_text(generated_source(f"{args.seed}:{i}", include_abi_decode=False))
        sources.append(source)
    with ThreadPoolExecutor(args.jobs) as pool:
        rejected = dict(zip(sources, pool.map(lambda source: export(source, compiler), sources)))
    counts = Counter()
    vyper_errors = Counter()
    for source, error in rejected.items():
        if error is not None:
            counts["vyper-reject"] += 1
            vyper_errors[error[0][:100]] += 1
            source.unlink()
    exported = sorted(work.glob("*.hex"))
    # One checker process: concurrent `holbuild run`s contend for the project lock.
    unchecked = checker_rejects([p.with_suffix(".json") for p in exported]) if exported else {}
    lines, status = run_native(work)
    with ThreadPoolExecutor(args.jobs) as pool:
        checked = list(pool.map(lambda line: checked_verdict(line, work, compiler), lines))
    verdicts = {name: (category, detail) for name, category, detail in checked}
    for source in exported:  # programs after a runner crash
        verdicts.setdefault(source.stem, ("runner-error", f"no runner verdict (runner exit {status})"))
    for name, reason in unchecked.items():
        if verdicts[name][0] not in ("frontend-gap", "runner-error"):
            verdicts[name] = ("checker-gap", f"{reason[:200]} (runner: {verdicts[name][1] or 'pass'})")
    counts.update(category for category, _ in verdicts.values())
    for name, (category, detail) in verdicts.items():
        if category != "pass":
            keep = args.out / category
            keep.mkdir(exist_ok=True)
            for ext in (".vy", ".json", ".hex"):
                shutil.copy(work / (name + ext), keep / (name + ext))
            native = work / "native" / (name + ".hex")
            if native.exists():
                shutil.copy(native, keep / (name + ".native.hex"))
            (keep / (name + ".verdict")).write_text(detail + "\n")
    shutil.rmtree(work)
    if args.minimize and (args.out / "divergence").exists():
        with ThreadPoolExecutor(args.jobs) as pool:
            sources = sorted((args.out / "divergence").glob("*[0-9].vy"))
            list(pool.map(lambda source: minimize(source, compiler), sources))
    print(json.dumps({"seed": args.seed, "generated": args.count, **counts}, indent=2))
    for error, n in vyper_errors.most_common(5):
        print(f"vyper-reject x{n}: {error}")
    for category in ("divergence", "runner-error", "outside", "compiler-gap", "frontend-gap", "checker-gap"):
        details = Counter(d.split(" (")[0] for c, d in verdicts.values() if c == category)
        for detail, n in details.most_common(5):
            print(f"{category} x{n}: {detail[:160]}")
    if counts["divergence"] or counts["runner-error"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
