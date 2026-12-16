#!/usr/bin/env python3
"""Emit the existing run_test CV translation and compile it with MLton."""

import argparse
from contextlib import nullcontext
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--smoke", action="store_true",
        help="compare compiled deployment/call cases against kernel-checked results",
    )
    parser.add_argument(
        "--profile", action="store_true",
        help="compile run-test-profiled with MLton function and branch counts",
    )
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    targets = ["vyperTestEmitTheory"]
    if args.smoke:
        targets.append("vyperTestEmitSmokeTheory")
    subprocess.run(
        ["holbuild", "build", *targets], cwd=root, check=True,
    )
    binary = root / "tests/.emit" / ("run-test-profiled" if args.profile else "run-test")
    profile_flags = ["-profile", "count", "-profile-branch", "true"] if args.profile else []
    build_dir = TemporaryDirectory(dir=binary.parent) if args.profile else nullcontext(binary.parent)
    with build_dir as directory:
        output = Path(directory) / binary.name
        if args.profile:
            names = (binary.parent / "RunTestML.names.tsv").read_bytes()
            results = (binary.parent / "RunTestML.results.tsv").read_bytes()
            source = (binary.parent / "RunTestML.sml").read_bytes()
        # MLton otherwise lets its heap grow with the size of the machine.
        subprocess.run(
            ["mlton", "@MLton", "max-heap", "12g", "--",
             *profile_flags, "-output", str(output), "tests/emit/run-test.mlb"],
            cwd=root, check=True,
        )
        if args.profile:
            with output.open("rb") as stream:
                digest = hashlib.file_digest(stream, "sha256").hexdigest()
            sidecar = output.with_suffix(".names.tsv")
            sidecar.write_bytes(f"runner_sha256\t{digest}\n".encode() + names)
            sidecar.replace(binary.with_suffix(".names.tsv"))
            coverage = output.with_suffix(".coverage.tsv")
            source_digest = hashlib.sha256(source).hexdigest()
            coverage.write_bytes(
                f"runner_sha256\t{digest}\nsource_sha256\t{source_digest}\n".encode() + results
            )
            coverage.replace(binary.with_suffix(".coverage.tsv"))
            output.replace(binary)
    print(f"Emitted executable: {binary}", flush=True)
    if args.smoke:
        with TemporaryDirectory() as directory:
            _smoke(root, binary, Path(directory))


def _smoke(root: Path, binary: Path, directory: Path) -> None:
    expected = {}
    for line in (root / "tests/.emit/json-smoke.expected").read_text().splitlines():
        name, passed, encoded_input, encoded_result = line.split("\t")
        expected[name] = (passed == "true", encoded_input, encoded_result)
    fixtures = [
        "tests/fixtures/run_test_json/basic.json",
        "tests/fixtures/run_test_json/checkpoint_source_state.json",
        "tests/fixtures/run_test_json/checkpoint_message_calls.json",
        "tests/fixtures/run_test_json/checkpoint_code_provenance.json",
        "tests/fixtures/run_test_json/checkpoint_raw_init_transient.json",
        "tests/fixtures/run_test_json/checkpoint_raw_underfunded.json",
    ]
    actual = []
    for fixture_path in fixtures:
        result = subprocess.run(
            [str(binary), "--dump-input", str(root / fixture_path)],
            cwd=directory, capture_output=True, text=True,
        )
        cases = [json.loads(line) for line in result.stdout.splitlines()]
        wanted_exit = 0 if all(expected[case["name"]][0] for case in cases) else 1
        if result.returncode != wanted_exit or result.stderr:
            raise SystemExit(
                f"Unexpected replay result for {fixture_path}: "
                f"exit={result.returncode}\n{result.stderr}"
            )
        actual.extend(cases)
    if [case["name"] for case in actual] != list(expected):
        raise SystemExit(f"Unexpected JSON cases: {actual!r}")
    for case in actual:
        passed, encoded_input, encoded_result = expected[case["name"]]
        for key, wanted in [
            ("status", "passed" if passed else "failed"),
            ("input", encoded_input), ("result", encoded_result),
        ]:
            if case.get(key) != wanted:
                raise SystemExit(f"Compiled/HOL mismatch: {case['name']} {key}")
    print(f"JSON/HOL input and result parity: {len(expected)} deployment/call cases")
    fixture = json.loads(
        (root / "tests/fixtures/run_test_json/basic.json").read_text()
    )
    traces = fixture["setup"]["traces"] + fixture["test_basic_code"]["traces"]
    stdin_result = subprocess.run(
        [str(binary), "--dump-input"], cwd=directory,
        input=json.dumps(traces), capture_output=True, text=True,
    )
    stdin_cases = [json.loads(line) for line in stdin_result.stdout.splitlines()]
    passed, encoded_input, encoded_result = expected["test_basic_code"]
    if stdin_result.returncode != 0 or len(stdin_cases) != 1:
        raise SystemExit(
            f"Unexpected stdin result: {stdin_result.stdout}\n{stdin_result.stderr}"
        )
    for key, wanted in [
        ("status", "passed" if passed else "failed"),
        ("input", encoded_input), ("result", encoded_result),
    ]:
        if stdin_cases[0].get(key) != wanted:
            raise SystemExit(f"Compiled/HOL mismatch: stdin {key}")
    print("JSON/HOL input and result parity: stdin deployment/call case")


if __name__ == "__main__":
    main()
