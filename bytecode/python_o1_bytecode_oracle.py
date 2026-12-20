#!/usr/bin/env python3
"""Generate bytecode fixtures using an independently installed pinned Vyper."""

from __future__ import annotations

import argparse
import hashlib
import json
import platform
import sys
from dataclasses import asdict
from importlib.metadata import version
from pathlib import Path

import vyper
from vyper.compiler.settings import OptimizationLevel, Settings
from vyper.evm.opcodes import EVM_VERSIONS
from vyper.venom import OPTIMIZATION_PASSES

# Newest EVM version the pinned Vyper accepts. HOL's EVM semantics
# (Verifereum) model Osaka, but the compiled code uses no Osaka-only opcode
# or precompile, so Prague-compiled bytes are the oracle until Vyper supports
# Osaka.
ORACLE_EVM_VERSION = "prague"


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    parser.add_argument("--expected-commit", required=True)
    parser.add_argument("--expected-python", required=True)
    parser.add_argument("--generator-uv", required=True)
    parser.add_argument("--expected-install-root", type=Path, required=True)
    parser.add_argument("--sources", type=Path, required=True)
    parser.add_argument(
        "--fixture-manifest",
        type=Path,
        default=Path(__file__).with_name("supported-fixtures.txt"),
    )
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--asm-opt", action="store_true",
                        help="run the final assembly optimizer (OptimizationLevel.O1)")
    parser.add_argument("--frontend", action="store_true",
                        help="also export annotated AST and layout for the HOL checker")
    return parser.parse_args()


def canonical_hex(value: str, field: str, source: Path) -> str:
    value = value.removeprefix("0x").lower()
    if len(value) % 2 or any(c not in "0123456789abcdef" for c in value):
        raise ValueError(f"invalid {field} output for {source}")
    return value


def main() -> None:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
    from vyper_annotated_ast import install_annotated_ast_export
    from vyper_oracle_installation import require_patched_vyper

    install_annotated_ast_export()
    args = parse_args()
    if platform.python_version() != args.expected_python:
        raise RuntimeError(
            f"running Python {platform.python_version()}, expected {args.expected_python}"
        )

    actual_commit = vyper.__commit__.strip()
    if len(actual_commit) < 8 or not args.expected_commit.startswith(actual_commit):
        raise RuntimeError(
            f"imported Vyper commit {actual_commit!r}, expected {args.expected_commit!r}"
        )
    install_root = args.expected_install_root.resolve()
    imported_from = Path(vyper.__file__).resolve()
    if install_root not in imported_from.parents:
        raise RuntimeError(
            f"imported Vyper from {imported_from}, outside isolated environment {install_root}"
        )
    patches = require_patched_vyper()

    manifest_stems = [
        line.strip()
        for line in args.fixture_manifest.read_text().splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    ]
    if len(manifest_stems) != len(set(manifest_stems)):
        raise RuntimeError("fixture manifest contains duplicate stems")
    expected_stems = set(manifest_stems)
    sources = sorted(args.sources.glob("*.vy"))
    actual_stems = {source.stem for source in sources}
    if actual_stems != expected_stems:
        missing = sorted(expected_stems - actual_stems)
        unexpected = sorted(actual_stems - expected_stems)
        raise RuntimeError(
            f"wrong Vyper source set; missing={missing}, unexpected={unexpected}"
        )

    if (
        OPTIMIZATION_PASSES[OptimizationLevel.NONE]
        != OPTIMIZATION_PASSES[OptimizationLevel.O1]
    ):
        raise RuntimeError("pinned Vyper NONE and O1 Venom pipelines differ")

    if max(EVM_VERSIONS, key=EVM_VERSIONS.__getitem__) != ORACLE_EVM_VERSION:
        raise RuntimeError(
            f"pinned Vyper supports EVM versions newer than {ORACLE_EVM_VERSION!r}; "
            "switch ORACLE_EVM_VERSION (Osaka once available) and regenerate"
        )

    args.output.mkdir(parents=True, exist_ok=True)
    # At the pinned revision NONE and O1 run the same PASSES_O1 Venom
    # pipeline; NONE alone disables the final assembly optimizer. NONE matches
    # HOL's o1_policy with the identity finalizer K SOME, O1 matches it with
    # asm_opt_finalizer.
    level = OptimizationLevel.O1 if args.asm_opt else OptimizationLevel.NONE
    settings = Settings(
        optimize=level,
        evm_version=ORACLE_EVM_VERSION,
        experimental_codegen=True,
    )
    fixtures = {}
    output_formats = ("bytecode", "bytecode_runtime")
    if args.frontend:
        output_formats += ("annotated_ast_dict", "layout")
    for source in sources:
        source_bytes = source.read_bytes()
        result = vyper.compile_code(
            source.read_text(),
            contract_path=source,
            output_formats=output_formats,
            settings=settings,
            no_bytecode_metadata=True,
        )
        deploy = canonical_hex(result["bytecode"], "deploy", source)
        runtime = canonical_hex(result["bytecode_runtime"], "runtime", source)
        (args.output / f"{source.stem}.hex").write_text(
            f"deploy={deploy}\nruntime={runtime}\n"
        )
        fixtures[source.stem] = {
            "source": source.relative_to(args.sources.parent).as_posix(),
            "source_sha256": hashlib.sha256(source_bytes).hexdigest(),
            "deploy_sha256": hashlib.sha256(bytes.fromhex(deploy)).hexdigest(),
            "runtime_sha256": hashlib.sha256(bytes.fromhex(runtime)).hexdigest(),
        }
        if args.frontend:
            frontend = result["annotated_ast_dict"] | result["layout"]
            encoded = (json.dumps(frontend, separators=(",", ":"), sort_keys=True) + "\n")
            if "/home/" in encoded or "/tmp/" in encoded:
                raise RuntimeError(f"absolute path in frontend fixture: {source}")
            (args.output / f"{source.stem}.json").write_text(encoded)
            fixtures[source.stem]["frontend_sha256"] = hashlib.sha256(encoded.encode()).hexdigest()

    dependencies = {
        package: version(package)
        for package in (
            "cbor2", "immutables", "lark", "packaging", "pycryptodome", "wheel"
        )
    }
    provenance = {
        "schema_version": 2,
        "producer": "pinned Python Vyper",
        "vyper_commit": args.expected_commit,
        "vyper_version": vyper.__version__,
        "python_version": platform.python_version(),
        "uv_version": args.generator_uv,
        "dependencies": dependencies,
        "compiler_patches": [asdict(patch) for patch in patches],
        "settings": {
            "experimental_codegen": True,
            "optimization_level": level.name,
            "venom_ir_pipeline": "O1",
            "final_assembly_optimization": args.asm_opt,
            "evm_version": ORACLE_EVM_VERSION,
            "bytecode_metadata": False,
            "outputs": list(output_formats),
        },
        "fixtures": fixtures,
    }
    (args.output / "provenance.json").write_text(
        json.dumps(provenance, indent=2, sort_keys=True) + "\n"
    )


if __name__ == "__main__":
    main()
