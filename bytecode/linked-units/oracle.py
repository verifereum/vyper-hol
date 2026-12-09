"""Python oracle for the linked-unit (multi-module) parity fixtures.

    PYTHONHASHSEED=0 python -P -s oracle.py [--asm-opt] OUT CASEDIR...

Compiles each CASEDIR/main.vy, its imports resolved in CASEDIR, with the
patched pinned Vyper on the path (see ../README.md: prague, experimental
codegen, no bytecode metadata) and writes
OUT/<case>.json (annotated AST and layout, the native JSON runner's input) and
OUT/<case>.hex (deploy and runtime bytes).  Check them with
`native/bytecode_parity_json.exe OUT`. For `--asm-opt`, set
`NATIVE_PARITY_SELECTOR=asm-opt` when running the comparison.
"""
import argparse
import os
import sys
import warnings
from pathlib import Path

from vyper.compiler.input_bundle import FilesystemInputBundle

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from native_export_parity import compile_witness, witness_text  # noqa: E402


def strip_prefix(x, prefix):
    """Imports resolve to absolute paths: drop the case directory from every
    string that starts with it, keeping the checkout's location out."""
    if isinstance(x, dict):
        return {k: strip_prefix(v, prefix) for k, v in x.items()}
    if isinstance(x, list):
        return [strip_prefix(v, prefix) for v in x]
    if isinstance(x, str) and x.startswith(prefix):
        return x[len(prefix):]
    return x


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--asm-opt", action="store_true", help="use Vyper's O1 finalizer")
    parser.add_argument("out", type=Path)
    parser.add_argument("cases", type=Path, nargs="+")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    # Resolve every case before the first chdir: the arguments are relative to
    # the starting directory.
    for case in [case.resolve() for case in args.cases]:
        os.chdir(case)  # some names are relative to the working directory
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            frontend, deploy, runtime = compile_witness(
                (case / "main.vy").read_text(), Path("main.vy"),
                FilesystemInputBundle([case]), asm_opt=args.asm_opt)
        text, code = witness_text(strip_prefix(frontend, str(case) + os.sep), deploy, runtime)
        (out / f"{case.name}.json").write_text(text)
        (out / f"{case.name}.hex").write_text(code)

if __name__ == "__main__":
    main()
