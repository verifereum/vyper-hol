"""Capture rare pass inputs from the pinned compiler's own unit tests."""
from __future__ import annotations

import argparse
import ast
import gzip
from contextlib import ExitStack
from pathlib import Path
from textwrap import dedent
from unittest.mock import patch

import vyper.venom as venom
from vyper.compiler.settings import OptimizationLevel, VenomOptimizationFlags
from vyper.venom.analysis import IRAnalysesCache
from vyper.venom.function import IRFunction
from vyper.venom.parser import parse_venom
from vyper.venom.passes import FmpPrunePass, PhiEliminationPass, RevertToAssert

from trace import Trace


def _source(tests: Path, module: str, test: str) -> str:
    tree = ast.parse((tests / module).read_text())
    function = next(item for item in tree.body if isinstance(item, ast.FunctionDef)
                    and item.name == test)
    return next(dedent(node.value) for node in ast.walk(function)
                if isinstance(node, ast.Constant) and isinstance(node.value, str)
                and "main:" in node.value)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vyper_source", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    tests = args.vyper_source / "tests/unit/compiler/venom"
    args.out.mkdir(parents=True, exist_ok=True)

    with ExitStack() as files:
        outputs = [files.enter_context(gzip.open(args.out / name, "wt", compresslevel=1))
                   for name in ("inputs.tsv.gz", "python.tsv.gz", "alternative.tsv.gz")]
        examples = [
            (PhiEliminationPass, "test_phi_elimination.py", "test_phi_elim_loop2"),
            (RevertToAssert, "test_revert_to_assert.py", "test_revert_to_assert"),
        ]
        for pass_type, module, test in examples:
            source = _source(tests, module, test).replace("= source", "= calldataload 0")
            ctx = parse_venom("function main {\n" + source + "\n}")
            func = next(ctx.get_functions())
            Trace(test, *outputs, unit="control").observe(
                func, (pass_type, {}), IRAnalysesCache(func), "control",
            )

        test = "test_fmp_prune_seals_signature_and_callers_see_final_shape"
        ctx = parse_venom(_source(tests, "test_dalloca.py", test))
        flags = VenomOptimizationFlags(level=OptimizationLevel.O2, disable_inlining=True)
        original = venom._run_passes
        trace = Trace(test, *outputs, unit="control")

        def select(func: IRFunction, pipeline: list[venom.PassRunConfig],
                   cache: IRAnalysesCache) -> None:
            for pos, config in enumerate(pipeline, 1):
                if config[0] is FmpPrunePass:
                    trace.observe(func, config, cache, str(pos))
                else:
                    original(func, [config], cache)

        with patch.object(venom, "_run_passes", select):
            venom.run_passes_on(ctx, flags, disable_mem_checks=True)


if __name__ == "__main__":
    main()
