# Getters and module constants

This corpus checks public-getter classification and declaration-order constant
substitution against independently generated Vyper bytecode. It retains nineteen
source fixtures: twelve getter/constant/immutable witnesses, five nested or
transient getter witnesses, one SHA256 initializer witness, and one
nonreentrancy witness awaiting #564.

## Checks

Run the two focused theories:

```sh
holbuild -j4 build evalCompilerGettersConstantsRegressionTheory evalCompilerGettersConstantsParityTheory
```

`evalCompilerGettersConstantsParityTheory` checks both deployment and runtime
frontend acceptance, evaluates the HOL compiler, and proves equality with the
independent deployment/runtime bytes for all eighteen entries in
`parity-fixtures.txt`. The expected bytes come from pinned Python Vyper, never
from HOL. A differing result or `NONE` leaves the equality unproved.

The checked fixtures include public scalars, dynamic arrays, maps, explicit
functions and fallback dispatch, string/address/bytes32/decimal/array constants,
a public constant getter, and an immutable-address getter. The five additional
storage fixtures exercise nested maps, map-to-array values, transient maps,
two-dimensional arrays and map-to-dynamic-array values. They rely on the storage
lowering added by #558; no extra Public-only type exclusions are imposed.

The SHA256 initializer witness checks that a compile-time hash becomes a literal
without adding a runtime precompile call. It reproduces the constant replay and
bytecode discrepancy encountered during validation.

`evalCompilerGettersConstantsRegressionTheory` separately checks source syntax:
explicit entries precede getters, getter ordering and nonreentrancy flags survive,
and constants expand through defaults and bodies of every function category.
These syntax computations alone establish neither bytecode parity nor a general
compiler-correctness theorem. In particular, existing subscript simulation
admissions are outside these concrete bytecode checks.

## Compiler proof coverage

Supported declaration headers admit public storage/transient variables and
hashmaps. External-entry proofs distinguish explicit functions from synthesized
getters and use the checked getter argument/body typing package.

The declaration-header gate accepts module constants. The program gate requires
each folded replacement expression to be a supported pure expression.
Substitution reaches function bodies, defaults, and synthesized public constant
getters. The general replay proof remains conditional, including its restriction
on SHA256 expressions. Public immutable declarations still fail the
supported-header gate.

## Pending nonreentrancy fixture

`g37_pub_nonreentrancy_pragma` remains in `sources/`, `all-fixtures.txt` and the
independent oracle receipt. It is deliberately absent from `parity-fixtures.txt`
until #564 supplies the global transient-lock behavior. Its getter retains the
nonreentrancy flag, but the current complete-unit lowering selects storage locks:
the HOL runtime has 148 bytes, compared with Python's 147, with the first byte
difference at offset 71. The lock operations are `SLOAD(0) == 2` versus
`TLOAD(0) == 1`. Python's output is stable across hash seeds 0 through 7.

No passing parity theorem is claimed for this fixture. Add its assertion and
manifest entry when the prerequisite lands; do not change the independent
expected bytes to encode the current discrepancy.

## Oracle generation

The four `folding/` fixtures use stock Vyper at `VYPER_PIN` (v0.5.0b3) with
experimental codegen, Prague, O1, assembly optimization enabled, and bytecode
metadata disabled. Each fixture has a separate constant-folding check theory.
The `mixed_tuple` and `nested_empty` checks reuse separately proved runtime
lowering and pipeline results. The checks cover exact deploy and runtime parity
for `nested_tuple_list`, `mixed_tuple` and `regular_tuple_return`. For
`nested_empty` the check covers successful compilation and the declared
`uint256` return. In this case the tag keeps `Never` as the zero-capacity array's element type and
emits a different instruction sequence after the inner bounds check.

To reproduce the folding hex and annotated AST, run from the repository root
with an unpatched Vyper install and the versions in `folding/provenance.json`.
The annotated AST exporter adds the typed getter base from that compiler.

```sh
STOCK_PYTHON=/path/to/stock-vyper/bin/python
FOLDING_OUTPUT=$(mktemp -d)
PYTHONPATH="$PWD/tools" PYTHONHASHSEED=0 "$STOCK_PYTHON" - "$FOLDING_OUTPUT" <<'PY' || exit
import json
import re
import sys
from pathlib import Path

import vyper
from vyper.compiler.settings import OptimizationLevel, Settings

from vyper_annotated_ast import install_annotated_ast_export

pin = Path("VYPER_PIN").read_text().strip()
assert len(vyper.__commit__) >= 8 and pin.startswith(vyper.__commit__)
install_annotated_ast_export()
output = Path(sys.argv[1])
settings = Settings(optimize=OptimizationLevel.O1, evm_version="prague",
                    experimental_codegen=True)
for source in sorted(Path("bytecode/getters-constants/folding").glob("*.vy")):
    result = vyper.compile_code(
        source.read_text(), settings=settings, no_bytecode_metadata=True,
        output_formats=("bytecode", "bytecode_runtime", "annotated_ast_dict"))
    deploy = result["bytecode"].removeprefix("0x")
    runtime = result["bytecode_runtime"].removeprefix("0x")
    (output / f"{source.stem}.hex").write_text(f"deploy={deploy}\nruntime={runtime}\n")
    annotated = result["annotated_ast_dict"]
    normalized = False
    for decl in annotated["ast"]["body"]:
        if "getter_base" in decl:
            # Store synthetic getter nodes with the fixture's local source ID.
            getter = json.dumps(decl["getter_base"], sort_keys=True)
            decl["getter_base"] = json.loads(re.sub(
                r'("src": "[0-9]+:[0-9]+:)-1"', r'\g<1>0"', getter))
            normalized = True
    (output / f"{source.stem}.json").write_text(
        json.dumps(annotated) + ("\n" if normalized else ""))
PY
for fixture in "$FOLDING_OUTPUT"/*; do
  cmp "$fixture" "bytecode/getters-constants/folding/${fixture##*/}" || exit
done
```

`all-fixtures.txt` lists every source, including the pending witness. The retained
`oracle/` files contain annotated AST/layout, deployment/runtime hex and a SHA256
provenance receipt generated with Vyper at `VYPER_PIN`, Python 3.11.11 and hash
seed 0. The generator verifies the imported commit, Python version, installation
root, Prague support, and agreement of the NONE/O1 Venom pipelines. NONE disables
the final assembly optimizer and matches the HOL identity finalizer.

Use the patched Vyper environment from
[`python-o1-bytecode-fixtures --install`](../README.md). Run this from the
repository root.

```sh
CORPUS=bytecode/getters-constants
export PINNED_PYTHON=/path/to/pinned/environment/bin/python
export PINNED_INSTALL_ROOT=/path/to/pinned/installation
export EXPECTED_PYTHON=3.11.11
export GENERATOR_UV=0.10.11
PYTHONHASHSEED=0 "$PINNED_PYTHON" bytecode/python_o1_bytecode_oracle.py \
  --expected-commit "$(cat VYPER_PIN)" \
  --expected-python "$EXPECTED_PYTHON" --generator-uv "$GENERATOR_UV" \
  --expected-install-root "$PINNED_INSTALL_ROOT" \
  --sources "$CORPUS/sources" --fixture-manifest "$CORPUS/all-fixtures.txt" \
  --frontend --output "$CORPUS/oracle"
```

The sources path must be relative so exported JSON contains no machine paths.
Review the generated receipt and source/output hashes, then build the two
focused theories. Do not alter JSON after generation without regenerating its
receipt. This corpus does not replace the larger residual matrix in #565 or
claim that unrelated prerequisite defects have been repaired.
