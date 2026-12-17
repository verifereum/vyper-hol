# Native bytecode parity runner

## Overview

The runner checks that `compile_vyper` produces exactly the deployment and
runtime bytes of the pinned Python compiler. It covers the 101 fixtures in
`../python-o1-no-asm-opt/`, the same fixtures in `../python-o1-asm-opt/`, and
the witnessed fixtures of each feature suite
(`abi-codegen`, `builtin-forms`, `conversions`, `ctor-locals`,
`custom-errors`, `external-calls`, `for-iterables`, `immutables`,
`internal-defaults`, `internal-frames`, `internal-labels`, `memory-stores`, `name-collisions`,
`phi-pointers`, `raw-calls`, `slice-buffers`, `upstream-fixes`). A suite's program is read from its
`oracle/<name>.json` (the annotated AST and storage layout Python compiled) and
compared with `oracle/<name>.hex`; the generator theory fails unless the HOL
checker accepts that program in runtime and deployment mode. Membership in the
supported programs is not checked. The `python-o1-asm-opt` fixtures compile
with `asm_opt_finalizer`, the model of Python's final assembly optimizer; all
others with `K SOME`. The optimizer's rule branches that no fixture reaches are
checked against Python's results in `venom/codegen/proofs/asmOptimizerChecksScript.sml`.

The equations `EVAL` uses for `compile_vyper` are printed by EmitML and compiled
as Standard ML. The result is trusted rather than kernel-checked. All 101
original fixtures run in about half a second. CI's `native-parity` job runs
every suite.

## Files

- `compilerNativeEmitScript.sml`: the generator, a theory script that
  produces no theorems. It writes `compilerNativeML.sml` (a holbuild extra
  output, not checked in).
- `compilerNativeRuntime.sml`: native implementations of the HOL primitives
  the generated code calls (numbers, integers, words, characters, finite
  maps, sets).
- `compilerNativeRuntimeTest.sml`: checks of those primitives against their
  HOL definitions (`poly --script compilerNativeRuntimeTest.sml` in this
  directory).
- `compilerNativeParity.sml`: the runner. It compiles each fixture natively
  and compares the bytes with its oracle file.
- `bytecode_parity_native.mlb`, `compilerNativeMLtonMain.sml`: the MLton
  build of the runner.
- `compilerNativeJson.sml`, `bytecode_parity_json.mlb`,
  `compilerNativeJsonMLtonMain.sml`: the runner for programs given as
  annotated-AST JSON (below).
- `check_programs.sml`: runs `check_contract` on such programs, for
  `tools/bytecode_fuzz.py`.
- `decodePinOrderScript.sml`, `bytecode_parity_json_pindecode.mlb`,
  `compilerNativePinDecode*.sml`: the swapped-decoder runner (below).

## Use

```sh
holbuild build --skip-checkpoints --skip-proof-steps compilerNativeEmitTheory
holbuild executable bytecode_parity_native
cd bytecode
./native/bytecode_parity_native.exe .                    # every fixture
./native/bytecode_parity_native.exe . conversions        # one suite
./native/bytecode_parity_native.exe . python-o1-no-asm-opt/add_arg.hex   # one fixture
```

The usage is `bytecode_parity_native.exe BYTECODE_DIR [PATH ...]`. A fixture is
named by its `.hex` path under `BYTECODE_DIR`, such as
`conversions/oracle/bys16_to_dec.hex`. A `PATH` selects the fixtures at or
under it; with none, every fixture runs.

Each fixture prints `PASS` or `FAIL` with its time. The exit status is
non-zero unless every selected fixture matches. A requested path without a
compiled-in fixture also fails, as does a `.hex` file in the directory of a
selected fixture that has no fixture. The exception is the fixtures listed in
[`pending-5127-port.md`](../pending-5127-port.md), which run only when their
own path is requested until their port lands.

The fixtures in `decoder_divergent` there are expected to compile and to
differ from the oracle: they print `PASS` when they differ, and `FAIL` if one
matches, so a resolved entry gets removed (see
`../pending-bounded-decode-guards.md`).

Run the `build` step first: the executable compiles `compilerNativeML.sml`,
which the generator theory writes as an extra output rather than a declared
source.

The `compiler` job in `.github/workflows/holbuild.yml` builds and runs this
check after the witness dependencies. Any fixture failure fails the job.
It runs the retained main corpus; the other suites' `parity-fixtures.txt`
lists are inputs for separate checks, not this runner's compiled-in programs.

`holbuild executable` reuses the theories built with `--skip-proof-steps`;
it does not recheck their proof steps.

The same sources also build with MLton (it needs the GMP headers), after the
generator has run. From this directory:

```sh
mlton -inline 300 -output bytecode_parity_native.mlton bytecode_parity_native.mlb
```

On an arm64 machine, with all 101 fixtures, this binary ran in 0.37 s
against 0.42 s for the Poly/ML one. It took 42 s and 1.7 GB to compile;
Poly/ML takes 6 s. MLton's default inlining gives 0.45 s, and a higher
threshold gains nothing more.

## Programs from annotated-AST JSON

`bytecode_parity_json.exe` compiles programs read at run time instead of
compiled-in fixtures. It reads a directory of `<name>.json` files with their
matching `<name>.hex` oracles. Export the annotated AST and layout with
[`tools/vyper_annotated_ast.py`](../../tools/vyper_annotated_ast.py) using the
pinned Vyper environment. Python tools can use `PinnedVyper.annotated_ast_command()`
from [`tools/pinned_vyper.py`](../../tools/pinned_vyper.py). The exporter includes
the `getter_base` field required for public array constants. Run
[`tests/sanitize_check_contract_json.py`](../../tests/sanitize_check_contract_json.py)
on the export to merge the two JSON objects into one `<name>.json` fixture.

```sh
python3 tools/build_native_json_parity.py   # from the repository root
bytecode/native/bytecode_parity_json.exe bytecode/memory-stores/oracle
bytecode/native/bytecode_parity_json.exe DIR NAME...   # some fixtures
```

Each fixture prints `PASS`, `FAIL` (the bytes differ, the compiler returned
`NONE`, or it stopped), or `REJECT` (the frontend could not decode or
rejected the program). A single-module fixture that reaches the compiler
also prints `sp=T` or `sp=F`: whether the program is in `supported_program`
and `supported_program_deploy`. A fixture of several modules (a linked
unit) prints `sp=F modules=N` without evaluating them, since
`supported_program` is over one module. The exit status is non-zero unless every
fixture passes. With `NATIVE_PARITY_DUMP=<dir>`, the native bytes of each
compiled fixture are written to `<dir>/<name>.hex`; `<dir>` must not be `DIR`.

The default uses the `K SOME` finalizer for `-O none` oracles.
`NATIVE_PARITY_SELECTOR=asm-opt` uses `asm_opt_finalizer` for `-O1` oracles
with either a single module or a linked unit.
`NATIVE_PARITY_SELECTOR=sparse` compiles a single module with
`compile_vyper_dispatch_for_testing Sparse` (`dispatchForTestingScript.sml`)
instead: the runtime selector is the sparse jump table the pinned Vyper emits
at O2 for more than 3 external functions, with the pin's bucket count, and
everything else is as in `compile_vyper`, which `compile_vyper` itself never
does (`lowering_policy_ok` admits only the linear selector). Programs with
external functions with default arguments, and linked units, fail in that
mode. Fixtures listed in
`../pending-5127-port.md` fail until their port lands; to check only the
fixtures in parity, pass the names in the suite's `parity-fixtures.txt`.

## The swapped-decoder check

The HOL decoder bounds-checks before it loads, where the pinned compiler
loads first (`../pending-bounded-decode-guards.md`; Vyper advisory
[GHSA-mjxq-g4r3-cvjf](https://github.com/vyperlang/vyper/security/advisories/GHSA-mjxq-g4r3-cvjf)).
That difference excuses the `decoder_divergent` fixtures and the
`decode-guards` rows of `export-known-mismatches.txt` from parity. The
swapped-decoder runner checks that the decoder is their only difference: its
compiler is the one above with only the decoder swapped for a test-only,
unproved copy that decodes as the pinned compiler does
(`decodePinOrderScript.sml`), and every one of them must match the oracle's
bytes exactly. CI runs it in the `export-parity`
job.

The generator writes this compiler as `compilerNativePinDecodeML.sml`, with
`compile_abi_decode_to_buf` and `lower_abi_decode` emitted as the copy's
`pin_order_decode_entry` and `pin_order_lower_abi_decode`; nothing proved
uses the copy. The copy records an MD5 fingerprint of the main
definitions it replaces, which the generator prints (`main decoder
fingerprint:`); when main's decoder changes, the runner refuses to run until
the copy is redone and its fingerprint updated.

```sh
python3 tools/build_native_json_parity.py --pin-decode   # from the repository root
bytecode/native/bytecode_parity_json_pindecode.exe --fixtures bytecode
PYTHONHASHSEED=0 VENV/bin/python -P -s tools/native_export_parity.py \
    tests/vyper-test-exports WORKDIR --decoder-swapped
```

Given other arguments, the runner works as `bytecode_parity_json.exe`.

`compilerNativeJson.sml` does natively what the witness theories do by
`EVAL` in `vyperCheckContractFrontendLib.prepare_check_input` and
`memoryStoreWitnessLib.program`. It doesn't run `check_contract`;
`check_programs.sml` does that by `EVAL` through the staged script runner.
The steps:

- decode the JSON with `JsonASTDecodeFn (JsonImportCV)`;
- translate it with the cv-translated `translate_annotated_ast` that
  `vyperTestEmitTheory` emits;
- drop empty interface sources;
- annotate storage slots and compile: one remaining module with
  `annotate_sources_slots` and `compile_vyper`; several with
  `annotate_sources_slots_mods`, which also takes the translation's layout
  import map, and `compile_vyper_mods` with the translation's exports.

The generator exports entry points for this, next to `compile`:
`annotate_sources_slots`, applied to cv_typeLib's `to_` functions for the
layout and the translated sources; `annotate_sources_slots_mods`, which
also decodes the layout import map; `compile_mods` and `compile_mods_asm_opt`,
which both decode the exports before calling `compile_vyper_mods`;
`compile_asm_opt`, the single-module assembly optimization entry;
`supported`, the two predicates behind `sp=`; and the
cv constructors, so that the frontend's cv values can be rebuilt as the
compiler's.

The build uses `polyc`, not holbuild, because the emitted frontend lives in
the hidden `tests/.emit/` directory, which holbuild doesn't scan.
`bytecode_parity_json.mlb` lists the sources in order. Without
`--no-holbuild`, the script first builds `compilerNativeEmitTheory` and
`vyperTestEmitTheory`.

`tools/native_export_parity.py` runs it over every contract the upstream
Vyper test exports (`tools/vyper_test_exports.py`) deploy at the oracle's
profile, a deployment of several source files with the files the export
recorded. A program that keeps several modules once empty interface sources
are dropped (user modules, or a built-in module such as `math`) compiles as
a linked unit and prints `sp=F modules=N`.
The exported bytes carry metadata, constructor
arguments and immutables, so it compiles each contract again with the patched
pinned Vyper, as the witness suites are compiled (no metadata, Venom,
`-O none`, prague), and compares against those bytes. A mismatch on a
program in `supported_program`, or on a linked unit, fails the check unless
`export-known-mismatches.txt` lists it with its cause; CI's `export-parity`
job runs it on every PR and keeps the per-contract report. With
`--selector sparse` it compares the sparse selector instead: the pinned
Vyper's Venom codegen is made to choose its selector as at O2 (by replacing
its own binding of `_opt_lowering_only_ir`, no patch; still `-O none`), the
runner gets `NATIVE_PARITY_SELECTOR=sparse`, contracts where the pin keeps
its linear selector are reported `linear`, and the known list is not read.
No CI job runs that mode.

`tools/bytecode_fuzz.py` uses this runner too, nightly in
`.github/workflows/bytecode-fuzz.yml`. It generates random programs,
exports each one with the pinned compiler as the witness suites do, and
compares the result. Programs that `check_programs.sml` rejects are counted
as `checker-gap`, and byte mismatches on programs outside
`supported_program` as `outside`; neither is a divergence or fails the run.
With `--minimize`, it also reduces each divergence to `<name>.min.vy`.

## What the generator exports

It starts from the entry points (`compile_vyper (K SOME) (o1_policy
all_capabilities)`, `compile_vyper_mods` and the others above) and the
fixture programs. From there it follows the constants of `EVAL`'s default
compset (every rule is a theorem):
about 1700 constants and 107 datatypes. For each constant it takes the
compset's rewrite rules that read as definitions: an unconditional equation
whose left side applies the constant to variables, constructors and literals.

The rest of the pipeline makes those equations printable and executable in
Standard ML:

- **Equation choice.** When a constant's compset rules are not all of that
  form, its stored definition is used instead. Examples are numeral patterns
  such as `TAKE`'s `NUMERAL (BIT1 n)` and side conditions. Without this
  switch the function would be partial in ML.
- **CV decoding.** The `to_` functions call `cv_fst` and `cv_snd`, which
  aren't in `EVAL`'s compset, so their definitions are given explicitly. The
  width-polymorphic `to_word` is rewritten into its callers as
  `n2w (c2n v)`, so each `n2w` gets a concrete width.
- **Patterns.** Patterns on `SUC` become a guard, because natives are
  arbitrary-precision integers.
- **Strings.** HOL's `string` is `char list`; here it is the ML `string`
  type, so names compare as strings rather than as lists.
  - `CONS` and `case` on a string become `hn_scons` and `hn_scase`.
  - A polymorphic list function used at `char` gets its arguments and result
    converted with `String.explode`/`String.implode`.
  - Clauses that take a string apart in their pattern (TFL completes a
    pattern like `"code"` into one clause per character) have no ML pattern.
    They become one final clause that tests each in turn with `case`
    expressions. Every clause is a theorem, so the order of the tests does
    not matter.
- **Record literals.** `<| f := v; ... |>` is a chain of updates on `ARB`;
  it becomes a constructor application.
- **Parentheses.** Nested `case` and `fn` expressions that end a case arm
  are wrapped so that EmitML prints parentheses. Without them a following
  arm would parse as part of the nested expression.
- **Strict evaluation.** Native code is strict where `EVAL` is not.
  - `EVAL` can carry a quantified condition or an `ARB` placeholder
    unevaluated in a value it later discards. Native code would have to
    evaluate it.
  - So the generator rewrites with proved restatements. `FDOM m SUBSET s`
    becomes `FEVERY`, and bounded quantifiers become `EXISTS`/`EVERY`. A
    proved computable equation covers `lower_dload_invalidates_layout`.
  - Any `ARB` left becomes a default value of its type.
  - A quantifier still left at run time raises `Stuck` and names its
    definition.

## Trust

Mismatches and failures are reliable: a `FAIL` means the native compiler
disagreed with the oracle or stopped. A `PASS` relies on:

- EmitML printing the equations faithfully;
- the runtime implementing each primitive as its HOL definition;
- the approximations below.

The approximations:

- Finite maps keep distinct keys and newest-first binding order. Maps keyed by
  strings, numbers, or string/number pairs use an index. Other keys use
  association lists. Direct map equality is extensional (`hn_fmap_eq`).
  Equality inside records, lists, options, or other containing types also
  observes binding order, so HOL-equal maps with different binding orders
  compare unequal there.
- `ARB` is a fixed default value; in HOL it is unspecified.
- Runtime functions replace these definitions, computing the same result:
  - `o_f`, mapping values while preserving keys and binding order in both map representations;
  - `EL`, `LENGTH` and `GENLIST`, with ML lists and ints;
  - `APPEND`, `LENGTH` and `FLAT` at `char`, with the ML string functions;
  - `list_subset`, `ALL_DISTINCT` and `nub` at `string` and `num` elements,
    by sorting instead of pairwise `MEM`.
- Natives are total where `EVAL` might stop. For example, `hn_fmap_eq`
  decides map equality that `EVAL` may leave unevaluated.

For these reasons a pass is trusted evidence of parity, not a kernel-checked
proof.
