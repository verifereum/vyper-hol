# Vyper-HOL
Formal semantics for the [Vyper](https://vyperlang.org) programming language for [Ethereum](https://ethereum.org) in the [HOL4 theorem prover](https://hol-theorem-prover.org).

This work is part of the ongoing [Verifereum](https://verifereum.org) project building formal specifications and infrastructure for formal verification of Ethereum applications. Vyper is a compelling choice of programming language for secure smart contracts because of its clean design and focus on simplicity and readability. Formal semantics for Vyper, as pursued here, serves as a rigorous precise mathematical specification of the language and as an essential requirement for building a formally verified compiler from Vyper to EVM (Ethereum virtual machine) bytecode (and/or formally verifying the official Vyper compiler).

Initial development for the subset of Vyper covered here was supported by Grant ID FY25-1892 from the Ethereum Foundation's [Ecosystem Support Program](https://esp.ethereum.foundation). The project is active and evolving, with ongoing work to expand coverage and improve the toolchain.

## Contents

This repository contains a _formal_ and _executable_ definition of a subset of the semantics of Vyper, expressed as a _definitional interpreter_ in higher-order logic. This means we have defined an interpreter for Vyper programs as a mathematical function in logic, which can be executed and about which we can also prove theorems.

The work is presented as HOL4 theories: each theory, e.g. `vyperAST`, is implemented in a script file, e.g. `vyperASTScript.sml`.
These script files are intended to be read as a formal specification of Vyper (or at least the subset we have formalised so far), in addition to being executable by the HOL4 theorem prover to build the logical definitions and theories described.

The main function for executing Vyper statements is `eval_stmts` defined in `vyperInterpreter` (specifically `evaluate_def`). Top-level entry points are `load_contract` and `call_external`, defined in the same theory. Examples of calling these functions and executing the interpreter can be found in `vyperTestRunner`, which defines functions such as `run_call` used in evaluating the formal semantics on the Vyper language test suite.

The interpreter operates on abstract syntax (defined in `vyperAST`) and an evaluation state (`evaluation_state`, defined in `vyperState`) representing the mutable EVM state. Top-level entry-points use an `abstract_machine` wrapper (defined in `vyperInterpreter`) that packages the evaluation state with contract source code and other static data.

## Repository Structure

The repository is organised into the following directories:

- **`syntax/`** — Vyper abstract syntax tree definitions
- **`frontend/`** — JSON import and translation into the core AST
- **`semantics/`** — Vyper semantics, organised across several theories covering values and types, value-level operations, storage encoding, ABI encoding, evaluation context and builtins, interpreter state and monad, and the definitional interpreter itself
  - **`semantics/cv/`** — A CPS/small-step version of the interpreter, proved equivalent to it, that makes the semantics executable with `cv_eval`
  - **`semantics/type/`** — The static type system (`vyperTypeSystem`) and the contract checker (`check_contract` in `vyperTypeContract`), with its kernel-checked evaluator `vyperCheckContractLib`
  - **`semantics/prop/`** — Properties of the semantics (type soundness, scope and state preservation, frames, etc.)
    - **`semantics/prop/abi/`** — Typing of source values against the ABI
- **`tests/`** — Test infrastructure and generated test scripts from the Vyper test suite
- **`lowering/`** — Vyper-to-Venom IR compiler definition and correctness proofs
- **`venom/`** — Venom IR semantics and compiler pass proofs
  - **`venom/passes/`** — Individual compiler passes
- **`bytecode/`** — Bytecode parity checks of the compiler definition against the pinned Vyper compiler

We describe the main contents and notable features below.

### Syntax (`syntax/`)

The abstract syntax tree (AST) for Vyper is defined in `vyperAST`. The main datatypes are `expr` for expressions, `stmt` for statements, and `toplevel` for top-level declarations. This definition of Vyper's syntax is intended for use _after_ parsing, type-checking, constant and module inlining, and any other front-end elaboration done to user-written sources. As such, the syntax includes hints used by the interpreter, e.g., the `concat()` builtin is represented syntactically as `Concat n` where `n` is the type-inferrable maximum length of the result.

We syntactically restrict the targets for assignment statements/expressions, using the `assignment_target` type which can be seen as a restriction of the expression syntax to only variables (`x`), subscripting (`x[3]`), and attribute selection (`x.y`) with arbitrary nesting. This in particular also applies to the `append` and `pop` builtin functions on arrays, which are stateful (mutating) operations that we treat as assignments.

Interface declarations (`InterfaceDecl`) are included in the AST, with interface function signatures parsed from JSON and stored in the interpreter's type environment. This enables resolution of external calls to interface-typed targets. Module imports and exports are handled by the JSON frontend/translation layer, and expressions carry `source_id` information to identify which module they belong to.

### Semantics (`semantics/`)

The formal semantics for Vyper is defined across several theories in `semantics/`. The top-level entry-points are `load_contract` (for running a contract-deployment transaction given the Vyper source code of the contract), and `call_external` (for calling an external function of an already-deployed contract). These entry-points use the `eval_stmts` function defined in `evaluate_def` for interpreting Vyper code. These functions operate on Vyper values; see the test infrastructure below for how to wrap these calls with encoding/decoding to ABI-encoded bytes.

`load_contract` is a Vyper-level deployment abstraction rather than a model of the EVM `CREATE` or `CREATE2` instructions. Its transaction supplies the target address directly, and successful deployment installs Vyper sources and exports. In contrast, Verifereum's EVM creation semantics derives the created address, updates creator and created-account nonces, executes init code, and installs runtime bytecode. Relating these two boundaries is an obligation of the Vyper-to-EVM compiler-correctness development. Vyper-level constructor value transfer is not omitted: it uses the ordinary external-function call path, retaining the updated accounts on success and rolling back to the input abstract machine on failure. A contract without an explicit `__init__` is represented by a synthetic empty payable constructor returned by `lookup_function`; it therefore follows the same path, including constant evaluation and deployment value transfer.

The semantics is organised into layers:
- **Values and types** — runtime values (`value`), type representations (`type_value`), and operations on values such as arithmetic, comparisons, conversions, and array manipulation.
- **Storage** — encoding and decoding of Vyper values to/from EVM storage slots, and hashmap slot computation using Keccak256.
- **ABI** — conversions between Vyper types and the standard [Contract ABI](https://docs.soliditylang.org/en/latest/abi-spec.html) encoding, used for encoding/decoding call data and return values. This defers to the ABI encoder/decoder in Verifereum for conversions to/from raw bytes.
- **Evaluation context** — the non-stateful environment for the interpreter, containing the transaction information, source code of existing contracts, and semantics for builtins that depend on this context (e.g., `msg.sender`, `block.number`, `ecrecover`).
- **Interpreter state** — the stateful machinery for the interpreter, including a state-exception monad, the mutable state (EVM accounts, variable scopes, immutables, logs, transient storage), and operations for reading/writing storage, variables, and globals. Assignment to nested targets (e.g., `x[3].n = 9`) is also handled at this level.
- **Interpreter** — the main definitional interpreter (`evaluate_def`), function lookup and calling conventions, the termination proof, and the top-level entry-points.
- **Type checking** — the static type system (`vyperTypeSystem`, including `well_typed_expr`) and the contract checker (`check_contract` in `vyperTypeContract`), in `semantics/type/`.

The logical contract type checker can be evaluated on closed direct inputs, compiler JSON, or deployment traces using a reusable kernel-checked SML API. See the [contract checker evaluator guide](docs/check-contract-evaluator.md) for its trust model, interfaces, examples, and fixture-generation procedure.

Explicit `abi_decode`, calldata argument decoding, and external-call returndata
decoding ignore unused bytes after dynamic `Bytes` and `String` values. Length,
shape, scalar, fixed-bytes padding, and applicable Vyper bounds remain checked.
Returndata is still capped at the expected type's ABI size bound before decoding.
Canonical ABI encoding is unchanged.

`==` and `!=` on `String` and dynamic `Bytes[N]` values compare their
Keccak-256 digests, as compiled Vyper does; fixed-size `bytesM` values compare
directly. Hashmap slots are Keccak-derived too. So two distinct values whose
digests collide compare equal, or share a slot. The semantics does not assume
that no such collision happens: a proof about a contract that relies on
distinct bytestrings comparing unequal, or on distinct hashmap keys being
separate, must establish that no collision occurs for the values in that run.

The interpreter is written in a state-exception monad. Exceptions are used for semantic errors (e.g., looking up a variable that was not bound), legitimate runtime exceptions (e.g., failed assertions), and control flow for internal function calls and loops (`return`, `break`, `continue`).

Termination is proved for the interpreter, validating Vyper's design as a total language (this does not rely on gas consumption, which is invisible at the Vyper source level). The termination argument uses the facts that internal function calls cannot recurse (even indirectly) and that all loops have an explicit (syntactic) bound.

External calls (`staticcall` and `extcall`) are implemented by deferring to the low-level EVM execution defined in Verifereum. This makes termination straightforward since the interpreter is not recursive for external calls; termination depends on gas consumption (and this being sufficient has already been proven in Verifereum). The interpreter also supports module imports, with internal function calls across modules tracked via `source_id`, and `@deploy` functions callable during contract deployment.

Contract-creation builtins (`raw_create`, `create_copy_of`, `create_from_blueprint`, and minimal proxies) execute their initcode through Verifereum. Successful creation deposits the returned runtime code and retains constructor state and logs; failed creation restores the pre-endowment account state while retaining the creator nonce increment. The constructor sees a separate original-account snapshot in which its new address is empty, while the live account already has the creation nonce. Constructor `SELFDESTRUCT` therefore queues the new address for deletion at the successful transaction boundary, not during initcode execution. Constructor `REVERT` bytes are propagated when `revert_on_failure` is enabled. The test runner initializes source-deployed and blueprint accounts with nonce one, matching the EVM state visible to subsequent `CREATE` instructions.

A continuation-passing (small-step) version of the interpreter is also defined and proved equivalent to the big-step version. Its main purpose is to facilitate efficient execution via HOL4's `cv_compute` mechanism.

Custom errors are represented as source-qualified declarations with typed
parameters.  Raises resolve against the loaded module, order positional or
keyword arguments by the declaration, evaluate them left-to-right exactly
once, and revert with the four-byte canonical-signature selector followed by
the existing ABI tuple encoding.  Recursive and continuation-passing execution
share the same `RevertData` payload and ordinary transaction rollback path.


Properties of the semantics — such as scope preservation and state preservation — are proved in `semantics/prop/`.

### Tests (`tests/`)

The test infrastructure defines functions for re-running execution traces from the Vyper test suite using the definitional interpreter. The main entry-point is the `run_test` function defined in `vyperTestRunner`. Machinery for decoding exported JSON test files is defined in the `vyperTestLib` library; the generated test scripts are in `tests/generated/`.

The decoding of JSON into our AST type is somewhat ad-hoc, in part because the JSON format is not fully specified. In future work, we might formalise more of the front-end or elaboration process, including parsing and type-checking, so that we can run source code directly. For now, we rely on an external front-end (e.g., as used in Vyper's test export process) and decode its output to construct terms in our formal syntax. Compiler-folded `method_id` keyword values are retained when decoding `_abi_encode`, preserving selector-prefixed calldata in source replays.

The pinned `functional/codegen/features/test_custom_errors.json` export is part
of execution replay.  Its 14 trace-bearing items (28 direct traces) cover bare,
positional, keyword, assertion, and dynamic-string custom errors on both
backends.  The separate `functional/syntax/test_custom_errors.json` contains
four compiler/frontend-only items and no execution traces: two expected
`StructureException` cases for using an error as an expression or log, and two
accepted declarations whose parameter is named `address`.  They remain outside
the execution replay harness and are not counted as runtime passes.


## Current Limitations

The formal semantics covers the core Vyper language including external calls (`staticcall`, `extcall`), reentrancy protection (`@nonreentrant`), `raw_call`, contract creation builtins, transient storage, and module imports. The main limitation is the **front-end**: there is no formal parser (we operate on abstract syntax exported as JSON, [#46](https://github.com/verifereum/vyper-hol/issues/46)). A small number of minor features remain unimplemented, including `print`. `msg.gas`/`msg.mana` read values from a gas-reading oracle rather than a gas model ([#98](https://github.com/verifereum/vyper-hol/issues/98)).

## Outcomes and Next Steps

The main outcomes of this work so far are:
- We have defined a formal executable specification of a subset of Vyper in higher-order logic,
- which passes the `functional/codegen` section of the Vyper language test suite, modulo the minor exclusions listed above.

Passing a substantial portion of the official test suite means our formal semantics is a solid foundation for future work on formal verification for Vyper including both proving properties about the language and producing a verified compiler and other verified tools. In addition to the test executions, we have proved a number of properties about the semantics, including totality of the language (the interpreter always terminates), scope and state preservation properties for the evaluator (in `semantics/prop/`), and correctness proofs for several Venom IR compiler passes (in `venom/passes/`). The `lowering/` directory contains a Vyper-to-Venom IR compiler definition with end-to-end correctness proofs in progress.

It should also be noted that the export of the test suite in a format consumable by others was motivated in part by this project.

Next steps include formalising the front-end (parsing and full type-checking), proving safety properties about the language ([#90](https://github.com/verifereum/vyper-hol/issues/90)), and continuing work on verifying the Vyper compiler. For a live roadmap and current tasks, see the [issue tracker](https://github.com/verifereum/vyper-hol/issues).

## Dependencies and How to Run

This work is developed in the [HOL4 theorem prover](https://hol-theorem-prover.org), and makes use of the Ethereum Virtual Machine (EVM) formalisation in the [Verifereum](https://verifereum.org) project, and the test suite for the [Vyper language](https://vyperlang.org) from [its repository](https://github.com/vyperlang/vyper).

The project is built with [`holbuild`](https://github.com/charles-cooper/holbuild). The repository's `holproject.toml` is the source of truth for the project configuration and pinned HOL dependencies, including the compatible [Verifereum](https://github.com/verifereum/verifereum) revision. Vyper functional tests are generated from the upstream commit pinned in [`VYPER_PIN`](VYPER_PIN). The CI workflow (`.github/workflows/holbuild.yml`) is the recommended reference for the exact automated build.

CI pins `holbuild-ref: v0.14.77` in `.github/actions/setup-holbuild-project/action.yml`, shared by its build and test jobs. Update that input to upgrade CI; `minimum_version` in `holproject.toml` is the compatibility floor.

For a local build, install `holbuild` v0.14.59 or newer (`minimum_version` in `holproject.toml`) and run:

```bash
holbuild buildhol
holbuild -j"$(nproc)" build
```

`holbuild buildhol` builds and caches the HOL toolchain and project dependencies specified by `holproject.toml`.

Release instructions, including the prebuilt holbuild archive artefact, are in [docs/release.md](docs/release.md).

### Frontend CV translation and benchmark

The test importer keeps `EVAL`, which was faster on all measured fixtures.
The frontend is total, so `cv_eval` returns an unconditional translation
equality for every annotated AST. The opt-in benchmark checks exact RHS parity:

```bash
holbuild -j1 build --force=theory --skip-checkpoints --no-cache jsonFrontendCVBenchmarkTheory
```

### Native JSON semantics runner

The EmitML runner executes CV-translated Vyper semantics on exported JSON traces.
With `holbuild` v0.14.59 or newer, MLton, and Python 3 on `PATH`:

```bash
./tools/demo_run_test.sh
```

The demo builds `tests/.emit/run-test` and compares exact native/HOL encoded
inputs and results for thirty-two cases across six fixtures, plus a passing
stdin trace. The fixtures include intentional output, revert, deployment-nonce,
address, checkpoint, dispatch, and unexpected-internal-error mismatches.
Real py-evm captures cover a source deployment
and a call with nonzero persistent/transient storage and a log, plus EOA,
self-transfer, insufficient-balance, and raw-fallback message calls.
Before writing parity expectations, the kernel smoke requires both prepared
and replayed case names to equal the expected names in order. Missing,
extra, duplicate, or reordered cases therefore fail rather than allowing an
empty or incomplete comparison to pass.

Boundary regressions cover block-hash keys and ABI type dimensions beyond
signed 32-bit range using arbitrary-precision integers. Byte decoding preserves
the pinned importer's bounded, chunk-dependent handling of repeated lowercase
`0x` prefixes rather than stripping them recursively; AST hex decoding retains
its separate single-prefix rule.

`state_checkpoint` traces compare complete sparse account balances, nonces,
persistent and transient storage, ordered committed logs, and independently
computed runtime code. Code installed from the trace for interpreted source and
blueprint deployments is an input, not an independently verified result: only
its code field is excluded at those addresses. Their account presence, balance,
nonce and storage remain checked; raw-deployment and other EVM-computed code
remain compared. `checkpoint_code_provenance.json` checks this distinction with
altered source code, a source nonce mismatch, and a raw code mismatch.

Zero slots equal absent slots; fully empty accounts equal absence. The decoder
rejects duplicate object members and account/slot keys, out-of-range words,
malformed addresses, and malformed byte/topic hex. These checks do not add gas
or temporary-memory coverage; old traces without checkpoints retain only their
original checks.

The `checkpoint_source_state.json` and `checkpoint_message_calls.json` smoke
fixtures were originally captured with the external `fuzzing` producer and
py-evm `0.12.1b1` on Prague. The former was captured with Vyper at `577d2534`.
Its negative control changes only the final expected persistent-storage value.
The latter uses the same snapshot/export adapter for real EVM message calls.
Replay treats calls as messages inside the fixture transaction: no sender
nonce increment, and empty calldata still executes a raw-deployed target's fallback.

`checkpoint_raw_init_transient.json` captures initcode TSTORE, a second
constructor reading it through a nested call, failed-constructor rollback, and
reads before/after an explicit transient clear. Its negative control changes
the first expected transient value. Raw deployment preserves these slots until
an explicit reset. Corrected message-call routing and raw-deployment transient
threading affect existing traces too, not only traces containing checkpoints.

`checkpoint_raw_underfunded.json` captures an unaffordable raw endowment between
a state-seeding deployment and an exactly affordable deployment. The failed
creation consumes its nonce without changing balances, storage, transient state
or committed logs. Controls alter the expected nonce, claim unexpected success,
and override recorded gas-price metadata while retaining the direct helper's
fee-free, zero-`GASPRICE` execution. Raw deployment always uses gas price zero
and charges no fees, matching that helper; this also applies to existing traces.

```bash
# Build only; add --smoke for native/HOL parity checks:
python3 tools/emit_run_test.py
# Exporter JSON containing named tests and setup fixtures:
tests/.emit/run-test tests/fixtures/run_test_json/basic.json
# A deployment/call trace array from stdin:
tests/.emit/run-test < traces.json
```

Each case produces one JSON line with `name`, `status`, and, on failure, `error`.
Exit status is 0 when all cases pass, or 1 for a failed case or import error;
import errors go to stderr. `{}` is rejected as containing no tests; `[]`
executes an empty trace successfully. `--dump-input [export.json]` exposes
diagnostic CV input/result encodings.

Native execution is a trusted regression check, not a kernel proof.
`vyperJsonReplayLib.replay_file` provides kernel-checked replay. The CV frontend
translation has no preconditions, so the native executable runs the same
translation for every input the JSON decoder accepts. CI builds the frontend,
emitter, and kernel replay smoke theories; native MLton compilation is an
explicit local step.

### Full-state differential fuzzing

`tools/bytecode_state_fuzz.py` captures full-state checkpoints from unmodified
Vyper at `VYPER_PIN` and compares them through `tests/.emit/run-test`, without the
external `fuzzing` project. It shares `tools/bytecode_program.py` with the
bytecode-parity driver: identical seeds produce identical source.

Generated contracts combine typed random code with one template family, which
rotates over consecutive seeds: state-building/rollback sequences, legacy
operand-order and overlapping-assignment stress, or nested aggregate roundtrips
across byte/string boundaries. The default 15-call plan exercises funding,
transfers, contract creation, the program's family, and random functions.
Integer arguments mix small values with extrema.

Use at least 11 calls to execute every family's full planned prefix; smaller
`--calls-per-case` values truncate it. Saved constructor arguments, endowments,
and call plans replay unchanged. Generation is seeded, not coverage-guided;
random code may still be compiler-rejected or revert early.

Each generated program is compiled once and deployed into a fresh chain for each
of four independently seeded call sequences. Use `--sequences-per-program N` to
change that count. Sequence 0 uses the program seed and lives directly in its
`state_NNNNNN` directory. Later sequences have their own `sequence_NNN` child
directory, including everything needed for `--replay-case`. Smoke, explicit and
saved-case runs execute one sequence.

Use a Python 3.11.17 virtual environment with pip supporting `--group`, and a
clean compiler checkout matching `VYPER_PIN`. Install the upstream test/backend
dependencies using the same constraints as the export setup:

```bash
HOL_ROOT="$PWD"
VYPER_SRC=/absolute/path/to/clean/vyper
(
  cd "$VYPER_SRC"
  SETUPTOOLS_SCM_PRETEND_VERSION_FOR_VYPER=0.5.0b3 \
    PIP_CONSTRAINT="$HOL_ROOT/tests/semantics-test-constraints.txt $HOL_ROOT/tests/semantics-build-constraints.txt" \
    python -m pip install . --group test
)
python tools/emit_run_test.py
python tools/bytecode_state_fuzz.py --vyper "$VYPER_SRC" \
  --smoke --out /tmp/vyper-state-smoke
python tools/bytecode_state_fuzz.py --vyper "$VYPER_SRC" \
  --count 100 --seed 1629 --calls-per-case 15 --out /tmp/vyper-state-campaign
```

The default profile is Venom, `--optimize none`, Prague, decimals enabled,
metadata enabled, and debugging disabled. `--codegen legacy` and
`--optimize gas|codesize` select other compiler profiles. The driver verifies
the checkout, imported compiler/test-module paths, and py-evm `0.12.1b1`;
compiler rejection is not an execution comparison.

`--pin-patches` compares against the compiler the oracles and proofs follow:
`VYPER_PIN` with the `bytecode/patches` series, staged from the clean `--vyper`
checkout into `<out>/vyper-patched` by `bytecode/python-o1-bytecode-fixtures
--stage`. Each `case.json` records the staged tree's Git id as `patched_tree`.
The reference refuses any other tree, and `--replay-case` restages the series and
refuses a different tree.

The local adapter enumerates all account/storage trie leaves and live journals,
not sampled slots or getter results. It retains write preimages from an empty
world, rejects unknown preimages/incomplete backing state, and captures without
flushing or mutating execution state. Deployments and calls get checkpoints for
success, REVERT, and non-resource exceptional execution failures such as INVALID
and insufficient funds. The adapter distinguishes the current operation's failure
from stale backend results; failed creation setup rolls back the callee account
while retaining the fixture's consumed deployment nonce. Calls reset transient
storage at their start; snapshots retain cumulative committed logs. Gas, fees,
temporary memory, and transaction sender-nonce increments are not modeled:
calls use the upstream message helpers. Out-of-gas remains an operational failure,
not a semantic comparison. `--smoke` exercises persistent/transient writes,
logs, clearing, and rollback.
If a deployment fails, its requested call plan is retained but not executed;
the failed deployment and its rollback checkpoint still reach native comparison.

For explicit local-coercion or other stateful scenarios, supply `--source case.vy`
and `--calls calls.json`. The calls file is an object such as:

```json
{
  "constructor_args": [],
  "deployment_value": 0,
  "calls": [
    {"function": "seed", "args": [9]},
    {"function": "clear", "args": [], "value": 0}
  ]
}
```

Arguments follow the compiler ABI: bytes values are hex strings, arrays and
tuples are positional JSON arrays, and other scalars use their ABI representation.
Constructor arguments and call arguments both support nested byte containers.
Source imports resolve relative to the original source file's directory.

Each new output directory retains source, call plans, complete traces, compiler/
backend provenance, native-binary SHA-256, and process diagnostics. Existing runs
are never overwritten. Public workers use `PYTHONHASHSEED=0`; `case.json` and
reference provenance record the actual seed.

`traces.json` is the canonical exact replay input for `run-test`, including the
recorded execution environment. To recompile and execute a saved source case:

```bash
python tools/bytecode_state_fuzz.py \
  --replay-case /tmp/vyper-state-campaign/state_000000/case.json \
  --out /tmp/vyper-state-replay
```

This restores sibling `source.vy`/`calls.json`, the recorded import directory,
compiler settings, constructor/endowment and hash seed. Imported modules must
remain available and unchanged; they are not copied into the archive. A fixed
genesis timestamp keeps the reference chain's genesis block hash stable across
worker restarts. Older artifacts without seed metadata default to zero,
which cannot recover an originally unrecorded random seed. `--vyper` can override
the recorded checkout with another clean checkout at the same pin. Reference
execution and native replay retain separate per-case timeouts
(`--reference-timeout` and `--timeout`).

The campaign summary counts attempted programs and replayed sequences separately.
A compiler rejection or reference failure is counted once for the program, with
no sequences counted. Its report still lists any earlier sequence verdicts for
diagnosis. If reference capture fails after sequence 0, the program directory
keeps that failure in `reference-failure.json` without changing the earlier
sequence reports. A native mismatch does not stop the remaining replays.

Exit status is **0** for agreement with at least one executed comparison, **1**
for semantic mismatches, and **2** for operational errors/timeouts or no executed
comparisons. Malformed native output, import failures, and crashes are not
reported as semantic mismatches. Only identified execution failures are captured
as failed contract outcomes; unrelated compiler, ABI, backend and snapshot errors
remain operational failures. A campaign finding does not alter the semantics.

Run the producer regressions, including real compiler/py-evm/native execution:

```bash
VYPER_STATE_VYPER="$VYPER_SRC" python -m unittest discover \
  -s tools -p 'test_bytecode_state_*.py' -v
```


### Running the Vyper test suite

The test runner expects exported JSON fixtures at `tests/vyper-test-exports`.
`tests/semantics-profile.json` selects Venom, `--optimize none`, Prague and the
revm execution backend explicitly. The upstream harness enables decimals and
bytecode metadata and disables compiler debugging by default. Individual tests
can override compiler settings or source pragmas; each export's `.provenance`
sidecar records the resolved settings for every deployment, including legacy or
raw-bytecode deployments. Those overrides remain part of the upstream test.
The upstream JSON does not record per-test execution-backend or metadata
overrides; the profile records their harness defaults, not a claim that every
deployment uses them.

The semantics EVM target follows the newest fork supported by `VYPER_PIN`.
The export plugin rejects an older run target, so a repin adding a newer fork
requires updating the explicit profile and regenerating exports. Per-test
compiler overrides remain supported.

The export plugin preserves exact revm runtime bytes. Upstream's `get_code`
strips all trailing zeros, which loses real STOP/data bytes as well as revm's
analysis padding. The plugin removes only padding verified against the account's
code hash when recording deployment traces; upstream test-facing calls are
unchanged. HOL's exact runtime-byte comparison remains enabled.

The compiler bytecode oracle has its own profile in
`bytecode/python_o1_bytecode_oracle.py`: Venom/NONE/Prague with
metadata disabled and decimals enabled by fixture pragmas. These profiles can
evolve independently. At this pin NONE runs the O1 Venom passes but disables
assembly optimisation; it is not `-O O1`. Both compile for Prague (the newest
target the pin supports), whereas the HOL EVM semantics executes Osaka.
Metadata need not match for behavioral replay. Bytecode parity (checked by
`bytecode/native/`) is not implied by a passing semantics replay.
The [getters and constants corpus](bytecode/getters-constants/README.md) records
its focused parity checks and the remaining supported-header proof restrictions.

Use Python 3.11.17 in an isolated environment, then run from this repository:

```bash
git clone --depth 1 https://github.com/vyperlang/vyper.git vyper-src
cd vyper-src
git fetch --unshallow --tags
git checkout --detach "$(tr -d '[:space:]' < ../VYPER_PIN)"
git config core.abbrev 8
SETUPTOOLS_SCM_PRETEND_VERSION_FOR_VYPER=0.5.0b3 \
  PIP_CONSTRAINT="../tests/semantics-test-constraints.txt ../tests/semantics-build-constraints.txt" \
  pip install . --group test
cd ..
python tools/vyper_test_exports.py generate \
  --vyper-repo vyper-src --output tests/vyper-test-exports
```

The generator requires a clean pinned checkout, checks Python/package versions,
and refuses an existing output directory so an incremental export cannot leave
stale tests behind. Use repeated `--test tests/.../test_file.py::test_name`
arguments for focused exports. It writes provenance only after pytest succeeds.
Default full-suite exports temporarily include `tests/vyper-regression` in the
upstream harness; focused `--test`/`--fixture` exports do not. Regression Python
sources participate in both cache invalidation and provenance checks.
Replay checks each file's hash and provenance against the pin, profile,
constraints, generator and setup action; CI's export cache key covers those
same inputs. A profile or generator change requires regeneration, including
the committed exports under `tests/fixtures/exports`. Keep their sidecars.

From the Vyper-HOL repository root, generate the HOL test wrappers from those exports:

```bash
holbuild build vyperTestLib
generator=$(mktemp --suffix=.sml)
trap 'rm -f "$generator"' EXIT
printf '%s\n' 'vyperTestLib.generate_tests ();' > "$generator"
(cd tests && holbuild run --noconfig vyperTestLib "$generator")
```

Then run individual generated test theories with `holbuild`, for example:

```bash
holbuild -j"$(nproc)" build vyperTest_functional_builtins_codegen_test_abi_decodeTheory
```

The CI workflow runs the generated tests in parallel groups; see `.github/workflows/holbuild.yml` for that full setup. Large suites split trace definitions and execution into independent chunks of at most 100 selected tests and 262144 binary-payload hex characters; an oversized case gets its own chunk. Chunks retain the original suite ID and global test indices, validate selection counts and export provenance, and decode only their own traces and fixture dependencies. CI includes every generated chunk.

Local semantic regressions live as behavior-named pytests in
[`tests/vyper-regression`](tests/vyper-regression/README.md). The pinned export
includes them in the same cache and CI matrix as the upstream tests; exported
traces and local generated wrappers are not versioned. Each enabled regression
lands with the fix that makes it pass.

The `vyperTestCoverageReportTheory` target derives `tests/vyper-coverage-report.txt` from the raw exported JSON; CI builds the target and prints the report. Its per-file and aggregate `[vyper-coverage]` summaries report exported items, fixtures and other non-test items, selected tests, direct and fixture-expanded trace counts, name and source-pattern exclusions, items with no exported traces, traceful items whose source is missing or supplied only by fixtures, unreferenced traced fixtures, malformed items, and files with no selected tests. It deliberately does not decode traces into HOL terms. Generated definitions theories additionally report successfully decoded traces and decode failures while performing their normal builds. Individual exclusion lines record the test name and selection reason. All these messages are reporting only: existing selection rules and decode-failure enforcement are unchanged.
