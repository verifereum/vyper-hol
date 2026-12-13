# Contract checker evaluator

The contract checker evaluator computes the logical `check_contract` function
on closed inputs and returns a theorem produced by the HOL kernel. It is useful
for validating translated Vyper contracts without adding a new theorem or
proof script for each contract.

The implementation is split into three libraries:

- `semantics/vyperCheckContractLib` is the JSON-independent core.
- `frontend/vyperCheckContractFrontendLib` translates compiler JSON or already
  decoded frontend terms before invoking the core.
- `tests/vyperCheckContractTraceLib` adapts a `deployment_trace` from the Vyper
  test runner. It is under `tests/` because it depends on test infrastructure.

## Result and failure behavior

A successful call returns a hypothesis-free theorem of the form

```text
check_contract in_deploy layouts address modules = SOME artifact
```

The library verifies that the theorem has the expected left-hand side, no
assumptions, a concrete `SOME` result, and a closed artifact. The theorem, not
an unchecked ML value, is the evidence for the result.

The API fails closed. It raises an ML exception if an input contains free
variables, computation is partial, the logical checker returns `NONE`, the
conversion produces assumptions or an unexpected theorem shape, or the
artifact is open. `check_contract_conv` can be used directly when a caller
needs to inspect a computed rejection theorem ending in `NONE`.

Literal integer ranges require a strictly increasing pair of endpoints and
an iteration bound equal to their difference, as recorded by the frontend.
The bound may exceed the loop variable type's maximum: `range(-128, 127)`
with an `int8` loop variable has bound 255. Constructor headers reject
`@nonreentrant` in both runtime and deployment checking modes.

Array loops require the statement's bound to equal the array type's fixed
length or dynamic capacity. A dynamic array may contain fewer elements at
runtime; its loop still carries the type's maximum bound.

`in_deploy` is an ML `bool`; the library constructs the corresponding HOL
Boolean internally. Use `true` when checking the deployment context and
`false` for the runtime context.

## Direct logical-term API

Load `vyperCheckContractLib` and supply closed HOL terms of the types expected
by `vyperTypeContractTheory.check_contract`:

```sml
Theory checkerExample
Ancestors
  vyperTypeContract
Libs
  vyperCheckContractLib

val layouts =
  ``([] : (address # (storage_layout # storage_layout)) list)``;
val modules =
  ``([(NONE, [])] : (num option # toplevel list) list)``;
val address = ``(0w : address)``;

val checked = vyperCheckContractLib.check_contract
  {in_deploy = false,
   layouts = layouts,
   address = address,
   modules = modules};
```

The lower-level operations are:

- `mk_check_contract`: construct and validate the closed application term;
- `check_contract_conv`: compute an application, including a result of `NONE`
  (staged for a full `check_contract` application, see below);
- `check_contract_with`: use a caller-supplied conversion while retaining all
  success-result validation;
- `check_contract`: use the standard static checker conversion.

## Static compset and extension

`check_contract_compset` is an eager, sealed, explicitly curated compset. It
does not inherit the ambient `"compute"` theorem set or simplifier state. Its
behavior therefore does not depend on unrelated theories loaded by a caller.

Changes to the general checker must update `checker_defs` and, for new
datatypes, `checker_datatypes` in `semantics/type/vyperCheckContractLib.sml`.
Custom-error checking includes declaration-name uniqueness, module-qualified
resolution, positional/keyword argument validation, and argument typing.
Missing reduction rules leave computation partial, even for otherwise valid
contracts, and the API rejects the unreduced result.

Callers can functionally copy and extend it without changing the shared value:

```sml
val extended_compset =
  vyperCheckContractLib.check_contract_compset
  |> computeLib.copy
  |> computeLib.add_thms [my_checker_computation_rule];

val extended_conv = computeLib.CBV_CONV extended_compset;
val checked = vyperCheckContractLib.check_contract_with extended_conv input;
```

Rules added this way must be trusted kernel theorems. A local extension is
preferable to changing the shared compset for contract-specific definitions;
the shared compset should contain only dependencies of the general checker.

## Deployed interface

`check_contract` checks selector uniqueness separately for each source module.
For a loaded contract, `exports_ok` also requires distinct four-byte selectors
across the main module's external entries and the library entries named in the
exports map. Both checks include every default-argument prefix and public
variable/hashmap getter. Unexported library entries do not enter the combined
interface. `check_contract_single_module_exports_ok` proves that a successfully
checked single module with no exports already satisfies this additional check.

## Member names

The checker requires a single member-name namespace per module: every function
(internal, external or deploy), variable and hashmap contributes its name.
Repeating a name across those declaration kinds or visibilities rejects the
contract in both runtime and deployment mode. Different modules may reuse a
name. The signature, getter-name and selector checks also remain in force.

## Staged evaluation

`check_contract_conv` evaluates a `check_contract` application with all four
arguments in stages; every other term is evaluated with the plain
call-by-value conversion over `check_contract_compset`. `check_contract_def`
binds the live functions and the restricted artifact with `let`, and
call-by-value reduces a `let` argument only to weak head normal form. The
artifact's `DRESTRICT` maps would then reach every lookup in the checked
bodies unreduced and be restricted again at each one. The staged conversion
instead:

1. unfolds `check_contract_def`;
2. evaluates the `live` and `art` arguments to normal form with the plain
   conversion, substituting each into the body;
3. evaluates the body with the plain conversion.

Every step is the checker's own evaluation, so the result is the same
`check_contract_def` equation, reached with fewer reductions. A caller that
supplies its own conversion to `check_contract_with` bypasses staging.

## String names

Each declared local is checked fresh against the names declared before it
(`id ∉ FDOM var_types`). The generic list rules compare two names character
by character through `CONS_11` and numeral arithmetic on character codes,
for every earlier name. `check_contract_compset` instead tries two
conversions first: `string_literal_eq_conv` decides an equality of string
literals at the first character where they differ, and
`string_literal_in_conv` decides membership of a string literal in an
`INSERT` chain of literals one key at a time. Both decline any other term,
so the generic rules still handle it. The check stays quadratic in the
number of locals (each test needs one disequality per earlier name), with
about a fourteenth of the inferences: 1600 locals took 3.0G inferences
without the conversions and 210M with them.

## Constant initializers

`check_contract` evaluates every constant initializer, through
`contract_constants_ok`, in the order deployment does
(`evaluate_all_constants`): imported modules first, in the frontend's
dependency order, then the main module (`constants_order`); declarations in
source order. A contract whose initializer fails (division by zero, an out-of-bounds
result) or reads a constant that has not been folded yet checks to `NONE`.
The shared compset therefore includes the value operations the constant
builtins reach: integer, decimal and bitwise arithmetic, and the
`integer_word` conversions. Hash builtins are not reduced: a `keccak256`
constant folds to a value containing the unreduced hash term.

## Compiler frontend API

`vyperCheckContractFrontendLib` accepts the compiler's annotated AST and
storage layout as already decoded HOL terms:

```sml
val input =
  {in_deploy = false,
   address = ``(0w : address)``,
   annotated_ast = annotated_ast_term,
   storage_layout = storage_layout_term};

val checked = vyperCheckContractFrontendLib.check_contract input;
```

For a JSON file containing both objects, use:

```sml
val checked = vyperCheckContractFrontendLib.check_contract_file
  {in_deploy = false,
   address = ``(0w : address)``,
   path = "contract.json"};
```

A script that calls the frontend outside a theory build (`holbuild run`) must
open a current theory first (`Theory.new_theory "scratch"`): translating a
`raw_call`'s flags record with cv proves lemmas, and `TAC_PROOF` refuses to
prove without a current theory.

The frontend uses the shared canonical AST translation and storage-layout
extraction. Interface (`.vyi`) units remain available during translation for
nominal types and signatures but are excluded from the runtime module list.

Translation also repairs three things the compiler output leaves implicit:

- The compiler names an inferred struct or flag type by its bare name, with no
  declaring source. Translation gives it the source of the one module that
  declares a struct (or flag) of that name; a name declared in several modules
  keeps no source and is read in the current module, as before.
- A module reached along several import paths is listed once per path under
  one source ID and resolved path. Identical listings are kept once under that
  source ID; differing ones are kept, and source normalization reports the
  conflict.
- The storage layout nests a module's variables under the alias its
  initializing module gives it. Layout keys keep the dotted alias path
  (`token.ownable`), and the translation's import map resolves each path along
  the `initializes:` declarations. A module initialized through an attribute
  (`initializes: token.ownable` in the main module) is keyed by its last
  alias, `ownable`, under its initializer's path.

Call `check_contract_result` when the caller also needs the prepared terms:

```sml
val result = vyperCheckContractFrontendLib.check_contract_result input;
val theorem = #theorem result;
val artifact = #artifact result;
val modules = #modules result;
val layouts = #layouts result;
```

The artifact and projections in `checked_result` are extracted only after the
same theorem validation performed by the convenience API.

`prepare_check_input` performs translation without checking.
`prepare_translated_input` accepts the already translated `sources` and
`import_map` terms and is useful to adapters that do not start with raw JSON.

## Deployment traces

Given a closed HOL `deployment_trace` record produced by the test runner:

```sml
val checked =
  vyperCheckContractTraceLib.check_deployment_trace deployment_trace_term;
```

The adapter extracts `deployedAddress`, `sourceAst`, `importMap`, and
`storageLayout`, prepares a frontend input with `in_deploy = true`, and invokes
the core checker. `prepare_deployment_trace` returns the prepared core input
without evaluating it.

This adapter is intentionally not a dependency of the core or frontend
libraries.

## Compiler JSON fixtures

A committed compiler fixture should be reproducible with the exact Vyper
revision in `VYPER_PIN`. Keep the corresponding source and a provenance note.
Run the annotated AST adapter with Python from the pinned Vyper environment
so public array constants include the compiler's typed getter bases. The
`annotated_ast,layout` export produces two JSON objects. Merge them into
one object with the top-level keys expected by the frontend.

Before committing generated JSON, replace compiler `resolved_path` values with
stable fixture-relative paths. For imports, preserve relative directory
structure and rewrite every occurrence consistently so canonical source
identity is unchanged. Compiler-inferred type names can also contain resolved
paths, including paths to Vyper's built-in interfaces, so sanitization must be
recursive rather than limited to fields named `resolved_path`.

`tests/sanitize_check_contract_json.py` merges the one- or two-object compiler
output, applies recursive replacements, emits canonical JSON, and rejects
remaining `/home/` or `/tmp/` strings. For example:

```sh
VYPER_PYTHON=/path/to/pinned-vyper/bin/python
"$VYPER_PYTHON" tools/vyper_annotated_ast.py -f annotated_ast,layout contract.vy > compiler-output.jsonl
"$VYPER_PYTHON" tests/sanitize_check_contract_json.py \
  compiler-output.jsonl contract.json \
  --replace "$PWD/=my_fixture/" \
  --replace "/path/to/vyper/builtins/interfaces/=ethereum/ercs/" \
  --forbid "$USER"
```

Use a temporary output when sanitizing a file in place, since input is read
before output is written. Add `--forbid` for the local checkout root, generating
username, or other machine-specific values not covered by the defaults.

`interface_struct/`, `nested_initializes/`, `attribute_initializes/` and
`relative_uses/` reproduce the three cases above. Their JSON was generated at
`VYPER_PIN` from `tests/fixtures/check_contract` with
`vyper -f annotated_ast,layout` on each directory's `main.vy` (for
`relative_uses/`, `pkg/mocks/main.vy`), then sanitized with
`--replace "$PWD/="`.

The Flex Daddy example and its exact provenance are in
`tests/fixtures/check_contract/third_party/flex/`. It is checked in both
runtime and deployment modes by
`frontend/vyperCheckContractFrontendLibTestScript.sml`.
