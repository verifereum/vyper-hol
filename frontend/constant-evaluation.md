# Constant evaluation

Vyper programs use values that must be known at compile time: array and string
bounds in type annotations, `range` bounds, tuple indices, the length of a
`msg.data` slice, `raw_call` flags and `max_outsize`, a `method_id` selector,
the `ensure_tuple`/`unwrap_tuple` flags of ABI calls, and constant exponents.
The compiler's annotated AST also records its own folded result at many nodes
(`folded_value`). Taking those results on trust would make every translated
program depend on an unverified folder. The frontend therefore computes each
of these values itself from the source expression, with the interpreter's own
operations, and never reads `folded_value`.

## Example

```vyper
N: constant(uint256) = 1 + 2

@external
@pure
def power(x: uint256, values: uint256[N]) -> uint256:
    return x ** N
```

`values` gets type `ArrayT (BaseT (UintT 256)) (Fixed 3)` and the return
expression becomes `Builtin _ (Bop Exp) [Name _ "x"; Literal _ (IntL 3)]`.

## The evaluator

`eval_constant` (`vyperConstEvalScript.sml`) computes the value of a closed
expression of the Vyper AST: a literal, `max_value`/`min_value` of an integer
type, or a builtin applied to closed expressions, where the builtin is a binary
operator other than `in`/`not in`, `not`, unary minus, or `method_id`. It
applies the interpreter's `evaluate_literal`, `evaluate_max_value`,
`evaluate_min_value` and `evaluate_builtin` directly, in an empty context. Any
other expression, a decimal, or an operation the interpreter rejects (division
by zero, overflow) has no value (`NONE`).

`eval_constant_sound` states that a computed value is what the interpreter
returns for the expression in any context and state, leaving the state
unchanged:

```
eval_constant e = SOME v ==> eval_expr cx e st = (INL (Value v), st)
```

So replacing such an expression by its value never changes what a program
does. `eval_constant` is translated to `cv_compute`, and `vyperConstEvalLib`
makes `EVAL` compute it with `cv_eval`, which is what makes `method_id`'s
Keccak hash fast enough to translate with; theories that translate contracts
load that library. Arithmetic is bounded, with the result type's wrapping where
the interpreter wraps (shifts).

Compile-time translation uses `pin_fold_expr` and its scalar projection
`pin_fold_value`. This folder preserves operations the pin does not fold,
including unsafe arithmetic and conversions. It also covers the pin's decimal,
modular-arithmetic and literal-selection operations. The separate
`eval_constant_sound` law remains about runtime-safe evaluation; it does not
justify replacing every expression the compiler folds at runtime.

## Translation

The frontend resolves constant values together with their source literal origins.
The origin records preserve distinctions that the translated expression alone
cannot recover, such as the spelling of Hex values.

1. Constants are evaluated in passes over every module, imported modules
   first (`evaluated_origin_constants`, `imported_origin_constants` and
   `module_origin_constants`). `folding_inputs` first resolves scalar
   declaration bounds with an empty type environment and builds the struct
   and flag type environment from their canonical declarations. Each
   contextual pass records resolved literal values and array or tuple literal
   trees (`pin_literal_tree tenv F`) together with their origins, under
   `(module, name)` keys. It also recognizes `empty(T)` values and trees
   with `empty(T)` leaves (`pin_literal_tree tenv T`), with the initializer
   as their origin. A constant whose initializer names such a
   constant takes that constant's value. Only whole-entry readers
   (`lookup_origin_entry`: this alias step of `module_origin_constants`,
   `membership_operand`, `assign_value`) see these entries;
   `lookup_origin_pair` and folding read literal trees alone. Passes
   repeat until no new entries appear,
   allowing forward references. `scalar_origin_constants` projects only Literal
   entries into the ordinary scalar table. Producer translation also resolves
   containers through the origin table; unresolved initializers keep their
   original expressions.
2. A reference to an evaluated scalar constant, bare or through a module,
   translates to its value as a literal of the type the compiler gives the reference,
   which is the type its position expects (`top_level_ref`): with
   `B: constant(Bytes[5]) = b"abc"`, the reference `B` in
   `A: constant(Bytes[10]) = B` is a `Bytes[10]`. At an unbounded bytestring
   type, a matching literal is typed at its payload length. Array and tuple
   literal trees are retyped at their use type by `fold_origin_at_use`,
   including empty arrays of declared structs and flags.
3. Each compile-time position evaluates its translated expression: annotation
   bounds (`annotation_bound`), `range` counts (`get_iter_bound`), the
   endpoints of a `range` without `bound=` (`translate_iter`), keyword
   flags (`kwarg_bool`, `kwarg_num`, `kwarg_method_id`), the slice length,
   tuple indices and `method_id` (`fold_pin_constant` / `pin_fold_value`).
   Exponents use `exponent_operand` through `fold_pin_constant` and
   `origin_fold_value`. This query preserves source refusals and operations
   the compiler does not fold, including unsafe arithmetic; callers keep the
   original operand when it does not yield a Literal. Reapplying the raw
   `pin_fold_expr` could erase those refusals. Boolean operators fold their
   literal children before translation to conditional expressions.
4. Ordinary expression translation also calls `fold_pin_constant` for
   binary operations, ordered comparisons, unary minus, logical negation,
   bitwise inversion, and the builtins `len`, `keccak256`, `floor`, `ceil`,
   `min`, `max`, `abs`, `uint256_addmod`, `uint256_mulmod`, `pow_mod256`,
   `max_value`, `min_value`, and `epsilon`. The origin folder allows
   literal integer shifts and leaves bytes32 shifts at runtime.
   `fold_pin_constant_type` preserves the result annotation, and
   `fold_pin_constant_eval_eq` preserves evaluation, including the state.
5. A position whose value must be known at compile time but does not
   evaluate is rejected, never given a default: a declaration with such an
   annotation bound or `range` bound fails validation (`bound_resolved`,
   `iter_bound_resolved`), and a call with such a keyword or slice length
   translates to an expression the type checker rejects (`kwargs_checked`,
   `rejected_expr`). Closed `uint256_addmod` range counts and Boolean flags
   such as `True or False` are folded and accepted, as the two
   `constant_unevaluated_*` fixtures now check.

The patched pin type-checks annotation sizes before exporting their annotated
ASTs. `T[expr]`, `Bytes[expr]`, `String[expr]` and `DynArray[T, expr]` therefore
use the same typed expression translation and bounded folder as other constant
positions. The compiler uses the first candidate integer type that accepts the
expression. For example, `(1 - 2) + 3` checks as `int256` and gives size
`2`. HOL matches sizes in accepted compiler exports.

For legacy exports and imported functions the compiler leaves untyped,
`jsonASTLib.count_expr` still supplies `uint256` where a type is missing and
gives integer `max_value(T)`/`min_value(T)` their argument type. It preserves
types present in a patched annotation.
A module path
in them (`uint256[lib.N]`, `uint256[outer.inner.N + 1]`) is resolved through
the import maps of the modules it passes (`resolve_module_expr`). An
annotation that is present but does not decode fails the decoding; reading it
as absent would trust the compiler's inferred type. The one exception is an
interface stub's `String[...]` or `Bytes[...]`, which states no bound, so the
compiler's inferred type (unbounded) says no more than it does.

The original `.vy` source is not needed: the annotated AST keeps the original
expression under every node that also carries a `folded_value`.

## Validation

`vyperConstEvalWitnessTheory` (default build) translates the fixtures
`constant_bound`, `constant_shifts`, `constant_shift_bound`, `constant_refs`
(a forward reference and a module constant in a bound), `constant_nested`
(constants of an imported module's import in bounds), `constant_widened`
(a `Bytes[5]` constant referenced as a `Bytes[10]`), `constant_minmax_bound`
(`int8[max_value(int8)]` and a `min_value` constant), `constant_interface_stub`
(the builtin `IERC20Detailed` interface's `String[...]`),
`constant_unevaluated_flag` (a folded Boolean constant),
`constant_unevaluated_range` (a folded AddMod range bound), `constant_undecodable_bound` and
`constant_undecodable_import` (legacy names for now-typed `len(b"abc")`
annotations in the main or an imported module) from
`tests/fixtures/check_contract`. It decodes each one again with every
`folded_value` deleted, and again with every one replaced by junk, and requires
identical terms. The patch rejects the old overflowing shift annotation
`uint256[((1 << 256) >> 255) + 1]`; its accepted replacement uses shifts
255 and 254 and still has size 3. Compiler rejection regressions are carried
in the backport patch.

`constant_typed_sizes` covers all four sized annotation forms, narrow and
forward constants, decimal arithmetic, literal and named-container selection,
closed shifts, and a struct bound referring to a later imported constant.
Its witness checks each declared bound and successful contract checking.
`constant_empty_nominal_arrays` checks a returned constant tuple whose empty
struct and nested flag arrays are widened at the use, and checks the contract.

`frontendConstantParityTheory` is an opt-in check, outside the default build
and run by its own CI job. Over every checked-in annotated-AST fixture, it
evaluates each non-literal node that has a `folded_value` and requires the
computed value to equal the compiler's. It reports how many nodes the
evaluator leaves alone, by kind (lists, tuples, comparisons). Every compared
value must match, with no exception list. Build it with

```sh
holbuild build frontendConstantParityTheory
```
