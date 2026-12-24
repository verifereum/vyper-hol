# Memory-store witnesses

These sources exercise memory copies, empty initializers, tuple unpacking and
assertion reasons. `parity-fixtures.txt` selects 62 exact bytecode comparisons;
the other sources retain the remaining issue witnesses and cross-area controls
for diagnostic comparison.
The existing 101-fixture corpus is unchanged.

`p21`–`p26` cover append through storage and memory struct fields, a subscripted
DynArray, a transient struct field, a field with fixed-array elements, and
plain memory/storage roots. Append resolves the array’s place before evaluating
the element, taking its capacity and element type from that place.

`c13` and `c14` name a constant whose value is not a literal tree: `x in A`
over a constant array with an `empty(...)` element loops over the array, and
`self.d = B` with `B = A = empty(...)` copies the value, as the pinned compiler
does for a name. `c15` copies an empty array selected by subscripting a
constant array. `c16` covers empty array assignments and local initializers
folded from subscripts or conditionals, with struct, flag and scalar elements.

`oracle/` contains independently generated annotated AST/layout JSON and
deployment/runtime bytecode. Its provenance records the pinned compiler,
settings, dependencies and input/output hashes. Use the isolated Python 3.11.11
Vyper installation described in the parent bytecode README, with `VYPER_PIN`
and `python-o1-oracle-constraints.txt`, to reproduce these files. From the
repository root, with that environment first on `PATH`:

```sh
python bytecode/memory_store_witnesses.py prepare \
  --fixtures /tmp/memory-store-oracle --check
```

The native runner checks exact deployment and runtime bytecode equality with
the oracle for the witnessed fixtures (`../native/README.md`); from `bytecode/`:

```sh
./native/bytecode_parity_native.exe . memory-stores
```

For a diagnostic report covering every source, run this from the worktree being
tested. The 900-second per-source limit bounds diagnostics; it does not change
the project's proof-step timeout:

```sh
python3 bytecode/memory_store_witnesses.py probe \
  --fixtures /tmp/memory-store-oracle --output /tmp/memory-store-hol
```

The output directory retains checker outcomes, whitelist membership, compiler
results, bytecode and first runtime-byte differences. `--only NAME` selects a
source and may be repeated. To execute the two tuple-unpacking witnesses in an
independent Prague EVM, using the oracle and HOL bytecode from those directories:

```sh
uv run --with py-evm==0.12.1b1 --with eth-abi==6.0.0 python3 \
  bytecode/memory_store_witnesses.py execute \
  --fixtures /tmp/memory-store-oracle --output /tmp/memory-store-hol
```

The required results are `"ab"` for `t07_tuple_assign_string_elems` and
`("x", 3)` for `t08_tuple_assign_ret_type_mismatch` on both runtimes.

These checks cover the listed sources.
