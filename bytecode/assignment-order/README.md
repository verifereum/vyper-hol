# Assignment order validation

`fixtures.txt` lists the 10 compiled witnesses. `sources/` contains their Vyper
sources; `oracle/` contains independent bytecode, annotated AST/layout exports,
and compiler provenance. `codegen-rejected/` holds three augmented assignments
whose right-hand side shrinks the target array (`aug_*_shrink*`): the pinned
Vyper rejects them in code generation, so they have no bytecode, and their
annotated AST/layout exports come from Vyper `9362e36b`, the last pin that
compiled them. The interpreter regressions run all three. The two memory
fixtures use raw frontend preparation so execution can observe the fault.
The frozen 101-fixture corpus has its own provenance.

Run the HOL validation from the repository root:

```sh
holbuild build evalAssignmentOrderChecksTheory
```

`evalAssignmentOrderChecksTheory` builds the frontend and interpreter checks
in `evalAssignmentOrderTheory` and the per-fixture compiler checks:

- Runtime and deployment checker acceptance for the 10 compiled witnesses and
  `aug_storage_shrink`, and checker refusal in both modes for
  `aug_memory_shrink` and `aug_memory_shrink_append`.
- Supported-program acceptance and exact deployment/runtime bytecode equality
  for c08, c09, g6, x04 and g19.
- s11 is supported and compiles, but differs from its oracle by the bounded
  return-data decode guards (`../pending-bounded-decode-guards.md`). Its
  fixture theory proves it differs, so a change that makes it match fails
  the build.
- Flat tuple assignment support, nested tuple rejection, and exclusion of the
  nested-pop compiler form.
- Nine interpreter regressions cover assignment side effects, delayed storage
  and popped reads, nested pops, augmented assignment reads, storage shrinking,
  and x03's target-bounds error. The two memory fixtures assert that Pop leaves
  the local array empty and the stale write faults, before append in the
  second fixture.

Check the expected reference behavior independently in an EVM:

```sh
uv venv /tmp/assignment-order-evm
uv pip install --python /tmp/assignment-order-evm/bin/python py-evm==0.12.1b1
/tmp/assignment-order-evm/bin/python bytecode/assignment-order/check_evm.py
```

The runner checks genuine `REVERT` for x03, return data, and raw storage slots.
The s11 external-call stub returns 7.

Regenerate the oracle with the pinned Vyper installed in an isolated environment:

```sh
/path/to/vyper-env/bin/python bytecode/python_o1_bytecode_oracle.py \
  --expected-commit "$(cat VYPER_PIN)" \
  --expected-python 3.11.11 --generator-uv 0.10.11 \
  --expected-install-root /path/to/vyper-env \
  --sources bytecode/assignment-order/sources \
  --fixture-manifest bytecode/assignment-order/fixtures.txt \
  --output bytecode/assignment-order/oracle --frontend
```

The oracle uses experimental code generation, `OptimizationLevel.NONE`, Prague,
and no bytecode metadata. Exact x03 compiler parity depends on #560; nested-pop
compiler lowering is tracked in #559. Their interpreter regressions remain
checked here.
