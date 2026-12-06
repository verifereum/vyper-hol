# Module-list call gas sufficiency hypotheses

For each larger gas budget, the gas guarantee checks `call_within_mods H` on
that run's call trace. For every successful calldata dispatch and every source
gas filling, the call's storage observations must stay within `H`.

## IN

The finalizer is one of the accepted finalizers.

## compile_vyper_mods

The compiler produces deployment bytecode and runtime bytecode for the modules
and their export list.

## deployed_mods

The contract is deployed with its code held at address `p` and its state at
the target: the account at `p` holds the runtime bytecode followed by the
encoding of the target's immutables, and when `p` is not the target, the
target's account has code of its own. Where the deployment theorem gives this, under its
conditions, it is with `p` the target itself, in the world the creation frame
hands over. For every well-typed
transaction to the target, `deployed_mods H` supplies source typing, source
deployment and `storage_ok H`: the source machine holds the modules and the
export list for the target, with a main module, and the checker accepts them.
The starting storage decodes on the regions in `H`, which fit and are pairwise
identical or disjoint within each storage kind. The transient regions are
disjoint from the transient lock slots.

## call_tx_well_typed

The source transaction is well typed. This predicate does not read `tx.function_name`
or `tx.args`.

## call_entry_rel

The EVM starts in a fresh frame for this transaction, with any value transfer
on entry reflected in the state. The frame runs the code held at `p`, and the
target's account has code.
