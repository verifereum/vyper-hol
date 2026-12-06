# Single-module hypotheses

## IN

The finalizer is one of the accepted finalizers.

## compile_vyper

The compiler produces deployment bytecode and runtime bytecode for the module.

## deployed

The contract is deployed with its code held at address `p` and its state at
the target: the account at `p` holds the runtime bytecode followed by the
encoding of the target's immutables, and when `p` is not the target, the
target's account has code of its own. Where the deployment theorem gives this, under its
conditions, it is with `p` the target itself, in the world the creation frame
hands over. For every well-typed
transaction to the target, `deployed H` supplies source typing, source
deployment and `storage_ok H`. The regions in `H` fit, are pairwise identical
or disjoint within each storage kind. The starting storage decodes on those
regions. The transient regions are disjoint from the transient lock slots.
The theorem gives back `deployed H`, with the same `p`, in `world_after_call`,
the world the caller or the next transaction continues in, when the target
and `p` are absent from the deletion queue and `frame_entered_at am es` holds. For a nested frame,
`frame_entered_at` means the caller's saved snapshot holds the starting
accounts and transient storage. It holds for a root frame without a snapshot
condition.

## call_tx_well_typed

The source transaction is well typed. This predicate does not read `tx.function_name`
or `tx.args`.

## call_entry_rel

The EVM starts in a fresh frame for this transaction, with any value transfer
on entry reflected in the state. The frame runs the code held at `p`, and the
target's account has code.

## LENGTH

The call trace has fewer than 2⁶⁴ entries.

## call_within

For every successful calldata dispatch and every filling of the source gas readings, the run's regions and locks are among those in `H`, its roots fit, and each callee-returned storage decodes on those regions.
