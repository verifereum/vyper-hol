# Module-list deployment hypotheses

The constructor result and the handoff use the same gas filling. Unless the
frame starved, after successful source deployment at a surviving target,
`world_after_call am' r es'` satisfies `deployed_mods H`. This supplies
installed code and gives source typing, source deployment and `storage_ok H` for
every well-typed transaction to the deployed address.

## IN

The finalizer is one of the accepted finalizers.

## compile_vyper_mods

The compiler produces deployment bytecode and runtime bytecode for the modules
and their export list.

## deploy_typing_ok_mods

The checker accepts the modules in deployment mode, and the export list is
valid for them. The source machine and transaction are well typed.

## deploy_entry_rel_mods

The EVM starts in a fresh creation frame at the target, with the deployment
bytecode and the main module's encoded constructor arguments. The frame matches
the source transaction and its post-transfer state. The entry state is well
formed and bounds balances and returndata. Under `calldata_bounded`, every frame
on the stack has calldata length and gas limit below 2⁶⁴, each frame's gas used
covers its memory cost plus the unused gas of the frames above it, and each
nonempty memory output range fits in its caller's memory. The target's
persistent and transient storage are empty. The storage layout recorded for the
target agrees with the modules' declarations.

## horizon_ok

The persistent and transient regions in `H` fit in the 256-bit slot space.
Regions sharing a backend are pairwise identical or disjoint. The transient
regions are disjoint from the transient lock slots.

## deploy_within_mods

For every gas filling, the constructor observations stay within `H`, with
roots fitting and each observed storage backend decoding on the fixed regions,
including traces that end in `INR`.

## LENGTH

The call trace has fewer than 2⁶⁴ entries.
