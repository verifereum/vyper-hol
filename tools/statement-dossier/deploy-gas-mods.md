# Module-list deploy gas sufficiency hypotheses

For each larger gas budget, the gas guarantee checks `deploy_within_mods H` on
that run's call trace. Every source gas filling of the constructor must stay
within `H`.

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
formed and bounds balances and returndata. Before the gas increase,
`calldata_bounded` holds: every frame on the stack has calldata length and gas
limit below 2⁶⁴, each frame's gas used covers its memory cost plus the unused
gas of the frames above it, and each nonempty memory output range fits in its
caller's memory. The target's persistent and transient storage are empty. The
storage layout recorded for the target agrees with the modules' declarations.

## horizon_ok

The persistent and transient regions in `H` fit in the 256-bit slot space.
Regions sharing a backend are pairwise identical or disjoint. The transient
regions are disjoint from the transient lock slots.
