# Fixtures out of parity: bounded memory ABI decoding

The native runner expects the fixtures below to compile but to differ from the
pinned Python oracle (`decoder_divergent` in
`native/compilerNativeParity.sml`). The runner fails if one of them starts to
match, so an entry is removed once its difference is gone.

HOL decodes bounded values from memory (external-call results, `abi_decode`,
tuple members and struct members) using offsets from the buffer base. It checks
each range before loading it. This produces a different instruction sequence
from the pointer-based decoder at `VYPER_PIN`. Both compilers copy bytestring
payloads by runtime length. Vyper v0.5.0b3 already includes that change
(vyper#5333) and its upstream ABI offset bounds fix (vyper#5445).

The guards keep the decoder's proofs sound when the source buffer sits in the
spill region or is relocated, which a pointer-valued, load-first check does not.
Every decode of this kind is a few bytes longer in HOL, so each fixture whose
program decodes a memory value differs, including ones with no bytestring (for
example an external call with a `gas=` keyword). The oracles stay the pinned
compiler's output.

A guard's extra variables also count toward the frame growth that decides
whether dead stack slots are popped before a halting block (the `c + h + g <=
1024` bound of `cleanup_height_safe` in
`venom/codegen/defs/stackPlanGenScript.sml`). So a contract whose stack bound
is near the limit can also differ by `POP`s far from the decode site. The one
known case is the export-parity contract of `test_erc721::c`.

The decoder-divergent fixtures are the ones listed in `decoder_divergent`.
They and the `decode-guards` rows of `native/export-known-mismatches.txt`
differ from the oracles only in the decoder, and CI checks it: with nothing
swapped but the decoder, for a test copy that decodes as the pinned compiler
does, each of them matches the oracle's bytes exactly (the swapped-decoder
check in `native/README.md`). Every other contract keeps its ordinary parity
check.
One more fixture differs for the same reason outside the native runner's
corpus: `assignment-order/s11_storage_map_assign_extcall_rhs` (an external call
returning `uint256`). `evalAssignmentOrderS11StorageMapAssignExtcallRhsTheory`
proves it compiles and differs
(`s11_storage_map_assign_extcall_rhs_differs_from_pinned_decoder`).
