# Fixtures out of parity: bounded memory ABI decoding

The native runner expects the fixtures below to compile but to differ from the
pinned Python oracle (`decoder_divergent` in
`native/compilerNativeParity.sml`). The runner fails if one of them starts to
match, so an entry is removed once its difference is gone.

Decoding a bounded type from memory (external-call return data, `abi_decode`,
tuple and struct members read back from memory) differs from the pinned Python
in two ways:

- It reads the source at positions relative to the buffer base and checks each
  range, including the head word, before loading from it. The pinned compiler
  checks the payload end only after the load, and does not guard a wrapping
  `src + 32 + length` for bounded types.
- It copies a bytestring by its runtime length and zeroes the last data word
  first (vyper#5333). The pinned compiler copies the destination's maximum
  size.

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
One more fixture differs for the same reason outside the native runner's
corpus: `assignment-order/s11_storage_map_assign_extcall_rhs` (an external call
returning `uint256`). `evalAssignmentOrderS11StorageMapAssignExtcallRhsTheory`
proves it compiles and differs
(`s11_storage_map_assign_extcall_rhs_differs_from_pinned_decoder`).
