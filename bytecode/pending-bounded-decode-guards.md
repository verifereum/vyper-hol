# Bounded memory ABI decoding

The ordinary native fixture and export checks compare bounded memory
decodes byte for byte with pinned Vyper. This covers external-call results,
`abi_decode`, and dynamic members of tuples, structs and arrays.

The compiler bounds each decoded offset pointer by its parent pointer and
the end of the input buffer. Dynamic items also check their end against the
buffer end. Vyper v0.5.0b3 includes these checks and the runtime-length
bytestring copy from vyperlang/vyper#5333 and vyperlang/vyper#5445.

The assignment-order fixture `s11_storage_map_assign_extcall_rhs` has a
separate kernel check outside the native fixture corpus.
