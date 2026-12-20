(* Instruction-interval shape of the load-first memory bytes tail. *)
Theory abiDecoderBytesMemoryTailShape
Ancestors
  abiDecoderBytesPhases emitHelperProps compileEnv

Theorem abi_decode_bytes_memory_tail_inst_extends:
  abi_decode_bytes_memory_tail dst addr st = ((),st') ==>
  inst_extends st st'
Proof
  simp_tac bool_ss [abi_decode_bytes_memory_tail_def, comp_bind_def,
    comp_ignore_bind_def, LET_THM] >>
  ntac 7 (pairarg_tac >> asm_simp_tac bool_ss [pairTheory.UNCURRY_DEF]) >>
  full_simp_tac bool_ss [oneTheory.one] >> strip_tac >>
  imp_res_tac inst_extends_emit_op >>
  imp_res_tac inst_extends_emit_void >>
  metis_tac[inst_extends_trans]
QED
