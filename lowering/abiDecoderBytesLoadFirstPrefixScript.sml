(* Execution up to the second length load in the memory bytes decoder. *)
Theory abiDecoderBytesLoadFirstPrefix
Ancestors
  abiDecoderBytesBound abiDecoderContract abiDecoderGuards abiDecoderRange
  abiEncoder compileEnv emitHelper emitHelperProps exprLoweringProps
  venomExecSemantics venomInst venomState words

Theorem abi_decode_bytes_load_first_prefix_sequence:
  compile_abi_dec_addr base_op pos st = (addr,c1) /\
  abi_decode_count_guard MLOAD addr limit c1 = (cnt,c2) /\
  abi_decode_bytes_end_guard pos cnt hi c2 = ((),st') /\
  fresh_vars_wrt st s /\
  eval_operand base_op s = SOME (n2w B) /\
  eval_operand pos s = SOME (n2w p) /\
  mload (w2n (n2w (B + p) : bytes32)) s = n2w n /\
  n <= limit /\ limit < dimword (:256) /\
  (hi = Lit 0w \/ ?h. eval_operand hi s = SOME (n2w h) /\
                      p + 32 + n <= h /\ h < dimword (:256)) ==>
  ?t. run_inst_seq (emitted_insts st st') s = OK t /\
    eval_operand addr t = SOME (n2w (B + p)) /\
    eval_operand cnt t = SOME (n2w n) /\ fresh_vars_wrt st' t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
    t.vs_data_section = s.vs_data_section /\ inst_extends st st'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all compile_abi_dec_addr_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st c1) s = OK s1` >>
  `inst_extends st c1` by
    (Cases_on `base_op = Lit 0w`
     >- gvs[compile_abi_dec_addr_zero, inst_extends_refl] >>
     fs[compile_abi_dec_addr_def] >> drule inst_extends_emit_op >> simp[]) >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  `abi_decode_load MLOAD (n2w (B + p) : bytes32) s1 = n2w n` by
    fs[abi_decode_load_def, mload_def] >>
  drule_all abi_decode_count_guard_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c1 c2) s1 = OK s2` >>
  drule abi_decode_count_guard_shape >> strip_tac >>
  `eval_operand pos s2 = SOME (n2w p)` by metis_tac[] >>
  Q.SUBGOAL_THEN `hi = Lit 0w \/ ?h. eval_operand hi s2 = SOME (n2w h) /\
                                  p + 32 + n <= h /\ h < dimword (:256)`
    assume_tac
  >- metis_tac[] >>
  drule_all abi_decode_bytes_end_guard_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c2 st') s2 = OK t` >>
  `run_inst_seq (emitted_insts st c2) s = OK s2 /\ inst_extends st c2` by
    (irule abi_decode_sequence_chain >> qexistsl_tac [`s1`, `c1`] >> simp[]) >>
  `run_inst_seq (emitted_insts st st') s = OK t /\ inst_extends st st'` by
    (irule abi_decode_sequence_chain >> qexistsl_tac [`s2`, `c2`] >> simp[]) >>
  qexists_tac `t` >> simp[] >> metis_tac[]
QED
