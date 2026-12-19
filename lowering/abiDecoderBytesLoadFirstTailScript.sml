(* Execution of the load-first memory bytes decoder tail. *)
Theory abiDecoderBytesLoadFirstTail
Ancestors
  abiDecoderBytesRuntime abiDecoderBytesMemory abiDecoderBytesPhases
  abiDecoderBytesBound abiDecoderContract abiDecoderRange
  emitHelperProps exprLoweringProps compileEnv emitHelper
  venomExecSemantics venomExecProofs venomState venomInst words arithmetic

Theorem load_first_size[local]:
  emit_op MLOAD [addr] st = (len,c1) /\
  emit_op ADD [Lit 32w;len] c1 = (sz,c2) /\
  eval_operand addr s = SOME (n2w a) /\ a < dimword (:256) /\
  mload a s = n2w c /\ fresh_vars_wrt st s ==>
  ?t. run_inst_seq (emitted_insts st c2) s = OK t /\ inst_extends st c2 /\
    fresh_vars_wrt c2 t /\ eval_operand len t = SOME (n2w c) /\
    eval_operand sz t = SOME (n2w (32+c)) /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
    t.vs_data_section = s.vs_data_section
Proof
  strip_tac >> `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  drule_all abi_decode_read >> simp[abi_decode_load_def,w2n_n2w] >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st c1) s = OK s1` >>
  `eval_operand (Lit 32w) s1 = SOME 32w` by simp[eval_operand_def] >>
  drule_all abi_decode_add_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c1 c2) s1 = OK t` >>
  imp_res_tac inst_extends_emit_op >>
  `run_inst_seq (emitted_insts st c2) s = OK t /\ inst_extends st c2` by
    (irule abi_decode_sequence_chain >> qexistsl_tac [`s1`,`c1`] >> asm_rewrite_tac []) >>
  qexists_tac `t` >> asm_simp_tac bool_ss [word_add_n2w,ADD_COMM] >>
  metis_tac []
QED

Theorem load_first_round_address[local]:
  emit_op NOT [Lit 31w] st = (mask,c1) /\
  emit_op ADD [len;Lit 31w] c1 = (up,c2) /\
  emit_op AND [up;mask] c2 = (rounded,c3) /\
  emit_op ADD [dst;rounded] c3 = (last,c4) /\
  eval_operand len s = SOME (n2w c) /\ eval_operand dst s = SOME (n2w d) /\
  c+31 < dimword (:256) /\ fresh_vars_wrt st s ==>
  ?t. run_inst_seq (emitted_insts st c4) s = OK t /\ inst_extends st c4 /\
    fresh_vars_wrt c4 t /\ eval_operand last t = SOME (n2w (d+32*((c+31) DIV 32))) /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
    t.vs_data_section = s.vs_data_section
Proof
  strip_tac >> `eval_operand (Lit 31w) s = SOME 31w` by simp[eval_operand_def] >>
  drule_all emit_op_NOT_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st c1) s = OK s1` >>
  drule_all abi_decode_NOT_emit_frame >> strip_tac >>
  `eval_operand len s1 = SOME (n2w c) /\ eval_operand (Lit 31w) s1 = SOME 31w` by
    metis_tac [] >>
  drule_all abi_decode_add_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c1 c2) s1 = OK s2` >>
  `eval_operand mask s2 = SOME (word_1comp 31w)` by metis_tac [] >>
  drule_all emit_op_AND_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c2 c3) s2 = OK s3` >>
  drule_all abi_decode_AND_emit_frame >> strip_tac >>
  `eval_operand dst s3 = SOME (n2w d)` by metis_tac [] >>
  `eval_operand rounded s3 = SOME (n2w (32*((c+31) DIV 32)))` by
    (qpat_assum `eval_operand rounded s3 = SOME _` (fn th => once_rewrite_tac [th]) >>
     AP_TERM_TAC >> irule abi_decode_bytes_round_word >> first_assum ACCEPT_TAC) >>
  drule_all abi_decode_add_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c3 c4) s3 = OK t` >>
  imp_res_tac inst_extends_emit_op >>
  `run_inst_seq (emitted_insts c2 c4) s2 = OK t /\ inst_extends c2 c4` by
    (irule abi_decode_sequence_chain >> qexistsl_tac [`s3`,`c3`] >> asm_rewrite_tac []) >>
  `run_inst_seq (emitted_insts c1 c4) s1 = OK t /\ inst_extends c1 c4` by
    (irule abi_decode_sequence_chain >> qexistsl_tac [`s2`,`c2`] >> asm_rewrite_tac []) >>
  `run_inst_seq (emitted_insts st c4) s = OK t /\ inst_extends st c4` by
    (irule abi_decode_sequence_chain >> qexistsl_tac [`s1`,`c1`] >> asm_rewrite_tac []) >>
  qexists_tac `t` >> asm_simp_tac bool_ss [word_add_n2w] >>
  metis_tac []
QED

Theorem load_first_store_copy[local]:
  emit_void MSTORE [last;Lit 0w] st = ((),c1) /\
  emit_void MCOPY [dst;addr;sz] c1 = ((),st') /\
  fresh_vars_wrt st s /\ eval_operand last s = SOME (n2w (d+q)) /\
  eval_operand dst s = SOME (n2w d) /\ eval_operand addr s = SOME (n2w a) /\
  eval_operand sz s = SOME (n2w (32+c)) /\
  d+q < dimword (:256) /\ a < dimword (:256) /\ 32+c < dimword (:256) ==>
  ?t. run_inst_seq (emitted_insts st st') s = OK t /\ inst_extends st st' /\
    fresh_vars_wrt st' t /\ t = mcopy d a (32+c) (mstore (d+q) 0w s) /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w)
Proof
  strip_tac >> `eval_operand (Lit 0w) s = SOME 0w` by simp[eval_operand_def] >>
  drule_all emit_void_MSTORE_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st c1) s = OK s1` >>
  `eval_operand dst s1 = SOME (n2w d) /\ eval_operand addr s1 = SOME (n2w a) /\
   eval_operand sz s1 = SOME (n2w (32+c))` by metis_tac [] >>
  drule_all emit_void_MCOPY_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c1 st') s1 = OK t` >>
  imp_res_tac inst_extends_emit_void >>
  `run_inst_seq (emitted_insts st st') s = OK t /\ inst_extends st st'` by
    (irule abi_decode_sequence_chain >> qexistsl_tac [`s1`,`c1`] >> asm_rewrite_tac []) >>
  `d < dimword (:256)` by decide_tac >>
  qexists_tac `t` >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (qpat_assum `t = _` (fn th => once_rewrite_tac [th]) >>
      qpat_assum `s1 = _` (fn th => once_rewrite_tac [th]) >> simp[w2n_n2w])
  >- metis_tac []
QED

Theorem abi_decode_bytes_load_first_tail_memory:
  abi_decode_bytes_memory_tail dst addr st = ((),st') /\
  eval_operand dst s = SOME (n2w d) /\
  eval_operand addr s = SOME (n2w a) /\
  mload a s = n2w c /\
  fresh_vars_wrt st s /\
  a < dimword (:256) /\
  c <= n /\
  c+32 < dimword (:256) /\
  d+(32+32*((n+31) DIV 32)) < dimword (:256) /\
  (a+32+c <= d \/ d+(32+32*((n+31) DIV 32)) <= a) ==>
  ?t. run_inst_seq (emitted_insts st st') s = OK t /\
    fresh_vars_wrt st' t /\
    mem_bytes_at d (32+c) t.vs_memory = mem_bytes_at a (32+c) s.vs_memory /\
    mem_bytes_at (d+32+c) (32*((c+31) DIV 32)-c) t.vs_memory =
      REPLICATE (32*((c+31) DIV 32)-c) 0w /\
    abi_decode_frame d (32+32*((n+31) DIV 32)) s t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    t.vs_memory = (mcopy d a (32+c) (mstore (d+32*((c+31) DIV 32)) 0w s)).vs_memory
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qspec_then `c` strip_assume_tac (GEN_ALL abi_decode_bytes_round_bounds) >>
  qpat_assum `c <= n` (mp_then Any mp_tac abi_decode_bytes_round_capacity) >> strip_tac >>
  `c+31 < dimword (:256) /\ 32+c < dimword (:256) /\
   d+32*((c+31) DIV 32) < dimword (:256)` by decide_tac >>
  qpat_x_assum `abi_decode_bytes_memory_tail _ _ _ = _` mp_tac >>
  simp_tac bool_ss [abi_decode_bytes_memory_tail_def, comp_bind_def,
    comp_ignore_bind_def, comp_return_def, LET_THM] >>
  ntac 7 (pairarg_tac >> asm_simp_tac bool_ss [pairTheory.UNCURRY_DEF]) >>
  full_simp_tac bool_ss [oneTheory.one] >> strip_tac >>
  drule_all load_first_size >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st ready) s = OK sized` >>
  `eval_operand dst sized = SOME (n2w d)` by metis_tac [] >>
  drule_all load_first_round_address >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts ready aligned) sized = OK prepared` >>
  `eval_operand dst prepared = SOME (n2w d) /\ eval_operand addr prepared = SOME (n2w a) /\
   eval_operand copy_sz prepared = SOME (n2w (32+c))` by metis_tac [] >>
  drule_all load_first_store_copy >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts aligned st') prepared = OK t` >>
  `run_inst_seq (emitted_insts ready st') sized = OK t /\ inst_extends ready st'` by
    (irule abi_decode_sequence_chain >> qexistsl_tac [`prepared`,`aligned`] >> asm_rewrite_tac []) >>
  `run_inst_seq (emitted_insts st st') s = OK t /\ inst_extends st st'` by
    (irule abi_decode_sequence_chain >> qexistsl_tac [`sized`,`ready`] >> asm_rewrite_tac []) >>
  (`!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w` by
     (rpt strip_tac >> metis_tac []) >>
   `prepared.vs_memory = s.vs_memory /\ prepared.vs_call_ctx = s.vs_call_ctx /\
    prepared.vs_data_section = s.vs_data_section` by metis_tac [] >>
   qexists_tac `t` >>
   rpt (conj_tac >- first_assum ACCEPT_TAC) >>
   conj_tac
   >- (qpat_assum `t = mcopy _ _ _ _` (fn th => once_rewrite_tac [th]) >>
       `mem_bytes_at d (32+c)
          (mcopy d a (32+c) (mstore (d+32*((c+31) DIV 32)) 0w prepared)).vs_memory =
        mem_bytes_at a (32+c) prepared.vs_memory` by
         (irule abi_decode_bytes_store_copy_prefix >>
          qexists_tac `32+32*((n+31) DIV 32)` >> decide_tac) >>
       metis_tac []) >>
   conj_tac
   >- (qpat_assum `t = mcopy _ _ _ _` (fn th => once_rewrite_tac [th]) >>
       irule abi_decode_bytes_store_copy_padding >> decide_tac) >>
   conj_tac
   >- (`abi_decode_frame d (32+32*((n+31) DIV 32)) prepared t` by
          (qpat_assum `t = mcopy _ _ _ _` (fn th => once_rewrite_tac [th]) >>
           irule abi_decode_bytes_store_copy_frame >> asm_rewrite_tac []) >>
       qpat_x_assum `abi_decode_frame _ _ _ _` mp_tac >>
       pure_rewrite_tac [abi_decode_frame_def] >>
       asm_rewrite_tac []) >>
   conj_tac >- first_assum ACCEPT_TAC >>
   (qpat_assum `t = mcopy _ _ _ _` SUBST1_TAC >>
       simp_tac std_ss [mcopy_def, mstore_def, write_memory_with_expansion_def,
         venom_state_accfupds, LET_THM] >>
       qpat_assum `prepared.vs_memory = s.vs_memory` (fn th => REWRITE_TAC [th])))
QED
