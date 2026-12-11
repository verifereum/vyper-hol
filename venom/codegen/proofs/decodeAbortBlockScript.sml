Theory decodeAbortBlock
Ancestors
  decodeAbortDefs venomInstructionLookup venomExecSemantics venomState venomInst
  list rich_list
Libs
  stepInstBaseLib

Theorem pure_decode_step_fields:
  (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) /\
  step_inst_base inst s = OK t ==>
  t = s with vs_vars := t.vs_vars
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  gvs[pure_decode_opcode_def, operand_only_opcode_def] >>
  with_opcode_clause gvs >>
  gvs[exec_pure1_def, exec_pure2_def, exec_pure3_def, AllCaseEqs(), LET_THM,
      update_var_def]
QED

Theorem decode_abort_suffix_exec_block:
  !suffix st.
    DROP st.vs_inst_idx bb.bb_instructions = suffix /\
    pure_decode_run suffix st ==>
    ?post. exec_block fuel ctx bb st = Abort Revert_abort post /\
           post = revert_state (set_returndata []
             (st with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>))
Proof
  Induct >- simp[pure_decode_run_def] >> rpt gen_tac >> strip_tac >>
  drule get_instruction_drop >> strip_tac >>
  fs[pure_decode_run_def] >>
  Cases_on `decode_fault_at h st`
  >- (fs[decode_fault_at_def] >>
      once_rewrite_tac[exec_block_def] >>
      simp[step_inst_non_invoke] >> with_opcode_clause simp >>
      simp[revert_state_def, set_returndata_def, venom_state_fupdcanon,
           venom_state_component_equality]) >>
  gvs[] >>
  `h.inst_opcode <> INVOKE /\ ~is_terminator h.inst_opcode` by
    gvs[pure_decode_opcode_def, operand_only_opcode_def, is_terminator_def] >>
  `s' = st with vs_vars := s'.vs_vars` by metis_tac[pure_decode_step_fields] >>
  once_rewrite_tac[exec_block_def] >> simp[step_inst_non_invoke] >>
  first_x_assum (qspec_then `s' with vs_inst_idx := SUC st.vs_inst_idx` mp_tac) >>
  simp[] >> disch_then (qx_choose_then `post` strip_assume_tac) >>
  qexists_tac `post` >> simp[] >>
  qpat_assum `post = revert_state _` mp_tac >>
  qpat_assum `s' = _` (pure_once_rewrite_tac o single) >>
  simp[venom_state_fupdcanon]
QED

Theorem decode_read_step_result:
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  inst.inst_outputs = [out] /\ step_inst_base inst s = OK t ==>
  ?w. t = update_var out w s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> gvs[] >>
  with_opcode_clause gvs >> gvs[exec_read1_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem decode_read_suffix:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_read_at fn inst s ==>
  ?out w.
    inst.inst_outputs = [out] /\
    step_inst fuel ctx inst s = OK (update_var out w s) /\
    !v. pure_decode_run (DROP (SUC s.vs_inst_idx) bb.bb_instructions)
      (update_var out v s with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  rw[decode_read_at_def, get_instruction_def, decode_abort_prefix_at_def] >> gvs[] >>
  rename1 `step_inst_base (EL s.vs_inst_idx bb.bb_instructions) s = OK post` >>
  mp_tac (Q.INST [`inst` |-> `EL s.vs_inst_idx bb.bb_instructions`,
    `t` |-> `post`] decode_read_step_result) >> simp[] >>
  disch_then (qx_choose_then `w` assume_tac) >> qexists_tac `w` >>
  gvs[step_inst_non_invoke] >> qx_gen_tac `v` >>
  `pure_decode_run (TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
     (update_var out v s with vs_inst_idx := SUC s.vs_inst_idx)` by
      gvs[update_var_def, finite_mapTheory.FUPDATE_EQ] >>
  pop_assum mp_tac >>
  qspec_tac (`update_var out v s with vs_inst_idx := SUC s.vs_inst_idx`, `t`) >>
  qspec_tac (`m - s.vs_inst_idx`, `n`) >>
  qspec_tac (`DROP (SUC s.vs_inst_idx) bb.bb_instructions`, `xs`) >>
  POP_ASSUM_LIST (K all_tac) >>
  Induct >> simp[pure_decode_run_def] >>
  rpt gen_tac >> Cases_on `n` >> simp[TAKE, pure_decode_run_def] >> metis_tac[]
QED

Theorem decode_read_exec_block:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_read_at fn inst s ==>
  ?post. exec_block fuel ctx bb s = Abort Revert_abort post /\
         post = revert_state (set_returndata []
           (s with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by gvs[decode_read_at_def] >>
  `~is_terminator inst.inst_opcode` by fs[decode_read_at_def, is_terminator_def] >>
  drule_all decode_read_suffix >>
  disch_then (qspecl_then [`fuel`, `ctx`] (qx_choosel_then [`out`, `value`]
    (map_every assume_tac o CONJUNCTS))) >>
  first_x_assum (qspec_then `value` mp_tac) >>
  disch_then (mp_tac o MATCH_MP
    (SIMP_RULE (srw_ss()) [] (Q.SPECL [`DROP (SUC s.vs_inst_idx) bb.bb_instructions`,
      `update_var out value s with vs_inst_idx := SUC s.vs_inst_idx`]
      decode_abort_suffix_exec_block))) >>
  disch_then (qx_choose_then `post` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `post` >> conj_tac
  >- (once_rewrite_tac[exec_block_def] >> simp[]) >>
  `update_var out value s with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|> =
   s with <|vs_vars := post.vs_vars; vs_inst_idx := post.vs_inst_idx|>` by
    simp[update_var_def, venom_state_component_equality] >>
  metis_tac[]
QED
