Theory decodeSuffixTrace
Ancestors
  decodeProtectedSuffix decodeReadSelected decodeSuffixAssertOwn decodeSuffixOrdinary
  decodeAbortDefs fnFramePrefix fnFrameSymbolicPrefix fnBlockBodySteps
  asmOwnProtectedTrace asmOwnDecodeReadValue
  codegenSymRel contextCodegenRel asmSpliceOwn asmSymSem asmSem
  venomState venomInst venomWf venomExecProofs
  finite_map list rich_list arithmetic

Triviality decode_suffix_head:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  DROP s.vs_inst_idx bb.bb_instructions = i :: tail ==>
  active_inst fn i s /\ DROP (SUC s.vs_inst_idx) bb.bb_instructions = tail
Proof
  strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (qpat_assum `DROP _ _ = _::_` (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
     simp[LENGTH_DROP] >> decide_tac) >>
  drule DROP_CONS_EL >> strip_tac >>
  fs[active_inst_def] >> qexists_tac `bb` >>
  simp[] >> metis_tac[lookup_block_MEM, lookup_block_label]
QED

Triviality decode_suffix_success_mode:
  (~allow_own \/ target_code = own) /\
  sym_steps_mode allow_own p env own n ss = SymOK bs ==>
  sym_steps_own p env target_code n ss = SymOK bs
Proof
  Cases_on `allow_own` >> simp[sym_steps_mode_def] >> strip_tac >>
  metis_tac[SIMP_RULE bool_ss [sym_steps_mode_def]
    (Q.INST [`allow_own` |-> `T`] sym_steps_mode_ok)]
QED

Triviality decode_suffix_revert_mode:
  (~allow_own \/ target_code = own) /\
  sym_steps_mode allow_own p env own n ss = SymRevert out ==>
  sym_steps_own p env target_code n ss = SymRevert out
Proof
  Cases_on `allow_own` >> simp[sym_steps_mode_def] >> strip_tac >>
  mp_tac (Q.INST [`allow_own` |-> `T`, `own` |-> `target_code`]
    sym_steps_mode_nonbad) >>
  disch_then (qspecl_then [`n`,`ss`] mp_tac) >>
  simp[sym_steps_mode_def]
QED

Triviality decode_selected_active:
  focus_s7_symbolic_context_own allow_own unit p /\ code_labels_agree p lo /\
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\ active_inst fn i s /\ in_decode_abort_prefix fn s /\
  (i.inst_opcode = MLOAD \/ i.inst_opcode = ILOAD \/ i.inst_opcode = SHA3) ==>
  ?out n smid off read_size stk.
    i.inst_outputs = [out] /\
    sym_steps p env n ss = SymOK smid /\
    smid.sym_base.as_pc < LENGTH p /\
    EL smid.sym_base.as_pc p = own_decode_read_opcode read_size /\
    smid.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
    smid.sym_base.as_requests = s.vs_requests /\
    smid.sym_base.as_call_ctx = s.vs_call_ctx /\
    !w. ?m b bs.
      sym_steps p env m (own_decode_read_result off read_size w smid) = SymOK bs /\
      active_frame_symbolic_plan_own lo env own rp unit cpl p fn
        ((update_var out w s) with vs_inst_idx := SUC s.vs_inst_idx)
        b ra rest mem0 ret srest labs bs
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qhdtm_x_assum `active_frame_symbolic_plan_own`
    (strip_assume_tac o REWRITE_RULE [active_frame_symbolic_plan_own_def]) >>
  drule_all decode_read_selected_numeric >> disch_then ACCEPT_TAC
QED

Theorem decode_active_protected_suffix:
  focus_s7_symbolic_context_own allow_own unit p /\ code_labels_agree p lo /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  (~allow_own \/ target_code = own) /\
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_abort_run (DROP s.vs_inst_idx bb.bb_instructions) s ==>
  asm_own_protected_trace p env target_code s.vs_requests
    (LENGTH (DROP s.vs_inst_idx bb.bb_instructions)) ss
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `Frame = \suffix u us. ?b.
    active_frame_symbolic_plan_own lo env own rp unit cpl p fn u b ra rest mem0
      ret srest labs us /\ lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
    DROP u.vs_inst_idx bb.bb_instructions = suffix` >>
  mp_tac (Q.INST [`Frame` |-> `Frame`, `own` |-> `target_code`,
    `rq` |-> `s.vs_requests`] decode_protected_suffix_if_steps) >>
  (impl_tac >- suspend "step") >>
  disch_then (qspecl_then [`DROP s.vs_inst_idx bb.bb_instructions`, `s`, `ss`] mp_tac) >>
  simp[Abbr `Frame`] >> metis_tac[]
QED

Resume decode_active_protected_suffix[step]:
  map_every qx_gen_tac [`suffix`,`u`,`us`] >>
  simp[Abbr `Frame`] >> strip_tac >>
  Cases_on `suffix` >- fs[decode_abort_run_def] >>
  rename1 `decode_abort_run (i :: tail) u` >>
  drule_all decode_suffix_head >> strip_tac >>
  `in_decode_abort_prefix fn u` by (simp[in_decode_abort_prefix_def] >> metis_tac[]) >>
  Cases_on `decode_fault_at i u`
  >- (disj1_tac >> simp[asm_own_protected_exit_def] >>
      drule_all decode_fault_active_exit >>
      disch_then (qx_choosel_then [`n`,`out`] strip_assume_tac) >>
      qexistsl_tac [`n`,`out`] >> simp[] >>
      drule_all decode_suffix_revert_mode >> simp[]) >>
  qpat_assum `decode_abort_run (i :: tail) u`
    (mp_tac o REWRITE_RULE [decode_abort_run_def]) >>
  simp[] >> strip_tac >>
  rename1 `step_inst_base i u = OK v` >>
  Cases_on `i.inst_opcode = MLOAD \/ i.inst_opcode = ILOAD \/ i.inst_opcode = SHA3`
  >- suspend "read" >> suspend "ordinary"
QED

Resume decode_active_protected_suffix[read]:
  drule_all decode_selected_active >>
  disch_then (qx_choosel_then [`out`,`n`,`smid`,`off`,`read_size`,`stk`] strip_assume_tac) >>
  drule_all decode_read_step_result >>
  disch_then (qx_choose_then `val0` strip_assume_tac) >>
  `!w. decode_abort_run tail
       (update_var out w u with vs_inst_idx := SUC u.vs_inst_idx)` by
    (qpat_assum `if _ then _ else _` mp_tac >>
     simp[] >> strip_tac >>
     gvs[operand_only_opcode_def, update_var_def, FUPDATE_EQ]) >>
  disj2_tac >> disj2_tac >>
  qexistsl_tac [`tail`,`n`,`smid`,`off`,`read_size`,`stk`] >>
  simp[] >>
  conj_tac >-
    (irule (SIMP_RULE bool_ss [sym_steps_mode_def]
      (Q.INST [`allow_own` |-> `T`] sym_steps_mode_ok)) >>
     first_assum ACCEPT_TAC) >>
  gen_tac >>
  qpat_assum `!w. ?m b bs. _`
    (qspec_then `w` (qx_choosel_then [`m`,`b1`,`bs`] strip_assume_tac)) >>
  qexistsl_tac [`update_var out w u with vs_inst_idx := SUC u.vs_inst_idx`,`bs`,`m`] >>
  simp[update_var_def] >>
  conj_tac >-
    (irule (SIMP_RULE bool_ss [sym_steps_mode_def]
      (Q.INST [`allow_own` |-> `T`] sym_steps_mode_ok)) >>
     first_assum ACCEPT_TAC) >>
  qexists_tac `b1` >> fs[update_var_def]
QED

Resume decode_active_protected_suffix[ordinary]:
  `i.inst_opcode <> MLOAD /\ i.inst_opcode <> ILOAD /\ i.inst_opcode <> SHA3` by
    (qpat_assum `~(_ \/ _)` mp_tac >> simp[DE_MORGAN_THM]) >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  drule_all decode_prefix_step_control >> strip_tac >>
  drule_all decode_ordinary_active_step >>
  disch_then (qx_choosel_then [`n`,`b1`,`bs`] strip_assume_tac) >>
  `decode_abort_run tail (v with vs_inst_idx := SUC u.vs_inst_idx)` by
    (Cases_on `i.inst_outputs = [] \/ operand_only_opcode i.inst_opcode` >> fs[] >>
     `inst_wf i` by
       (fs[active_frame_symbolic_plan_own_def] >>
        drule_all body_plan_active_inst_reloc >> strip_tac >>
        drule_all body_plan_inv_inst_reloc >> simp[]) >>
     drule_all_then strip_assume_tac decode_prefix_result_id >> metis_tac[]) >>
  disj2_tac >> disj1_tac >>
  qexistsl_tac [`tail`,`v with vs_inst_idx := SUC u.vs_inst_idx`,`bs`,`n`] >> simp[] >>
  conj_tac >- (drule_all decode_suffix_success_mode >> simp[]) >>
  qexists_tac `b1` >> first_assum ACCEPT_TAC
QED

Finalise decode_active_protected_suffix
