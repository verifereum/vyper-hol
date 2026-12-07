Theory decodeAbortAsmTrial
Ancestors
  decodeAbortDefs contextRawReachable contextCodegenRel
  requestCutNativeAbortVisit dftGasFromListLocator dftGasInvOracleFrame
  asmSymBridge asmSem
  venomExecProps venomInstProps venomExecSemantics venomState venomInst venomEffects
  venomWf finite_map pred_set list rich_list arithmetic

Triviality update_var_same_value:
  ?prior. update_var out prior (update_var out value st) = update_var out value st
Proof
  qexists_tac `value` >> simp[update_var_def, FUPDATE_EQ]
QED

Triviality decode_read_output:
  inst_wf inst /\ decode_prefix_opcode inst.inst_opcode /\
  ~operand_only_opcode inst.inst_opcode /\ inst.inst_outputs = [out] /\
  step_inst_base inst st = OK next ==>
  ?value. update_var out value next = next
Proof
  Cases_on `inst.inst_opcode` >>
  simp[operand_only_opcode_def] >>
  simp[decode_prefix_opcode_def, is_terminator_def, is_alloca_op_def,
       is_raw_fmp_opcode_def, is_pseudo_def, write_effects_def, all_effects_def,
       empty_effects_def] >>
  simp[inst_wf_def, step_inst_base_opcode_eqs] >>
  simp[exec_read0_def, exec_read1_def, exec_gas_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  metis_tac[update_var_same_value]
QED

Triviality decode_prefix_noninvoke:
  decode_prefix_opcode op ==> op <> INVOKE /\ ~is_terminator op
Proof
  rw[decode_prefix_opcode_def] >> CCONTR_TAC >>
  gvs[write_effects_def, all_effects_def]
QED

Triviality decode_abort_cons:
  inst_wf i /\ decode_abort_run (i :: rest) st ==>
  (?post. i.inst_opcode <> INVOKE /\
          step_inst_base i st = Abort Revert_abort post /\
          post.vs_returndata = []) \/
  (?next. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
          step_inst_base i st = OK next /\
          decode_abort_run rest (next with vs_inst_idx := SUC st.vs_inst_idx))
Proof
  simp[decode_abort_run_def] >> strip_tac
  >- (gvs[decode_fault_at_def, step_inst_base_opcode_eqs] >>
      simp[revert_state_def, set_returndata_def]) >>
  drule decode_prefix_noninvoke >> strip_tac >> disj2_tac >>
  Cases_on `i.inst_outputs = [] \/ operand_only_opcode i.inst_opcode` >> gvs[] >>
  drule_all decode_read_output >> strip_tac >> metis_tac[]
QED

Triviality decode_abort_cursor:
  DROP st.vs_inst_idx bb.bb_instructions = i :: rest ==>
  st.vs_inst_idx < LENGTH bb.bb_instructions /\
  EL st.vs_inst_idx bb.bb_instructions = i /\
  DROP (SUC st.vs_inst_idx) bb.bb_instructions = rest
Proof
  strip_tac >>
  `st.vs_inst_idx < LENGTH bb.bb_instructions` by
    (qpat_assum `DROP _ _ = _::_` (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
     simp[LENGTH_DROP] >> decide_tac) >>
  drule DROP_EL_CONS >> fs[ADD1]
QED

Theorem decode_abort_suffix_exec_block:
  !suffix st.
    DROP st.vs_inst_idx bb.bb_instructions = suffix /\
    EVERY inst_wf suffix /\ decode_abort_run suffix st ==>
    ?post. exec_block fuel ctx bb st = Abort Revert_abort post /\
           post.vs_returndata = []
Proof
  Induct >- simp[decode_abort_run_def] >> rpt gen_tac >> strip_tac >>
  drule decode_abort_cursor >> strip_tac >>
  `get_instruction bb st.vs_inst_idx = SOME h` by simp[get_instruction_def] >>
  `inst_wf h /\ EVERY inst_wf suffix` by fs[] >>
  drule_all decode_abort_cons >> strip_tac >>
  simp[Once exec_block_def, step_inst_non_invoke] >>
  first_x_assum irule >> simp[]
QED

Triviality decode_abort_suffix_visit:
  !suffix st i.
    DROP st.vs_inst_idx bb.bb_instructions = suffix /\
    EVERY inst_wf suffix /\ decode_abort_run suffix st /\
    lookup_block st.vs_current_bb fn.fn_blocks = SOME bb /\
    wf_function fn /\ raw_reachable vs C fn i st ==>
    ?j t post. raw_reachable vs C fn j t /\ j.inst_opcode <> INVOKE /\
       step_inst_base j t = Abort Revert_abort post /\ post.vs_returndata = []
Proof
  Induct >- simp[decode_abort_run_def] >> rpt gen_tac >> strip_tac >>
  drule decode_abort_cursor >> strip_tac >>
  drule raw_reachable_active >> strip_tac >>
  `i = h` by
    (fs[active_inst_def, wf_function_def] >>
     `lookup_block st.vs_current_bb fn.fn_blocks = SOME bb'` by
       (irule MEM_lookup_block >> fs[fn_labels_def]) >> gvs[]) >>
  `inst_wf h /\ EVERY inst_wf suffix` by fs[] >>
  drule_all decode_abort_cons >> strip_tac >- metis_tac[] >>
  `step_inst 0 C h st = OK next` by simp[step_inst_non_invoke] >>
  drule_all step_preserves_control_flow >> strip_tac >>
  Cases_on `suffix` >- fs[decode_abort_run_def] >>
  qpat_assum `DROP (SUC _) _ = _::_`
    (strip_assume_tac o MATCH_MP
      (Q.INST [`st` |-> `next with vs_inst_idx := SUC st.vs_inst_idx`] decode_abort_cursor
       |> SIMP_RULE (srw_ss()) [])) >>
  qabbrev_tac `step_i = EL (SUC st.vs_inst_idx) bb.bb_instructions` >>
  `active_inst fn step_i (next with vs_inst_idx := SUC st.vs_inst_idx)` by
    (simp[active_inst_def] >> qexists_tac `bb` >>
     metis_tac[lookup_block_label, lookup_block_MEM]) >>
  `raw_reachable vs C fn step_i (next with vs_inst_idx := SUC st.vs_inst_idx)` by
    metis_tac[raw_reachable_next] >>
  qpat_assum `!st i. _`
    (qspecl_then [`next with vs_inst_idx := SUC st.vs_inst_idx`, `step_i`] mp_tac) >>
  simp[]
QED

Theorem decode_abort_context_empty_payload:
  EVERY wf_function C.ctx_functions /\ fn_inst_wf fn /\
  raw_reachable vs C fn i st /\ in_decode_abort_prefix fn st /\
  run_context fuel C vs = Abort Revert_abort vf ==>
  vf.vs_returndata = []
Proof
  strip_tac >>
  `wf_function fn` by metis_tac[raw_reachable_members, EVERY_MEM] >>
  fs[in_decode_abort_prefix_def] >>
  `EVERY inst_wf (DROP st.vs_inst_idx bb.bb_instructions)` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     drule MEM_DROP_IMP >>
     fs[fn_inst_wf_def] >> metis_tac[lookup_block_MEM]) >>
  qspecl_then [`DROP st.vs_inst_idx bb.bb_instructions`, `st`, `i`]
    mp_tac decode_abort_suffix_visit >> simp[] >>
  disch_then (qx_choosel_then [`abort_i`, `abort_st`, `post`] strip_assume_tac) >>
  drule_all (Q.INST [`inst` |-> `abort_i`, `t` |-> `abort_st`] raw_reachable_trace) >>
  disch_then (qx_choosel_then [`later`, `path`, `depth`] strip_assume_tac) >>
  drule_all native_trace_context_primitive_abort >> strip_tac >>
  Cases_on `C.ctx_entry` >> fs[run_context_def] >>
  rename1 `C.ctx_entry = SOME entry_name` >>
  Cases_on `lookup_function entry_name C.ctx_functions` >> fs[] >>
  rename1 `lookup_function entry_name C.ctx_functions = SOME entry_fn` >>
  Cases_on `fn_entry_label entry_fn` >> fs[run_function_def] >>
  rename1 `fn_entry_label entry_fn = SOME lbl` >>
  `fuel <= MAX fuel later /\ later <= MAX fuel later` by simp[] >>
  `run_blocks (MAX fuel later) C entry_fn
      (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>) = Abort Revert_abort vf` by
    (irule (CONJUNCT2 (CONJUNCT2 fuel_mono)) >> simp[] >> qexists_tac `fuel` >> simp[]) >>
  `run_blocks (MAX fuel later) C entry_fn
      (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>) = Abort Revert_abort post` by
    (irule (CONJUNCT2 (CONJUNCT2 fuel_mono)) >> simp[] >> qexists_tac `later` >> simp[]) >>
  gvs[]
QED

Theorem decode_abort_read_nonstatic:
  raw_reachable vs C fn i st /\ ~vs.vs_call_ctx.cc_static /\
  st.vs_call_ctx = fetch.as_call_ctx /\ asm_sym_rel_own lo p env own fetch ss ==>
  ~st.vs_call_ctx.cc_static /\ ~fetch.as_call_ctx.cc_static /\
  ~ss.sym_base.as_call_ctx.cc_static
Proof
  strip_tac >> drule raw_reachable_call_ctx >> fs[asm_sym_rel_own_def]
QED
