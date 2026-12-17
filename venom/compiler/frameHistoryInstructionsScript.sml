Theory frameHistoryInstructions
Ancestors
  frameHistoryCfg frameExecutionHistory frameCfgBoundary contextCodegenRel
  venomInstProps venomExecProofs venomWf venomExecSemantics venomState venomInst list rich_list
  basePtrProofs basePtrDefs ptrDiscipline finite_map words

Definition history_instruction_prefix_def:
  history_instruction_prefix fn h <=>
    !inst s bb j. h <> [] /\ LAST h = (inst,s) /\
      MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
      phi_prefix_length bb.bb_instructions <= j /\ j < s.vs_inst_idx ==>
      ?old_inst old_s. MEM (old_inst,old_s) (FRONT h) /\
        old_s.vs_current_bb = bb.bb_label /\ old_s.vs_inst_idx = j /\
        active_inst fn old_inst old_s /\
        old_inst = EL j bb.bb_instructions
End

Theorem enters_block_entry_index:
  enters_block fn s s1 ==>
    ?bb. MEM bb fn.fn_blocks /\ bb.bb_label = s1.vs_current_bb /\
      s1.vs_inst_idx = phi_prefix_length bb.bb_instructions
Proof
  strip_tac >> drule enters_block_control_labels >> strip_tac >>
  gvs[enters_block_def] >>
  drule lookup_block_MEM >> drule lookup_block_label >>
  rpt strip_tac >> goal_assum (drule_at Any) >> simp[]
QED

Theorem history_instruction_prefix_entry:
  wf_function fn /\ enters_block fn s t /\ h <> [] /\ LAST h = (i,t) ==>
    history_instruction_prefix fn h
Proof
  rpt strip_tac >> drule enters_block_entry_index >> strip_tac >>
  simp[history_instruction_prefix_def, LAST_APPEND] >> rpt strip_tac >>
  `bb = bb'` by metis_tac[same_label_same_block] >> gvs[]
QED

Theorem history_instruction_prefix_snoc:
  wf_function fn /\ history_instruction_prefix fn h /\ h <> [] /\
  LAST h = (i,s) /\ active_inst fn i s /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = SUC s.vs_inst_idx ==>
    history_instruction_prefix fn (h ++ [(i',t)])
Proof
  rpt strip_tac >>
  simp[history_instruction_prefix_def, LAST_APPEND, FRONT_APPEND] >>
  rpt strip_tac >> Cases_on `j = s.vs_inst_idx`
  >- (qexists_tac `s` >> gvs[active_inst_def] >>
      `bb = bb'` by metis_tac[same_label_same_block] >>
      gvs[] >> metis_tac[MEM_LAST_NOT_NIL]) >>
  `j < s.vs_inst_idx` by decide_tac >>
  gvs[history_instruction_prefix_def] >>
  first_x_assum drule_all >> strip_tac >>
  qexists_tac `old_s` >> simp[] >>
  metis_tac[APPEND_FRONT_LAST, MEM_APPEND]
QED

Theorem frame_history_instruction_prefix_invariant:
  !vs0 ctx stk PG G tn fn inst s hs h.
    frame_history vs0 ctx stk PG G tn fn inst s hs h ==>
    EVERY wf_function ctx.ctx_functions ==>
    MEM fn ctx.ctx_functions /\ history_instruction_prefix fn h /\
    h <> [] /\ LAST h = (inst,s) /\
    LIST_REL (\f h0. MEM f.cf_fn ctx.ctx_functions /\
      active_inst f.cf_fn f.cf_inst f.cf_state /\
      history_instruction_prefix f.cf_fn h0 /\
      h0 <> [] /\ LAST h0 = (f.cf_inst,f.cf_state)) stk hs
Proof
  ho_match_mp_tac frame_history_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> disch_tac
  >- (drule lookup_function_MEM >> strip_tac >> simp[] >>
      irule history_instruction_prefix_entry >>
      simp[] >> metis_tac[EVERY_MEM])
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >> suspend "ret"
QED

Resume frame_history_instruction_prefix_invariant[next]:
  gvs[LAST_APPEND] >>
  drule_all step_preserves_control_flow >> strip_tac >>
  irule history_instruction_prefix_snoc >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[EVERY_MEM]
QED

Resume frame_history_instruction_prefix_invariant[block]:
  gvs[LAST_APPEND] >> irule history_instruction_prefix_entry >>
  simp[LAST_APPEND] >> metis_tac[EVERY_MEM]
QED

Resume frame_history_instruction_prefix_invariant[call]:
  gvs[] >> drule lookup_function_MEM >> strip_tac >> simp[] >>
  irule history_instruction_prefix_entry >>
  simp[] >> metis_tac[EVERY_MEM]
QED

Resume frame_history_instruction_prefix_invariant[ret]:
  gvs[LAST_APPEND] >>
  drule return_binding_current_bb >> strip_tac >>
  irule history_instruction_prefix_snoc >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[EVERY_MEM]
QED

Finalise frame_history_instruction_prefix_invariant

Theorem frame_history_current_instruction_prefix:
  EVERY wf_function ctx.ctx_functions /\
  frame_history vs0 ctx stk PG G tn fn inst s hs h ==>
    history_instruction_prefix fn h
Proof
  metis_tac[frame_history_instruction_prefix_invariant]
QED

Theorem frame_history_saved_instruction_prefix:
  EVERY wf_function ctx.ctx_functions /\
  frame_history vs0 ctx stk PG G tn fn inst s hs h ==>
    LIST_REL (\f h0. history_instruction_prefix f.cf_fn h0) stk hs
Proof
  rpt strip_tac >> drule frame_history_instruction_prefix_invariant >> simp[] >>
  strip_tac >> irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[]
QED

Theorem frame_history_saved_instruction_prefix_at:
  EVERY wf_function ctx.ctx_functions /\
  frame_history vs0 ctx stk PG G tn fn inst s hs h /\ n < LENGTH stk ==>
    history_instruction_prefix (EL n stk).cf_fn (EL n hs)
Proof
  rpt strip_tac >> drule_all frame_history_saved_instruction_prefix >>
  simp[LIST_REL_EL_EQN]
QED

Theorem frame_reachable_instruction_histories:
  EVERY wf_function ctx.ctx_functions /\
  frame_reachable vs0 ctx stk PG G tn fn inst s ==>
  ?hs h. frame_history vs0 ctx stk PG G tn fn inst s hs h /\
    history_instruction_prefix fn h /\
    LIST_REL (\f h0. history_instruction_prefix f.cf_fn h0) stk hs
Proof
  rpt strip_tac >> drule frame_reachable_has_history >> strip_tac >>
  goal_assum (drule_at Any) >>
  metis_tac[frame_history_current_instruction_prefix,
            frame_history_saved_instruction_prefix]
QED

Theorem bp_dalloca_root_step[local]:
  inst.inst_opcode = DALLOCA /\
  inst.inst_operands = [size_op] /\ inst.inst_outputs = [out] /\
  allocas_below_fmp s /\ step_inst fuel ctx inst s = OK t ==>
  bp_get_ptrs (SND (bp_handle_inst bp inst)) out =
    [Ptr (Allocation inst.inst_id) (SOME 0)] /\
  lookup_var out t = SOME s.vs_fmp /\
  t.vs_allocas = s.vs_allocas /\
  (!v. v <> out ==> lookup_var v t = lookup_var v s) /\
  (!aid off len. FLOOKUP t.vs_allocas aid = SOME (off,len) ==>
    off + len <= w2n s.vs_fmp)
Proof
  strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  asm_simp_tac (srw_ss ()) [step_inst_non_invoke, Once step_inst_base_def] >>
  Cases_on `eval_operand size_op s` >> simp[] >> disch_then (SUBST1_TAC o SYM) >>
  simp[bp_handle_inst_def, bp_inst_output_def, listTheory.oHD_def, inst_output_def, ptr_from_alloca_def, bp_get_ptrs_def,
       update_var_def, lookup_var_def, FLOOKUP_UPDATE] >>
  fs[allocas_below_fmp_def] >> rpt strip_tac >>
  first_x_assum drule >> decide_tac
QED

Theorem bp_bump_root_step[local]:
  inst.inst_opcode = BUMP /\ inst.inst_operands = [base_op;size_op] /\
  inst.inst_outputs = [out;next] /\ out <> next /\
  step_inst fuel ctx inst s = OK t ==>
  ?b sz.
    eval_operand base_op s = SOME b /\ eval_operand size_op s = SOME sz /\
    bp_get_ptrs (SND (bp_handle_inst bp inst)) out =
      [Ptr (Allocation inst.inst_id) (SOME 0)] /\
    bp_get_ptrs (SND (bp_handle_inst bp inst)) next = bp_get_ptrs bp next /\
    lookup_var out t = SOME b /\ lookup_var next t = SOME (b + sz) /\
    t.vs_allocas = s.vs_allocas /\ t.vs_fmp = s.vs_fmp /\
    (!v. v <> out /\ v <> next ==> lookup_var v t = lookup_var v s)
Proof
  strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  asm_simp_tac (srw_ss ()) [step_inst_non_invoke, Once step_inst_base_def] >>
  Cases_on `eval_operand base_op s` >> simp[] >>
  Cases_on `eval_operand size_op s` >> simp[] >> disch_then (SUBST1_TAC o SYM) >>
  simp[bp_handle_inst_def, bp_inst_output_def, listTheory.oHD_def, ptr_from_alloca_def, bp_get_ptrs_def,
       update_var_def, lookup_var_def, FLOOKUP_UPDATE, word_add_def]
QED

Theorem bp_dynamic_root_at_frame_history:
  frame_history s0 ctx stk PG G tn fn inst s hs h /\
  step_inst fuel ctx inst s = OK t /\
  (inst.inst_opcode = DALLOCA /\ inst.inst_outputs = [out] /\
    inst.inst_operands = [size_op] /\ allocas_below_fmp s \/
   inst.inst_opcode = BUMP /\ inst.inst_outputs = [out;next] /\
    inst.inst_operands = [base_op;size_op] /\ out <> next) ==>
  ?event b.
    SUC event = LENGTH h /\ EL event h = (inst,s) /\
    bp_dynamic_root_event h event inst.inst_id (w2n b) /\
    lookup_var out t = SOME b /\
    bp_get_ptrs (SND (bp_handle_inst bp inst)) out =
      [Ptr (Allocation inst.inst_id) (SOME 0)] /\
    t.vs_allocas = s.vs_allocas /\
    (inst.inst_opcode = DALLOCA ==>
      !aid off len. FLOOKUP t.vs_allocas aid = SOME (off,len) ==>
        off + len <= w2n b)
Proof
  strip_tac >>
  drule frame_history_current_endpoint >> strip_tac >>
  qexists_tac `PRE (LENGTH h)` >>
  simp[GSYM LAST_EL] >>
  `0 < LENGTH h` by simp[listTheory.LENGTH_NON_NIL] >> simp[]
  >-
    (qexists_tac `s.vs_fmp` >> drule_all bp_dalloca_root_step >> simp[] >>
     strip_tac >>
     gvs[bp_dynamic_root_event_def, GSYM LAST_EL, step_inst_non_invoke,
         bp_inst_output_def, inst_output_def, n2w_w2n] >>
     metis_tac[]) >>
  drule_all bp_bump_root_step >>
  disch_then (qspec_then `bp` strip_assume_tac) >>
  qexists_tac `b` >> simp[] >>
  gvs[bp_dynamic_root_event_def, GSYM LAST_EL, step_inst_non_invoke,
      bp_inst_output_def, oHD_def, n2w_w2n] >>
  metis_tac[]
QED
