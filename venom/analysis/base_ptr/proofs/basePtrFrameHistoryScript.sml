Theory basePtrFrameHistory
Ancestors
  basePtrProofs basePtrDefs frameHistoryInstructions frameExecutionHistory
  ptrDiscipline venomExecSemantics venomState venomInst finite_map list words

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
