(* In a reachable frame, two operands that the ASSIGNs before the current
   instruction of the block make the same evaluate to the same value. *)
Theory frameReachableAssignAlias
Ancestors
  ptrDiscipline contextCodegenRel venomExecSemantics venomState venomInst
  venomWf venomExecProofs venomInstProofs venomInstProofs1
  analysisSimProofsBase simplifyCfgFrameRf frameHistoryInstructions
  frameHistoryCfg

Theorem frame_alias_block_unique[local]:
  ALL_DISTINCT (fn_labels fn) /\ MEM bb fn.fn_blocks /\
  MEM bb' fn.fn_blocks /\ bb.bb_label = bb'.bb_label ==> bb = bb'
Proof
  simp[fn_labels_def] >> metis_tac[venomExecProofsTheory.MEM_lookup_block, optionTheory.SOME_11]
QED

Theorem frame_alias_at_entry[local]:
  !fn s t. ALL_DISTINCT (fn_labels fn) /\ enters_block fn s t ==>
  !bb p q. MEM bb fn.fn_blocks /\ bb.bb_label = t.vs_current_bb /\
    same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb.bb_instructions)) p q ==>
    eval_operand p t = eval_operand q t
Proof
  rpt strip_tac >> drule enters_block_entry_index >>
  disch_then (qx_choose_then `entry_bb` strip_assume_tac) >>
  `entry_bb = bb` by metis_tac[frame_alias_block_unique] >> gvs[] >>
  `EVERY (\i. i.inst_opcode <> ASSIGN)
     (REVERSE (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions))` by
    (simp[rich_listTheory.EVERY_REVERSE, listTheory.EVERY_MEM] >>
     qspec_then `bb.bb_instructions` mp_tac phi_prefix_all_phi >>
     simp[listTheory.EVERY_MEM] >> strip_tac >> rpt strip_tac >> first_x_assum drule >> simp[]) >>
  metis_tac[scfg_same_after_nonassigns]
QED

(* Transport from the old prefix after appending one executable instruction.
   The same argument applies to a step_inst result and to an INVOKE return. *)

Theorem frame_alias_advance[local]:
  !fn i s t. ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  t.vs_current_bb = s.vs_current_bb /\
  (!p old. step_back_assign i p = SOME old ==>
    eval_operand p (t with vs_inst_idx := SUC s.vs_inst_idx) = eval_operand old s) /\
  (!bb p q. MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
    same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
    eval_operand p s = eval_operand q s) ==>
  !bb p q. MEM bb fn.fn_blocks /\ bb.bb_label = t.vs_current_bb /\
    same_after_assigns (REVERSE (TAKE (SUC s.vs_inst_idx) bb.bb_instructions)) p q ==>
    eval_operand p (t with vs_inst_idx := SUC s.vs_inst_idx) =
    eval_operand q (t with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  rpt strip_tac >> Cases_on `p = q` >- simp[] >>
  qpat_x_assum `active_inst fn i s` mp_tac >>
  simp[active_inst_def] >> disch_then (qx_choose_then `active_bb` strip_assume_tac) >>
  `active_bb = bb` by metis_tac[frame_alias_block_unique] >>
  qpat_x_assum `active_bb = bb` SUBST_ALL_TAC >> gvs[] >>
  Cases_on `step_back_assign (EL s.vs_inst_idx bb.bb_instructions) p` >>
  Cases_on `step_back_assign (EL s.vs_inst_idx bb.bb_instructions) q` >>
  gvs[rich_listTheory.TAKE_SUC_BY_TAKE, listTheory.REVERSE_SNOC, same_after_assigns_def] >>
  metis_tac[]
QED

Theorem frame_alias_step_operand[local]:
  step_inst fuel C i s = OK t /\ ~is_terminator i.inst_opcode /\
  i.inst_opcode <> INVOKE /\ step_back_assign i p = SOME old ==>
  eval_operand p (t with vs_inst_idx := n) = eval_operand old s
Proof
  simp[instIdxIndepTheory.eval_op_inst_idx] >>
  rpt strip_tac >> Cases_on `p` >> gvs[step_back_assign_def, eval_operand_def]
  >- (rename1 `MEM v i.inst_outputs` >> Cases_on `MEM v i.inst_outputs` >>
      gvs[AllCaseEqs()]
      >- (Cases_on `i.inst_operands` >> gvs[] >>
          gvs[step_inst_non_invoke, step_inst_base_def, AllCaseEqs(),
              lookup_var_def, update_var_def, finite_mapTheory.FLOOKUP_UPDATE]) >>
      simp[eval_operand_def] >>
      metis_tac[venomInstProofsTheory.step_preserves_non_output_vars]) >>
  metis_tac[venomExecProofsTheory.step_inst_preserves_labels_always]
QED

Theorem frame_alias_return_operand[local]:
  i.inst_opcode = INVOKE /\ step_back_assign i p = SOME old /\
  bind_outputs i.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state s callee)) = SOME t ==>
  eval_operand p (t with vs_inst_idx := n) = eval_operand old s
Proof
  simp[instIdxIndepTheory.eval_op_inst_idx] >> rpt strip_tac >>
  `old = p` by (irule scfg_step_back_nonassign >> qexists_tac `i` >> simp[]) >>
  `!v. p = Var v ==> ~MEM v i.inst_outputs` by
    (rpt strip_tac >> gvs[step_back_assign_def, AllCaseEqs()]) >>
  `eval_operand p t = eval_operand p (adopt_return_fmp ret (merge_callee_state s callee))` by
    (gvs[bind_outputs_def, AllCaseEqs()] >>
     irule simplifyCfgPhiSemanticsTheory.scfg_snapshot_operand_stable >>
     simp[listTheory.MAP_ZIP]) >>
  Cases_on `p` >> Cases_on `ret.iret_adopt_fmp` >>
  gvs[eval_operand_def, lookup_var_def, adopt_return_fmp_def, merge_callee_state_def]
QED

Theorem frame_alias_reachable_invariant[local]:
  !vs C stk PG G tn fn inst s.
  frame_reachable vs C stk PG G tn fn inst s ==>
  EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions ==>
  MEM fn C.ctx_functions /\
  (!bb p q. MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
    same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
    eval_operand p s = eval_operand q s) /\
  EVERY (\f. MEM f.cf_fn C.ctx_functions /\
    active_inst f.cf_fn f.cf_inst f.cf_state /\ f.cf_inst.inst_opcode = INVOKE /\
    (!bb p q. MEM bb f.cf_fn.fn_blocks /\ bb.bb_label = f.cf_state.vs_current_bb /\
      same_after_assigns (REVERSE (TAKE f.cf_state.vs_inst_idx bb.bb_instructions)) p q ==>
      eval_operand p f.cf_state = eval_operand q f.cf_state)) stk
Proof
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> disch_tac
  >- (drule lookup_function_MEM >> strip_tac >> simp[] >>
      match_mp_tac frame_alias_at_entry >> goal_assum (drule_at Any) >> fs[listTheory.EVERY_MEM])
  >- (first_x_assum (drule_then strip_assume_tac) >> simp[] >>
      drule_all venomInstProofsTheory.step_preserves_control_flow >> strip_tac >>
      match_mp_tac frame_alias_advance >> simp[] >> qexists_tac `inst` >> simp[] >>
      conj_tac >- fs[listTheory.EVERY_MEM] >>
      conj_tac >- (rpt strip_tac >> drule_all frame_alias_step_operand >> simp[]) >>
      metis_tac[])
  >- (first_x_assum (drule_then strip_assume_tac) >> simp[] >>
      match_mp_tac frame_alias_at_entry >> goal_assum (drule_at Any) >> fs[listTheory.EVERY_MEM])
  >- (first_x_assum (drule_then strip_assume_tac) >>
      drule lookup_function_MEM >> strip_tac >> simp[] >> conj_tac
      >- (match_mp_tac frame_alias_at_entry >> goal_assum (drule_at Any) >>
          fs[listTheory.EVERY_MEM]) >>
      metis_tac[]) >>
  first_x_assum (drule_then strip_assume_tac) >> gvs[] >>
  drule return_binding_current_bb >> strip_tac >>
  match_mp_tac frame_alias_advance >> simp[] >>
  qexists_tac `f.cf_inst` >> simp[] >>
  conj_tac >- fs[listTheory.EVERY_MEM] >>
  conj_tac >- (rpt strip_tac >> drule_all frame_alias_return_operand >> simp[]) >>
  metis_tac[]
QED

Theorem frame_reachable_same_after_assigns_eval:
  frame_reachable vs C stk PG G tn fn inst s /\
  EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions /\
  MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
  same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
  eval_operand p s = eval_operand q s
Proof
  rpt strip_tac >> drule_all frame_alias_reachable_invariant >> strip_tac >>
  first_x_assum irule >> qexists_tac `bb` >> simp[]
QED
