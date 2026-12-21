(* In a reachable frame, two operands that the ASSIGNs before the current
   instruction of the block make the same evaluate to the same value. *)
Theory frameReachableAssignAlias
Ancestors
  ptrDiscipline contextCodegenRel venomExecSemantics venomState venomInst
  venomWf venomExecProofs venomInstProofs venomInstProofs1
  analysisSimProofsBase simplifyCfgFrameRf frameHistoryInstructions
  frameHistoryCfg

Theorem frame_alias_entry_index:
  enters_block fn s t /\ lookup_block t.vs_current_bb fn.fn_blocks = SOME bb ==>
  t.vs_inst_idx = phi_prefix_length bb.bb_instructions
Proof
  rw[enters_block_def] >>
  drule_then assume_tac venomExecProofsTheory.eval_phis_preserves_current_bb >> gvs[]
QED

Theorem frame_alias_phi_prefix:
  same_after_assigns (REVERSE (TAKE (phi_prefix_length xs) xs)) p q ==> p = q
Proof
  `EVERY (\i. i.inst_opcode <> ASSIGN)
     (REVERSE (TAKE (phi_prefix_length xs) xs))` by
    (simp[rich_listTheory.EVERY_REVERSE, listTheory.EVERY_MEM] >>
     qspec_then `xs` mp_tac phi_prefix_all_phi >>
     simp[listTheory.EVERY_MEM] >> strip_tac >> rpt strip_tac >>
     first_x_assum drule >> simp[]) >>
  simp[scfg_same_after_nonassigns]
QED

Theorem frame_alias_at_entry[local]:
  enters_block fn s t /\ lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
  same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb.bb_instructions)) p q ==>
  eval_operand p t = eval_operand q t
Proof
  strip_tac >> drule_all frame_alias_entry_index >> strip_tac >>
  gvs[] >> drule frame_alias_phi_prefix >> simp[]
QED

Theorem frame_alias_step_operand:
  step_inst fuel ctx inst s = OK t /\
  step_back_assign inst op = SOME op' ==>
  eval_operand op t = eval_operand op' s
Proof
  rpt strip_tac >> Cases_on `op` >>
  gvs[step_back_assign_def, eval_operand_def]
  >- (rename1 `lookup_var v t = _` >> Cases_on `MEM v inst.inst_outputs` >>
      gvs[AllCaseEqs()]
      >- (Cases_on `inst.inst_operands` >> gvs[] >>
          gvs[step_inst_non_invoke, step_inst_base_def,
              AllCaseEqs(), lookup_var_def, update_var_def, finite_mapTheory.FLOOKUP_UPDATE])
      >> simp[eval_operand_def] >>
      Cases_on `is_terminator inst.inst_opcode` >>
      metis_tac[venomExecProofsTheory.step_terminator_preserves_vars,
                venomInstProofsTheory.step_preserves_non_output_vars])
  >> metis_tac[step_inst_preserves_labels_always]
QED

Theorem frame_alias_advance_cons[local]:
  (!p q. same_after_assigns xs p q ==> eval_operand p s = eval_operand q s) /\
  (!p old. step_back_assign i p = SOME old ==> eval_operand p t = eval_operand old s) ==>
  !p q. same_after_assigns (i::xs) p q ==> eval_operand p t = eval_operand q t
Proof
  rpt strip_tac >> Cases_on `p = q` >- simp[] >>
  Cases_on `step_back_assign i p` >> Cases_on `step_back_assign i q` >>
  gvs[same_after_assigns_def] >> metis_tac[]
QED

Theorem frame_alias_advance:
  get_instruction bb s.vs_inst_idx = SOME i /\
  (!p q. same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
          eval_operand p s = eval_operand q s) /\
  (!a b. step_back_assign i a = SOME b ==> eval_operand a t = eval_operand b s) ==>
  !p q. same_after_assigns (REVERSE (TAKE (SUC s.vs_inst_idx) bb.bb_instructions)) p q ==>
    eval_operand p (t with vs_inst_idx := SUC s.vs_inst_idx) =
    eval_operand q (t with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  simp[instIdxIndepTheory.eval_op_inst_idx] >>
  strip_tac >>
  `TAKE (SUC s.vs_inst_idx) bb.bb_instructions = SNOC i (TAKE s.vs_inst_idx bb.bb_instructions)` by
    gvs[get_instruction_def, AllCaseEqs(), rich_listTheory.TAKE_SUC_BY_TAKE] >>
  simp[listTheory.REVERSE_SNOC] >> match_mp_tac frame_alias_advance_cons >> simp[]
QED

Theorem frame_alias_step_cons:
  (!p q. same_after_assigns xs p q ==> eval_operand p s = eval_operand q s) /\
  step_inst fuel C i s = OK t ==>
  !p q. same_after_assigns (i::xs) p q ==> eval_operand p t = eval_operand q t
Proof
  strip_tac >> match_mp_tac frame_alias_advance_cons >> simp[] >>
  rpt strip_tac >> drule_all frame_alias_step_operand >> simp[]
QED

Theorem frame_alias_step_advance:
  get_instruction bb s.vs_inst_idx = SOME i /\
  (!p q. same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
          eval_operand p s = eval_operand q s) /\
  step_inst fuel C i s = OK t ==>
  !p q. same_after_assigns (REVERSE (TAKE (SUC s.vs_inst_idx) bb.bb_instructions)) p q ==>
    eval_operand p (t with vs_inst_idx := SUC s.vs_inst_idx) =
    eval_operand q (t with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >> match_mp_tac frame_alias_advance >> simp[] >>
  rpt strip_tac >> drule_all frame_alias_step_operand >> simp[]
QED

Theorem frame_alias_return_operand[local]:
  i.inst_opcode = INVOKE /\ step_back_assign i p = SOME old /\
  bind_outputs i.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state s callee)) = SOME t ==>
  eval_operand p t = eval_operand old s
Proof
  rpt strip_tac >>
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

Theorem frame_alias_advance_at[local]:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  t.vs_current_bb = s.vs_current_bb /\
  (!p old. step_back_assign i p = SOME old ==> eval_operand p t = eval_operand old s) /\
  (!bb p q. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
    eval_operand p s = eval_operand q s) ==>
  !bb p q. lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    same_after_assigns (REVERSE (TAKE (SUC s.vs_inst_idx) bb.bb_instructions)) p q ==>
    eval_operand p (t with vs_inst_idx := SUC s.vs_inst_idx) =
    eval_operand q (t with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  rpt strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME i` by
    (gvs[active_inst_def, fn_labels_def] >>
     drule_all venomExecProofsTheory.MEM_lookup_block >> strip_tac >>
     gvs[get_instruction_def]) >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[] >>
  qpat_assum `!bb p q. _ ==> eval_operand p s = eval_operand q s`
    (qspec_then `bb` assume_tac) >>
  irule frame_alias_advance >>
  goal_assum (drule_at (Pat `get_instruction`)) >> metis_tac[]
QED

Theorem frame_alias_reachable_invariant:
  !vs C stk PG G tn fn inst s.
  frame_reachable F vs C stk PG G tn fn inst s ==>
  MEM fn C.ctx_functions /\
  (!bb p q. ALL_DISTINCT (fn_labels fn) /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
    eval_operand p s = eval_operand q s) /\
  EVERY (\f. MEM f.cf_fn C.ctx_functions /\
    active_inst f.cf_fn f.cf_inst f.cf_state /\ f.cf_inst.inst_opcode = INVOKE /\
    (!bb p q. ALL_DISTINCT (fn_labels f.cf_fn) /\
      lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks = SOME bb /\
      same_after_assigns (REVERSE (TAKE f.cf_state.vs_inst_idx bb.bb_instructions)) p q ==>
      eval_operand p f.cf_state = eval_operand q f.cf_state)) stk
Proof
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac
  >- (drule lookup_function_MEM >> strip_tac >> simp[] >>
      rpt strip_tac >> drule_all frame_alias_at_entry >> simp[])
  >- (simp[] >>
      drule_all venomInstProofsTheory.step_preserves_control_flow >> strip_tac >>
      rpt strip_tac >> irule frame_alias_advance_at >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl_tac [`bb`, `fn`, `inst`] >> simp[] >>
      rpt strip_tac >> drule_all frame_alias_step_operand >> simp[])
  >- (simp[] >>
      rpt strip_tac >> drule_all frame_alias_at_entry >> simp[])
  >- (drule lookup_function_MEM >> strip_tac >> simp[] >>
      rpt strip_tac >> drule_all frame_alias_at_entry >> simp[]) >>
  gvs[] >>
  drule return_binding_current_bb >> strip_tac >>
  rpt strip_tac >> irule frame_alias_advance_at >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`bb`, `f.cf_fn`, `f.cf_inst`] >> simp[] >>
  rpt strip_tac >> drule_all frame_alias_return_operand >> simp[]
QED

Theorem frame_reachable_same_after_assigns_eval:
  frame_reachable F vs C stk PG G tn fn inst s /\
  EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions /\
  MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
  same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
  eval_operand p s = eval_operand q s
Proof
  strip_tac >> drule frame_alias_reachable_invariant >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[listTheory.EVERY_MEM] >>
  first_x_assum irule >> simp[] >> qexists_tac `bb` >> simp[] >>
  irule venomExecProofsTheory.MEM_lookup_block >> fs[fn_labels_def]
QED
