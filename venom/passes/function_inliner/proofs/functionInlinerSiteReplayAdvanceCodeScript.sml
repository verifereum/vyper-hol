Theory functionInlinerSiteReplayAdvanceCode
Ancestors
  fnFrameRequestPrefix[qualified,ignore_grammar]
  frameRelocationCleanOperands[qualified,ignore_grammar]
  cfgTransformProofs
  functionInlinerSiteRun functionInlinerSiteStep functionInlinerSiteInv functionInlinerContract
  functionInlinerSiteLayout functionInlinerSiteRel stackPlanTypes
  o1LowerDloadOccurrence ptrDiscipline unitShapeDefs unitTransformDefs memLocDefs
  pointerConfinedDefs frameRelocationGuardedValues o1LowerDloadShared
  contextCodegenRel contextCodegenRelProps venomWf venomInst venomInstProofs
  functionInlinerDefs functionInlinerWf venomState venomExecSemantics venomExecProofs
  contextRawReachable cfgTransform allocaFrontierBound finite_map list pred_set string
  functionInlinerSiteFitVarSupport

Triviality inl_replay_activation_code:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\ inl_at_activation vs C' a ==>
  ALL_DISTINCT (fn_labels a.ia_fn) /\ active_inst a.ia_fn a.ia_inst a.ia_state
Proof
  strip_tac >> conj_tac
  >- (drule_all inl_site_position_wf >> simp[wf_function_def]) >>
  fs[inl_at_activation_def] >> metis_tac[frameExecutionPrefixTheory.execution_prefix_active]
QED

Theorem inl_eval_phis_dom:
  !instrs s t. eval_phis s instrs = OK t ==>
    FDOM t.vs_vars = FDOM s.vs_vars UNION
      set (FLAT (MAP (\i. i.inst_outputs) (TAKE (phi_prefix_length instrs) instrs)))
Proof
  Induct >> simp[eval_phis_def, phi_prefix_length_def] >>
  rpt gen_tac >> IF_CASES_TAC >> simp[AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  `h.inst_outputs = [out]` by fs[eval_one_phi_def, AllCaseEqs()] >>
  first_x_assum drule >> simp[update_var_def, EXTENSION] >> metis_tac[]
QED

Theorem inl_site_replay_retained_code:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f [] a /\ inl_at_activation vs C' a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE ==>
  a.ia_inst = i
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_replay_activation_code >> strip_tac >>
  `active_inst a.ia_fn i a.ia_state` by
    (Cases_on `f.if_fn = site.site_caller` >> fs[inl_site_frame_position_def]
     >- (`ALL_DISTINCT (fn_labels site.site_caller)` by fs[wf_function_def] >>
         drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
         `(f.if_state.vs_current_bb = site.site_block.bb_label ==>
            f.if_state.vs_inst_idx <> site.site_index)` by
           metis_tac[inl_site_non_invoke_pc] >>
         drule_all inl_site_layout_caller_inst >>
         simp[inl_caller_pc_def, LET_THM] >> strip_tac >>
         irule lookup_instruction_active >>
         fs[inl_caller_pc_def, LET_THM] >> metis_tac[]) >>
     fs[active_inst_def] >> metis_tac[]) >>
  metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup, optionTheory.SOME_11]
QED

Theorem inl_phis_available:
  inl_available ren s t /\ eval_phis s xs = OK sp /\ eval_phis t ys = OK tp /\
  MAP (\i. i.inst_outputs) (TAKE (phi_prefix_length ys) ys) =
    MAP (\i. MAP ren i.inst_outputs) (TAKE (phi_prefix_length xs) xs) ==>
  inl_available ren sp tp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  imp_res_tac venomExecPropsTheory.eval_phis_preserves_labels >>
  imp_res_tac inl_eval_phis_dom >>
  fs[inl_available_def, lookup_var_def, optionTheory.IS_SOME_EXISTS, FLOOKUP_DEF, AllCaseEqs()] >>
  rpt strip_tac >> qpat_x_assum `MAP _ _ = MAP _ _`
    (assume_tac o Q.AP_TERM `FLAT`) >>
  fs[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]
QED

Theorem inl_advance_next_nonphi:
  wf_function fn /\ active_inst fn i s /\ ~is_terminator i.inst_opcode /\
  step_inst fuel C i s = OK sp /\
  active_inst fn j (sp with vs_inst_idx := SUC s.vs_inst_idx) ==>
  j.inst_opcode <> PHI
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `i.inst_opcode <> PHI` by metis_tac[simplifyCfgMergeSegmentTheory.scfg_step_OK_nonphi] >>
  `sp.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  imp_res_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> fs[] >>
  `bb_well_formed bb` by metis_tac[wf_function_def, lookup_block_MEM] >>
  gvs[get_instruction_def, AllCaseEqs()] >>
  rename1 `bb_well_formed bb` >>
  `phi_prefix_length bb.bb_instructions <= s.vs_inst_idx` by
    (irule blockPrefixEquivTheory.phi_prefix_length_non_phi >> simp[] >> decide_tac) >>
  `phi_prefix_length bb.bb_instructions <= SUC s.vs_inst_idx` by decide_tac >>
  drule_all singleUseExpansionSupplySimTheory.sue_phi_suffix_nonphi >> simp[]
QED

Theorem inl_advance_next_fetch:
  wf_function fn /\ active_inst fn i s /\ ~is_terminator i.inst_opcode /\
  step_inst fuel C i s = OK sp ==>
  ?ni. active_inst fn ni (sp with vs_inst_idx := SUC s.vs_inst_idx) /\ ni.inst_opcode <> PHI
Proof
  strip_tac >> drule_all fnFrameRequestPrefixTheory.active_inst_next_nonterminator >>
  disch_then (qx_choose_then `ni` assume_tac) >> qexists_tac `ni` >> simp[] >>
  metis_tac[inl_advance_next_nonphi]
QED
