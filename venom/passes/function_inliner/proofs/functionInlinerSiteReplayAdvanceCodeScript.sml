Theory functionInlinerSiteReplayAdvanceCode
Ancestors
  functionInlinerSiteRun functionInlinerSiteStep functionInlinerSiteInv functionInlinerContract
  functionInlinerSiteLayout functionInlinerSiteRel stackPlanTypes
  o1LowerDloadOccurrence ptrDiscipline unitShapeDefs unitTransformDefs memLocDefs
  pointerConfinedDefs frameRelocationGuardedValues o1LowerDloadShared
  contextCodegenRel contextCodegenRelProps venomWf venomInst venomInstProofs
  functionInlinerDefs functionInlinerWf venomState venomExecSemantics venomExecProofs
  contextRawReachable cfgTransform allocaFrontierBound finite_map list pred_set string

Theorem inl_site_position_wf:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn ==>
  wf_function a.ia_fn /\ INJ f.if_var UNIV UNIV
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `wf_function site.site_target` by fs[inl_site_layout_def, LET_THM] >>
  Cases_on `fs` >> fs[inl_site_frame_position_def, INJ_DEF, STRCAT_11] >>
  Cases_on `f.if_fn = site.site_caller` >> fs[]
QED

Theorem inl_site_replay_retained_code:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f [] a /\ inl_at_activation vs C' a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE ==>
  a.ia_inst = i
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by
    (drule_all inl_site_position_wf >> simp[wf_function_def]) >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_at_activation_def] >> metis_tac[frameExecutionPrefixTheory.execution_prefix_active]) >>
  `active_inst a.ia_fn i a.ia_state` by
    (Cases_on `f.if_fn = site.site_caller` >> fs[inl_site_frame_position_def]
     >- (`ALL_DISTINCT (fn_labels site.site_caller)` by fs[wf_function_def] >>
         drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
         `(f.if_state.vs_current_bb = site.site_block.bb_label ==>
            f.if_state.vs_inst_idx <> site.site_index)` by
           (qpat_assum `inl_site_layout _ _ _ _ _ _`
              (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
            rpt strip_tac >> `bb = site.site_block` by metis_tac[optionTheory.SOME_11] >>
            `i = call` by metis_tac[optionTheory.SOME_11] >> fs[]) >>
         drule_all inl_site_layout_caller_inst >>
         simp[inl_caller_pc_def, LET_THM] >> strip_tac >>
         irule lookup_instruction_active >>
         fs[inl_caller_pc_def, LET_THM] >> metis_tac[]) >>
     fs[active_inst_def] >> metis_tac[]) >>
  metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup, optionTheory.SOME_11]
QED
