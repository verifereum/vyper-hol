(* A successful stage supplies the erased analysis used to certify each
   raw SETFMP. Its certificate identifies that analysis's dead head. *)
Theory fmpSourceRestoreCertificate
Ancestors
  fmpStageRel fmpStepBridge concretizeStageLookup fmpLowerReclaimPlan
  fmpLowerDefs fmpRestoreErase fmpRestoreEraseCertified fmpReclaimProps o1PassContract venomWf
  venomInst venomInstProps venomExecProps indexedLists list arithmetic

Theorem unsealed_fmp_lowering_reclaim_analysis:
  fmp_lower_function_with_info infos ctx s fn = SOME result /\
  fn.fn_fmp_signature = NONE ==>
  ?env states. fmp_base_analyze (fn_insts fn) = SOME env /\
               fmp_reclaim_states infos fn = SOME states
Proof
  strip_tac >>
  Cases_on `analyze_fmp_reclaims infos ctx fn`
  >- gvs[fmp_lower_function_with_info_def, AllCaseEqs()] >>
  drule analyze_fmp_reclaims_candidate >> strip_tac >>
  drule fmp_reclaim_states_has_bases >> metis_tac[]
QED

Theorem fmp_source_certified_analysis:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\ fmp_free_ctx C /\
  MEM fn C.ctx_functions ==>
  ?infos env states.
    fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
    fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
    erase_dalloca_restores infos fn = strip_dalloca_restores fn
Proof
  strip_tac >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
     (o1_walk_view rpolicy 3) C C' /\
   ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions) /\
   fn.fn_fmp_signature = NONE` by
    gvs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def,
        ctx_fn_names_def, fmp_free_ctx_def, EVERY_MEM] >>
  drule_all lookup_function_self >> strip_tac >>
  drule_all ctx_pass_stage_lookup >> strip_tac >>
  drule fmp_fn_pass_step_result >> strip_tac >>
  Cases_on `analyze_fmp_context (strip_ctx_dalloca_restores observed.cu_context)`
  >- gvs[fmp_lower_function_def] >>
  gvs[fmp_lower_function_def] >>
  `(strip_dalloca_restores fn).fn_fmp_signature = NONE` by
    simp[strip_dalloca_restores_def] >>
  drule_all unsealed_fmp_lowering_reclaim_analysis >> metis_tac[]
QED

Theorem restore_point_has_dead_head[local]:
  fmp_restore_point_ok infos erased live env states lbl p insts m ==>
  ?st ms. df_at NONE states lbl p = SOME st /\ st.frs_stack = m::ms /\
          fmp_mark_dead (fn_insts erased) env (live_vars_at live lbl p) m
Proof
  Cases_on `df_at NONE states lbl p` >> simp[fmp_restore_point_ok_def] >>
  rename1 `df_at NONE states lbl p = SOME st` >>
  Cases_on `st.frs_stack` >> simp[] >> metis_tac[]
QED

Theorem fmp_source_restore_head:
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  erase_dalloca_restores infos fn = strip_dalloca_restores fn /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  k < LENGTH bb.bb_instructions /\ (EL k bb.bb_instructions).inst_opcode = SETFMP ==>
  ?m ms st.
    (EL k bb.bb_instructions).inst_operands = [Var m] /\
    (EL k bb.bb_instructions).inst_outputs = [] /\
    df_at NONE states bb.bb_label (fmp_erased_index bb.bb_instructions k) = SOME st /\
    st.frs_stack = m::ms /\
    fmp_mark_dead (fn_insts (strip_dalloca_restores fn)) env
      (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) bb.bb_label
        (fmp_erased_index bb.bb_instructions k)) m
Proof
  strip_tac >> drule lookup_block_MEM >> simp[MEM_EL] >> strip_tac >>
  `MEM (n,k) (certified_dalloca_restores infos fn)` by
    (irule fmp_erased_restore_certified >> metis_tac[]) >>
  drule fmp_certified_restore_point >> strip_tac >> gvs[] >>
  drule restore_point_has_dead_head >> gvs[] >> metis_tac[]
QED
