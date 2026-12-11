(* Convention transport for the INVOKE call boundary. *)
Theory fmpStageFmpStepsCallAbi
Ancestors
  fmpStageOpBaseActual concretizeStageLookup fmpStepBridge
  fmpLowerProps fmpLowerDefs irSupply fmpStageRel o1PassContract venomPassDispatcher
  venomPassSchedule venomInst venomFnScheduleRunnerProps fmpStepShape
  fmpRestoreEraseEntry fmpReclaimDefs fmpStepLayout list

Theorem fmp_call_step_signature:
  fn_pass_step rpolicy pass observed s fn out /\
  fn_pass_tag pass <> VP_FmpLowering ==>
  out.fpo_function.fn_fmp_signature = fn.fn_fmp_signature
Proof
  rw[fn_pass_step_def, fn_pass_effects_hold_def, fn_abi_effect_holds_def,
     fn_fmp_convention_eq_def] >>
  Cases_on `fn_pass_tag pass` >> gvs[fn_pass_abi_effect_def]
QED

Theorem fmp_call_steps_signature:
  !passes fn fn'.
  EVERY (\p. fn_pass_tag p <> VP_FmpLowering) passes /\
  fn_steps rpolicy passes fn fn' ==>
  fn'.fn_fmp_signature = fn.fn_fmp_signature
Proof
  Induct >> simp[fn_steps_def] >> rpt strip_tac >>
  drule_all fmp_call_step_signature >> strip_tac >>
  first_x_assum drule_all >> simp[]
QED

Theorem fmp_call_later_signature:
  fn_steps rpolicy (DROP 4 o1_fn_passes) fn fn' ==>
  fn'.fn_fmp_signature = fn.fn_fmp_signature
Proof
  strip_tac >> irule fmp_call_steps_signature >>
  qexistsl [`DROP 4 o1_fn_passes`, `rpolicy`] >>
  simp[o1_fn_passes_def, fn_pass_tag_def]
QED

Theorem fmp_call_walk_signature:
  o1_walk_view rpolicy 3 C' fn observed /\
  MEM name (fn_invoke_targets fn) /\
  lookup_function name C'.ctx_functions = SOME callee' ==>
  ?callee. lookup_function name observed.cu_context.ctx_functions = SOME callee /\
    callee.fn_fmp_signature = callee'.fn_fmp_signature
Proof
  simp[o1_walk_view_def] >> rpt strip_tac >>
  drule_all walk_view_fn_steps >> strip_tac >>
  drule fmp_call_later_signature >> strip_tac >> metis_tac[]
QED

Theorem fmp_call_actual_witness:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  lookup_function name C.ctx_functions = SOME fn ==>
  ?fn' observed sp out infos.
    lookup_function name C'.ctx_functions = SOME fn' /\
    fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fn out /\
    out.fpo_function = fn' /\
    analyze_fmp_context (strip_ctx_dalloca_restores observed.cu_context) = SOME infos /\
    fmp_lower_function_with_info infos (strip_ctx_dalloca_restores observed.cu_context)
      sp (strip_dalloca_restores fn) =
      SOME (fn',out.fpo_supply) /\
    fmp_stage_lowered infos observed.cu_context (FST (fresh_ir_var sp)) fn fn' /\
    observed.cu_context.ctx_entry = C.ctx_entry /\
    ctx_fn_names observed.cu_context = ctx_fn_names C /\
    ir_supply_covers_fn sp fn /\
    o1_walk_view rpolicy 3 C' fn observed
Proof
  strip_tac >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
     (o1_walk_view rpolicy 3) C C'` by gvs[fmp_stage_ctx_def] >>
  drule_all ctx_pass_stage_lookup >> strip_tac >> gvs[] >>
  drule fmp_fn_pass_step_result >> strip_tac >>
  drule fmp_fn_pass_step_lookup >> strip_tac >>
  `pre_fmp_syntax_ok fn` by
    (gvs[fmp_stage_ctx_def, o1_pre_def, o1_fn_row_def, EVERY_MEM] >>
     metis_tac[lookup_function_MEM]) >>
  `ir_supply_covers_fn s fn` by
    (irule ir_supply_covers_unit_member >> qexists `observed` >>
     gvs[fn_pass_step_def] >>
     metis_tac[lookup_unique_function_member]) >>
  gvs[fmp_lower_function_def, AllCaseEqs()] >>
  qexistsl [`observed`, `s`, `out`, `infos`] >>
  simp[fmp_stage_lowered_def] >> metis_tac[]
QED

(* Why: the lowering keeps instruction ids distinct, so a target
   instruction is pinned by its id whichever witness of the lowering
   placed it. *)
Theorem fmp_call_target_wf:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  lookup_function name C.ctx_functions = SOME fn /\
  lookup_function name C'.ctx_functions = SOME fn' ==>
  wf_function fn'
Proof
  strip_tac >> drule_all fmp_call_actual_witness >> strip_tac >> gvs[] >>
  `o1_fn_shape C fn` by
    (gvs[fmp_stage_ctx_def, o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[lookup_function_MEM]) >>
  `o1_fn_shape observed.cu_context fn` by
    (qpat_x_assum `o1_fn_shape C fn` mp_tac >>
     simp[o1_fn_shape_def] >> rpt strip_tac >> metis_tac[]) >>
  drule fmp_fn_pass_step_result >> strip_tac >> gvs[] >>
  `o1_fn_shape (strip_ctx_dalloca_restores observed.cu_context)
     (strip_dalloca_restores fn)` by
    simp[fmpRestoreEraseShapeTheory.fmp_strip_ctx_shape_fn,
         fmpRestoreEraseShapeTheory.fmp_strip_o1_fn_shape] >>
  drule fmpRestoreEraseShapeTheory.fmp_strip_supply_covers >>
  metis_tac[fmp_lower_function_wf_function]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  simp[fmp_stage_lowered_def] >> rpt strip_tac >>
  qpat_x_assum `fmp_lower_function_with_info _ _ _ _ = _`
    (strip_assume_tac o SRULE [fmp_lower_function_with_info_def, AllCaseEqs()]) >>
  gvs[] >> drule fmp_checked_seal_some >> strip_tac >>
  gvs[fmp_seal_def, fmp_stage_root_def] >>
  Cases_on `root_layout` >> gvs[fmp_make_root_layout_def, AllCaseEqs()] >>
  Cases_on `fn.fn_blocks` >> gvs[split_fmp_entry_def]
QED
*)
Theorem fmp_call_lowered_signature_root:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE /\ ~fn_is_context_entry ctx fn ==>
  ?sig. fn'.fn_fmp_signature = SOME sig /\
    (sig.fms_has_fmp_param <=> IS_SOME (fmp_stage_root infos ctx fn))
Proof
  simp[fmp_stage_lowered_def] >> rpt strip_tac >>
  `(strip_dalloca_restores fn).fn_fmp_signature = NONE /\
   (strip_dalloca_restores fn).fn_name = fn.fn_name` by
    simp[fmpRestoreEraseTheory.strip_dalloca_restores_def] >>
  qabbrev_tac `efn = strip_dalloca_restores fn` >>
  qabbrev_tac `ectx = strip_ctx_dalloca_restores ctx` >>
  `~fn_is_context_entry ectx efn` by simp[Abbr `efn`, Abbr `ectx`] >>
  `wf_function efn /\ IS_SOME (split_fmp_entry efn) ==>
   fmp_stage_root infos ectx efn = fmp_stage_root infos ctx fn` by
    (unabbrev_all_tac >> strip_tac >> irule fmp_stage_root_strip >> simp[]) >>
  qpat_x_assum `erase_dalloca_restores _ _ = _` kall_tac >>
  qpat_x_assum `fmp_lower_function_with_info _ _ _ _ = _` mp_tac >>
  simp[fmp_lower_function_with_info_def, AllCaseEqs(), LET_THM] >> strip_tac >>
  gvs[] >> drule fmp_checked_seal_some >> strip_tac >> gvs[fmp_seal_def]
  >- simp[fmp_stage_root_def] >>
  `wf_function efn` by gvs[analyze_fmp_reclaims_def, AllCaseEqs()] >>
  `IS_SOME (split_fmp_entry efn)` by fs[fmp_lower_input_def] >>
  qpat_x_assum `wf_function efn /\ IS_SOME _ ==> _` mp_tac >>
  simp[] >> disch_then (once_rewrite_tac o single o GSYM) >>
  Cases_on `split_fmp_entry efn` >> gvs[] >> Cases_on `x` >> gvs[] >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  Cases_on `info.fi_needs_fmp` >> gvs[fmp_stage_root_def]
QED
