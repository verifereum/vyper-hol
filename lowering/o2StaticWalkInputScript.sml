Theory o2StaticWalkInput
Ancestors
  functionInlinerDefs functionInlinerSiteShape functionInlinerWf
  functionInlinerContract o2PassContract unitShapeDefs venomInst venomWf
  compileUnit vyperCompiler o2PolicySpec venomPipelineRunner venomPipelineRunnerProps
  venomFnScheduleRunner venomFnScheduleRunnerProps o1FnScheduleDecompHelpers
  venomPassDispatcher venomPassSchedule concretizeSuffixMetadataCFG
  copyFwdLabels dretDesugarDefs unitLabelMap cfgTransform finite_map list

Overload unplaced_metadata[local] =
  ``\fn. fn.fn_eom = NONE /\ fn.fn_forced_alloc_positions = FEMPTY /\
    fn.fn_mems_used = []``

Triviality package_unplaced_metadata:
  !desc blocks entry_blocks funcs.
    package_internal_blocks desc blocks = SOME (entry_blocks,funcs) ==>
    EVERY unplaced_metadata funcs
Proof
  Induct >- simp[package_internal_blocks_def] >>
  rpt gen_tac >> PairCases_on `h` >>
  simp[package_internal_blocks_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  simp[mk_internal_function_def, mk_raw_function_def] >>
  first_x_assum drule >> simp[]
QED

Triviality extract_unplaced_metadata:
  extract_context_with_internals label funcs st = SOME (C,data) ==>
  EVERY unplaced_metadata C.ctx_functions
Proof
  simp[extract_context_with_internals_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule package_unplaced_metadata >>
  simp[mk_venom_context_def, mk_raw_function_def, EVERY_MAP]
QED

Theorem lowered_unit_unplaced_metadata_mods:
  (lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit \/
   lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bc = SOME unit) ==>
  EVERY unplaced_metadata unit.cu_context.ctx_functions
Proof
  simp[lower_vyper_runtime_unit_mods_def, lower_vyper_deploy_unit_mods_def] >>
  pairarg_tac >> simp[] >> rpt (pairarg_tac >> simp[]) >>
  simp[bool_case_eq] >> strip_tac >>
  fs[run_lowering_def, run_grouped_lowering_def, run_deploy_lowering_def] >>
  rpt (pairarg_tac >> gvs[AllCaseEqs()]) >>
  gvs[AllCaseEqs(), install_immutable_reservation_def] >>
  metis_tac[extract_unplaced_metadata]
QED

Triviality inline_one_site_pending_metadata:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  unplaced_metadata caller ==> unplaced_metadata out
Proof
  strip_tac >> drule inline_one_site_cases >> strip_tac >>
  gvs[fix_inline_phis_def] >>
  Cases_on `oEL b caller.fn_blocks` >>
  fs[inline_call_site_def, pairTheory.UNCURRY] >> gvs[]
QED

Triviality inline_pending_metadata_fold:
  !sites fns st. EVERY unplaced_metadata fns ==>
  EVERY unplaced_metadata
    (FST (FOLDL
      (\(fs, sp) site. inline_at_site names callee site.inst_id fs sp)
      (fns,st) sites))
Proof
  Induct >> simp[] >> rpt strip_tac >>
  Cases_on `inline_at_site names callee h.inst_id fns st` >>
  simp[] >> first_x_assum irule >>
  drule inline_at_site_split >> strip_tac >> gvs[EVERY_APPEND] >>
  metis_tac[inline_one_site_pending_metadata]
QED

Theorem function_inliner_pending_metadata:
  EVERY unplaced_metadata C.ctx_functions ==>
  EVERY unplaced_metadata (function_inliner_ctx threshold C).ctx_functions
Proof
  `!n C walk threshold st. EVERY unplaced_metadata C.ctx_functions ==>
    EVERY unplaced_metadata (function_inliner_loop n C walk threshold st).ctx_functions`
    suffices_by simp[function_inliner_ctx_def] >>
  Induct >> simp[function_inliner_loop_def] >> rpt strip_tac >>
  simp[function_inliner_round_def, AllCaseEqs()] >>
  rpt (CASE_TAC >> fs[]) >>
  first_x_assum irule >>
  fs[inline_candidate_def, remove_function_def, EVERY_FILTER] >>
  rpt (pairarg_tac >> gvs[]) >>
  rename1 `lookup_function _ C.ctx_functions = SOME picked` >>
  mp_tac (Q.SPECL
    [`fcg_get_call_sites (fcg_analyze C) picked.fn_name`, `C.ctx_functions`, `st`]
    (Q.INST [`names` |-> `(fcg_analyze C).fcg_reachable`, `callee` |-> `picked`]
      inline_pending_metadata_fold)) >>
  simp[EVERY_MEM, MEM_FILTER]
QED

Theorem o2_walk_reachable_unplaced:
  EVERY unplaced_metadata C.ctx_functions /\
  o1_ctx_shape_at ShapeO2 (reachable_ctx C) ==>
  EVERY (\fn. unplaced_metadata fn /\
    EVERY (\i. i.inst_opcode = ALLOCA ==> ?sz. i.inst_operands = [Lit sz])
      (fn_insts fn)) (reachable_ctx C).ctx_functions
Proof
  strip_tac >> simp[EVERY_MEM] >> gen_tac >> strip_tac >>
  `MEM fn C.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
  `unplaced_metadata fn` by (fs[EVERY_MEM] >> metis_tac[]) >>
  simp[] >>
  `fn_inst_wf fn` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM inst (fn_insts fn)` >>
  `inst_wf inst` by
    (fs[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  qpat_x_assum `inst_wf inst` mp_tac >> simp[inst_wf_def] >> metis_tac[]
QED

Overload pre_walk_passes[local] =
  ``MAP CFP_Simple [VP_SimplifyCFG; VP_InternalReturnCopyForwarding;
                    VP_ReadonlyInvokeArgCopyForwarding; VP_DretDesugar]``

Triviality mapped_pass_pending_metadata:
  MEM pass pre_walk_passes /\ unplaced_metadata fn /\
  execute_configured_fn_pass rp pass unit s fn = SOME out /\
  fn_pass_effects_hold (fn_pass_tag pass) fn out ==>
  unplaced_metadata out.fpo_function
Proof
  simp[] >> rpt strip_tac >>
  gvs[fn_pass_effects_hold_def, fn_metadata_effect_holds_def,
      fn_static_layout_effect_holds_def, fn_static_layout_eq_def,
      fn_static_input_eq_def, fn_pass_tag_def, fn_pass_metadata_effect_def,
      fn_pass_static_layout_effect_def] >>
  gvs[execute_configured_fn_pass_def, fn_pass_output_def,
      optionTheory.OPTION_MAP_EQ_SOME, AllCaseEqs()]
  >~ [`simplify_cfg_fn_with_labels _ = _`]
  >- metis_tac[simplify_cfg_fn_with_labels_mems_used]
  >~ [`internalReturnCopyFwdDefs$ircf_transform_function _ _ _ _`]
  >- (once_rewrite_tac[ircf_transform_function_with_blocks] >> simp[])
  >~ [`readonlyInvokeCopyFwdDefs$ricf_transform_function _ _ _ _ _ = SOME _`]
  >- (drule ricf_transform_function_with_blocks >>
      disch_then (mp_tac o AP_TERM ``\g:ir_function. g.fn_mems_used``) >> simp[])
  >> fs[dret_desugar_function_def, AllCaseEqs()]
  >> gvs[]
QED

Triviality mapped_fold_pending_metadata:
  !passes unit s fn labels data fn' labels' data' s'.
    EVERY (\p. MEM p pre_walk_passes) passes /\ unplaced_metadata fn /\
    run_configured_fn_pass_fold execute_configured_fn_pass rp passes unit s fn
      labels data = SOME (fn',labels',data',s') ==>
    unplaced_metadata fn'
Proof
  Induct >- simp[run_configured_fn_pass_fold_def] >>
  simp_tac bool_ss [run_configured_fn_pass_fold_def, AllCaseEqs(), EVERY_DEF,
                    optionTheory.NOT_NONE_SOME] >>
  rpt gen_tac >> strip_tac >>
  `unplaced_metadata fn` by simp[] >>
  drule_all mapped_pass_pending_metadata >> strip_tac >>
  first_x_assum drule_all >> simp[]
QED

Triviality label_map_pending_metadata:
  EVERY unplaced_metadata unit.cu_context.ctx_functions /\
  apply_unit_label_map labels unit = SOME out ==>
  EVERY unplaced_metadata out.cu_context.ctx_functions
Proof
  simp[apply_unit_label_map_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  gvs[apply_resolved_unit_label_map_def, EVERY_MEM, MEM_MAP] >>
  rpt strip_tac >> gvs[subst_label_map_fn_def] >> metis_tac[]
QED

Triviality named_schedule_pending_metadata:
  !names unit s out t. EVERY (\p. MEM p pre_walk_passes) passes /\
    EVERY unplaced_metadata unit.cu_context.ctx_functions /\
    run_named_fn_schedules execute_configured_fn_pass rp passes names unit s =
      SOME (out,t) ==> EVERY unplaced_metadata out.cu_context.ctx_functions
Proof
  Induct >> simp[run_named_fn_schedules_def] >> rpt strip_tac >> gvs[AllCaseEqs()] >>
  qpat_x_assum `!u s1 out1 t1. _` (qspecl_then [`unit1`,`supply1`,`out`,`t`] mp_tac) >>
  simp[] >> strip_tac >> first_x_assum irule >>
  drule run_configured_fn_passes_success >> strip_tac >>
  rename1 `replace_unique_function h after unit.cu_context.ctx_functions = SOME fns` >>
  `unplaced_metadata after` by
    (irule mapped_fold_pending_metadata >> goal_assum (drule_at Any) >>
     simp[] >> drule lookup_unique_function_member >> fs[EVERY_MEM] >> metis_tac[]) >>
  `EVERY unplaced_metadata fns` by
    (gvs[replace_unique_function_def, AllCaseEqs(), EVERY_MEM, MEM_MAP] >>
     rpt strip_tac >> gvs[AllCaseEqs()] >> metis_tac[]) >>
  simp[apply_unit_data_relabels_context] >>
  irule label_map_pending_metadata >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem o2_pre_walk_pending_metadata:
  EVERY unplaced_metadata unit.cu_context.ctx_functions /\
  run_pipeline_stages rp o2_pipeline_spec.ps_pre_walk_stages unit s = SOME (pre,t) ==>
  EVERY unplaced_metadata pre.cu_context.ctx_functions
Proof
  simp[o2_pipeline_spec_def, run_pipeline_stages_def, run_pipeline_stage_def,
       run_mapped_functions_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  imp_res_tac named_schedule_pending_metadata >>
  fs[] >> metis_tac[function_inliner_pending_metadata]
QED
