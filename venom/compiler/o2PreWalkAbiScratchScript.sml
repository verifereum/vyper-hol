Theory o2PreWalkAbiScratch
Ancestors
  venomPipelineRunner functionInlinerDefs functionInlinerWf functionInlinerSiteShape
  venomInst list pair o1PassContract venomPassDispatcher venomPassSchedule
  o1FnScheduleDecompHelpers venomFnScheduleRunner venomFnScheduleRunnerProps
  unitLabelMap cfgTransform

Triviality inline_site_abi_fields:
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  out.fn_name = caller.fn_name /\ out.fn_call_abi = caller.fn_call_abi
Proof
  strip_tac >> drule inline_one_site_cases >> strip_tac >>
  gvs[fix_inline_phis_def] >>
  Cases_on `oEL b caller.fn_blocks` >>
  fs[inline_call_site_def, pairTheory.UNCURRY] >> gvs[]
QED

Triviality inline_at_site_lookup_metadata:
  !fns st out.
    lookup_function name
      (FST (inline_at_site reach callee site fns st)) = SOME out ==>
    ?src. lookup_function name fns = SOME src /\
          out.fn_call_abi = src.fn_call_abi /\
          out.fn_fmp_signature = src.fn_fmp_signature
Proof
  Induct >- simp[inline_at_site_def, lookup_function_def, FIND_thm] >>
  simp[inline_at_site_def, lookup_function_def, FIND_thm] >>
  rpt gen_tac >>
  Cases_on `if MEM h.fn_name reach then inline_one_site h callee site st
            else NONE` >>
  fs[] >-
   (Cases_on `inline_at_site reach callee site fns st` >>
    gvs[lookup_function_def, FIND_thm] >> Cases_on `h.fn_name = name` >> gvs[] >>
    first_x_assum (qspecl_then [`st`, `out`] mp_tac) >> simp[]) >>
  PairCases_on `x` >> gvs[FIND_thm] >>
  Cases_on `MEM h.fn_name reach` >> gvs[] >>
  drule inline_site_abi_fields >> strip_tac >>
  drule inline_one_site_fmp_metadata >> strip_tac >>
  Cases_on `h.fn_name = name` >> fs[] >> strip_tac >> gvs[]
QED

Triviality inline_candidate_lookup_metadata:
  !sites fns st out.
    lookup_function name
      (FST (FOLDL (\(fs,sp) site. inline_at_site reach callee site.inst_id fs sp)
         (fns,st) sites)) = SOME out ==>
    ?src. lookup_function name fns = SOME src /\
          out.fn_call_abi = src.fn_call_abi /\
          out.fn_fmp_signature = src.fn_fmp_signature
Proof
  Induct >- (simp[] >> metis_tac[]) >> simp[] >> rpt gen_tac >>
  Cases_on `inline_at_site reach callee h.inst_id fns st` >>
  strip_tac >> res_tac >>
  metis_tac[inline_at_site_lookup_metadata, pairTheory.FST]
QED

Triviality lookup_function_remove:
  lookup_function name (FILTER (\f. f.fn_name <> removed) fns) = SOME out ==>
  lookup_function name fns = SOME out
Proof
  strip_tac >>
  `name <> removed` by
    (drule lookup_function_mem >> simp[MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  `!fs. lookup_function name (FILTER (\f. f.fn_name <> removed) fs) =
        lookup_function name fs` suffices_by metis_tac[] >>
  Induct >> fs[lookup_function_def, FIND_thm] >> gen_tac >>
  Q_TAC ASM_CASES_TAC `h.fn_name = name` >-
    (`h.fn_name <> removed` by metis_tac[] >> simp[FIND_thm]) >>
  Q_TAC ASM_CASES_TAC `h.fn_name = removed` >> simp[FIND_thm]
QED

Triviality inliner_round_lookup_metadata:
  function_inliner_round ctx walk threshold st = SOME (ctx',walk',st') /\
  lookup_function name ctx'.ctx_functions = SOME out ==>
  ?src. lookup_function name ctx.ctx_functions = SOME src /\
        out.fn_call_abi = src.fn_call_abi /\
        out.fn_fmp_signature = src.fn_fmp_signature
Proof
  simp[function_inliner_round_def] >>
  Cases_on `select_inline_candidate ctx (fcg_analyze ctx) threshold walk` >>
  simp[] >> Cases_on `lookup_function x ctx.ctx_functions` >>
  simp[inline_candidate_def] >>
  rpt (pairarg_tac >> gvs[remove_function_def]) >> strip_tac >> gvs[] >>
  drule lookup_function_remove >> strip_tac >>
  irule inline_candidate_lookup_metadata >> metis_tac[pairTheory.FST]
QED

Triviality inliner_loop_lookup_metadata:
  !n ctx walk threshold st out.
    lookup_function name
      (function_inliner_loop n ctx walk threshold st).ctx_functions = SOME out ==>
    ?src. lookup_function name ctx.ctx_functions = SOME src /\
          out.fn_call_abi = src.fn_call_abi /\
          out.fn_fmp_signature = src.fn_fmp_signature
Proof
  Induct >- (simp[function_inliner_loop_def] >> metis_tac[]) >>
  simp[function_inliner_loop_def] >> rpt gen_tac >>
  Cases_on `function_inliner_round ctx walk threshold st` >-
    (simp[] >> metis_tac[]) >>
  PairCases_on `x` >> simp[] >> strip_tac >> res_tac >>
  metis_tac[inliner_round_lookup_metadata]
QED

Theorem o2_pre_walk_inliner_lookup_metadata:
  run_pipeline_stage rp (PS_InlineFunctions threshold) unit supply =
    SOME (unit', supply') /\
  lookup_function name unit'.cu_context.ctx_functions = SOME out ==>
  ?src. lookup_function name unit.cu_context.ctx_functions = SOME src /\
        out.fn_call_abi = src.fn_call_abi /\
        out.fn_fmp_signature = src.fn_fmp_signature
Proof
  simp[run_pipeline_stage_def] >> strip_tac >> gvs[] >>
  fs[function_inliner_ctx_def] >> metis_tac[inliner_loop_lookup_metadata]
QED

Theorem fn_pass_step_abi_effect:
  fn_pass_step rp pass observed s fn out ==>
  out.fpo_function.fn_call_abi = fn.fn_call_abi /\
  (fn_pass_abi_effect (fn_pass_tag pass) = FAE_PreserveFmpConvention ==>
   fn_fmp_convention_eq out.fpo_function fn)
Proof
  simp[fn_pass_step_def, fn_pass_effects_hold_def, fn_abi_effect_holds_def] >>
  rpt strip_tac >> fs[]
QED

Triviality configured_fold_abi:
  !passes unit s fn labels relabels fn' labels' relabels' s'.
    EVERY (\p. fn_pass_abi_effect (fn_pass_tag p) = FAE_PreserveFmpConvention) passes /\
    ir_supply_covers_unit s
      (unit with cu_context := unit.cu_context with ctx_functions :=
        MAP (\f. if f.fn_name = fn.fn_name then fn else f)
          unit.cu_context.ctx_functions) /\
    run_configured_fn_pass_fold execute_configured_fn_pass rp passes
      unit s fn labels relabels = SOME (fn',labels',relabels',s') ==>
    fn'.fn_call_abi = fn.fn_call_abi /\ fn'.fn_fmp_signature = fn.fn_fmp_signature
Proof
  Induct >> simp[CONJUNCT1 run_configured_fn_pass_fold_def] >>
  rpt gen_tac >> strip_tac >>
  drule_all run_configured_fn_pass_fold_cons_step >> strip_tac >>
  drule fn_pass_step_abi_effect >> simp[fn_fmp_convention_eq_def] >>
  strip_tac >>
  `out.fpo_function.fn_name = fn.fn_name` by fs[fn_pass_step_def] >>
  res_tac >> metis_tac[]
QED

Triviality configured_visit_lookup_abi:
  EVERY (\p. fn_pass_abi_effect (fn_pass_tag p) = FAE_PreserveFmpConvention) passes /\
  run_configured_fn_passes execute_configured_fn_pass rp passes picked unit s =
    SOME (unit',s') /\
  lookup_function name unit'.cu_context.ctx_functions = SOME out ==>
  ?src. lookup_function name unit.cu_context.ctx_functions = SOME src /\
        out.fn_call_abi = src.fn_call_abi /\
        out.fn_fmp_signature = src.fn_fmp_signature
Proof
  strip_tac >> drule run_configured_fn_passes_success >> strip_tac >>
  drule lookup_unique_function_member >> strip_tac >>
  drule replace_unique_function_MAP >> strip_tac >>
  `MAP (\f. if f.fn_name = picked then fn else f)
       unit.cu_context.ctx_functions = unit.cu_context.ctx_functions` by
    (CONV_TAC (RAND_CONV (REWR_CONV (GSYM (CONJUNCT1 MAP_ID)))) >>
     simp[MAP_EQ_f] >> metis_tac[lookup_unique_function_unique]) >>
  `ir_supply_covers_unit s
      (unit with cu_context := unit.cu_context with ctx_functions :=
        MAP (\f. if f.fn_name = fn.fn_name then fn else f)
          unit.cu_context.ctx_functions)` by simp[] >>
  drule_all configured_fold_abi >> strip_tac >>
  `lookup_function name fns =
    OPTION_MAP (\f. if f.fn_name = picked then fn' else f)
      (lookup_function name unit.cu_context.ctx_functions)` by
    (qpat_x_assum `fns = MAP _ _` SUBST1_TAC >>
     irule lookup_function_map >> rw[]) >>
  gvs[apply_unit_data_relabels_context, apply_unit_label_map_def, AllCaseEqs()] >>
  fs[apply_resolved_unit_label_map_def, lookup_function_map, subst_label_map_fn_def] >>
  Cases_on `lookup_function name unit.cu_context.ctx_functions` >> gvs[] >>
  drule lookup_function_MEM >> strip_tac >>
  rename1 `lookup_function name unit.cu_context.ctx_functions = SOME src` >>
  Cases_on `src.fn_name = fn.fn_name` >> gvs[] >>
  metis_tac[lookup_unique_function_unique]
QED

Triviality named_schedules_lookup_abi:
  !names unit s unit' s' out.
    run_named_fn_schedules execute_configured_fn_pass rp passes names unit s =
      SOME (unit',s') /\
    EVERY (\p. fn_pass_abi_effect (fn_pass_tag p) = FAE_PreserveFmpConvention) passes /\
    lookup_function name unit'.cu_context.ctx_functions = SOME out ==>
    ?src. lookup_function name unit.cu_context.ctx_functions = SOME src /\
          out.fn_call_abi = src.fn_call_abi /\
          out.fn_fmp_signature = src.fn_fmp_signature
Proof
  Induct >> simp[run_named_fn_schedules_def] >>
  rpt gen_tac >> CASE_TAC >> simp[] >>
  PairCases_on `x` >> simp[] >> strip_tac >> res_tac >>
  metis_tac[configured_visit_lookup_abi]
QED

Theorem o2_pre_walk_nonforwarding_lookup_metadata:
  MEM stage [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
             PS_MapFunctions [CFP_Simple VP_DretDesugar];
             PS_DiscardAnalyses] /\
  run_pipeline_stage rp stage unit supply = SOME (unit', supply') /\
  lookup_function name unit'.cu_context.ctx_functions = SOME out ==>
  ?src. lookup_function name unit.cu_context.ctx_functions = SOME src /\
        out.fn_call_abi = src.fn_call_abi /\
        out.fn_fmp_signature = src.fn_fmp_signature
Proof
  simp[] >> strip_tac >>
  gvs[run_pipeline_stage_def, run_mapped_functions_def] >>
  drule named_schedules_lookup_abi >>
  simp[fn_pass_tag_def, fn_pass_abi_effect_def]
QED

Theorem o2_pre_walk_forwarding_lookup_metadata:
  run_pipeline_stage rp
    (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
    unit supply = SOME (unit', supply') /\
  lookup_function name unit'.cu_context.ctx_functions = SOME out ==>
  ?src. lookup_function name unit.cu_context.ctx_functions = SOME src /\
        out.fn_call_abi = src.fn_call_abi /\
        out.fn_fmp_signature = src.fn_fmp_signature
Proof
  simp[run_pipeline_stage_def, run_mapped_functions_def] >> strip_tac >>
  drule named_schedules_lookup_abi >>
  simp[fn_pass_tag_def, fn_pass_abi_effect_def]
QED
