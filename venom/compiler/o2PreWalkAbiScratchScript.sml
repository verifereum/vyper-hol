Theory o2PreWalkAbiScratch
Ancestors
  venomPipelineRunner functionInlinerDefs functionInlinerWf functionInlinerSiteShape
  venomInst list pair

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
