Theory o2ConcretizeSuffixMetadataScratch
Ancestors
  o2PassContract o2FnRowCheck concretizeAnalysisMetadataSchedule
  o1PassContract venomPassSchedule venomPassDispatcher
  concretizeSuffixMetadataDirect concretizeSuffixMetadataCFG
  venomPassDispatcherProps phiSsa fmpPruneShape removeUnusedProofs
  removeUnusedStructProofs passTransform venomInst list rich_list
  algebraicOptSsaCmpProofs[qualified,ignore_grammar]
  affineFoldingProofs[qualified,ignore_grammar]
  branchOptDefs[qualified,ignore_grammar]
  assertCombinerDefs[qualified,ignore_grammar]
  cseDefs[qualified,ignore_grammar] sccpDefs[qualified,ignore_grammar]
  assignElimDefs[qualified,ignore_grammar]

Theorem phi_function_mems_used:
  wf_function fn /\ wf_ssa fn ==>
  (phiTransform$transform_function fn).fn_mems_used = fn.fn_mems_used
Proof
  strip_tac >> drule_all phi_transform_function_wf_ssa >> simp[]
QED

Theorem mm_function_supply_mems_used:
  mmTransformSupply$transform_function_supply s fn = (out,s') ==>
  out.fn_mems_used = fn.fn_mems_used
Proof
  strip_tac >> drule mm_transform_function_supply_blocks >>
  simp[ir_function_component_equality]
QED

Theorem load_elim_supplied_mems_used:
  loadElimDefs$load_elim_function_supplied s fn = (out,s') ==>
  out.fn_mems_used = fn.fn_mems_used
Proof
  strip_tac >> drule load_elim_supplied_blocks_only >>
  simp[ir_function_component_equality]
QED

Theorem remove_unused_function_mems_used:
  (remove_unused_function fn).fn_mems_used = fn.fn_mems_used
Proof
  simp[remove_unused_function_instance] >>
  mp_tac (Q.INST [`preserve` |-> `remove_unused_must_preserve_op`]
    remove_unused_worklist_filter) >> simp[] >>
  strip_tac >> simp[]
QED

Theorem branch_opt_function_supply_mems_used:
  branchOptDefs$branch_opt_function_supply live s fn = (out,s') ==>
  out.fn_mems_used = fn.fn_mems_used
Proof
  simp[branchOptDefsTheory.branch_opt_function_supply_def, LET_THM] >>
  rpt strip_tac >> gvs[AllCaseEqs()]
QED

Theorem af_function_mems_used:
  (affineFoldingDefs$af_transform_function fn).fn_mems_used = fn.fn_mems_used
Proof
  mp_tac (Q.SPECL [`\g. g.fn_mems_used = fn.fn_mems_used`,`fn`]
    affineFoldingProofsTheory.af_transform_function_preserves) >> simp[]
QED

Theorem ao_function_supply_mems_used:
  algebraicOptDefs$ao_transform_function_supply s fn = (out,s') ==>
  out.fn_mems_used = fn.fn_mems_used
Proof
  strip_tac >> drule algebraicOptSsaCmpProofsTheory.ao_transform_function_supply_fields >>
  strip_tac >> simp[]
QED

Theorem ac_function_mems_used:
  assertCombinerDefs$ac_transform_function s fn = (out,s') ==>
  out.fn_mems_used = fn.fn_mems_used
Proof
  simp[assertCombinerDefsTheory.ac_transform_function_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()]
QED

Theorem cse_function_mems_used:
  (cseDefs$cse_function cutoff fn).fn_mems_used = fn.fn_mems_used
Proof
  Cases_on `cseDefs$cse_iterate cutoff fn` >>
  simp[cseDefsTheory.cse_function_def] >>
  drule cse_iterate_blocks >> strip_tac >> simp[]
QED

Theorem sccp_function_mems_used:
  sccpDefs$sccp_function fn = SOME out ==>
  out.fn_mems_used = fn.fn_mems_used
Proof
  simp[sccpDefsTheory.sccp_function_def, LET_THM] >>
  rpt strip_tac >> gvs[analysis_function_transform_def, function_map_transform_def]
QED

Theorem assign_elim_function_mems_used:
  (assignElimDefs$assign_elim_function fn).fn_mems_used = fn.fn_mems_used
Proof
  simp[assignElimDefsTheory.assign_elim_function_def, LET_THM,
       function_map_transform_def]
QED

Theorem fmp_prune_function_mems_used:
  fmp_prune_function fn = SOME out ==> out.fn_mems_used = fn.fn_mems_used
Proof
  strip_tac >> drule fmp_prune_function_cases >> strip_tac >> simp[] >>
  Cases_on `fn.fn_blocks` >> simp[fmpPruneDefsTheory.fmp_prune_delete_def, LET_THM]
QED

Theorem o2_suffix_step_mems_used[local]:
  MEM pass (DROP 37 o2_fn_passes) /\
  (pass = CFP_Simple VP_PhiElimination ==> wf_function fn /\ wf_ssa fn) /\
  fn_pass_step rpolicy pass observed s fn out ==>
  out.fpo_function.fn_mems_used = fn.fn_mems_used
Proof
  simp[o2_fn_passes_def] >> strip_tac >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
      LET_THM, AllCaseEqs(), dft_fn_mems_used, af_function_mems_used,
      remove_unused_function_mems_used, assign_elim_function_mems_used,
      cse_function_mems_used] >>
  metis_tac[phi_function_mems_used, fmp_lower_function_with_restores_mems_used,
    make_ssa_current_fn_mems_used, simplify_cfg_fn_with_labels_mems_used,
    sue_expand_function_supply_mems_used, cfg_norm_function_supply_mems_used,
    sccp_function_mems_used, mm_function_supply_mems_used,
    load_elim_supplied_mems_used, branch_opt_function_supply_mems_used,
    ao_function_supply_mems_used, ac_function_mems_used,
    fmp_prune_function_mems_used]
QED

Theorem o2_suffix_phi_index[local]:
  37 <= k /\ k < LENGTH o2_fn_passes /\
  EL k o2_fn_passes = CFP_Simple VP_PhiElimination ==>
  k = 39 \/ k = 50
Proof
  strip_tac >>
  `k < 60` by fs[o2_fn_passes_def] >>
  `MEM k (MAP (\i. 37 + i) (COUNT_LIST 23))` by
    (simp[MEM_MAP, MEM_COUNT_LIST] >> qexists_tac `k - 37` >> simp[]) >>
  pop_assum mp_tac >> CONV_TAC (LAND_CONV computeLib.EVAL_CONV) >>
  disch_then strip_assume_tac >>
  gvs[o2_fn_passes_def]
QED

Theorem o2_suffix_mems_used:
  !passes k fn fn'.
    37 <= k /\ passes = DROP k o2_fn_passes /\
    fn_steps_from (\m h. o1_fn_shape_at ShapeO2 C h /\
                         o2_fn_row_djmp_inv m h) rpolicy k passes fn fn' ==>
    fn'.fn_mems_used = fn.fn_mems_used
Proof
  Induct >> simp[fn_steps_from_def] >> rpt gen_tac >> strip_tac >>
  `k < LENGTH o2_fn_passes` by
    (`DROP k o2_fn_passes <> []` by metis_tac[NOT_CONS_NIL] >>
     fs[DROP_EQ_NIL]) >>
  `h = EL k o2_fn_passes /\ passes = DROP (SUC k) o2_fn_passes` by
    metis_tac[DROP_CONS_EL, CONS_11] >>
  `MEM h (DROP 37 o2_fn_passes)` by
    (simp[MEM_DROP] >> qexists_tac `k - 37` >> simp[]) >>
  `h = CFP_Simple VP_PhiElimination ==> wf_function fn /\ wf_ssa fn` by
    (strip_tac >> `k = 39 \/ k = 50` by metis_tac[o2_suffix_phi_index] >>
     gvs[o1_fn_shape_at_def, o2_fn_row_djmp_inv_def, o2_fn_row_def]) >>
  `out.fpo_function.fn_mems_used = fn.fn_mems_used` by
    metis_tac[o2_suffix_step_mems_used] >>
  first_x_assum (qspecl_then [`SUC k`,`out.fpo_function`,`fn'`] mp_tac) >>
  simp[]
QED

(* view_mems_kept of o2ConcretizeCutScratch for the walk view at 37: no pass
   after ConcretizeMemLoc writes fn_mems_used. *)
Theorem o2_walk_view_mems_kept:
  walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37 (DROP 37 o2_fn_passes)
    C' fn observed /\
  MEM name (fn_invoke_targets fn) /\
  lookup_function name C'.ctx_functions = SOME g' ==>
  ?g. lookup_function name observed.cu_context.ctx_functions = SOME g /\
      g.fn_name = g'.fn_name /\ g.fn_mems_used = g'.fn_mems_used
Proof
  rw[walk_view_at_def] >> first_x_assum drule_all >> strip_tac >>
  qexists_tac `g` >> simp[] >>
  conj_tac
  >- (drule fn_steps_from_fn_steps >>
      metis_tac[concretizeAnalysisMetadataScheduleTheory.fn_steps_name]) >>
  mp_tac (Q.SPECL [`DROP 37 o2_fn_passes`,`37`,`g'`,`g`]
    (Q.INST [`C` |-> `C'`] o2_suffix_mems_used)) >> simp[]
QED
