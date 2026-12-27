Theory o2StaticWalkSuffix
Ancestors
  venomFnScheduleRunner venomPassDispatcherProps venomPassDispatcher
  venomPassSchedule venomInst concretizeSuffixMetadataDirect
  concretizeSuffixMetadataCFG list
  algebraicOptSsaCmpProofs

val o2_static_layout_suffix = EVAL ``DROP 37 o2_fn_passes``;

Theorem remove_unused_mems_used:
  (removeUnusedDefs$remove_unused_function fn).fn_mems_used = fn.fn_mems_used
Proof
  Cases_on `removeUnusedDefs$remove_unused_iterate fn` >>
  simp[removeUnusedDefsTheory.remove_unused_function_def] >>
  drule remove_unused_iterate_blocks >> simp[ir_function_component_equality]
QED

Theorem cse_mems_used:
  (cseDefs$cse_function cutoff fn).fn_mems_used = fn.fn_mems_used
Proof
  Cases_on `cseDefs$cse_iterate cutoff fn` >>
  simp[cseDefsTheory.cse_function_def, passSharedDefsTheory.clear_nops_function_def] >>
  drule cse_iterate_blocks >> rw[] >> simp[]
QED

(* TEMPORARILY CHEATED - the proof predates the ordered AlgebraicOptimization definition
Proof
  simp[o2_static_layout_suffix] >> strip_tac >>
  gvs[fn_pass_effects_hold_def, fn_static_layout_effect_holds_def,
      fn_pass_static_layout_effect_def, fn_static_layout_eq_def, fn_pass_tag_def,
      execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs(),
      dft_fn_mems_used,
      phiTransformTheory.transform_function_def,
      sccpDefsTheory.sccp_function_def,
      passTransformTheory.analysis_function_transform_def,
      passTransformTheory.function_map_transform_def,
      branchOptDefsTheory.branch_opt_function_supply_def,
      affineFoldingDefsTheory.af_transform_function_def,
      assertCombinerDefsTheory.ac_transform_function_def,
      algebraicOptDefsTheory.ao_transform_function_supply_def,
      algebraicOptDefsTheory.ao_cmp_flip_function_supply_def,
      algebraicOptDefsTheory.ao_cmp_flip_apply_fn_def,
      algebraicOptDefsTheory.ao_post_flip_cmp_function_def,
      fmpPruneDefsTheory.fmp_prune_function_def,
      fmpPruneDefsTheory.fmp_prune_delete_def,
      assignElimDefsTheory.assign_elim_function_def,
      cse_mems_used, remove_unused_mems_used]
  >~ [`fmp_lower_function_with_restores _ _ _ = SOME _`]
  >- metis_tac[fmp_lower_function_with_restores_mems_used]
  >~ [`make_ssa_current_fn _ _ = _`]
  >- metis_tac[make_ssa_current_fn_mems_used]
  >~ [`simplify_cfg_fn_with_labels _ = _`]
  >- metis_tac[simplify_cfg_fn_with_labels_mems_used]
  >~ [`mmTransformSupply$transform_function_supply _ _ = _`]
  >- (drule mm_transform_function_supply_blocks >> simp[ir_function_component_equality])
  >~ [`loadElimDefs$load_elim_function_supplied _ _ = _`]
  >- (drule load_elim_supplied_blocks_only >> simp[ir_function_component_equality])
  >~ [`sue_expand_function_supply _ _ = _`]
  >- metis_tac[sue_expand_function_supply_mems_used]
  >~ [`cfg_norm_function_supply _ _ = SOME _`]
  >- metis_tac[cfg_norm_function_supply_mems_used]
  >~ [`algebraicOptDefs$ao_cmp_flip_scan _ _`]
  >- (pairarg_tac >> gvs[AllCaseEqs()] >> pairarg_tac >> gvs[])
  >> Cases_on `fn.fn_blocks` >> gvs[]
QED
*)
Triviality o2_static_layout_suffix_step:
  MEM pass (DROP 37 o2_fn_passes) /\
  execute_configured_fn_pass rp pass unit su fn = SOME out /\
  fn_pass_effects_hold (fn_pass_tag pass) fn out ==>
  out.fpo_function.fn_eom = fn.fn_eom /\
  out.fpo_function.fn_mems_used = fn.fn_mems_used
Proof
  simp[o2_static_layout_suffix] >> strip_tac >>
  gvs[fn_pass_effects_hold_def, fn_static_layout_effect_holds_def,
      fn_pass_static_layout_effect_def, fn_static_layout_eq_def, fn_pass_tag_def,
      execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs(),
      dft_fn_mems_used,
      phiTransformTheory.transform_function_def,
      sccpDefsTheory.sccp_function_def,
      passTransformTheory.analysis_function_transform_def,
      passTransformTheory.function_map_transform_def,
      branchOptDefsTheory.branch_opt_function_supply_def,
      affineFoldingDefsTheory.af_transform_function_def,
      assertCombinerDefsTheory.ac_transform_function_def,
      algebraicOptDefsTheory.ao_transform_function_supply_def,
      algebraicOptDefsTheory.ao_post_flip_cmp_function_def,
      fmpPruneDefsTheory.fmp_prune_function_def,
      fmpPruneDefsTheory.fmp_prune_delete_def,
      assignElimDefsTheory.assign_elim_function_def,
      cse_mems_used, remove_unused_mems_used]
  >~ [`fmp_lower_function_with_restores _ _ _ = SOME _`]
  >- metis_tac[fmp_lower_function_with_restores_mems_used]
  >~ [`make_ssa_current_fn _ _ = _`]
  >- metis_tac[make_ssa_current_fn_mems_used]
  >~ [`simplify_cfg_fn_with_labels _ = _`]
  >- metis_tac[simplify_cfg_fn_with_labels_mems_used]
  >~ [`mmTransformSupply$transform_function_supply _ _ = _`]
  >- (drule mm_transform_function_supply_blocks >> simp[ir_function_component_equality])
  >~ [`loadElimDefs$load_elim_function_supplied _ _ = _`]
  >- (drule load_elim_supplied_blocks_only >> simp[ir_function_component_equality])
  >~ [`sue_expand_function_supply _ _ = _`]
  >- metis_tac[sue_expand_function_supply_mems_used]
  >~ [`cfg_norm_function_supply _ _ = SOME _`]
  >- metis_tac[cfg_norm_function_supply_mems_used]
  >~ [`FOLDL (ao_visit _ _) _ _ = _`]
  >- (drule ao_visit_fold_fields >> strip_tac >> gvs[])
  >> Cases_on `fn.fn_blocks` >> gvs[]
QED

Triviality o2_static_layout_suffix_fold:
  !passes unit su fn labels relabels fn' ls ds t.
    EVERY (\p. MEM p (DROP 37 o2_fn_passes)) passes /\
    run_configured_fn_pass_fold execute_configured_fn_pass rp passes
      unit su fn labels relabels = SOME (fn',ls,ds,t) ==>
    fn'.fn_eom = fn.fn_eom /\ fn'.fn_mems_used = fn.fn_mems_used
Proof
  Induct >> simp[run_configured_fn_pass_fold_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >>
  first_x_assum drule_all >> strip_tac >>
  drule_all o2_static_layout_suffix_step >> simp[]
QED

Theorem o2_static_walk_suffix_layout:
  run_configured_fn_pass_fold execute_configured_fn_pass rp (DROP 37 o2_fn_passes)
    unit su fn labels relabels = SOME (fn',ls,ds,t) ==>
  fn'.fn_eom = fn.fn_eom /\ fn'.fn_mems_used = fn.fn_mems_used
Proof
  strip_tac >> irule o2_static_layout_suffix_fold >>
  goal_assum (drule_at Any) >> simp[EVERY_MEM]
QED
