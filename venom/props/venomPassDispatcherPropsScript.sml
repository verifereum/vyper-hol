Theory venomPassDispatcherProps
Ancestors
  venomPassDispatcher fmpRestoreErase fmpRestoreEraseProps
  makeSsaCurrentProps cfgNormSupplyProofs singleUseExpansionSupplyProofs
  simplifyCfgLabelProps lowerDloadSupplyProofs
  concretizeMemLocTransitionProofs fmpLowerProps fmpLowerInvokeProps
  dretDesugarProofs dftStructural venomInst list fmpRestoreCheck
  memoryCopyElisionProofs[qualified,ignore_grammar]
  mmSupplyWfProofs[qualified,ignore_grammar]
  mmDloadProofs[qualified,ignore_grammar]
  algebraicOptChainProofs[qualified,ignore_grammar]
  algebraicOptWfProofs[qualified,ignore_grammar]
  algebraicOptShapeProofs[qualified,ignore_grammar]
  assignElimCorrectness[qualified,ignore_grammar]

Theorem strip_dalloca_restores_scan[local]:
  fcg_scan_function (strip_dalloca_restores fn) = fcg_scan_function fn
Proof
  simp[fcgDefsTheory.fcg_scan_function_def, strip_dalloca_restores_insts] >>
  Q.SPEC_TAC (`fn_insts fn`, `insts`) >>
  Induct >> simp[fcgDefsTheory.get_invoke_targets_def] >> strip_tac >>
  Cases_on `h.inst_opcode = SETFMP` >>
  simp[fcgDefsTheory.get_invoke_targets_def] >>
  Cases_on `h.inst_opcode = INVOKE` >>
  simp[CaseEq "list", CaseEq "operand"]
QED

Theorem fn_identity_metadata_eq_call_abi[local]:
  fn_identity_metadata_eq after before ==>
  after.fn_call_abi = before.fn_call_abi
Proof
  simp[venomInstTheory.fn_identity_metadata_eq_def]
QED

Theorem fmp_lower_function_success_has_signature[local]:
  fmp_lower_function ctx s fn = SOME (fn',s') ==>
  IS_SOME fn'.fn_fmp_signature
Proof
  simp[fmpLowerDefsTheory.fmp_lower_function_def,
       fmpLowerDefsTheory.fmp_lower_function_with_info_def,
       fmpLowerDefsTheory.fmp_checked_seal_def,
       fmpLowerDefsTheory.fmp_seal_def, AllCaseEqs()] >>
  strip_tac >> gvs[]
QED
Theorem dft_fn_metadata[local]:
  fn_identity_metadata_eq (dft_fn fn) fn /\
  fn_static_input_eq (dft_fn fn) fn /\
  fn_static_layout_eq (dft_fn fn) fn /\
  fn_fmp_convention_eq (dft_fn fn) fn
Proof
  simp[dftDefsTheory.dft_fn_def] >>
  pairarg_tac >>
  simp[venomInstTheory.fn_identity_metadata_eq_def,
       venomInstTheory.fn_static_input_eq_def,
       venomInstTheory.fn_static_layout_eq_def,
       venomInstTheory.fn_fmp_convention_eq_def]
QED

Theorem sue_blocks_invoke_labels_eq_scan[local]:
  !bbs.
    FLAT (MAP (\bb. MAP FST (get_invoke_targets bb.bb_instructions)) bbs) =
    MAP FST (get_invoke_targets (fn_insts_blocks bbs))
Proof
  Induct_on `bbs` >>
  simp[venomInstTheory.fn_insts_blocks_def, fcgDefsTheory.cfg_invoke_labels_append,
       fcgDefsTheory.get_invoke_targets_def]
QED

Theorem sue_fn_invoke_labels_eq_scan[local]:
  sue_fn_invoke_labels fn = MAP FST (fcg_scan_function fn)
Proof
  simp[sue_fn_invoke_labels_def, fcgDefsTheory.fcg_scan_function_def,
       venomInstTheory.fn_insts_def, sue_blocks_invoke_labels_eq_scan]
QED

Triviality remove_unused_iterate_blocks:
  !fn out. removeUnusedDefs$remove_unused_iterate fn = SOME out ==>
    out = fn with fn_blocks := out.fn_blocks
Proof
  simp[removeUnusedDefsTheory.remove_unused_iterate_def] >>
  ho_match_mp_tac WhileTheory.OWHILE_IND >>
  simp[removeUnusedDefsTheory.remove_unused_single_pass_def,
       passSharedDefsTheory.clear_nops_function_def,
       passTransformTheory.function_map_transform_def] >>
  rpt strip_tac >> gvs[venomInstTheory.ir_function_component_equality]
QED

Triviality mm_transform_function_supply_blocks:
  mmTransformSupply$transform_function_supply s fn = (out,s') ==>
  out with fn_blocks := fn.fn_blocks = fn
Proof
  qsuff_tac `FST (mmTransformSupply$transform_function_supply s fn)
    with fn_blocks := fn.fn_blocks = fn` >- (strip_tac >> strip_tac >> gvs[]) >>
  simp[mmTransformSupplyTheory.transform_function_supply_def,
       mmTransformTheory.transform_function_with_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL mm_step (fn,state) indices` >>
  qabbrev_tac `same_fields = \(p : ir_function # ir_supply).
    (FST p with fn_blocks := fn.fn_blocks) = fn` >>
  `same_fields (FOLDL mm_step (fn,state) indices)` suffices_by simp[Abbr `same_fields`] >>
  irule FOLDL_preserves >>
  simp[Abbr `same_fields`, Abbr `mm_step`, pairTheory.FORALL_PROD] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[] >>
  BasicProvers.TOP_CASE_TAC >> fs[]
QED

Triviality cse_iterate_blocks:
  !fn out. cseDefs$cse_iterate cutoff fn = SOME out ==>
  ?blocks. out = fn with fn_blocks := blocks
Proof
  simp[cseDefsTheory.cse_iterate_def] >>
  ho_match_mp_tac WhileTheory.OWHILE_IND >>
  simp[cseDefsTheory.cse_single_pass_def,
       passTransformTheory.function_map_transform_def] >>
  rpt strip_tac >> gvs[venomInstTheory.ir_function_component_equality]
QED

Theorem execute_configured_fn_pass_effects:
  execute_configured_fn_pass rpolicy pass unit s fn = SOME out ==>
  fn_pass_effects_hold (fn_pass_tag pass) fn out
Proof
  Cases_on `pass` >> TRY (rename1 `CFP_Simple tag` >> Cases_on `tag`) >>
  gvs[execute_configured_fn_pass_def, fn_pass_output_def, venomPassScheduleTheory.fn_pass_tag_def,
      fn_pass_effects_hold_def, fn_metadata_effect_holds_def,
      fn_static_layout_effect_holds_def, fn_abi_effect_holds_def,
      fn_pass_metadata_effect_def, fn_pass_static_layout_effect_def,
      fn_pass_abi_effect_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  imp_res_tac concretize_function_fuel_metadata_transition >>
  imp_res_tac concretize_function_fuel_in_context_metadata_transition >>
  imp_res_tac concretize_function_fuel_sets_eom >>
  imp_res_tac concretize_function_fuel_in_context_sets_eom >>
  imp_res_tac dft_fn_metadata >>
  imp_res_tac cfg_norm_function_supply_metadata >>
  imp_res_tac dret_desugar_function_metadata >>
  imp_res_tac fmp_lower_function_with_restores_strip >>
  imp_res_tac fmp_lower_function_preserves_nonfmp_metadata >>
  imp_res_tac fmp_lower_function_success_has_signature >>
  imp_res_tac lower_dload_function_supply_metadata >>
  imp_res_tac make_ssa_current_fn_metadata >>
  imp_res_tac simplify_cfg_fn_with_labels_metadata >>
  imp_res_tac sue_expand_function_supply_structural >>
  gvs[dft_fn_metadata, fn_identity_metadata_eq_call_abi,
      strip_dalloca_restores_def,
      venomInstTheory.fn_identity_metadata_eq_def,
      venomInstTheory.fn_static_input_eq_def,
      venomInstTheory.fn_static_layout_eq_def,
      venomInstTheory.fn_fmp_convention_eq_def] >>
  gvs[affineFoldingDefsTheory.af_transform_function_def,
      algebraicOptDefsTheory.ao_transform_function_supply_def,
      algebraicOptDefsTheory.ao_cmp_flip_function_supply_def,
      algebraicOptDefsTheory.ao_post_flip_cmp_function_def,
      algebraicOptDefsTheory.ao_cmp_flip_apply_fn_def,
      assertCombinerDefsTheory.ac_transform_function_def,
      assertElimDefsTheory.assert_elim_function_def,
      assignElimDefsTheory.assign_elim_function_def,
      branchOptDefsTheory.branch_opt_function_supply_def,
      fmpPruneDefsTheory.fmp_prune_function_def,
      fmpPruneDefsTheory.fmp_prune_delete_def,
      literalsCodesizeDefsTheory.lit_codesize_function_def,
      memoryCopyElisionDefsTheory.copy_elision_function_def,
      overflowElimDefsTheory.overflow_elim_function_def,
      phiTransformTheory.transform_function_def,
      removeUnusedDefsTheory.remove_unused_function_def,
      cseDefsTheory.cse_function_def,
      rtaDefsTheory.rta_transform_function_supply_def,
      sccpDefsTheory.sccp_function_def, passSharedDefsTheory.clear_nops_function_def,
      passTransformTheory.analysis_function_transform_def,
      passTransformTheory.analysis_function_transform_widen_def,
      passTransformTheory.function_map_transform_def, AllCaseEqs()] >>
  TRY (qpat_x_assum `_ = if lower_dload_invalidates_layout fn then _ else _`
        mp_tac >> Cases_on `lower_dload_invalidates_layout fn` >> simp[]) >>
  TRY (qmatch_asmsub_abbrev_tac `algebraicOptDefs$ao_cmp_flip_scan dfg insts` >>
       Cases_on `algebraicOptDefs$ao_cmp_flip_scan dfg insts` >>
       rename1 `_ = (flips, rest)` >>
       Cases_on `rest` >> gvs[AllCaseEqs()]) >>
  TRY (Cases_on `removeUnusedDefs$remove_unused_iterate fn` >>
       gvs[] >> drule remove_unused_iterate_blocks >>
       simp[venomInstTheory.ir_function_component_equality]) >>
  TRY (qmatch_goalsub_abbrev_tac `cseDefs$cse_iterate cutoff fn` >>
       Cases_on `cseDefs$cse_iterate cutoff fn` >> gvs[] >>
       drule cse_iterate_blocks >>
       simp[venomInstTheory.ir_function_component_equality]) >>
  TRY (drule mm_transform_function_supply_blocks >>
       simp[venomInstTheory.ir_function_component_equality]) >>
  Cases_on `fn.fn_blocks` >> gvs[venomInstTheory.fmp_signature_component_equality]
QED

Definition runner_refines_current_dispatch_def:
  runner_refines_current_dispatch runner <=>
    !rpolicy pass unit supply fn.
      runner rpolicy pass unit supply fn =
      execute_configured_fn_pass rpolicy pass unit supply fn
End

Theorem execute_configured_fn_pass_self_refines:
  runner_refines_current_dispatch execute_configured_fn_pass
Proof
  simp[runner_refines_current_dispatch_def]
QED

Triviality invoke_target_member:
  !insts target. MEM target (MAP FST (get_invoke_targets insts)) <=>
    ?inst rest. MEM inst insts /\ inst.inst_opcode = INVOKE /\
                inst.inst_operands = Label target :: rest
Proof
  Induct >> simp[fcgDefsTheory.get_invoke_targets_def] >>
  strip_tac >> Cases_on `h.inst_opcode = INVOKE` >>
  simp[RIGHT_AND_OVER_OR, EXISTS_OR_THM] >>
  Cases_on `h.inst_operands` >> gvs[] >>
  rename1 `h.inst_operands = op::ops` >>
  Cases_on `op` >> gvs[] >> gen_tac >> Cases_on `target = s` >> gvs[]
QED

Triviality af_transform_inst_invoke:
  (affineFoldingDefs$af_transform_inst dfg vi inst).inst_opcode = INVOKE ==>
  affineFoldingDefs$af_transform_inst dfg vi inst = inst
Proof
  simp[affineFoldingDefsTheory.af_transform_inst_def, AllCaseEqs()] >>
  Cases_on `affineFoldingDefs$af_rewrite_inst dfg vi inst` >> gvs[] >>
  gvs[affineFoldingDefsTheory.af_rewrite_inst_def, AllCaseEqs()]
QED

Triviality phi_transform_inst_invoke:
  (phiTransform$transform_inst dfg inst).inst_opcode = INVOKE ==>
  phiTransform$transform_inst dfg inst = inst
Proof
  Cases_on `phiOrigins$phi_single_origin dfg inst` >>
  simp[phiTransformTheory.transform_inst_def]
QED

Triviality assert_elim_inst_invoke:
  (assertElimDefs$assert_elim_inst v inst).inst_opcode = INVOKE ==>
  assertElimDefs$assert_elim_inst v inst = inst
Proof
  simp[assertElimDefsTheory.assert_elim_inst_def,
       passSharedDefsTheory.mk_nop_inst_def, AllCaseEqs()] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[]
QED

Triviality lit_codesize_inst_invoke:
  (literalsCodesizeDefs$lit_codesize_inst inst).inst_opcode = INVOKE ==>
  literalsCodesizeDefs$lit_codesize_inst inst = inst
Proof
  simp[literalsCodesizeDefsTheory.lit_codesize_inst_def, AllCaseEqs()] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[]
QED

Triviality overflow_elim_block_invoke:
  !insts idx i. MEM i (overflowElimDefs$overflow_elim_block_insts dfg ra lbl idx insts) /\
    i.inst_opcode = INVOKE ==> MEM i insts
Proof
  Induct >> simp[overflowElimDefsTheory.overflow_elim_block_insts_def] >>
  rpt strip_tac >> gvs[overflowElimDefsTheory.overflow_elim_inst_def,
                      passSharedDefsTheory.mk_nop_inst_def, AllCaseEqs()] >>
  metis_tac[]
QED

Triviality remove_unused_inst_origin:
  ((removeUnusedDefs$remove_unused_inst live i).inst_opcode <> NOP \/
   (removeUnusedDefs$remove_unused_inst live i).inst_operands <> []) ==>
  removeUnusedDefs$remove_unused_inst live i = i
Proof
  rw[removeUnusedDefsTheory.remove_unused_inst_def,
     passSharedDefsTheory.mk_nop_inst_def]
QED

Triviality remove_unused_single_pass_inst_origin:
  MEM i (fn_insts (removeUnusedDefs$remove_unused_single_pass fn)) /\
  (i.inst_opcode <> NOP \/ i.inst_operands <> []) ==> MEM i (fn_insts fn)
Proof
  simp[removeUnusedDefsTheory.remove_unused_single_pass_def,
       removeUnusedDefsTheory.remove_unused_block_def,
       passSharedDefsTheory.clear_nops_function_def,
       passSharedDefsTheory.clear_nops_block_def,
       passTransformTheory.function_map_transform_def,
       venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
       MEM_FLAT, PULL_EXISTS, MEM_MAP, MEM_FILTER, indexedListsTheory.MEM_MAPi] >>
  rpt strip_tac >> gvs[] >>
  qexists_tac `bb'` >> metis_tac[EL_MEM, remove_unused_inst_origin]
QED

Triviality remove_unused_iterate_inst_origin:
  !fn out. removeUnusedDefs$remove_unused_iterate fn = SOME out ==>
    !i. MEM i (fn_insts out) /\ (i.inst_opcode <> NOP \/ i.inst_operands <> []) ==> MEM i (fn_insts fn)
Proof
  simp[removeUnusedDefsTheory.remove_unused_iterate_def] >>
  ho_match_mp_tac WhileTheory.OWHILE_IND >>
  rpt strip_tac >> gvs[] >>
  metis_tac[remove_unused_single_pass_inst_origin]
QED

Theorem remove_unused_function_inst_origin:
  MEM i (fn_insts (removeUnusedDefs$remove_unused_function fn)) /\
  (i.inst_opcode <> NOP \/ i.inst_operands <> []) ==> MEM i (fn_insts fn)
Proof
  Cases_on `removeUnusedDefs$remove_unused_iterate fn` >>
  gvs[removeUnusedDefsTheory.remove_unused_function_def] >>
  metis_tac[remove_unused_iterate_inst_origin]
QED

Theorem fmp_prune_operand_origin:
  fmpPruneDefs$fmp_prune_function fn = SOME out /\
  MEM i (fn_insts out) /\
  (i.inst_opcode = INVOKE \/ MEM (Label l) i.inst_operands) ==>
  MEM i (fn_insts fn)
Proof
  simp[fmpPruneDefsTheory.fmp_prune_function_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  Cases_on `fn.fn_blocks` >>
  gvs[fmpPruneDefsTheory.fmp_prune_delete_def, venomInstTheory.fn_insts_def,
      venomInstTheory.fn_insts_blocks_def, venomWfPropsTheory.fn_insts_blocks_flat,
      MEM_FLAT, PULL_EXISTS, MEM_MAP, MEM_FILTER] >>
  gvs[fmpLowerDefsTheory.set_param_index_def] >>
  TRY (Cases_on `inst.inst_opcode = RETPC_PARAM` >> gvs[]) >>
  metis_tac[]
QED

Triviality branch_opt_block_supply_invoke:
  branchOptDefs$branch_opt_block_supply dfg live s bb = (out,s') /\
  MEM i out.bb_instructions /\ i.inst_opcode = INVOKE ==>
  MEM i bb.bb_instructions
Proof
  simp[branchOptDefsTheory.branch_opt_block_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[MEM_APPEND, AllCaseEqs()] >>
  gvs[NULL_EQ] >> metis_tac[rich_listTheory.MEM_FRONT_NOT_NIL]
QED

Triviality branch_opt_blocks_supply_invoke:
  !bbs s out s' i bb.
    branchOptDefs$branch_opt_blocks_supply dfg live s bbs = (out,s') /\
    MEM bb out /\ MEM i bb.bb_instructions /\ i.inst_opcode = INVOKE ==>
    ?source. MEM source bbs /\ MEM i source.bb_instructions
Proof
  Induct >> simp[branchOptDefsTheory.branch_opt_blocks_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[branch_opt_block_supply_invoke]
QED

Triviality sccp_subst_invoke_target:
  MAP (sccpDefs$const_subst_op vals) ops = Label target :: rest ==>
  ?args. ops = Label target :: args
Proof
  Cases_on `ops` >> simp[] >>
  rename1 `sccpDefs$const_subst_op vals op = Label target` >>
  Cases_on `op` >> simp[sccpDefsTheory.const_subst_op_def, AllCaseEqs()]
QED

Triviality sccp_inst_invoke:
  (sccpDefs$sccp_inst vals i).inst_opcode = INVOKE /\
  (sccpDefs$sccp_inst vals i).inst_operands = Label target :: rest ==>
  i.inst_opcode = INVOKE /\ ?args. i.inst_operands = Label target :: args
Proof
  simp[sccpDefsTheory.sccp_inst_def, passSharedDefsTheory.mk_nop_inst_def] >>
  rw[AllCaseEqs()] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[] >>
  metis_tac[sccp_subst_invoke_target]
QED

Triviality rta_transform_inst_supply_invoke:
  rtaDefs$rta_transform_inst_supply fn s i = (out,s') /\
  MEM j out /\ j.inst_opcode = INVOKE ==> j = i
Proof
  simp[rtaDefsTheory.rta_transform_inst_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[rtaDefsTheory.mk_iszero_inst_def,
    rtaDefsTheory.mk_assert_inst_def, rtaDefsTheory.mk_jmp_inst_def, MEM]
QED

Triviality rta_transform_insts_supply_invoke:
  !insts s out s' i.
    rtaDefs$rta_transform_insts_supply fn s insts = (out,s') /\
    MEM i out /\ i.inst_opcode = INVOKE ==> MEM i insts
Proof
  Induct >> simp[rtaDefsTheory.rta_transform_insts_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[rta_transform_inst_supply_invoke]
QED

Triviality rta_transform_blocks_supply_invoke:
  !bbs s out s' i bb.
    rtaDefs$rta_transform_blocks_supply fn s bbs = (out,s') /\
    MEM bb out /\ MEM i bb.bb_instructions /\ i.inst_opcode = INVOKE ==>
    ?source. MEM source bbs /\ MEM i source.bb_instructions
Proof
  Induct >> simp[rtaDefsTheory.rta_transform_blocks_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[rta_transform_insts_supply_invoke]
QED

Triviality ac_merge_inst_invoke:
  assertCombinerDefs$ac_merge_inst candidates merged s i = (merged',out,s') /\
  MEM j out /\ j.inst_opcode = INVOKE /\ j.inst_operands = Label name :: args ==> j = i
Proof
  simp[assertCombinerDefsTheory.ac_merge_inst_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[MEM] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[]
QED

Triviality ac_merge_insts_invoke:
  !insts merged s out s' i.
    assertCombinerDefs$ac_merge_insts candidates merged s insts = (out,s') /\
    MEM i out /\ i.inst_opcode = INVOKE /\ i.inst_operands = Label name :: args ==>
    MEM i insts
Proof
  Induct >> simp[assertCombinerDefsTheory.ac_merge_insts_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[ac_merge_inst_invoke]
QED

Triviality ac_transform_blocks_invoke:
  !bbs s out s' i bb.
    assertCombinerDefs$ac_transform_blocks dfg s bbs = (out,s') /\
    MEM bb out /\ MEM i bb.bb_instructions /\ i.inst_opcode = INVOKE /\
    i.inst_operands = Label name :: args ==>
    ?source. MEM source bbs /\ MEM i source.bb_instructions
Proof
  Induct >> simp[assertCombinerDefsTheory.ac_transform_blocks_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[assertCombinerDefsTheory.ac_transform_block_def, AllCaseEqs()] >>
  metis_tac[ac_merge_insts_invoke]
QED

Triviality copy_elision_inst_invoke:
  (memoryCopyElisionDefs$copy_elision_inst bp dfg cfl i).inst_opcode = INVOKE ==>
  memoryCopyElisionDefs$copy_elision_inst bp dfg cfl i = i
Proof
  simp[memoryCopyElisionDefsTheory.copy_elision_inst_def,
       passSharedDefsTheory.mk_nop_inst_def, AllCaseEqs()] >>
  rw[] >> BasicProvers.EVERY_CASE_TAC >>
  gvs[passSharedDefsTheory.is_copy_opcode_def]
QED

Triviality load_store_fold_origin:
  !insts lf acc i.
    MEM i (SND (FOLDL
      (\(lf,acc) j.
        let (lf',j') = memoryCopyElisionDefs$load_store_step aliases bp uc (lf,j) in
        (lf',acc ++ [j']))
      (lf,acc) insts)) ==>
    MEM i acc \/ MEM i insts \/ ?j. MEM j insts /\ i = passSharedDefs$mk_nop_inst j
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `memoryCopyElisionDefs$load_store_step aliases bp uc (lf,h)` >>
  strip_tac >> gvs[] >>
  rename1 `memoryCopyElisionDefs$load_store_step aliases bp uc (lf,h) = (lf',j')` >>
  first_x_assum (qspecl_then [`lf'`, `acc ++ [j']`, `i`] mp_tac) >>
  qspecl_then [`aliases`, `bp`, `uc`, `lf`, `h`]
    mp_tac memoryCopyElisionProofsTheory.lse_step_inst_or_nop >>
  simp[] >> metis_tac[]
QED

Triviality load_store_elim_block_inst_origin:
  MEM i (memoryCopyElisionDefs$load_store_elim_block aliases bp uc bb).bb_instructions /\
  (i.inst_opcode = INVOKE \/ i.inst_operands <> []) ==> MEM i bb.bb_instructions
Proof
  simp[memoryCopyElisionDefsTheory.load_store_elim_block_def] >>
  pairarg_tac >> simp[] >> rpt strip_tac >>
  qspecl_then [`bb.bb_instructions`, `FEMPTY`, `[]`, `i`] mp_tac
    load_store_fold_origin >>
  simp[] >> strip_tac >> gvs[passSharedDefsTheory.mk_nop_inst_def]
QED

Theorem copy_elision_function_label_absent:
  wf_function fn /\ fn_inst_wf fn /\
  (!i. MEM i (fn_insts fn) ==> ~MEM (Label l) i.inst_operands) ==>
  !i. MEM i (fn_insts (memoryCopyElisionDefs$copy_elision_function fn)) ==>
    ~MEM (Label l) i.inst_operands
Proof
  simp[memoryCopyElisionDefsTheory.copy_elision_function_def,
       passSharedDefsTheory.clear_nops_function_def,
       passSharedDefsTheory.clear_nops_block_def,
       passTransformTheory.analysis_function_transform_def,
       passTransformTheory.function_map_transform_def,
       venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
       MEM_FLAT, PULL_EXISTS, MEM_MAP, MEM_FILTER] >>
  rpt strip_tac >> gvs[] >>
  `i.inst_operands <> []` by (strip_tac >> gvs[]) >>
  drule (SIMP_RULE (srw_ss()) [AND_IMP_INTRO]
    load_store_elim_block_inst_origin) >>
  simp[passTransformTheory.analysis_block_transform_def,
       MEM_FLAT, PULL_EXISTS, MEM_MAP, indexedListsTheory.MEM_MAPi] >>
  rpt strip_tac >> gvs[] >>
  qpat_x_assum `MEM (Label l) _` mp_tac >> simp[] >>
  irule memoryCopyElisionProofsTheory.copy_elision_analysis_inst_label_absent >>
  simp[venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
       MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[EL_MEM]
QED

Triviality mm_apply_groups_origin:
  mmTransformSupply$apply_groups_inst_supply mode nops reps s i = (out,s') /\
  MEM j out /\ (j.inst_opcode = INVOKE \/ ?l. MEM (Label l) j.inst_operands) ==>
  j = i
Proof
  Cases_on `mode` >>
  rw[mmTransformSupplyTheory.apply_groups_inst_supply_def, AllCaseEqs()] >>
  gvs[mmTransformTheory.mk_nop_from_def, mmTransformTheory.mk_bulk_copy_inst_def,
      mmTransformTheory.mk_load_inst_def, mmTransformTheory.mk_mstore_from_load_def,
      mmScanTheory.mode_load_opcode_def, mmScanTheory.mode_copy_opcode_def, MEM]
QED

Triviality mm_apply_memzero_origin:
  mmTransformSupply$apply_memzero_inst_supply nops reps s i = (out,s') /\
  MEM j out /\ (j.inst_opcode = INVOKE \/ ?l. MEM (Label l) j.inst_operands) ==>
  j = i
Proof
  rw[mmTransformSupplyTheory.apply_memzero_inst_supply_def, AllCaseEqs()] >>
  gvs[mmTransformTheory.mk_nop_from_def, mmTransformTheory.mk_zero_store_inst_def,
      mmTransformTheory.mk_memzero_calldatacopy_def, MEM]
QED

Triviality mm_flat_map_groups_origin:
  mmTransformSupply$mm_flat_map_supply
    (mmTransformSupply$apply_groups_inst_supply mode nops reps) s insts = (out,s') /\
  MEM j out /\ (j.inst_opcode = INVOKE \/ ?l. MEM (Label l) j.inst_operands) ==>
  MEM j insts
Proof
  strip_tac >>
  drule_at (Pat `mmTransformSupply$mm_flat_map_supply _ _ _ = _`)
    mmSupplyWfProofsTheory.mm_flat_map_supply_origin >>
  disch_then (qspec_then
    `\j. j.inst_opcode = INVOKE \/ ?l. MEM (Label l) j.inst_operands` mp_tac) >>
  disch_then (qspec_then `j` mp_tac) >> simp[] >>
  (impl_tac >- metis_tac[mm_apply_groups_origin]) >> simp[]
QED

Triviality mm_flat_map_memzero_origin:
  mmTransformSupply$mm_flat_map_supply
    (mmTransformSupply$apply_memzero_inst_supply nops reps) s insts = (out,s') /\
  MEM j out /\ (j.inst_opcode = INVOKE \/ ?l. MEM (Label l) j.inst_operands) ==>
  MEM j insts
Proof
  strip_tac >>
  drule_at (Pat `mmTransformSupply$mm_flat_map_supply _ _ _ = _`)
    mmSupplyWfProofsTheory.mm_flat_map_supply_origin >>
  disch_then (qspec_then
    `\j. j.inst_opcode = INVOKE \/ ?l. MEM (Label l) j.inst_operands` mp_tac) >>
  disch_then (qspec_then `j` mp_tac) >> simp[] >>
  (impl_tac >- metis_tac[mm_apply_memzero_origin]) >> simp[]
QED

Triviality mm_transform_block_supply_origin:
  mmTransformSupply$transform_block_supply dfg s bb = (out,s') /\
  MEM j out.bb_instructions /\
  (j.inst_opcode = INVOKE \/ ?l. MEM (Label l) j.inst_operands) ==>
  MEM j bb.bb_instructions
Proof
  simp[mmTransformSupplyTheory.transform_block_supply_def,
       mmTransformSupplyTheory.transform_block_memzero_supply_def,
       mmTransformSupplyTheory.transform_block_mode_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  imp_res_tac mm_flat_map_groups_origin >>
  imp_res_tac mm_flat_map_memzero_origin
QED

Triviality mm_transform_block_dload_origin:
  MEM j (mmTransform$transform_block_dload pairs bb).bb_instructions /\
  j.inst_opcode = INVOKE ==>
  MEM j bb.bb_instructions
Proof
  simp[mmTransformTheory.transform_block_dload_def, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  fs[mmTransformTheory.transform_dload_inst_def] >>
  IF_CASES_TAC >>
  gvs[mmTransformTheory.mk_nop_from_def] >>
  BasicProvers.TOP_CASE_TAC >> gvs[mmTransformTheory.mk_dloadbytes_inst_def]
QED

Triviality mm_transform_function_supply_origin:
  mmTransformSupply$transform_function_supply s fn = (out,s') /\
  MEM j (fn_insts out) /\ j.inst_opcode = INVOKE ==>
  MEM j (fn_insts fn)
Proof
  simp[mmTransformSupplyTheory.transform_function_supply_def,
       mmTransformTheory.transform_function_with_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL mm_step (fn,state) indices` >>
  qabbrev_tac `origin = \(p : ir_function # ir_supply).
    MEM j (fn_insts (FST p)) ==> MEM j (fn_insts fn)` >>
  strip_tac >>
  `origin (FOLDL mm_step (fn,state) indices)` suffices_by (gvs[Abbr `origin`] >> metis_tac[]) >>
  irule FOLDL_preserves >>
  simp[Abbr `origin`, Abbr `mm_step`, pairTheory.FORALL_PROD] >>
  rpt gen_tac >> strip_tac >> IF_CASES_TAC >> simp[] >>
  BasicProvers.TOP_CASE_TAC >> fs[venomInstTheory.fn_insts_def,
       venomWfPropsTheory.fn_insts_blocks_flat, MEM_FLAT, PULL_EXISTS, MEM_MAP] >>
  rpt strip_tac >> gvs[] >>
  imp_res_tac listTheory.MEM_LUPDATE_E >>
  gvs[MEM_MAP] >>
  metis_tac[mm_transform_block_supply_origin, mm_transform_block_dload_origin, EL_MEM]
QED

Triviality mm_transform_block_dload_label_origin:
  MEM bb fn.fn_blocks /\ MEM bb' fn.fn_blocks /\
  MEM j (mmTransform$transform_block_dload
    (mmScan$find_dload_pairs (dfg_build_function fn) bb.bb_instructions) bb').bb_instructions /\
  MEM (Label l) j.inst_operands ==>
  ?i. MEM i (fn_insts fn) /\ MEM (Label l) i.inst_operands
Proof
  simp[mmTransformTheory.transform_block_dload_def, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  `MEM y (fn_insts fn)` by
    (simp[venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
          MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  mp_tac (Q.INST [`bb` |-> `bb`, `fn` |-> `fn`, `i` |-> `y`,
    `op` |-> `Label l`,
    `pairs` |-> `mmScan$find_dload_pairs (dfg_build_function fn) bb.bb_instructions`]
    mmDloadProofsTheory.mm_dload_operand_origin) >>
  simp[] >> metis_tac[]
QED

Theorem mm_transform_function_supply_label_origin:
  mmTransformSupply$transform_function_supply s fn = (out,s') /\
  MEM j (fn_insts out) /\ MEM (Label l) j.inst_operands ==>
  ?i. MEM i (fn_insts fn) /\ MEM (Label l) i.inst_operands
Proof
  simp[mmTransformSupplyTheory.transform_function_supply_def,
       mmTransformTheory.transform_function_with_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL mm_step (fn,state) indices` >>
  qabbrev_tac `origin = \(p : ir_function # ir_supply).
    !j. MEM j (fn_insts (FST p)) /\ MEM (Label l) j.inst_operands ==>
      ?i. MEM i (fn_insts fn) /\ MEM (Label l) i.inst_operands` >>
  strip_tac >>
  `origin (FOLDL mm_step (fn,state) indices)` suffices_by (gvs[Abbr `origin`] >> metis_tac[]) >>
  irule FOLDL_preserves >>
  simp[Abbr `origin`, Abbr `mm_step`, pairTheory.FORALL_PROD] >>
  conj_tac >- metis_tac[] >>
  rpt gen_tac >> strip_tac >> reverse IF_CASES_TAC
  >- (simp[] >> metis_tac[]) >>
  simp[] >> gen_tac >> BasicProvers.TOP_CASE_TAC >> fs[venomInstTheory.fn_insts_def,
       venomWfPropsTheory.fn_insts_blocks_flat, MEM_FLAT, PULL_EXISTS, MEM_MAP] >>
  rpt strip_tac >> gvs[] >>
  imp_res_tac listTheory.MEM_LUPDATE_E >> gvs[MEM_MAP] >>
  imp_res_tac mm_transform_block_supply_origin >>
  imp_res_tac (SIMP_RULE (srw_ss())
    [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
     MEM_FLAT, MEM_MAP, PULL_EXISTS] mm_transform_block_dload_label_origin) >>
  metis_tac[EL_MEM]
QED

Triviality ao_chain_positive_not_label:
  alist$ALOOKUP (algebraicOptDefs$ao_compute_iszero_targets insts) v = SOME chn /\
  0 < k /\ k < LENGTH chn ==>
  list$EL k chn <> Label name
Proof
  Cases_on `k` >> simp[] >> strip_tac >>
  drule_all algebraicOptChainProofsTheory.ao_compute_iszero_targets_adjacent >>
  strip_tac >> gvs[]
QED

Triviality ao_resolve_invoke_label:
  algebraicOptDefs$ao_resolve_iszero_op
    (algebraicOptDefs$ao_compute_iszero_targets insts) INVOKE op = Label name ==>
  op = Label name
Proof
  Cases_on `op` >> simp[algebraicOptDefsTheory.ao_resolve_iszero_op_def] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  irule ao_chain_positive_not_label >>
  simp[arithmeticTheory.MOD_2] >>
  gvs[arithmeticTheory.MOD_2] >> BasicProvers.EVERY_CASE_TAC >> gvs[] >>
  metis_tac[]
QED

Triviality ao_offset_invoke_origin:
  (algebraicOptDefs$ao_handle_offset_inst i).inst_opcode = INVOKE ==>
  algebraicOptDefs$ao_handle_offset_inst i = i
Proof
  rw[algebraicOptDefsTheory.ao_handle_offset_inst_def, AllCaseEqs()] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[]
QED

Triviality ao_post_cmp_invoke_origin:
  (algebraicOptDefs$ao_post_flip_cmp_inst i).inst_opcode = INVOKE ==>
  algebraicOptDefs$ao_post_flip_cmp_inst i = i
Proof
  simp[algebraicOptDefsTheory.ao_post_flip_cmp_inst_def] >>
  BasicProvers.EVERY_CASE_TAC >>
  gvs[passSharedDefsTheory.is_comparator_def,
      passSharedDefsTheory.flip_comparison_opcode_def]
QED

Triviality ao_cmp_apply_invoke_origin:
  EVERY (\(id,opc,w,op). passSharedDefs$is_comparator opc) flips /\
  MEM j (algebraicOptDefs$ao_cmp_flip_apply_inst flips removes inserts i) /\
  j.inst_opcode = INVOKE /\ j.inst_operands = Label name :: args ==>
  j = i
Proof
  simp[algebraicOptDefsTheory.ao_cmp_flip_apply_inst_def, AllCaseEqs()] >>
  rpt strip_tac >> BasicProvers.EVERY_CASE_TAC >> gvs[MEM] >>
  imp_res_tac alistTheory.ALOOKUP_MEM >>
  gvs[EVERY_MEM, pairTheory.FORALL_PROD, passSharedDefsTheory.is_comparator_def] >>
  res_tac >> gvs[]
QED

Triviality ao_cmp_flip_supply_invoke_origin:
  algebraicOptDefs$ao_cmp_flip_function_supply (dfg_build_function fn) s fn = (out,s') /\
  MEM j (fn_insts out) /\ j.inst_opcode = INVOKE /\ j.inst_operands = Label name :: args ==>
  MEM j (fn_insts fn)
Proof
  simp[algebraicOptDefsTheory.ao_cmp_flip_function_supply_def] >>
  pairarg_tac >> rpt strip_tac >> gvs[AllCaseEqs()] >>
  `EVERY (\(id,opc,w,op). passSharedDefs$is_comparator opc) flips` by
    (drule_at (Pat `algebraicOptDefs$ao_cmp_flip_scan _ _ = _`)
       algebraicOptWfProofsTheory.ao_cmp_flip_scan_provenance >>
     simp[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  gvs[algebraicOptDefsTheory.ao_cmp_flip_apply_fn_def,
      venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
      MEM_FLAT, PULL_EXISTS, MEM_MAP] >>
  drule_all ao_cmp_apply_invoke_origin >>
  metis_tac[EVERY_MEM, pairTheory.FORALL_PROD]
QED

Triviality ao_pre_flip_invoke_origin:
  (algebraicOptDefs$ao_pre_flip_inst i).inst_opcode = INVOKE ==>
  algebraicOptDefs$ao_pre_flip_inst i = i
Proof
  simp[algebraicOptDefsTheory.ao_pre_flip_inst_def] >>
  BasicProvers.EVERY_CASE_TAC >>
  gvs[passSharedDefsTheory.is_comparator_def,
      passSharedDefsTheory.flip_comparison_opcode_def]
QED

Triviality ao_simple_peepholes_invoke_origin:
  (MEM j (algebraicOptDefs$ao_opt_shift i) \/
   MEM j (algebraicOptDefs$ao_opt_signextend ra lbl idx i) \/
   MEM j (algebraicOptDefs$ao_opt_exp i) \/
   MEM j (algebraicOptDefs$ao_opt_addsub i) \/
   MEM j (algebraicOptDefs$ao_opt_and i) \/
   MEM j (algebraicOptDefs$ao_opt_muldiv i) \/
   MEM j (algebraicOptDefs$ao_opt_or dfg i)) /\
  j.inst_opcode = INVOKE ==> j = i
Proof
  pure_rewrite_tac[RIGHT_AND_OVER_OR, DISJ_IMP_THM] >> rpt conj_tac >>
  Cases_on `i.inst_operands` >>
  simp[algebraicOptDefsTheory.ao_opt_shift_def,
       algebraicOptDefsTheory.ao_opt_signextend_def,
       algebraicOptDefsTheory.ao_opt_exp_def,
       algebraicOptDefsTheory.ao_opt_addsub_def,
       algebraicOptDefsTheory.ao_opt_and_def,
       algebraicOptDefsTheory.ao_opt_muldiv_def,
       algebraicOptDefsTheory.ao_opt_or_def] >>
  Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[] >>
  Cases_on `h` >> Cases_on `h'` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >> strip_tac >> gvs[]
QED

Triviality ao_eq_invoke_origin:
  MEM j (algebraicOptDefs$ao_opt_eq dfg fr i) /\ j.inst_opcode = INVOKE ==> j = i
Proof
  Cases_on `i.inst_operands` >> simp[algebraicOptDefsTheory.ao_opt_eq_def] >>
  Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[] >>
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >> gvs[]
QED

Triviality ao_comparator_invoke_origin:
  MEM j (algebraicOptDefs$ao_opt_comparator dfg ra lbl idx fr i) /\
  j.inst_opcode = INVOKE ==> j = i
Proof
  Cases_on `i.inst_operands` >> simp[algebraicOptDefsTheory.ao_opt_comparator_def] >>
  Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[] >>
  Cases_on `h = h'`
  >- (simp[] >> rpt strip_tac >> gvs[]) >>
  simp[] >>
  Cases_on `algebraicOptDefs$ao_opt_cmp_range ra lbl idx i
    (i.inst_opcode = GT \/ i.inst_opcode = SGT)
    (i.inst_opcode = SGT \/ i.inst_opcode = SLT)`
  >- (simp[] >> pairarg_tac >> simp[] >>
      Cases_on `fr "not"` >> Cases_on `fr "xor"` >> Cases_on `fr "iz"` >>
      rpt (IF_CASES_TAC >> simp[algebraicOptDefsTheory.ao_cmp_prefer_iz_zero_def,
                               algebraicOptDefsTheory.ao_cmp_prefer_iz_max_def,
                               algebraicOptDefsTheory.ao_cmp_prefer_iz_general_def]) >>
      rpt strip_tac >> gvs[]) >>
  simp[] >> rpt strip_tac >> gvs[]
QED

Triviality ao_peephole_invoke_origin:
  MEM j (algebraicOptDefs$ao_peephole_inst dfg ra lbl idx fr i) /\
  j.inst_opcode = INVOKE ==> j = i
Proof
  simp[algebraicOptDefsTheory.ao_peephole_inst_def] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  metis_tac[ao_simple_peepholes_invoke_origin,
            ao_eq_invoke_origin, ao_comparator_invoke_origin]
QED

Triviality ao_post_flip_result_invoke:
  MEM j (algebraicOptDefs$ao_post_flip_result insts) /\
  j.inst_opcode = INVOKE ==> MEM j insts
Proof
  strip_tac >>
  drule algebraicOptShapeProofsTheory.ao_post_flip_result_mem >>
  strip_tac >> gvs[] >>
  gvs[algebraicOptDefsTheory.ao_post_flip_inst_def, AllCaseEqs()] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[]
QED

Triviality ao_producer_invoke_origin:
  algebraicOptDefs$ao_opt_producer dfg i = SOME outs /\
  MEM j outs /\ j.inst_opcode = INVOKE ==> j = i
Proof
  simp[algebraicOptDefsTheory.ao_opt_producer_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
QED

Triviality ao_transform_inst_invoke:
  MEM j (algebraicOptDefs$ao_transform_inst dfg ra lbl idx
           (algebraicOptDefs$ao_compute_iszero_targets insts) fr i) /\
  j.inst_opcode = INVOKE /\ j.inst_operands = Label name :: args ==>
  i.inst_opcode = INVOKE /\ ?original. i.inst_operands = Label name :: original
Proof
  simp[algebraicOptDefsTheory.ao_transform_inst_def] >>
  qabbrev_tac `resolved = algebraicOptDefs$ao_resolve_iszero_inst
    (algebraicOptDefs$ao_compute_iszero_targets insts) i` >>
  `resolved.inst_opcode = INVOKE /\ resolved.inst_operands = Label name :: args ==>
    i.inst_opcode = INVOKE /\ ?original. i.inst_operands = Label name :: original`
    by (gvs[Abbr `resolved`, algebraicOptDefsTheory.ao_resolve_iszero_inst_def] >>
        Cases_on `i.inst_operands` >> gvs[] >>
        metis_tac[ao_resolve_invoke_label]) >>
  IF_CASES_TAC >- (simp[] >> strip_tac >> gvs[]) >>
  simp[] >>
  IF_CASES_TAC >- (simp[] >> strip_tac >> gvs[]) >>
  simp[] >>
  Cases_on `algebraicOptDefs$ao_opt_producer dfg resolved` >>
  simp[] >> strip_tac >> drule_all ao_post_flip_result_invoke >> strip_tac
  >- (drule_all ao_peephole_invoke_origin >> strip_tac >>
      gvs[] >> drule ao_pre_flip_invoke_origin >> strip_tac >> gvs[]) >>
  drule_all ao_producer_invoke_origin >> strip_tac >> gvs[]
QED

Triviality ao_transform_insts_supply_invoke:
  !insts s idx out s' j name args.
    algebraicOptDefs$ao_transform_insts_supply dfg ra lbl
      (algebraicOptDefs$ao_compute_iszero_targets all_insts) s idx insts = (out,s') /\
    MEM j out /\ j.inst_opcode = INVOKE /\ j.inst_operands = Label name :: args ==>
    ?i original. MEM i insts /\ i.inst_opcode = INVOKE /\
      i.inst_operands = Label name :: original
Proof
  Induct >> simp[algebraicOptDefsTheory.ao_transform_insts_supply_def] >>
  rpt gen_tac >> Cases_on `algebraicOptDefs$ao_alloc_fresh s` >>
  simp[] >>
  rename1 `algebraicOptDefs$ao_alloc_fresh s = (fr,s1)` >>
  Cases_on `algebraicOptDefs$ao_transform_insts_supply dfg ra lbl
    (algebraicOptDefs$ao_compute_iszero_targets all_insts) s1 (SUC idx) insts` >>
  simp[] >> strip_tac >> gvs[] >>
  metis_tac[ao_transform_inst_invoke]
QED

Triviality ao_transform_blocks_supply_invoke:
  !bbs s out s' bb j name args.
    algebraicOptDefs$ao_transform_blocks_supply dfg ra
      (algebraicOptDefs$ao_compute_iszero_targets all_insts) s bbs = (out,s') /\
    MEM bb out /\ MEM j bb.bb_instructions /\ j.inst_opcode = INVOKE /\
    j.inst_operands = Label name :: args ==>
    ?src i original. MEM src bbs /\ MEM i src.bb_instructions /\
      i.inst_opcode = INVOKE /\ i.inst_operands = Label name :: original
Proof
  Induct >> simp[algebraicOptDefsTheory.ao_transform_blocks_supply_def,
                 algebraicOptDefsTheory.ao_transform_block_supply_def] >>
  rpt gen_tac >>
  Cases_on `algebraicOptDefs$ao_transform_insts_supply dfg ra h.bb_label
    (algebraicOptDefs$ao_compute_iszero_targets all_insts) s 0 h.bb_instructions` >>
  simp[] >>
  rename1 `algebraicOptDefs$ao_transform_insts_supply _ _ _ _ _ _ _ = (insts,s1)` >>
  Cases_on `algebraicOptDefs$ao_transform_blocks_supply dfg ra
    (algebraicOptDefs$ao_compute_iszero_targets all_insts) s1 bbs` >>
  simp[] >> strip_tac >> gvs[]
  >- (drule_all ao_transform_insts_supply_invoke >> metis_tac[]) >>
  metis_tac[]
QED

Triviality ao_transform_function_supply_invoke:
  algebraicOptDefs$ao_transform_function_supply s fn = (out,s') /\
  MEM j (fn_insts out) /\ j.inst_opcode = INVOKE /\ j.inst_operands = Label name :: args ==>
  ?i original. MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
    i.inst_operands = Label name :: original
Proof
  simp[algebraicOptDefsTheory.ao_transform_function_supply_def,
       algebraicOptDefsTheory.ao_compute_fn_iszero_targets_def] >>
  qmatch_goalsub_abbrev_tac `algebraicOptDefs$ao_transform_blocks_supply dfg ra targets s _` >>
  BasicProvers.TOP_CASE_TAC >> simp[] >> BasicProvers.TOP_CASE_TAC >>
  strip_tac >> gvs[Abbr `dfg`, Abbr `ra`, Abbr `targets`,
    algebraicOptDefsTheory.ao_post_flip_cmp_function_def,
    venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
    MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  imp_res_tac ao_post_cmp_invoke_origin >>
  gvs[] >>
  drule_all (SIMP_RULE (srw_ss())
    [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
     MEM_FLAT, MEM_MAP, PULL_EXISTS] ao_cmp_flip_supply_invoke_origin) >>
  strip_tac >> gvs[] >>
  drule_all ao_transform_blocks_supply_invoke >>
  simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >> gvs[MEM_MAP] >>
  metis_tac[ao_offset_invoke_origin]
QED

Triviality assign_elim_inst_invoke_origin:
  j = assignElimDefs$assign_elim_inst (passSharedDefs$phi_used_vars fn)
    (dfAnalyzeDefs$df_at NONE (assignElimDefs$copy_prop_analyze fn) lbl idx) i /\
  j.inst_opcode = INVOKE /\ j.inst_operands = Label name :: args ==>
  i.inst_opcode = INVOKE /\ ?original. i.inst_operands = Label name :: original
Proof
  strip_tac >>
  drule assignElimCorrectnessTheory.assign_elim_inst_label_operands >>
  simp[] >> Cases_on `i.inst_operands` >> gvs[venomStateTheory.get_label_def] >>
  Cases_on `h` >> gvs[venomStateTheory.get_label_def,
       assignElimDefsTheory.assign_elim_inst_def] >>
  Cases_on `i.inst_opcode = PHI` >> gvs[] >>
  Cases_on `passSharedDefs$is_forwardable_assign (passSharedDefs$phi_used_vars fn) i` >>
  gvs[passSharedDefsTheory.mk_nop_inst_def]
QED

Triviality cse_inst_origin:
  j = cseDefs$cse_inst cutoff bb_ids canon (dfg,av) i /\
  (j.inst_opcode = INVOKE \/ MEM (Label l) j.inst_operands) ==> j = i
Proof
  simp[cseDefsTheory.cse_inst_def, AllCaseEqs()] >>
  rpt strip_tac >> BasicProvers.EVERY_CASE_TAC >>
  gvs[passSharedDefsTheory.mk_assign_inst_def, passSharedDefsTheory.mk_nop_inst_def]
QED

Triviality cse_single_pass_origin:
  MEM j (fn_insts (cseDefs$cse_single_pass cutoff fn)) /\
  (j.inst_opcode = INVOKE \/ MEM (Label l) j.inst_operands) ==>
  MEM j (fn_insts fn)
Proof
  simp[cseDefsTheory.cse_single_pass_def, cseDefsTheory.cse_block_transform_def,
       passTransformTheory.function_map_transform_def,
       venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
       MEM_FLAT, PULL_EXISTS, MEM_MAP, indexedListsTheory.MEM_MAPi] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[cse_inst_origin, EL_MEM]
QED

Triviality cse_iterate_origin:
  !fn out. cseDefs$cse_iterate cutoff fn = SOME out ==>
    !j. MEM j (fn_insts out) /\
        (j.inst_opcode = INVOKE \/ MEM (Label l) j.inst_operands) ==>
        MEM j (fn_insts fn)
Proof
  simp[cseDefsTheory.cse_iterate_def] >>
  ho_match_mp_tac WhileTheory.OWHILE_IND >>
  rpt strip_tac >> gvs[] >>
  metis_tac[cse_single_pass_origin]
QED

Theorem cse_function_operand_origin:
  MEM j (fn_insts (cseDefs$cse_function cutoff fn)) /\
  (j.inst_opcode = INVOKE \/ MEM (Label l) j.inst_operands) ==>
  MEM j (fn_insts fn)
Proof
  Cases_on `cseDefs$cse_iterate cutoff fn` >>
  simp[cseDefsTheory.cse_function_def] >> rpt strip_tac >>
  imp_res_tac passSharedPropsTheory.clear_nops_fn_insts_subset >>
  metis_tac[cse_iterate_origin]
QED

Triviality cse_no_invoke_edges:
  introduces_no_invoke_edges fn (cseDefs$cse_function cutoff fn)
Proof
  rw[introduces_no_invoke_edges_def, fcgDefsTheory.fcg_scan_function_def,
     EVERY_MEM, invoke_target_member] >>
  drule (SIMP_RULE (srw_ss()) [AND_IMP_INTRO] cse_function_operand_origin) >>
  simp[] >> metis_tac[]
QED

Theorem execute_configured_fn_pass_introduces_no_invoke_edges:
  execute_configured_fn_pass rpolicy pass unit s fn = SOME out ==>
  introduces_no_invoke_edges fn out.fpo_function
Proof
  Cases_on `pass` >> TRY (rename1 `CFP_Simple tag` >> Cases_on `tag`) >>
  gvs[execute_configured_fn_pass_def, fn_pass_output_def, introduces_no_invoke_edges_def,
      AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  imp_res_tac concretize_function_fuel_invoke_targets >>
  imp_res_tac concretize_function_fuel_in_context_invoke_targets >>
  imp_res_tac cfg_norm_function_supply_invoke_labels_subset >>
  imp_res_tac dft_fn_invoke_subset >>
  imp_res_tac dret_desugar_function_invoke_targets >>
  imp_res_tac fmp_lower_function_with_restores_strip >>
  imp_res_tac fmp_lower_function_invoke_targets_subset >>
  imp_res_tac lower_dload_function_supply_invoke_targets >>
  imp_res_tac make_ssa_current_fn_invoke_targets_subset >>
  imp_res_tac simplify_cfg_fn_with_labels_invoke_subset >>
  imp_res_tac sue_expand_function_supply_structural >>
  gvs[dft_fn_invoke_subset, strip_dalloca_restores_scan,
      simplify_cfg_fn_with_labels_invoke_subset,
      simplify_cfg_invoke_subset_def,
      simplify_cfg_fn_invoke_labels_def,
      sue_fn_invoke_labels_eq_scan,
      listTheory.EVERY_MEM]
  >- (`simplify_cfg_invoke_subset
         (FST (simplify_cfg_fn_with_labels fn)) fn` by
        simp[simplify_cfg_fn_with_labels_invoke_subset] >>
      gvs[simplify_cfg_invoke_subset_def,
          simplify_cfg_fn_invoke_labels_def]) >>
  simp[fcgDefsTheory.fcg_scan_function_def, invoke_target_member,
       venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat] >>
  TRY (MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss())
    [introduces_no_invoke_edges_def, fcgDefsTheory.fcg_scan_function_def,
     EVERY_MEM, invoke_target_member, venomInstTheory.fn_insts_def,
     venomWfPropsTheory.fn_insts_blocks_flat] cse_no_invoke_edges))
  >~ [`affineFoldingDefs$af_transform_function _`]
  >- (simp[affineFoldingDefsTheory.af_transform_function_def,
           affineFoldingDefsTheory.af_transform_block_def, MEM_FLAT, PULL_EXISTS, MEM_MAP] >>
      rpt strip_tac >> gvs[MEM_MAP] >> metis_tac[af_transform_inst_invoke])
  >~ [`assertElimDefs$assert_elim_function _`]
  >- (simp[assertElimDefsTheory.assert_elim_function_def,
           passSharedDefsTheory.clear_nops_function_def,
           passSharedDefsTheory.clear_nops_block_def,
           passTransformTheory.analysis_function_transform_widen_def,
           passTransformTheory.analysis_block_transform_widen_def,
           passTransformTheory.function_map_transform_def,
           indexedListsTheory.MEM_MAPi, MEM_FLAT, PULL_EXISTS, MEM_MAP, MEM_FILTER] >>
      rpt strip_tac >> gvs[MEM_MAP, MEM_FILTER] >> metis_tac[assert_elim_inst_invoke, MEM_EL])
  >~ [`phiTransform$transform_function _`]
  >- (simp[phiTransformTheory.transform_function_def,
           phiTransformTheory.transform_block_def,
           phiTransformTheory.transform_insts_def, MEM_FLAT, PULL_EXISTS, MEM_MAP, MEM_FILTER] >>
      rpt strip_tac >> gvs[MEM_MAP, MEM_FILTER] >> metis_tac[phi_transform_inst_invoke])
  >~ [`literalsCodesizeDefs$lit_codesize_function _`]
  >- (simp[literalsCodesizeDefsTheory.lit_codesize_function_def,
           passTransformTheory.function_map_transform_def,
           passTransformTheory.block_map_transform_def, MEM_FLAT, PULL_EXISTS, MEM_MAP] >>
      rpt strip_tac >> gvs[MEM_MAP] >> metis_tac[lit_codesize_inst_invoke])
  >~ [`overflowElimDefs$overflow_elim_function _`]
  >- (simp[overflowElimDefsTheory.overflow_elim_function_def,
           overflowElimDefsTheory.overflow_elim_block_def,
           passSharedDefsTheory.clear_nops_function_def,
           passSharedDefsTheory.clear_nops_block_def,
           MEM_FLAT, PULL_EXISTS, MEM_MAP, MEM_FILTER] >>
      rpt strip_tac >> gvs[MEM_FILTER] >> metis_tac[overflow_elim_block_invoke])
  >~ [`removeUnusedDefs$remove_unused_function _`]
  >- (rw[] >>
      drule (SIMP_RULE (srw_ss())
        [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
        (SIMP_RULE (srw_ss()) [AND_IMP_INTRO] remove_unused_function_inst_origin)) >>
      simp[] >> metis_tac[])
  >~ [`fmpPruneDefs$fmp_prune_function _ = SOME _`]
  >- (rw[] >>
      drule (SIMP_RULE (srw_ss())
        [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
        (SIMP_RULE (srw_ss()) [AND_IMP_INTRO] fmp_prune_operand_origin)) >>
      disch_then drule >> simp[] >> metis_tac[])
  >~ [`branchOptDefs$branch_opt_function_supply _ _ _ = _`]
  >- (gvs[branchOptDefsTheory.branch_opt_function_supply_def,
           AllCaseEqs(), MEM_FLAT, PULL_EXISTS, MEM_MAP] >>
      rpt strip_tac >> drule_all branch_opt_blocks_supply_invoke >>
      metis_tac[])
  >~ [`sccpDefs$sccp_function _ = SOME _`]
  >- (gvs[sccpDefsTheory.sccp_function_def, AllCaseEqs(),
           passSharedDefsTheory.clear_nops_function_def,
           passSharedDefsTheory.clear_nops_block_def,
           passTransformTheory.analysis_function_transform_def,
           passTransformTheory.analysis_block_transform_def,
           passTransformTheory.function_map_transform_def,
           MEM_FLAT, PULL_EXISTS, MEM_MAP, MEM_FILTER, indexedListsTheory.MEM_MAPi] >>
      rpt strip_tac >> gvs[] >>
      drule_all sccp_inst_invoke >> strip_tac >>
      metis_tac[EL_MEM])
  >~ [`rtaDefs$rta_transform_function_supply _ _ = _`]
  >- (gvs[rtaDefsTheory.rta_transform_function_supply_def,
           AllCaseEqs(), MEM_FLAT, PULL_EXISTS, MEM_MAP] >>
      rpt strip_tac >> drule_all rta_transform_blocks_supply_invoke >>
      metis_tac[])
  >~ [`assertCombinerDefs$ac_transform_function _ _ = _`]
  >- (gvs[assertCombinerDefsTheory.ac_transform_function_def,
           AllCaseEqs(), MEM_FLAT, PULL_EXISTS, MEM_MAP] >>
      rpt strip_tac >> drule_all ac_transform_blocks_invoke >>
      metis_tac[])
  >~ [`memoryCopyElisionDefs$copy_elision_function _`]
  >- (simp[memoryCopyElisionDefsTheory.copy_elision_function_def,
           passSharedDefsTheory.clear_nops_function_def,
           passSharedDefsTheory.clear_nops_block_def,
           passTransformTheory.analysis_function_transform_def,
           passTransformTheory.function_map_transform_def,
           MEM_FLAT, PULL_EXISTS, MEM_MAP, MEM_FILTER] >>
      rpt strip_tac >> gvs[] >>
      drule (SIMP_RULE (srw_ss()) [AND_IMP_INTRO]
        load_store_elim_block_inst_origin) >>
      simp[] >>
      simp[passTransformTheory.analysis_block_transform_def,
           MEM_FLAT, PULL_EXISTS, MEM_MAP, indexedListsTheory.MEM_MAPi] >>
      rpt strip_tac >> gvs[] >>
      drule copy_elision_inst_invoke >>
      metis_tac[EL_MEM])
  >~ [`algebraicOptDefs$ao_transform_function_supply _ _ = _`]
  >- (rw[] >>
      imp_res_tac (SIMP_RULE (srw_ss())
        [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
        ao_transform_function_supply_invoke) >>
      metis_tac[])
  >~ [`assignElimDefs$assign_elim_function _`]
  >- (simp[assignElimDefsTheory.assign_elim_function_def,
           passSharedDefsTheory.clear_nops_function_def,
           passSharedDefsTheory.clear_nops_block_def,
           passTransformTheory.analysis_function_transform_def,
           passTransformTheory.analysis_block_transform_def,
           passTransformTheory.function_map_transform_def,
           MEM_FLAT, PULL_EXISTS, MEM_MAP, MEM_FILTER, indexedListsTheory.MEM_MAPi] >>
      rpt strip_tac >> gvs[] >>
      metis_tac[assign_elim_inst_invoke_origin, EL_MEM])
  >~ [`mmTransformSupply$transform_function_supply _ _ = _`]
  >- (rw[] >>
      imp_res_tac (SIMP_RULE (srw_ss())
        [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
        mm_transform_function_supply_origin) >>
      metis_tac[])
QED

Theorem execute_configured_fn_pass_o1_suffix_no_raw_fmp_ops:
  MEM tag [VP_MakeSSA; VP_SimplifyCFG; VP_SingleUseExpansion;
           VP_DFT; VP_CFGNormalization] /\
  no_raw_fmp_ops fn /\
  execute_configured_fn_pass rpolicy (CFP_Simple tag) unit s fn = SOME out ==>
  no_raw_fmp_ops out.fpo_function
Proof
  Cases_on `tag` >>
  gvs[AllCaseEqs()] >> strip_tac >> gvs[]
  >- (drule_all cfg_norm_function_supply_no_raw_fmp_ops >> simp[])
  >- simp[dft_fn_no_raw_fmp_ops]
  >- metis_tac[make_ssa_current_fn_no_raw_fmp_ops, pairTheory.FST]
  >- metis_tac[simplify_cfg_fn_with_labels_no_raw_fmp_ops, pairTheory.FST]
  >- metis_tac[sue_expand_function_supply_no_raw_fmp_ops, pairTheory.FST]
QED
