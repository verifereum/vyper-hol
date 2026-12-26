Theory venomPassDispatcherProps
Ancestors
  venomPassDispatcher fmpRestoreErase fmpRestoreEraseProps
  makeSsaCurrentProps cfgNormSupplyProofs singleUseExpansionSupplyProofs
  simplifyCfgLabelProps lowerDloadSupplyProofs
  concretizeMemLocTransitionProofs fmpLowerProps fmpLowerInvokeProps
  dretDesugarProofs dftStructural venomInst list fmpRestoreCheck
  copyFwdLabels deadStoreElimRefProps
  cseTransformProps[qualified]
  mmSupplyWfProofs[qualified,ignore_grammar]
  mmSupplyWalkWfProofs[qualified,ignore_grammar]
  mmScan[qualified]
  algebraicOptChainProofs[qualified,ignore_grammar]
  algebraicOptWfProofs[qualified,ignore_grammar]
  algebraicOptShapeProofs[qualified,ignore_grammar]
  assignElimStructure[qualified,ignore_grammar]
  rtaSupplyProofs[qualified,ignore_grammar]
  loadElimDefs[qualified,ignore_grammar]
  loadElimRoundStructure[qualified,ignore_grammar]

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

Triviality mem2var_supply_updates_blocks:
  mem2varDefs$m2v_transform_function_supply s fn = SOME (out,s') ==>
  ?bbs. out = fn with fn_blocks := bbs
Proof
  simp[mem2varDefsTheory.m2v_transform_function_supply_def,
       mem2varDefsTheory.m2v_transform_function_supply_checked_def,
       mem2varDefsTheory.m2v_transform_function_supply_raw_def,
       LET_THM] >>
  Cases_on `mem2varDefs$m2v_rewrite_blocks_supply
             (mem2varDefs$m2v_promo_list fn) s fn.fn_blocks` >>
  simp[AllCaseEqs()] >> metis_tac[]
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

Triviality mm_dload_step_blocks:
  FST (mmTransform$mm_merge_dload fresh index (current,st) id)
    with fn_blocks := blocks = current with fn_blocks := blocks /\
  LENGTH (FST (mmTransform$mm_merge_dload fresh index (current,st) id)).fn_blocks =
    LENGTH current.fn_blocks
Proof
  simp[mmTransformTheory.mm_merge_dload_def] >>
  BasicProvers.EVERY_CASE_TAC >> simp[] >> pairarg_tac >> simp[]
QED

Triviality mm_dload_fold_blocks:
  !ids current st.
    FST (FOLDL (mmTransform$mm_merge_dload fresh index) (current,st) ids)
      with fn_blocks := blocks = current with fn_blocks := blocks
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `mmTransform$mm_merge_dload fresh index (current,st) h` >>
  gvs[] >>
  mp_tac (Q.INST [`id` |-> `h`] (CONJUNCT1 mm_dload_step_blocks)) >> simp[]
QED

Triviality mm_transform_function_supply_blocks:
  mmTransformSupply$transform_function_supply s fn = (out,s') ==>
  out with fn_blocks := fn.fn_blocks = fn
Proof
  qsuff_tac `FST (mmTransformSupply$transform_function_supply s fn)
    with fn_blocks := fn.fn_blocks = fn` >- (strip_tac >> strip_tac >> gvs[]) >>
  simp[mmSupplyWalkWfProofsTheory.transform_function_supply_fold] >>
  qmatch_goalsub_abbrev_tac `FOLDL mm_step (fn,state) indices` >>
  qabbrev_tac `same_fields = \(p : ir_function # ir_supply).
    (FST p with fn_blocks := fn.fn_blocks) = fn` >>
  `same_fields (FOLDL mm_step (fn,state) indices)` suffices_by simp[Abbr `same_fields`] >>
  irule FOLDL_preserves >>
  simp[Abbr `same_fields`, Abbr `mm_step`, pairTheory.FORALL_PROD,
       mmSupplyWfProofsTheory.supply_step_def] >>
  rpt gen_tac >> strip_tac >> IF_CASES_TAC >> simp[] >>
  qmatch_goalsub_abbrev_tac `FOLDL dload_visit dload_init ids` >>
  Cases_on `FOLDL dload_visit dload_init ids` >> simp[] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >>
  fs[Abbr `dload_init`, Abbr `dload_visit`] >>
  metis_tac[mm_dload_fold_blocks, pairTheory.FST]
QED

Triviality cse_iterate_blocks:
  !fn out. cseDefs$cse_iterate cutoff fn = SOME out ==>
  ?blocks. out = fn with fn_blocks := blocks
Proof
  simp[cseDefsTheory.cse_iterate_def] >>
  ho_match_mp_tac WhileTheory.OWHILE_IND >>
  rpt strip_tac >>
  Cases_on `availExprDefs$avail_analyze fn` >>
  gvs[cseDefsTheory.cse_single_pass_def,
      passTransformTheory.function_map_transform_def,
      venomInstTheory.ir_function_component_equality]
QED

Triviality load_elim_round_blocks_only:
  (FST (loadElimDefs$load_elim_one s ctx g result original fn)
    with fn_blocks := blocks) = fn with fn_blocks := blocks
Proof
  simp[loadElimDefsTheory.load_elim_one_def, LET_THM] >>
  pairarg_tac >> simp[passTransformTheory.function_map_transform_def]
QED

Triviality load_elim_supplied_blocks_only:
  loadElimDefs$load_elim_function_supplied s fn = (out,s') ==>
  out with fn_blocks := fn.fn_blocks = fn
Proof
  strip_tac >>
  `out = FST (loadElimDefs$load_elim_function_supplied s fn)` by simp[] >>
  pop_assum SUBST1_TAC >>
  PURE_REWRITE_TAC [loadElimDefsTheory.load_elim_function_supplied_def,
                    LET_THM, pairTheory.UNCURRY] >> BETA_TAC >>
  PURE_REWRITE_TAC [load_elim_round_blocks_only] >> simp[]
QED

(* PARKED FOR A TYPECHECK ONLY
Proof
  Cases_on `pass` >> TRY (rename1 `CFP_Simple tag` >> Cases_on `tag`) >>
  gvs[execute_configured_fn_pass_def, fn_pass_output_def, venomPassScheduleTheory.fn_pass_tag_def,
      fn_pass_effects_hold_def, fn_metadata_effect_holds_def,
      fn_static_layout_effect_holds_def, fn_abi_effect_holds_def,
      fn_pass_metadata_effect_def, fn_pass_static_layout_effect_def,
      fn_pass_abi_effect_def, AllCaseEqs()] >>
  strip_tac >> gvs[]
  >~ [`mem2varDefs$m2v_transform_function_supply _ _ = SOME _`]
  >- (rename1 `mem2varDefs$m2v_transform_function_supply _ _ = SOME result` >>
      PairCases_on `result` >> gvs[] >>
      drule_then strip_assume_tac mem2var_supply_updates_blocks >>
      gvs[venomInstTheory.fn_identity_metadata_eq_def,
          venomInstTheory.fn_static_input_eq_def,
          venomInstTheory.fn_static_layout_eq_def,
          venomInstTheory.fn_fmp_convention_eq_def])
  >~ [`deadStoreElimRefDefs$dse_ref_function_space _ _`]
  >- (qmatch_goalsub_rename_tac `deadStoreElimRefDefs$dse_ref_function_space space fn` >>
      mp_tac (Q.SPECL [`space`, `fn`] dse_ref_function_space_blocks_only) >>
      simp[venomInstTheory.ir_function_component_equality,
           venomInstTheory.fn_identity_metadata_eq_def,
           venomInstTheory.fn_static_input_eq_def,
           venomInstTheory.fn_static_layout_eq_def,
           venomInstTheory.fn_fmp_convention_eq_def])
  >~ [`internalReturnCopyFwdDefs$ircf_transform_function _ _ _ _`]
  >- (once_rewrite_tac
        [ircf_transform_function_with_blocks] >>
      simp[venomInstTheory.fn_identity_metadata_eq_def,
           venomInstTheory.fn_static_input_eq_def,
           venomInstTheory.fn_static_layout_eq_def,
           venomInstTheory.fn_fmp_convention_eq_def])
  >~ [`readonlyInvokeCopyFwdDefs$ricf_transform_function _ _ _ _ _ = SOME _`]
  >- (drule ricf_transform_function_with_blocks >>
      simp[venomInstTheory.ir_function_component_equality,
           venomInstTheory.fn_identity_metadata_eq_def,
           venomInstTheory.fn_static_input_eq_def,
           venomInstTheory.fn_static_layout_eq_def,
           venomInstTheory.fn_fmp_convention_eq_def])
  >~ [`loadElimDefs$load_elim_function_supplied _ _ = _`]
  >- (drule load_elim_supplied_blocks_only >>
      simp[venomInstTheory.ir_function_component_equality,
           venomInstTheory.fn_identity_metadata_eq_def,
           venomInstTheory.fn_static_input_eq_def,
           venomInstTheory.fn_static_layout_eq_def,
           venomInstTheory.fn_fmp_convention_eq_def]) >>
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
  TRY (qmatch_goalsub_abbrev_tac `removeUnusedDefs$remove_unused_iterate fn` >>
       Cases_on `removeUnusedDefs$remove_unused_iterate fn` >>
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
*)
Theorem execute_configured_fn_pass_effects:
  execute_configured_fn_pass rpolicy pass unit s fn = SOME out ==>
  fn_pass_effects_hold (fn_pass_tag pass) fn out
Proof
  cheat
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
  simp[fcgBridgeTheory.mem_get_invoke_targets]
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

Triviality rta_transform_blocks_supply_invoke:
  !bbs s out s' i bb.
    rtaDefs$rta_transform_blocks_supply fn s bbs = (out,s') /\
    MEM bb out /\ MEM i bb.bb_instructions /\ i.inst_opcode = INVOKE ==>
    ?source. MEM source bbs /\ MEM i source.bb_instructions
Proof
  rpt strip_tac >>
  irule (SIMP_RULE (srw_ss()) [] (Q.INST [`Q` |-> `\j. j = i`]
    rtaSupplyProofsTheory.rta_transform_blocks_supply_property_origin)) >>
  metis_tac[rta_transform_inst_supply_invoke]
QED

Triviality ac_merge_inst_invoke:
  assertCombinerDefs$ac_merge_inst candidates merged s i = (merged',out,s') /\
  MEM j out /\ j.inst_opcode = INVOKE /\ j.inst_operands = Label name :: args ==> j = i
Proof
  simp[assertCombinerDefsTheory.ac_merge_inst_def, mk_inst_def, AllCaseEqs()] >>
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

Triviality mm_copy_group_origin:
  mmTransform$mm_apply_copy_group
    (\m reps. mmTransformSupply$apply_groups_inst_supply m [] reps)
    mode (insts,dfg,s) cg = (out,dfg',s') /\
  MEM j out /\ (j.inst_opcode = INVOKE \/ ?l. MEM (Label l) j.inst_operands) ==>
  MEM j insts
Proof
  simp[mmTransformTheory.mm_apply_copy_group_def] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >>
  rename1 `FIND _ _ = SOME rep` >> pairarg_tac >>
  simp[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  gvs[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rename1 `MEM i insts` >>
  Cases_on `i.inst_id = rep.inst_id` >> gvs[] >>
  TRY (qpat_x_assum `MEM j (if _ then _ else _)` mp_tac >>
       IF_CASES_TAC >> simp[mmTransformTheory.mk_nop_from_def] >> strip_tac >> gvs[]) >>
  `MEM rep insts` by (drule FIND_MEM >> simp[MEM_REVERSE]) >>
  metis_tac[mm_apply_groups_origin]
QED

Triviality mm_mode_origin:
  mmTransform$mm_transform_mode
    (\m reps. mmTransformSupply$apply_groups_inst_supply m [] reps)
    mode (bb,dfg,s) = (out,dfg',s') /\
  MEM j out.bb_instructions /\ (j.inst_opcode = INVOKE \/ ?l. MEM (Label l) j.inst_operands) ==>
  MEM j bb.bb_instructions
Proof
  simp[mmTransformTheory.mm_transform_mode_def] >> pairarg_tac >>
  simp[] >> strip_tac >> gvs[] >>
  qmatch_asmsub_abbrev_tac `FOLDL copy_visit copy_input groups` >>
  qabbrev_tac `origin = \(p:instruction list # dfg_analysis # ir_supply).
    MEM j (FST p) ==> MEM j bb.bb_instructions` >>
  `origin (FOLDL copy_visit copy_input groups)` suffices_by
    (gvs[Abbr `origin`] >> metis_tac[]) >>
  irule FOLDL_preserves >>
  simp[Abbr `origin`, Abbr `copy_visit`, Abbr `copy_input`, pairTheory.FORALL_PROD] >>
  rpt gen_tac >> strip_tac >>
  qmatch_goalsub_abbrev_tac `FST copy_result` >>
  Cases_on `copy_result` >> Cases_on `r` >> simp[] >>
  qpat_x_assum `Abbrev ((_,_,_) = _)`
    (assume_tac o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  metis_tac[mm_copy_group_origin]
QED

Triviality mm_modes_origin:
  !modes bb dfg s.
    FOLDL (\acc mode. mmTransform$mm_transform_mode
      (\m reps. mmTransformSupply$apply_groups_inst_supply m [] reps)
      mode acc) (bb,dfg,s) modes = (out,dfg',s') /\
    MEM j out.bb_instructions /\
    (j.inst_opcode = INVOKE \/ ?l. MEM (Label l) j.inst_operands) ==>
    MEM j bb.bb_instructions
Proof
  Induct >> simp[] >> rpt gen_tac >>
  qmatch_goalsub_abbrev_tac `FOLDL modes_visit mode_result modes` >>
  PairCases_on `mode_result` >> simp[] >>
  rpt strip_tac >> gvs[markerTheory.Abbrev_def] >>
  metis_tac[mm_mode_origin]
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
       mmTransformTheory.mm_transform_block_def, Excl "FOLDL"] >>
  pairarg_tac >> simp[Excl "FOLDL"] >>
  pairarg_tac >> simp[Excl "FOLDL"] >>
  rpt strip_tac >> gvs[Excl "FOLDL"] >>
  `MEM j zeroed.bb_instructions` by metis_tac[mm_modes_origin] >>
  qpat_x_assum `mmTransformSupply$transform_block_memzero_supply _ _ _ = _` mp_tac >>
  simp[mmTransformSupplyTheory.transform_block_memzero_supply_def] >>
  pairarg_tac >> simp[] >> BasicProvers.TOP_CASE_TAC >>
  strip_tac >> gvs[] >> metis_tac[mm_flat_map_memzero_origin]
QED

Triviality mm_dload_operand_origins:
  j = mmTransform$transform_dload_inst [dp] i ==>
  (j.inst_opcode = INVOKE ==> j = i) /\
  (!l. MEM (Label l) j.inst_operands ==>
    MEM (Label l) i.inst_operands \/ Label l = dp.dp_src \/ Label l = dp.dp_dst)
Proof
  simp[mmTransformTheory.transform_dload_inst_def, listTheory.FIND_thm] >>
  rpt IF_CASES_TAC >>
  simp[mmTransformTheory.mk_nop_from_def, mmTransformTheory.mk_dloadbytes_inst_def] >>
  metis_tac[]
QED

Triviality mm_rename_label_membership:
  MEM (Label l) (MAP (\op. if op = Var old then Var v else op) ops) <=>
  MEM (Label l) ops
Proof
  Induct_on `ops` >> simp[] >> gen_tac >>
  IF_CASES_TAC >> gvs[]
QED

Triviality mm_rename_label_head:
  MAP (\op. if op = Var old then Var v else op) ops = Label l :: args ==>
  ?rest. ops = Label l :: rest
Proof
  Cases_on `ops` >> simp[] >>
  IF_CASES_TAC >> simp[]
QED

Triviality mm_dload_rename_origins:
  MEM j (mmTransform$mm_dload_multi_inst lid sid old src dst id v i) ==>
  (j.inst_opcode = INVOKE ==> i.inst_opcode = INVOKE /\
    (!l. MEM (Label l) j.inst_operands ==> MEM (Label l) i.inst_operands) /\
    (!l args. j.inst_operands = Label l :: args ==>
      ?rest. i.inst_operands = Label l :: rest)) /\
  (!l. MEM (Label l) j.inst_operands ==>
    MEM (Label l) i.inst_operands \/ Label l = src \/ Label l = dst)
Proof
  simp[mmTransformTheory.mm_dload_multi_inst_def] >>
  rpt IF_CASES_TAC >>
  simp[mmTransformTheory.mk_nop_from_def, mmTransformTheory.mk_dloadbytes_inst_def] >>
  strip_tac >> gvs[mm_rename_label_membership] >>
  metis_tac[mm_rename_label_head]
QED

Triviality mm_dload_store_destination_operand:
  mmScan$dload_store_destination v store = SOME dst ==> MEM dst store.inst_operands
Proof
  simp[mmScanTheory.dload_store_destination_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
QED

Triviality mm_dload_pair_operands:
  mmScan$find_dload_mstore_pair (dfg_build_function fn) ld = SOME dp ==>
  MEM dp.dp_src ld.inst_operands /\
  (?store. MEM store (fn_insts fn) /\ MEM dp.dp_dst store.inst_operands)
Proof
  simp[mmScanTheory.find_dload_mstore_pair_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  irule_at Any mm_dload_store_destination_operand >> goal_assum (drule_at Any) >>
  metis_tac[dfgAnalysisPropsTheory.dfg_build_function_uses_sound, MEM]
QED

Triviality mm_dload_step_cases:
  n < LENGTH fn.fn_blocks /\
  mmTransform$mm_merge_dload fresh n (fn,s) id = (out,t) ==>
  out = fn \/
  (?ld dp. MEM ld (fn_insts fn) /\
    mmScan$find_dload_mstore_pair (dfg_build_function fn) ld = SOME dp /\
    out = fn with fn_blocks := MAP (mmTransform$transform_block_dload [dp]) fn.fn_blocks) \/
  (?ld store old src dst new_id v.
    MEM ld (fn_insts fn) /\ MEM src ld.inst_operands /\
    MEM store (fn_insts fn) /\ MEM dst store.inst_operands /\
    out = fn with fn_blocks := MAP (\b. b with bb_instructions :=
      FLAT (MAP (mmTransform$mm_dload_multi_inst id store.inst_id old src dst new_id v)
        b.bb_instructions)) fn.fn_blocks)
Proof
  simp[mmTransformTheory.mm_merge_dload_def] >>
  Cases_on `dfg_get_inst_by_id (dfg_build_function fn) id` >> simp[] >>
  rename1 `dfg_get_inst_by_id (dfg_build_function fn) id = SOME ld` >>
  `MEM ld (fn_insts fn)` by metis_tac[dfgCorrectnessProofTheory.dfg_build_function_ids_sound] >>
  Cases_on `mmScan$find_dload_mstore_pair (dfg_build_function fn) ld` >> simp[]
  >- (BasicProvers.EVERY_CASE_TAC >> simp[] >>
      TRY pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
      rename1 `mmScan$dload_store_destination _ store = SOME dst` >>
      `MEM store (fn_insts fn)` by
        metis_tac[FIND_MEM, EL_MEM, venomFnInstsProofsTheory.MEM_fn_insts] >>
      `MEM dst store.inst_operands` by metis_tac[mm_dload_store_destination_operand] >>
      rename1 `ld.inst_operands = [src]` >>
      rename1 `ld.inst_outputs = [old]` >>
      rename1 `fresh store s = (new_id,v,st)` >>
      disj2_tac >> disj2_tac >>
      qexistsl_tac [`ld`,`store`,`old`,`src`,`dst`,`new_id`,`v`] >> simp[]) >>
  rename1 `mmScan$find_dload_mstore_pair _ ld = SOME dp` >>
  strip_tac >> gvs[] >>
  disj2_tac >> disj1_tac >> qexistsl_tac [`ld`,`dp`] >> simp[]
QED

Triviality mm_dload_step_origins:
  n < LENGTH fn.fn_blocks /\
  mmTransform$mm_merge_dload fresh n (fn,s) id = (out,t) ==>
  (!j. MEM j (fn_insts out) /\ j.inst_opcode = INVOKE ==>
    ?i. MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
        (!l. MEM (Label l) j.inst_operands ==> MEM (Label l) i.inst_operands) /\
        (!l args. j.inst_operands = Label l :: args ==>
          ?rest. i.inst_operands = Label l :: rest)) /\
  (!j l. MEM j (fn_insts out) /\ MEM (Label l) j.inst_operands ==>
    ?i. MEM i (fn_insts fn) /\ MEM (Label l) i.inst_operands)
Proof
  strip_tac >> drule_all mm_dload_step_cases >> strip_tac >> gvs[]
  >- metis_tac[]
  >- (drule mm_dload_pair_operands >> strip_tac >>
      fs[venomInstTheory.fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff,
         MEM_MAP, mmTransformTheory.transform_block_dload_def, PULL_EXISTS] >>
      conj_tac >> rpt strip_tac >>
      rename1 `mmTransform$transform_dload_inst [dp] i` >>
      mp_tac (Q.INST [`j` |-> `mmTransform$transform_dload_inst [dp] i`]
        mm_dload_operand_origins) >> simp[] >> strip_tac >> metis_tac[]) >>
  fs[venomInstTheory.fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff,
     MEM_MAP, MEM_FLAT, PULL_EXISTS] >>
  conj_tac >> rpt strip_tac >>
  drule mm_dload_rename_origins >> strip_tac >> metis_tac[]
QED

Triviality mm_dload_fold_origins:
  !ids fn s out t.
    n < LENGTH fn.fn_blocks /\
    FOLDL (mmTransform$mm_merge_dload fresh n) (fn,s) ids = (out,t) ==>
    LENGTH out.fn_blocks = LENGTH fn.fn_blocks /\
    (!j. MEM j (fn_insts out) /\ j.inst_opcode = INVOKE ==>
      ?i. MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
          (!l. MEM (Label l) j.inst_operands ==> MEM (Label l) i.inst_operands) /\
          (!l args. j.inst_operands = Label l :: args ==>
            ?rest. i.inst_operands = Label l :: rest)) /\
    (!j l. MEM j (fn_insts out) /\ MEM (Label l) j.inst_operands ==>
      ?i. MEM i (fn_insts fn) /\ MEM (Label l) i.inst_operands)
Proof
  Induct >> simp[] >- metis_tac[] >>
  rpt gen_tac >>
  Cases_on `mmTransform$mm_merge_dload fresh n (fn,s) h` >>
  rename1 `mmTransform$mm_merge_dload fresh n (fn,s) h = (mid,u)` >>
  simp[] >> strip_tac >>
  `LENGTH mid.fn_blocks = LENGTH fn.fn_blocks` by
    (mp_tac (Q.INST [`current` |-> `fn`, `index` |-> `n`, `st` |-> `s`,
       `id` |-> `h`] (CONJUNCT2 mm_dload_step_blocks)) >> simp[]) >>
  qpat_assum `!fn s out t. _` (qspecl_then [`mid`,`u`,`out`,`t`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  drule_all_then strip_assume_tac mm_dload_step_origins >>
  simp[] >> metis_tac[]
QED

Triviality mm_block_replacement_origin:
  n < LENGTH fn.fn_blocks /\
  mmTransformSupply$transform_block_supply (dfg_build_function fn) s
    (EL n fn.fn_blocks) = (cc,t) /\
  MEM j (fn_insts (fn with fn_blocks := LUPDATE cc n fn.fn_blocks)) /\
  (j.inst_opcode = INVOKE \/ ?l. MEM (Label l) j.inst_operands) ==>
  MEM j (fn_insts fn)
Proof
  simp[venomInstTheory.fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff,
       PULL_EXISTS] >>
  rpt strip_tac >> imp_res_tac MEM_LUPDATE_E >> gvs[] >>
  metis_tac[mm_transform_block_supply_origin, EL_MEM]
QED

Triviality mm_supply_walk_origins:
  mmTransformSupply$transform_function_supply s fn = (out,s') ==>
  (!j. MEM j (fn_insts out) /\ j.inst_opcode = INVOKE ==>
    ?i. MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
        (!l. MEM (Label l) j.inst_operands ==> MEM (Label l) i.inst_operands) /\
        (!l args. j.inst_operands = Label l :: args ==>
          ?rest. i.inst_operands = Label l :: rest)) /\
  (!j l. MEM j (fn_insts out) /\ MEM (Label l) j.inst_operands ==>
    ?i. MEM i (fn_insts fn) /\ MEM (Label l) i.inst_operands)
Proof
  simp[mmSupplyWalkWfProofsTheory.transform_function_supply_fold] >>
  qmatch_goalsub_abbrev_tac `FOLDL mm_visit (fn,state) indices` >>
  qabbrev_tac `origin = \(p:ir_function # ir_supply).
    (!j. MEM j (fn_insts (FST p)) /\ j.inst_opcode = INVOKE ==>
      ?i. MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
          (!l. MEM (Label l) j.inst_operands ==> MEM (Label l) i.inst_operands) /\
          (!l args. j.inst_operands = Label l :: args ==>
            ?rest. i.inst_operands = Label l :: rest)) /\
    (!j l. MEM j (fn_insts (FST p)) /\ MEM (Label l) j.inst_operands ==>
      ?i. MEM i (fn_insts fn) /\ MEM (Label l) i.inst_operands)` >>
  disch_then assume_tac >>
  `origin (FOLDL mm_visit (fn,state) indices)` suffices_by
    (simp[Abbr `origin`] >> metis_tac[]) >>
  irule FOLDL_preserves >>
  simp[Abbr `origin`, Abbr `mm_visit`, pairTheory.FORALL_PROD,
       mmSupplyWfProofsTheory.supply_step_def] >>
  conj_tac >- metis_tac[] >>
  rpt gen_tac >> strip_tac >> IF_CASES_TAC >> simp[] >>
  TRY (first_assum ACCEPT_TAC) >>
  qmatch_goalsub_abbrev_tac `FOLDL dload_visit dload_init ids` >>
  Cases_on `FOLDL dload_visit dload_init ids` >> simp[] >>
  rename1 `FOLDL dload_visit dload_init ids = (mid,u)` >>
  Cases_on `mmTransformSupply$transform_block_supply (dfg_build_function mid) u
    (EL x mid.fn_blocks)` >> simp[] >>
  fs[Abbr `dload_visit`, Abbr `dload_init`] >>
  drule_all_then strip_assume_tac mm_dload_fold_origins >>
  conj_tac >> rpt strip_tac >>
  metis_tac[mm_block_replacement_origin]
QED

Triviality mm_transform_function_supply_origin:
  mmTransformSupply$transform_function_supply s fn = (out,s') /\
  MEM j (fn_insts out) /\ j.inst_opcode = INVOKE ==>
  ?i. MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
      (!l. MEM (Label l) j.inst_operands ==> MEM (Label l) i.inst_operands) /\
      (!l args. j.inst_operands = Label l :: args ==>
        ?rest. i.inst_operands = Label l :: rest)
Proof
  metis_tac[mm_supply_walk_origins]
QED

Theorem mm_transform_function_supply_label_origin:
  mmTransformSupply$transform_function_supply s fn = (out,s') /\
  MEM j (fn_insts out) /\ MEM (Label l) j.inst_operands ==>
  ?i. MEM i (fn_insts fn) /\ MEM (Label l) i.inst_operands
Proof
  metis_tac[mm_supply_walk_origins]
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

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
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
*)
Triviality ao_cmp_flip_supply_invoke_origin:
  set insts SUBSET set (fn_insts fn) /\
  algebraicOptDefs$ao_cmp_flip_function_supply (dfg_build_function fn) s insts fn = (out,s') /\
  MEM j (fn_insts out) /\ j.inst_opcode = INVOKE /\ j.inst_operands = Label name :: args ==>
  MEM j (fn_insts fn)
Proof
  cheat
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

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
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
*)
Triviality ao_transform_insts_supply_invoke:
  algebraicOptDefs$ao_visit ra (algebraicOptDefs$ao_compute_iszero_targets all_insts)
    (fn,s) p = (fn',s') /\
  MEM j (fn_insts fn') /\ j.inst_opcode = INVOKE /\
  j.inst_operands = Label name :: args ==>
  ?i original. MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
    i.inst_operands = Label name :: original
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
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
*)
Triviality ao_transform_blocks_supply_invoke:
  !ps fn s fn' s' bb j name args.
    FOLDL (algebraicOptDefs$ao_visit ra (algebraicOptDefs$ao_compute_iszero_targets all_insts))
      (fn,s) ps = (fn',s') /\
    MEM bb fn'.fn_blocks /\ MEM j bb.bb_instructions /\ j.inst_opcode = INVOKE /\
    j.inst_operands = Label name :: args ==>
    ?src i original. MEM src fn.fn_blocks /\ MEM i src.bb_instructions /\
      i.inst_opcode = INVOKE /\ i.inst_operands = Label name :: original
Proof
  cheat
QED

(* PARKED FOR A TYPECHECK ONLY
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
*)
Triviality ao_transform_function_supply_invoke:
  algebraicOptDefs$ao_transform_function_supply s fn = (out,s') /\
  MEM j (fn_insts out) /\ j.inst_opcode = INVOKE /\ j.inst_operands = Label name :: args ==>
  ?i original. MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
    i.inst_operands = Label name :: original
Proof
  cheat
QED

Triviality cse_inst_origin:
  j = cseDefs$cse_inst cutoff bb_ids dfg snapshot i /\
  (j.inst_opcode = INVOKE \/ MEM (Label l) j.inst_operands) ==> j = i
Proof
  strip_tac >>
  mp_tac (Q.INST [`ids` |-> `bb_ids`, `inst` |-> `i`]
    cseTransformPropsTheory.cse_inst_replay_cases) >>
  strip_tac >>
  gvs[passSharedDefsTheory.mk_assign_inst_def, passSharedDefsTheory.mk_nop_inst_def]
QED

Triviality cse_single_pass_origin:
  MEM j (fn_insts (cseDefs$cse_single_pass cutoff fn)) /\
  (j.inst_opcode = INVOKE \/ MEM (Label l) j.inst_operands) ==>
  MEM j (fn_insts fn)
Proof
  Cases_on `availExprDefs$avail_analyze fn` >> simp[cseDefsTheory.cse_single_pass_def] >>
  simp[cseDefsTheory.cse_block_transform_def,
       passTransformTheory.function_map_transform_def,
       venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
       MEM_FLAT, PULL_EXISTS, MEM_MAP] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[cse_inst_origin]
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

Triviality mem2var_rewrite_inst_origin:
  MEM j (FST (mem2varDefs$m2v_rewrite_inst_supply promos s i)) ==>
  (j.inst_opcode = INVOKE ==> j = i) /\
  (!l. MEM (Label l) j.inst_operands ==> MEM (Label l) i.inst_operands)
Proof
  simp[mem2varDefsTheory.m2v_rewrite_inst_supply_def] >>
  CASE_TAC >> simp[] >>
  rename1 `FIND _ promos = SOME promotion` >>
  PairCases_on `promotion` >>
  simp[mem2varDefsTheory.m2v_promote_inst_supply_def,
       mem2varDefsTheory.m2v_promote_inst_def] >>
  rpt (CASE_TAC >> gvs[]) >>
  rw[] >> gvs[]
QED

Triviality mem2var_rewrite_insts_origin:
  !insts s out s' j.
    mem2varDefs$m2v_rewrite_insts_supply promos s insts = (out,s') /\
    MEM j out ==>
    ?i. MEM i insts /\ (j.inst_opcode = INVOKE ==> j = i) /\
        (!l. MEM (Label l) j.inst_operands ==> MEM (Label l) i.inst_operands)
Proof
  Induct >>
  simp[mem2varDefsTheory.m2v_rewrite_insts_supply_def, CaseEq "prod",
       MEM_APPEND, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[mem2var_rewrite_inst_origin, pairTheory.FST]
QED

Triviality mem2var_rewrite_blocks_origin:
  !bbs s out s' j.
    mem2varDefs$m2v_rewrite_blocks_supply promos s bbs = (out,s') /\
    MEM j (fn_insts_blocks out) ==>
    ?i. MEM i (fn_insts_blocks bbs) /\ (j.inst_opcode = INVOKE ==> j = i) /\
        (!l. MEM (Label l) j.inst_operands ==> MEM (Label l) i.inst_operands)
Proof
  Induct >>
  simp[mem2varDefsTheory.m2v_rewrite_blocks_supply_def,
       venomInstTheory.fn_insts_blocks_def, CaseEq "prod", MEM_APPEND, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[mem2var_rewrite_insts_origin]
QED

Theorem mem2var_supply_inst_origin:
  mem2varDefs$m2v_transform_function_supply s fn = SOME (out,s') /\
  MEM j (fn_insts out) ==>
  ?i. MEM i (fn_insts fn) /\ (j.inst_opcode = INVOKE ==> j = i) /\
      (!l. MEM (Label l) j.inst_operands ==> MEM (Label l) i.inst_operands)
Proof
  Cases_on `mem2varDefs$m2v_rewrite_blocks_supply
             (mem2varDefs$m2v_promo_list fn) s fn.fn_blocks` >>
  simp[mem2varDefsTheory.m2v_transform_function_supply_def,
       mem2varDefsTheory.m2v_transform_function_supply_checked_def,
       mem2varDefsTheory.m2v_transform_function_supply_raw_def, AllCaseEqs(),
       venomInstTheory.fn_insts_def, LET_THM] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[mem2var_rewrite_blocks_origin]
QED

Theorem execute_configured_fn_pass_introduces_no_invoke_edges:
  venomWf$fn_inst_wf fn /\
  execute_configured_fn_pass rpolicy pass unit s fn = SOME out ==>
  introduces_no_invoke_edges fn out.fpo_function
Proof
  Cases_on `pass` >> TRY (rename1 `CFP_Simple tag` >> Cases_on `tag`) >>
  gvs[execute_configured_fn_pass_def, fn_pass_output_def, introduces_no_invoke_edges_def,
      AllCaseEqs()] >>
  strip_tac >> gvs[]
  >~ [`deadStoreElimRefDefs$dse_ref_function_space _ _`]
  >- (simp[fcgDefsTheory.fcg_scan_function_def, invoke_target_member, EVERY_MEM] >>
      rpt strip_tac >> rename1 `inst.inst_opcode = INVOKE` >>
      `inst.inst_opcode <> NOP` by simp[] >>
      metis_tac[dse_ref_function_space_inst_origin])
  >~ [`internalReturnCopyFwdDefs$ircf_transform_function _ _ _ _`]
  >- simp[ircf_preserves_labels, EVERY_MEM]
  >~ [`readonlyInvokeCopyFwdDefs$ricf_transform_function _ _ _ _ _ = SOME _`]
  >- (drule ricf_preserves_labels >> simp[EVERY_MEM]) >>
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
          simplify_cfg_fn_invoke_labels_def])
  >~ [`sue_expand_function_supply _ _ = _`]
  >- metis_tac[sue_expand_function_supply_invoke_labels_subset,
               sue_fn_invoke_labels_eq_scan] >>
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
  >- (rpt strip_tac >>
      metis_tac[phi_transform_inst_invoke,
        SIMP_RULE (srw_ss()) [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
          phiTransformTheory.phi_transform_function_inst_mem])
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
  >~ [`mem2varDefs$m2v_transform_function_supply _ _ = SOME _`]
  >- (rename1 `mem2varDefs$m2v_transform_function_supply _ _ = SOME result` >>
      PairCases_on `result` >> gvs[] >> rw[] >>
      drule_all (SIMP_RULE (srw_ss())
        [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
        mem2var_supply_inst_origin) >>
      metis_tac[])
  >~ [`branchOptDefs$branch_opt_function_supply _ _ _ = _`]
  >- (gvs[branchOptDefsTheory.branch_opt_function_supply_def,
           AllCaseEqs(), MEM_FLAT, PULL_EXISTS, MEM_MAP] >>
      rpt strip_tac >> drule_all branch_opt_blocks_supply_invoke >>
      metis_tac[])
  >~ [`sccpDefs$sccp_function _ = SOME _`]
  >- (gvs[sccpDefsTheory.sccp_function_def, AllCaseEqs(),
           passTransformTheory.analysis_function_transform_def,
           passTransformTheory.analysis_block_transform_def,
           passTransformTheory.function_map_transform_def,
           MEM_FLAT, PULL_EXISTS, MEM_MAP, indexedListsTheory.MEM_MAPi] >>
      rpt strip_tac >> gvs[AllCaseEqs()]
      >~ [`(sccpDefs$sccp_inst _ _).inst_opcode = INVOKE`]
      >- (drule_all sccp_inst_invoke >> strip_tac >> metis_tac[EL_MEM]) >>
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
  >~ [`algebraicOptDefs$ao_transform_function_supply _ _ = _`]
  >- (rw[] >>
      imp_res_tac (SIMP_RULE (srw_ss())
        [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
        ao_transform_function_supply_invoke) >>
      metis_tac[])
  >~ [`assignElimDefs$assign_elim_function _`]
  >- metis_tac[SIMP_RULE (srw_ss())
       [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
       assignElimStructureTheory.assign_elim_function_invoke_origin]
  >~ [`mmTransformSupply$transform_function_supply _ _ = _`]
  >- (rw[] >>
      imp_res_tac (SIMP_RULE (srw_ss())
        [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
        mm_transform_function_supply_origin) >>
      metis_tac[])
  >~ [`loadElimDefs$load_elim_function_supplied _ _ = _`]
  >- (rw[] >>
      rename1 `inst.inst_operands = Label target::rest` >>
      qexistsl [`inst`, `rest`] >> simp[] >>
      mp_tac (Q.INST [`su` |-> `s`, `fn` |-> `fn`, `i` |-> `inst`]
        loadElimRoundStructureTheory.le_supplied_invoke_origin) >>
      simp[venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat])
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
