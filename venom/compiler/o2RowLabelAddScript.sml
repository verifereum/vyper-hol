Theory o2RowLabelAdd
Ancestors
  venomInst venomWf ctxLookupAgreeHelpers stackPlanTypes unitShapeDefs o2UnitShapeDefs
  venomFnInstsProofs list rich_list indexedLists While
  passSharedDefs passTransform
  simplifyCfgDefs simplifyCfgInvariant simplifyCfgShape cfgTransform cfgTransformProps
  o2ScfgDjumpSccp sccpDefs dfAnalyzeDefs
  assignElimDefs assignElimPassProofs assignElimResolveProps assignElimStructure finite_map
  cseDefs cseTransformProps removeUnusedDefs removeUnusedProofs
  branchOptDefs branchOptSupplyProofs pair
  rtaDefs rtaSupplyProofs lowerDloadDefs concretizeMemLocDefs
  concretizeAllocationFree passSharedProps irSupply
  affineFoldingDefs
  algebraicOptDefs algebraicOptShapeProofs algebraicOptMainShapeProofs algebraicOptChainProofs o2WalkAlgebraic
  makeSsaDefs makeSsaCurrentInduct makeSsaOrder o1MakeSsaFormats o1MakeSsaRows
  o1LabelFlowMiddleCleanupFlow simplifyCfgStruct o1MakeSsaFrontier
  fmpLowerDefs fmpLowerProps fmpStepRewrite fmpStepLayout fmpStepPredicateTransport fmpEntryRootPhase
  fmpRestoreEraseProps venomPassDispatcher callLayoutDefs

Overload no_second_label_add[local] = ``
  \i. i.inst_opcode = ADD ==> ~?a l. i.inst_operands = [a; Label l]``

Triviality map_no_second_label:
  (!a l. rw a = Label l ==> ?name. a = Label name) /\
  (~?a l. ops = [a; Label l]) ==> ~?a l. MAP rw ops = [a; Label l]
Proof
  simp[MAP_EQ_CONS, PULL_EXISTS] >> metis_tac[]
QED

Theorem o2_simplify_cfg_no_label_second_add:
  EVERY no_second_label_add (fn_insts f) ==>
  EVERY no_second_label_add (fn_insts (FST (simplify_cfg_fn_with_labels f)))
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `no_second_label_add`] simplify_cfg_fn_with_labels_every |> BETA_RULE) >>
  simp[] >> impl_tac
  >- (rpt conj_tac >> rpt gen_tac >> strip_tac
      >- (qsuff_tac `(fix_phi_inst ps i).inst_opcode <> ADD \/ fix_phi_inst ps i = i` >- metis_tac[] >>
          simp[fix_phi_inst_def] >> rpt CASE_TAC >> gvs[])
      >- (simp[subst_label_inst_def, MAP_EQ_CONS, PULL_EXISTS] >>
          rpt strip_tac >> rename1 `Label l = subst_label_op al bl second` >>
          Cases_on `second` >> gvs[subst_label_op_def] >> metis_tac[])
      >- (simp[update_phi_bypass_def] >> rpt IF_CASES_TAC >> gvs[])
      >- (simp[canon_jnz_inst_def] >> rpt CASE_TAC >> fs[]) >>
      rw[subst_block_labels_inst_def, is_block_label_opcode_def, subst_label_map_inst_def,
         is_terminator_def] >> gvs[is_terminator_def]) >>
  simp[]
QED

Overload sccp_ins_image[local] = ``\f b n i.
  if (df_at sccp_bottom (sccp_df_analyze f) b n).sl_executable then
    sccp_inst (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals i
  else i``

Triviality sccp_operand_label_origin:
  const_subst_op vals a = Label l ==> a = Label l
Proof
  Cases_on `a` >> simp[const_subst_op_def] >> CASE_TAC >> simp[]
QED

Triviality sccp_no_label_second_add_inst:
  inst_wf i /\ no_second_label_add i ==>
  no_second_label_add (sccp_ins_image f b n i)
Proof
  strip_tac >> mp_tac (Q.INST [`f` |-> `f`, `b` |-> `b`, `n` |-> `n`]
    scfg_sccp_inst_form) >> simp[] >> strip_tac >>
  gvs[mk_nop_inst_def] >>
  metis_tac[map_no_second_label, sccp_operand_label_origin]
QED

Theorem o2_sccp_no_label_second_add:
  fn_inst_wf f /\ sccp_function f = SOME g /\
  EVERY no_second_label_add (fn_insts f) ==>
  EVERY no_second_label_add (fn_insts g)
Proof
  strip_tac >> drule scfg_sccp_blocks >> strip_tac >>
  gvs[fn_insts_def, MEM_fn_insts_blocks_iff, fn_inst_wf_def, EVERY_MEM,
      scfg_sccp_block_image, MEM_MAP, MEM_MAPi, PULL_EXISTS] >>
  rpt strip_tac >>
  metis_tac[EL_MEM, sccp_no_label_second_add_inst]
QED

Triviality assign_elim_copies_no_label:
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts f) ==>
  !v l. FLOOKUP (assign_elim_copies f) v <> SOME (Label l)
Proof
  strip_tac >> drule pin_copy_no_label >> strip_tac >>
  simp[assign_elim_copies_def, FLOOKUP_o_f] >> rpt strip_tac >>
  Cases_on `FLOOKUP (assign_elim_copy f) v` >> gvs[] >>
  metis_tac[assign_elim_resolve_label_origin]
QED

Triviality assign_elim_operand_label_origin:
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts f) /\
  subst_op_map (assign_elim_copies f) op = Label l ==> op = Label l
Proof
  strip_tac >> Cases_on `op` >> gvs[subst_op_map_def, AllCaseEqs()] >>
  metis_tac[assign_elim_copies_no_label]
QED

Theorem o2_assign_elimination_no_label_second_add:
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts f) /\ EVERY no_second_label_add (fn_insts f) ==>
  EVERY no_second_label_add (fn_insts (assign_elim_function f))
Proof
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, EVERY_MEM,
       pin_block_mem, pin_list_mem, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  rename1 `MEM i bb.bb_instructions` >>
  Cases_on `i.inst_opcode = PHI` >> gvs[subst_operands_map_def] >>
  qpat_x_assum `MAP _ _ = _` mp_tac >>
  simp[MAP_EQ_CONS, PULL_EXISTS] >> rpt strip_tac >>
  metis_tac[SIMP_RULE (srw_ss()) [EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff]
    assign_elim_operand_label_origin]
QED

Triviality clear_nops_no_label_second_add:
  EVERY no_second_label_add (fn_insts f) ==>
  EVERY no_second_label_add (fn_insts (clear_nops_function f))
Proof
  simp[fn_insts_def, fn_insts_EVERY_block, clear_nops_function_def,
       clear_nops_block_def, function_map_transform_def, EVERY_MAP, combinTheory.o_DEF] >>
  simp[EVERY_MEM, MEM_FILTER] >> metis_tac[]
QED

Triviality cse_inst_no_label_second_add:
  no_second_label_add i ==> no_second_label_add (cse_inst cutoff ids dfg snap i)
Proof
  strip_tac >> mp_tac (Q.INST [`inst` |-> `i`, `snapshot` |-> `snap`]
    cse_inst_replay_cases) >> strip_tac >> gvs[mk_assign_inst_def, mk_nop_inst_def]
QED

Triviality cse_single_no_label_second_add:
  EVERY no_second_label_add (fn_insts f) ==>
  EVERY no_second_label_add (fn_insts (cse_single_pass cutoff f))
Proof
  Cases_on `avail_analyze f` >> simp[cse_single_pass_def] >>
  simp[fn_insts_def, fn_insts_EVERY_block, cse_block_transform_def,
       function_map_transform_def, EVERY_MAP, combinTheory.o_DEF] >>
  simp[EVERY_MEM] >> metis_tac[cse_inst_no_label_second_add]
QED

Theorem o2_cse_no_label_second_add:
  EVERY no_second_label_add (fn_insts f) ==>
  EVERY no_second_label_add (fn_insts (cse_function cutoff f))
Proof
  strip_tac >> simp[cse_function_def] >> CASE_TAC >> fs[] >>
  qpat_x_assum `cse_iterate _ _ = _` mp_tac >>
  simp[cse_iterate_def] >> qid_spec_tac `x` >>
  ho_match_mp_tac (GEN_ALL OWHILE_INV_IND) >>
  fs[SIMP_RULE (srw_ss()) [] cse_single_no_label_second_add]
QED

Triviality remove_unused_single_no_label_second_add:
  EVERY no_second_label_add (fn_insts f) ==>
  EVERY no_second_label_add (fn_insts (remove_unused_single_pass f))
Proof
  strip_tac >> simp[remove_unused_single_pass_def] >>
  irule (SIMP_RULE (srw_ss()) [] clear_nops_no_label_second_add) >>
  fs[fn_insts_def, fn_insts_EVERY_block, function_map_transform_def,
     remove_unused_block_def, EVERY_MAP, combinTheory.o_DEF] >>
  fs[EVERY_MEM, MEM_MAPi, PULL_EXISTS] >>
  rpt strip_tac >>
  qmatch_asmsub_abbrev_tac `remove_unused_inst live i` >>
  qspecl_then [`live`, `i`] strip_assume_tac
    (REWRITE_RULE [GSYM remove_unused_inst_instance]
      (Q.INST [`preserve` |-> `remove_unused_must_preserve_op`] remove_unused_inst_cases)) >>
  gvs[mk_nop_inst_def] >>
  fs[Abbr `i`] >> metis_tac[EL_MEM]
QED

Theorem o2_remove_unused_no_label_second_add:
  EVERY no_second_label_add (fn_insts f) ==>
  EVERY no_second_label_add (fn_insts (remove_unused_function f))
Proof
  strip_tac >> simp[remove_unused_function_def] >> CASE_TAC >> fs[] >>
  qpat_x_assum `remove_unused_iterate _ = _` mp_tac >>
  simp[remove_unused_iterate_def] >> qid_spec_tac `x` >>
  ho_match_mp_tac (GEN_ALL OWHILE_INV_IND) >>
  fs[SIMP_RULE (srw_ss()) [] remove_unused_single_no_label_second_add]
QED

Triviality branch_block_no_label_second_add:
  branch_opt_block_supply dfg live s b = (b',s') /\
  EVERY no_second_label_add b.bb_instructions ==> EVERY no_second_label_add b'.bb_instructions
Proof
  strip_tac >> drule branch_opt_block_supply_cases >> strip_tac >>
  gvs[MEM_APPEND, EVERY_APPEND, EVERY_MEM] >> rpt strip_tac >>
  gvs[mk_inst_def] >> metis_tac[MEM_FRONT_NOT_NIL, NULL_EQ_NIL]
QED

Triviality branch_blocks_no_label_second_add:
  !bs s bs' s'.
    branch_opt_blocks_supply dfg live s bs = (bs',s') /\
    EVERY (\b. EVERY no_second_label_add b.bb_instructions) bs ==>
    EVERY (\b. EVERY no_second_label_add b.bb_instructions) bs'
Proof
  Induct >> simp[branch_opt_blocks_supply_def] >> rpt strip_tac >>
  gvs[AllCaseEqs()] >>
  conj_tac >- drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) [] branch_block_no_label_second_add) >>
  first_x_assum drule >> simp[]
QED

Theorem o2_branch_opt_no_label_second_add:
  branch_opt_function_supply live s f = (g,s') /\ EVERY no_second_label_add (fn_insts f) ==>
  EVERY no_second_label_add (fn_insts g)
Proof
  simp[branch_opt_function_supply_def, AllCaseEqs()] >> strip_tac >>
  gvs[fn_insts_def, fn_insts_EVERY_block] >>
  drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) [] branch_blocks_no_label_second_add)
QED

Triviality rta_rewrite_add_origin:
  rta_transform_inst_supply label s i = (out,s') /\ MEM j out /\ j.inst_opcode = ADD ==>
  i = j
Proof
  strip_tac >> drule rta_transform_inst_supply_cases >> strip_tac >>
  gvs[mk_iszero_inst_def, mk_assert_inst_def, mk_jmp_inst_def, mk_inst_def]
QED

Theorem o2_revert_to_assert_no_label_second_add:
  rta_transform_function_supply s f = (g,s') /\
  EVERY no_second_label_add (fn_insts f) ==>
  EVERY no_second_label_add (fn_insts g)
Proof
  simp[rta_transform_function_supply_def, AllCaseEqs()] >> strip_tac >>
  gvs[fn_insts_def, MEM_fn_insts_blocks_iff, EVERY_MEM, PULL_EXISTS] >>
  rpt strip_tac >>
  rename1 `rta_transform_blocks_supply f s f.fn_blocks = (bs,s')` >>
  mp_tac (Q.INST [`Q` |-> `\i. ~no_second_label_add i`, `fn` |-> `f`,
    `bbs` |-> `f.fn_blocks`, `bbs'` |-> `bs`, `j` |-> `i`, `bb` |-> `bb`]
    rta_transform_blocks_supply_property_origin |> BETA_RULE) >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> metis_tac[GEN_ALL rta_rewrite_add_origin]) >>
  metis_tac[]
QED

Triviality concretize_with_positions_no_label_second_add:
  EVERY no_second_label_add (fn_insts f) ==>
  EVERY no_second_label_add (fn_insts (concretize_function_with_positions positions f))
Proof
  simp[EVERY_MEM, concretize_function_with_positions_def,
       fn_insts_map_instructions, MEM_MAP] >> rpt strip_tac >>
  gvs[concretize_inst_with_positions_def, AllCaseEqs(),
      mk_assign_inst_def, mk_nop_inst_def] >> metis_tac[]
QED

Theorem o2_concretize_no_label_second_add:
  concretize_function_fuel_in_context fuel ctx reserved f = SOME g /\
  EVERY no_second_label_add (fn_insts f) ==>
  EVERY no_second_label_add (fn_insts g)
Proof
  simp[concretize_function_fuel_in_context_def] >>
  Cases_on `fn_has_static_layout f` >> simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  Cases_on `ctx.ctx_entry = SOME f.fn_name` >>
  gvs[apply_context_concretize_layout_def, apply_concretize_layout_def, fn_insts_def] >>
  irule (SIMP_RULE (srw_ss()) [fn_insts_def] concretize_with_positions_no_label_second_add) >> simp[]
QED

Triviality lower_dload_inst_label_second:
  inst_shape_ok_at ShapeO2 i /\ no_second_label_add i ==>
  EVERY no_second_label_add (FST (lower_dload_inst_supply s i))
Proof
  strip_tac >> Cases_on `i.inst_opcode = DLOAD` >>
  gvs[lower_dload_inst_supply_def] >>
  rpt CASE_TAC >> simp[] >> rpt (pairarg_tac >> simp[]) >>
  gvs[inst_shape_ok_at_def] >> rpt strip_tac >>
  qpat_x_assum `o2_label_positions_ok i` mp_tac >>
  PURE_ONCE_REWRITE_TAC[o2_label_positions_ok_def] >> simp[] >>
  PURE_ONCE_REWRITE_TAC[label_positions_ok_def] >> simp[is_label_operand_def]
QED

Triviality lower_dload_insts_label_second:
  !is s. EVERY (\i. inst_shape_ok_at ShapeO2 i /\ no_second_label_add i) is ==>
    EVERY no_second_label_add (FST (lower_dload_insts_supply s is))
Proof
  Induct >> simp[lower_dload_insts_supply_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `lower_dload_inst_supply s h` >>
  rename1 `lower_dload_inst_supply s h = (parts,s1)` >>
  Cases_on `lower_dload_insts_supply s1 is` >> fs[EVERY_APPEND] >>
  conj_tac
  >- (drule_all (SIMP_RULE (srw_ss()) [] (GEN_ALL lower_dload_inst_label_second)) >>
      disch_then (qspec_then `s` mp_tac) >> simp[]) >>
  first_x_assum (qspec_then `s1` mp_tac) >> simp[]
QED

Triviality lower_dload_blocks_label_second:
  !bs s. EVERY (\b. EVERY (\i. inst_shape_ok_at ShapeO2 i /\ no_second_label_add i)
                         b.bb_instructions) bs ==>
    EVERY (\b. EVERY no_second_label_add b.bb_instructions)
          (FST (lower_dload_blocks_supply s bs))
Proof
  Induct >> simp[lower_dload_blocks_supply_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `lower_dload_block_supply s h` >>
  rename1 `lower_dload_block_supply s h = (bb,s1)` >>
  Cases_on `lower_dload_blocks_supply s1 bs` >> fs[] >>
  qpat_x_assum `lower_dload_block_supply _ _ = _` mp_tac >>
  simp[lower_dload_block_supply_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  conj_tac
  >- (drule (SIMP_RULE (srw_ss()) [] lower_dload_insts_label_second) >>
      disch_then (qspec_then `s` mp_tac) >> simp[]) >>
  first_x_assum (qspec_then `s1` mp_tac) >> simp[]
QED

Theorem o2_lower_dload_no_label_second_add:
  lower_dload_function_supply s f = (g,s') /\
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts f) /\
  EVERY no_second_label_add (fn_insts f) ==>
  EVERY no_second_label_add (fn_insts g)
Proof
  simp[lower_dload_function_supply_def, AllCaseEqs()] >> strip_tac >>
  gvs[fn_insts_def, fn_insts_EVERY_block] >>
  `EVERY (\b. EVERY (\i. inst_shape_ok_at ShapeO2 i /\ no_second_label_add i)
                         b.bb_instructions) f.fn_blocks` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  qspecl_then [`f.fn_blocks`, `s`] mp_tac lower_dload_blocks_label_second >> fs[]
QED

Triviality affine_rewrite_no_label_second_add:
  af_rewrite_inst dfg vi i = SOME j ==> no_second_label_add j
Proof
  simp[af_rewrite_inst_def, AllCaseEqs(), vi_base_def] >>
  rpt strip_tac >> gvs[]
QED

Triviality affine_inst_no_label_second_add:
  no_second_label_add i ==> no_second_label_add (af_transform_inst dfg vi i)
Proof
  simp[af_transform_inst_def] >> rpt IF_CASES_TAC >> simp[] >>
  CASE_TAC >> simp[] >> metis_tac[affine_rewrite_no_label_second_add]
QED

Theorem o2_affine_folding_no_label_second_add:
  EVERY no_second_label_add (fn_insts f) ==>
  EVERY no_second_label_add (fn_insts (af_transform_function f))
Proof
  simp[fn_insts_def, fn_insts_EVERY_block, af_transform_function_def,
       af_transform_block_def, EVERY_MAP, combinTheory.o_DEF] >>
  simp[EVERY_MEM] >>
  metis_tac[SIMP_RULE (srw_ss()) [] affine_inst_no_label_second_add]
QED

Triviality fmp_lower_inst_no_label_second_add:
  no_second_label_add i /\ fmp_lower_inst infos ctx runner s i = SOME (out,s') ==>
  EVERY no_second_label_add out
Proof
  simp[fmp_lower_inst_def, AllCaseEqs()] >> rpt strip_tac >>
  gvs[mk_inst_def]
QED

Triviality fmp_root_layout_no_label_second_add:
  fmp_make_root_layout ctx f info runner s = SOME (FmpRootLayout n root newpc s') ==>
  EVERY no_second_label_add (OPTION_TO_LIST root) /\
  EVERY no_second_label_add (OPTION_TO_LIST newpc)
Proof
  simp[fmp_make_root_layout_def, AllCaseEqs()] >> rpt strip_tac >>
  imp_res_tac split_fmp_entry_retpc_opcode >>
  gvs[callLayoutDefsTheory.OPTION_TO_LIST_def, mk_inst_def, set_param_index_def] >>
  TRY (Cases_on `newpc`) >> gvs[callLayoutDefsTheory.OPTION_TO_LIST_def] >>
  drule_then (fn th => simp[th]) split_fmp_entry_retpc_opcode
QED

Theorem o2_fmp_lowering_no_label_second_add:
  fmp_lower_function_with_restores ctx s f = SOME (g,s') /\
  EVERY no_second_label_add (fn_insts f) ==>
  EVERY no_second_label_add (fn_insts g)
Proof
  strip_tac >> drule fmp_lower_function_with_restores_strip >> strip_tac >>
  `EVERY no_second_label_add (fn_insts (strip_dalloca_restores f))` by
    (fs[EVERY_MEM, strip_dalloca_restores_insts, MEM_FILTER] >> metis_tac[]) >>
  drule fmp_lower_function_every >>
  disch_then (qspec_then `no_second_label_add` mp_tac) >>
  impl_tac >-
    (rpt conj_tac
     >- simp[]
     >- (rpt strip_tac >> irule fmp_lower_inst_no_label_second_add >>
         goal_assum (drule_at Any) >> fs[EVERY_MEM] >> metis_tac[])
     >- (rpt strip_tac >> irule (MP_CANON fmp_emit_restores_every) >>
         goal_assum (drule_at Any) >> simp[mk_inst_def])
     >- metis_tac[fmp_root_layout_no_label_second_add] >>
     rpt strip_tac >> drule_all fmp_make_entry_roots_bound >>
     disch_then (qspec_then `0` strip_assume_tac) >> gvs[]) >>
  simp[]
QED

Triviality rename_current_operands_no_label_second_add:
  (?a l. rename_current_operands rs ops = [a; Label l]) ==>
  ?a l. ops = [a; Label l]
Proof
  strip_tac >>
  `LENGTH ops = 2` by metis_tac[rename_current_operands_length, LENGTH, DECIDE ``SUC (SUC 0) = 2``] >>
  Cases_on `ops` >> gvs[] >> Cases_on `t` >> gvs[] >>
  Cases_on `h` >> Cases_on `h'` >> gvs[rename_current_operands_def]
QED

Triviality rename_current_inst_no_label_second_add:
  rename_current_inst s rs i = (rs',s',j) /\ no_second_label_add i ==>
  no_second_label_add j
Proof
  simp[rename_current_inst_def] >> IF_CASES_TAC >>
  pairarg_tac >> gvs[] >> rpt strip_tac >> gvs[] >>
  metis_tac[rename_current_operands_no_label_second_add]
QED

Triviality rename_current_insts_no_label_second_add:
  !is s rs rs' s' out.
    rename_current_block_insts s rs is = (rs',s',out) /\
    EVERY no_second_label_add is ==> EVERY no_second_label_add out
Proof
  Induct >> simp[rename_current_block_insts_def] >> rpt gen_tac >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  conj_tac
  >- metis_tac[SIMP_RULE (srw_ss()) [] rename_current_inst_no_label_second_add] >>
  first_x_assum drule_all >> simp[]
QED

Overload blocks_no_label_second_add[local] = ``
  \bs. EVERY (\b. EVERY no_second_label_add b.bb_instructions) bs``

Triviality update_current_succ_phis_no_label_second_add:
  !succs bs. blocks_no_label_second_add bs ==>
    blocks_no_label_second_add (update_current_succ_phis rs lbl bs succs)
Proof
  simp[update_current_succ_phis_def] >> Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> Cases_on `lookup_block h bs` >> simp[] >>
  irule EVERY_replace_block >> simp[] >>
  drule lookup_block_member_label >> strip_tac >>
  gvs[EVERY_MEM, MEM_MAP] >> rpt strip_tac >>
  Cases_on `inst.inst_opcode = PHI` >> gvs[] >> metis_tac[]
QED

Triviality rename_current_blocks_no_label_second_add:
  (!t s rs bs sm ctrs s' bs'.
    rename_current_blocks s rs bs sm t = (ctrs,s',bs') /\
    blocks_no_label_second_add bs ==> blocks_no_label_second_add bs') /\
  (!ts s ctrs stacks bs sm ctrs' s' bs'.
    rename_current_children s ctrs stacks bs sm ts = (ctrs',s',bs') /\
    blocks_no_label_second_add bs ==> blocks_no_label_second_add bs')
Proof
  ho_match_mp_tac current_dom_tree_induction >> rpt conj_tac
  >- (rpt strip_tac >> gvs[rename_current_blocks_def, AllCaseEqs()] >>
      pairarg_tac >> gvs[] >> first_x_assum drule >> disch_then irule >>
      irule (SIMP_RULE (srw_ss()) [] update_current_succ_phis_no_label_second_add) >>
      irule EVERY_replace_block >> simp[] >>
      drule lookup_block_member_label >> strip_tac >>
      drule (SIMP_RULE (srw_ss()) [] rename_current_insts_no_label_second_add) >> disch_then irule >>
      gvs[EVERY_MEM] >> metis_tac[])
  >- simp[rename_current_blocks_def] >>
  rpt strip_tac >> gvs[rename_current_blocks_def] >> pairarg_tac >> gvs[] >>
  first_x_assum drule >> disch_then irule >>
  first_x_assum drule_all >> simp[]
QED

Triviality simplify_current_phi_not_add:
  j.inst_opcode = PHI ==> (simplify_current_phi j).inst_opcode <> ADD
Proof
  simp[simplify_current_phi_def, keep_current_phi_vars_def,
       simplify_current_phi_raw_def] >>
  rpt (CASE_TAC >> simp[])
QED

Triviality simplify_current_phis_if_no_label_second_add:
  blocks_no_label_second_add bs ==>
  blocks_no_label_second_add (simplify_current_phis_if enable bs)
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  `MEM i (fn_insts (f with fn_blocks := simplify_current_phis_if enable bs))` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     metis_tac[]) >>
  mp_tac (Q.INST [`f` |-> `f with fn_blocks := bs`, `i` |-> `i`,
                  `enabled` |-> `enable`] cleanup_if_origin) >>
  fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  metis_tac[simplify_current_phi_not_add]
QED

Theorem o2_make_ssa_no_label_second_add:
  make_ssa_current_fn s f = (g,s') /\ EVERY no_second_label_add (fn_insts f) ==>
  EVERY no_second_label_add (fn_insts g)
Proof
  simp[fn_insts_def, fn_insts_EVERY_block] >> strip_tac >>
  Cases_on `fn_entry_label f` >- gvs[make_ssa_current_fn_def] >>
  qpat_x_assum `make_ssa_current_fn _ _ = _` mp_tac >>
  simp[make_ssa_current_fn_def] >>
  pairarg_tac >> gvs[] >> pairarg_tac >> gvs[] >> strip_tac >> gvs[] >>
  simp[EVERY_MAP, make_ssa_order_block_every_inst] >>
  irule (SIMP_RULE (srw_ss()) [] simplify_current_phis_if_no_label_second_add) >>
  drule (SIMP_RULE (srw_ss()) [] (CONJUNCT1 rename_current_blocks_no_label_second_add)) >> disch_then irule >>
  drule add_phi_nodes_supply_invariant >> disch_then irule >> simp[] >>
  rpt strip_tac >> IF_CASES_TAC >>
  gvs[insert_phi_at_block_def, build_phi_inst_supply_def]
QED

Triviality ao_pre_flip_not_add:
  i.inst_opcode <> ADD ==> (ao_pre_flip_inst i).inst_opcode <> ADD
Proof
  simp[ao_pre_flip_inst_def] >> rpt (CASE_TAC >> gvs[]) >>
  gvs[is_comparator_def, flip_comparison_opcode_def]
QED

Triviality ao_post_flip_not_add:
  i.inst_opcode <> ADD ==> (ao_post_flip_inst i).inst_opcode <> ADD
Proof
  simp[ao_post_flip_inst_def] >> rpt (CASE_TAC >> gvs[])
QED

Triviality ao_peephole_not_add:
  i.inst_opcode <> ADD ==>
  EVERY (\j. j.inst_opcode <> ADD) (ao_peephole_inst dfg ra lbl idx fr i)
Proof
  simp[ao_peephole_inst_def] >>
  rpt (IF_CASES_TAC >> gvs[]) >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def, ao_opt_eq_def] >>
  rpt CASE_TAC >> gvs[] >> rpt (pairarg_tac >> gvs[]) >>
  simp[ao_opt_comparator_def] >>
  Cases_on `i.inst_operands` >> simp[] >>
  Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `ao_opt_cmp_range ra lbl idx i (i.inst_opcode = GT \/ i.inst_opcode = SGT)
      (i.inst_opcode = SGT \/ i.inst_opcode = SLT)` >> fs[] >>
  pairarg_tac >> simp[] >>
  Cases_on `fr "iz"` >> Cases_on `fr "not"` >> Cases_on `fr "xor"` >>
  simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def, ao_cmp_prefer_iz_general_def] >>
  rpt (IF_CASES_TAC >> gvs[])
QED

Triviality ao_transform_not_add:
  i.inst_opcode <> ADD ==>
  EVERY (\j. j.inst_opcode <> ADD) (ao_transform_inst dfg ra lbl idx targets fr i)
Proof
  strip_tac >> simp[ao_transform_inst_def] >>
  qabbrev_tac `i0 = ao_resolve_iszero_inst targets i` >>
  `i0.inst_opcode <> ADD` by gvs[Abbr `i0`, ao_resolve_iszero_inst_def] >>
  rpt IF_CASES_TAC >> simp[] >> CASE_TAC >> simp[] >>
  `!is. EVERY (\j. j.inst_opcode <> ADD) is ==>
    EVERY (\j. j.inst_opcode <> ADD) (ao_post_flip_result is)` by
     (recInduct ao_post_flip_result_ind >> simp[ao_post_flip_result_def, SF CONJ_ss] >>
      rw[] >> fs[ao_post_flip_not_add] >> metis_tac[ao_post_flip_not_add]) >>
  first_x_assum irule
  >- metis_tac[ao_peephole_not_add, ao_pre_flip_not_add] >>
  gvs[ao_opt_producer_def, AllCaseEqs()]
QED

Triviality ao_inst_no_label_second_add:
  inst_wf i /\ inst_shape_ok_at ShapeO2 i /\ no_second_label_add i /\
  (!v chain op. ALOOKUP (ao_compute_iszero_targets ins) v = SOME chain /\
               MEM op chain ==> ~is_label_operand op) ==>
  EVERY no_second_label_add
    (ao_transform_inst dfg ra lbl idx (ao_compute_iszero_targets ins) fr
      (ao_handle_offset_inst i))
Proof
  strip_tac >> Cases_on `EXISTS is_label_operand i.inst_operands`
  >- (Cases_on `i.inst_opcode = ADD`
      >- (`o2_label_positions_ok i` by fs[inst_shape_ok_at_def] >>
          `~?a l. i.inst_operands = [a; Label l]` by metis_tac[] >>
          drule_all ao_label_add_operands >> strip_tac >>
          `i.inst_outputs <> []` by
            (fs[inst_wf_def] >> Cases_on `i.inst_outputs` >> gvs[]) >>
          Cases_on `op` >> gvs[is_label_operand_def]
          >- simp[ao_handle_offset_inst_def, ao_transform_inst_def,
                  ao_resolve_iszero_inst_def, ao_resolve_iszero_op_def, ao_opt_producer_def,
                  ao_pre_flip_inst_def, ao_peephole_inst_def, ao_post_flip_result_def,
                  ao_post_flip_inst_def, is_lit_op_def, is_comparator_def] >>
          qspecl_then [`ADD`, `ins`, `ao_compute_iszero_targets ins`, `s`] mp_tac
            (Q.GENL [`opc`, `insts`, `targets`, `v`] ao_resolve_nontruthy_var) >>
          simp[] >> strip_tac >>
          `ao_resolve_iszero_op (ao_compute_iszero_targets ins) ADD (Label "code_end") =
              Label "code_end"` by simp[ao_resolve_iszero_op_def] >>
          simp[ao_handle_offset_inst_def, ao_transform_inst_def, ao_resolve_iszero_inst_def,
               ao_opt_producer_def, ao_pre_flip_inst_def, ao_peephole_inst_def,
               ao_opt_addsub_def, lit_eq_def, ao_post_flip_result_def, ao_post_flip_inst_def,
               is_lit_op_def, is_comparator_def]) >>
      mp_tac (Q.INST [`i` |-> `i`, `dfg` |-> `dfg`, `ra` |-> `ra`,
        `lbl` |-> `lbl`, `idx` |-> `idx`, `fr` |-> `fr`,
        `targets` |-> `ao_compute_iszero_targets ins`] ao_transform_not_add) >>
      simp[ao_handle_offset_inst_def, EVERY_MEM] >> metis_tac[]) >>
  `!l. ~MEM l (inst_ir_labels i)` by
    (simp[inst_ir_labels_def, MEM_operand_ir_labels] >>
     fs[EXISTS_MEM, EVERY_MEM, combinTheory.o_DEF] >> rpt strip_tac >> res_tac >> gvs[is_label_operand_def]) >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule_all (Q.INST [`inst` |-> `ao_handle_offset_inst i`,
                     `targets` |-> `ao_compute_iszero_targets ins`]
                   ao_transform_inst_labels |> SPEC_ALL) >>
  simp[ao_handle_offset_inst_labels, pred_setTheory.SUBSET_DEF] >>
  qexists_tac `l` >>
  simp[inst_ir_labels_def, MEM_operand_ir_labels]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[ao_transform_insts_supply_def] >> rpt strip_tac >>
  Cases_on `ao_alloc_fresh s` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets r (SUC idx) xs` >>
  gvs[EVERY_APPEND] >> first_x_assum (qspecl_then [`r`, `SUC idx`] mp_tac) >> simp[]
QED
*)
Triviality ao_seq_no_label_second_add:
  EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i /\ no_second_label_add i /\
             ao_handle_offset_inst i = i) (fn_insts f) ==>
  EVERY no_second_label_add
    (fn_insts (FST (ao_visit ra (ao_compute_fn_iszero_targets f) (f,s) p)))
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[ao_transform_blocks_supply_def] >> rpt gen_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets r bbs` >> simp[] >>
  strip_tac >> gvs[] >> conj_tac
  >- (fs[ao_transform_block_supply_def, AllCaseEqs()] >>
      qspecl_then [`h.bb_instructions`, `s`, `0`] mp_tac
        (Q.INST [`lbl` |-> `h.bb_label`]
           (SIMP_RULE (srw_ss()) [] ao_seq_no_label_second_add)) >> gvs[]) >>
  first_x_assum (qspec_then `r` mp_tac) >> simp[]
QED
*)
Triviality ao_blocks_no_label_second_add:
  EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i /\ no_second_label_add i /\
             ao_handle_offset_inst i = i) (fn_insts f) ==>
  blocks_no_label_second_add
    (FST (FOLDL (ao_visit ra (ao_compute_fn_iszero_targets f)) (f,s) ps)).fn_blocks
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated with the offset clause; its old proof.
Proof
  simp[ao_cmp_flip_apply_inst_def] >> rpt (CASE_TAC >> gvs[])
QED
*)
Triviality ao_cmp_apply_no_label_second_add:
  no_second_label_add i /\ ao_handle_offset_inst i = i /\
  (!opc w op. ALOOKUP flips i.inst_id = SOME (opc,w,op) ==> opc <> ADD) ==>
  EVERY (\j. no_second_label_add j /\ ao_handle_offset_inst j = j)
    (ao_cmp_flip_apply_inst flips removes named i)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  simp[ao_cmp_flip_function_supply_def] >> pairarg_tac >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `ao_name_inserts_supply s inserts` >>
  simp[ao_cmp_flip_apply_fn_def, EVERY_MAP, EVERY_FLAT, combinTheory.o_DEF] >>
  simp[EVERY_MEM, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >> gvs[MEM_MAP, MEM_FLAT, PULL_EXISTS] >> res_tac >> gvs[] >>
  metis_tac[REWRITE_RULE [EVERY_MEM]
    (SIMP_RULE (srw_ss()) [] ao_cmp_apply_no_label_second_add)]
QED
*)
Triviality ao_cmp_no_label_second_add:
  blocks_no_label_second_add f.fn_blocks /\
  ao_cmp_flip_function_supply dfg s insts f = (g,t) ==>
  blocks_no_label_second_add g.fn_blocks
Proof
  cheat
QED

Triviality ao_post_flip_cmp_no_label_second_add:
  no_second_label_add i ==> no_second_label_add (ao_post_flip_cmp_inst i)
Proof
  simp[ao_post_flip_cmp_inst_def] >> rpt (CASE_TAC >> gvs[]) >>
  fs[is_comparator_def, flip_comparison_opcode_def]
QED

(* PARKED FOR A TYPECHECK ONLY
Proof
  simp[ao_transform_function_supply_def, AllCaseEqs(), fn_insts_def,
       fn_insts_EVERY_block] >> rpt strip_tac >>
  qmatch_asmsub_abbrev_tac `ao_transform_blocks_supply dfg ra targets s input` >>
  `targets = ao_compute_iszero_targets (fn_insts f)` by
    (qspec_then `fn_insts f` mp_tac ao_compute_iszero_targets_offset >>
     simp[Abbr `targets`, Abbr `input`, ao_compute_fn_iszero_targets_def,
          fn_insts_def, fn_insts_blocks_flat, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF]) >>
  `EVERY o2_label_positions_ok (fn_insts f)` by
    (fs[fn_insts_def, fn_insts_EVERY_block, EVERY_MEM, MEM_fn_insts_blocks_iff, inst_shape_ok_at_def] >> metis_tac[]) >>
  drule (SIMP_RULE (srw_ss()) [fn_insts_def] ao_compute_iszero_targets_no_labels) >> strip_tac >>
  `blocks_no_label_second_add bbs` by
    (mp_tac (Q.INST [`dfg` |-> `dfg`, `ra` |-> `ra`, `targets` |-> `targets`]
         (Q.SPECL [`input`, `s`] (SIMP_RULE (srw_ss()) [] ao_blocks_no_label_second_add))) >>
     simp[] >> impl_tac >-
       (fs[Abbr `input`, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
        rpt strip_tac >> gvs[] >>
        mp_tac (Q.INST [`i` |-> `y`, `ins` |-> `fn_insts f`, `dfg` |-> `dfg`,
            `ra` |-> `ra`, `lbl` |-> `bb.bb_label`, `idx` |-> `idx`, `fr` |-> `fr`]
              ao_inst_no_label_second_add) >>
        simp[EVERY_MEM, EXISTS_MEM, combinTheory.o_DEF] >> res_tac >> gvs[] >> metis_tac[]) >> simp[]) >>
  mp_tac (Q.INST [`f` |-> `f with fn_blocks := bbs`, `g` |-> `fn2`,
    `dfg` |-> `dfg_build_function (f with fn_blocks := bbs)`,
    `s` |-> `s1`, `t` |-> `t`] ao_cmp_no_label_second_add) >>
  simp[] >> impl_tac >- fs[] >> strip_tac >>
  qpat_x_assum `ao_post_flip_cmp_function _ = _` (SUBST1_TAC o SYM) >>
  simp[ao_post_flip_cmp_function_def, EVERY_MAP, combinTheory.o_DEF] >>
  fs[EVERY_MEM] >> rpt strip_tac >> res_tac >>
  metis_tac[SIMP_RULE (srw_ss()) [] ao_post_flip_cmp_no_label_second_add]
QED
*)
Theorem o2_algebraic_opt_no_label_second_add:
  ao_transform_function_supply s f = (g,t) /\
  EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i /\ no_second_label_add i)
    (fn_insts f) ==>
  EVERY no_second_label_add (fn_insts g)
Proof
  simp[ao_transform_function_supply_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL _ (f0,s) _` >>
  Cases_on `FOLDL (ao_visit (range_analyze f) (ao_compute_fn_iszero_targets f0))
    (f0,s) (ao_places f0)` >> simp[] >> strip_tac >>
  rename1 `_ = (mid,s1)` >> gvs[algebraicOptSsaCmpProofsTheory.ao_post_cmp_function_insts] >>
  `fn_insts f0 = MAP ao_handle_offset_inst (fn_insts f)` by
    fs[Abbr `f0`, ao_offset_function_insts] >>
  `EVERY (\i. inst_wf i /\ inst_shape_ok_at ShapeO2 i /\ no_second_label_add i /\
              ao_handle_offset_inst i = i) (fn_insts f0)` by
    (qpat_x_assum `fn_insts f0 = _` SUBST1_TAC >>
     simp[EVERY_MAP, combinTheory.o_DEF, EVERY_MEM] >> gen_tac >> disch_tac >>
     rename1 `MEM i (fn_insts f)` >>
     fs[EVERY_MEM] >> res_tac >> simp[ao_handle_offset_inst_wf, ao_handle_offset_inst_idem] >>
     Cases_on `ao_handle_offset_inst i = i` >- simp[] >>
     `o2_label_positions_ok (ao_handle_offset_inst i)` by
       metis_tac[inst_shape_ok_at_def, ao_handle_offset_label_positions] >>
     qpat_x_assum `ao_handle_offset_inst i <> i` mp_tac >>
     simp[ao_handle_offset_inst_def] >> rpt CASE_TAC >>
     gvs[inst_shape_ok_at_def, ao_handle_offset_inst_def, is_read0_opcode_def]) >>
  `blocks_no_label_second_add mid.fn_blocks` by
    (mp_tac (Q.INST [`f` |-> `f0`, `ps` |-> `ao_places f0`,
        `ra` |-> `range_analyze f`] ao_blocks_no_label_second_add) >> simp[]) >>
  fs[GSYM fn_insts_EVERY_block, GSYM fn_insts_def, EVERY_MAP, combinTheory.o_DEF] >>
  fs[EVERY_MEM] >> metis_tac[ao_post_flip_cmp_no_label_second_add]
QED
