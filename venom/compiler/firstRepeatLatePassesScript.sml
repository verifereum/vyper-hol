Theory firstRepeatLatePasses
Ancestors
  firstRepeatCarry firstRepeatCfg firstRepeatPhi o1ContractLowerDload o1MakeSsaCfg
  lowerDloadDefs concretizeMemLocDefs concretizeStepStructure
  fmpLowerDefs fmpRestoreErase fmpRestoreEraseShape fmpStepRetpcShape
  fmpStepLayout fmpStepStructural venomPassDispatcher
  passSharedDefs passTransform venomInst venomWf list rich_list

Theorem lower_dload_first_repeat_carry:
  wf_function fn /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn /\
  lower_dload_function_supply s fn = (fn',s') ==>
  fn_first_repeat_preds_bounded fn' /\ fn_first_repeat_phis_non_degenerate fn'
Proof
  strip_tac >>
  drule lower_dload_function_supply_labels >> strip_tac >>
  drule lower_dload_function_supply_cfg_edge >> strip_tac >>
  irule fn_first_repeat_carry >> qexists_tac `fn` >>
  fs[wf_function_def] >> rpt strip_tac >>
  `MEM inst'.inst_opcode [GAS; RETPC_PARAM; ASSIGN; PHI; RET; RETFMP; DRET]`
    by simp[] >>
  drule_all lower_dload_function_supply_retained_location >>
  metis_tac[]
QED

Triviality concretize_positions_carry:
  wf_function fn /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn /\
  fn'.fn_blocks = (concretize_function_with_positions positions fn).fn_blocks ==>
  fn_first_repeat_preds_bounded fn' /\ fn_first_repeat_phis_non_degenerate fn'
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn) /\ !bb. MEM bb fn.fn_blocks ==> bb_well_formed bb`
    by fs[wf_function_def, EVERY_MEM] >>
  `fn_labels fn' = fn_labels fn` by
    (qspec_then `positions` mp_tac (Q.GEN `p` concretize_positions_labels) >>
     simp[fn_labels_def] >> metis_tac[]) >>
  `fn_cfg_edge fn' = fn_cfg_edge fn` by
    (irule cfg_blocks_edges >>
     simp[concretize_positions_blocks, MAP_MAP_o, combinTheory.o_DEF,
          concretize_positions_block_label, MAP_EQ_f] >>
     simp[concretize_positions_map_succs]) >>
  irule fn_first_repeat_carry >> qexists_tac `fn` >>
  simp[concretize_positions_blocks, block_map_transform_def,
       MEM_MAP, concretize_positions_phi, PULL_EXISTS] >>
  metis_tac[concretize_positions_phi]
QED

Theorem concretize_memloc_first_repeat_carry:
  wf_function fn /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn /\
  concretize_function_fuel_in_context fuel ctx reserved fn = SOME fn' ==>
  fn_first_repeat_preds_bounded fn' /\ fn_first_repeat_phis_non_degenerate fn'
Proof
  Cases_on `fn_has_static_layout fn` >>
  simp[concretize_function_fuel_in_context_def, AllCaseEqs()] >> strip_tac >>
  gvs[] >>
  irule concretize_positions_carry >>
  (qexistsl [`fn`, `layout.cl_positions`] >>
   simp[apply_context_concretize_layout_def, apply_concretize_layout_def])
QED

Triviality strip_fmp_carry:
  wf_function fn /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn ==>
  fn_first_repeat_preds_bounded (strip_dalloca_restores fn) /\
  fn_first_repeat_phis_non_degenerate (strip_dalloca_restores fn)
Proof
  strip_tac >>
  drule fmp_strip_cfg >> strip_tac >>
  irule fn_first_repeat_carry >> qexists_tac `fn` >>
  fs[wf_function_def] >>
  simp[strip_dalloca_restores_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF,
       MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  metis_tac[]
QED

Triviality fmp_carry:
  wf_function fn /\ first_block_no_phi fn /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn /\
  fmp_lower_function ctx s fn = SOME (fn',s') ==>
  fn_first_repeat_preds_bounded fn' /\ fn_first_repeat_phis_non_degenerate fn'
Proof
  strip_tac >>
  drule fmp_lower_function_preserves_labels >> strip_tac >>
  drule_all fmp_lower_function_blocks_well_formed >> strip_tac >>
  drule fmp_lower_function_preserves_successors >> strip_tac >>
  irule fn_first_repeat_carry >> qexists_tac `fn` >>
  fs[wf_function_def, EVERY_MEM] >> reverse conj_tac
  >- (simp[fn_cfg_edge_def, PULL_EXISTS] >> rpt strip_tac >>
      rename1 `MEM output fn'.fn_blocks` >>
      rename1 `MEM dst (bb_succs output)` >>
      `bb_well_formed output` by metis_tac[] >>
      `MEM dst (FLAT (MAP get_successors output.bb_instructions))` by
        metis_tac[bb_well_formed_successors_mem] >>
      `MEM (output.bb_label, FLAT (MAP get_successors output.bb_instructions))
          (MAP (\bb. (bb.bb_label,FLAT (MAP get_successors bb.bb_instructions)))
            fn.fn_blocks)` by
        (qpat_x_assum `MAP _ fn'.fn_blocks = _` (SUBST1_TAC o GSYM) >>
         simp[MEM_MAP] >> metis_tac[]) >>
      gvs[MEM_MAP] >> metis_tac[bb_well_formed_successors_mem]) >>
  rpt strip_tac >> drule_all fmp_lower_function_phi_location >> metis_tac[]
QED

Theorem fmp_lowering_first_repeat_carry:
  wf_function fn /\ first_block_no_phi fn /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn /\
  fmp_lower_function_with_restores ctx s fn = SOME (fn',s') ==>
  fn_first_repeat_preds_bounded fn' /\ fn_first_repeat_phis_non_degenerate fn'
Proof
  strip_tac >> drule fmp_lower_function_with_restores_strip >> strip_tac >>
  irule fmp_carry >>
  qexistsl [`strip_ctx_dalloca_restores ctx`, `strip_dalloca_restores fn`, `s`, `s'`] >>
  simp[fmp_strip_wf_function, fmp_strip_first_block_no_phi] >>
  metis_tac[strip_fmp_carry]
QED
