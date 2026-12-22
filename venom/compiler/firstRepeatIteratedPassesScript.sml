Theory firstRepeatIteratedPasses
Ancestors
  firstRepeatCarry firstRepeatCfg firstRepeatPhi venomWf venomInst
  passTransform passSharedProps passSharedDefs passSimulationProps
  cseTransformProps cseDefs deadStoreElimStructure deadStoreElimDefs
  removeUnusedStructProofs removeUnusedProofs removeUnusedDefs
  While indexedLists list

Triviality map_blocks_first_repeat_carry:
  ALL_DISTINCT (fn_labels fn) /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn /\
  (!bb. MEM bb fn.fn_blocks ==>
     (bt bb).bb_label = bb.bb_label /\
     (!l. MEM l (bb_succs (bt bb)) ==> MEM l (bb_succs bb)) /\
     (!i. MEM i (bt bb).bb_instructions /\ i.inst_opcode = PHI ==>
          MEM i bb.bb_instructions)) ==>
  fn_first_repeat_preds_bounded (function_map_transform bt fn) /\
  fn_first_repeat_phis_non_degenerate (function_map_transform bt fn)
Proof
  strip_tac >> irule fn_first_repeat_carry >> qexists_tac `fn` >>
  simp[fn_labels_def, function_map_transform_def, MAP_MAP_o, combinTheory.o_DEF,
       fn_cfg_edge_def, MEM_MAP, PULL_EXISTS] >>
  rpt conj_tac >- metis_tac[] >- metis_tac[] >>
  irule MAP_CONG >> simp[] >> metis_tac[]
QED

Theorem clear_nops_first_repeat_carry:
  wf_function fn /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn ==>
  fn_first_repeat_preds_bounded (clear_nops_function fn) /\
  fn_first_repeat_phis_non_degenerate (clear_nops_function fn)
Proof
  strip_tac >>
  PURE_REWRITE_TAC [clear_nops_function_def, GSYM function_map_transform_def] >>
  irule map_blocks_first_repeat_carry >> fs[wf_function_def] >>
  rpt strip_tac >> gvs[clear_nops_block_def, MEM_FILTER] >>
  `bb_well_formed bb` by metis_tac[] >> drule clear_nops_succs >> rw[clear_nops_block_def] >> fs[]
QED

Triviality owhile_first_repeat_carry:
  wf_function fn /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn /\
  (!x. wf_function x /\ fn_first_repeat_preds_bounded x /\
       fn_first_repeat_phis_non_degenerate x /\ keep_going x ==>
       wf_function (advance x) /\ fn_first_repeat_preds_bounded (advance x) /\
       fn_first_repeat_phis_non_degenerate (advance x)) /\
  OWHILE keep_going advance fn = SOME fn' ==>
  wf_function fn' /\ fn_first_repeat_preds_bounded fn' /\
  fn_first_repeat_phis_non_degenerate fn'
Proof
  strip_tac >>
  qspecl_then [`keep_going`, `advance`, `fn`] mp_tac
    (OWHILE_INV_IND |> INST_TYPE [alpha |-> ``:ir_function``]
      |> Q.INST [`P` |-> `\f. wf_function f /\ fn_first_repeat_preds_bounded f /\
          fn_first_repeat_phis_non_degenerate f`]) >>
  simp[] >> metis_tac[]
QED

Triviality cse_single_pass_first_repeat:
  wf_function fn /\ fn_first_repeat_preds_bounded fn /\
  fn_first_repeat_phis_non_degenerate fn ==>
  wf_function (cse_single_pass cutoff fn) /\
  fn_first_repeat_preds_bounded (cse_single_pass cutoff fn) /\
  fn_first_repeat_phis_non_degenerate (cse_single_pass cutoff fn)
Proof
  strip_tac >> simp[cse_single_pass_preserves_wf_function] >>
  Cases_on `avail_analyze fn` >> simp[cse_single_pass_def] >>
  irule map_blocks_first_repeat_carry >> fs[wf_function_def] >>
  simp[cse_block_transform_succs, cse_block_transform_def, MEM_MAP, PULL_EXISTS,
       cse_inst_control_shape] >>
  rpt strip_tac >> drule (cj 1 cse_inst_control_shape) >> simp[]
QED

Theorem cse_first_repeat_carry:
  wf_function fn /\ fn_first_repeat_preds_bounded fn /\
  fn_first_repeat_phis_non_degenerate fn ==>
  fn_first_repeat_preds_bounded (cse_function cutoff fn) /\
  fn_first_repeat_phis_non_degenerate (cse_function cutoff fn)
Proof
  strip_tac >> Cases_on `cse_iterate cutoff fn` >>
  simp[cse_function_def] >> irule clear_nops_first_repeat_carry >> simp[] >>
  `wf_function x /\ fn_first_repeat_preds_bounded x /\
    fn_first_repeat_phis_non_degenerate x` suffices_by simp[] >>
  irule owhile_first_repeat_carry >> fs[cse_iterate_def] >>
  goal_assum (drule_at Any) >> simp[] >>
  metis_tac[cse_single_pass_first_repeat]
QED

Triviality dse_single_pass_first_repeat:
  wf_function fn /\ fn_first_repeat_preds_bounded fn /\
  fn_first_repeat_phis_non_degenerate fn ==>
  wf_function (dse_single_pass dead_ids space fn) /\
  fn_first_repeat_preds_bounded (dse_single_pass dead_ids space fn) /\
  fn_first_repeat_phis_non_degenerate (dse_single_pass dead_ids space fn)
Proof
  strip_tac >> simp[dse_single_pass_preserves_wf, dse_single_pass_def] >>
  irule map_blocks_first_repeat_carry >> fs[wf_function_def] >>
  simp[block_map_transform_def] >> rpt strip_tac
  >- (`bb_succs (bb with bb_instructions := MAP (dse_inst dead_ids space) bb.bb_instructions) =
        bb_succs bb` by
        (ONCE_REWRITE_TAC [GSYM MAPi_EQ_MAP] >> irule mapi_transform_bb_succs >>
         simp[dse_inst_is_terminator] >> rw[dse_inst_def] >>
         metis_tac[memory_def_opcode_not_terminator]) >>
      fs[]) >>
  simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  gvs[MEM_MAP, dse_inst_def] >> BasicProvers.TOP_CASE_TAC >> gvs[mk_nop_inst_def]
QED

Theorem dse_first_repeat_carry:
  wf_function fn /\ fn_first_repeat_preds_bounded fn /\
  fn_first_repeat_phis_non_degenerate fn ==>
  fn_first_repeat_preds_bounded (dse_function_space analysis space fn) /\
  fn_first_repeat_phis_non_degenerate (dse_function_space analysis space fn)
Proof
  strip_tac >> Cases_on `dse_iterate (analysis space) space fn` >>
  simp[dse_function_space_def] >> irule clear_nops_first_repeat_carry >> simp[] >>
  `wf_function x /\ fn_first_repeat_preds_bounded x /\
    fn_first_repeat_phis_non_degenerate x` suffices_by simp[] >>
  irule owhile_first_repeat_carry >> fs[dse_iterate_def] >>
  goal_assum (drule_at Any) >> simp[] >>
  metis_tac[dse_single_pass_first_repeat]
QED

Triviality remove_unused_clean_block_succs:
  bb_well_formed bb ==>
  bb_succs (clear_nops_block (remove_unused_block lr bb)) = bb_succs bb
Proof
  strip_tac >> fs[bb_well_formed_def] >>
  qabbrev_tac `insts = (remove_unused_block lr bb).bb_instructions` >>
  `insts <> [] /\ LAST insts = LAST bb.bb_instructions` by
    (fs[Abbr `insts`, remove_unused_block_def, last_mapi, remove_unused_inst_def,
        is_removable_def] >> Cases_on `bb.bb_instructions` >> gvs[MAPi_def]) >>
  `(LAST insts).inst_opcode <> NOP` by metis_tac[EVAL ``is_terminator NOP``] >>
  `FILTER (\i. i.inst_opcode <> NOP) insts =
    FILTER (\i. i.inst_opcode <> NOP) (FRONT insts) ++ [LAST insts]` by
    (`FRONT insts ++ [LAST insts] = insts` by fs[APPEND_FRONT_LAST] >>
     pop_assum (CONV_TAC o LAND_CONV o RAND_CONV o REWR_CONV o SYM) >>
     simp[FILTER_APPEND_DISTRIB]) >>
  simp[clear_nops_block_def, bb_succs_def] >>
  qpat_assum `Abbrev (insts = _)`
    (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on `bb.bb_instructions` >> gvs[] >>
  Cases_on `FILTER (\i. i.inst_opcode <> NOP) (FRONT insts)` >> simp[LAST_CONS_cond]
QED

Triviality remove_unused_single_pass_first_repeat:
  wf_function fn /\ fn_first_repeat_preds_bounded fn /\
  fn_first_repeat_phis_non_degenerate fn ==>
  wf_function (remove_unused_single_pass fn) /\
  fn_first_repeat_preds_bounded (remove_unused_single_pass fn) /\
  fn_first_repeat_phis_non_degenerate (remove_unused_single_pass fn)
Proof
  strip_tac >>
  `wf_function (remove_unused_single_pass fn)` by
    simp[remove_unused_single_pass_instance, rusp_preserves_wf_function] >>
  simp[remove_unused_single_pass_def, clear_nops_function_def,
       function_map_transform_def, MAP_MAP_o, combinTheory.o_DEF] >>
  PURE_REWRITE_TAC [GSYM function_map_transform_def] >>
  irule map_blocks_first_repeat_carry >> fs[wf_function_def] >>
  rpt strip_tac
  >- simp[clear_nops_block_def, remove_unused_block_def]
  >- metis_tac[remove_unused_clean_block_succs] >>
  gvs[clear_nops_block_def, remove_unused_block_def, MEM_FILTER, MEM_MAPi] >>
  gvs[remove_unused_inst_def] >> rpt IF_CASES_TAC >> gvs[mk_nop_inst_def, EL_MEM]
QED

Theorem remove_unused_first_repeat_carry:
  wf_function fn /\ fn_first_repeat_preds_bounded fn /\
  fn_first_repeat_phis_non_degenerate fn ==>
  fn_first_repeat_preds_bounded (remove_unused_function fn) /\
  fn_first_repeat_phis_non_degenerate (remove_unused_function fn)
Proof
  strip_tac >> Cases_on `remove_unused_iterate fn` >>
  simp[remove_unused_function_def] >>
  `wf_function x /\ fn_first_repeat_preds_bounded x /\
    fn_first_repeat_phis_non_degenerate x` suffices_by simp[] >>
  irule owhile_first_repeat_carry >> fs[remove_unused_iterate_def] >>
  goal_assum (drule_at Any) >> simp[] >>
  metis_tac[remove_unused_single_pass_first_repeat]
QED
