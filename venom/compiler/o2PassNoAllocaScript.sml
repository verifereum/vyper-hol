Theory o2PassNoAlloca
Ancestors
  o1PassContract venomPassSchedule venomPassDispatcher venomInst
  venomOpcodeAbsence venomFnInstsProofs ctxLookupAgreeHelpers list indexedLists
  fmpStepBridge fmpStepRestrictions fmpRestoreEraseProps
  o1MakeSsaFormats simplifyCfgInvariant sccpDefs
  passTransform passSharedDefs
  mmSupplyWalkWfProofs mmSupplyWfProofs mmTransformSupply mmTransform mmScan
Libs
  pairLib

Theorem fmp_fn_pass_step_no_alloca:
  fn_pass_step rp (CFP_Simple VP_FmpLowering) observed s fn out /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts out.fpo_function)
Proof
  strip_tac >> drule fmp_fn_pass_step_result >> strip_tac >>
  irule fmp_lower_function_no_alloca >>
  goal_assum (drule_at Any) >>
  fs[strip_dalloca_restores_insts, EVERY_MEM, MEM_FILTER]
QED

Theorem make_ssa_fn_pass_step_no_alloca:
  fn_pass_step rp (CFP_Simple VP_MakeSSA) observed s fn out /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts out.fpo_function)
Proof
  simp[fn_pass_step_def, AllCaseEqs(), fn_insts_def, fn_insts_EVERY_block] >>
  strip_tac >> gvs[] >>
  irule (BETA_RULE (Q.INST [`P` |-> `\lbl op. op <> ALLOCA`]
    make_ssa_current_fn_opcodes)) >>
  simp[] >> metis_tac[]
QED

Theorem phi_elim_fn_pass_step_no_alloca:
  fn_pass_step rp (CFP_Simple VP_PhiElimination) observed s fn out /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts out.fpo_function)
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  strip_tac >> gvs[] >>
  irule insts_opcode_absence_from_origin >>
  qexistsl_tac [`[ASSIGN]`, `fn_insts fn`] >> simp[] >>
  simp[fn_insts_def, fn_insts_blocks_flat, phiTransformTheory.transform_function_def,
       phiTransformTheory.transform_block_def, phiTransformTheory.transform_insts_def,
       MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  rpt strip_tac >> gvs[phiTransformTheory.transform_inst_def, AllCaseEqs()] >>
  metis_tac[]
QED

Triviality sccp_inst_opcode_origin:
  MEM (sccp_inst vals i).inst_opcode [i.inst_opcode; JMP; NOP]
Proof
  simp[sccp_inst_def] >> rpt (COND_CASES_TAC >> simp[]) >>
  rpt CASE_TAC >> simp[mk_nop_inst_def]
QED

Triviality sccp_function_opcode_origin:
  sccp_function fn = SOME fn' /\ MEM j (fn_insts fn') ==>
  MEM j.inst_opcode [JMP; NOP] \/
  ?i. MEM i (fn_insts fn) /\ j.inst_opcode = i.inst_opcode
Proof
  simp[sccp_function_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  fs[fn_insts_def, fn_insts_blocks_flat, analysis_function_transform_def,
     function_map_transform_def, analysis_block_transform_def,
     MEM_FLAT, MEM_MAP, MEM_MAPi, PULL_EXISTS] >>
  gvs[] >>
  qmatch_goalsub_rename_tac `EL n bb.bb_instructions` >>
  Cases_on `(df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label n).sl_executable` >>
  gvs[] >> metis_tac[SIMP_RULE std_ss [MEM] sccp_inst_opcode_origin, EL_MEM]
QED

Theorem sccp_fn_pass_step_no_alloca:
  fn_pass_step rp (CFP_Simple VP_SCCP) observed s fn out /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts out.fpo_function)
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  irule insts_opcode_absence_from_origin >>
  qexistsl_tac [`[JMP; NOP]`, `fn_insts fn`] >>
  simp[] >> rpt strip_tac >> drule_all sccp_function_opcode_origin >> simp[]
QED

Theorem simplify_cfg_fn_pass_step_no_alloca:
  fn_pass_step rp (CFP_Simple VP_SimplifyCFG) observed s fn out /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts out.fpo_function)
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode <> ALLOCA)
     (fn_insts (FST (simplify_cfg_fn_with_labels fn)))` by
    (irule (BETA_RULE (Q.INST [`R` |-> `\op. op <> ALLOCA`]
       simplify_cfg_fn_with_labels_opcodes)) >> simp[]) >>
  gvs[fn_pass_step_def, AllCaseEqs()]
QED

Triviality mm_memzero_block_no_alloca:
  transform_block_memzero_supply dfg s bb = (cc,t) /\
  EVERY (\i. i.inst_opcode <> ALLOCA) bb.bb_instructions ==>
  EVERY (\i. i.inst_opcode <> ALLOCA) cc.bb_instructions
Proof
  simp[transform_block_memzero_supply_def] >>
  pairarg_tac >> simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule_at (Pat `mm_flat_map_supply _ _ _ = _`) mm_flat_map_supply_every >>
  simp[] >> disch_then irule >>
  simp[apply_memzero_inst_supply_def, AllCaseEqs(), mk_nop_from_def,
       mk_zero_store_inst_def, mk_memzero_calldatacopy_def] >>
  rpt strip_tac >> gvs[]
QED

Triviality mm_mode_block_no_alloca:
  transform_block_mode_supply dfg mode s bb = (cc,t) /\
  EVERY (\i. i.inst_opcode <> ALLOCA) bb.bb_instructions ==>
  EVERY (\i. i.inst_opcode <> ALLOCA) cc.bb_instructions
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST [`P` |-> `\i. i.inst_opcode <> ALLOCA`]
    transform_block_mode_supply_every)) >> conj_tac
  >- simp[mk_nop_from_def] >>
  qexistsl_tac [`bb`, `dfg`, `mode`, `s`, `t`] >>
  simp[mk_nop_from_def, apply_groups_inst_supply_def, AllCaseEqs()] >>
  rpt strip_tac >>
  gvs[mk_bulk_copy_inst_def, mk_load_inst_def, mk_mstore_from_load_def,
      mode_load_opcode_def, mode_copy_opcode_def] >>
  Cases_on `mode` >> simp[mode_load_opcode_def, mode_copy_opcode_def]
QED

Triviality mm_fold_modes_no_alloca:
  EVERY (\i. i.inst_opcode <> ALLOCA) (FST init).bb_instructions ==>
  EVERY (\i. i.inst_opcode <> ALLOCA)
    (FST (FOLDL (\acc mode. mm_transform_mode
      (\m reps. apply_groups_inst_supply m [] reps) mode acc) init modes)).bb_instructions
Proof
  qid_spec_tac `init` >> Induct_on `modes` >> simp[] >>
  rpt strip_tac >>
  qmatch_goalsub_rename_tac `mm_transform_mode _ mode init` >>
  qpat_x_assum `!init. _` (qspec_then
    `mm_transform_mode (\m reps. apply_groups_inst_supply m [] reps) mode init` irule) >>
  PairCases_on `init` >> gvs[] >>
  qmatch_goalsub_rename_tac `mm_transform_mode _ mode (bb,dfg,s)` >>
  Cases_on `mm_transform_mode (\m reps. apply_groups_inst_supply m [] reps)
    mode (bb,dfg,s)` >>
  rename1 `mm_transform_mode _ _ _ = (out,tail)` >> Cases_on `tail` >>
  rename1 `mm_transform_mode _ _ _ = (out,g,t)` >> gvs[] >>
  `transform_block_mode_supply dfg mode s bb = (out,t)` by
    simp[transform_block_mode_supply_def] >>
  metis_tac[mm_mode_block_no_alloca]
QED

Triviality mm_function_fold_no_alloca:
  (!current id. EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (FST current)) ==>
    EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (FST (advance current id)))) ==>
  !ids current. EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (FST current)) ==>
    EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (FST (FOLDL advance current ids)))
Proof
  strip_tac >> Induct >> simp[]
QED

Triviality mm_supply_block_no_alloca:
  transform_block_supply dfg s bb = (cc,t) /\
  EVERY (\i. i.inst_opcode <> ALLOCA) bb.bb_instructions ==>
  EVERY (\i. i.inst_opcode <> ALLOCA) cc.bb_instructions
Proof
  simp[transform_block_supply_def, mm_transform_block_def, Excl "FOLDL"] >>
  pairarg_tac >> simp[Excl "FOLDL"] >> pairarg_tac >>
  simp[Excl "FOLDL"] >> strip_tac >> gvs[Excl "FOLDL"] >>
  drule_all mm_memzero_block_no_alloca >> strip_tac >>
  qpat_x_assum `FOLDL _ _ _ = _` (SUBST1_TAC o
    SIMP_RULE pure_ss [pairTheory.FST] o GSYM o
    AP_TERM ``FST : basic_block # dfg_analysis # ir_supply -> basic_block``) >>
  irule mm_fold_modes_no_alloca >> simp[]
QED

Triviality mm_dload_single_no_alloca:
  EVERY (\i. i.inst_opcode <> ALLOCA) bb.bb_instructions ==>
  EVERY (\i. i.inst_opcode <> ALLOCA) (transform_block_dload pairs bb).bb_instructions
Proof
  simp[transform_block_dload_def, EVERY_MAP] >>
  simp[EVERY_MEM] >> disch_tac >> gen_tac >> disch_tac >> res_tac >>
  simp[transform_dload_inst_def] >> rpt CASE_TAC >>
  gvs[mk_nop_from_def, mk_dloadbytes_inst_def]
QED

Triviality mm_dload_multi_no_alloca:
  EVERY (\i. i.inst_opcode <> ALLOCA) bb.bb_instructions ==>
  EVERY (\i. i.inst_opcode <> ALLOCA)
    (FLAT (MAP (mm_dload_multi_inst did sid old src dst id var) bb.bb_instructions))
Proof
  simp[EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF] >>
  simp[Once EVERY_MEM] >> simp[Once EVERY_MEM] >>
  disch_tac >> gen_tac >> disch_tac >> res_tac >>
  simp[mm_dload_multi_inst_def] >> rpt COND_CASES_TAC >>
  simp[mk_nop_from_def, mk_dloadbytes_inst_def]
QED

Triviality mm_merge_dload_no_alloca:
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (FST current)) ==>
  EVERY (\i. i.inst_opcode <> ALLOCA)
    (fn_insts (FST (mm_merge_dload fresh index current id)))
Proof
  PairCases_on `current` >>
  rename1 `mm_merge_dload _ _ (func,st) _` >> simp[mm_merge_dload_def] >>
  Cases_on `dfg_get_inst_by_id (dfg_build_function func) id` >> simp[] >>
  rename1 `dfg_get_inst_by_id _ _ = SOME inst` >>
  Cases_on `find_dload_mstore_pair (dfg_build_function func) inst`
  >- (simp[] >> rpt CASE_TAC >> simp[] >>
      pairarg_tac >>
      gvs[fn_insts_def, fn_insts_EVERY_block, EVERY_MAP] >>
      disch_tac >> simp[Once EVERY_MEM] >> rpt strip_tac >>
      irule mm_dload_multi_no_alloca >> fs[EVERY_MEM] >> metis_tac[]) >>
  simp[fn_insts_def, fn_insts_EVERY_block, EVERY_MAP] >>
  disch_tac >> simp[Once EVERY_MEM] >> rpt strip_tac >>
  irule mm_dload_single_no_alloca >> fs[EVERY_MEM] >> metis_tac[]
QED

Triviality mm_supply_step_no_alloca:
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (FST current)) ==>
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (FST (supply_step current n)))
Proof
  PairCases_on `current` >> simp[supply_step_def] >>
  IF_CASES_TAC >> simp[] >>
  pairarg_tac >> simp[] >>
  rename1 `FOLDL (mm_merge_dload _ _) _ _ = (updated,s1)` >>
  Cases_on `transform_block_supply (dfg_build_function updated) s1
    (EL n updated.fn_blocks)` >>
  rename1 `transform_block_supply _ _ _ = (cc,t)` >> simp[] >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts updated)` by
    (qpat_x_assum `FOLDL _ _ _ = _` (SUBST1_TAC o
       SIMP_RULE pure_ss [pairTheory.FST] o GSYM o
       AP_TERM ``FST : ir_function # ir_supply -> ir_function``) >>
     irule mm_function_fold_no_alloca >> simp[mm_merge_dload_no_alloca]) >>
  fs[fn_insts_def, fn_insts_EVERY_block] >>
  simp[Once EVERY_EL, EL_LUPDATE] >> rpt gen_tac >> strip_tac >>
  IF_CASES_TAC >> gvs[EVERY_EL] >>
  drule mm_supply_block_no_alloca >> simp[EVERY_EL]
QED

Theorem mem_merge_fn_pass_step_no_alloca:
  fn_pass_step rp (CFP_MemMerge F) observed s fn out /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts out.fpo_function)
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  fs[transform_function_supply_fold] >>
  qpat_x_assum `FOLDL _ _ _ = _` (SUBST1_TAC o
    SIMP_RULE pure_ss [pairTheory.FST] o GSYM o
    AP_TERM ``FST : ir_function # ir_supply -> ir_function``) >>
  irule mm_function_fold_no_alloca >> simp[mm_supply_step_no_alloca]
QED
