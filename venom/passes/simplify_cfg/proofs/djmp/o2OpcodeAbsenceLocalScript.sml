Theory o2OpcodeAbsenceLocal
Ancestors
  venomInst unitShapeDefs ctxLookupAgreeHelpers
  cseDefs passSharedDefs passSharedProps passTransform
  rtaDefs rtaSupplyProofs branchOptDefs lowerDloadDefs assertCombinerDefs
  list rich_list indexedLists pair While

Overload opcode_absent[local] = ``\excluded is. EVERY (\i. i.inst_opcode <> excluded) is``
Overload blocks_opcode_absent[local] = ``\excluded bbs. EVERY (\bb. opcode_absent excluded bb.bb_instructions) bbs``

Triviality o2_cse_inst_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  i.inst_opcode <> excluded ==> (cse_inst cutoff ids dfg snapshot i).inst_opcode <> excluded
Proof
  rw[cse_inst_def] >> rpt CASE_TAC >>
  gvs[mk_assign_inst_def, mk_nop_inst_def]
QED

Triviality o2_cse_single_pass_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  opcode_absent excluded (fn_insts f) ==> opcode_absent excluded (fn_insts (cse_single_pass cutoff f))
Proof
  Cases_on `avail_analyze f` >> simp[cse_single_pass_def] >>
  simp[fn_insts_def, fn_insts_EVERY_block, function_map_transform_def,
       cse_block_transform_def, EVERY_MAP, combinTheory.o_DEF] >>
  simp[EVERY_MEM] >> metis_tac[o2_cse_inst_opcode_absence]
QED

Theorem o2_opcode_absence_cse:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  opcode_absent excluded (fn_insts f) ==> opcode_absent excluded (fn_insts (cse_function cutoff f))
Proof
  disch_then (CONJUNCTS_THEN assume_tac) >> simp[cse_function_def] >> CASE_TAC >> simp[] >>
  `!g. opcode_absent excluded (fn_insts g) ==>
       opcode_absent excluded (fn_insts (clear_nops_function g))` by
    (simp[EVERY_MEM] >> metis_tac[clear_nops_fn_insts_subset]) >>
  first_x_assum irule >>
  qpat_x_assum `cse_iterate _ _ = _` mp_tac >>
  simp[cse_iterate_def] >>
  qid_spec_tac `x` >>
  ho_match_mp_tac (GEN_ALL OWHILE_INV_IND) >>
  fs[o2_cse_single_pass_opcode_absence]
QED

Triviality o2_branch_block_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  opcode_absent excluded bb.bb_instructions ==>
  opcode_absent excluded (FST (branch_opt_block_supply dfg live s bb)).bb_instructions
Proof
  strip_tac >>
  simp[branch_opt_block_supply_def] >> rpt IF_CASES_TAC >> simp[] >>
  rpt CASE_TAC >>
  fs[EVERY_APPEND, EVERY_MEM, mk_inst_def] >> rpt strip_tac >> gvs[] >> metis_tac[MEM_FRONT_NOT_NIL, NULL_EQ_NIL]
QED

Triviality o2_branch_blocks_opcode_absence:
  !bbs s. (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\ blocks_opcode_absent excluded bbs ==>
  blocks_opcode_absent excluded (FST (branch_opt_blocks_supply dfg live s bbs))
Proof
  Induct >> simp[branch_opt_blocks_supply_def] >> rpt strip_tac >>
  Cases_on `branch_opt_block_supply dfg live s h` >>
  rename1 `branch_opt_block_supply dfg live s h = (bb,s1)` >>
  Cases_on `branch_opt_blocks_supply dfg live s1 bbs` >>
  fs[] >> metis_tac[o2_branch_block_opcode_absence, FST]
QED

Theorem o2_opcode_absence_branch:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  opcode_absent excluded (fn_insts f) /\ branch_opt_function_supply live s f = (g,s') ==>
  opcode_absent excluded (fn_insts g)
Proof
  simp[branch_opt_function_supply_def, AllCaseEqs()] >> strip_tac >>
  gvs[fn_insts_def, fn_insts_EVERY_block] >>
  metis_tac[o2_branch_blocks_opcode_absence, FST]
QED

Triviality o2_ac_merge_inst_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  i.inst_opcode <> excluded ==>
  opcode_absent excluded (FST (SND (ac_merge_inst candidates mp s i)))
Proof
  strip_tac >> simp[ac_merge_inst_def] >>
  rpt CASE_TAC >> gvs[mk_inst_def]
QED

Triviality o2_ac_merge_insts_opcode_absence:
  !is mp s. (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\ opcode_absent excluded is ==> opcode_absent excluded (FST (ac_merge_insts candidates mp s is))
Proof
  Induct >> simp[ac_merge_insts_def] >> rpt strip_tac >>
  Cases_on `ac_merge_inst candidates mp s h` >>
  rename1 `ac_merge_inst candidates mp s h = (mp1,res)` >> Cases_on `res` >>
  rename1 `ac_merge_inst candidates mp s h = (mp1,out,s1)` >>
  Cases_on `ac_merge_insts candidates mp1 s1 is` >>
  fs[EVERY_APPEND] >> metis_tac[o2_ac_merge_inst_opcode_absence, FST, SND]
QED

Triviality o2_ac_blocks_opcode_absence:
  !bbs s. (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\ blocks_opcode_absent excluded bbs ==>
  blocks_opcode_absent excluded (FST (ac_transform_blocks dfg s bbs))
Proof
  Induct >> simp[ac_transform_blocks_def] >> rpt strip_tac >>
  Cases_on `ac_transform_block dfg s h` >>
  rename1 `ac_transform_block dfg s h = (bb,s1)` >>
  Cases_on `ac_transform_blocks dfg s1 bbs` >>
  fs[] >>
  qpat_x_assum `ac_transform_block _ _ _ = _` mp_tac >>
  simp[ac_transform_block_def, AllCaseEqs()] >> strip_tac >>
  gvs[] >> metis_tac[o2_ac_merge_insts_opcode_absence, FST]
QED

Theorem o2_opcode_absence_assert_combiner:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  opcode_absent excluded (fn_insts f) /\ ac_transform_function s f = (g,s') ==>
  opcode_absent excluded (fn_insts g)
Proof
  simp[ac_transform_function_def, AllCaseEqs()] >> strip_tac >>
  gvs[fn_insts_def, fn_insts_EVERY_block] >>
  metis_tac[o2_ac_blocks_opcode_absence, FST]
QED
