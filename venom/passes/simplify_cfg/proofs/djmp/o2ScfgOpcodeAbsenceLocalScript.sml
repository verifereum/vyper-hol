Theory o2ScfgOpcodeAbsenceLocal
Ancestors
  venomInst unitShapeDefs ctxLookupAgreeHelpers
  cseDefs removeUnusedDefs passSharedDefs passTransform
  rtaDefs rtaSupplyProofs branchOptDefs lowerDloadDefs assertCombinerDefs
  list rich_list indexedLists pair While

Overload opcode_absent[local] = ``\excluded is. EVERY (\i. i.inst_opcode <> excluded) is``
Overload blocks_opcode_absent[local] = ``\excluded bbs. EVERY (\bb. opcode_absent excluded bb.bb_instructions) bbs``

Triviality clear_nops_opcode_absence:
  opcode_absent excluded (fn_insts f) ==> opcode_absent excluded (fn_insts (clear_nops_function f))
Proof
  simp[fn_insts_def, fn_insts_EVERY_block, clear_nops_function_def, clear_nops_block_def,
       function_map_transform_def, EVERY_MAP, combinTheory.o_DEF] >>
  simp[EVERY_MEM, MEM_FILTER] >> metis_tac[]
QED

Triviality cse_inst_opcode_absence:
  excluded <> ASSIGN /\ excluded <> NOP /\
  i.inst_opcode <> excluded ==> (cse_inst cutoff ids dfg snapshot i).inst_opcode <> excluded
Proof
  rw[cse_inst_def] >> rpt CASE_TAC >>
  gvs[mk_assign_inst_def, mk_nop_inst_def]
QED

Triviality cse_single_pass_opcode_absence:
  excluded <> ASSIGN /\ excluded <> NOP /\
  opcode_absent excluded (fn_insts f) ==> opcode_absent excluded (fn_insts (cse_single_pass cutoff f))
Proof
  Cases_on `avail_analyze f` >> simp[cse_single_pass_def] >>
  simp[fn_insts_def, fn_insts_EVERY_block, function_map_transform_def,
       cse_block_transform_def, EVERY_MAP, combinTheory.o_DEF] >>
  simp[EVERY_MEM] >> metis_tac[cse_inst_opcode_absence]
QED

Theorem cse_opcode_absence:
  excluded <> ASSIGN /\ excluded <> NOP /\
  opcode_absent excluded (fn_insts f) ==> opcode_absent excluded (fn_insts (cse_function cutoff f))
Proof
  disch_then (CONJUNCTS_THEN assume_tac) >> simp[cse_function_def] >> CASE_TAC >> simp[] >>
  irule clear_nops_opcode_absence >> simp[] >>
  qpat_x_assum `cse_iterate _ _ = _` mp_tac >>
  simp[cse_iterate_def] >>
  qid_spec_tac `x` >>
  ho_match_mp_tac (GEN_ALL OWHILE_INV_IND) >>
  fs[cse_single_pass_opcode_absence]
QED

Triviality remove_unused_single_pass_opcode_absence:
  excluded <> ASSIGN /\ excluded <> NOP /\
  opcode_absent excluded (fn_insts f) ==> opcode_absent excluded (fn_insts (remove_unused_single_pass f))
Proof
  strip_tac >> simp[remove_unused_single_pass_def] >>
  irule clear_nops_opcode_absence >>
  fs[fn_insts_def, fn_insts_EVERY_block, function_map_transform_def,
     remove_unused_block_def, EVERY_MAP, combinTheory.o_DEF] >>
  fs[EVERY_MEM, MEM_MAPi, PULL_EXISTS] >> rpt strip_tac >>
  qpat_x_assum `_.inst_opcode = excluded` (mp_tac o REWRITE_RULE [remove_unused_inst_def]) >>
  rpt IF_CASES_TAC >> simp[mk_nop_inst_def] >> metis_tac[EL_MEM]
QED

Theorem remove_unused_opcode_absence:
  excluded <> ASSIGN /\ excluded <> NOP /\
  opcode_absent excluded (fn_insts f) ==> opcode_absent excluded (fn_insts (remove_unused_function f))
Proof
  disch_then (CONJUNCTS_THEN assume_tac) >> simp[remove_unused_function_def] >> CASE_TAC >> simp[] >>
  qpat_x_assum `remove_unused_iterate _ = _` mp_tac >>
  simp[remove_unused_iterate_def] >>
  qid_spec_tac `x` >>
  ho_match_mp_tac (GEN_ALL OWHILE_INV_IND) >>
  fs[remove_unused_single_pass_opcode_absence]
QED

Theorem scfg_opcode_absence_cse:
  (excluded = MEMTOP \/ excluded = DJMP) /\
  opcode_absent excluded (fn_insts f) ==> opcode_absent excluded (fn_insts (cse_function cutoff f))
Proof
  strip_tac >> irule cse_opcode_absence >> fs[]
QED

Theorem scfg_opcode_absence_remove_unused:
  (excluded = MEMTOP \/ excluded = DJMP) /\
  opcode_absent excluded (fn_insts f) ==> opcode_absent excluded (fn_insts (remove_unused_function f))
Proof
  strip_tac >> irule remove_unused_opcode_absence >> fs[]
QED

Triviality rta_inst_opcode_origin:
  (excluded = MEMTOP \/ excluded = DJMP) /\
  rta_transform_inst_supply label supply inst = (out,supply') /\
  MEM j out /\ j.inst_opcode = excluded ==> inst.inst_opcode = excluded
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule rta_transform_inst_supply_cases >> strip_tac >>
  gvs[mk_iszero_inst_def, mk_assert_inst_def, mk_jmp_inst_def, mk_inst_def]
QED

Theorem scfg_opcode_absence_revert_to_assert:
  (excluded = MEMTOP \/ excluded = DJMP) /\
  opcode_absent excluded (fn_insts f) /\ rta_transform_function_supply s f = (g,s') ==>
  opcode_absent excluded (fn_insts g)
Proof
  simp[rta_transform_function_supply_def, AllCaseEqs()] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, EVERY_MEM, PULL_EXISTS] >>
  qpat_x_assum `?bbs. _` strip_assume_tac >>
  rpt strip_tac >> rename1 `rta_transform_blocks_supply f s f.fn_blocks = (bbs,s')` >>
  mp_tac (Q.INST [`Q` |-> `\i. i.inst_opcode = excluded`,
    `fn` |-> `f`, `bbs` |-> `f.fn_blocks`, `bbs'` |-> `bbs`, `j` |-> `i`]
    rta_transform_blocks_supply_property_origin) >>
  (impl_tac
   >- (gvs[] >> metis_tac[rta_inst_opcode_origin]) >>
   gvs[fn_insts_def, MEM_fn_insts_blocks_iff, EVERY_MEM, PULL_EXISTS] >> metis_tac[])
QED

Triviality branch_block_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  opcode_absent excluded bb.bb_instructions ==>
  opcode_absent excluded (FST (branch_opt_block_supply dfg live s bb)).bb_instructions
Proof
  strip_tac >>
  simp[branch_opt_block_supply_def] >> rpt IF_CASES_TAC >> simp[] >>
  rpt CASE_TAC >>
  fs[EVERY_APPEND, EVERY_MEM, mk_inst_def] >> rpt strip_tac >> gvs[] >> metis_tac[MEM_FRONT_NOT_NIL, NULL_EQ_NIL]
QED

Triviality branch_blocks_opcode_absence:
  !bbs s. (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\ blocks_opcode_absent excluded bbs ==>
  blocks_opcode_absent excluded (FST (branch_opt_blocks_supply dfg live s bbs))
Proof
  Induct >> simp[branch_opt_blocks_supply_def] >> rpt strip_tac >>
  Cases_on `branch_opt_block_supply dfg live s h` >>
  rename1 `branch_opt_block_supply dfg live s h = (bb,s1)` >>
  Cases_on `branch_opt_blocks_supply dfg live s1 bbs` >>
  fs[] >> metis_tac[branch_block_opcode_absence, FST]
QED

Theorem scfg_opcode_absence_branch:
  MEM excluded [MEMTOP; DJMP; ALLOCA] /\
  opcode_absent excluded (fn_insts f) /\ branch_opt_function_supply live s f = (g,s') ==>
  opcode_absent excluded (fn_insts g)
Proof
  simp[branch_opt_function_supply_def, AllCaseEqs()] >> strip_tac >>
  gvs[fn_insts_def, fn_insts_EVERY_block] >>
  metis_tac[branch_blocks_opcode_absence, FST]
QED

Triviality lower_dload_inst_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP) /\
  i.inst_opcode <> excluded ==> opcode_absent excluded (FST (lower_dload_inst_supply s i))
Proof
  rw[lower_dload_inst_supply_def] >> rpt IF_CASES_TAC >> simp[] >>
  rpt CASE_TAC >> simp[]
QED

Triviality lower_dload_insts_opcode_absence:
  !is s. (excluded = MEMTOP \/ excluded = DJMP) /\ opcode_absent excluded is ==> opcode_absent excluded (FST (lower_dload_insts_supply s is))
Proof
  Induct >> simp[lower_dload_insts_supply_def] >> rpt strip_tac >>
  Cases_on `lower_dload_inst_supply s h` >>
  rename1 `lower_dload_inst_supply s h = (out,s1)` >>
  Cases_on `lower_dload_insts_supply s1 is` >>
  fs[EVERY_APPEND] >> metis_tac[lower_dload_inst_opcode_absence, FST]
QED

Triviality lower_dload_blocks_opcode_absence:
  !bbs s. (excluded = MEMTOP \/ excluded = DJMP) /\ blocks_opcode_absent excluded bbs ==>
  blocks_opcode_absent excluded (FST (lower_dload_blocks_supply s bbs))
Proof
  Induct >> simp[lower_dload_blocks_supply_def] >> rpt strip_tac >>
  Cases_on `lower_dload_block_supply s h` >>
  rename1 `lower_dload_block_supply s h = (bb,s1)` >>
  Cases_on `lower_dload_blocks_supply s1 bbs` >>
  fs[] >>
  qpat_x_assum `lower_dload_block_supply _ _ = _` mp_tac >>
  simp[lower_dload_block_supply_def, AllCaseEqs()] >> strip_tac >>
  gvs[] >> metis_tac[lower_dload_insts_opcode_absence, FST]
QED

Theorem scfg_opcode_absence_lower_dload:
  (excluded = MEMTOP \/ excluded = DJMP) /\
  opcode_absent excluded (fn_insts f) /\ lower_dload_function_supply s f = (g,s') ==>
  opcode_absent excluded (fn_insts g)
Proof
  simp[lower_dload_function_supply_def, AllCaseEqs()] >> strip_tac >>
  gvs[fn_insts_def, fn_insts_EVERY_block] >>
  metis_tac[lower_dload_blocks_opcode_absence, FST]
QED

Triviality ac_merge_inst_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  i.inst_opcode <> excluded ==>
  opcode_absent excluded (FST (SND (ac_merge_inst candidates mp s i)))
Proof
  strip_tac >> simp[ac_merge_inst_def] >>
  rpt CASE_TAC >> gvs[mk_inst_def]
QED

Triviality ac_merge_insts_opcode_absence:
  !is mp s. (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\ opcode_absent excluded is ==> opcode_absent excluded (FST (ac_merge_insts candidates mp s is))
Proof
  Induct >> simp[ac_merge_insts_def] >> rpt strip_tac >>
  Cases_on `ac_merge_inst candidates mp s h` >>
  rename1 `ac_merge_inst candidates mp s h = (mp1,res)` >> Cases_on `res` >>
  rename1 `ac_merge_inst candidates mp s h = (mp1,out,s1)` >>
  Cases_on `ac_merge_insts candidates mp1 s1 is` >>
  fs[EVERY_APPEND] >> metis_tac[ac_merge_inst_opcode_absence, FST, SND]
QED

Triviality ac_blocks_opcode_absence:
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
  gvs[] >> metis_tac[ac_merge_insts_opcode_absence, FST]
QED

Theorem scfg_opcode_absence_assert_combiner:
  MEM excluded [MEMTOP; DJMP; ALLOCA] /\
  opcode_absent excluded (fn_insts f) /\ ac_transform_function s f = (g,s') ==>
  opcode_absent excluded (fn_insts g)
Proof
  simp[ac_transform_function_def, AllCaseEqs()] >> strip_tac >>
  gvs[fn_insts_def, fn_insts_EVERY_block] >>
  metis_tac[ac_blocks_opcode_absence, FST]
QED
