Theory o2ScfgOpcodeAbsenceMemMerge
Ancestors
  makeSsaCurrentProps
  venomInst unitShapeDefs ctxLookupAgreeHelpers
  mmTransform mmTransformSupply mmScan list rich_list pair

Overload opcode_absent[local] = ``\excluded is. EVERY (\i. i.inst_opcode <> excluded) is``
Overload blocks_opcode_absent[local] = ``\excluded bbs. EVERY (\bb. opcode_absent excluded bb.bb_instructions) bbs``

Triviality mm_apply_inst_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  i.inst_opcode <> excluded ==> opcode_absent excluded (FST (apply_groups_inst_supply mode [] reps s i))
Proof
  strip_tac >> Cases_on `mode` >>
  simp[apply_groups_inst_supply_def, mk_bulk_copy_inst_def, mk_load_inst_def,
       mk_mstore_from_load_def, mode_load_opcode_def, mode_copy_opcode_def] >>
  rpt CASE_TAC >> gvs[]
QED

Triviality mm_memzero_inst_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  i.inst_opcode <> excluded ==>
  opcode_absent excluded (FST (apply_memzero_inst_supply nops reps s i))
Proof
  strip_tac >>
  simp[apply_memzero_inst_supply_def, mk_nop_from_def,
       mk_zero_store_inst_def, mk_memzero_calldatacopy_def] >>
  rpt CASE_TAC >> gvs[]
QED

Triviality mm_memzero_flat_opcode_absence:
  !is s. (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\ opcode_absent excluded is ==>
    opcode_absent excluded (FST (mm_flat_map_supply (apply_memzero_inst_supply nops reps) s is))
Proof
  Induct >> simp[mm_flat_map_supply_def] >> rpt strip_tac >>
  Cases_on `apply_memzero_inst_supply nops reps s h` >>
  rename1 `apply_memzero_inst_supply nops reps s h = (out,s1)` >>
  Cases_on `mm_flat_map_supply (apply_memzero_inst_supply nops reps) s1 is` >>
  fs[EVERY_APPEND] >> metis_tac[mm_memzero_inst_opcode_absence, FST]
QED

Triviality mm_memzero_block_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  opcode_absent excluded bb.bb_instructions ==>
  opcode_absent excluded (FST (transform_block_memzero_supply dfg s bb)).bb_instructions
Proof
  simp[transform_block_memzero_supply_def] >>
  pairarg_tac >> simp[] >> CASE_TAC >> gvs[] >>
  metis_tac[mm_memzero_flat_opcode_absence, FST]
QED

Triviality mm_copy_group_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  opcode_absent excluded (FST acc) ==>
  opcode_absent excluded (FST (mm_apply_copy_group
    (\m reps. apply_groups_inst_supply m [] reps) mode acc cg))
Proof
  PairCases_on `acc` >> simp[mm_apply_copy_group_def] >>
  Cases_on `FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE acc0)` >> simp[] >>
  rename1 `FIND _ _ = SOME rep` >>
  pairarg_tac >> simp[] >> strip_tac >>
  `rep.inst_opcode <> excluded` by
    (drule FIND_MEM >> simp[MEM_REVERSE] >> fs[EVERY_MEM] >> metis_tac[]) >>
  `opcode_absent excluded replacement` by metis_tac[mm_apply_inst_opcode_absence, FST] >>
  simp[EVERY_MEM, MEM_FLAT, MEM_MAP] >> rpt strip_tac >> gvs[] >>
  rename1 `MEM i (if j.inst_id = rep.inst_id then replacement else _)` >>
  Cases_on `j.inst_id = rep.inst_id` >> gvs[EVERY_MEM] >>
  Cases_on `MEM j.inst_id (nop_ids_of_group
    (mm_replace_dfg_insts acc1 [rep] replacement) mode acc0 cg)` >>
  gvs[mk_nop_from_def] >> metis_tac[]
QED

Triviality mm_mode_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  opcode_absent excluded (FST acc).bb_instructions ==>
  opcode_absent excluded (FST (mm_transform_mode
    (\m reps. apply_groups_inst_supply m [] reps) mode acc)).bb_instructions
Proof
  PairCases_on `acc` >> simp[mm_transform_mode_def] >>
  pairarg_tac >> simp[] >> strip_tac >>
  qabbrev_tac `keeps_opcode = \(a : instruction list # dfg_analysis # ir_supply).
    opcode_absent excluded (FST a)` >>
  `keeps_opcode (FOLDL (mm_apply_copy_group
       (\m reps. apply_groups_inst_supply m [] reps) mode)
       (acc0.bb_instructions,acc1,acc2) (scan_block acc1 mode acc0).ss_flushed)` by
    (irule FOLDL_preserves >> gvs[Abbr `keeps_opcode`, mm_copy_group_opcode_absence]) >>
  gvs[Abbr `keeps_opcode`]
QED

Triviality mm_block_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  opcode_absent excluded bb.bb_instructions ==>
  opcode_absent excluded (FST (transform_block_supply dfg s bb)).bb_instructions
Proof
  simp[transform_block_supply_def, mm_transform_block_def] >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >> strip_tac >>
  `opcode_absent excluded zeroed.bb_instructions` by metis_tac[mm_memzero_block_opcode_absence, FST] >>
  qpat_x_assum `mm_transform_mode _ Mem2Mem _ = _`
    (mp_tac o AP_TERM ``\a:basic_block # dfg_analysis # ir_supply. opcode_absent excluded (FST a).bb_instructions``) >>
  gvs[mm_mode_opcode_absence]
QED

Triviality dload_inst_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  i.inst_opcode <> excluded ==> (transform_dload_inst pairs i).inst_opcode <> excluded
Proof
  rw[transform_dload_inst_def, mk_nop_from_def] >> CASE_TAC >> simp[mk_nop_from_def, mk_dloadbytes_inst_def]
QED

Triviality dload_multi_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  i.inst_opcode <> excluded ==>
  opcode_absent excluded (mm_dload_multi_inst load_id store_id old src dst id var i)
Proof
  rw[mm_dload_multi_inst_def, mk_nop_from_def, mk_dloadbytes_inst_def]
QED

Triviality dload_step_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  blocks_opcode_absent excluded (FST acc).fn_blocks ==>
  blocks_opcode_absent excluded (FST (mm_merge_dload fresh index acc id)).fn_blocks
Proof
  PairCases_on `acc` >> simp[mm_merge_dload_def] >> strip_tac >>
  rpt CASE_TAC >> gvs[EVERY_MAP, combinTheory.o_DEF] >>
  rpt (pairarg_tac >> gvs[EVERY_MAP, combinTheory.o_DEF]) >>
  fs[transform_block_dload_def, EVERY_MAP, combinTheory.o_DEF] >>
  gvs[EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF] >>
  fs[EVERY_MEM] >> metis_tac[dload_inst_opcode_absence, REWRITE_RULE [EVERY_MEM] dload_multi_opcode_absence]
QED

Triviality dload_step_length:
  LENGTH (FST (mm_merge_dload fresh index acc id)).fn_blocks =
  LENGTH (FST acc).fn_blocks
Proof
  PairCases_on `acc` >> simp[mm_merge_dload_def] >>
  rpt CASE_TAC >> gvs[] >> rpt (pairarg_tac >> simp[])
QED

Triviality dload_fold_opcode_absence:
  !ids acc. (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\ blocks_opcode_absent excluded (FST acc).fn_blocks ==>
  blocks_opcode_absent excluded (FST (FOLDL (mm_merge_dload fresh index) acc ids)).fn_blocks /\
  LENGTH (FST (FOLDL (mm_merge_dload fresh index) acc ids)).fn_blocks =
  LENGTH (FST acc).fn_blocks
Proof
  Induct >> simp[] >> gen_tac >> strip_tac >>
  first_x_assum (qspec_then `mm_merge_dload fresh index acc h` mp_tac) >>
  fs[dload_step_opcode_absence, dload_step_length] >>
  metis_tac[dload_step_opcode_absence, dload_step_length]
QED

Triviality dload_fold_result_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  FOLDL (mm_merge_dload fresh index) (f,s) ids = (g,s') /\
  blocks_opcode_absent excluded f.fn_blocks ==>
  blocks_opcode_absent excluded g.fn_blocks /\ LENGTH g.fn_blocks = LENGTH f.fn_blocks
Proof
  strip_tac >> qspecl_then [`ids`, `(f,s)`] mp_tac dload_fold_opcode_absence >>
  gvs[]
QED

Theorem scfg_opcode_absence_mem_merge:
  MEM excluded [MEMTOP; DJMP; ALLOCA] /\
  opcode_absent excluded (fn_insts f) /\ transform_function_supply s f = (g,s') ==>
  opcode_absent excluded (fn_insts g)
Proof
  simp[transform_function_supply_def, transform_function_with_def, fn_insts_def, fn_insts_EVERY_block] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qsuff_tac `blocks_opcode_absent excluded (FST (g,s')).fn_blocks` >- simp[] >>
  qpat_x_assum `FOLDL _ _ _ = _` (SUBST1_TAC o SYM) >>
  qmatch_goalsub_abbrev_tac `FOLDL walk_step initial indices` >>
  qabbrev_tac `keeps_opcode = \(a : ir_function # ir_supply).
    blocks_opcode_absent excluded (FST a).fn_blocks` >>
  `keeps_opcode (FOLDL walk_step initial indices)`
    suffices_by simp[Abbr `keeps_opcode`] >>
  irule FOLDL_preserves >>
  simp[Abbr `keeps_opcode`, Abbr `walk_step`, Abbr `initial`, pairTheory.FORALL_PROD] >>
  rpt gen_tac >> strip_tac >>
  IF_CASES_TAC >> simp[] >>
  pairarg_tac >> gvs[] >> CASE_TAC >> gvs[] >>
  FIRST (map (fn op_tm => drule_all_then strip_assume_tac
    (SIMP_RULE (srw_ss()) [] (Q.INST [`excluded` |-> op_tm] dload_fold_result_opcode_absence)))
    [`MEMTOP`, `DJMP`, `ALLOCA`]) >>
  rename1 `transform_block_supply (dfg_build_function updated) st' updated.fn_blocks❲x❳ = (bb',s'')` >>
  `x < LENGTH updated.fn_blocks` by fs[] >>
  irule IMP_EVERY_LUPDATE >> simp[] >>
  qpat_x_assum `EVERY _ updated.fn_blocks`
    (mp_tac o Q.SPEC `x` o BETA_RULE o REWRITE_RULE [EVERY_EL]) >>
  simp[] >> strip_tac >>
  MAP_EVERY (fn op_tm => mp_tac (Q.INST [`excluded` |-> op_tm,
    `dfg` |-> `dfg_build_function updated`, `s` |-> `st'`,
    `bb` |-> `EL x updated.fn_blocks`] mm_block_opcode_absence))
    [`MEMTOP`, `DJMP`, `ALLOCA`] >>
  fs[EVERY_EL]
QED
