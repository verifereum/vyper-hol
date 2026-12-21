Theory o2OpcodeAbsenceAlgebraic
Ancestors
  venomInst unitShapeDefs ctxLookupAgreeHelpers algebraicOptDefs
  algebraicOptCmpScanProofs passSharedDefs list rich_list alist pair

Overload opcode_absent[local] = ``\excluded is. EVERY (\i. i.inst_opcode <> excluded) is``
Overload blocks_opcode_absent[local] = ``\excluded bbs. EVERY (\bb. opcode_absent excluded bb.bb_instructions) bbs``

Triviality o2_comparator_flip_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  is_comparator op ==> flip_comparison_opcode op <> excluded
Proof
  Cases_on `op` >> rw[is_comparator_def, flip_comparison_opcode_def]
QED

Triviality o2_offset_inst_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  i.inst_opcode <> excluded ==> (ao_handle_offset_inst i).inst_opcode <> excluded
Proof
  rw[ao_handle_offset_inst_def] >> rpt CASE_TAC >> gvs[]
QED

Triviality o2_pre_flip_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  i.inst_opcode <> excluded ==> (ao_pre_flip_inst i).inst_opcode <> excluded
Proof
  rw[ao_pre_flip_inst_def] >> rpt CASE_TAC >>
  fs[o2_comparator_flip_opcode_absence]
QED

Triviality o2_post_flip_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  i.inst_opcode <> excluded ==> (ao_post_flip_inst i).inst_opcode <> excluded
Proof
  rw[ao_post_flip_inst_def] >> rpt CASE_TAC >> gvs[]
QED

Triviality o2_post_flip_cmp_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  i.inst_opcode <> excluded ==> (ao_post_flip_cmp_inst i).inst_opcode <> excluded
Proof
  rw[ao_post_flip_cmp_inst_def] >> rpt CASE_TAC >>
  fs[o2_comparator_flip_opcode_absence]
QED

Triviality o2_post_flip_result_opcode_absence:
  !is. (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\ opcode_absent excluded is ==> opcode_absent excluded (ao_post_flip_result is)
Proof
  recInduct ao_post_flip_result_ind >> simp[ao_post_flip_result_def, SF CONJ_ss] >>
  rw[] >> fs[o2_post_flip_opcode_absence] >> metis_tac[o2_post_flip_opcode_absence]
QED

Triviality o2_opt_producer_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  i.inst_opcode <> excluded /\ ao_opt_producer dfg i = SOME is ==> opcode_absent excluded is
Proof
  simp[ao_opt_producer_def] >> rpt CASE_TAC >> rw[] >> simp[]
QED

Triviality o2_opt_scalar_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  i.inst_opcode <> excluded ==>
  opcode_absent excluded (ao_opt_shift i) /\ opcode_absent excluded (ao_opt_signextend ra lbl idx i) /\
  opcode_absent excluded (ao_opt_exp i) /\ opcode_absent excluded (ao_opt_addsub i) /\ opcode_absent excluded (ao_opt_and i) /\
  opcode_absent excluded (ao_opt_muldiv i) /\ opcode_absent excluded (ao_opt_or dfg i) /\ opcode_absent excluded (ao_opt_eq dfg fr i)
Proof
  rw[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def, ao_opt_addsub_def, ao_opt_and_def,
       ao_opt_muldiv_def, ao_opt_or_def, ao_opt_eq_def] >>
  rpt CASE_TAC >> gvs[] >> rpt (pairarg_tac >> gvs[])
QED

Triviality o2_opt_cmp_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  i.inst_opcode <> excluded ==> opcode_absent excluded (ao_opt_comparator dfg ra lbl idx fr i)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> simp[ao_opt_comparator_def] >>
  Cases_on `i.inst_operands` >> simp[] >>
  Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `ao_opt_cmp_range ra lbl idx i (i.inst_opcode = GT \/ i.inst_opcode = SGT)
      (i.inst_opcode = SGT \/ i.inst_opcode = SLT)` >> fs[] >>
  pairarg_tac >> simp[] >>
  Cases_on `fr "iz"` >> Cases_on `fr "not"` >> Cases_on `fr "xor"` >>
  simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def, ao_cmp_prefer_iz_general_def] >>
  rpt (IF_CASES_TAC >> gvs[]) >> gvs[]
QED

Triviality o2_peephole_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  i.inst_opcode <> excluded ==> opcode_absent excluded (ao_peephole_inst dfg ra lbl idx fr i)
Proof
  strip_tac >> simp[ao_peephole_inst_def] >>
  rpt IF_CASES_TAC >> gvs[o2_opt_scalar_opcode_absence, o2_opt_cmp_opcode_absence]
QED

Triviality o2_transform_inst_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  i.inst_opcode <> excluded ==> opcode_absent excluded (ao_transform_inst dfg ra lbl idx targets fr i)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> simp[ao_transform_inst_def] >>
  qabbrev_tac `i0 = ao_resolve_iszero_inst targets i` >>
  `i0.inst_opcode <> excluded` by gvs[Abbr `i0`, ao_resolve_iszero_inst_def] >>
  rpt IF_CASES_TAC >> simp[] >> CASE_TAC >> simp[] >>
  irule o2_post_flip_result_opcode_absence >>
  metis_tac[o2_opt_producer_opcode_absence, o2_peephole_opcode_absence, o2_pre_flip_opcode_absence]
QED

Triviality o2_sequence_opcode_absence:
  !is s idx. (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\ opcode_absent excluded is ==> opcode_absent excluded (FST (ao_transform_insts_supply dfg ra lbl targets s idx is))
Proof
  Induct >> simp[ao_transform_insts_supply_def] >> rpt strip_tac >>
  Cases_on `ao_alloc_fresh s` >>
  rename1 `ao_alloc_fresh s = (fr,s1)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets s1 (SUC idx) is` >>
  gvs[EVERY_APPEND] >> metis_tac[o2_transform_inst_opcode_absence, FST]
QED

Triviality o2_block_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  opcode_absent excluded bb.bb_instructions ==>
  opcode_absent excluded (FST (ao_transform_block_supply dfg ra targets s bb)).bb_instructions
Proof
  simp[ao_transform_block_supply_def] >> CASE_TAC >> simp[] >>
  metis_tac[o2_sequence_opcode_absence, FST]
QED

Triviality o2_blocks_opcode_absence_supply:
  !bbs s. (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\ blocks_opcode_absent excluded bbs ==>
    blocks_opcode_absent excluded (FST (ao_transform_blocks_supply dfg ra targets s bbs))
Proof
  Induct >> simp[ao_transform_blocks_supply_def] >> rpt strip_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (bb,s1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s1 bbs` >>
  gvs[] >> metis_tac[o2_block_opcode_absence, FST]
QED

Triviality o2_apply_flip_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  (!id op w orig. MEM (id,op,w,orig) flips ==> op <> excluded) /\ i.inst_opcode <> excluded ==>
  opcode_absent excluded (ao_cmp_flip_apply_inst flips removes inserts i)
Proof
  simp[ao_cmp_flip_apply_inst_def] >> strip_tac >> rpt CASE_TAC >> gvs[] >>
  imp_res_tac ALOOKUP_MEM >> metis_tac[]
QED

Triviality o2_cmp_flip_supply_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  blocks_opcode_absent excluded f.fn_blocks /\ ao_cmp_flip_function_supply dfg s f = (g,s') ==>
  blocks_opcode_absent excluded g.fn_blocks
Proof
  simp[ao_cmp_flip_function_supply_def] >> pairarg_tac >> simp[] >>
  IF_CASES_TAC >> simp[SF CONJ_ss] >>
  Cases_on `ao_name_inserts_supply s inserts` >> simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >> gvs[ao_cmp_flip_apply_fn_def] >>
  `!id op w orig. MEM (id,op,w,orig) flips ==> op <> MEMTOP /\ op <> DJMP /\ op <> ALLOCA` by
    (rpt strip_tac >> drule_all ao_cmp_flip_scan_flip_origin >>
     strip_tac >> metis_tac[o2_comparator_flip_opcode_absence]) >>
  gvs[EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF] >>
  simp[Once EVERY_MEM] >> rpt strip_tac >>
  gvs[EVERY_MEM] >> metis_tac[o2_apply_flip_opcode_absence, REWRITE_RULE [EVERY_MEM] o2_apply_flip_opcode_absence]
QED

Theorem o2_opcode_absence_algebraic:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  opcode_absent excluded (fn_insts f) /\ ao_transform_function_supply s f = (g,s') ==>
  opcode_absent excluded (fn_insts g)
Proof
  simp[ao_transform_function_supply_def, fn_insts_def, fn_insts_EVERY_block, AllCaseEqs()] >>
  rpt strip_tac >>
  qmatch_asmsub_abbrev_tac `ao_transform_blocks_supply _ _ _ _ bbs0` >>
  `blocks_opcode_absent excluded bbs0` by
    (fs[Abbr `bbs0`, EVERY_MAP, combinTheory.o_DEF, EVERY_MEM, MEM_MAP] >>
     metis_tac[o2_offset_inst_opcode_absence]) >>
  `blocks_opcode_absent excluded bbs` by
    metis_tac[o2_blocks_opcode_absence_supply, FST] >>
  rename1 `ao_cmp_flip_function_supply _ _ (f with fn_blocks := bbs) = (fn2,s')` >>
  `blocks_opcode_absent excluded fn2.fn_blocks` by
    (irule o2_cmp_flip_supply_opcode_absence >> simp[] >>
     qexistsl_tac [`dfg_build_function (f with fn_blocks := bbs)`,
       `f with fn_blocks := bbs`, `s1`, `s'`] >> gvs[]) >>
  gvs[ao_post_flip_cmp_function_def, EVERY_MAP, combinTheory.o_DEF, EVERY_MEM, MEM_MAP] >>
  rpt strip_tac >> gvs[MEM_MAP] >> metis_tac[o2_post_flip_cmp_opcode_absence]
QED
