Theory o2WalkMmGeometry
Ancestors
  o2WalkMmDloadCases o2WalkMmLocalSyntax mmSupplyWfProofs mmSupplyWalkWfProofs
  mmTransform mmScan mmWfProofs venomInstIdsProps venomFnInstsProofs cfgNormBase
  o1PassContract venomWf venomInst venomFnScheduleRunner irSupply list rich_list pair

Overload mm_fresh[local] =
  ``\_:instruction st. (\(id,u). (\(v,t). (id,v,t)) (fresh_ir_var u)) (fresh_inst_id st)``

Overload mm_block_cfg[local] = ``\b. (b.bb_label, bb_succs b)``

Theorem mm_block_cfg_map[local]:
  (!b. MEM b fn.fn_blocks ==> mm_block_cfg (f b) = mm_block_cfg b) ==>
  MAP mm_block_cfg (MAP f fn.fn_blocks) = MAP mm_block_cfg fn.fn_blocks
Proof
  simp[MAP_MAP_o, combinTheory.o_DEF] >> strip_tac >> irule MAP_CONG >> simp[]
QED

Theorem mm_cfg_projection:
  MAP mm_block_cfg dst.fn_blocks = MAP mm_block_cfg src.fn_blocks ==>
  fn_labels dst = fn_labels src /\ fn_cfg_edge dst = fn_cfg_edge src
Proof
  strip_tac >> conj_tac
  >- (qpat_assum `MAP _ _ = MAP _ _` (mp_tac o AP_TERM ``MAP (FST:string # string list -> string)``) >>
      simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF]) >>
  simp[FUN_EQ_THM, fn_cfg_edge_def] >> qx_gen_tac `a` >> qx_gen_tac `b` >>
  qpat_assum `MAP _ _ = MAP _ _` (mp_tac o Q.AP_TERM
    `EXISTS (\(l,succs). l = a /\ MEM b succs)`) >>
  simp[EXISTS_MAP, combinTheory.o_DEF, EXISTS_MEM]
QED

Theorem mm_dload_merge_geometry:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\
  index < LENGTH fn.fn_blocks /\ MEM li (EL index fn.fn_blocks).bb_instructions /\
  li.inst_opcode = DLOAD /\
  mm_merge_dload mm_fresh index (fn,supply) li.inst_id = (dst,t) ==>
  MAP mm_block_cfg dst.fn_blocks = MAP mm_block_cfg fn.fn_blocks /\
  (first_block_no_phi fn ==> first_block_no_phi dst)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn.fn_blocks <> []` by (strip_tac >> fs[]) >>
  drule_all_then strip_assume_tac (BETA_RULE mm_dload_merge_cases)
  >- simp[] >>
  `EVERY bb_well_formed fn.fn_blocks /\ fn_inst_ids_distinct fn` by fs[wf_function_def, EVERY_MEM] >>
  `MEM li (fn_insts fn)` by metis_tac[MEM_fn_insts, EL_MEM] >>
  `!i j. MEM i (fn_insts fn) /\ MEM j (fn_insts fn) /\ i.inst_id = j.inst_id ==> i = j` by
    metis_tac[fn_inst_ids_distinct_inj] >>
  gvs[]
  >- (
    conj_tac
    >- (irule (BETA_RULE mm_block_cfg_map) >> rpt strip_tac >>
        rename1 `MEM b fn.fn_blocks` >>
        `bb_well_formed b` by fs[EVERY_MEM] >>
        `b.bb_instructions <> [] /\ is_terminator (LAST b.bb_instructions).inst_opcode` by
          fs[bb_well_formed_def] >>
        `MEM (LAST b.bb_instructions) (fn_insts fn)` by
          metis_tac[MEM_fn_insts, MEM_LAST_NOT_NIL] >>
        `(LAST b.bb_instructions).inst_id <> li.inst_id /\
         (LAST b.bb_instructions).inst_id <> store.inst_id` by
          (conj_tac >> strip_tac
           >- (`LAST b.bb_instructions = li` by metis_tac[] >> gvs[is_terminator_def]) >>
           `LAST b.bb_instructions = store` by metis_tac[] >> gvs[is_terminator_def]) >>
        simp[transform_block_dload_def, bb_succs_nonempty, LAST_MAP,
             transform_dload_inst_def, MAP_EQ_NIL, FIND_thm]) >>
    simp[first_block_no_phi_def, MAP_HD, transform_block_dload_def,
      EVERY_MAP, combinTheory.o_DEF, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
    rpt strip_tac >> gvs[transform_dload_inst_def, FIND_thm] >>
    rename1 `MEM input (HD fn.fn_blocks).bb_instructions` >>
    Cases_on `li.inst_id = input.inst_id` >>
    Cases_on `store.inst_id = input.inst_id` >>
    gvs[mk_nop_from_def, mk_dloadbytes_inst_def] >> metis_tac[]) >>
  conj_tac
  >- (irule (BETA_RULE mm_block_cfg_map) >> rpt strip_tac >> simp[] >>
      match_mp_tac (GEN_ALL (DISCH_ALL (CONJUNCT2 (UNDISCH mm_dload_multi_block_shape)))) >>
      fs[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
  simp[first_block_no_phi_def, MAP_HD, EVERY_FLAT, EVERY_MAP,
    combinTheory.o_DEF, EVERY_MEM] >>
  rpt strip_tac >> gvs[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rename1 `MEM input (HD fn.fn_blocks).bb_instructions` >>
  Cases_on `input.inst_id = li.inst_id` >>
  Cases_on `input.inst_id = store.inst_id` >>
  gvs[mm_dload_multi_inst_def, mk_nop_from_def, mk_dloadbytes_inst_def] >>
  metis_tac[]
QED

Theorem mm_local_geometry:
  wf_function fn /\ wf_ssa fn /\ ir_supply_covers_fn s fn /\ n < LENGTH fn.fn_blocks /\
  transform_block_supply (dfg_build_function fn) s (EL n fn.fn_blocks) = (b,t) /\
  dst = fn with fn_blocks := LUPDATE b n fn.fn_blocks ==>
  MAP mm_block_cfg dst.fn_blocks = MAP mm_block_cfg fn.fn_blocks /\
  (first_block_no_phi fn ==> first_block_no_phi dst)
Proof
  strip_tac >>
  `list_subset (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) s.irs_used_vars` by
    (fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, MEM_FLAT, MEM_MAP,
        fn_ir_vars_member, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  `bb_succs b = bb_succs (EL n fn.fn_blocks)` by
    (irule transform_block_supply_succs >>
     fs[ir_supply_covers_fn_def, wf_ssa_def] >>
     metis_tac[EL_MEM]) >>
  `b.bb_label = (EL n fn.fn_blocks).bb_label` by
    metis_tac[transform_block_supply_label] >>
  conj_tac
  >- (qpat_assum `dst = _` SUBST_ALL_TAC >>
      simp_tac bool_ss [ir_function_accfupds, combinTheory.K_THM] >>
      PURE_REWRITE_TAC [LUPDATE_MAP] >> BETA_TAC >>
      `mm_block_cfg b = EL n (MAP mm_block_cfg fn.fn_blocks)` by
        asm_simp_tac bool_ss [EL_MAP] >>
      pop_assum SUBST1_TAC >> asm_simp_tac bool_ss [LUPDATE_SAME, LENGTH_MAP]) >>
  simp[first_block_no_phi_def] >>
  reverse (Cases_on `n = 0`)
  >- (Cases_on `fn.fn_blocks` >> Cases_on `n` >> fs[LUPDATE_def]) >>
  Cases_on `fn.fn_blocks` >> fs[LUPDATE_def] >>
  strip_tac >>
  drule mm_walk_local_syntax >>
  simp_tac bool_ss [EVERY_MEM] >>
  strip_tac >> rpt strip_tac >>
  qpat_x_assum `!i. MEM i b.bb_instructions ==> _` drule >>
  simp[] >> fs[EVERY_MEM] >> metis_tac[]
QED
