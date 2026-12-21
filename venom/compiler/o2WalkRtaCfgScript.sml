Theory o2WalkRtaCfg
Ancestors
  o2WalkRtaOrigin rtaDefs rtaSupplyProofs venomExecProps venomWf venomInst
  o2UnitShapeDefs unitShapeDefs venomState stackPlanTypes unitLabelMapIdentity relation list pair rich_list

Theorem rta_walk_jnz_cond:
  inst_shape_ok_at ShapeO2 i /\ i.inst_opcode = JNZ /\
  i.inst_operands = [cond; Label yes; Label no] ==> get_label cond = NONE
Proof
  strip_tac >> qpat_x_assum `inst_shape_ok_at ShapeO2 i` mp_tac >>
  Cases_on `cond` >> simp[get_label_def] >>
  simp[Once inst_shape_ok_at_def] >>
  simp[Once o2_label_positions_ok_def] >>
  simp[Once label_positions_ok_def, is_label_operand_def]
QED

Theorem rta_walk_block_frame:
  wf_function fn /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) /\
  MEM b (FST (rta_transform_function_supply s fn)).fn_blocks ==>
  ?source. MEM source fn.fn_blocks /\ source.bb_label = b.bb_label /\
    (!l. MEM l (bb_succs b) ==> MEM l (bb_succs source)) /\
    (!l. MEM l (bb_succs source) /\ ~is_revert_label fn l ==> MEM l (bb_succs b)) /\
    (!i. ~MEM i.inst_opcode [JNZ; ISZERO; ASSERT; JMP] ==>
         (MEM i b.bb_instructions <=> MEM i source.bb_instructions))
Proof
  strip_tac >> drule (BETA_RULE rta_walk_function_block_origin) >> strip_tac >>
  qexists `source` >> simp[bb_succs_def, MEM_nub, LAST_APPEND] >>
  `is_revert_label fn rev.bb_label` by
    (`lookup_block rev.bb_label fn.fn_blocks = SOME rev` by
       (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
     simp[is_revert_label_def]) >>
  `inst_shape_ok_at ShapeO2 i` by
    (qpat_x_assum `EVERY _ (fn_insts fn)` (irule o Q.SPEC `i` o REWRITE_RULE [EVERY_MEM]) >>
     simp[fn_insts_MEM] >> qexists `source` >> simp[]) >>
  drule_all_then strip_assume_tac rta_walk_rewrite >>
  `get_label cond = NONE` by metis_tac[rta_walk_jnz_cond] >>
  Cases_on `prefix` >>
  gvs[bb_succs_def, LAST_APPEND, LAST_CONS_cond, MEM_nub, get_successors_def, get_label_def,
      is_terminator_def, mk_iszero_inst_def, mk_assert_inst_def, mk_jmp_inst_def, MEM_APPEND] >>
  rpt strip_tac >> gvs[] >> EQ_TAC >> strip_tac >> gvs[]
QED

Theorem rta_walk_simple_revert_terminal[local]:
  wf_function fn /\ is_revert_label fn a ==> ~fn_cfg_edge fn a b
Proof
  strip_tac >> strip_tac >>
  qpat_x_assum `fn_cfg_edge fn a b` (strip_assume_tac o REWRITE_RULE [fn_cfg_edge_def]) >>
  `lookup_block a fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  gvs[is_revert_label_def, is_simple_revert_block_def] >>
  Cases_on `bb.bb_instructions` >>
  gvs[bb_succs_def, get_successors_def, get_label_def]
QED

Theorem rta_walk_graph:
  wf_function fn /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) /\
  dst = FST (rta_transform_function_supply s fn) ==>
  fn_labels dst = fn_labels fn /\ fn_entry_label dst = fn_entry_label fn /\
  (!a b. fn_cfg_edge dst a b ==> fn_cfg_edge fn a b) /\
  (!a b. fn_cfg_edge fn a b /\ ~is_revert_label fn b ==> fn_cfg_edge dst a b)
Proof
  strip_tac >>
  `fn_labels dst = fn_labels fn` by
    (Cases_on `rta_transform_blocks_supply fn s fn.fn_blocks` >>
     fs[rta_transform_function_supply_def, wf_function_def, fn_labels_def] >>
     metis_tac[rta_transform_blocks_supply_fresh]) >>
  `fn_entry_label dst = fn_entry_label fn` by
    (Cases_on `fn.fn_blocks` >> Cases_on `dst.fn_blocks` >>
     fs[fn_labels_def, fn_entry_label_def, entry_block_def]) >>
  simp[] >> conj_tac
  >- (simp[fn_cfg_edge_def] >> rpt strip_tac >>
      `?source. MEM source fn.fn_blocks /\ source.bb_label = bb.bb_label /\
                MEM b (bb_succs source)` by metis_tac[rta_walk_block_frame] >>
      metis_tac[]) >>
  simp[fn_cfg_edge_def] >> rpt strip_tac >>
  `?ob. MEM ob dst.fn_blocks /\ ob.bb_label = a` by
    (qpat_x_assum `fn_labels dst = fn_labels fn` mp_tac >>
     simp_tac bool_ss [fn_labels_def] >>
     disch_then (mp_tac o AP_TERM ``MEM (a:string)``) >>
     simp[MEM_MAP] >> metis_tac[]) >>
  `?source. MEM source fn.fn_blocks /\ source.bb_label = a /\
            (!l. MEM l (bb_succs source) /\ ~is_revert_label fn l ==> MEM l (bb_succs ob))` by
    metis_tac[rta_walk_block_frame] >>
  `lookup_block a fn.fn_blocks = SOME bb /\ lookup_block a fn.fn_blocks = SOME source` by
    (conj_tac >> irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `source = bb` by metis_tac[optionTheory.SOME_11] >>
  metis_tac[]
QED

Theorem rta_walk_reachable_edges:
  wf_function fn /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) /\
  dst = FST (rta_transform_function_supply s fn) ==>
  (!l. ~is_revert_label fn l ==> (fn_reachable dst l <=> fn_reachable fn l)) /\
  (!l. ~is_revert_label fn l ==> reachable_preds dst l = reachable_preds fn l)
Proof
  strip_tac >> drule_all_then strip_assume_tac rta_walk_graph >>
  qpat_x_assum `dst = FST _` (K ALL_TAC) >>
  `!l. fn_reachable dst l ==> fn_reachable fn l` by
    (fs[fn_reachable_def] >> metis_tac[RTC_MONOTONE]) >>
  `!l. ~is_revert_label fn l /\ fn_reachable fn l ==> fn_reachable dst l` by
    (simp[fn_reachable_def] >>
     `!a l. RTC (fn_cfg_edge fn) a l ==>
        ~is_revert_label fn l ==> RTC (fn_cfg_edge dst) a l` suffices_by metis_tac[] >>
     ho_match_mp_tac RTC_INDUCT_RIGHT1 >> simp[] >>
     rpt strip_tac >> metis_tac[RTC_RULES_RIGHT1, rta_walk_simple_revert_terminal]) >>
  conj_tac >- metis_tac[] >>
  rpt gen_tac >> disch_tac >>
  simp[reachable_preds_def, GSYM fn_labels_def, FILTER_EQ] >>
  metis_tac[rta_walk_simple_revert_terminal]
QED
