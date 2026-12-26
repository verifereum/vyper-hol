Theory firstRepeatAlgebraicOpt
Ancestors
  firstRepeatCarry firstRepeatCfg firstRepeatPhi o1MakeSsaCfg cfgTransform
  algebraicOptDefs algebraicOptMainShapeProofs algebraicOptSupplyProofs
  algebraicOptChainProofs algebraicOptCmpLayoutProofs algebraicOptShapeProofs
  algebraicOptCmpCoherenceProofs algebraicOptWfProofs
  o2UnitShapeDefs unitShapeDefs venomInst venomWf stackPlanTypes irSupply
  passSharedDefs list rich_list arithmetic

Triviality equal_graph_loops:
  MAP (\bb. (bb.bb_label,bb_succs bb)) fn'.fn_blocks =
    MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks ==>
  fn_labels fn' = fn_labels fn /\
  fn_cfg_edge fn' = fn_cfg_edge fn /\
  (!lbl. fn_first_repeat_label fn' lbl ==> fn_first_repeat_label fn lbl)
Proof
  strip_tac >>
  `fn_cfg_edge fn' = fn_cfg_edge fn` by metis_tac[cfg_blocks_edges] >>
  `fn_labels fn' = fn_labels fn` by
    (qpat_x_assum `MAP _ fn'.fn_blocks = _` (mp_tac o AP_TERM ``MAP FST : (string # string list) list -> string list``) >>
     simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF]) >>
  `fn_entry_label fn' = fn_entry_label fn` by
    (qpat_x_assum `fn_labels fn' = fn_labels fn` mp_tac >>
     simp[fn_entry_label_def, entry_block_def, fn_labels_def] >>
     Cases_on `fn'.fn_blocks` >> Cases_on `fn.fn_blocks` >> simp[]) >>
  simp[] >> metis_tac[fn_first_repeat_label_edge_mono]
QED

Triviality o2_iszero_targets_no_labels:
  fn_shape_ok_at ShapeO2 fn /\
  ALOOKUP (ao_compute_fn_iszero_targets fn) v = SOME chn /\
  MEM op chn ==>
  ~is_label_operand op
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode = ISZERO ==>
      EVERY (\op. ~is_label_operand op) i.inst_operands /\
      EVERY ((\op. ~is_label_operand op) o Var) i.inst_outputs)
    (fn_insts fn)` by
    (simp[EVERY_MEM, combinTheory.o_DEF, is_label_operand_def] >>
     rpt strip_tac >>
     `inst_shape_ok_at ShapeO2 i` by fs[fn_shape_ok_at_def, EVERY_MEM] >>
     `o2_label_positions_ok i` by fs[inst_shape_ok_at_def] >>
     `label_positions_ok i` by
       (Cases_on `i.inst_operands` >> fs[o2_label_positions_ok_def] >>
        Cases_on `t` >> gvs[o2_label_positions_ok_def]) >>
     gvs[label_positions_ok_def, EVERY_MEM] >> metis_tac[]) >>
  drule ao_compute_iszero_targets_member_property >>
  gvs[ao_compute_fn_iszero_targets_def, EVERY_MEM] >> metis_tac[alistTheory.ALOOKUP_MEM]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[ao_transform_blocks_supply_def] >> rpt gen_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (hh,s1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s1 bbs` >>
  simp[] >> strip_tac >> gvs[]
  >- (qpat_x_assum `ao_transform_block_supply _ _ _ _ _ = _` mp_tac >>
      simp[ao_transform_block_supply_def, pairTheory.pair_case_eq] >>
      strip_tac >> gvs[] >>
      drule ao_transform_insts_supply_phis >>
      disch_then (mp_tac o AP_TERM ``MEM (j:instruction)``) >>
      simp[MEM_FILTER, MEM_MAP] >> metis_tac[]) >>
  metis_tac[]
QED
*)
Theorem main_phi_source:
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  FOLDL (ao_visit ra targets) (fn,s) (ao_places fn) = (fn',s') /\
  MEM bb' fn'.fn_blocks /\ MEM j bb'.bb_instructions /\ j.inst_opcode = PHI ==>
  ?bb i d. MEM bb fn.fn_blocks /\ bb.bb_label = bb'.bb_label /\
    MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\
    j = ao_resolve_iszero_inst (ao_live_targets d targets) i
Proof
  strip_tac >>
  qabbrev_tac `Q = \(ps:(string # num # num) list) g (t:ir_supply). ALL_DISTINCT (MAP (SND o SND) ps) /\
    !b j. MEM b g.fn_blocks /\ MEM j b.bb_instructions /\ j.inst_opcode = PHI ==>
    ?bb i. MEM bb fn.fn_blocks /\ bb.bb_label = b.bb_label /\ MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\
      if MEM j.inst_id (MAP (SND o SND) ps) then j = i else ?d. j = ao_resolve_iszero_inst (ao_live_targets d targets) i` >>
  `Q (ao_places fn) fn s` by
    (simp[Abbr `Q`,ao_places_ids,GSYM ao_fn_inst_ids_distinct_alt] >>
     rpt strip_tac >> rename1 `MEM source b.bb_instructions` >> qexistsl_tac [`b`,`source`] >>
     fs[MEM_MAP,fn_insts_def,MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  mp_tac (Q.INST [`Q` |-> `Q`] ao_fold_ids) >>
  disch_then (qspecl_then [`ao_places fn`,`fn`,`s`,`fn'`,`s'`] mp_tac) >> simp[] >>
  impl_tac >- (
    rpt gen_tac >> rename1 `ao_visit ra targets (g,supply) p = (g',supply')` >>
    PairCases_on `p` >> simp[Abbr `Q`] >> strip_tac >> fs[ao_visit_def] >>
    Cases_on `FIND (\i. i.inst_id = p2) (fn_insts g)` >> gvs[] >- (
      `!xs. FIND (\i. i.inst_id = p2) xs = NONE ==> !k. MEM k xs ==> k.inst_id <> p2` by
        (Induct >> simp[FIND_thm] >> metis_tac[]) >>
      rpt strip_tac >> rename1 `MEM source b.bb_instructions` >> `MEM source (fn_insts g)` by metis_tac[fn_insts_def,MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
    rename1 `FIND _ _ = SOME i` >> drule venomInstTheory.FIND_MEM >> strip_tac >>
    drule venomInstTheory.FIND_P >> disch_then (assume_tac o BETA_RULE) >>
    Cases_on `ao_alloc_fresh supply` >> gvs[] >> rename1 `ao_alloc_fresh _ = (fr,s1)` >>
    qabbrev_tac `live = ao_live_targets (dfg_build_function g) targets` >>
    qabbrev_tac `dfg = dfg_build_function (ao_put i.inst_id [ao_resolve_iszero_inst live i] g)` >>
    qabbrev_tac `out = ao_transform_inst dfg ra p0 p1 live fr i` >> qabbrev_tac `put = ao_put i.inst_id out g` >>
    `fn_inst_ids_distinct put` by (simp[Abbr `put`,Abbr `out`] >> irule ao_put_ids_distinct >> metis_tac[ao_alloc_fresh_props,ao_transform_inst_layout]) >>
    `set out SUBSET set (fn_insts put)` by
      (simp[Abbr `put`,ao_put_def,fn_insts_def,venomFnInstsProofsTheory.fn_insts_blocks_flat,MAP_MAP_o,combinTheory.o_DEF,MAP_FLAT,rich_listTheory.FLAT_FLAT,pred_setTheory.SUBSET_DEF,MEM_FLAT,MEM_MAP,PULL_EXISTS] >> qpat_x_assum `MEM i (fn_insts g)` mp_tac >> simp[fn_insts_def,MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
    `ao_cmp_flip_function_supply (dfg_build_function put) s1 out put = (g',supply')` by
      (qpat_x_assum `ao_cmp_flip_function_supply _ _ _ _ = _` mp_tac >> simp[Abbr `put`] >> metis_tac[algebraicOptCmpScanProofsTheory.ao_visit_flip_dfg,markerTheory.Abbrev_def]) >>
    `!b j. MEM b put.fn_blocks /\ MEM j b.bb_instructions /\ j.inst_opcode = PHI ==>
       ?bb src. MEM bb fn.fn_blocks /\ bb.bb_label = b.bb_label /\ MEM src bb.bb_instructions /\ src.inst_opcode = PHI /\
       if MEM j.inst_id (MAP (SND o SND) rest) then j = src else ?d. j = ao_resolve_iszero_inst (ao_live_targets d targets) src` by (
       simp[Abbr `put`,ao_put_def,MEM_MAP,MEM_FLAT,PULL_EXISTS] >> rpt strip_tac >>
       rename1 `MEM k b0.bb_instructions` >> rename1 `MEM newphi (if _ then _ else _)` >> Cases_on `k.inst_id = i.inst_id` >> gvs[] >- (
         `k = i` by metis_tac[ao_fn_inst_id_injective,fn_insts_def,MEM_fn_insts_blocks_iff] >> gvs[] >>
         `MEM newphi (FILTER (\u. u.inst_opcode = PHI) out)` by simp[MEM_FILTER] >>
         Cases_on `i.inst_opcode = PHI` >> gvs[Abbr `out`,ao_transform_inst_phis,ao_resolve_iszero_inst_fields] >>
         qpat_x_assum `!b j. MEM b g.fn_blocks /\ _ ==> _` (qspecl_then [`b0`,`i`] mp_tac) >> simp[] >> strip_tac >>
         rename1 `MEM original fn.fn_blocks` >> qexistsl_tac [`original`,`i`] >> gvs[MEM_MAP] >> IF_CASES_TAC >- metis_tac[] >> qexists_tac `dfg_build_function g` >> simp[Abbr `live`]) >>
       qpat_x_assum `!b j. MEM b g.fn_blocks /\ _ ==> _` (qspecl_then [`b0`,`k`] mp_tac) >> simp[MEM_MAP]) >>
    drule algebraicOptSsaCmpProofsTheory.ao_cmp_flip_function_supply_cases >> strip_tac >> gvs[] >>
    simp[MEM_MAP,MEM_FLAT,PULL_EXISTS] >> rpt strip_tac >> rename1 `MEM k b0.bb_instructions` >>
    `MEM k (fn_insts put)` by metis_tac[fn_insts_def,MEM_fn_insts_blocks_iff] >>
    `k.inst_opcode = PHI` by (CCONTR_TAC >> `EVERY (\u. u.inst_opcode <> PHI) (ao_cmp_flip_apply_inst flips removes named k)` by metis_tac[ao_cmp_nonphi_chunk,ao_fn_inst_ids_distinct_alt] >> fs[EVERY_MEM] >> metis_tac[]) >>
    drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
    `ALOOKUP flips k.inst_id = NONE` by (Cases_on `ALOOKUP flips k.inst_id` >> simp[] >> PairCases_on `x` >> qpat_x_assum `!i opc w op. _ ==> is_comparator _ /\ _` (qspecl_then [`k`,`x0`,`x1`,`x2`] mp_tac) >> simp[is_comparator_def]) >>
    `ALOOKUP named k.inst_id = NONE` by (Cases_on `ALOOKUP named k.inst_id` >> simp[] >> PairCases_on `x` >> drule_all ao_name_inserts_supply_lookup_key >> simp[GSYM alistTheory.ALOOKUP_NONE] >> Cases_on `ALOOKUP inserts k.inst_id` >> gvs[] >> PairCases_on `x` >> rename1 `ALOOKUP inserts k.inst_id = SOME (v,c)` >> qpat_x_assum `!i v c. _ ==> i.inst_opcode = ASSERT` (qspecl_then [`k`,`v`,`c`] mp_tac) >> simp[]) >>
    `~MEM k.inst_id removes` by (qpat_x_assum `!i. _ ==> i.inst_opcode = ISZERO` (qspec_then `k` mp_tac) >> simp[]) >>
    drule_all ao_cmp_untouched_apply >> strip_tac >> gvs[] >> rename1 `MEM k b0.bb_instructions` >> qpat_x_assum `!b j. MEM b put.fn_blocks /\ _ ==> _` (qspecl_then [`b0`,`k`] mp_tac) >> simp[MEM_MAP]) >>
  simp[Abbr `Q`] >> metis_tac[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  strip_tac >>
  `ao_compute_fn_iszero_targets fn0 = ao_compute_fn_iszero_targets fn` by
    (drule ao_offset_function_insts >>
     simp[ao_compute_fn_iszero_targets_def, ao_compute_iszero_targets_offset]) >>
  `!v chn op. ALOOKUP (ao_compute_fn_iszero_targets fn0) v = SOME chn /\
      MEM op chn ==> ~is_label_operand op` by
    metis_tac[o2_iszero_targets_no_labels] >>
  drule_all ao_transform_blocks_supply_successors >> strip_tac >>
  `MAP (\bb. (bb.bb_label,bb_succs bb)) mid.fn_blocks =
      MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks` by
    gvs[MAP_MAP_o, combinTheory.o_DEF, ao_offset_block_successors] >>
  drule equal_graph_loops >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `EVERY bb_well_formed fn0.fn_blocks` by
    (gvs[EVERY_MEM, MEM_MAP] >> rpt strip_tac >> gvs[] >>
     irule ao_offset_block_well_formed >> fs[wf_function_def, EVERY_MEM]) >>
  drule_all ao_transform_blocks_supply_well_formed >> strip_tac >>
  drule_all ao_transform_blocks_supply_mono >> strip_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn0)) /\
   EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn0)` by
    (drule ao_offset_function_ids_outputs >> strip_tac >>
     conj_tac >- metis_tac[ao_initial_inst_ids_distinct] >>
     drule ao_initial_inst_id_bound >>
     drule ao_offset_function_insts >>
     simp[EVERY_MAP, combinTheory.o_DEF, ao_handle_offset_inst_shape]) >>
  `fn_inst_ids_distinct mid` by
    (gvs[ao_fn_inst_ids_distinct_alt, fn_insts_def] >>
     metis_tac[ao_transform_blocks_supply_distinct_ids]) >>
  `mid.fn_blocks = bbs` by simp[] >>
  qpat_x_assum `mid = _` kall_tac >>
  simp[] >> conj_tac
  >- (rw[fn_first_repeat_preds_bounded_def] >>
      `num_preds mid lbl <= num_preds fn lbl` by
        (irule num_preds_same_labels_mono >> simp[]) >>
      `fn_first_repeat_label fn lbl` by metis_tac[] >>
      fs[fn_first_repeat_preds_bounded_def] >> metis_tac[LESS_EQ_TRANS]) >>
  simp[fn_first_repeat_phis_non_degenerate_def] >> rpt strip_tac >>
  rename1 `MEM bb' bbs` >>
  drule_all main_phi_source >> strip_tac >>
  gvs[MEM_MAP] >>
  rename1 `MEM old fn.fn_blocks` >>
  rename1 `MEM i old.bb_instructions` >>
  `i.inst_opcode = PHI` by
    metis_tac[ao_handle_offset_inst_shape] >>
  gvs[ao_handle_offset_inst_def, fn_first_repeat_phis_non_degenerate_def] >>
  metis_tac[]
QED
*)
Triviality main_phase_carry:
  wf_function fn /\ fn_shape_ok_at ShapeO2 fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn /\
  (!tbl bb i. MEM bb fn.fn_blocks /\ fn_first_repeat_label fn bb.bb_label /\
    MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\
    set (MAP FST tbl) SUBSET
      set (MAP FST (ao_compute_fn_iszero_targets fn)) ==>
    ao_resolve_iszero_inst tbl i = i) /\
  fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
    FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
      (fn0,s) (ao_places fn0) = (mid,s1) ==>
  ALL_DISTINCT (fn_labels mid) /\ fn_inst_ids_distinct mid /\
  EVERY bb_well_formed mid.fn_blocks /\ ir_supply_inst_ok s1 /\
  fn_first_repeat_preds_bounded mid /\ fn_first_repeat_phis_non_degenerate mid
Proof
  strip_tac >>
  `ao_compute_fn_iszero_targets fn0 = ao_compute_fn_iszero_targets fn` by
    (drule ao_offset_function_insts >>
     simp[ao_compute_fn_iszero_targets_def, ao_compute_iszero_targets_offset]) >>
  `EVERY o2_label_positions_ok (fn_insts fn)` by
    fs[fn_shape_ok_at_def, EVERY_MEM, inst_shape_ok_at_def] >>
  `fn_inst_ids_distinct fn /\
   EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn)` by
    metis_tac[wf_function_def, ao_initial_inst_id_bound] >>
  `fn_inst_ids_distinct fn0 /\
   EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn0)` by
    (imp_res_tac ao_offset_function_ids_outputs >>
     imp_res_tac ao_offset_function_insts >>
     fs[ao_fn_inst_ids_distinct_alt, wf_function_def] >>
     imp_res_tac ao_initial_inst_id_bound >>
     simp[EVERY_MAP, combinTheory.o_DEF, ao_handle_offset_inst_shape]) >>
  `EVERY bb_well_formed fn0.fn_blocks` by
    (qpat_x_assum `fn0 = _` SUBST_ALL_TAC >>
     simp[EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
     metis_tac[wf_function_def, ao_offset_block_well_formed]) >>
  drule_all ao_main_function_successors >> strip_tac >>
  drule equal_graph_loops >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all ao_transform_blocks_supply_well_formed >> strip_tac >>
  drule_all ao_transform_blocks_supply_mono >> strip_tac >>
  `fn_inst_ids_distinct mid` by
    (fs[ao_fn_inst_ids_distinct_alt] >>
     metis_tac[ao_transform_blocks_supply_distinct_ids]) >>
  simp[] >> conj_tac
  >- (rw[fn_first_repeat_preds_bounded_def] >>
      `num_preds mid lbl <= num_preds fn lbl` by
        (irule num_preds_same_labels_mono >> simp[]) >>
      fs[fn_first_repeat_preds_bounded_def] >> metis_tac[LESS_EQ_TRANS]) >>
  simp[fn_first_repeat_phis_non_degenerate_def] >> rpt strip_tac >>
  drule_all main_phi_source >> strip_tac >>
  rename1 `j = ao_resolve_iszero_inst (ao_live_targets d _) _` >>
  `set (ao_live_targets d (ao_compute_fn_iszero_targets fn0)) SUBSET
    set (ao_compute_fn_iszero_targets fn0)` by irule ao_live_targets_subset >>
  `set (MAP FST (ao_live_targets d (ao_compute_fn_iszero_targets fn0))) SUBSET
    set (MAP FST (ao_compute_fn_iszero_targets fn))` by
    (fs[pred_setTheory.SUBSET_DEF, MEM_MAP] >> metis_tac[]) >>
  gvs[MEM_MAP] >>
  rename1 `MEM i old.bb_instructions` >>
  `i.inst_opcode = PHI` by metis_tac[ao_handle_offset_inst_shape] >>
  gvs[ao_handle_offset_inst_def] >>
  metis_tac[fn_first_repeat_phis_non_degenerate_def]
QED

(* TO DELETE - nothing cites it once the pass is one fold.
Triviality cmp_phase_carry:
  ALL_DISTINCT (fn_labels fn) /\ fn_inst_ids_distinct fn /\
  EVERY bb_well_formed fn.fn_blocks /\ ir_supply_inst_ok s /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn /\
  ao_cmp_flip_function_supply (dfg_build_function fn) s fn = (fn',s') ==>
  ALL_DISTINCT (fn_labels fn') /\
  fn_first_repeat_preds_bounded fn' /\ fn_first_repeat_phis_non_degenerate fn'
Proof
  strip_tac >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function fn) (fn_insts fn)` >>
  PairCases_on `r` >>
  gvs[ao_cmp_flip_function_supply_def] >>
  Cases_on `NULL q` >> gvs[] >>
  Cases_on `ao_name_inserts_supply s r1` >> gvs[] >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,removes,inserts)` >>
  rename1 `ao_name_inserts_supply s inserts = (named,s')` >>
  conj_tac
  >- fs[ao_cmp_flip_apply_fn_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF] >>
  `!bb i. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions ==>
    MEM i (fn_insts fn)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn))` by
    fs[ao_fn_inst_ids_distinct_alt] >>
  `!i. MEM i (fn_insts fn) ==>
     (!out id v. ALOOKUP named i.inst_id = SOME (out,id,v) ==>
       i.inst_opcode = ASSERT)` by
    metis_tac[ao_cmp_named_lookup, ao_cmp_insert_lookup_cert] >>
  `fn_cfg_edge (ao_cmp_flip_apply_fn flips removes named fn) = fn_cfg_edge fn` by
    (irule cfg_blocks_edges >>
     simp[ao_cmp_flip_apply_fn_def, MAP_MAP_o, combinTheory.o_DEF, MAP_EQ_f] >>
     fs[EVERY_MEM] >> metis_tac[ao_cmp_flip_apply_block_structure]) >>
  irule fn_first_repeat_carry >> qexists_tac `fn` >>
  simp[ao_cmp_flip_apply_fn_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF,
       MEM_MAP, MEM_FLAT, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  rename1 `MEM i bb.bb_instructions` >>
  rename1 `MEM j (ao_cmp_flip_apply_inst flips removes named i)` >>
  `MEM i (fn_insts fn)` by metis_tac[] >>
  Cases_on `i.inst_opcode = PHI`
  >- (drule_all ao_cmp_phi_chunk >> strip_tac >> gvs[] >> metis_tac[]) >>
  drule_all ao_cmp_nonphi_chunk >> gvs[EVERY_MEM] >> metis_tac[]
QED
*)

Triviality post_cmp_phase_carry:
  ALL_DISTINCT (fn_labels fn) /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn ==>
  fn_first_repeat_preds_bounded (ao_post_flip_cmp_function fn) /\
  fn_first_repeat_phis_non_degenerate (ao_post_flip_cmp_function fn)
Proof
  strip_tac >>
  `fn_cfg_edge (ao_post_flip_cmp_function fn) = fn_cfg_edge fn` by
    (irule cfg_blocks_edges >>
     simp[ao_post_flip_cmp_function_def, MAP_MAP_o, combinTheory.o_DEF, MAP_EQ_f] >>
     rpt strip_tac >> rename1 `MEM bb fn.fn_blocks` >>
     Cases_on `bb.bb_instructions` >> simp[bb_succs_def] >>
     Cases_on `t = []` >> simp[LAST_DEF, LAST_MAP, ao_post_flip_cmp_inst_shape]) >>
  irule fn_first_repeat_carry >> qexists_tac `fn` >>
  simp[ao_post_flip_cmp_function_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF,
       MEM_MAP, PULL_EXISTS, ao_post_flip_cmp_inst_shape] >>
  rpt strip_tac >> gvs[] >>
  rename1 `MEM i bb.bb_instructions` >>
  `ao_post_flip_cmp_inst i = i` by
    (Cases_on `i.inst_operands` >> simp[ao_post_flip_cmp_inst_def] >>
     Cases_on `t` >> simp[ao_post_flip_cmp_inst_def] >>
     Cases_on `t'` >> simp[ao_post_flip_cmp_inst_def, is_comparator_def]) >>
  metis_tac[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  strip_tac >>
  qpat_x_assum `ao_transform_function_supply _ _ = _` mp_tac >>
  simp[ao_transform_function_supply_def] >>
  qabbrev_tac `fn0 = func with fn_blocks :=
    MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) func.fn_blocks` >>
  Cases_on `ao_transform_blocks_supply (dfg_build_function fn0) (range_analyze fn0)
    (ao_compute_fn_iszero_targets fn0) supply fn0.fn_blocks` >>
  rename1 `ao_transform_blocks_supply _ _ _ _ _ = (bbs,s1)` >>
  simp[] >> qabbrev_tac `mid = fn0 with fn_blocks := bbs` >>
  Cases_on `ao_cmp_flip_function_supply (dfg_build_function mid) s1 mid` >>
  simp[] >> strip_tac >> gvs[] >>
  `fn0 = func with fn_blocks :=
    MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) func.fn_blocks` by simp[Abbr `fn0`] >>
  `mid = fn0 with fn_blocks := bbs` by simp[Abbr `mid`] >>
  `func' = ao_post_flip_cmp_function q` by gvs[markerTheory.Abbrev_def] >>
  drule_all main_phase_carry >> strip_tac >>
  drule_all cmp_phase_carry >> metis_tac[post_cmp_phase_carry]
QED
*)
Theorem algebraic_opt_first_repeat_carry:
  (wf_function func /\ fn_inst_wf func /\ fn_shape_ok_at ShapeO2 func /\
   ir_supply_covers_fn supply func /\ ir_supply_inst_ok supply /\
   fn_first_repeat_preds_bounded func /\
   fn_first_repeat_phis_non_degenerate func /\
   (!tbl bb inst.
      MEM bb func.fn_blocks /\ fn_first_repeat_label func bb.bb_label /\
      MEM inst bb.bb_instructions /\ inst.inst_opcode = PHI /\
      set (MAP FST tbl) SUBSET
      set (MAP FST (ao_compute_fn_iszero_targets func)) ==>
    ao_resolve_iszero_inst tbl inst = inst) /\
   ao_transform_function_supply supply func = (func',supply') ==>
   fn_first_repeat_preds_bounded func' /\
   fn_first_repeat_phis_non_degenerate func') : bool
Proof
  strip_tac >>
  qpat_x_assum `ao_transform_function_supply _ _ = _` mp_tac >>
  simp[ao_transform_function_supply_def] >>
  qabbrev_tac `fn0 = func with fn_blocks :=
    MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) func.fn_blocks` >>
  Cases_on `FOLDL (ao_visit (range_analyze func) (ao_compute_fn_iszero_targets fn0))
              (fn0,supply) (ao_places fn0)` >>
  simp[] >> strip_tac >> gvs[] >>
  `fn0 = func with fn_blocks :=
    MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) func.fn_blocks` by simp[Abbr `fn0`] >>
  drule_all main_phase_carry >> metis_tac[post_cmp_phase_carry]
QED
