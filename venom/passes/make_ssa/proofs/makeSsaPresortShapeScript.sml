Theory makeSsaPresortShape
Ancestors
  makeSsaOrder makeSsaOrderControl makeSsaCurrentCfg makeSsaCurrentProps
  makeSsaCurrentSourceCuts makeSsaCurrentTreeTrace makeSsaDefs
  o1MakeSsaFormats o1MakeSsaFrontier cfgWf
  venomInst venomWf venomFnInstsProofs venomFnScheduleRunner irSupply sorting list

Theorem make_ssa_presort_well_formed_succs[local]:
  make_ssa_current_fn s fn = (fn',s') /\ ALL_DISTINCT (fn_labels fn) ==>
  ?bbs. fn'.fn_blocks = MAP make_ssa_order_block bbs /\
    block_succs_map bbs = block_succs_map fn.fn_blocks /\
    (EVERY bb_well_formed fn.fn_blocks ==> EVERY bb_well_formed bbs)
Proof
  Cases_on `fn_entry_label fn`
  >- (simp[make_ssa_current_fn_def] >> strip_tac >>
      `fn.fn_blocks = []` by
        (Cases_on `fn.fn_blocks` >> gvs[fn_entry_label_def, entry_block_def]) >>
      qexists_tac `[]` >> gvs[]) >>
  simp[make_ssa_current_fn_def] >> simp[] >>
  pairarg_tac >> gvs[] >> pairarg_tac >> gvs[] >> strip_tac >> gvs[] >>
  qexists_tac `simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) bbs2` >>
  simp[simplify_current_phis_if_succs_map] >> conj_tac
  >- (drule add_phi_nodes_supply_succs_map >> strip_tac >>
      drule (CONJUNCT1 rename_current_blocks_succs_map) >>
      impl_tac >- metis_tac[block_succs_map_labels, fn_labels_def] >>
      simp[]) >>
  strip_tac >> irule simplify_current_phis_if_well_formed >>
  drule_then irule (CONJUNCT1 rename_current_blocks_well_formed) >>
  metis_tac[add_phi_nodes_supply_well_formed]
QED

Theorem make_ssa_order_succs_map:
  EVERY bb_well_formed bbs ==>
  block_succs_map (MAP make_ssa_order_block bbs) = block_succs_map bbs
Proof
  Induct_on `bbs` >> simp[make_ssa_order_block_label] >>
  metis_tac[bb_succs_make_ssa_order_block, bb_well_formed_def]
QED

Theorem make_ssa_sorted_succs_map:
  make_ssa_current_fn s fn = (fn',s') /\ ALL_DISTINCT (fn_labels fn) /\
  EVERY bb_well_formed fn.fn_blocks ==>
  block_succs_map fn'.fn_blocks = block_succs_map fn.fn_blocks
Proof
  strip_tac >> drule_all make_ssa_presort_well_formed_succs >> strip_tac >>
  metis_tac[make_ssa_order_succs_map]
QED

Theorem make_ssa_sorted_cfg:
  make_ssa_current_fn s fn = (fn',s') /\ wf_function fn ==>
  fn_cfg_edge fn' = fn_cfg_edge fn /\ fn_entry_label fn' = fn_entry_label fn
Proof
  strip_tac >> irule succs_map_cfg_edge >>
  irule make_ssa_sorted_succs_map >> fs[wf_function_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem make_ssa_sorted_wf_components:
  make_ssa_current_fn s fn = (fn',s') /\ wf_function fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn ==>
  EVERY bb_well_formed fn'.fn_blocks /\ fn_succs_closed fn' /\
  fn_inst_ids_distinct fn'
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks)` by
    fs[wf_function_def, fn_labels_def] >>
  `EVERY bb_well_formed fn.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
  `block_succs_map fn'.fn_blocks = block_succs_map fn.fn_blocks` by
    (irule make_ssa_sorted_succs_map >> fs[fn_labels_def] >> metis_tac[]) >>
  drule make_ssa_current_fn_labels >> strip_tac >>
  `ALL_DISTINCT (fn_ir_inst_ids fn)` by
    (pure_rewrite_tac[fn_ir_inst_ids_def, lambdify block_ir_inst_ids_def] >>
     fs[wf_function_def, fn_inst_ids_distinct_def]) >>
  `EVERY (\id. MEM id s.irs_used_inst_ids) (fn_ir_inst_ids fn) /\
   ssa_vars_covered s (fn_ir_vars fn)` by
    fs[ir_supply_covers_fn_def, list_subset_def, ssa_vars_covered_def, EVERY_MEM] >>
  drule_all make_ssa_current_fn_supply_ok >> strip_tac >>
  `EVERY bb_well_formed fn'.fn_blocks` by
    (drule_all make_ssa_current_fn_blocks_well_formed >> simp[]) >>
  simp[] >> conj_tac
  >- (fs[fn_succs_closed_def, wf_function_def, fn_labels_def] >>
      rpt strip_tac >>
      `MEM (bb.bb_label, bb_succs bb)
        (MAP (\b. (b.bb_label, bb_succs b)) fn.fn_blocks)` by
        (qpat_x_assum `MAP (\b. (b.bb_label, bb_succs b)) _ = _`
           (fn th => pure_rewrite_tac[GSYM th]) >>
         simp[MEM_MAP] >> metis_tac[]) >>
      fs[MEM_MAP] >> metis_tac[]) >>
  fs[ssa_ids_supply_ok_def, fn_inst_ids_distinct_def,
     fn_ir_inst_ids_def] >>
  qpat_x_assum `ALL_DISTINCT (FLAT (MAP block_ir_inst_ids fn'.fn_blocks))` mp_tac >>
  pure_rewrite_tac[lambdify block_ir_inst_ids_def] >> simp[]
QED

Theorem current_structural_certificate_blocks_well_formed:
  current_structural_certificate s fn fn0 s' A H events /\
  EVERY bb_well_formed fn.fn_blocks ==>
  EVERY bb_well_formed fn0.fn_blocks
Proof
  simp[current_structural_certificate_def] >> strip_tac >>
  drule (cj 1 current_tree_trace_projection) >> strip_tac >>
  simp[] >> irule simplify_current_phis_if_well_formed >>
  drule (cj 1 rename_current_blocks_well_formed) >> disch_then irule >>
  metis_tac[add_phi_nodes_supply_well_formed]
QED

Theorem current_structural_certificate_wf:
  current_structural_certificate s fn fn0 s' A H events /\
  fn' = fn0 with fn_blocks := MAP make_ssa_order_block fn0.fn_blocks /\
  make_ssa_current_fn s fn = (fn',s') /\
  wf_function fn /\ fn_inst_wf fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn ==>
  wf_function fn0 /\ fn_inst_wf fn0
Proof
  strip_tac >>
  `EVERY bb_well_formed fn.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
  drule_all current_structural_certificate_blocks_well_formed >> strip_tac >>
  drule_all make_ssa_sorted_wf_components >> strip_tac >>
  drule_all make_ssa_current_fn_inst_wf >> strip_tac >>
  `fn_labels fn' = fn_labels fn0` by
    simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF, make_ssa_order_block_label] >>
  `fn_labels fn0 = fn_labels fn` by
    (drule make_ssa_current_fn_labels >> fs[GSYM fn_labels_def]) >>
  `fn_inst_ids_distinct fn0` by
    (qpat_x_assum `fn_inst_ids_distinct fn'` mp_tac >>
     simp[fn_inst_ids_distinct_def] >>
     qpat_x_assum `fn' = _` SUBST1_TAC >>
     simp[GSYM fn_insts_blocks_flat, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
     assume_tac (Q.INST [`bbs` |-> `fn0.fn_blocks`] make_ssa_order_insts_perm) >>
     drule (Q.ISPEC `\i. i.inst_id` PERM_MAP) >>
     simp[fn_insts_blocks_flat, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
     metis_tac[ALL_DISTINCT_PERM]) >>
  `ALL_DISTINCT (fn_labels fn0)` by
    (qpat_x_assum `fn_labels fn0 = fn_labels fn` (pure_rewrite_tac o single) >>
     fs[wf_function_def, fn_labels_def]) >>
  `fn0.fn_blocks <> []` by
    (strip_tac >> gvs[wf_function_def, fn_has_entry_def, fn_labels_def]) >>
  conj_tac
  >- (gvs[wf_function_def, fn_has_entry_def, fn_succs_closed_def, MEM_MAP, EVERY_MEM] >>
      rpt strip_tac >>
      `bb_succs (make_ssa_order_block bb) = bb_succs bb` by
        (irule bb_succs_make_ssa_order_block >>
         fs[EVERY_MEM, bb_well_formed_def] >> metis_tac[]) >>
      metis_tac[]) >>
  gvs[fn_inst_wf_compute, EVERY_MAP, make_ssa_order_block_every_inst]
QED
