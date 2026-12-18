Theory o1MakeSsaRowFour
Ancestors
  o1MakeSsaRows o1MakeSsaFormats o1MakeSsaFrontier o1PassContract
  makeSsaPresortShape makeSsaOrder makeSsaCurrentSourceCuts
  makeSsaCurrentTreeTrace makeSsaCurrentProps makeSsaDefs
  venomInst venomWf callLayoutDefs list

Theorem row_four_make_ssa_presort_identity:
  current_structural_certificate s fn fn0 s' A H events /\
  o1_fn_shape C fn /\ o1_fn_row 4 fn ==>
  MAP make_ssa_order_block fn0.fn_blocks = fn0.fn_blocks
Proof
  strip_tac >>
  `wf_function fn /\ first_block_no_preds fn /\ first_block_no_phi fn` by
    fs[o1_fn_shape_def] >>
  `fn_pseudos_prefix fn /\ EVERY (\bb. no_param_insts bb.bb_instructions) (TL fn.fn_blocks)` by
    fs[o1_fn_row_def] >>
  `?first rest. fn.fn_blocks = first::rest` by
    (Cases_on `fn.fn_blocks` >> gvs[wf_function_def, fn_has_entry_def]) >>
  `fn_entry_label fn = SOME first.bb_label` by simp[fn_entry_label_def, entry_block_def] >>
  `EVERY bb_well_formed fn.fn_blocks /\ ALL_DISTINCT (fn_labels fn)` by
    (fs[wf_function_def, EVERY_MEM] >> metis_tac[]) >>
  `!d fs. ALOOKUP (current_frontier_map fn) d = SOME fs ==> ~MEM first.bb_label fs` by
    (rpt strip_tac >> `MEM d (fn_labels fn)` by metis_tac[current_frontier_key] >>
     drule_all current_frontier_not_entry >> simp[]) >>
  `EVERY (\b. b.bb_label = first.bb_label ==>
      MAP (\i. i.inst_opcode) b.bb_instructions = MAP (\i. i.inst_opcode) first.bb_instructions)
    fn.fn_blocks /\ ~MEM PHI (MAP (\i. i.inst_opcode) first.bb_instructions)` by
    (gvs[fn_labels_def, first_block_no_phi_def, EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  `EVERY (\b. EVERY (\i. b.bb_label <> first.bb_label ==> ~is_param_opcode i.inst_opcode)
       b.bb_instructions) fn.fn_blocks` by
    (fs[no_param_insts_def, EVERY_MEM] >> metis_tac[]) >>
  `EVERY bb_well_formed fn0.fn_blocks` by
    metis_tac[current_structural_certificate_blocks_well_formed] >>
  qpat_x_assum `current_structural_certificate _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [current_structural_certificate_def]) >>
  drule (cj 1 current_tree_trace_projection) >> strip_tac >>
  `EVERY (\b. b.bb_label = first.bb_label ==>
      MAP (\i. i.inst_opcode) b.bb_instructions = MAP (\i. i.inst_opcode) first.bb_instructions)
    fn0.fn_blocks` by
    (simp[] >> irule simplify_current_phis_if_entry_op_seq >> simp[] >>
     drule (cj 1 rename_current_blocks_entry_op_seq) >> disch_then irule >>
     metis_tac[add_phi_nodes_supply_entry_op_seq]) >>
  `EVERY (\b. EVERY (\i. b.bb_label <> first.bb_label ==> ~is_param_opcode i.inst_opcode)
       b.bb_instructions) fn0.fn_blocks` by
    (simp[] >> ho_match_mp_tac simplify_current_phis_if_opcodes >>
     simp[is_param_opcode_def] >>
     drule (cj 1 rename_current_blocks_opcodes) >>
     disch_then (qspec_then `\lbl op. lbl <> first.bb_label ==> ~is_param_opcode op`
       (irule o BETA_RULE)) >>
     drule add_phi_nodes_supply_opcodes >>
     disch_then (qspec_then `\lbl op. lbl <> first.bb_label ==> ~is_param_opcode op`
       (irule o BETA_RULE)) >>
     simp[is_param_opcode_def]) >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM (cj 2 MAP_ID)))) >>
  simp_tac bool_ss [MAP_EQ_f, combinTheory.I_THM] >> rpt strip_tac >>
  irule make_ssa_order_block_id >>
  conj_tac >- metis_tac[EVERY_MEM] >>
  rename1 `MEM b fn0.fn_blocks` >>
  `bb_well_formed b` by metis_tac[EVERY_MEM] >>
  Cases_on `b.bb_label = first.bb_label`
  >- (irule pseudos_prefix_same_opcodes >> qexists_tac `first` >>
      gvs[fn_pseudos_prefix_def, EVERY_MEM]) >>
  irule pseudos_prefix_no_params >>
  fs[EVERY_MEM] >> metis_tac[]
QED
