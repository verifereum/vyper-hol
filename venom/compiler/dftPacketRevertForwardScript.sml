Theory dftPacketRevertForward
Ancestors
  dftGasInvForwardFunction dftGasInvForwardOrder dftGasInvForwardPair
  dftNonSsa dftRunRel dftDefs dftWf o2UnitShapeDefs unitShapeDefs
  contextCodegenRel cfgHelpers stackOrderDefs stackOrderInternalDefs
  venomWf venomInst venomExecProps venomExecProofs list rich_list finite_map

Theorem dft_revert_label_positions_at:
  inst_shape_ok_at shape inst /\ inst.inst_opcode = REVERT ==>
  label_positions_ok inst
Proof
  Cases_on `shape` >> strip_tac >>
  fs[inst_shape_ok_at_def, inst_shape_ok_def, o2_label_positions_ok_def]
QED

Theorem dft_forward_pair_last_revert[local]:
  bb_well_formed bb /\ revert_forward_pair bb i j ==>
  (LAST bb.bb_instructions).inst_opcode = REVERT
Proof
  strip_tac >>
  qpat_x_assum `revert_forward_pair _ _ _` mp_tac >>
  simp[revert_forward_pair_def, get_instruction_def] >> strip_tac >>
  `j = PRE (LENGTH bb.bb_instructions)` by
    (gvs[bb_well_formed_def] >>
     first_x_assum irule >> simp[is_terminator_def]) >>
  gvs[bb_well_formed_def, LAST_EL]
QED

Theorem dft_block_no_successors:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  get_successors (LAST bb.bb_instructions) = [] ==>
  cfg_succs_of (cfg_analyze fn) bb.bb_label = []
Proof
  strip_tac >>
  simp[cfg_analyze_succs] >>
  `fmap_lookup_list (build_succs fn.fn_blocks) bb.bb_label = bb_succs bb` by
    (irule cfg_succs_of_build_succs >> gvs[wf_function_def, fn_labels_def]) >>
  simp[] >> Cases_on `bb.bb_instructions` >> gvs[bb_succs_def]
QED

Theorem dft_empty_successor_block_image:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  cfg_succs_of (cfg_analyze fn) bb.bb_label = [] ==>
  lookup_block lbl (dft_fn fn).fn_blocks = SOME bb \/
  lookup_block lbl (dft_fn fn).fn_blocks = SOME (dft_block [] bb)
Proof
  strip_tac >>
  `bb.bb_label = lbl` by metis_tac[venomExecPropsTheory.lookup_block_label] >>
  `!lr cur ft. so_get_stack (cfg_analyze fn) lr cur ft bb.bb_label = ([],ft)` by
    simp[so_get_stack_def, so_merge_def] >>
  simp[dft_fn_def] >> pairarg_tac >> simp[] >>
  rename1 `FUNPOW _ _ _ = (final_st,tail)` >>
  ` (lookup_block bb.bb_label final_st.dls_blocks = SOME bb /\
      FLOOKUP final_st.dls_last_order bb.bb_label = NONE) \/
    (lookup_block bb.bb_label final_st.dls_blocks = SOME (dft_block [] bb) /\
      FLOOKUP final_st.dls_last_order bb.bb_label = SOME [])` by
    (qpat_x_assum `FUNPOW _ _ _ = _`
       (mp_tac o AP_TERM ``FST : dft_loop_state # (string list # bool) -> dft_loop_state``) >>
     simp[] >> disch_then (SUBST1_TAC o SYM) >>
     qpat_assum `bb.bb_label = lbl` (SUBST1_TAC o SYM) >>
     irule inv_forward_loop_lookup >> simp[]) >>
  metis_tac[]
QED

Theorem dft_revert_forward_block_image[local]:
  dft_fn_rel fn (dft_fn fn) /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  EVERY (inst_shape_ok_at shape) bb.bb_instructions /\ revert_forward_at bb i ==>
  lookup_block lbl (dft_fn fn).fn_blocks = SOME bb \/
  lookup_block lbl (dft_fn fn).fn_blocks = SOME (dft_block [] bb)
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `wf_function fn` by fs[dft_fn_rel_def] >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `?k j. revert_forward_pair bb k j` by metis_tac[revert_forward_at_def] >>
  `(LAST bb.bb_instructions).inst_opcode = REVERT` by
    metis_tac[dft_forward_pair_last_revert] >>
  `inst_shape_ok_at shape (LAST bb.bb_instructions)` by
    (gvs[EVERY_MEM] >> metis_tac[MEM_LAST_NOT_NIL, bb_well_formed_def]) >>
  `get_successors (LAST bb.bb_instructions) = []` by
    metis_tac[dft_revert_label_positions_at, inv_order_revert_successors] >>
  drule_all dft_block_no_successors >> strip_tac >>
  drule_all dft_empty_successor_block_image >> simp[]
QED

Theorem dft_revert_forward_empty_schedule[local]:
  dft_fn_rel fn (dft_fn fn) /\ MEM bb fn.fn_blocks /\
  revert_forward_at bb i /\ get_instruction bb i = SOME inst ==>
  ?k. get_instruction (dft_block [] bb) k = SOME inst /\
      revert_forward_at (dft_block [] bb) k
Proof
  simp[revert_forward_at_def] >> strip_tac
  >- (`?rev. get_instruction bb j = SOME rev` by
        metis_tac[revert_forward_pair_def] >>
      drule_all inv_forward_block_pair >> metis_tac[]) >>
  `?copy. get_instruction bb j = SOME copy` by
    metis_tac[revert_forward_pair_def] >>
  drule_all inv_forward_block_pair >> metis_tac[]
QED

Theorem dft_packet_revert_forward_at:
  dft_fn_rel fn (dft_fn fn) /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl (dft_fn fn).fn_blocks = SOME bt /\
  EVERY (inst_shape_ok_at shape) bb.bb_instructions /\
  get_instruction bb i = SOME inst /\ get_instruction bt k = SOME inst /\
  revert_forward_at bb i ==> revert_forward_at bt k
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `wf_function fn` by fs[dft_fn_rel_def] >>
  `ALL_DISTINCT (MAP (\x. x.inst_id) bb.bb_instructions)` by
    metis_tac[wf_fn_block_inst_ids_distinct] >>
  drule_all dft_revert_forward_block_image >> strip_tac >> gvs[]
  >- (`i = k` by
        (gvs[get_instruction_def] >>
         metis_tac[ALL_DISTINCT_EL_IMP, EL_MAP, LENGTH_MAP]) >> gvs[]) >>
  drule_all dft_revert_forward_empty_schedule >> strip_tac >>
  `ALL_DISTINCT (MAP (\x. x.inst_id) (dft_block [] bb).bb_instructions)` by
    simp[dft_block_distinct_ids] >>
  rename1 `get_instruction (dft_block [] bb) k' = SOME inst` >>
  `k' = k` by
    (gvs[get_instruction_def] >>
     metis_tac[ALL_DISTINCT_EL_IMP, EL_MAP, LENGTH_MAP]) >> gvs[]
QED

Theorem dft_packet_revert_forward_state_at:
  dft_fn_rel fn (dft_fn fn) /\
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb (dft_fn fn).fn_blocks = SOME bt /\
  EVERY (inst_shape_ok_at shape) bb.bb_instructions /\
  u.vs_current_bb = s.vs_current_bb /\ active_inst fn inst u /\
  get_instruction bt s.vs_inst_idx = SOME inst /\
  in_revert_forward fn u ==> in_revert_forward (dft_fn fn) s
Proof
  strip_tac >>
  `wf_function fn` by fs[dft_fn_rel_def] >>
  `get_instruction bb u.vs_inst_idx = SOME inst` by
    (qpat_x_assum `active_inst fn inst u` mp_tac >>
     simp[active_inst_def] >> strip_tac >>
     rename1 `MEM actual fn.fn_blocks` >>
     `lookup_block u.vs_current_bb fn.fn_blocks = SOME actual` by
       (irule MEM_lookup_block >> gvs[wf_function_def, fn_labels_def]) >>
     gvs[get_instruction_def]) >>
  `revert_forward_at bb u.vs_inst_idx` by gvs[in_revert_forward_def] >>
  `revert_forward_at bt s.vs_inst_idx` by
    (irule dft_packet_revert_forward_at >> metis_tac[]) >>
  fs[in_revert_forward_def]
QED
