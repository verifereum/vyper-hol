Theory dftPacketRevertForward
Ancestors
  dftGasInvForwardFunction dftGasInvForwardOrder dftGasInvForwardPair
  dftNonSsa dftRunRel dftDefs dftWf o2UnitShapeDefs
  contextCodegenRel venomWf venomInst venomExecProps venomExecProofs list

Theorem dft_revert_forward_block_image[local]:
  dft_fn_rel fn (dft_fn fn) /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  EVERY (inst_shape_ok_at shape) bb.bb_instructions /\ revert_forward_at bb i ==>
  lookup_block lbl (dft_fn fn).fn_blocks = SOME bb \/
  lookup_block lbl (dft_fn fn).fn_blocks = SOME (dft_block [] bb)
Proof
  strip_tac >>
  irule dft_empty_successor_block_image >> simp[] >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `wf_function fn` by fs[dft_fn_rel_def] >>
  `?k j. revert_forward_pair bb k j` by metis_tac[revert_forward_at_def] >>
  metis_tac[inv_order_forward_block_successors_at]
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
