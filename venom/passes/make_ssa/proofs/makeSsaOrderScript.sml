Theory makeSsaOrder
Ancestors
  makeSsaDefs dftFrontEquiv simplifyCfgStruct venomWf venomInst list rich_list
  makeSsaOrderBasic sorting venomWfProps fmpStepChunk fmpStepList

Theorem make_ssa_order_block_terminators[local]:
  bb_well_formed bb ==>
  FILTER (\i. is_terminator i.inst_opcode) bb.bb_instructions =
    [LAST bb.bb_instructions]
Proof
  strip_tac >>
  drule bb_well_formed_front_nonterminators >> strip_tac >>
  fs[bb_well_formed_def] >>
  CONV_TAC (LAND_CONV (RAND_CONV
    (REWR_CONV (GSYM (MATCH_MP APPEND_FRONT_LAST
      (ASSUME ``bb.bb_instructions <> []``)))))) >>
  simp[FILTER_APPEND_DISTRIB, FILTER_EQ_NIL, ETA_AX]
QED

Theorem make_ssa_order_block_id:
  bb_well_formed bb /\ pseudos_prefix bb ==> make_ssa_order_block bb = bb
Proof
  strip_tac >>
  drule_all pseudos_prefix_front_decomposition >> strip_tac >>
  drule make_ssa_order_block_terminators >> strip_tac >>
  fs[bb_well_formed_def] >>
  simp[make_ssa_order_block_def, venomInstTheory.basic_block_component_equality] >>
  metis_tac[APPEND_ASSOC, APPEND_FRONT_LAST]
QED

Theorem make_ssa_order_block_well_formed:
  bb_well_formed bb ==> bb_well_formed (make_ssa_order_block bb)
Proof
  strip_tac >> drule make_ssa_order_block_terminators >> strip_tac >>
  `is_terminator (LAST bb.bb_instructions).inst_opcode` by fs[bb_well_formed_def] >>
  `!op. is_terminator op ==> ~is_pseudo op` by
    (Cases >> simp[is_terminator_def, is_pseudo_def]) >>
  `!op. op = PHI ==> is_pseudo op` by simp[is_pseudo_def] >>
  simp[make_ssa_order_block_def, bb_well_formed_list, list_terminal_append,
       list_terminal_def, EVERY_MEM, MEM_FILTER] >>
  conj_tac >- metis_tac[] >>
  `bb.bb_instructions =
    FILTER (\i. i.inst_opcode = PHI) bb.bb_instructions ++
    FILTER (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
    (ho_match_mp_tac prefix_filter_partition >> fs[bb_well_formed_def]) >>
  `FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions =
    FILTER (\i. i.inst_opcode = PHI) bb.bb_instructions ++
    FILTER (\i. is_pseudo i.inst_opcode)
      (FILTER (\i. i.inst_opcode <> PHI) bb.bb_instructions)` by
    (qpat_x_assum `bb.bb_instructions = _` (fn th =>
      CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV th)))) >>
     simp[FILTER_APPEND_DISTRIB, FILTER_EQ_ID, EVERY_MEM, MEM_FILTER]) >>
  pop_assum (fn th => simp[th, list_prefix_append, list_prefix_def,
    EVERY_MEM, MEM_FILTER]) >>
  rpt conj_tac
  >- (irule list_prefix_every >> simp[EVERY_MEM, MEM_FILTER])
  >- (irule list_prefix_none >> simp[EVERY_MEM, MEM_FILTER])
  >- (irule list_prefix_none >> simp[EVERY_MEM, MEM_FILTER] >> metis_tac[])
  >> metis_tac[]
QED

Theorem make_ssa_order_block_pseudos_prefix:
  pseudos_prefix (make_ssa_order_block bb)
Proof
  simp[pseudos_prefix_def, GSYM list_prefix_indexed,
       make_ssa_order_block_def, list_prefix_append] >>
  `!op. is_terminator op ==> ~is_pseudo op` by
    (Cases >> simp[is_terminator_def, is_pseudo_def]) >>
  simp[list_prefix_every, list_prefix_none, EVERY_MEM, MEM_FILTER] >>
  metis_tac[list_prefix_every, list_prefix_none, EVERY_MEM, MEM_FILTER]
QED

Theorem make_ssa_order_blocks_insts_mem[simp]:
  MEM i (fn_insts_blocks (MAP make_ssa_order_block bbs)) <=>
  MEM i (fn_insts_blocks bbs)
Proof
  Induct_on `bbs` >> simp[fn_insts_blocks_def] >>
  metis_tac[make_ssa_order_block_insts_perm, PERM_MEM_EQ]
QED

Theorem make_ssa_order_insts_perm:
  PERM (fn_insts_blocks bbs) (fn_insts_blocks (MAP make_ssa_order_block bbs))
Proof
  Induct_on `bbs` >> simp[fn_insts_blocks_def] >>
  gen_tac >> irule PERM_CONG >>
  metis_tac[make_ssa_order_block_insts_perm, PERM_SYM]
QED

Theorem make_ssa_order_ssa_form:
  ssa_form fn ==> ssa_form (fn with fn_blocks := MAP make_ssa_order_block fn.fn_blocks)
Proof
  simp[ssa_form_def, fn_insts_def] >> strip_tac >>
  assume_tac (Q.INST [`bbs` |-> `fn.fn_blocks`] make_ssa_order_insts_perm) >>
  drule (Q.ISPEC `instruction_inst_outputs` PERM_MAP) >> strip_tac >>
  drule PERM_FLAT >> metis_tac[ALL_DISTINCT_PERM]
QED

Theorem make_ssa_order_block_every_inst:
  EVERY P (make_ssa_order_block bb).bb_instructions <=>
  EVERY P bb.bb_instructions
Proof
  simp[EVERY_MEM] >>
  metis_tac[make_ssa_order_block_insts_perm, PERM_MEM_EQ]
QED

Theorem make_ssa_order_block_label:
  (make_ssa_order_block bb).bb_label = bb.bb_label
Proof
  simp[make_ssa_order_block_def]
QED

Theorem make_ssa_order_block_phi_free:
  bb_well_formed bb /\ EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions ==>
  (make_ssa_order_block bb).bb_instructions =
    FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions ++
    FILTER (\i. ~is_param_opcode i.inst_opcode) bb.bb_instructions
Proof
  strip_tac >>
  drule make_ssa_order_block_terminators >> strip_tac >>
  drule bb_well_formed_front_nonterminators >> strip_tac >>
  `bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode`
    by fs[bb_well_formed_def] >>
  `!op. is_terminator op ==> ~is_param_opcode op` by
    (Cases >> simp[is_terminator_def, is_param_opcode_iff]) >>
  `!op. op <> PHI ==> (is_pseudo op <=> is_param_opcode op)` by
    (Cases >> simp[is_pseudo_def, is_param_opcode_iff]) >>
  simp[make_ssa_order_block_def] >>
  `FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions =
   FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions` by
    fs[FILTER_EQ, EVERY_MEM] >>
  simp[] >>
  `bb.bb_instructions = FRONT bb.bb_instructions ++ [LAST bb.bb_instructions]`
    by metis_tac[APPEND_FRONT_LAST] >>
  pop_assum (fn th => CONV_TAC (LAND_CONV (LAND_CONV (RAND_CONV (REWR_CONV th))) THENC
                               RAND_CONV (RAND_CONV (REWR_CONV th)))) >>
  simp[FILTER_APPEND_DISTRIB] >>
  fs[FILTER_EQ, EVERY_MEM] >> metis_tac[MEM_FRONT_NOT_NIL]
QED

Theorem make_ssa_order_block_phi_split:
  bb_well_formed bb ==>
  ?phis rest.
    bb.bb_instructions = phis ++ rest /\
    EVERY (\i. i.inst_opcode = PHI) phis /\
    EVERY (\i. i.inst_opcode <> PHI) rest /\
    bb_well_formed (bb with bb_instructions := rest) /\
    (make_ssa_order_block bb).bb_instructions = phis ++
      (make_ssa_order_block (bb with bb_instructions := rest)).bb_instructions
Proof
  strip_tac >>
  `?phis rest. bb.bb_instructions = phis ++ rest /\
    EVERY (\i. i.inst_opcode = PHI) phis /\
    EVERY (\i. i.inst_opcode <> PHI) rest` by
    (qspecl_then [`\i. i.inst_opcode = PHI`, `bb.bb_instructions`] mp_tac every_prefix_split >>
     fs[bb_well_formed_def] >> metis_tac[]) >>
  qexistsl_tac [`phis`, `rest`] >> simp[] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) phis` by
    fs[EVERY_MEM, is_terminator_def] >>
  `rest <> []` by
    (strip_tac >> gvs[bb_well_formed_def] >>
     fs[EVERY_MEM] >> metis_tac[LAST_MEM]) >>
  conj_tac
  >- (fs[bb_well_formed_list, list_terminal_append] >>
      metis_tac[list_prefix_none]) >>
  `FILTER (\i. is_pseudo i.inst_opcode) phis = phis /\
   FILTER (\i. ~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode) phis = [] /\
   FILTER (\i. is_terminator i.inst_opcode) phis = []` by
    fs[FILTER_EQ_ID, FILTER_EQ_NIL, EVERY_MEM, is_pseudo_def] >>
  simp[make_ssa_order_block_def, FILTER_APPEND_DISTRIB]
QED
