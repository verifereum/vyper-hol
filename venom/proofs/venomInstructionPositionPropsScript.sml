Theory venomInstructionPositionProps
Ancestors
  venomFnInstsProofs venomWf list

Theorem fn_inst_ids_distinct_position_unique:
  fn_inst_ids_distinct fn /\ MEM bb fn.fn_blocks /\ MEM cb fn.fn_blocks /\
  i < LENGTH bb.bb_instructions /\ j < LENGTH cb.bb_instructions /\
  (EL i bb.bb_instructions).inst_id = (EL j cb.bb_instructions).inst_id ==>
  bb = cb /\ i = j
Proof
  strip_tac >>
  `bb = cb` by
    (qspecl_then [`fn.fn_blocks`, `\b. MAP (\k. k.inst_id) b.bb_instructions`,
       `bb`, `cb`, `(EL i bb.bb_instructions).inst_id`]
       mp_tac all_distinct_flat_map_unique >>
     fs[fn_inst_ids_distinct_def, MEM_MAP] >> metis_tac[EL_MEM]) >>
  qpat_x_assum `bb = cb` SUBST_ALL_TAC >>
  `EL i (MAP (\k. k.inst_id) cb.bb_instructions) =
   EL j (MAP (\k. k.inst_id) cb.bb_instructions)` by simp[EL_MAP] >>
  metis_tac[ALL_DISTINCT_EL_IMP, LENGTH_MAP, fn_inst_ids_block_distinct]
QED
