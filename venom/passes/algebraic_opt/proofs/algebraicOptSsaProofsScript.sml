Theory algebraicOptSsaProofs
Ancestors
  algebraicOptDefs venomWf venomFnScheduleRunner venomInst
  algebraicOptSupplyProofs algebraicOptShapeProofs
  algebraicOptSsaMainProofs algebraicOptSsaCmpProofs
  list pred_set venomFnInstsProofs

Theorem ao_offset_blocks_projection[local]:
  !bbs.
    MAP (\i. i.inst_id) (fn_insts_blocks
      (MAP (\bb. bb with bb_instructions := MAP ao_handle_offset_inst bb.bb_instructions) bbs)) =
      MAP (\i. i.inst_id) (fn_insts_blocks bbs) /\
    MAP (\i. i.inst_outputs) (fn_insts_blocks
      (MAP (\bb. bb with bb_instructions := MAP ao_handle_offset_inst bb.bb_instructions) bbs)) =
      MAP (\i. i.inst_outputs) (fn_insts_blocks bbs)
Proof
  Induct >> simp[fn_insts_blocks_def, MAP_APPEND, MAP_MAP_o, combinTheory.o_DEF,
                 ao_handle_offset_inst_shape]
QED

Theorem ao_post_flip_cmp_ssa[local]:
  ssa_form (ao_post_flip_cmp_function fn) <=> ssa_form fn
Proof
  simp[ssa_form_def, fn_insts_def, fn_insts_blocks_flat,
       ao_post_flip_cmp_function_def, MAP_FLAT, MAP_MAP_o,
       combinTheory.o_DEF, ao_post_flip_cmp_inst_shape]
QED

Theorem ao_preserves_ssa_form_proof:
  !sup fn fn' sup'.
    wf_function fn /\
    ssa_form fn /\
    ir_supply_covers_fn sup fn /\
    ao_transform_function_supply sup fn = (fn', sup') ==>
    ssa_form fn'
Proof
  map_every qx_gen_tac [`s`,`fn`,`out`,`t`] >> strip_tac >>
  drule ao_initial_output_coverage >> strip_tac >>
  drule ao_initial_inst_id_bound >> strip_tac >>
  drule ao_initial_inst_ids_distinct >> strip_tac >>
  qabbrev_tac `fn0 = fn with fn_blocks :=
    MAP (\bb. bb with bb_instructions := MAP ao_handle_offset_inst bb.bb_instructions)
      fn.fn_blocks` >>
  Cases_on `FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
    (fn0,s) (ao_places fn0)` >>
  rename1 `_ = (mid,s1)` >>
  `out = ao_post_flip_cmp_function mid` by
    fs[ao_transform_function_supply_def, Abbr `fn0`] >>
  simp[ao_post_flip_cmp_ssa] >> simp[ssa_form_def] >>
  `MAP (\i. i.inst_id) (fn_insts fn0) = MAP (\i. i.inst_id) (fn_insts fn) /\
   MAP (\i. i.inst_outputs) (fn_insts fn0) = MAP (\i. i.inst_outputs) (fn_insts fn)` by
    simp[Abbr `fn0`, fn_insts_def, ao_offset_blocks_projection] >>
  `EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn0)` by
    (qpat_assum `MAP (\i. i.inst_id) (fn_insts fn0) = _`
       (mp_tac o AP_TERM ``EVERY (\n. n < s.irs_next_inst)``) >>
     simp[EVERY_MAP, combinTheory.o_DEF]) >>
  mp_tac (Q.INST [`ra` |-> `range_analyze fn`,
    `targets` |-> `ao_compute_fn_iszero_targets fn0`]
    (Q.SPECL [`ao_places fn0`,`fn0`,`s`,`mid`,`s1`,`{}`,`{}`]
      ao_transform_blocks_supply_frame)) >>
  fs[ssa_form_def]
QED
