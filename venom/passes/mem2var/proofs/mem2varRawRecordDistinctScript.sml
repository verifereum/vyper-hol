Theory mem2varRawRecordDistinct
Ancestors
  mem2varProofs mem2varDefs mem2varBlockSimHelpers venomInst venomWf
  venomFnInstsProofs passTransform list

Theorem m2v_rewrite_records[local]:
  ALL_DISTINCT (m2v_rewrite_inst f i) /\
  EVERY (\j. j.inst_id = i.inst_id) (m2v_rewrite_inst f i)
Proof
  simp[m2v_rewrite_inst_def] >> CASE_TAC >> simp[] >>
  PairCases_on `x` >> simp[m2v_promote_inst_def] >>
  rpt (CASE_TAC >> gvs[]) >>
  simp[instruction_component_equality]
QED

Theorem m2v_rewrite_list_records[local]:
  !xs f. ALL_DISTINCT (MAP (\i. i.inst_id) xs) ==>
    ALL_DISTINCT (FLAT (MAP (m2v_rewrite_inst f) xs))
Proof
  Induct >> simp[ALL_DISTINCT_APPEND, MEM_FLAT, MEM_MAP, EVERY_MEM, PULL_EXISTS] >>
  rpt strip_tac >> simp[m2v_rewrite_records] >>
  CCONTR_TAC >> fs[] >>
  `e.inst_id = h.inst_id` by
    (mp_tac (Q.INST [`i` |-> `h`, `f` |-> `f`] m2v_rewrite_records) >> simp[EVERY_MEM]) >>
  `e.inst_id = y.inst_id` by
    (mp_tac (Q.INST [`i` |-> `y`, `f` |-> `f`] m2v_rewrite_records) >> simp[EVERY_MEM] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem m2v_raw_distinct_block_insts:
  wf_function f ==>
  EVERY (\bb. ALL_DISTINCT bb.bb_instructions) (m2v_transform_function_raw f).fn_blocks
Proof
  simp[m2v_transform_eq_fmt, function_map_transform_def, EVERY_MAP, EVERY_MEM, MEM_MAP, PULL_EXISTS,
       m2v_bt_instructions] >> rpt strip_tac >>
  irule m2v_rewrite_list_records >>
  metis_tac[wf_function_def, fn_inst_ids_block_distinct]
QED
