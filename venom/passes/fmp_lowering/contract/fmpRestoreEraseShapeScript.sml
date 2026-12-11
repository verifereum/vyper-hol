Theory fmpRestoreEraseShape
Ancestors
  fmpRestoreErase fmpRestoreEraseProps fmpRestoreCheck fmpStepList
  venomFnScheduleRunner irSupply venomWfProps venomWf venomInst list rich_list

Theorem fmp_strip_fn_labels[simp]:
  fn_labels (strip_dalloca_restores fn) = fn_labels fn
Proof
  simp[strip_dalloca_restores_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF]
QED

Theorem fmp_strip_entry_label[simp]:
  fn_entry_label (strip_dalloca_restores fn) = fn_entry_label fn
Proof
  Cases_on `fn.fn_blocks` >>
  simp[strip_dalloca_restores_def, fn_entry_label_def, entry_block_def]
QED

Theorem fmp_strip_pre_fmp_syntax:
  pre_fmp_syntax_ok fn ==> pre_fmp_syntax_ok (strip_dalloca_restores fn)
Proof
  rw[pre_fmp_syntax_ok_def, strip_dalloca_restores_insts, EVERY_MEM, MEM_FILTER] >>
  metis_tac[]
QED

Theorem fmp_strip_fn_ids_distinct:
  fn_inst_ids_distinct fn ==> fn_inst_ids_distinct (strip_dalloca_restores fn)
Proof
  `!fn. fn_inst_ids_distinct fn <=> ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn))` by
    simp[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_flat,
         MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  simp[strip_dalloca_restores_insts] >>
  qspec_tac (`fn_insts fn`, `insts`) >>
  Induct >> simp[] >> gen_tac >>
  Cases_on `h.inst_opcode = SETFMP` >> simp[MEM_MAP, MEM_FILTER] >>
  metis_tac[]
QED

Theorem fmp_strip_supply_covers:
  ir_supply_covers_fn s fn ==> ir_supply_covers_fn s (strip_dalloca_restores fn)
Proof
  simp[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM,
       fn_ir_inst_ids_def, fn_ir_vars_def, fn_ir_labels_def,
       block_ir_inst_ids_def, block_ir_vars_def, block_ir_labels_def,
       MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS, strip_dalloca_restores_def] >>
  rpt strip_tac >> gvs[MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  metis_tac[]
QED
