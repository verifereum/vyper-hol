Theory o2LoweringShape
Ancestors
  loweringShapeDefs o2UnitShapeDefs list

Theorem shape_mode_extends_inst_shape_at:
  shape_mode_extends static internal LP st st' ==>
  EVERY (\inst. inst_shape_ok_at shape inst \/
               ~static /\ lowered_restore_ok (fn_suffix (all_blocks st')) inst)
    (added_insts st st')
Proof
  rw[shape_mode_extends_def, EVERY_MEM] >>
  qpat_x_assum `!i. MEM i (added_insts st st') ==> _`
    (qspec_then `inst` mp_tac) >> simp[lowered_inst_mode_ok_def] >>
  strip_tac >> Cases_on `shape` >> asm_simp_tac (srw_ss()) [] >>
  disj1_tac >> irule inst_shape_ok_at_o2_from_o1 >> simp[]
QED
