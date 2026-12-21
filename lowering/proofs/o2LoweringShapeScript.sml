Theory o2LoweringShape
Ancestors
  loweringShapeDefs o2UnitShapeDefs list

Theorem shape_mode_extends_inst_shape_at:
  loweringShapeDefs$shape_mode_extends VP static internal LP st st' ==>
  EVERY (\inst. inst_shape_ok_at shape inst \/
               ~static /\ lowered_restore_ok (fn_suffix (all_blocks st')) inst)
    (added_insts st st')
Proof
  strip_tac >> fs[shape_mode_extends_def] >>
  irule EVERY_MONOTONIC >>
  qpat_assum `EVERY (\inst. lowered_inst_mode_ok _ _ inst \/ _) _`
    (irule_at Any) >>
  simp[lowered_inst_mode_ok_def] >> rpt strip_tac >>
  Cases_on `shape` >> simp[] >>
  disj1_tac >> irule inst_shape_ok_at_o2_from_o1 >> simp[]
QED
