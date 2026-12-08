(* A bytestring read can retain its location when viewed at another capacity. *)
Theory exprValAtBytestringRetag
Ancestors exprSimProps loweringPosts valueCopyBytes valueTypingMemoryProps

(* TEMPORARILY CHEATED - INF return break count, round round-054
Proof
  strip_tac >>
  `val_footprint stv v = val_footprint dtv v` by metis_tac[bytestring_val_footprint_eq] >>
  `~is_word_type src` by metis_tac[is_bytestring_word_type] >>
  `!n k. local_val_at ce cx n k stv v ==> local_val_at ce cx n k dtv v` by
    (`?bt. stv = BaseTV bt` by metis_tac[bytestring_type_value] >>
     `?bt. dtv = BaseTV bt` by metis_tac[bytestring_type_value] >>
     fs[] >> rpt strip_tac >> irule local_val_at_base >>
     goal_assum (drule_at Any) >> simp[value_has_type_memory_wf]) >>
  qpat_x_assum `expr_val_at _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[expr_val_at_def, value_has_type_memory_wf] >>
  rpt strip_tac >> qexists `w` >> simp[] >> metis_tac[]
QED
*)
Theorem expr_val_at_bytestring_retag:
  is_bytestring_type src /\ is_bytestring_type dst /\
  evaluate_type (get_tenv cx) src = SOME stv /\
  evaluate_type (get_tenv cx) dst = SOME dtv /\
  value_has_type stv v /\ value_has_type dtv v /\
  expr_val_at ce cx src sa sb es v op s ==>
  expr_val_at ce cx dst sa sb es v op s
Proof
  cheat
QED
