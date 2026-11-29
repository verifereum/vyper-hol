(* Linked typing and entry preconditions for ECRecover's operands. *)
Theory bodyECRecoverOperandReadyMods
Ancestors
  exprSimPrecompiles exprBodyPreProps exprSimHypsDefs bodyFullWordNotSource[qualified]
  compileEnv vyperTypeSystem vyperValue vyperState vyperAST list

Theorem ecrecover_member_type[local]:
  well_typed_builtin_app ann ECRecover (MAP expr_type args) /\ MEM e args ==>
  is_word_type (expr_type e) /\
  ?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv
Proof
  strip_tac >> drule ecrecover_typing >> simp[] >> strip_tac >>
  gvs[LENGTH_EQ_NUM_compute] >> gvs[is_word_type_def, evaluate_type_def]
QED

Theorem ecrecover_operand_ready_mods:
  expr_body_pre_mods mods ce cx env (Builtin ann ECRecover args) entry ==>
  well_typed_builtin_app ann ECRecover (MAP expr_type args) /\
  ann = BaseT AddressT /\ LENGTH args = 4 /\
  (!e. MEM e args ==>
     is_word_type (expr_type e) /\
     (?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv) /\
     !st. expr_sim_inv_mods mods ce cx env st ==>
          expr_body_pre_mods mods ce cx env e st)
Proof
  strip_tac >>
  `well_typed_builtin_app ann ECRecover (MAP expr_type args)` by
    (drule expr_body_pre_mods_well_typed >> simp[Once well_typed_expr_def]) >>
  `ann = BaseT AddressT /\ LENGTH args = 4` by (drule ecrecover_typing >> simp[]) >>
  simp[] >> gen_tac >> strip_tac >>
  drule_all_then strip_assume_tac ecrecover_member_type >>
  simp[] >> rpt strip_tac >>
  irule bodyFullWordNotSourceTheory.expr_body_pre_mods_builtin_arg >>
  qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ ECRecover _) _`
    (irule_at Any) >> simp[]
QED
