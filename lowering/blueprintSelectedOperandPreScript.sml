(* The legacy constructor-row bind still requires singleton operand readiness. *)
Theory blueprintSelectedOperandPre
Ancestors
  bodyCreateOperandPreMods exprSimSource exprSimHypsDefs supportedExprTraverse
  vyperTypeCallGraph list

Theorem create_selected_operand_pre_singleton:
  expr_body_pre cenv cx env (Call ann (CreateTarget kind salted rof ks) args dflt) entry /\
  MEM e args /\ expr_sim_inv cenv cx env u ==>
  expr_body_pre cenv cx env e u
Proof
  simp[expr_body_pre_split_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac
  >- (irule create_operand_pre_mods >>
      qpat_assum `expr_body_pre_mods _ _ _ _ (Call _ _ _ _) _` (irule_at Any) >>
      fs[expr_sim_inv_split_def]) >>
  simp[] >> conj_tac
  >- (irule int_calls_exprs_every_mem >> qexists `args` >> fs[int_calls_expr_def]) >>
  fs[supported_expr_exists_def, supported_exprs_exists_every, EXISTS_MEM] >>
  metis_tac[]
QED
