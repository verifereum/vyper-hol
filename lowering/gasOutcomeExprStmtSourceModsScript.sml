(* Expression-statement composition with the source evaluation available
   to the successful continuation. *)
Theory gasOutcomeExprStmtSourceMods
Ancestors
  gasOutcomeExprStmtMods gasOutcomeFullBindMods

Theorem gas_outcome_full_mods_expr_stmt_post_source:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_expr cx e) (es,s,G,tn) Q R /\
  (!gs tv ee. eval_expr cx e (es with gas_obs := gs) = (INL tv,ee) ==>
              ~is_HashMapRef tv) /\
  (!H gs res ee G' tn' t.
    eval_expr cx e (es with gas_obs := gs) = (res,ee) /\
    Q H res ee G' tn' t /\ ~t.vs_halted ==>
    ?tv. res = INL tv /\ Q' H (INL ()) ee G' tn' t) /\
  (!H res ee gt r. R H res ee gt r ==> ?exc. res = INR exc /\ R' H (INR exc) ee gt r) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_stmt cx (Expr e)) (es,s,G,tn) Q' R'
Proof
  strip_tac >> irule gas_outcome_full_mods_expr_stmt >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`\H res ee G' tn' t. (?tv. res = INL tv) /\ Q' H (INL ()) ee G' tn' t`, `R`] >>
  simp[] >>
  irule gas_outcome_full_mods_post_source >>
  qexistsl_tac [`Q`,`R`] >> simp[] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!tail. _` (qspec_then `[]` mp_tac) >>
  `ee with gas_obs := [] = ee` by
    simp[vyperStateTheory.evaluation_state_component_equality] >>
  simp[] >> strip_tac >>
  qpat_assum `!H gs res ee G' tn' t. _` drule >>
  disch_then (drule_all_then strip_assume_tac) >> simp[]
QED
