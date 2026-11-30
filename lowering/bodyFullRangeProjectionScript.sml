Theory bodyFullRangeProjection
Ancestors bodyFullPreds
  bodyFullPredsMods[qualified]

Theorem body_iterator_full_ok_range:
  !cx e1 e2. body_iterator_full_ok_mods mods exps cx (Range e1 e2) ==>
    body_expr_full_ok_mods mods exps cx e1 /\
    ((?s tv t s1 v t1. eval_expr cx e1 s = (INL tv,t) /\
                       read_result cx tv s1 = (INL v,t1)) ==>
     body_expr_full_ok_mods mods exps cx e2)
Proof
  rewrite_tac[bodyFullPredsModsTheory.body_iterator_full_ok_mods_def] >>
  rpt gen_tac >> disch_tac >> first_assum ACCEPT_TAC
QED
