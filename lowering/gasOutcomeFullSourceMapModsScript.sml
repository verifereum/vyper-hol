Theory gasOutcomeFullSourceMapMods
Ancestors
  gasOutcomeFullMods gasOutcomeFullMapMods gasStorage
  createSizeExit vyperState vyperInterpreter exprSimWordArgs

Theorem gas_outcome_full_mods_eval_exprs_singleton:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (eval_expr cx e) (read_result cx)) (es,s,G,tn) Q R ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_exprs cx [e]) (es,s,G,tn)
    (\H raw ee G' tn' t. ?res. raw = sum_CASE res (\v. INL [v]) INR /\
                               Q H res ee G' tn' t)
    (\H raw ee gt r. ?res. raw = sum_CASE res (\v. INL [v]) INR /\ R H res ee gt r)
Proof
  strip_tac >> ho_match_mp_tac (GEN_ALL gas_outcome_full_mods_source_map) >>
  qexists_tac `bind (eval_expr cx e) (read_result cx)` >> simp[] >>
  qx_gen_tac `st` >> rewrite_tac[eval_exprs_cons_action] >>
  Cases_on `bind (eval_expr cx e) (read_result cx) st` >>
  rename1 `bind (eval_expr cx e) (read_result cx) st = (raw,mid)` >>
  Cases_on `raw` >> simp[Once bind_def, bind_def, return_def, eval_exprs_nil]
QED
