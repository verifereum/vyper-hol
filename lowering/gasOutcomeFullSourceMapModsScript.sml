Theory gasOutcomeFullSourceMapMods
Ancestors
  gasOutcomeFullMods gasStorage
  createSizeExit vyperState vyperInterpreter exprSimWordArgs

(* Map successful source results without changing the state or exceptions. *)
Theorem gas_outcome_full_mods_source_map:
  (!es. source' es = (f (FST (source es)), SND (source es))) /\
  (!ex. f (INR ex) = INR ex) /\ (!v. ISL (f (INL v))) /\
  gas_outcome_full_mods (DF, lo, explicit, ctx, func, PG) mods cx st0 source
    (es, s, G, tn) Q R ==>
  gas_outcome_full_mods (DF, lo, explicit, ctx, func, PG) mods cx st0 source'
    (es, s, G, tn)
    (\H raw ee G tn t. ?res. raw = f res /\ Q H res ee G tn t)
    (\H raw ee gt r. ?res. raw = f res /\ R H res ee gt r)
Proof
  strip_tac >>
  `ignore_bind source' (return ()) = ignore_bind source (return ())` by
    (simp[FUN_EQ_THM, ignore_bind_def, bind_def] >> gen_tac >>
     Cases_on `source x` >> rename1 `source x = (res0, st1)` >>
     Cases_on `res0` >> simp[] >>
     rename1 `f (INL v)` >>
     `ISL (f (INL v))` by simp[] >> Cases_on `f (INL v)` >> fs[]) >>
  `!x. SND (source' x) = SND (source x)` by simp[] >>
  qpat_x_assum `gas_outcome_full_mods _ _ _ _ source _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [gas_outcome_full_mods_def]) >>
  rewrite_tac[gas_outcome_full_mods_def] >> qexists_tac `marks`
  >- (disj1_tac >> fs[gas_bad_storage_at_def] >> metis_tac[])
  >- (disj2_tac >> disj1_tac >>
      qexistsl_tac [`f res`, `ee`, `r`, `G'`, `tn'`] >> simp[] >>
      rpt strip_tac >> first_x_assum drule >> strip_tac >>
      metis_tac[create_size_exit_ok_map]) >>
  disj2_tac >> disj2_tac >> metis_tac[]
QED

Theorem gas_outcome_full_mods_eval_exprs_singleton:
  gas_outcome_full_mods (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (eval_expr cx e) (read_result cx)) (es,s,G,tn) Q R ==>
  gas_outcome_full_mods (DF,lo,explicit,ctx,func,PG) mods cx st0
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
