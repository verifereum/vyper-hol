Theory gasOutcomeFullSourceExitMods
Ancestors
  gasOutcomeFullMods

(* The exceptional post may use the actual source evaluation. *)
Theorem gas_outcome_full_mods_post_source_exit:
  gas_outcome_full_mods retaint (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) Q R /\
  (!H res ee G' tn' t. Q H res ee G' tn' t ==> Q' H res ee G' tn' t) /\
  (!H res ee gt r.
    (?st st'. source st = (res,st')) /\ R H res ee gt r ==>
    R' H res ee gt r) ==>
  gas_outcome_full_mods retaint (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) Q' R'
Proof
  strip_tac >>
  qpat_x_assum `gas_outcome_full_mods retaint _ _ _ _ _ _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [gas_outcome_full_mods_def]) >>
  rewrite_tac[gas_outcome_full_mods_def] >> qexists_tac `marks`
  >- (disj1_tac >> metis_tac[])
  >- (disj2_tac >> disj1_tac >>
      qexistsl_tac [`res`, `ee`, `r`, `G'`, `tn'`] >>
      rpt conj_tac >- fs[] >- fs[] >>
      `?st st'. source st = (res, st')` by
        (qexistsl_tac
           [`es with gas_obs := gas_explicit marks s.vs_gas_readings`,
            `ee with gas_obs := []`] >>
         qpat_x_assum `!tail. source _ = _`
           (qspec_then `[]` mp_tac) >> simp[]) >>
      rpt strip_tac >> res_tac >> metis_tac[]) >>
  disj2_tac >> disj2_tac >> metis_tac[]
QED
