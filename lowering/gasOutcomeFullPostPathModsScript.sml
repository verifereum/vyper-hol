Theory gasOutcomeFullPostPathMods
Ancestors gasOutcomeFullMods gasOutcomeFullBindMods fragGasOriginPtr fragExec gasExplicitSites

(* The normal path and source evaluation at the returned state's horizon. *)
Theorem gas_outcome_full_mods_post_source_path_horizon:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) Q R /\
  (!marks H res ee G' tn' t.
    (!tail. source (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
      (res,ee with gas_obs := tail)) /\
    valid_horizon cx st0 H ee.storage_trace /\
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
      (s,G,tn) marks (OK t,G',tn') /\ Q H res (ee with gas_obs := []) G' tn' t ==>
    Q' H res (ee with gas_obs := []) G' tn' t) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) Q' R
Proof
  strip_tac >>
  qhdtm_x_assum `gas_outcome_full_mods`
    (strip_assume_tac o ONCE_REWRITE_RULE [gas_outcome_full_mods_def]) >>
  rewrite_tac[gas_outcome_full_mods_def] >> qexists_tac `marks`
  >- (disj1_tac >> metis_tac[])
  >- (disj2_tac >> disj1_tac >>
      qexistsl_tac [`res`,`ee`,`r`,`G'`,`tn'`] >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[]
      >- (disj1_tac >> first_x_assum irule >> simp[] >> qexists_tac `marks` >> simp[]) >>
      disj2_tac >> simp[]) >>
  disj2_tac >> disj2_tac >> metis_tac[]
QED

(* Refine a normal post using the path of the same counted outcome. *)
Theorem gas_outcome_full_mods_post_path:
  gas_outcome_full_mods retaint (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) Q R /\
  (!marks H res ee G' tn' t.
    gas_origin_ptr_path retaint (DF H,lo,explicit,ctx,func,PG)
      (s,G,tn) marks (OK t,G',tn') /\ Q H res ee G' tn' t ==>
    Q' H res ee G' tn' t) ==>
  gas_outcome_full_mods retaint (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) Q' R
Proof
  strip_tac >>
  qhdtm_x_assum `gas_outcome_full_mods`
    (strip_assume_tac o ONCE_REWRITE_RULE [gas_outcome_full_mods_def]) >>
  rewrite_tac[gas_outcome_full_mods_def] >> qexists_tac `marks`
  >- (disj1_tac >> metis_tac[])
  >- (disj2_tac >> disj1_tac >>
      qexistsl_tac [`res`,`ee`,`r`,`G'`,`tn'`] >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[]
      >- (disj1_tac >> first_x_assum irule >> simp[] >> qexists_tac `marks` >> simp[]) >>
      disj2_tac >> simp[]) >>
  disj2_tac >> disj2_tac >> metis_tac[]
QED

(* Refine the post with the source evaluation and the target path. *)
Theorem gas_outcome_full_mods_post_source_path:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) Q R /\
  (!marks H res ee G' tn' t.
    (?xs. !tail. source (es with gas_obs := xs ++ tail) =
      (res,ee with gas_obs := tail)) /\
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
      (s,G,tn) marks (OK t,G',tn') /\ Q H res ee G' tn' t ==>
    Q' H res ee G' tn' t) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) Q' R
Proof
  strip_tac >>
  irule gas_outcome_full_mods_post_path >>
  qexists_tac `\H res ee G' tn' t. Q H res ee G' tn' t /\
    (?xs. !tail. source (es with gas_obs := xs ++ tail) =
      (res,ee with gas_obs := tail))` >>
  BETA_TAC >> reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
      simp[]) >>
  rpt gen_tac >> strip_tac >>
  first_x_assum irule >> metis_tac[]
QED
