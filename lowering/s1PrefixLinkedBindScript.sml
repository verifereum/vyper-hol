(* Request-prefix composition with a linked counted outcome. *)
Theory s1PrefixLinkedBind
Ancestors
  s1PrefixCompose s1PrefixDefs s1PrefixProps gasOutcomeFullMods
  gasExemptCertMods gasStorage gasSummary fragGasOriginPtr fragGasOrigin
  fragGasPath fragExec vyperStorageTrace vyperStorageFootprint vyperState
  bodyFullExtCallPackingReady gasOutcomeFull gasSummaryCompose fragGasMode
  list rich_list arithmetic sum pair

Triviality prefix_common_supply:
  isPREFIX marks other \/ isPREFIX other marks ==>
  ?long ext more. long = marks ++ ext /\ long = other ++ more /\
    (long = marks \/ long = other)
Proof
  simp[IS_PREFIX_APPEND] >> strip_tac
  >- (qexistsl [`l`,`[]`] >> simp[]) >>
  qexistsl [`[]`,`l`] >> simp[]
QED

(* A run and a site certificate can be compared at a common gas supply. *)
Triviality prefix_fixed_trace_site:
  gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0 source (es,s,G,tn) ==>
  (!tail. source (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
    (res,mid with gas_obs := tail)) /\
  (?H leaf leaf_pg G' tn' t.
     gas_origin_ptr_focus F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) marks
       (leaf,leaf_pg,G',tn',t)) /\
  LENGTH es.requests = recorded_outcomes_count es.storage_trace /\
  mid.storage_trace = obs_pre ++ StorageOutcome rq outcome :: sfx /\
  LENGTH es.storage_trace <= LENGTH obs_pre /\
  valid_horizon cx st0 H obs_pre /\ ~computed_precompile rq ==>
  request_site (DF H,lo,explicit,ctx,func,PG) cx H (s,G,tn)
    (recorded_outcomes_count obs_pre) rq outcome
Proof
  simp[gas_prefix_full_def] >> strip_tac >> strip_tac >>
  rename1 `gas_origin_ptr_focus F _ _ other (_,_,_,_,finish')` >>
  `isPREFIX marks other \/ isPREFIX other marks` by
    metis_tac[gas_origin_ptr_focus_marks_comparable] >>
  `?ext more. marks ++ ext = other ++ more` by
    metis_tac[prefix_common_supply] >>
  rename1 `marks ++ ext = other ++ more` >>
  qpat_assum `!tail. source _ = _`
    (qspec_then `gas_explicit ext (DROP (LENGTH marks) s.vs_gas_readings) ++ []` mp_tac) >>
  PURE_REWRITE_TAC[GSYM gas_explicit_append,APPEND_ASSOC] >> strip_tac >>
  first_x_assum irule >> asm_rewrite_tac[] >>
  qexistsl [`mid with gas_obs := gas_explicit ext (DROP (LENGTH marks) s.vs_gas_readings) ++ []`,
            `res`,`sfx`,`gas_explicit more (DROP (LENGTH other) s.vs_gas_readings) ++ []`] >>
  PURE_REWRITE_TAC[GSYM gas_explicit_append,APPEND_ASSOC] >> simp[] >> metis_tac[APPEND_NIL]
QED

(* A continuation cannot contribute a site if it was not run, or if
   the middle trace was already outside the storage-trace domain. *)
Triviality prefix_bind_stopping_left:
  gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0 source (es,s,G,tn) /\
  (?H leaf leaf_pg leaf_g leaf_tn finish.
     (storage_trace_domain cx st0 es.storage_trace ==> valid_horizon cx st0 H es.storage_trace) /\
     gas_origin_ptr_focus F (DF H,lo,explicit,ctx,func,PG)
       (s,G,tn) marks (leaf,leaf_pg,leaf_g,leaf_tn,finish)) /\
  (!tail ans mid. source (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
      (ans,mid) ==> ISR ans \/ ~storage_trace_domain cx st0 mid.storage_trace) /\
  (!v. storage_trace_frame (next v)) ==>
  gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0 (bind source next) (es,s,G,tn)
Proof
  simp[gas_prefix_full_def] >> strip_tac >>
  `?long ext more. long = marks ++ ext /\ long = marks' ++ more /\
     (long = marks \/ long = marks')` by
    (irule prefix_common_supply >> metis_tac[gas_origin_ptr_focus_marks_comparable]) >>
  qexists `long` >> (conj_tac >- metis_tac[]) >>
  qx_genl_tac [`tail`,`res`,`ee`,`obs_pre`,`rq`,`outcome`,`sfx`,`site_horizon`] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `bind source next st` >>
  Cases_on `source st` >> rename1 `source st = (ans,mid)` >>
  `ISR ans \/ ~storage_trace_domain cx st0 mid.storage_trace` by
    (qpat_assum `!tail ans mid. _` (qspec_then
       `gas_explicit ext (DROP (LENGTH marks) s.vs_gas_readings) ++ tail` mp_tac) >>
     PURE_REWRITE_TAC[GSYM gas_explicit_append,APPEND_ASSOC] >>
     simp[Abbr `st`] >> metis_tac[]) >>
  `?left_sfx. mid.storage_trace = obs_pre ++ StorageOutcome rq outcome :: left_sfx` by
    (Cases_on `ans` >> gvs[bind_def] >>
     `storage_trace_frame (next x)` by simp[] >>
     drule_all storage_trace_frame_prefix >> strip_tac >>
     `mid.storage_trace ++ observations = obs_pre ++ StorageOutcome rq outcome :: sfx` by fs[] >>
     drule bind_trace_outcome_split >> strip_tac >> simp[] >>
     gvs[] >> metis_tac[valid_horizon_append, extcall_packing_observed_domain]) >>
  first_x_assum irule >> asm_rewrite_tac[] >>
  qexistsl [`mid`,`ans`,`left_sfx`,
            `gas_explicit more (DROP (LENGTH marks') s.vs_gas_readings) ++ tail`] >>
  PURE_REWRITE_TAC[GSYM gas_explicit_append,APPEND_ASSOC] >>
  (conj_tac >- (qpat_assum `mid.storage_trace = _` mp_tac >> simp[NoAsms])) >>
  qpat_assum `long = marks' ++ more` (SUBST1_TAC o SYM) >>
  qpat_assum `source st = _` mp_tac >> simp[NoAsms,Abbr `st`]
QED

Theorem gas_prefix_full_bind_mods:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) Q R /\
  (!H res ee gt r. R H res ee gt r ==> ISR res) /\
  gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0 source (es,s,G,tn) /\
  (!marks v mid G1 tn1 t.
     (!tail. source (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
       (INL v,mid with gas_obs := tail)) /\
     storage_trace_domain cx st0 mid.storage_trace /\
     (!H. valid_horizon cx st0 H mid.storage_trace ==> Q H (INL v) mid G1 tn1 t) ==>
     gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0 (next v) (mid,t,G1,tn1)) /\
  storage_trace_frame source /\ (!v. storage_trace_frame (next v)) /\
  requests_outcomes_frame source ==>
  gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0 (bind source next) (es,s,G,tn)
Proof
  strip_tac >>
  qhdtm_x_assum `gas_outcome_full_mods`
    (qx_choose_then `marks` strip_assume_tac o ONCE_REWRITE_RULE[gas_outcome_full_mods_def])
  >~ [`gas_bad_storage_at _ _ source _ _ _`]
  >- (irule prefix_bind_stopping_left >> asm_rewrite_tac[] >> qexists `marks` >>
      reverse conj_tac >- metis_tac[] >>
      rpt gen_tac >> strip_tac >>
      qpat_x_assum `gas_bad_storage_at _ _ _ _ _ _`
        (qspec_then `tail` mp_tac o REWRITE_RULE[gas_bad_storage_at_def]) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- suspend "exempt"
  >> suspend "counted"
QED

Resume gas_prefix_full_bind_mods[exempt]:
  drule gas_exempt_cert_execution_mods >> strip_tac >>
  irule prefix_bind_stopping_left >> asm_rewrite_tac[] >> qexists `marks` >>
  reverse conj_tac >- metis_tac[] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!tail. ignore_bind source _ _ = _` (qspec_then `tail` mp_tac) >>
  Cases_on `ans` >> gvs[ignore_bind_def,bind_def,return_def]
QED

Resume gas_prefix_full_bind_mods[counted]:
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace` by
    fs[storage_trace_domain_def] >>
  `?appendix. ee.storage_trace = es.storage_trace ++ appendix` by
    (qpat_assum `!tail. source _ = _` (qspec_then `[]` assume_tac) >>
     drule_all storage_trace_frame_prefix >> simp[]) >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _`
    (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  `?leaf leaf_pg g tau finish.
     (storage_trace_domain cx st0 es.storage_trace ==>
       valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) es.storage_trace) /\
     gas_origin_ptr_focus F (DF (storage_trace_horizon ee.storage_trace),lo,explicit,ctx,func,PG)
       (s,G,tn) marks (leaf,leaf_pg,g,tau,finish)` by
    (drule gas_origin_ptr_path_focus >> metis_tac[valid_horizon_append]) >>
  Cases_on `res`
  >- suspend "success" >>
  irule prefix_bind_stopping_left >> asm_rewrite_tac[] >> qexists `marks` >>
  reverse conj_tac >- metis_tac[] >> simp[]
QED

Resume gas_prefix_full_bind_mods[success]:
  rename1 `source _ = (INL v,_)` >>
  `~exit_result r` by metis_tac[ISR, exit_result_def] >>
  qpat_x_assum `(?t. r = OK t /\ _) \/ _` strip_assume_tac >> gvs[] >>
  qabbrev_tac `mid = ee with gas_obs := []` >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn)
      marks (OK t,G',tn') /\ Q H (INL v) mid G' tn' t` by
    (qx_gen_tac `horizon` >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (qspec_then `horizon` mp_tac) >>
     impl_tac >- gvs[Abbr `mid`] >> simp[Abbr `mid`,exit_result_def]) >>
  qpat_x_assum `!marks v mid G1 tn1 t. _ ==> gas_prefix_full _ _ _ _ _`
    (qspecl_then [`marks`,`v`,`mid`,`G'`,`tn'`,`t`] mp_tac) >>
  impl_tac >- gvs[Abbr `mid`] >>
  rewrite_tac[gas_prefix_full_def] >>
  disch_then (qx_choose_then `right_marks`
    (CONJUNCTS_THEN2
      (qx_choosel_then [`right_horizon`,`right_leaf`,`right_pg`,`right_g`,`right_tn`,
                        `right_finish`] strip_assume_tac)
      assume_tac)) >>
  `storage_trace_domain cx st0 mid.storage_trace` by gvs[Abbr `mid`] >>
  `valid_horizon cx st0 right_horizon mid.storage_trace` by metis_tac[] >>
  qexists `marks ++ right_marks` >> conj_tac
  >- (qexistsl [`right_horizon`,`right_leaf`,`right_pg`,`right_g`,`right_tn`,`right_finish`] >>
      conj_tac >- (gvs[Abbr `mid`] >> metis_tac[valid_horizon_append]) >>
      irule (cj 2 gas_origin_ptr_focus_rules) >> metis_tac[]) >>
  suspend "success_sites"
QED

Resume gas_prefix_full_bind_mods[success_sites]:
  `gas_path ctx func s (LENGTH marks) (OK t)` by
    metis_tac[gas_origin_ptr_path_projections,gas_origin_path_erase,gas_marked_path_exec] >>
  drule gas_explicit_append_path >> disch_then (qspec_then `right_marks` assume_tac) >>
  rpt gen_tac >> strip_tac >> rename1 `valid_horizon cx st0 site_horizon obs_pre` >>
  `next v (mid with gas_obs := gas_explicit right_marks t.vs_gas_readings ++ tail) = (res,ee')` by
    (qpat_x_assum `bind source next _ = _` mp_tac >>
     asm_rewrite_tac[] >> PURE_REWRITE_TAC[bind_def,GSYM APPEND_ASSOC] >>
     qpat_assum `!tail. source _ = (INL _,_)`
       (qspec_then `gas_explicit right_marks t.vs_gas_readings ++ tail` assume_tac) >>
     gvs[Abbr `mid`]) >>
  `storage_trace_frame (next v)` by simp[] >>
  drule_all storage_trace_frame_prefix >> simp[] >> strip_tac >>
  `mid.storage_trace ++ observations = obs_pre ++ StorageOutcome rq outcome :: sfx` by fs[] >>
  drule bind_trace_outcome_split >> strip_tac
  >- (`ee.storage_trace = obs_pre ++ StorageOutcome rq outcome :: tail'` by fs[Abbr `mid`] >>
      qpat_assum `gas_prefix_full _ _ _ source _` (mp_then Any irule prefix_fixed_trace_site) >>
      asm_rewrite_tac[] >> qexistsl [`marks`,`ee`,`INL v`,`tail'`] >>
      asm_rewrite_tac[] >> metis_tac[]) >>
  `valid_horizon cx st0 site_horizon mid.storage_trace` by metis_tac[valid_horizon_append] >>
  `LENGTH mid.requests = recorded_outcomes_count mid.storage_trace` by
    (qpat_assum `!tail. source _ = _`
       (qspec_then `[]` (mp_then Any mp_tac requests_outcomes_frame_result)) >>
     simp[Abbr `mid`]) >>
  `gas_origin_ptr_path F (DF site_horizon,lo,explicit,ctx,func,PG) (s,G,tn) marks (OK t,G',tn')` by
    metis_tac[] >>
  drule_then irule request_site_prepend_path >>
  qpat_assum `!tail res ee obs_pre rq outcome sfx H. _ ==> request_site _ _ _ (t,G',tn') _ _ _`
    (qspecl_then [`tail`,`res`,`ee'`,`obs_pre`,`rq`,`outcome`,`sfx`,`site_horizon`] mp_tac) >>
  simp[]
QED

Finalise gas_prefix_full_bind_mods
