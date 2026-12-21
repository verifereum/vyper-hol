Theory assignEmptyTargetBindMods
Ancestors
  gasOutcomeFullBindMods gasExemptCertMods vyperStorageTrace vyperStorageFootprint
  vyperInterpreter vyperState placeStore gasContext venomState
Libs monadsyntax

Theorem assign_empty_target_bind_mods:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_target_place cx target) (es,s,G,tn) P X /\
  (!H res mid G1 tn1 t. P H res mid G1 tn1 t ==> ?p. res = INL p) /\
  (!H res mid gt r. X H res mid gt r ==>
    ?ex. res = INR ex /\ R H (INR ex) mid gt r) /\
  (!marks p mid G1 tn1 t.
    (!tail. eval_target_place cx target
       (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
       (INL p,mid with gas_obs := tail)) /\
    storage_trace_domain cx st0 mid.storage_trace /\
    ~t.vs_halted /\ mid.gas_obs = [] /\
    (!H. valid_horizon cx st0 H mid.storage_trace ==> P H (INL p) mid G1 tn1 t) ==>
    gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
      (write_place cx p v) (mid,t,G1,tn1) Q R) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (eval_target_place cx target) (\p. write_place cx p v)) (es,s,G,tn) Q R
Proof
  strip_tac >> irule gas_outcome_full_mods_bind_all >> BETA_TAC >> rpt conj_tac
  >- simp[storage_trace_frame_write_place]
  >~ [`storage_trace_frame (eval_target_place _ _)`]
  >- simp[cj 8 evaluate_storage_trace_frame]
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_place >>
      qexistsl_tac [`mid`,`t`,`v'`] >> gvs[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_place >> simp[]) >>
  qexists_tac `\H res mid G1 tn1 t. P H res mid G1 tn1 t /\ ~t.vs_halted /\ mid.gas_obs = []` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  qx_genl_tac [`marks`,`res`,`mid`,`G1`,`tn1`,`t`] >> BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace`
    by fs[storage_trace_domain_def] >>
  `?p. res = INL p` by metis_tac[] >>
  disj1_tac >> qexists_tac `p` >> gvs[] >>
  first_x_assum irule >> conj_tac >- (qexists_tac `marks` >> simp[]) >>
  first_assum (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >> simp[]
QED
