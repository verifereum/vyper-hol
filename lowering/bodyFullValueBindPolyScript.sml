(* Bind a forced value into a continuation with an arbitrary result type. *)
Theory bodyFullValueBindPoly
Ancestors
  gasOutcomeFullBindMods gasOutcomeFullMods gasExemptCertMods fragGasOriginPtr
  vyperStorageFootprint vyperStorageTrace vyperState exprSimDefs list

Theorem gas_outcome_full_mods_bind_value_poly_path:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (source : evaluation_state -> (value + vyperState$exception) # evaluation_state)
    (es,s,G,tn) P (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\ Extra H res ee gt r) /\
  (!H res ee g ta t. P H res ee g ta t ==> ?v. res = INL v) /\
  (!H exc ee gt r. expr_exit (INR exc : value + vyperState$exception) r /\
      halt_exit H cx ee (INR exc : value + vyperState$exception) r ==> R H (INR exc) ee gt r) /\
  storage_trace_frame source /\
  (!v. storage_trace_frame (next v)) /\
  (!marks v mid G1 tn1 t.
    (!tail. source (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
            (INL v,mid with gas_obs := tail)) /\
    storage_trace_domain cx st0 mid.storage_trace /\
    (!H. valid_horizon cx st0 H mid.storage_trace ==> P H (INL v) mid G1 tn1 t) /\
    (!H. valid_horizon cx st0 H mid.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
        (s,G,tn) marks (OK t,G1,tn1)) /\
    ~t.vs_halted /\ mid.gas_obs = [] ==>
    gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 (next v)
      (mid,t,G1,tn1) Q R) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 (bind source next)
    (es,s,G,tn) Q R
Proof
  strip_tac >> irule gas_outcome_full_mods_bind_all_path >> rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >>
      goal_assum (drule_at Any) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[])
  >~ [`storage_trace_frame source`] >- first_assum ACCEPT_TAC
  >~ [`!v. storage_trace_frame (next v)`] >- first_assum ACCEPT_TAC >>
  qexists `\H res ee g ta t. P H res ee g ta t /\ ~t.vs_halted /\ ee.gas_obs = []` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ source _ P _` (irule_at Any) >>
      simp[] >> rpt gen_tac >> Cases_on `res` >> simp[expr_exit_INL]) >>
  rpt gen_tac >> BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace`
    by fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> P _ _ _ _ _ _ /\ _`
    (drule_then strip_assume_tac) >>
  `?v. res = INL v` by metis_tac[] >> gvs[] >>
  first_x_assum irule >> simp[] >> qexists `marks` >> simp[]
QED
