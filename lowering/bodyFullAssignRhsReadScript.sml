(* Linked gas composition at the boundary between RHS evaluation and a
   source-only read of the resulting value. *)
Theory bodyFullAssignRhsRead
Ancestors
  gasOutcomeFullBindMods gasOutcomeFullCompose gasExemptCertMods
  fragGasOriginPtr exprSimMemorySource exprSimAggregateSource
  vyperInterpreter vyperStorageTrace vyperStorageFootprint exprSimDefs loweringPosts
  vyperState venomState list bodyFullShared
Libs
  monadsyntax

Theorem gas_outcome_full_mods_read_success:
  ~s.vs_halted /\ es.gas_obs = [] /\
  (!tail. read_result cx tv (es with gas_obs := tail) =
          (INL v,es with gas_obs := tail)) /\
  (!x. storage_trace_frame (next x)) /\
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (next v) (es,s,G,tn) Q R ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (read_result cx tv) next) (es,s,G,tn) Q R
Proof
  strip_tac >>
  `es with gas_obs := [] = es` by simp[evaluation_state_component_equality] >>
  irule (gas_outcome_full_mods_bind_all
    |> Q.INST [`Q1` |-> `\H res ee G1 tn1 t.
       res = INL v /\ ee = es /\ G1 = G /\ tn1 = tn /\ t = s`]) >>
  rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >>
      goal_assum (drule_at Any) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[])
  >~ [`storage_trace_frame (read_result cx tv)`]
  >- simp[storage_trace_frame_read_result] >>
  simp[] >> qexists_tac `v` >> reverse conj_tac
  >- (irule gas_outcome_full_mods_pure >>
      reverse conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl_tac [`G`,`es`,`INL v`,`s`,`tn`] >>
      simp[cj 1 gas_origin_ptr_path_rules]) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H _ ==> res = INL v /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  impl_tac >- fs[storage_trace_domain_def] >>
  disch_then (map_every SUBST_ALL_TAC o CONJUNCTS) >>
  disj1_tac >> qexists_tac `v` >> simp[NoAsms] >> first_assum ACCEPT_TAC
QED

Theorem gas_outcome_full_mods_vv_read_bind:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_expr cx e) (es,s0,G0,tn0) A B /\
  (!H res ee G tn s. A H res ee G tn s ==>
    ?tv. res = INL tv /\ vv_post H ctx func cenv cx e es sa sr s0 ee tv vv0 s) /\
  (!H res ee gt r. B H res ee gt r ==>
    ?exc. res = INR exc /\ R H (INR exc) ee gt r) /\
  (!v. storage_trace_frame (next v)) /\
  (!marks tv v mid G tn s.
     (!tail. eval_expr cx e
          (es with gas_obs := gas_explicit marks s0.vs_gas_readings ++ tail) =
          (INL tv,mid with gas_obs := tail)) /\
     (!tail. read_result cx tv (mid with gas_obs := tail) =
          (INL v,mid with gas_obs := tail)) /\
     storage_trace_domain cx st0 mid.storage_trace /\
     mid.gas_obs = [] /\ ~s.vs_halted /\
     (!H. valid_horizon cx st0 H mid.storage_trace ==>
          A H (INL tv) mid G tn s /\
          gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
            (s0,G0,tn0) marks (OK s,G,tn)) ==>
     gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
       (next v) (mid,s,G,tn) Q R) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (eval_expr cx e) (\tv. bind (read_result cx tv) next))
    (es,s0,G0,tn0) Q R
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule gas_outcome_full_mods_bind_all_path >> BETA_TAC >> rpt conj_tac
  >~ [`storage_trace_frame (eval_expr _ _)`]
  >- simp[cj 5 evaluate_storage_trace_frame]
  >~ [`storage_trace_frame (bind (read_result _ _) _)`]
  >- simp[storage_trace_frame_bind_all,storage_trace_frame_read_result]
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_result >>
      goal_assum (drule_at Any) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_result >> simp[]) >>
  qexists `\H res ee G tn s. A H res ee G tn s /\ ee.gas_obs = [] /\ ~s.vs_halted` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >> first_assum (irule_at Any) >> simp[]) >>
  qx_genl_tac [`marks`,`res`,`mid`,`G`,`tn`,`s`] >> BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> A H res mid G tn s /\ _`
    (drule_then strip_assume_tac) >>
  qpat_assum `!H res ee G tn s. A H res ee G tn s ==> _`
    (drule_then strip_assume_tac) >>
  gvs[] >>
  drule_then strip_assume_tac vv_post_materialises >>
  drule_then assume_tac read_result_gas_obs >>
  irule gas_outcome_full_mods_read_success >>
  simp[] >>
  qpat_assum `!marks tv v mid G tn s. _ ==> gas_outcome_full_mods F _ _ _ _ _ _ _ _`
    (qspecl_then [`marks`,`tv`] irule) >> simp[] >>
  qexistsl_tac [`marks`,`tv`] >> simp[]
QED

Theorem body_assign_raw_read_bind_mods:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_expr cx e) (es,s0,G0,tn0) A B /\
  (!H res ee G tn s. A H res ee G tn s ==>
    ?tv. res = INL tv /\ vv_post H ctx func cenv cx e es sa sr s0 ee tv vv0 s) /\
  (!H res ee gt r. B H res ee gt r ==>
    ?exc. res = INR exc /\ R H (INR exc) ee gt r) /\
  (!marks tv v mid G tn s.
     (!tail. eval_expr cx e
          (es with gas_obs := gas_explicit marks s0.vs_gas_readings ++ tail) =
          (INL tv,mid with gas_obs := tail)) /\
     (!tail. read_result cx tv (mid with gas_obs := tail) =
          (INL v,mid with gas_obs := tail)) /\
     storage_trace_domain cx st0 mid.storage_trace /\
     mid.gas_obs = [] /\ ~s.vs_halted /\
     (!H. valid_horizon cx st0 H mid.storage_trace ==>
          A H (INL tv) mid G tn s /\
          gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
            (s0,G0,tn0) marks (OK s,G,tn)) ==>
     gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
       (bind (eval_target_place cx t) (\p. write_place cx p v)) (mid,s,G,tn) Q R) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (eval_expr cx e) (\tv. bind (read_result cx tv)
      (\v. bind (eval_target_place cx t) (\p. write_place cx p v))))
    (es,s0,G0,tn0) Q R
Proof
  strip_tac >> irule gas_outcome_full_mods_vv_read_bind >>
  conj_tac >- simp[storage_trace_frame_bind_all,cj 8 evaluate_storage_trace_frame,
                  storage_trace_frame_write_place] >>
  qexistsl_tac [`A`,`B`,`cenv`,`sa`,`sr`,`vv0`] >> BETA_TAC >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem gas_outcome_full_mods_use_return_buf_floor:
  return_buf_frame d cenv sa s /\ return_buf_sep d cenv es s /\
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) Q R /\
  (!H res ee G' tn' t.
    (?xs. !tail. source (es with gas_obs := xs ++ tail) =
                (res,ee with gas_obs := tail)) /\
    ee.gas_obs = [] /\ valid_horizon cx st0 H ee.storage_trace /\
    Q H res ee G' tn' t /\
    (!bw cap. d = SOME (bw,cap) ==> allocas_from (w2n bw + cap) t) ==>
    Q' H res ee G' tn' t) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) Q' R
Proof
  strip_tac >> drule_all gas_outcome_full_mods_return_buf_allocas >> strip_tac >>
  irule gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ (\H res ee G' tn' t. _ /\ _) _`
    (irule_at Any) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  first_assum irule >> simp[]
QED
