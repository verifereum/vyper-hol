Theory tupleWidenedStoreBind
Ancestors
  gasOutcomeFullBindMods gasOutcomeFullCompose gasExemptCertMods
  gasSummary vyperStorageFootprint vyperStorageTrace vyperInterpreter
  augAssignFullRhsSaved gasOutcomeFullMods bodySimFull exprSimDefs vyperState
  bodyPtrDefs venomState fragGasOriginPtr

(* A silent successful write advances the cursor; all linked exceptions
   are then supplied by the suffix rather than by the write. *)
Theorem tuple_silent_store_bind_mods:
  ~s.vs_halted /\ fin.gas_obs = [] /\
  (!tail. source (es with gas_obs := tail) = (INL (),fin with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H fin.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK q,Gq,tq)) /\
  storage_trace_frame source /\ storage_trace_frame next /\
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    next (fin,q,Gq,tq) Q R ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind source (\u. next)) (es,s,G,tn) Q R
Proof
  strip_tac >> irule gas_outcome_full_mods_bind_all >> BETA_TAC >> rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_unit >>
      goal_assum (drule_at Any) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_unit >> simp[]) >>
  asm_rewrite_tac[] >>
  qexists `\H res ee G1 tn1 t. res = INL () /\ ee = fin /\ G1 = Gq /\ tn1 = tq /\ t = q` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_pure >> reverse conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl [`Gq`,`fin`,`INL ()`,`q`,`tq`] >> BETA_TAC >>
      `fin with gas_obs := [] = fin` by simp[evaluation_state_component_equality] >> simp[]) >>
  rpt gen_tac >> BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> res = INL () /\ _`
    (drule_then (map_every SUBST_ALL_TAC o CONJUNCTS)) >> simp[]
QED

(* The target evaluation may itself consume gas or exit. Bind it to the
   write only at a normal place endpoint, preserving the marked path. *)
Theorem tuple_target_write_bind_mods:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_target_place cx head) (src,s,G,tn) A
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !z. r = Halt z ==> allocas_below_fmp z)) /\
  (!marks res mid Gp tp sp.
    (!tail. eval_target_place cx head
      (src with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
      (res,mid with gas_obs := tail)) /\
    storage_trace_domain cx st0 mid.storage_trace /\
    (!H. valid_horizon cx st0 H mid.storage_trace ==>
      A H res mid Gp tp sp /\ ~sp.vs_halted /\ mid.gas_obs = []) /\
    (!H. valid_horizon cx st0 H mid.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) marks (OK sp,Gp,tp)) ==>
    ?p. res = INL p /\
      gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
        (bind (write_place cx p v) (\u. assign_tuple_target_list cx todo vs))
        (mid,sp,Gp,tp) Q
        (\H res ee gt r. (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) res gt r) /\
          halt_exit H cx ee res r /\
          (ctx_has_dalloca ctx ==> !z. (r = Halt z \/ ?ir. r = IntRet ir z) ==> allocas_below_fmp z))) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (eval_target_place cx head)
      (\p. bind (write_place cx p v) (\u. assign_tuple_target_list cx todo vs)))
    (src,s,G,tn) Q
    (\H res ee gt r. (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) res gt r) /\
      halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !z. (r = Halt z \/ ?ir. r = IntRet ir z) ==> allocas_below_fmp z))
Proof
  strip_tac >> irule gas_outcome_full_mods_bind_all_path >> BETA_TAC >> rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_place >>
      goal_assum (drule_at Any) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_place >> simp[])
  >~ [`storage_trace_frame (eval_target_place _ _)`]
  >- simp[cj 8 evaluate_storage_trace_frame]
  >~ [`storage_trace_frame (bind (write_place _ _ _) _)`]
  >- (gen_tac >> irule storage_trace_frame_bind_all >>
      simp[storage_trace_frame_write_place,cj 10 evaluate_storage_trace_frame]) >>
  qexists `\H res mid Gp tp sp. A H res mid Gp tp sp /\ ~sp.vs_halted /\ mid.gas_obs = []` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >> goal_assum (drule_at Any) >>
      BETA_TAC >> conj_tac >- simp[] >>
      rpt gen_tac >> strip_tac >> Cases_on `res` >> fs[expr_exit_def] >>
      irule (INST_TYPE [alpha |-> ``:place``] augassign_expr_exit_to_stmt_exit) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt gen_tac >> BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  disj1_tac >> first_x_assum irule >> goal_assum (drule_at Any) >> simp[] >>
  qexists_tac `marks` >> simp[]
QED
