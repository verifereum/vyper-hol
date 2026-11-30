Theory runtimeBoundLockDomain
Ancestors
  externalCallSelected sourceUnitExecution vyperStorageTrace vyperState
  vyperStorageFootprint vyperInterpreter list

Triviality runtime_bound_unlock_trace:
  ?eu suffix. unlock_if_nr cx nr iv ee = (INL (),eu) /\
              eu.storage_trace = ee.storage_trace ++ suffix
Proof
  Cases_on `cx.nonreentrant_slot`
  >- (qexistsl_tac [`ee`,`[]`] >> simp[unlock_if_nr_def, return_def]) >>
  drule unlock_if_nr_success_trace >>
  disch_then (qspecl_then [`nr`,`iv`,`ee`] strip_assume_tac) >>
  qexistsl_tac [`se`,`if nr /\ ~iv then [StorageLock x] else []`] >>
  asm_rewrite_tac[]
QED

(* The selected call's observations extend the trace already produced by
   the lock. A guard-valid call therefore has a horizon at body entry. *)
Theorem runtime_bound_lock_outside_domain:
  cx = initial_evaluation_context am.sources am.layouts tx NONE /\
  source_deployment_rel tops am tx /\
  lookup_function NONE tx.function_name External tops =
    SOME (mut,nr,args,dflts,ret,fbody) /\
  (!gx. external_entry_bound tops am tx os (prefix ++ gx) mut args dflts
           (es0 with gas_obs := gx)) /\
  lock_if_nr cx nr (is_view_mut mut) es0 = (INL (),es_lock) /\
  ~storage_trace_domain cx (initial_state am []) es_lock.storage_trace ==>
  !gx. ~call_storage_ok am tx os (prefix ++ gx)
Proof
  strip_tac >> gen_tac >> strip_tac >>
  qpat_x_assum `cx = _` SUBST_ALL_TAC >>
  qabbrev_tac `cx = initial_evaluation_context am.sources am.layouts tx NONE` >>
  Cases_on `eval_stmts cx fbody (es_lock with gas_obs := gx)` >>
  rename1 `_ = (ans,ee)` >>
  mp_tac (Q.INST [`iv` |-> `is_view_mut mut`] runtime_bound_unlock_trace) >>
  disch_then (qx_choosel_then [`eu`,`unlock_obs`] strip_assume_tac) >>
  qpat_assum `!gx. external_entry_bound _ _ _ _ _ _ _ _ _`
    (qspec_then `gx` assume_tac) >>
  drule_then assume_tac source_storage_guards_domain >>
  `storage_trace_frame (eval_stmts cx fbody)` by simp[evaluate_storage_trace_frame] >>
  drule_all storage_trace_frame_prefix >>
  pure_rewrite_tac [evaluation_state_accfupds] >>
  disch_then (qx_choose_then `body_obs` assume_tac) >>
  unabbrev_all_tac >>
  drule_all selected_call_trace_result_nr >>
  disch_then (qx_choosel_then [`r`,`am'`,`rqs`,`obs`] strip_assume_tac) >>
  drule_then strip_assume_tac call_external_trace_result >>
  `?suffix. source_storage_trace am tx os (prefix ++ gx) =
            es_lock.storage_trace ++ suffix` by
    (Cases_on `ans = INL () \/ (?v. ans = INR (ReturnException v))`
     >- (qexists_tac `body_obs ++ unlock_obs` >> metis_tac[APPEND_ASSOC]) >>
     qexists_tac `body_obs` >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  qpat_assum `source_storage_trace _ _ _ _ = _` (fn eq =>
    qpat_assum `storage_trace_domain _ _ (source_storage_trace _ _ _ _)`
      (mp_tac o MATCH_MP storage_trace_domain_prefix o PURE_REWRITE_RULE [eq])) >>
  simp[]
QED
