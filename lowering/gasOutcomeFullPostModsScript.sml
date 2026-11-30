(* Introductions and same-run post transformations for linked outcomes. *)
Theory gasOutcomeFullPostMods
Ancestors
  createSizeExit gasOutcomeFullMods gasOutcomeFull bodyFullShared gasStorage gasSummary
  fragGasOriginPtr fragGasOrigin fragGasMode fragGasPath fragExec
  bodyPtrDefs loweringPosts vyperStorageFootprint vyperState venomState

Theorem gas_outcome_full_mods_bad_nil:
  ~s.vs_halted /\
  (!tail. ~storage_trace_domain cx st0
            (SND (source (es with gas_obs := tail))).storage_trace) ==>
  gas_outcome_full_mods (DF, lo, explicit, ctx, func, PG) mods cx st0 source
    (es, s, G, tn) Q R
Proof
  strip_tac >> rewrite_tac[gas_outcome_full_mods_def] >>
  qexists_tac `[]` >> disj1_tac >> conj_tac
  >- simp[gas_bad_storage_at_def, gas_explicit_def] >>
  qexistsl_tac [`storage_trace_horizon es.storage_trace`, `func`, `PG`,
                `G`, `tn`, `s`] >>
  simp[gas_origin_ptr_focus_nil, storage_trace_domain_def]
QED

Theorem linked_outcome_nil_endpoint[local]:
  ~s.vs_halted /\
  (!tail. source (es with gas_obs := tail) = (res, ee with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
     gas_origin_ptr_path (DF H, lo, explicit, ctx, func, PG)
       (s, G, tn) [] (r, G', tn') /\
     ((?t. r = OK t /\ Q H res (ee with gas_obs := []) G' tn' t) \/
      (exit_result r /\ create_size_exit_ok ctx res r /\
       R H res (ee with gas_obs := []) (G', tn') r))) ==>
  gas_outcome_full_mods (DF, lo, explicit, ctx, func, PG) mods cx st0 source
    (es, s, G, tn) Q R
Proof
  strip_tac >> Cases_on `storage_trace_domain cx st0 ee.storage_trace`
  >- (rewrite_tac[gas_outcome_full_mods_def] >>
      qexists_tac `[]` >> disj2_tac >> disj1_tac >>
      qexistsl_tac [`res`, `ee`, `r`, `G'`, `tn'`] >>
      simp[gas_explicit_def]) >>
  irule gas_outcome_full_mods_bad_nil >> simp[]
QED

Theorem gas_outcome_full_mods_exit:
  ~s.vs_halted /\
  (!tail. source (es with gas_obs := tail) = (res, ee with gas_obs := tail)) /\
  exit_result r /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
     gas_origin_ptr_path (DF H, lo, explicit, ctx, func, PG)
       (s, G, tn) [] (r, G', tn') /\
     create_size_exit_ok ctx res r /\
     R H res (ee with gas_obs := []) (G', tn') r) ==>
  gas_outcome_full_mods (DF, lo, explicit, ctx, func, PG) mods cx st0 source
    (es, s, G, tn) Q R
Proof
  strip_tac >> irule linked_outcome_nil_endpoint >>
  (reverse conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl_tac [`G'`, `ee`, `r`, `res`, `tn'`] >> simp[] >> metis_tac[]
QED

val gas_outcome_full_mods_exit_revert =
  save_thm ("gas_outcome_full_mods_exit_revert",
    SIMP_RULE bool_ss [create_size_exit_ok_non_exhalt]
      (Q.INST [`r` |-> `Abort Revert_abort u`] gas_outcome_full_mods_exit))

val gas_outcome_full_mods_exit_halt =
  save_thm ("gas_outcome_full_mods_exit_halt",
    SIMP_RULE bool_ss [create_size_exit_ok_non_exhalt]
      (Q.INST [`r` |-> `Halt u`] gas_outcome_full_mods_exit))

val gas_outcome_full_mods_exit_intret =
  save_thm ("gas_outcome_full_mods_exit_intret",
    SIMP_RULE bool_ss [create_size_exit_ok_non_exhalt]
      (Q.INST [`r` |-> `IntRet vs u`] gas_outcome_full_mods_exit))

Theorem gas_outcome_full_mods_exit_static:
  ~s.vs_halted /\
  (!tail. source (es with gas_obs := tail) = (res, ee with gas_obs := tail)) /\
  u.vs_call_ctx.cc_static /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
     gas_origin_ptr_path (DF H, lo, explicit, ctx, func, PG)
       (s, G, tn) [] (Abort ExHalt_abort u, G', tn') /\
     R H res (ee with gas_obs := []) (G', tn') (Abort ExHalt_abort u)) ==>
  gas_outcome_full_mods (DF, lo, explicit, ctx, func, PG) mods cx st0 source
    (es, s, G, tn) Q R
Proof
  strip_tac >> irule gas_outcome_full_mods_exit >> simp[] >>
  qexistsl_tac [`G'`, `ee`, `Abort ExHalt_abort u`, `res`, `tn'`] >>
  simp[fragExecTheory.exit_result_def]
QED

