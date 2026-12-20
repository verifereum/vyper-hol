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
  gas_outcome_full_mods F (DF, lo, explicit, ctx, func, PG) mods cx st0 source
    (es, s, G, tn) Q R
Proof
  strip_tac >> rewrite_tac[gas_outcome_full_mods_def] >>
  qexists_tac `[]` >> disj1_tac >> conj_tac
  >- simp[gas_bad_storage_at_def, gas_explicit_def] >>
  qexistsl_tac [`storage_trace_horizon es.storage_trace`, `func`, `PG`,
                `G`, `tn`, `s`] >>
  simp[gas_origin_ptr_focus_nil, storage_trace_domain_def]
QED
