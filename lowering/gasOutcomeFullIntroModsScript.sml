(* Introduce a linked full outcome from a common terminal path. *)
Theory gasOutcomeFullIntroMods
Ancestors
  staticWriteExit
  gasOutcomeFullMods gasSummary fragGasOriginPtr createSizeExit
  vyperState venomState vyperStorageFootprint

Theorem gas_outcome_full_mods_intro:
  (!tail.
     source (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
       (res, ee with gas_obs := tail)) /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
     gas_origin_ptr_path F (DF H, lo, explicit, ctx, func, PG)
       (s, G, tn) marks (r, G', tn') /\
     ((?t. r = OK t /\ Q H res (ee with gas_obs := []) G' tn' t) \/
      (exit_result r /\ create_size_exit_ok ctx res r /\
       (MEM func ctx.ctx_functions ==>
        static_write_result_ok ctx res r /\
        static_write_request_agreement H cx.txn.target ctx ee.requests r) /\
       R H res (ee with gas_obs := []) (G', tn') r))) ==>
  gas_outcome_full_mods F (DF, lo, explicit, ctx, func, PG) mods cx st0 source
    (es, s, G, tn) Q R
Proof
  strip_tac >> rewrite_tac[gas_outcome_full_mods_def] >>
  qexists_tac `marks` >> disj2_tac >> disj1_tac >>
  qexistsl_tac [`res`, `ee`, `r`, `G'`, `tn'`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
