(* One witness connects source readings with memory checks and pointer
   ghosts, including the executed prefix of a source outcome that leaves
   the storage domain or is exempt.  Marks and the one target endpoint come
   before the finite storage horizon; the dead mask is a fixed function DF
   of that horizon.  A focused prefix uses one horizon, valid on the input
   trace whenever that trace has one, so a normal left run on every horizon
   of its endpoint joins it. *)
Theory gasOutcomeFull
Ancestors
  createSizeExit gasOutcomeFullMods gasExemptCertMods[qualified] fragGasOriginPtr fragGasOrigin gasOutcome gasStorage gasExemptCert
  gasSummary fragGasMode fragGasPathPtr vyperStorageFootprint
  vyperInterpreter vyperState venomState

Definition gas_outcome_full_singleton_def:
  gas_outcome_full retaint cfg tops cx st0 source start Q R <=>
    gas_outcome_full_mods retaint cfg [(NONE,tops)] cx st0 source start Q R
End

Theorem gas_outcome_full_def:
  gas_outcome_full F (DF, lo, explicit, ctx, func, PG) tops cx st0 source
      (es, s, G, tn) Q R <=>
    ?marks.
      (gas_bad_storage_at cx st0 source es s marks /\
       ?H leaf leaf_pg leaf_g leaf_tn finish.
         (storage_trace_domain cx st0 es.storage_trace ==>
          valid_horizon cx st0 H es.storage_trace) /\
         gas_origin_ptr_focus F (DF H, lo, explicit, ctx, func, PG)
           (s, G, tn) marks (leaf, leaf_pg, leaf_g, leaf_tn, finish)) \/
      (?res ee r G' tn'.
        (!tail.
          source (es with gas_obs :=
                    gas_explicit marks s.vs_gas_readings ++ tail) =
            (res, ee with gas_obs := tail)) /\
        storage_trace_domain cx st0 ee.storage_trace /\
        !H. valid_horizon cx st0 H ee.storage_trace ==>
          gas_origin_ptr_path F (DF H, lo, explicit, ctx, func, PG)
            (s, G, tn) marks (r, G', tn') /\
          ((?t. r = OK t /\ Q H res (ee with gas_obs := []) G' tn' t) \/
           (exit_result r /\ create_size_exit_ok ctx res r /\
            (MEM func ctx.ctx_functions ==>
              static_write_result_ok ctx res r /\
              static_write_request_agreement H cx.txn.target ctx ee.requests r) /\
            R H res (ee with gas_obs := []) (G', tn') r))) \/
      (?err ee leaf leaf_pg leaf_g leaf_tn finish.
        gas_exempt_cert T tops (ctx, func)
          (ignore_bind source (return ()))
          (es, s) marks (err, ee) (leaf, finish) /\
        ?H. (storage_trace_domain cx st0 es.storage_trace ==>
             valid_horizon cx st0 H es.storage_trace) /\
            gas_origin_ptr_focus F (DF H, lo, explicit, ctx, func, PG)
              (s, G, tn) marks (leaf, leaf_pg, leaf_g, leaf_tn, finish))
Proof
  simp[gas_outcome_full_singleton_def, gas_outcome_full_mods_def,
       gas_exempt_cert_singleton_def]
QED

(* A horizon valid for a trace is valid for each of its prefixes. *)
Theorem valid_horizon_append:
  valid_horizon cx st0 H (xs ++ ys) ==> valid_horizon cx st0 H xs
Proof
  simp[valid_horizon_def]
QED

Theorem gas_outcome_full_post_mono:
  gas_outcome_full F (DF, lo, explicit, ctx, func, PG) tops cx st0 source
    (es, s, G, tn) Q R /\
  (!H res ee G' tn' t. Q H res ee G' tn' t ==> Q' H res ee G' tn' t) /\
  (!H res ee gt r. R H res ee gt r ==> R' H res ee gt r) ==>
  gas_outcome_full F (DF, lo, explicit, ctx, func, PG) tops cx st0 source
    (es, s, G, tn) Q' R'
Proof
  rw[gas_outcome_full_def] >> qexists_tac `marks` >> metis_tac[]
QED

Theorem gas_outcome_full_mods_source_cong:
  gas_outcome_full_mods retaint (DF, lo, explicit, ctx, func, PG) mods cx st0 source
    (es, s, G, tn) Q R /\
  (!gs. source' (es with gas_obs := gs) = source (es with gas_obs := gs)) ==>
  gas_outcome_full_mods retaint (DF, lo, explicit, ctx, func, PG) mods cx st0 source'
    (es, s, G, tn) Q R
Proof
  rw[gas_outcome_full_mods_def, gas_bad_storage_at_def] >>
  qexists_tac `marks`
  >- (disj1_tac >> simp[] >>
      qexistsl_tac [`H`, `leaf`, `leaf_pg`, `leaf_g`, `leaf_tn`, `finish'`] >>
      simp[])
  >- (disj2_tac >> disj1_tac >>
      qexistsl_tac [`res`, `ee`, `r`, `G'`, `tn'`] >> simp[]) >>
  disj2_tac >> disj2_tac >>
  qexistsl_tac [`err`, `ee`, `leaf`, `leaf_pg`, `leaf_g`, `leaf_tn`, `finish'`] >>
  conj_tac
  >- (irule gasExemptCertModsTheory.gas_exempt_cert_mods_source_cong >>
      qexists_tac `ignore_bind source (return ())` >>
      simp[ignore_bind_def, bind_def]) >>
  qexists_tac `H` >> simp[]
QED

Theorem gas_outcome_full_source_cong:
  gas_outcome_full F (DF, lo, explicit, ctx, func, PG) tops cx st0 source
    (es, s, G, tn) Q R /\
  (!gs. source' (es with gas_obs := gs) = source (es with gas_obs := gs)) ==>
  gas_outcome_full F (DF, lo, explicit, ctx, func, PG) tops cx st0 source'
    (es, s, G, tn) Q R
Proof
  simp[gas_outcome_full_singleton_def] >>
  metis_tac[gas_outcome_full_mods_source_cong]
QED

(* With no step, the focus stops where it starts. *)
Theorem gas_origin_ptr_focus_nil:
  ~s.vs_halted ==>
  gas_origin_ptr_focus retaint (D, lo, explicit, ctx, func, PG)
    (s, G, tn) [] (func, PG, G, tn, s)
Proof
  metis_tac[gas_origin_ptr_focus_rules, gas_origin_ptr_path_rules]
QED

(* An endpoint whose trace has no intrinsic horizon is a bad-storage prefix. *)
Theorem gas_bad_storage_at_endpoint:
  (!tail.
     source (es with gas_obs :=
               gas_explicit marks s.vs_gas_readings ++ tail) =
       (res, ee with gas_obs := tail)) /\
  ~storage_trace_domain cx st0 ee.storage_trace ==>
  gas_bad_storage_at cx st0 source es s marks
Proof
  simp[gas_bad_storage_at_def]
QED

Theorem gas_outcome_full_memory:
  gas_outcome_full F (DF, lo, explicit, ctx, func, PG) tops cx st0 source
    (es, s, G, tn) Q R ==>
  gas_outcome T tops (ctx, func) cx st0 source (es, s)
    (\H res ee t. ?G' tn'. Q H res ee G' tn' t)
    (\H res ee r. ?gt. R H res ee gt r)
Proof
  rw[gas_outcome_full_def, gas_outcome_def] >> qexists_tac `marks`
  >- simp[]
  >- (`valid_horizon cx st0 (storage_trace_horizon ee.storage_trace)
         ee.storage_trace` by fs[storage_trace_domain_def] >>
      first_assum drule >> strip_tac >>
      disj2_tac >> disj1_tac >>
      simp[gas_summary_at_def, gas_marked_exec_def] >>
      qexistsl_tac [`res`, `ee`, `r`] >>
      `gas_marked_path T ctx func s (LENGTH marks) r` by
        metis_tac[gas_origin_ptr_path_projections,
                  gas_origin_path_erase] >>
      gvs[fragExecTheory.exit_result_def] >>
      TRY disj2_tac >> rpt strip_tac >>
      qpat_x_assum `!H. valid_horizon _ _ H _ ==> _`
        (qspec_then `H` mp_tac) >>
      simp[] >> metis_tac[fragExecTheory.exit_result_def])
  >- metis_tac[]
QED

Theorem gas_outcome_full_pointer:
  gas_outcome_full F (DF, lo, explicit, ctx, func, PG) tops cx st0 source
    (es, s, G, tn) Q R ==>
  gas_outcome_ptr_lo DF lo tops (ctx, func) PG cx st0 source
    (es, s, G, tn) Q R
Proof
  rw[gas_outcome_full_def, gas_outcome_ptr_lo_def,
     gas_summary_ptr_lo_def] >> qexists_tac `marks`
  >- simp[]
  >- (disj2_tac >> disj1_tac >>
      qexistsl_tac [`res`, `ee`, `G'`, `tn'`, `r`] >>
      metis_tac[gas_origin_ptr_path_projections])
  >> metis_tac[gas_exempt_cert_forget_memory]
QED
