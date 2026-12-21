(* Sequence linked outcomes when the first outcome carries its continuation. *)
Theory gasOutcomeFullBindLandsMods
Ancestors
  gasOutcomeFullBindMods gasOutcomeFullMods gasOutcomeFullCompose
  gasExemptCertMods vyperStorageTrace vyperStorageFootprint vyperState

Theorem gas_outcome_full_mods_bind_lands:
  gas_outcome_full_mods retaint (DF, lo, explicit, ctx, func, PG) mods cx st0 source
    (es, s, G, tn)
    (\H res mid G1 tn1 t.
       (?v. res = INL v /\
          gas_outcome_full_mods retaint (DF, lo, explicit, ctx, func, PG) mods cx st0
            (next v) (mid, t, G1, tn1) Q R) \/
       (?exc. res = INR exc /\ Q H (INR exc) mid G1 tn1 t))
    (\H res ee gt r. ?exc. res = INR exc /\ R H (INR exc) ee gt r) /\
  storage_trace_frame source /\
  (!v. storage_trace_frame (next v)) /\
  (!marks err ee leaf stop_state.
     gas_exempt_cert_mods T mods (ctx, func) (ignore_bind source (return ()))
       (es, s) marks (err, ee) (leaf, stop_state) ==>
     gas_exempt_cert_mods T mods (ctx, func)
       (bind source (\v. ignore_bind (next v) (return ())))
       (es, s) marks (err, ee) (leaf, stop_state)) /\
  (!left v mid t right err ee leaf stop_state.
     gas_marked_exec T (ctx, func) source (es, s) left (INL v) mid (OK t) /\
     gas_exempt_cert_mods T mods (ctx, func) (ignore_bind (next v) (return ()))
       (mid with gas_obs := [], t) right (err, ee) (leaf, stop_state) ==>
     gas_exempt_cert_mods T mods (ctx, func)
       (bind source (\v. ignore_bind (next v) (return ())))
       (es, s) (left ++ right) (err, ee) (leaf, stop_state)) ==>
  gas_outcome_full_mods retaint (DF, lo, explicit, ctx, func, PG) mods cx st0
    (bind source next) (es, s, G, tn) Q R
Proof
  strip_tac >> irule gas_outcome_full_mods_bind_all >>
  qpat_assum `gas_outcome_full_mods retaint _ _ _ _ source _ _ _` (irule_at Any) >>
  rpt conj_tac >> simp[]
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  qx_genl_tac [`marks`,`res`,`mid`,`G1`,`tn1`,`t`] >> strip_tac >>
  Cases_on `res` >> gvs[] >> metis_tac[storage_trace_domain_def]
QED
