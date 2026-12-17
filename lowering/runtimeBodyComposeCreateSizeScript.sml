(* Retain the CREATE-size clause when passing a body exit to composition. *)
Theory runtimeBodyComposeCreateSize
Ancestors
  gasOutcomeFull gasOutcomeFullMods createSizeExit staticWriteExit

Theorem gas_outcome_full_mods_record_create_size:
  gas_outcome_full_mods (DF,lo,E,ctx,func,PG) mods cx st0 source (es,s,G,tn) Q
    (\H res ee gt r. create_size_exit_ok ctx res r /\ R H res ee gt r) <=>
  gas_outcome_full_mods (DF,lo,E,ctx,func,PG) mods cx st0 source (es,s,G,tn) Q R
Proof
  `!p q r. (p /\ q /\ p /\ r) <=> (p /\ q /\ r)` by metis_tac[] >>
  simp[gas_outcome_full_mods_def]
QED

Theorem gas_outcome_full_record_create_size:
  gas_outcome_full (DF,lo,E,ctx,func,PG) tops cx st0 source (es,s,G,tn) Q
    (\H res ee gt r. create_size_exit_ok ctx res r /\ R H res ee gt r) <=>
  gas_outcome_full (DF,lo,E,ctx,func,PG) tops cx st0 source (es,s,G,tn) Q R
Proof
  simp[gas_outcome_full_singleton_def, gas_outcome_full_mods_record_create_size]
QED

Theorem gas_outcome_full_mods_record_exit_facts:
  gas_outcome_full_mods (DF,lo,E,ctx,func,PG) mods cx st0 source (es,s,G,tn) Q
    (\H res ee gt r. create_size_exit_ok ctx res r /\
      (MEM func ctx.ctx_functions ==>
        static_write_result_ok ctx res r /\
        static_write_request_agreement H cx.txn.target ctx ee.requests r) /\
      R H res ee gt r) <=>
  gas_outcome_full_mods (DF,lo,E,ctx,func,PG) mods cx st0 source (es,s,G,tn) Q R
Proof
  `!p q r. (p /\ q /\ p /\ q /\ r) <=> (p /\ q /\ r)` by metis_tac[] >>
  simp[gas_outcome_full_mods_def]
QED

Theorem gas_outcome_full_record_exit_facts:
  gas_outcome_full (DF,lo,E,ctx,func,PG) tops cx st0 source (es,s,G,tn) Q
    (\H res ee gt r. create_size_exit_ok ctx res r /\
      (MEM func ctx.ctx_functions ==>
        static_write_result_ok ctx res r /\
        static_write_request_agreement H cx.txn.target ctx ee.requests r) /\
      R H res ee gt r) <=>
  gas_outcome_full (DF,lo,E,ctx,func,PG) tops cx st0 source (es,s,G,tn) Q R
Proof
  simp[gas_outcome_full_singleton_def, gas_outcome_full_mods_record_exit_facts]
QED

Theorem static_write_exit_facts_forward:
  static_write_result_ok ctx res r /\
  static_write_request_agreement H target ctx body_rqs r /\
  (!err. res = INR (Error err) ==>
     call_res = INR (Error err) /\ call_rqs = body_rqs) ==>
  static_write_result_ok ctx call_res r /\
  static_write_request_agreement H target ctx call_rqs r
Proof
  rw[static_write_result_ok_def, static_write_request_agreement_def] >>
  metis_tac[]
QED
