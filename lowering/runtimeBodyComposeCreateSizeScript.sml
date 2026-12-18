(* Retain the CREATE-size clause when passing a body exit to composition. *)
Theory runtimeBodyComposeCreateSize
Ancestors
  gasOutcomeFull gasOutcomeFullMods createSizeExit

Theorem gas_outcome_full_mods_record_create_size:
  gas_outcome_full_mods F (DF,lo,E,ctx,func,PG) mods cx st0 source (es,s,G,tn) Q
    (\H res ee gt r. create_size_exit_ok ctx res r /\ R H res ee gt r) <=>
  gas_outcome_full_mods F (DF,lo,E,ctx,func,PG) mods cx st0 source (es,s,G,tn) Q R
Proof
  `!p q. (p /\ p /\ q) <=> (p /\ q)` by metis_tac[] >>
  simp[gas_outcome_full_mods_def]
QED

Theorem gas_outcome_full_record_create_size:
  gas_outcome_full F (DF,lo,E,ctx,func,PG) tops cx st0 source (es,s,G,tn) Q
    (\H res ee gt r. create_size_exit_ok ctx res r /\ R H res ee gt r) <=>
  gas_outcome_full F (DF,lo,E,ctx,func,PG) tops cx st0 source (es,s,G,tn) Q R
Proof
  simp[gas_outcome_full_singleton_def, gas_outcome_full_mods_record_create_size]
QED
