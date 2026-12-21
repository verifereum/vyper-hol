(* An invalid initial storage prefix stays invalid through a framed action. *)
Theory gasOutcomeInitialDomainMods
Ancestors
  gasOutcomeFullCompose gasOutcomeFullMods gasStorage vyperState

Theorem gas_outcome_full_mods_initial_domain:
  storage_trace_frame source /\ ~s.vs_halted /\
  (storage_trace_domain cx st0 es.storage_trace ==>
   gas_outcome_full_mods retaint (DF,lo,explicit,ctx,func,PG) mods cx st0 source
     (es,s,G,tn) Q R) ==>
  gas_outcome_full_mods retaint (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) Q R
Proof
  strip_tac >>
  Cases_on `storage_trace_domain cx st0 es.storage_trace` >- fs[] >>
  irule gas_outcome_full_mods_bad_nil >> simp[] >> gen_tac >>
  Cases_on `source (es with gas_obs := tail)` >> simp[] >>
  irule storage_trace_frame_preserves_bad_domain >>
  goal_assum (drule_at Any) >> simp[]
QED
