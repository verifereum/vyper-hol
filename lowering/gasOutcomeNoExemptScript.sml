(* A suffix that cannot raise an exempt error can use any module table. *)
Theory gasOutcomeNoExempt
Ancestors gasOutcomeFull gasOutcomeFullMods gasExemptCert vyperState

Theorem gas_outcome_full_mods_no_exempt:
  gas_outcome_full F (DF,lo,explicit,ctx,func,PG) tops cx st0 source (es,s,G,tn) Q R /\
  (!obs err. unspecified_behaviour_exempt tops err ==>
     FST (ignore_bind source (return ()) (es with gas_obs := obs)) <> INR (Error err)) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source (es,s,G,tn) Q R
Proof
  rewrite_tac[gas_outcome_full_def, gas_outcome_full_mods_def] >> strip_tac >>
  qexists_tac `marks`
  >- (disj1_tac >> simp[] >> metis_tac[])
  >- (disj2_tac >> disj1_tac >> metis_tac[]) >>
  drule_then strip_assume_tac gas_exempt_cert_execution >>
  qpat_assum `!obs err. _` drule >>
  qpat_assum `!tail. ignore_bind _ _ _ = _` (qspec_then `[]` assume_tac) >>
  metis_tac[pairTheory.FST]
QED
