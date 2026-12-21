(* The code-slice suffix raises only slice errors, not an exempt error. *)
Theory bodyFullBuiltinSliceCodeOutcome
Ancestors
  gasOutcomeNoExempt exprSimSliceSource e2eDefs vyperState
  gasOutcomeFull[qualified] gasOutcomeFullMods[qualified]

Theorem slice_code_outcome_mods:
  (!tail. source (es with gas_obs := tail) =
    ((case evaluate_slice (BytesV code) (IntV (&i)) (IntV (&k)) n of
        INL v => INL (Value v) | INR err => INR (Error err)),
     es with gas_obs := tail)) ==>
  gas_outcome_full F (DF,lo,explicit,ctx,func,PG) [] cx st0 source (es,s,G,tn) Q R ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source (es,s,G,tn) Q R
Proof
  rpt strip_tac >> irule gas_outcome_full_mods_no_exempt >>
  qexists_tac `[]` >> simp[e2eDefsTheory.unspecified_behaviour_exempt_def] >>
  simp[vyperStateTheory.ignore_bind_def,vyperStateTheory.bind_def,
       vyperStateTheory.return_def,exprSimSliceSourceTheory.slice_bytes_nat] >>
  rpt IF_CASES_TAC >> simp[]
QED
