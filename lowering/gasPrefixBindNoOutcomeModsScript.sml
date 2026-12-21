Theory gasPrefixBindNoOutcomeMods
Ancestors
  s1PrefixCompose bodyFullTargetDefs

(* Prefix composition depends on the outcome path and its source trace,
   not on the module table of the exemption certificate. *)
Theorem gas_prefix_full_mods_bind_no_outcome:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) Q1 R1 /\
  (!H res ee gt r. R1 H res ee gt r ==> ISR res) /\
  gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0 source (es,s,G,tn) /\
  (!H v mid G1 tn1 t. Q1 H (INL v) mid G1 tn1 t ==> ~t.vs_halted) /\
  storage_trace_frame source /\ (!v. storage_trace_frame (next v)) /\
  requests_outcomes_frame source /\
  (!v st gobs res ee. next v (st with gas_obs := gobs) = (res,ee) ==>
     EVERY (\ob. !rq oc. ob = StorageOutcome rq oc ==> computed_precompile rq)
       (DROP (LENGTH st.storage_trace) ee.storage_trace)) ==>
  gas_prefix_full (DF,lo,explicit,ctx,func,PG) cx st0 (bind source next) (es,s,G,tn)
Proof
  strip_tac >> drule gas_outcome_full_mods_change_modules >>
  disch_then (qspec_then `[(NONE,[])]` assume_tac) >>
  irule gas_prefix_full_bind_no_outcome >> simp[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`Q1`, `R1`, `[]`] >>
  simp[gasOutcomeFullTheory.gas_outcome_full_singleton_def] >>
  conj_tac >> first_assum ACCEPT_TAC
QED
