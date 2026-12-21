(* SimplifyCFG transports pointer/frame observations at the same gas cut. *)
Theory o1SimplifyCfgCutFrames
Ancestors
  o1ContractSimplifyCfgSrcFrame o1SafeUpto stateFrame venomState

Theorem scfg_context_trace_frame_rows_upto:
  scfg_context_trace C C' /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  ptr_discipline_upto F lo n C vs /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C' stk PG G tn g j t /\ gas_cut n vs t ==>
  (access_ok lo G g j t /\ taint_ok g tn j t \/ decode_stop G tn g t) /\
  allocas_from lo t /\
  (ctx_has_dalloca C' ==> allocas_below_fmp t)
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\s. gas_cut n vs s`] scfg_context_trace_frame_rows_guarded)) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (rpt strip_tac >> fs[gas_cut_def, scfg_data_agree_def, execution_frame_def,
                             venom_state_component_equality]) >>
      metis_tac[ptr_discipline_upto_def]) >>
  simp[]
QED
