(* An exempt SELFDESTRUCT originates in the same nonstatic call frame. *)
Theory gasExemptCallContext
Ancestors gasExemptCertMods gasExemptOriginMods gasNormalPrefix gasSummary
  fragGasFocus fragGasMode fragGasPath fragGasOriginPtr fragGasOrigin
  fragGasCallContext[qualified,ignore_grammar]
  venomExecProofs venomExecSemantics
  venomState calleeTransport stateRelProj loweringStateRelDefs

Theorem gas_marked_exec_ok_call_ctx[local]:
  gas_marked_exec memory (ctx,func) source (es,s) marks res ee (OK t) ==>
  t.vs_call_ctx = s.vs_call_ctx
Proof
  simp[gas_marked_exec_def] >> strip_tac >>
  drule gas_marked_path_exec >> metis_tac[fragGasCallContextTheory.grouped_cut_call_ctx]
QED

Theorem gas_invoke_entry_call_ctx[local]:
  gas_invoke_entry (ctx,func) s callee entered ==>
  entered.vs_call_ctx = s.vs_call_ctx
Proof
  rw[gas_invoke_entry_def] >>
  drule eval_phis_only_updates_vs_vars >>
  disch_then (fn th => simp[Once th]) >>
  drule setup_callee_shared_fields >> simp[]
QED

Theorem gas_exempt_origin_nonstatic_mods[local]:
  gas_exempt_origin_mods memory mods (ctx,func) source (es,s) marks out t ==>
  s.vs_call_ctx.cc_static = F
Proof
  PairCases_on `out` >>
  rw[gas_exempt_origin_mods_def,gas_value_prefix_def] >>
  drule_then (assume_tac o MATCH_MP state_rel_call_ctx_rel)
    stmt_state_rel_state_rel >>
  fs[call_ctx_rel_def]
QED

Theorem gas_exempt_cert_nonstatic_mods:
  !memory mods p source start marks out endpoint.
    gas_exempt_cert_mods memory mods p source start marks out endpoint ==>
    (SND start).vs_call_ctx.cc_static = F
Proof
  ho_match_mp_tac gas_exempt_cert_mods_ind >> rpt conj_tac >>
  simp[] >> rpt strip_tac >>
  metis_tac[gas_exempt_origin_nonstatic_mods,gas_marked_exec_ok_call_ctx,
            gas_invoke_entry_call_ctx]
QED

Theorem gas_origin_ptr_path_ok_call_ctx:
  gas_origin_ptr_path F (D,lo,E,ctx,func,PG) (s,G,tn) marks (OK t,G',tn') ==>
  t.vs_call_ctx = s.vs_call_ctx
Proof
  disch_then (mp_tac o MATCH_MP gas_origin_path_erase o
    cj 1 o MATCH_MP gas_origin_ptr_path_projections) >>
  disch_then (mp_tac o MATCH_MP gas_marked_path_exec) >>
  metis_tac[fragGasCallContextTheory.grouped_cut_call_ctx]
QED
