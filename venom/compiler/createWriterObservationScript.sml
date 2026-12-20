Theory createWriterObservation
Ancestors
  dftGasInvCallerExtract dftGasInvMemoryObservation dftGasInvCrossingProbe
  requestCutNativeEventCover dftGasOracleDefs dftRunRel dftScheduleOrder dftDefs
  dftContractGas o1PassContract dftWf venomWf venomEffects venomInst venomState list sorting pred_set

Theorem paired_memory_writer_oracle:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_run_state_ok initial /\
  ev_reachable orc initial C7 p d src inst u /\
  ev_reachable orc initial C8 p d dst inst t /\ dst = dft_fn src /\
  inv_memory_observation inst.inst_opcode /\ Eff_MEMORY IN write_effects inst.inst_opcode ==>
  u.vs_requests = t.vs_requests /\ u.vs_outcomes = t.vs_outcomes
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`C` |-> `C7`, `C'` |-> `C8`, `fn'` |-> `dst`]
    inv_reachable_ordered_memory_observation) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`fn`, `sS`, `s0`, `bb`, `bb'`, `pseudos`, `srcpre`,
                               `srcpost`, `consumed`, `later`]
    (map_every assume_tac o CONJUNCTS)) >>
  `EVERY wf_function C7.ctx_functions /\
   EVERY (\fn. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
     fn.fn_blocks) C7.ctx_functions` by
    (drule o1_ctx_shape_wf_functions >> simp[] >>
     rewrite_tac[EVERY_MEM] >> metis_tac[wf_fn_block_inst_ids_distinct]) >>
  `fn = src /\ sS = u` by metis_tac[request_cut_event_visit_unique] >>
  gvs[]
QED
