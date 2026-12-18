Theory createWriterObservationCheck
Ancestors
  dftGasInvCallerExtract dftGasInvMemoryObservation dftGasInvCrossingProbe
  requestCutNativeEventCover dftGasOracleDefs dftRunRel dftScheduleOrder dftDefs
  dftContractGas o1PassContract dftWf venomWf venomEffects venomInst venomState list sorting pred_set


Theorem create_cannot_cross_memory_writer:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) /\
  Eff_MEMORY IN write_effects obs.inst_opcode ==>
  FILTER (\i. ~MEM i consumed /\ MEM i.inst_opcode [CREATE; CREATE2]) srcpre = [] /\
  FILTER (\i. MEM i consumed /\ MEM i.inst_opcode [CREATE; CREATE2]) srcpost = []
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then (map_every assume_tac o CONJUNCTS) inv_lookup_call_crossings >>
  `!i. MEM i.inst_opcode [CREATE; CREATE2] ==> ~dft_gas_swap_pair obs i` by
    (gen_tac >> strip_tac >>
     `Eff_MEMORY IN read_effects i.inst_opcode` by gvs[MEM, read_effects_def, all_effects_def] >>
     simp[dft_gas_swap_pair_def, effects_independent_def, IN_DISJOINT] >>
     metis_tac[]) >>
  fs[FILTER_EQ_NIL, EVERY_MEM, MEM_FILTER] >> metis_tac[]
QED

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
