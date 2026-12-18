Theory cseMemoryExtentProps
Ancestors cseHistoryProps cseExecutionProps execMemoryLength[qualified,ignore_grammar]
  venomExecSemantics venomState venomExecProofs list rich_list

Theorem cse_prefix_suffix_memory_nondecreasing:
 !ctx fn fuel0 s0 events phase.
 cse_prefix ctx fn fuel0 s0 events phase ==>
 !pre ev post. events = pre ++ [ev] ++ post ==>
 LENGTH (cse_event_output ev).vs_memory <= LENGTH (cse_phase_state phase).vs_memory
Proof
 ho_match_mp_tac cse_prefix_ind >> rpt conj_tac >>
 rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
 >- gvs[]
 >> Cases_on `post` using SNOC_CASES
 >> gvs[SNOC_APPEND, APPEND_ASSOC, APPEND_11,
        cse_phase_state_def, cse_event_output_def]
 >> first_x_assum (qspecl_then [`pre`, `ev`, `l`] mp_tac) >> simp[] >> strip_tac
 >- (drule eval_phis_only_updates_vs_vars >> disch_then SUBST1_TAC >> simp[])
 >> drule execMemoryLengthTheory.step_inst_memory_length >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED
