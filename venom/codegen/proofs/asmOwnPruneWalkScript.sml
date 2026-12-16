(* The prune-unused walk is conditional on singleton deletion refinement.
   Only the window definitions, not the general splice theorem, are used. *)
Theory asmOwnPruneWalk
Ancestors
  asmOptOwnPruneUnreachable staticAbortOptUnusedLabelsWalk asmSymPcOwn asmSpliceOwn finalizerContractOwn asmSymOwnCode
  asmSpliceSimulation asmSplice asmSymPc asmSymSem asmOptimizer asmWf asmSem

Theorem unused_label_steps:
  p = pfx ++ [AsmLabel l] ++ sfx /\ ss.sym_base.as_pc = LENGTH pfx /\
  ss.sym_base.as_stack = [] /\ splice_steps_equations p srcStep srcSteps /\
  srcStep (AsmLabel l) ss = sym_step p env (AsmLabel l) ss ==>
  ?a. srcSteps (SUC 0) ss = SymOK a /\
      a.sym_base.as_pc = LENGTH pfx + 1 /\ sym_with_pc (LENGTH pfx) a = ss
Proof
  strip_tac >>
  `LENGTH pfx < LENGTH p /\ EL (LENGTH pfx) p = AsmLabel l`
    by simp[listTheory.EL_APPEND_EQN] >>
  qexists_tac `ss with sym_base := asm_next ss.sym_base` >>
  simp[arithmeticTheory.NOT_LESS_EQUAL, listTheory.EL_APPEND_EQN, sym_step_def, sym_lift_def,
       asm_step_def, asm_next_def, sym_with_pc_def, sym_state_component_equality,
       asm_state_component_equality]
QED

Theorem unused_label_window_results:
  u.sym_base.as_pc = LENGTH pre /\ u.sym_base.as_stack = [] ==>
  own_window_results pre [AsmLabel l] [] post env own u 1 0
Proof
  strip_tac >> BETA_TAC >>
  simp[sym_steps_own_def, sym_steps_own_one, listTheory.EL_APPEND_EQN, sym_step_own_eq,
       sym_step_def, sym_lift_def, asm_step_def, asm_next_def, sym_terminal_def,
       sym_with_pc_def, splice_pc_def, sym_state_component_equality,
       asm_state_component_equality]
QED

Theorem unused_label_window_refines_own:
  asm_window_refines_own pfx [AsmLabel l] [] sfx
Proof
  match_mp_tac (Q.INST [`j` |-> `1`, `j'` |-> `0`] own_window_results_refines) >>
  conj_tac >- simp[] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`pre` |-> `pfx`, `post` |-> `sfx`, `u` |-> `ss`]
    unused_label_window_results) >> simp[]
QED

Theorem filter_unused_refines_own_under:
  (!pfx l sfx. ~MEM l (asm_label_refs (pfx ++ [AsmLabel l] ++ sfx)) ==>
     asm_refines_own (pfx ++ [AsmLabel l] ++ sfx) (pfx ++ sfx)) ==>
  !sfx pfx. (!l. MEM l (asm_label_refs (pfx ++ sfx)) ==> MEM l used) ==>
    asm_refines_own (pfx ++ sfx)
      (pfx ++ FILTER ($~ o asm_unused_label used) sfx)
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`P` |-> `asm_refines_own (pfx ++ sfx)`]
    unused_labels_filter_preserves_contextual_under) >>
  impl_tac >- metis_tac[asm_refines_own_trans] >>
  disch_then (qspecl_then [`sfx`, `pfx`, `used`] mp_tac) >>
  simp[asm_refines_own_refl]
QED
