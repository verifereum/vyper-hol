(* Deleting a jump to the next label preserves runs over fixed own bytes. *)
Theory asmOptOwnPruneJumps
Ancestors
  asmFinalizerPrefixJumpDelete asmOptPruneJumps asmSpliceOwn asmSymPcOwn finalizerContractOwn
  asmSplice asmSymPc asmSymOwnCode asmSymSem asmOptimizer asmWf

Theorem jump_delete_window_results:
  asm_static_wf (pre ++ [AsmPushLabel x; AsmOp "JUMP"] ++ AsmLabel x :: rest) /\
  u.sym_base.as_pc = LENGTH pre /\ u.sym_base.as_stack = [] ==>
  own_window_results pre [AsmPushLabel x; AsmOp "JUMP"] [] (AsmLabel x :: rest) env own u 2 0
Proof
  strip_tac >> BETA_TAC >>
  `sym_steps_own (pre ++ [AsmPushLabel x; AsmOp "JUMP"] ++ AsmLabel x :: rest)
     env own 2 u = sym_steps (pre ++ [AsmPushLabel x; AsmOp "JUMP"] ++
                             AsmLabel x :: rest) env 2 u` by
    (irule sym_steps_own_agree_on_chunk >> simp[]) >>
  drule_all jump_delete_prefix_chunk >> strip_tac >>
  simp[sym_steps_own_def, sym_terminal_def, sym_with_pc_def, splice_pc_def,
       sym_state_component_equality, asmSemTheory.asm_state_component_equality]
QED

Theorem jump_to_next_window_refines_own:
  asm_window_refines_own pfx [AsmPushLabel x; AsmOp "JUMP"] []
    (AsmLabel x :: rest)
Proof
  rw[asm_window_refines_own_def] >>
  qexistsl_tac [`2`, `0`] >>
  mp_tac (Q.INST [`pre` |-> `pfx`, `u` |-> `ss`] jump_delete_window_results) >> simp[]
QED

Theorem prune_inefficient_jumps_refines_own_under:
  ∀sfx pfx.
    asm_refines_own (pfx ++ sfx) (pfx ++ FST (prune_inefficient_jumps sfx))
Proof
  ho_match_mp_tac prune_inefficient_jumps_ind >>
  reverse (rpt conj_tac)
  >- simp[prune_inefficient_jumps_def, asm_refines_own_refl]
  >- simp[prune_inefficient_jumps_def, asm_refines_own_refl]
  >- simp[prune_inefficient_jumps_def, asm_refines_own_refl] >>
  rpt gen_tac >> strip_tac >> simp[prune_inefficient_jumps_fst] >>
  reverse IF_CASES_TAC
  >- (gvs[] >> gen_tac >>
      first_x_assum (qspec_then `pfx ++ [a]` mp_tac) >>
      REWRITE_TAC [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >>
      simp[]) >>
  Cases_on `a` >> gvs[asm_jump_to_next_def] >>
  Cases_on `c` >> gvs[] >> gen_tac >>
  qmatch_goalsub_rename_tac `AsmPushLabel lbl` >>
  irule asm_refines_own_trans >>
  qexists_tac `pfx ++ AsmLabel lbl :: rest` >> simp[] >>
  mp_tac (Q.INST [`pat` |-> `[AsmPushLabel lbl; AsmOp "JUMP"]`,
                  `repl` |-> `[]`,
                  `sfx` |-> `AsmLabel lbl :: rest`] asm_splice_window_refines_own) >>
  impl_tac
  >- simp[asm_splice_ok_def, jump_to_next_window_refines_own, is_data_inst_def,
          asm_label_refs_def, symbolResolveTheory.asm_inst_size_def] >>
  REWRITE_TAC [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >>
  disch_then ACCEPT_TAC
QED

Theorem prune_inefficient_jumps_refines_own:
  ∀p. asm_refines_own p (FST (prune_inefficient_jumps p))
Proof
  gen_tac >>
  qspecl_then [`p`, `[]`] mp_tac prune_inefficient_jumps_refines_own_under >>
  simp[]
QED
