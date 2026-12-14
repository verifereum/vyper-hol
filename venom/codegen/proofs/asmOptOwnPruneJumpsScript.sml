(* Deleting a jump to the next label preserves runs over fixed own bytes. *)
Theory asmOptOwnPruneJumps
Ancestors
  asmOptPruneJumpsWindow staticAbortOptPruneJumpsWalk asmSpliceOwn asmSymPcOwn finalizerContractOwn
  asmSplice asmSymPc asmSpliceSimulation asmSymOwnCode asmSymSem asmOptimizer asmWf

Theorem jump_to_next_window_refines_own:
  asm_window_refines_own pfx [AsmPushLabel x; AsmOp "JUMP"] []
    (AsmLabel x :: rest)
Proof
  rw[asm_window_refines_own_def, asm_static_wf_def] >>
  RULE_ASSUM_TAC (REWRITE_RULE [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND]) >>
  pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >>
  mp_tac (Q.INST
    [`p` |-> `pfx ++ AsmPushLabel x :: AsmOp "JUMP" :: AsmLabel x :: rest`,
     `srcStep` |-> `sym_step_own (pfx ++ AsmPushLabel x :: AsmOp "JUMP" :: AsmLabel x :: rest) env own`,
     `srcSteps` |-> `sym_steps_own (pfx ++ AsmPushLabel x :: AsmOp "JUMP" :: AsmLabel x :: rest) env own`]
    jump_to_next_steps) >>
  impl_tac
  >- simp[sym_step_own_eq, sym_steps_own_def] >>
  disch_then (qx_choose_then `a` strip_assume_tac) >>
  qexistsl_tac [`SUC (SUC 0)`, `0`] >>
  simp[sym_steps_own_def, sym_terminal_def, splice_pc_def]
QED

Theorem prune_inefficient_jumps_refines_own_under:
  ∀sfx pfx.
    asm_refines_own (pfx ++ sfx) (pfx ++ FST (prune_inefficient_jumps sfx))
Proof
  mp_tac (Q.INST [`R` |-> `asm_refines_own`] prune_jumps_walk_refines_under) >>
  impl_tac
  >- (simp[asm_refines_own_refl] >> conj_tac
      >- metis_tac[asm_refines_own_trans] >>
      rpt gen_tac >> Cases_on `a` >> Cases_on `c` >>
      gvs[asm_jump_to_next_def] >>
      qmatch_goalsub_rename_tac `AsmPushLabel x` >>
      mp_tac (Q.INST
        [`pat` |-> `[AsmPushLabel x; AsmOp "JUMP"]`, `repl` |-> `[]`,
         `pfx` |-> `pre`, `sfx` |-> `AsmLabel x :: tail`]
        asm_splice_window_refines_own) >>
      pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >>
      simp[asm_splice_ok_def, jump_to_next_window_refines_own, is_data_inst_def,
           asm_label_refs_def, symbolResolveTheory.asm_inst_size_def]) >>
  simp[]
QED

Theorem prune_inefficient_jumps_refines_own:
  ∀p. asm_refines_own p (FST (prune_inefficient_jumps p))
Proof
  gen_tac >>
  qspecl_then [`p`, `[]`] mp_tac prune_inefficient_jumps_refines_own_under >>
  simp[]
QED
