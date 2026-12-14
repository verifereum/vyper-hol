(* Unreachable instructions after a terminal op can be dropped while both
   programs read the same fixed own-code bytes. *)
Theory asmOptOwnPruneUnreachable
Ancestors symbolResolve[qualified,ignore_grammar]
  asmOptPruneUnreachable staticAbortOptPruneUnreachableWalk
  asmSpliceOwn asmSymPcOwn finalizerContractOwn
  asmSplice asmSymPc asmSymOwnCode asmSymSem asmOptimizer asmWf asmSem list

Theorem sym_steps_own_one:
  sym_steps_own p env own 1 ss =
  if ss.sym_base.as_pc ≥ LENGTH p then SymError "pc out of bounds"
  else sym_step_own p env own (EL ss.sym_base.as_pc p) ss
Proof
  REWRITE_TAC [arithmeticTheory.ONE, sym_steps_own_def] >> rw[] >>
  CASE_TAC >> simp[]
QED

Theorem terminal_window_refines_own:
  asm_terminal_op t ∧ ¬asm_reachable_marker x ⇒
  asm_window_refines_own pfx [t; x] [t] rest
Proof
  rw[asm_window_refines_own_def] >>
  `t <> AsmOp "CODESIZE" /\ t <> AsmOp "CODECOPY"` by fs[asm_terminal_op_def] >>
  qexistsl_tac [`1`, `1`] >>
  simp[sym_steps_own_one, EL_APPEND_EQN, sym_step_own_eq] >>
  irule terminal_step_splice >> simp[]
QED

Theorem prune_one_refines_own:
  asm_terminal_op t ∧ ¬asm_reachable_marker x ⇒
  asm_refines_own (pfx ++ t :: x :: rest) (pfx ++ t :: rest)
Proof
  strip_tac >> Cases_on `is_data_inst x`
  >- (simp[asm_refines_own_def] >> metis_tac[terminal_data_not_wf]) >>
  `∀l. x ≠ AsmLabel l` by (rpt strip_tac >> gvs[asm_reachable_marker_def]) >>
  `∃name. t = AsmOp name` by gvs[asm_terminal_op_def] >>
  drule_all terminal_window_refines_own >>
  disch_then (qspecl_then [`rest`, `pfx`] assume_tac) >>
  mp_tac (Q.INST [`pat` |-> `[t; x]`, `repl` |-> `[t]`, `sfx` |-> `rest`]
            asm_splice_window_refines_own) >>
  impl_tac
  >- (conj_tac >- metis_tac[terminal_nondata_splice_ok] >> gvs[]) >>
  REWRITE_TAC [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >>
  disch_then ACCEPT_TAC
QED

Theorem prune_unreachable_walk_refines_own_under:
  ∀sfx d pfx.
    (d ⇒ ∃pre t. pfx = pre ++ [t] ∧ asm_terminal_op t) ⇒
    asm_refines_own (pfx ++ sfx) (pfx ++ FST (prune_unreachable_walk d sfx))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`P` |-> `asm_refines_own (pfx ++ sfx)`]
    prune_unreachable_walk_preserves_contextual_under) >>
  impl_tac
  >- (pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
      metis_tac[prune_one_refines_own, asm_refines_own_trans]) >>
  disch_then (qspecl_then [`sfx`, `d`, `pfx`] mp_tac) >>
  simp[asm_refines_own_refl]
QED

Theorem prune_unreachable_code_refines_own:
  ∀p. asm_refines_own p (FST (prune_unreachable_code p))
Proof
  gen_tac >> simp[prune_unreachable_code_def] >>
  qspecl_then [`p`, `F`, `[]`] mp_tac prune_unreachable_walk_refines_own_under >>
  simp[]
QED
