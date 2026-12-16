(* Unreachable instructions after a terminal op can be dropped while both
   programs read the same fixed own-code bytes. *)
Theory asmOptOwnPruneUnreachable
Ancestors symbolResolve[qualified,ignore_grammar]
  asmOptPruneUnreachable asmFinalizerPrefixUnreachable asmOwnSpliceStep asmSpliceOwn asmSymPcOwn finalizerContractOwn
  asmSplice asmSymPc asmSymOwnCode asmSymSem asmOptimizer asmWf asmSem list

Theorem sym_steps_own_one:
  sym_steps_own p env own 1 ss =
  if ss.sym_base.as_pc ≥ LENGTH p then SymError "pc out of bounds"
  else sym_step_own p env own (EL ss.sym_base.as_pc p) ss
Proof
  REWRITE_TAC [arithmeticTheory.ONE, sym_steps_own_def] >> rw[] >>
  CASE_TAC >> simp[]
QED

Theorem terminal_delete_window_results:
  asm_terminal_op t /\ ~asm_reachable_marker x /\
  asm_static_wf (pre ++ [t;x] ++ post) /\
  u.sym_base.as_pc = LENGTH pre /\ u.sym_base.as_stack = [] ==>
  own_window_results pre [t;x] [t] post env own u 1 1
Proof
  strip_tac >> `asm_splice_ok [t;x] [t]` by metis_tac[terminal_prefix_splice_ok] >>
  BETA_TAC >> conj_tac
  >- (`t <> AsmOp "CODESIZE" /\ t <> AsmOp "CODECOPY"` by fs[asm_terminal_op_def] >>
      `sym_steps_own (pre ++ [t;x] ++ post) env own 1 u =
         sym_steps (pre ++ [t;x] ++ post) env 1 u /\
       sym_steps_own (pre ++ [t] ++ post) env own 1 u =
         sym_steps (pre ++ [t] ++ post) env 1 u` by
        (simp[sym_steps_own_one, sym_steps_pos, sym_steps_def, EL_APPEND_EQN,
              sym_step_own_eq] >> conj_tac >> CASE_TAC >> simp[]) >>
      drule_all terminal_prefix_window >>
      disch_then (qspecl_then [`post`, `env`] (assume_tac o CONJUNCT2)) >>
      simp[] >> metis_tac[]) >>
  `sym_with_pc (LENGTH pre) u = u` by
    (qpat_assum `u.sym_base.as_pc = LENGTH pre` (fn th => rewrite_tac[GSYM th]) >>
     simp[sym_with_pc_def]) >>
  simp[sym_steps_own_one, EL_APPEND_EQN] >> strip_tac >>
  qpat_assum `sym_with_pc (LENGTH pre) u = u`
    (fn th => CONV_TAC (RAND_CONV (RAND_CONV (REWR_CONV (GSYM th))))) >>
  irule splice_inst_step_own_terminal >> simp[]
QED

Theorem terminal_window_refines_own:
  asm_terminal_op t ∧ ¬asm_reachable_marker x ⇒
  asm_window_refines_own pfx [t; x] [t] rest
Proof
  strip_tac >>
  rw[asm_window_refines_own_def] >>
  qexistsl_tac [`1`, `1`] >>
  mp_tac (Q.INST [`pre` |-> `pfx`, `post` |-> `rest`, `u` |-> `ss`] terminal_delete_window_results) >> simp[]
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
  >- gvs[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def,
         symbolResolveTheory.asm_inst_size_def] >>
  REWRITE_TAC [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >>
  disch_then ACCEPT_TAC
QED

Theorem prune_unreachable_walk_refines_own_under:
  ∀sfx d pfx.
    (d ⇒ ∃pre t. pfx = pre ++ [t] ∧ asm_terminal_op t) ⇒
    asm_refines_own (pfx ++ sfx) (pfx ++ FST (prune_unreachable_walk d sfx))
Proof
  Induct >- simp[prune_unreachable_walk_def, asm_refines_own_refl] >>
  rpt strip_tac >> simp[prune_unreachable_walk_fst] >>
  IF_CASES_TAC
  >- (gvs[] >> irule asm_refines_own_trans >>
      qexists_tac `pre ++ t :: sfx` >> conj_tac
      >- (REWRITE_TAC [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >>
          irule prune_one_refines_own >> simp[]) >>
      first_x_assum (qspecl_then [`T`, `pre ++ [t]`] mp_tac) >>
      impl_tac >- (strip_tac >> qexistsl_tac [`pre`, `t`] >> simp[]) >>
      REWRITE_TAC [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND]) >>
  first_x_assum (qspecl_then [`asm_terminal_op h`, `pfx ++ [h]`] mp_tac) >>
  impl_tac >- (strip_tac >> qexistsl_tac [`pfx`, `h`] >> simp[]) >>
  REWRITE_TAC [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND]
QED

Theorem prune_unreachable_code_refines_own:
  ∀p. asm_refines_own p (FST (prune_unreachable_code p))
Proof
  gen_tac >> simp[prune_unreachable_code_def] >>
  qspecl_then [`p`, `F`, `[]`] mp_tac prune_unreachable_walk_refines_own_under >>
  simp[]
QED
