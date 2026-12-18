(* Protected splice sites for the optimizer's deletion passes. *)
Theory asmOwnProtectedDelete
Ancestors
  asmOptWithinSplices asmOwnProtectedWindow asmOptOwnPruneUnreachable asmOwnSpliceStep
  asmFinalizerPrefixPruneJumps asmFinalizerPrefixUnused
  asmFinalizerPrefixUnreachable asmFinalizerPrefixJumpDelete
  asmOptPruneUnreachable asmSpliceOwn asmSpliceWithinOwn asmSplice asmSymOwnCode asmSymPc asmSymPcOwn
  asmSymSemWithin
  asmSymSem asmWf asmSem asmOptimizer symbolResolve list arithmetic

Theorem terminal_delete_protected_window[local]:
  asm_terminal_op t /\ ~asm_reachable_marker x /\
  asm_static_wf (pre ++ [t;x] ++ post) ==>
  asm_own_protected_window pre [t;x] [t] post
Proof
  strip_tac >> `asm_splice_ok [t;x] [t]` by metis_tac[terminal_prefix_splice_ok] >>
  irule asm_own_protected_window_from_results >> simp[] >> conj_tac
  >- (gvs[asm_terminal_op_def] >> rpt strip_tac >> gvs[asm_reachable_marker_def]) >>
  qexistsl_tac [`1`, `1`] >> simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      gvs[sym_steps_own_def, EL_APPEND_EQN, asm_terminal_op_def, asm_own_protected_mark_def]) >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`env` |-> `env`, `own` |-> `own`, `u` |-> `u`] terminal_delete_window_results) >>
  simp[]
QED

val splice_rule = ``!pre pat repl post.
  asm_own_protected_window pre pat repl post ==>
  Rel (pre ++ pat ++ post) (pre ++ repl ++ post)``;

Theorem prune_inefficient_jumps_own_protected_if_splice:
  (!p. Rel p p) /\ (!p q r. Rel p q /\ Rel q r ==> Rel p r) /\ ^splice_rule ==>
  !p. asm_static_wf p ==> Rel p (FST (prune_inefficient_jumps p))
Proof
  strip_tac >>
  mp_tac (Q.INST [`Rel` |-> `Rel`] prune_inefficient_jumps_plain_for) >>
  (impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rpt gen_tac >> strip_tac >>
     first_x_assum irule >>
     match_mp_tac (BETA_RULE asm_own_protected_plain_window) >>
     rpt conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE))) >>
  simp[]
QED

Theorem prune_unused_jumpdests_own_protected_if_splice:
  (!p. Rel p p) /\ (!p q r. Rel p q /\ Rel q r ==> Rel p r) /\ ^splice_rule ==>
  !p. asm_static_wf p ==> Rel p (FST (prune_unused_jumpdests p))
Proof
  strip_tac >>
  mp_tac (Q.INST [`Rel` |-> `Rel`] prune_unused_jumpdests_plain_for) >>
  (impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rpt gen_tac >> strip_tac >>
     first_x_assum irule >>
     match_mp_tac (BETA_RULE asm_own_protected_plain_window) >>
     rpt conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE))) >>
  simp[]
QED

Theorem prune_unreachable_own_protected_if_splice:
  (!p. Rel p p) /\ (!p q r. Rel p q /\ Rel q r ==> Rel p r) /\ ^splice_rule ==>
  !p. asm_static_wf p ==> Rel p (FST (prune_unreachable_code p))
Proof
  strip_tac >> qspec_then `Rel` mp_tac prune_unreachable_prefix_walk >>
  (impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
    conj_tac >- first_assum ACCEPT_TAC >> rpt gen_tac >> strip_tac >>
    qpat_assum `!pre pat repl post. _` (qspecl_then [`pre`, `[t;x]`, `[t]`, `post`] mp_tac) >>
    (impl_tac >- (irule terminal_delete_protected_window >> simp[])) >> simp[])) >>
  disch_then (fn th => gen_tac >> qspecl_then [`p`, `F`, `[]`] mp_tac th) >>
  simp[prune_unreachable_code_def]
QED
