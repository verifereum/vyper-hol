(* Protected splice sites for the optimizer's deletion passes. *)
Theory asmOwnProtectedDelete
Ancestors
  asmOwnProtectedWindow asmOptOwnPruneUnreachable asmOwnSpliceStep
  asmOptOwnPruneJumps asmOwnPruneWalk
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

Theorem jump_delete_protected_window[local]:
  asm_static_wf (pre ++ [AsmPushLabel x; AsmOp "JUMP"] ++ AsmLabel x :: rest) ==>
  asm_own_protected_window pre [AsmPushLabel x; AsmOp "JUMP"] [] (AsmLabel x :: rest)
Proof
  strip_tac >> irule asm_own_protected_window_from_results >>
  simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def, asm_inst_size_def] >>
  qexistsl_tac [`2`, `0`] >> simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      match_mp_tac (Q.INST [`env` |-> `env`, `own` |-> `own`,
        `i` |-> `i`, `u` |-> `u`] own_straight_prefix_unmarked) >>
      simp[] >> qx_gen_tac `k` >> strip_tac >>
      `k = 0 \/ k = 1` by decide_tac >> gvs[asm_own_protected_mark_def]) >>
  rpt gen_tac >> strip_tac >> mp_tac (BETA_RULE jump_delete_window_results) >> simp[]
QED

Theorem prune_inefficient_jumps_own_protected_if_splice:
  (!p. Rel p p) /\ (!p q r. Rel p q /\ Rel q r ==> Rel p r) /\ ^splice_rule ==>
  !p. asm_static_wf p ==> Rel p (FST (prune_inefficient_jumps p))
Proof
  strip_tac >> qspec_then `Rel` mp_tac prune_jumps_prefix_walk >>
  (impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!pre pat repl post. _ ==> Rel _ _`
       (qspecl_then [`pre`, `[AsmPushLabel x; AsmOp "JUMP"]`, `[]`, `AsmLabel x :: rest`] mp_tac) >>
     (impl_tac >- simp[jump_delete_protected_window]) >> simp[])) >>
  disch_then (fn th => gen_tac >> qspecl_then [`p`, `[]`] mp_tac th) >> simp[]
QED

Theorem unused_label_protected_window[local]:
  asm_static_wf (pre ++ [AsmLabel l] ++ post) /\
  ~MEM l (asm_label_refs (pre ++ [AsmLabel l] ++ post)) ==>
  asm_own_protected_window pre [AsmLabel l] [] post
Proof
  strip_tac >> irule asm_own_protected_window_from_results >>
  fs[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def] >>
  qexistsl_tac [`1`, `0`] >> simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      gvs[sym_steps_own_def, EL_APPEND_EQN, asm_own_protected_mark_def]) >>
  rpt gen_tac >> strip_tac >> mp_tac (BETA_RULE unused_label_window_results) >> simp[]
QED

Theorem prune_unused_jumpdests_own_protected_if_splice:
  (!p. Rel p p) /\ (!p q r. Rel p q /\ Rel q r ==> Rel p r) /\ ^splice_rule ==>
  !p. asm_static_wf p ==> Rel p (FST (prune_unused_jumpdests p))
Proof
  strip_tac >> qspec_then `Rel` mp_tac prune_unused_prefix_walk >>
  (impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!pre pat repl post. _ ==> Rel _ _`
       (qspecl_then [`pre`, `[AsmLabel l]`, `[]`, `post`] mp_tac) >>
     (impl_tac >- simp[unused_label_protected_window]) >> simp[])) >>
  disch_then (fn th => gen_tac >> qspecl_then [`p`, `[]`, `asm_label_refs p`] mp_tac th) >>
  simp[prune_unused_jumpdests_def]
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
