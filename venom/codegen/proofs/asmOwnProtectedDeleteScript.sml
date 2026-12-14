(* Protected splice sites for the optimizer's deletion passes. *)
Theory asmOwnProtectedDelete
Ancestors
  asmOwnProtectedWindow asmOptOwnPruneUnreachable asmOwnSpliceStep
  asmFinalizerPrefixPruneJumps asmFinalizerPrefixUnused
  asmFinalizerPrefixUnreachable asmFinalizerPrefixJumpDelete
  asmOptPruneUnreachable asmSpliceOwn asmSpliceWithinOwn asmSplice asmSymOwnCode asmSymPc asmSymPcOwn
  asmSymSemWithin
  asmSymSem asmWf asmSem asmOptimizer symbolResolve list arithmetic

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
       sym_state_component_equality, asm_state_component_equality]
QED

Theorem jump_delete_own_plain_certificate:
  asm_static_wf (pre ++ [AsmPushLabel x; AsmOp "JUMP"] ++ AsmLabel x :: rest) ==>
  !env own u. u.sym_base.as_pc = LENGTH pre /\ u.sym_base.as_stack = [] ==>
  own_window_results pre [AsmPushLabel x; AsmOp "JUMP"] [] (AsmLabel x :: rest) env own u 2 0 /\
  sym_prefix_all (sym_steps_own
    (pre ++ [AsmPushLabel x; AsmOp "JUMP"] ++ AsmLabel x :: rest) env own)
      (\i stk. asm_plain_inst i) (\i. F)
      (pre ++ [AsmPushLabel x; AsmOp "JUMP"] ++ AsmLabel x :: rest) 2 u
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> conj_tac
  >- (mp_tac (Q.INST [`u` |-> `u`, `env` |-> `env`, `own` |-> `own`]
        jump_delete_window_results) >> simp[]) >>
  mp_tac (Q.INST [`chunk` |-> `[AsmPushLabel x; AsmOp "JUMP"]`,
    `post` |-> `AsmLabel x :: rest`, `ss` |-> `u`] plain_chunk_prefix_last_jump) >>
  simp[asm_plain_inst_def, is_data_inst_def]
QED

Theorem jump_delete_protected_window[local]:
  asm_static_wf (pre ++ [AsmPushLabel x; AsmOp "JUMP"] ++ AsmLabel x :: rest) ==>
  asm_own_protected_window pre [AsmPushLabel x; AsmOp "JUMP"] []
    (AsmLabel x :: rest)
Proof
  strip_tac >> irule asm_own_protected_window_from_plain >>
  simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def, asm_inst_size_def] >>
  map_every qx_gen_tac [`env`, `own`, `u`] >> strip_tac >>
  qpat_assum `asm_static_wf _` (mp_tac o MATCH_MP jump_delete_own_plain_certificate) >>
  disch_then (qspecl_then [`env`, `own`, `u`] mp_tac) >>
  simp[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qexistsl_tac [`2`, `0`] >> simp[] >> first_assum ACCEPT_TAC
QED

Theorem unused_label_window_results:
  u.sym_base.as_pc = LENGTH pre /\ u.sym_base.as_stack = [] ==>
  own_window_results pre [AsmLabel l] [] post env own u 1 0
Proof
  strip_tac >> BETA_TAC >>
  simp[sym_steps_own_def, sym_steps_own_one, EL_APPEND_EQN, sym_step_own_eq,
       sym_step_def, sym_lift_def, asm_step_def, asm_next_def, sym_terminal_def,
       sym_with_pc_def, splice_pc_def, sym_state_component_equality,
       asm_state_component_equality]
QED

Theorem unused_label_protected_window[local]:
  asm_static_wf (pre ++ [AsmLabel l] ++ post) /\
  ~MEM l (asm_label_refs (pre ++ [AsmLabel l] ++ post)) ==>
  asm_own_protected_window pre [AsmLabel l] [] post
Proof
  strip_tac >>
  `asm_splice_ok [AsmLabel l] []` by
    simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def] >>
  irule asm_own_protected_window_from_results >> simp[] >>
  qexistsl_tac [`1`, `0`] >> simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      gvs[sym_steps_own_def, EL_APPEND_EQN]) >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`env` |-> `env`, `own` |-> `own`, `u` |-> `u`] unused_label_window_results) >>
  simp[]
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
      gvs[sym_steps_own_def, EL_APPEND_EQN, asm_terminal_op_def]) >>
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
  strip_tac >> qspec_then `Rel` mp_tac prune_jumps_prefix_walk >>
  (impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
    conj_tac >- first_assum ACCEPT_TAC >> rpt gen_tac >> strip_tac >>
    qpat_assum `!pre pat repl post. _` (qspecl_then [`pre`, `[AsmPushLabel x; AsmOp "JUMP"]`,
                               `[]`, `AsmLabel x :: rest`] mp_tac) >>
    (impl_tac >- (irule jump_delete_protected_window >> simp[])) >> simp[])) >>
  disch_then (fn th => gen_tac >> qspecl_then [`p`, `[]`] mp_tac th) >> simp[]
QED

Theorem prune_unused_jumpdests_own_protected_if_splice:
  (!p. Rel p p) /\ (!p q r. Rel p q /\ Rel q r ==> Rel p r) /\ ^splice_rule ==>
  !p. asm_static_wf p ==> Rel p (FST (prune_unused_jumpdests p))
Proof
  strip_tac >> qspec_then `Rel` mp_tac prune_unused_prefix_walk >>
  (impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
    conj_tac >- first_assum ACCEPT_TAC >> rpt gen_tac >> strip_tac >>
    qpat_assum `!pre pat repl post. _` (qspecl_then [`pre`, `[AsmLabel l]`, `[]`, `post`] mp_tac) >>
    (impl_tac >- (irule unused_label_protected_window >> simp[])) >> simp[])) >>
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
