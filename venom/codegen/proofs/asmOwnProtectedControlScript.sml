(* Protected splice windows for the optimizer's control simplifications. *)
Theory asmOwnProtectedControl
Ancestors
  asmOwnProtectedWindow asmOptOwnMergeIszero asmOptOwnInefficientJumps
  asmSymPcOwn
  asmFinalizerPrefixIszero asmFinalizerPrefixInefficient
  asmSpliceOwn asmSplice asmSymPc asmSymSem asmOptimizer asmWf asmSem
  symbolResolve arithmetic list

val unmarked_prefix = BETA_RULE (Q.INST
  [`Mark` |-> `asm_own_protected_mark`]
  own_straight_prefix_unmarked);

Theorem iszero_pair_protected_window[local]:
  asm_returns_zero_or_one x /\
  asm_static_wf (pre ++ [x; AsmOp "ISZERO"; AsmOp "ISZERO"] ++ rest) ==>
  asm_own_protected_window pre [x; AsmOp "ISZERO"; AsmOp "ISZERO"] [x] rest
Proof
  strip_tac >>
  Q.SUBGOAL_THEN `?name. x = AsmOp name`
    (qx_choose_then `name` SUBST_ALL_TAC)
  >- gvs[asm_returns_zero_or_one_def] >>
  `AsmOp name <> AsmOp "JUMP" /\ AsmOp name <> AsmOp "JUMPI" /\
   ~asm_own_protected_mark (AsmOp name)`
    by gvs[asm_returns_zero_or_one_def, asm_own_protected_mark_def] >>
  irule asm_own_protected_window_from_results >>
  simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def, asm_inst_size_def] >>
  qexistsl_tac [`3`, `1`] >> simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      match_mp_tac unmarked_prefix >>
      simp[] >>
      qx_gen_tac `k` >> strip_tac >>
      `k = 0 \/ k = 1 \/ k = 2` by decide_tac >> gvs[asm_own_protected_mark_def]) >>
  rpt gen_tac >> strip_tac >>
  match_mp_tac (SIMP_RULE (srw_ss()) [] (BETA_RULE iszero_pair_window_results)) >> simp[]
QED

Theorem iszero_jumpi_protected_window[local]:
  asm_static_wf (pre ++ [AsmOp "ISZERO"; AsmOp "ISZERO"] ++
                 AsmPushLabel l :: AsmOp "JUMPI" :: rest) ==>
  asm_own_protected_window pre [AsmOp "ISZERO"; AsmOp "ISZERO"] []
    (AsmPushLabel l :: AsmOp "JUMPI" :: rest)
Proof
  strip_tac >> irule asm_own_protected_window_from_results >>
  simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def, asm_inst_size_def] >>
  qexistsl_tac [`4`, `2`] >> simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `sym_steps_own _ _ _ i u = SymOK a`
        (assume_tac o PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
      mp_tac (Q.INST [
        `chunk` |-> `[AsmOp "ISZERO"; AsmOp "ISZERO"; AsmPushLabel l; AsmOp "JUMPI"]`,
        `post` |-> `rest`] unmarked_prefix) >>
      pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[] >>
      (impl_tac >- (qx_gen_tac `k` >> strip_tac >>
        `k = 0 \/ k = 1 \/ k = 2 \/ k = 3` by decide_tac >>
        gvs[asm_own_protected_mark_def])) >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`pfx` |-> `pre`, `ss` |-> `u`] iszero_jumpi_window_results) >>
  simp[]
QED

val protected_lift = ``!pre pat repl post.
  asm_own_protected_window pre pat repl post ==>
  Rel (pre ++ pat ++ post) (pre ++ repl ++ post)``;

Theorem merge_iszero_own_protected_if_splice:
  (!p. Rel p p) /\ (!p q r. Rel p q /\ Rel q r ==> Rel p r) /\ ^protected_lift ==>
  !p. asm_static_wf p ==> Rel p (FST (merge_iszero p))
Proof
  strip_tac >> ho_match_mp_tac merge_iszero_prefix_transport_for >> simp[] >>
  conj_tac >- metis_tac[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >> first_x_assum irule >>
      simp[iszero_pair_protected_window]) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!pre pat repl post. _ ==> _`
    (qspecl_then [`pre`, `[AsmOp "ISZERO"; AsmOp "ISZERO"]`, `[]`,
      `AsmPushLabel l :: AsmOp "JUMPI" :: rest`] mp_tac) >>
  pure_rewrite_tac[APPEND, APPEND_NIL] >> disch_then irule >>
  irule iszero_jumpi_protected_window >> first_assum ACCEPT_TAC
QED

val jump_pat = ``[AsmPushLabel x; AsmOp "JUMPI"; AsmPushLabel y; AsmOp "JUMP"]``;
val jump_repl = ``[AsmOp "ISZERO"; AsmPushLabel y; AsmOp "JUMPI"]``;

Theorem own_steps_nonterminal_prefix[local]:
  !d u.
    (!i a. i < d /\ sym_steps_own p env own i u = SymOK a /\
           a.sym_base.as_pc < LENGTH p ==>
      ~sym_terminal (sym_step_own p env own (EL a.sym_base.as_pc p) a)) ==>
    ~sym_terminal (sym_steps_own p env own d u)
Proof
  Induct >- simp[sym_steps_own_def, sym_terminal_def] >>
  gen_tac >> strip_tac >> simp[sym_steps_own_def] >>
  IF_CASES_TAC >> simp[sym_terminal_def] >>
  first_assum (qspecl_then [`0`, `u`] mp_tac) >>
  simp[sym_steps_own_def] >>
  Cases_on `sym_step_own p env own (EL u.sym_base.as_pc p) u` >>
  simp[sym_terminal_def] >> first_x_assum irule >>
  rpt strip_tac >> first_x_assum (qspecl_then [`SUC i`, `a`] mp_tac) >>
  simp[sym_steps_own_def]
QED

Theorem inefficient_jump_protected_window[local]:
  asm_static_wf (pre ++ ^jump_pat ++ AsmLabel x :: rest) ==>
  asm_own_protected_window pre ^jump_pat ^jump_repl (AsmLabel x :: rest)
Proof
  strip_tac >>
  `asm_splice_ok ^jump_pat ^jump_repl` by
    (simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def, asm_inst_size_def] >>
     rw[] >> EVAL_TAC) >>
  (* The first jump can leave the window after two steps. *)
  simp[asm_own_protected_window_def, asm_label_refs_def] >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `p = pre ++ ^jump_pat ++ AsmLabel x :: rest` >>
  qabbrev_tac `q = pre ++ ^jump_repl ++ AsmLabel x :: rest` >>
  mp_tac (Q.SPECL [`pre`, `x`, `y`, `rest`, `env`, `u`]
    inefficient_jump_window_with_bounds) >>
  (impl_tac >- fs[Abbr `p`]) >> strip_tac >>
  `!i a. i < d /\ sym_steps p env i u = SymOK a ==>
    EL a.sym_base.as_pc p = EL i ^jump_pat` by
    (rpt strip_tac >>
     qpat_assum `!i a. i < d /\ _ ==> _` (qspecl_then [`i`, `a`] mp_tac) >>
     (impl_tac >- fs[Abbr `p`]) >>
     disch_then (PURE_ONCE_REWRITE_TAC o single o CONJUNCT1) >>
     `i < 4` by decide_tac >>
     simp[Abbr `p`, EL_APPEND_EQN]) >>
  `!n. n <= d ==> sym_steps_own p env own n u = sym_steps p env n u` by
    (rpt strip_tac >> irule sym_steps_own_eq_without_code_reads >>
     rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `i < d` by decide_tac >>
     qpat_assum `!i a. i < d /\ _ ==> EL _ _ = _`
       (qspecl_then [`i`, `t`] mp_tac) >>
     (impl_tac >- simp[]) >> disch_then (PURE_ONCE_REWRITE_TAC o single) >>
     `i = 0 \/ i = 1 \/ i = 2 \/ i = 3` by decide_tac >> gvs[]) >>
  `!n. n <= 3 ==> sym_steps_own q env own n u = sym_steps q env n u` by
    (rpt strip_tac >> simp_tac bool_ss [Abbr `q`] >>
     irule sym_steps_own_agree_on_chunk >> simp[]) >>
  `sym_with_pc (splice_pc (LENGTH pre) 4 3 (LENGTH pre)) u = u` by
    (simp[splice_pc_def, sym_with_pc_def] >>
     qpat_assum `u.sym_base.as_pc = LENGTH pre` (PURE_ONCE_REWRITE_TAC o single o SYM) >> simp[]) >>
  `!i a. i < d /\ sym_steps_own p env own i u = SymOK a ==>
    EL a.sym_base.as_pc p = EL i ^jump_pat` by
    (rpt gen_tac >> strip_tac >> `i <= d` by decide_tac >>
     qpat_assum `!n. n <= d ==> _` (qspec_then `i` mp_tac) >> simp[] >>
     disch_then (fn th => fs[th]) >>
     first_assum irule >> simp[]) >>
  qexists_tac `d` >> simp[] >>
  rpt conj_tac
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      qpat_assum `!i a. i < d /\ sym_steps_own _ _ _ _ _ = _ ==> _`
        (qspecl_then [`i`, `a`] mp_tac) >>
      (impl_tac >- simp[]) >> disch_then (PURE_ONCE_REWRITE_TAC o single) >>
      `i = 0 \/ i = 1 \/ i = 2 \/ i = 3` by decide_tac >>
      gvs[asm_own_protected_mark_def])
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!a. sym_steps _ _ d u = _ ==> ?e. _`
        (qspec_then `a` mp_tac) >> fs[Abbr `p`, Abbr `q`] >> strip_tac >>
      simp[] >> qexists_tac `e` >> simp[]) >>
  `~sym_terminal (sym_steps_own p env own d u)` suffices_by simp[] >>
  irule own_steps_nonterminal_prefix >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!i a. i < d /\ sym_steps_own _ _ _ _ _ = _ ==> _`
    (qspecl_then [`i`, `a`] mp_tac) >>
  (impl_tac >- simp[]) >> disch_then (PURE_ONCE_REWRITE_TAC o single) >>
  `i = 0 \/ i = 1 \/ i = 2 \/ i = 3` by decide_tac >>
  gvs[sym_step_own_eq, sym_step_push_label, sym_terminal_def,
      sym_step_def, sym_step_op_def, sym_set_stack_def, sym_jumps_not_terminal]
QED

Theorem optimize_inefficient_jumps_own_protected_if_splice:
  (!p. Rel p p) /\ (!p q r. Rel p q /\ Rel q r ==> Rel p r) /\ ^protected_lift ==>
  !p. asm_static_wf p ==> Rel p (FST (optimize_inefficient_jumps p))
Proof
  strip_tac >> ho_match_mp_tac inefficient_jumps_prefix_walk >> simp[] >>
  conj_tac >- metis_tac[] >>
  rpt gen_tac >> strip_tac >> first_x_assum irule >>
  simp[inefficient_jump_protected_window]
QED
