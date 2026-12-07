(* Protected splice windows for the optimizer's control simplifications. *)
Theory asmOwnProtectedControl
Ancestors
  asmOwnProtectedWindow asmOptOwnMergeIszero asmOptOwnInefficientJumps
  asmFinalizerPrefixIszero asmFinalizerPrefixInefficient
  asmSpliceOwn asmSplice asmSymPc asmSymSem asmOptimizer asmWf asmSem
  symbolResolve arithmetic list

val unmarked_prefix = BETA_RULE (Q.INST
  [`Mark` |-> `\x. x = AsmOp "MLOAD" \/ x = AsmOp "MCOPY" \/ x = AsmOp "SHA3"`]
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
   name <> "MLOAD" /\ name <> "MCOPY" /\ name <> "SHA3"`
    by gvs[asm_returns_zero_or_one_def] >>
  irule asm_own_protected_window_from_results >>
  simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def, asm_inst_size_def] >>
  qexistsl_tac [`3`, `1`] >> simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      match_mp_tac (REWRITE_RULE [DE_MORGAN_THM] unmarked_prefix) >>
      simp[] >>
      qx_gen_tac `k` >> strip_tac >>
      `k = 0 \/ k = 1 \/ k = 2` by decide_tac >> gvs[]) >>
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
      mp_tac (Q.INST [`chunk` |->
         `[AsmOp "ISZERO"; AsmOp "ISZERO"; AsmPushLabel l; AsmOp "JUMPI"]`,
         `post` |-> `rest`] unmarked_prefix) >>
      qpat_x_assum `sym_steps_own _ _ _ _ _ = _`
        (assume_tac o PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
      pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND, DE_MORGAN_THM] >>
      simp[] >> disch_then irule >>
      qx_gen_tac `k` >> strip_tac >>
      `k = 0 \/ k = 1 \/ k = 2 \/ k = 3` by decide_tac >> gvs[]) >>
  rpt gen_tac >> strip_tac >>
  match_mp_tac (SIMP_RULE (srw_ss()) [] (BETA_RULE iszero_jumpi_window_results)) >> simp[]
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

(* A terminal result fixes every later step count. If the window diagram
   cuts earlier, an interior successful state cannot be its join. *)
Theorem own_window_terminal_at_interior_cut[local]:
  asm_window_refines_own pre pat repl post /\
  asm_static_wf (pre ++ pat ++ post) /\
  u.sym_base.as_pc = LENGTH pre /\ u.sym_base.as_stack = [] /\
  (!i a. 0 < i /\ i < d /\ sym_steps_own (pre ++ pat ++ post) env own i u = SymOK a ==>
     LENGTH pre < a.sym_base.as_pc /\ a.sym_base.as_pc < LENGTH pre + LENGTH pat) /\
  sym_terminal (sym_steps_own (pre ++ pat ++ post) env own d u) ==>
  ?e. sym_result_rel (sym_steps_own (pre ++ pat ++ post) env own d u)
                     (sym_steps_own (pre ++ repl ++ post) env own e u)
Proof
  strip_tac >> fs[asm_window_refines_own_def] >>
  first_x_assum (qspecl_then [`env`, `own`, `u`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `j` (qx_choose_then `j'` strip_assume_tac)) >>
  qabbrev_tac `p = pre ++ pat ++ post` >> qabbrev_tac `q = pre ++ repl ++ post` >>
  qexists_tac `j'` >> Cases_on `j < d`
  >- (`sym_steps_own p env own d u =
        (case sym_steps_own p env own j u of
         SymOK a => sym_steps_own p env own (d - j) a | r => r)` by
        (`j + (d - j) = d` by decide_tac >>
         mp_tac (Q.SPECL [`p`, `env`, `own`, `j`, `d-j`, `u`] sym_steps_own_add) >>
         asm_rewrite_tac[]) >>
      Cases_on `sym_steps_own p env own j u` >> gvs[sym_terminal_def] >>
      qpat_assum `!i a. 0 < i /\ _ ==> _` drule_all >> strip_tac >> decide_tac) >>
  `sym_steps_own p env own j u =
     (case sym_steps_own p env own d u of
      SymOK a => sym_steps_own p env own (j-d) a | r => r)` by
     (`d + (j-d) = j` by decide_tac >>
      mp_tac (Q.SPECL [`p`, `env`, `own`, `d`, `j-d`, `u`] sym_steps_own_add) >>
      asm_rewrite_tac[]) >>
  Cases_on `sym_steps_own p env own d u` >> gvs[sym_terminal_def]
QED

val jump_pat = ``[AsmPushLabel x; AsmOp "JUMPI"; AsmPushLabel y; AsmOp "JUMP"]``;
val jump_repl = ``[AsmOp "ISZERO"; AsmPushLabel y; AsmOp "JUMPI"]``;

Theorem inefficient_jump_protected_window[local]:
  asm_static_wf (pre ++ ^jump_pat ++ AsmLabel x :: rest) ==>
  asm_own_protected_window pre ^jump_pat ^jump_repl (AsmLabel x :: rest)
Proof
  strip_tac >> simp[asm_own_protected_window_def] >> conj_tac
  >- (simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def, asm_inst_size_def] >>
      rw[] >> EVAL_TAC) >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `p = pre ++ ^jump_pat ++ AsmLabel x :: rest` >>
  qabbrev_tac `q = pre ++ ^jump_repl ++ AsmLabel x :: rest` >>
  qspecl_then [`pre`, `x`, `y`, `rest`, `env`, `u`] mp_tac inefficient_jump_window_with_bounds >>
  (impl_tac >- fs[Abbr `p`]) >>
  qpat_assum `Abbrev (p = _)` (fn th => pure_rewrite_tac [SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_assum `Abbrev (q = _)` (fn th => pure_rewrite_tac [SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  disch_then (qx_choose_then `d` strip_assume_tac) >>
  `!n. n <= d ==> sym_steps_own p env own n u = sym_steps p env n u` by
    (rpt strip_tac >> irule sym_steps_own_eq_without_code_reads >>
     rpt strip_tac >> `i < d` by decide_tac >>
     qpat_assum `!i a. i < d /\ _ ==> _` drule_all >> strip_tac >>
     `i = 0 \/ i = 1 \/ i = 2 \/ i = 3` by decide_tac >>
     gvs[Abbr `p`, EL_APPEND_EQN]) >>
  `!i a. i < d /\ sym_steps_own p env own i u = SymOK a ==>
     a.sym_base.as_pc = LENGTH pre + i` by
    (rpt strip_tac >> `i <= d` by decide_tac >> metis_tac[]) >>
  `sym_with_pc (splice_pc (LENGTH pre) 4 3 (LENGTH pre)) u = u` by
    (simp[splice_pc_def, sym_with_pc_def] >>
     qpat_assum `u.sym_base.as_pc = LENGTH pre` (SUBST1_TAC o SYM) >> simp[]) >>
  qexists_tac `d` >> simp[] >> conj_tac
  >- (rpt strip_tac >> qpat_assum `!i a. i < d /\ sym_steps_own _ _ _ _ _ = _ ==> _`
        drule_all >> strip_tac >>
      `i = 0 \/ i = 1 \/ i = 2 \/ i = 3` by decide_tac >> gvs[Abbr `p`, EL_APPEND_EQN]) >>
  conj_tac
  >- (rpt strip_tac >> `sym_steps p env d u = SymOK a` by fs[] >>
      qpat_assum `!a. _ ==> ?e. _` drule >>
      disch_then (qx_choose_then `e` strip_assume_tac) >> simp[] >> qexists_tac `e` >>
      `sym_steps_own q env own e u = sym_steps q env e u` by
        (qunabbrev_tac `q` >> irule sym_steps_own_agree_on_chunk >> simp[]) >> simp[]) >>
  strip_tac >> qunabbrev_tac `p` >> qunabbrev_tac `q` >>
  qpat_assum `!n. n <= d ==> _`
    (qspec_then `d` (SUBST1_TAC o SYM o SIMP_RULE bool_ss [LESS_EQ_REFL])) >>
  irule own_window_terminal_at_interior_cut >>
  simp[jumpi_over_jump_window_refines_own] >>
  rpt strip_tac >> `a.sym_base.as_pc = LENGTH pre + i` by metis_tac[] >> decide_tac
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
