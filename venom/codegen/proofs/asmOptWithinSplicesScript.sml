(* Bounded own-code runs through the optimizer's local deletions. *)
Theory asmOptWithinSplices
Ancestors
  asmSpliceWithinOwn asmSpliceWithin asmSymSemWithin asmRefinesWithin asmSplice asmSymOwnCode
  asmSymSem asmSymPc asmSymPcOwn asmSpliceOwn asmWf asmSem asmOptimizer list
  asmOwnPruneWalk asmOptOwnPruneJumps asmOptOwnPruneUnreachable asmOptPruneUnreachable asmOptPruneJumps
  asmFinalizerPrefixPruneJumps asmFinalizerPrefixJumpDelete
  asmFinalizerPrefixUnreachable asmFinalizerPrefixUnused

val plain_splice_rule = ``!pre pat repl post.
  asm_static_wf (pre ++ pat ++ post) /\ asm_splice_ok pat repl /\
  (!l. MEM (AsmLabel l) pat ==> ~MEM l (asm_label_refs (pre ++ pat ++ post))) /\
  own_plain_window pre pat repl post ==>
  Rel (pre ++ pat ++ post) (pre ++ repl ++ post)``;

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

Theorem prune_inefficient_jumps_plain_for:
  (!p. Rel p p) /\ (!p q r. Rel p q /\ Rel q r ==> Rel p r) /\ ^plain_splice_rule ==>
  !p. asm_static_wf p ==> Rel p (FST (prune_inefficient_jumps p))
Proof
  strip_tac >> qspec_then `Rel` mp_tac prune_jumps_prefix_walk >>
  (impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!pre pat repl post. _ ==> Rel _ _`
       (qspecl_then [`pre`, `[AsmPushLabel x; AsmOp "JUMP"]`, `[]`, `AsmLabel x :: rest`] mp_tac) >>
     (impl_tac >-
       (simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def, symbolResolveTheory.asm_inst_size_def] >>
        BETA_TAC >> rpt strip_tac >>
        drule jump_delete_own_plain_certificate >>
        disch_then (qspecl_then [`env`, `own`, `ss`] mp_tac) >>
        simp[] >> strip_tac >> qexistsl_tac [`2`, `0`] >> simp[] >> first_assum ACCEPT_TAC)) >>
     simp[])) >>
  disch_then (fn th => gen_tac >> qspecl_then [`p`, `[]`] mp_tac th) >> simp[]
QED

Theorem prune_unused_jumpdests_plain_for:
  (!p. Rel p p) /\ (!p q r. Rel p q /\ Rel q r ==> Rel p r) /\ ^plain_splice_rule ==>
  !p. asm_static_wf p ==> Rel p (FST (prune_unused_jumpdests p))
Proof
  strip_tac >> qspec_then `Rel` mp_tac prune_unused_prefix_walk >>
  (impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!pre pat repl post. _ ==> Rel _ _`
       (qspecl_then [`pre`, `[AsmLabel l]`, `[]`, `post`] mp_tac) >>
     (impl_tac >-
       (conj_tac >- first_assum ACCEPT_TAC >>
        conj_tac >- simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def] >>
        conj_tac >- simp[] >>
        mp_tac (Q.INST [`pat` |-> `[AsmLabel l]`, `repl` |-> `[]`]
          own_window_straight_prefixes) >>
        (impl_tac >-
          (simp[asm_plain_inst_def, is_data_inst_def] >> rpt strip_tac >>
           mp_tac (Q.INST [`u` |-> `ss`] unused_label_window_results) >> simp[])) >>
        disch_then ACCEPT_TAC)) >>
     simp[])) >>
  disch_then (fn th => gen_tac >> qspecl_then [`p`, `[]`, `asm_label_refs p`] mp_tac th) >>
  simp[prune_unused_jumpdests_def]
QED

Theorem prune_inefficient_jumps_within_own:
  asm_within_own p (FST (prune_inefficient_jumps p))
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`Rel` |-> `asm_within_own`] prune_inefficient_jumps_plain_for)) >>
  (impl_tac >-
    (conj_tac >- MATCH_ACCEPT_TAC (GEN_ALL (BETA_RULE asm_within_own_refl)) >>
     conj_tac >- MATCH_ACCEPT_TAC (GEN_ALL (BETA_RULE asm_within_own_trans)) >>
     rpt gen_tac >> strip_tac >>
     match_mp_tac (BETA_RULE asm_splice_plain_within_own) >> simp[])) >>
  disch_then (qspec_then `p` mp_tac) >> simp[]
QED

Theorem prune_unused_jumpdests_within_own:
  asm_within_own p (FST (prune_unused_jumpdests p))
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`Rel` |-> `asm_within_own`] prune_unused_jumpdests_plain_for)) >>
  (impl_tac >-
    (conj_tac >- MATCH_ACCEPT_TAC (GEN_ALL (BETA_RULE asm_within_own_refl)) >>
     conj_tac >- MATCH_ACCEPT_TAC (GEN_ALL (BETA_RULE asm_within_own_trans)) >>
     rpt gen_tac >> strip_tac >>
     match_mp_tac (BETA_RULE asm_splice_plain_within_own) >> simp[])) >>
  disch_then (qspec_then `p` mp_tac) >> simp[]
QED

Theorem terminal_within_own[local]:
  asm_terminal_op t /\ ~asm_reachable_marker x /\
  asm_static_wf (pre ++ [t;x] ++ post) ==>
  own_window_within pre [t; x] [t] post
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  BETA_TAC >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `p = pre ++ [t; x] ++ post` >>
  qabbrev_tac `q = pre ++ [t] ++ post` >>
  `LENGTH pre < LENGTH p /\ EL (LENGTH pre) p = t /\
   LENGTH pre < LENGTH q /\ EL (LENGTH pre) q = t` by
    simp[Abbr `p`, Abbr `q`, EL_APPEND_EQN] >>
  mp_tac (BETA_RULE (Q.INST [`u` |-> `ss`] terminal_delete_window_results)) >>
  (impl_tac >- simp[Abbr `p`]) >>
  qpat_assum `Abbrev (p = _)` (pure_once_rewrite_tac o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `Abbrev (q = _)` (pure_once_rewrite_tac o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[sym_steps_own_one] >> strip_tac >>
  Cases_on `k` >> fs[sym_run_within_for_def] >>
  `2 * SUC n = SUC (2 * n + 1)` by decide_tac >> pop_assum SUBST1_TAC >>
  Cases_on `Q t` >> fs[sym_run_within_for_def] >>
  Cases_on `sym_step_own p env own t ss` >>
  Cases_on `sym_step_own q env own (EL (LENGTH pre) p) ss` >>
  gvs[sym_result_rel_def, sym_terminal_def] >>
  disj2_tac >> qexistsl_tac [`1`, `1`, `s`] >>
  simp[sym_steps_own_one] >> BETA_TAC >> rpt strip_tac >>
  gvs[sym_steps_own_def]
QED

Theorem prune_unreachable_code_within_own:
  asm_within_own p (FST (prune_unreachable_code p))
Proof
  mp_tac (Q.SPEC `asm_within_own` prune_unreachable_prefix_walk) >>
  (impl_tac >-
    (rpt conj_tac
     >- metis_tac[asm_within_own_refl]
     >- metis_tac[asm_within_own_trans] >>
     rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`pat` |-> `[t; x]`, `repl` |-> `[t]`]
       asm_splice_window_within_own) >>
     (impl_tac >-
       (conj_tac >- metis_tac[terminal_prefix_splice_ok] >>
        conj_tac
        >- (simp[] >> gen_tac >> strip_tac >> gvs[asm_terminal_op_def, asm_reachable_marker_def]) >>
        simp[terminal_within_own])) >>
     BETA_TAC >> simp[])) >>
  disch_then (qspecl_then [`p`, `F`, `[]`] mp_tac) >>
  simp[prune_unreachable_code_def]
QED
