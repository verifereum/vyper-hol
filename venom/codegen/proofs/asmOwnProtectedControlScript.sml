(* Protected splice windows for the optimizer's control simplifications. *)
Theory asmOwnProtectedControl
Ancestors
  asmOwnProtectedWindow asmOptOwnMergeIszero asmOptOwnInefficientJumps
  asmOptWithinInefficient asmOptWithinIszero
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
  strip_tac >> irule asm_own_protected_window_from_plain >>
  simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def, asm_inst_size_def] >>
  map_every qx_gen_tac [`env`, `own`, `u`] >> strip_tac >>
  mp_tac (Q.SPECL [`env`, `own`, `u`]
    (Q.INST [`post` |-> `rest`] iszero_jumpi_own_plain_certificate)) >>
  simp[] >>
  disch_then (qx_choosel_then [`d`, `e`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`d`, `e`] >> simp[] >> first_assum ACCEPT_TAC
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

Theorem inefficient_jump_protected_window[local]:
  asm_static_wf (pre ++ ^jump_pat ++ AsmLabel x :: rest) ==>
  asm_own_protected_window pre ^jump_pat ^jump_repl (AsmLabel x :: rest)
Proof
  strip_tac >> irule asm_own_protected_window_from_plain >>
  `asm_splice_ok ^jump_pat ^jump_repl` by
    (simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def, asm_inst_size_def] >>
     rw[] >> EVAL_TAC) >>
  simp[asm_label_refs_def] >>
  map_every qx_gen_tac [`env`, `own`, `u`] >> strip_tac >>
  qpat_assum `asm_static_wf _` (mp_tac o MATCH_MP inefficient_own_plain_certificate) >>
  disch_then (qspecl_then [`env`, `own`, `u`] mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`d`, `e`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`d`, `e`] >> simp[] >> first_assum ACCEPT_TAC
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
