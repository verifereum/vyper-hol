Theory asmOwnProtectedPeephole
Ancestors
  staticAbortOptStackWalk asmOptOwnPeephole asmOptPeephole asmOwnProtectedWindow
  asmSpliceOwn asmSplice asmWf asmOptimizer asmIR symbolResolve arithmetic list rich_list

fun prove_peephole_window d e results =
  irule asm_own_protected_window_from_results >>
  simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def,
       asm_inst_size_def, dup2_opcode, DISJ_IMP_THM, FORALL_AND_THM] >>
  qexistsl_tac [d, e] >> simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      match_mp_tac (Q.INST [`env` |-> `env`, `own` |-> `own`,
        `i` |-> `i`, `u` |-> `u`] own_straight_prefix_unmarked) >>
      simp[] >> qx_gen_tac `k` >> strip_tac >>
      `k = 0 \/ k = 1 \/ k = 2` by decide_tac >>
      gvs[asm_own_protected_mark_def]) >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`pfx` |-> `pre`, `sfx` |-> `rest`, `ss` |-> `u`] results) >>
  simp[];

Theorem dup1_swap2_swap1_protected_window[local]:
  asm_static_wf (pre ++ [AsmOp "DUP1"; AsmOp "SWAP2"; AsmOp "SWAP1"] ++ rest) ==>
  asm_own_protected_window pre [AsmOp "DUP1"; AsmOp "SWAP2"; AsmOp "SWAP1"] [AsmOp "SWAP1"; AsmOp "DUP2"] rest
Proof
  strip_tac >>
  prove_peephole_window `3` `2` dup1_swap2_swap1_window_results
QED

Theorem dup1_swap1_pop_protected_window[local]:
  asm_static_wf (pre ++ [AsmOp "DUP1"; AsmOp "SWAP1"; AsmOp "POP"] ++ rest) ==>
  asm_own_protected_window pre [AsmOp "DUP1"; AsmOp "SWAP1"; AsmOp "POP"] [] rest
Proof
  strip_tac >>
  prove_peephole_window `3` `0` dup1_swap1_pop_window_results
QED

Theorem swap1_pop_pop_protected_window[local]:
  asm_static_wf (pre ++ [AsmOp "SWAP1"; AsmOp "POP"; AsmOp "POP"] ++ rest) ==>
  asm_own_protected_window pre [AsmOp "SWAP1"; AsmOp "POP"; AsmOp "POP"] [AsmOp "POP"; AsmOp "POP"] rest
Proof
  strip_tac >>
  prove_peephole_window `3` `2` swap1_pop_pop_window_results
QED

Theorem swap_pair_protected_window[local]:
  isPREFIX "SWAP" name /\
  asm_static_wf (pre ++ [AsmOp name; AsmOp name] ++ rest) ==>
  asm_own_protected_window pre [AsmOp name; AsmOp name] [] rest
Proof
  strip_tac >>
  `name <> "JUMP" /\ name <> "JUMPI" /\ ~asm_own_protected_mark (AsmOp name)` by
    (simp[asm_own_protected_mark_def] >> rpt strip_tac >> gvs[]) >>
  prove_peephole_window `2` `0` swap_pair_window_results
QED

Theorem swap1_commutative_protected_window[local]:
  asm_commutative_op (AsmOp name) /\
  asm_static_wf (pre ++ [AsmOp "SWAP1"; AsmOp name] ++ rest) ==>
  asm_own_protected_window pre [AsmOp "SWAP1"; AsmOp name] [AsmOp name] rest
Proof
  strip_tac >>
  `~asm_own_protected_mark (AsmOp name)` by
    (spose_not_then assume_tac >>
     qpat_x_assum `asm_commutative_op _` mp_tac >>
     gvs[asm_own_protected_mark_def] >> EVAL_TAC) >>
  prove_peephole_window `2` `1` swap1_commutative_window_results
QED

Theorem dup1_swap1_protected_window[local]:
  asm_static_wf (pre ++ [AsmOp "DUP1"; AsmOp "SWAP1"] ++ rest) ==>
  asm_own_protected_window pre [AsmOp "DUP1"; AsmOp "SWAP1"] [AsmOp "DUP1"] rest
Proof
  strip_tac >>
  prove_peephole_window `2` `1` dup1_swap1_window_results
QED

Theorem stack_peephole_opts_own_protected_if_splice:
  !Rel.
    (!p. Rel p p) /\
    (!p q r. Rel p q /\ Rel q r ==> Rel p r) /\
    (!pre pat repl post. asm_own_protected_window pre pat repl post ==>
      Rel (pre ++ pat ++ post) (pre ++ repl ++ post)) ==>
    !p q c. asm_static_wf p /\ stack_peephole_opts p = SOME (q,c) ==> Rel p q
Proof
  gen_tac >> strip_tac >>
  mp_tac (BETA_RULE (Q.SPEC `\p q. asm_static_wf p ==> asm_static_wf q /\ Rel p q`
    peephole_walk_relation)) >>
  (impl_tac >-
    (rpt conj_tac
     >- simp[]
     >- metis_tac[]
     >- suspend "dup_swap2_swap1"
     >- suspend "dup_swap_pop"
     >- suspend "swap_pop_pop"
     >- suspend "swap_pair"
     >- suspend "swap_comm"
     >- suspend "dup_swap")) >>
  disch_then (fn th => rpt gen_tac >> strip_tac >>
    mp_tac (Q.SPECL [`p`, `[]`, `q`, `c`] th)) >> simp[]
QED

fun lift_peephole_window pat repl window =
  strip_tac >>
  `asm_own_protected_window pre ^pat ^repl rest` by
    (match_mp_tac window >> pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (mp_tac (Q.INST [`pre` |-> `pre`, `pat` |-> `^pat`,
        `repl` |-> `^repl`, `post` |-> `rest`] asm_splice_static_wf_src) >>
      qpat_assum `asm_own_protected_window _ _ _ _`
        (map_every assume_tac o CONJUNCTS o
         SIMP_RULE bool_ss [asm_own_protected_window_def, LET_THM]) >>
      simp[] >> pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  qpat_assum `!pre pat repl post. _ ==> Rel _ _`
    (qspecl_then [`pre`, `^pat`, `^repl`, `rest`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (ACCEPT_TAC o PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]);

Resume stack_peephole_opts_own_protected_if_splice[dup_swap2_swap1]:
  rpt gen_tac >> lift_peephole_window ``[AsmOp "DUP1"; AsmOp "SWAP2"; AsmOp "SWAP1"]`` ``[AsmOp "SWAP1"; AsmOp "DUP2"]``
    dup1_swap2_swap1_protected_window
QED

Resume stack_peephole_opts_own_protected_if_splice[dup_swap_pop]:
  rpt gen_tac >> lift_peephole_window ``[AsmOp "DUP1"; AsmOp "SWAP1"; AsmOp "POP"]`` ``[]:asm_inst list``
    dup1_swap1_pop_protected_window
QED

Resume stack_peephole_opts_own_protected_if_splice[swap_pop_pop]:
  rpt gen_tac >> lift_peephole_window ``[AsmOp "SWAP1"; AsmOp "POP"; AsmOp "POP"]`` ``[AsmOp "POP"; AsmOp "POP"]``
    swap1_pop_pop_protected_window
QED

Resume stack_peephole_opts_own_protected_if_splice[swap_pair]:
  rpt gen_tac >> strip_tac >>
  lift_peephole_window ``[AsmOp name; AsmOp name]`` ``[]:asm_inst list``
    swap_pair_protected_window
QED

Resume stack_peephole_opts_own_protected_if_splice[swap_comm]:
  rpt gen_tac >> strip_tac >>
  Q.SUBGOAL_THEN `?name. y = AsmOp name` (qx_choose_then `name` SUBST_ALL_TAC)
  >- (Cases_on `y` >> gvs[asm_commutative_op_def]) >>
  lift_peephole_window ``[AsmOp "SWAP1"; AsmOp name]`` ``[AsmOp name]``
    swap1_commutative_protected_window
QED

Resume stack_peephole_opts_own_protected_if_splice[dup_swap]:
  rpt gen_tac >> lift_peephole_window ``[AsmOp "DUP1"; AsmOp "SWAP1"]`` ``[AsmOp "DUP1"]``
    dup1_swap1_protected_window
QED

Finalise stack_peephole_opts_own_protected_if_splice
