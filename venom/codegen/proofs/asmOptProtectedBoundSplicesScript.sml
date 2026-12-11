Theory asmOptProtectedBoundSplices
Ancestors
  asmOwnProtectedBoundSplice asmOwnProtectedDelete asmSpliceWithinOwn asmSpliceOwn
  asmOptWithinInefficient asmOptWithinIszero asmOptWithinPeephole asmOptOwnMergeIszero
  asmOptOwnPeephole asmOptPruneUnreachable asmOptPeephole asmSymSemWithin asmSymOwnCode
  asmFinalizerPrefixPruneJumps asmFinalizerPrefixUnused asmFinalizerPrefixUnreachable
  asmFinalizerPrefixIszero asmFinalizerPrefixInefficient asmFinalizerPrefixPeephole
  asmOwnProtectedBoundTransport asmSplice asmWf asmOptimizer symbolResolve list arithmetic

fun gas_walk walker = mp_tac (BETA_RULE (Q.SPEC `gas_protected_program_rel` walker));

val gas_walk_refl = MATCH_ACCEPT_TAC (GEN_ALL (BETA_RULE gas_protected_program_refl));
val gas_walk_trans = MATCH_ACCEPT_TAC (GEN_ALL (BETA_RULE gas_protected_program_trans));

Triviality jump_delete_counted:
  asm_static_wf (pre ++ [AsmPushLabel x; AsmOp "JUMP"] ++ AsmLabel x :: rest) ==>
  own_counted_window pre [AsmPushLabel x; AsmOp "JUMP"] [] (AsmLabel x :: rest)
Proof
  disch_tac >> match_mp_tac own_counted_window_plain >> rpt gen_tac >> strip_tac >>
  qexistsl_tac [`2`,`0`] >> simp[] >> conj_tac
  >- (mp_tac (Q.INST [`u` |-> `u`, `env` |-> `env`, `own` |-> `own`]
       jump_delete_window_results) >> simp[]) >>
  mp_tac (Q.INST [`chunk` |-> `[AsmPushLabel x; AsmOp "JUMP"]`,
    `post` |-> `AsmLabel x :: rest`, `ss` |-> `u`] plain_chunk_prefix_last_jump) >>
  simp[asm_plain_inst_def, is_data_inst_def]
QED

Theorem prune_inefficient_jumps_gas_protected:
  gas_protected_program_rel p (FST (prune_inefficient_jumps p))
Proof
  BETA_TAC >> strip_tac >> gas_walk prune_jumps_prefix_walk >>
  (impl_tac >- (conj_tac >- gas_walk_refl >> conj_tac >- gas_walk_trans >> suspend "sites")) >>
  disch_then (qspecl_then [`p`,`[]`] mp_tac) >> simp[]
QED

Resume prune_inefficient_jumps_gas_protected[sites]:
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`pat` |-> `[AsmPushLabel x; AsmOp "JUMP"]`,
    `repl` |-> `[]`, `post` |-> `AsmLabel x :: rest`] gas_protected_splice_site) >>
  simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def, asm_inst_size_def,
       jump_delete_counted]
QED

Finalise prune_inefficient_jumps_gas_protected

Theorem prune_unused_jumpdests_gas_protected:
  gas_protected_program_rel p (FST (prune_unused_jumpdests p))
Proof
  BETA_TAC >> strip_tac >> gas_walk prune_unused_prefix_walk >>
  (impl_tac >- (conj_tac >- gas_walk_refl >> conj_tac >- gas_walk_trans >> suspend "sites")) >>
  disch_then (qspecl_then [`p`,`[]`,`asm_label_refs p`] mp_tac) >>
  simp[prune_unused_jumpdests_def]
QED

Resume prune_unused_jumpdests_gas_protected[sites]:
  rpt gen_tac >> strip_tac >>
  `own_counted_window pre [AsmLabel l] [] post` by
    (mp_tac (Q.INST [`pat` |-> `[AsmLabel l]`, `repl` |-> `[]`]
       own_counted_window_straight) >>
     (impl_tac >- (simp[asm_plain_inst_def, is_data_inst_def] >>
       rpt gen_tac >> strip_tac >>
       mp_tac (Q.INST [`u` |-> `ss`, `env` |-> `env`, `own` |-> `own`]
         unused_label_window_results) >> simp[])) >>
     disch_then ACCEPT_TAC) >>
  mp_tac (Q.INST [`pat` |-> `[AsmLabel l]`, `repl` |-> `[]`] gas_protected_splice_site) >>
  (`asm_splice_ok [AsmLabel l] []` by
    simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def]) >> simp[]
QED

Finalise prune_unused_jumpdests_gas_protected

Theorem prune_unreachable_gas_protected:
  gas_protected_program_rel p (FST (prune_unreachable_code p))
Proof
  BETA_TAC >> strip_tac >> gas_walk prune_unreachable_prefix_walk >>
  (impl_tac >- (conj_tac >- gas_walk_refl >> conj_tac >- gas_walk_trans >> suspend "sites")) >>
  disch_then (qspecl_then [`p`,`F`,`[]`] mp_tac) >>
  simp[prune_unreachable_code_def]
QED

Resume prune_unreachable_gas_protected[sites]:
  rpt gen_tac >> strip_tac >>
  `asm_splice_ok [t;x] [t]` by metis_tac[terminal_prefix_splice_ok] >>
  `own_counted_window pre [t;x] [t] post` by
    (mp_tac (Q.INST [`d` |-> `1`, `pat` |-> `[t;x]`, `x` |-> `t`]
      own_counted_window_keep_first) >>
     (impl_tac >- (simp[] >> conj_tac
       >- fs[asm_terminal_op_def] >>
       rpt gen_tac >> strip_tac >>
       mp_tac (Q.INST [`u` |-> `u`, `env` |-> `env`, `own` |-> `own`]
         terminal_delete_window_results) >> simp[])) >> disch_then ACCEPT_TAC) >>
  mp_tac (Q.INST [`pat` |-> `[t;x]`, `repl` |-> `[t]`] gas_protected_splice_site) >>
  (impl_tac >- (simp[] >> gvs[asm_terminal_op_def] >>
    rpt strip_tac >> gvs[asm_reachable_marker_def])) >>
  disch_then ACCEPT_TAC
QED

Finalise prune_unreachable_gas_protected

Theorem optimize_inefficient_jumps_gas_protected:
  gas_protected_program_rel p (FST (optimize_inefficient_jumps p))
Proof
  BETA_TAC >> strip_tac >> gas_walk inefficient_jumps_prefix_walk >>
  (impl_tac >- (conj_tac >- gas_walk_refl >> conj_tac >- gas_walk_trans >> suspend "sites")) >>
  disch_then (qspec_then `p` mp_tac) >> simp[]
QED

Resume optimize_inefficient_jumps_gas_protected[sites]:
  rpt gen_tac >> strip_tac >>
  `own_counted_window pre [AsmPushLabel x; AsmOp "JUMPI"; AsmPushLabel y; AsmOp "JUMP"]
    [AsmOp "ISZERO"; AsmPushLabel y; AsmOp "JUMPI"] (AsmLabel x :: rest)` by
    (mp_tac (Q.INST [`pat` |-> `[AsmPushLabel x; AsmOp "JUMPI"; AsmPushLabel y; AsmOp "JUMP"]`,
       `repl` |-> `[AsmOp "ISZERO"; AsmPushLabel y; AsmOp "JUMPI"]`,
       `post` |-> `AsmLabel x :: rest`]
       own_counted_window_plain) >>
     (impl_tac >- first_assum (ACCEPT_TAC o MATCH_MP inefficient_own_plain_certificate)) >>
     disch_then ACCEPT_TAC) >>
  mp_tac (Q.INST [`pat` |-> `[AsmPushLabel x; AsmOp "JUMPI"; AsmPushLabel y; AsmOp "JUMP"]`,
    `repl` |-> `[AsmOp "ISZERO"; AsmPushLabel y; AsmOp "JUMPI"]`,
    `post` |-> `AsmLabel x :: rest`] gas_protected_splice_site) >>
  (impl_tac >- (conj_tac
    >- (simp[asm_splice_ok_def, asm_label_refs_def, is_data_inst_def,
              asm_inst_size_def] >> rw[] >> EVAL_TAC) >>
    conj_tac >- simp[] >>
    disch_tac >> first_assum ACCEPT_TAC)) >>
  disch_then ACCEPT_TAC
QED

Finalise optimize_inefficient_jumps_gas_protected

Theorem merge_iszero_gas_protected:
  gas_protected_program_rel p (FST (merge_iszero p))
Proof
  BETA_TAC >> strip_tac >> gas_walk merge_iszero_prefix_transport_for >>
  (impl_tac >- (conj_tac >- gas_walk_refl >> conj_tac >- gas_walk_trans >> suspend "sites")) >>
  disch_then (qspec_then `p` mp_tac) >> simp[]
QED

Resume merge_iszero_gas_protected[sites]:
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      mp_tac (Q.INST [`pat` |-> `[x; AsmOp "ISZERO"; AsmOp "ISZERO"]`,
        `repl` |-> `[x]`, `post` |-> `rest`] gas_protected_splice_site) >>
      (impl_tac >- (conj_tac
        >- (fs[asm_returns_zero_or_one_def] >>
            simp[asm_splice_ok_def, asm_label_refs_def, is_data_inst_def, asm_inst_size_def]) >>
        conj_tac >- fs[asm_returns_zero_or_one_def] >>
        disch_tac >>
        mp_tac (Q.INST [`d` |-> `3`, `pat` |-> `[x; AsmOp "ISZERO"; AsmOp "ISZERO"]`,
          `post` |-> `rest`] own_counted_window_keep_first) >>
        (impl_tac >- (simp[] >> conj_tac
          >- (gen_tac >> `i < 3 <=> i = 0 \/ i = 1 \/ i = 2` by decide_tac >>
              simp[] >> disch_then strip_assume_tac >> fs[asm_returns_zero_or_one_def]) >>
          rpt gen_tac >> strip_tac >>
          mp_tac (Q.INST [`pfx` |-> `pre`, `ss` |-> `u`, `env` |-> `env`, `own` |-> `own`]
            iszero_pair_window_results) >> simp[])) >>
        disch_then ACCEPT_TAC)) >> disch_then ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`pat` |-> `[AsmOp "ISZERO"; AsmOp "ISZERO"]`, `repl` |-> `[]`,
    `post` |-> `AsmPushLabel l :: AsmOp "JUMPI" :: rest`] gas_protected_splice_site) >>
  (impl_tac >- (conj_tac
    >- simp[asm_splice_ok_def, asm_label_refs_def, is_data_inst_def, asm_inst_size_def] >>
    conj_tac >- simp[] >> disch_tac >>
    mp_tac (Q.INST [`pat` |-> `[AsmOp "ISZERO"; AsmOp "ISZERO"]`, `repl` |-> `[]`,
      `post` |-> `AsmPushLabel l :: AsmOp "JUMPI" :: rest`] own_counted_window_plain) >>
    (impl_tac >- ACCEPT_TAC (Q.INST [`post` |-> `rest`] iszero_jumpi_own_plain_certificate)) >>
    disch_then ACCEPT_TAC)) >> simp[]
QED

Finalise merge_iszero_gas_protected

fun peephole_counted pat repl results =
  mp_tac (Q.INST [`pat` |-> pat, `repl` |-> repl, `post` |-> `rest`]
    gas_protected_splice_site) >>
  (impl_tac >-
    (rpt conj_tac
     >- simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def,
             asm_inst_size_def, dup2_opcode, DISJ_IMP_THM, FORALL_AND_THM]
     >- simp[] >>
     disch_tac >>
     mp_tac (Q.INST [`pat` |-> pat, `repl` |-> repl, `post` |-> `rest`]
       own_counted_window_straight) >>
     (impl_tac >-
       (simp[asm_plain_inst_def, is_data_inst_def,
             swap_prefix_straight, commutative_straight] >>
        rpt gen_tac >> strip_tac >>
        mp_tac (Q.INST [`pfx` |-> `pre`, `sfx` |-> `rest`] results) >> simp[])) >>
     disch_then ACCEPT_TAC)) >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >> disch_then ACCEPT_TAC;

Theorem stack_peephole_gas_protected:
  stack_peephole_opts p = SOME (q,c) ==> gas_protected_program_rel p q
Proof
  gas_walk peephole_walk_relation >>
  (impl_tac >- (conj_tac >- gas_walk_refl >> conj_tac >- gas_walk_trans >> suspend "sites")) >>
  disch_then (qspecl_then [`p`, `[]`, `q`, `c`] mp_tac) >> simp[]
QED

Resume stack_peephole_gas_protected[sites]:
  conj_tac
  >- (rpt gen_tac >> peephole_counted `[AsmOp "DUP1"; AsmOp "SWAP2"; AsmOp "SWAP1"]`
        `[AsmOp "SWAP1"; AsmOp "DUP2"]` dup1_swap2_swap1_window_results) >>
  conj_tac
  >- (rpt gen_tac >> peephole_counted `[AsmOp "DUP1"; AsmOp "SWAP1"; AsmOp "POP"]`
        `[]` dup1_swap1_pop_window_results) >>
  conj_tac
  >- (rpt gen_tac >> peephole_counted `[AsmOp "SWAP1"; AsmOp "POP"; AsmOp "POP"]`
        `[AsmOp "POP"; AsmOp "POP"]` swap1_pop_pop_window_results) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> peephole_counted `[AsmOp name; AsmOp name]` `[]`
        swap_pair_window_results) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `?name. y = AsmOp name` by (Cases_on `y` >> gvs[asm_commutative_op_def]) >>
      gvs[] >> peephole_counted `[AsmOp "SWAP1"; AsmOp name]` `[AsmOp name]`
        swap1_commutative_window_results) >>
  rpt gen_tac >> peephole_counted `[AsmOp "DUP1"; AsmOp "SWAP1"]` `[AsmOp "DUP1"]`
    dup1_swap1_window_results
QED

Finalise stack_peephole_gas_protected
