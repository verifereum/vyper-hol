Theory asmOptOwnReadTrace
Ancestors
  asmOwnReadTraceHandoff asmOwnReadTrace asmOwnProtectedRename asmOwnProtectedWindow
  asmOwnMarkedChunks asmOwnDecodeReadRename asmOwnDecodeReadValue
  asmFinalizerPrefixRename asmOptMergeJumpdests
  asmOwnProtectedSpliceSite asmOwnProtectedSplice asmOwnProtectedPeephole
  asmOwnProtectedControl asmOwnProtectedDelete asmOptNonemptyCompose
  asmSplice asmSpliceWithinOwn asmSymSemWithin
  asmSymSem asmSem asmSpliceOwn asmSymPc asmWf asmOptimizer asmIR list

Triviality own_decode_read_marked:
  !read_size. asm_own_protected_mark (own_decode_read_opcode read_size)
Proof
  Cases >> simp[own_decode_read_opcode_def, asm_own_protected_mark_def]
QED

Triviality rename_site_own_read_trace:
  p = pre ++ AsmLabel x :: next :: third :: more /\ asm_static_wf p /\
  (next = AsmLabel y /\ y <> x \/ next = AsmPushLabel y /\ third = AsmOp "JUMP") /\
  q = MAP (rename_push_label x y) p ==>
  !Exit Cond env own h start.
    (!p q.
      (!r. Exit p r ==> sym_terminal r \/ ?a. r = SymOK a) /\
      (!r r'. sym_terminal r /\ sym_result_rel r r' /\ Exit p r ==> Exit q r') /\
      (!a. Exit p (SymOK a) ==>
           a.sym_base.as_pc < LENGTH p /\ asm_own_protected_mark (EL a.sym_base.as_pc p)) /\
      (!a b. b = sym_with_pc b.sym_base.as_pc a /\ Exit p (SymOK a) /\
             b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = EL a.sym_base.as_pc p ==>
             Exit q (SymOK b)) /\
      (!x y a b. rn_rel x y a b /\ Exit p (SymOK a) /\
                 b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = EL a.sym_base.as_pc p ==>
                 Exit q (SymOK b)) /\
      (!a b. a.sym_base.as_requests = b.sym_base.as_requests /\ Cond a ==> Cond b)) /\
    asm_own_read_trace Exit Cond p env own h (sym_init start) ==>
    asm_own_read_trace Exit Cond q env own h (sym_init start)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.SPECL [`p`, `q`, `env`, `own`, `rn_rel x y`,
                   `Exit`, `Cond`, `asm_own_protected_mark`]
           asm_own_read_trace_if_handoffs) >>
  (impl_tac >- suspend "handoffs") >>
  disch_then (qspecl_then [`h`, `sym_init start`, `sym_init start`] mp_tac) >>
  simp[rn_rel_def, sym_init_def, ml_rel_def, mem_blocks_ok_def]
QED

Resume rename_site_own_read_trace[handoffs]:
  conj_tac
  >- (match_mp_tac (Q.SPECL [`p`, `q`, `env`, `own`, `rn_rel x y`,
                            `asm_own_protected_mark`] asm_own_marked_prefix_if_chunks) >>
      match_mp_tac asm_own_protected_rename_chunks >> simp[]) >>
  conj_tac >- simp[rn_rel_def] >>
  conj_tac >- (rpt gen_tac >> strip_tac >> irule own_decode_read_result_rename >>
               metis_tac[]) >>
  conj_tac >- ACCEPT_TAC own_decode_read_marked >>
  qpat_assum `!p q. _` (qspecl_then [`p`, `q`] (map_every assume_tac o CONJUNCTS)) >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
    qpat_assum `!x y a b. rn_rel _ _ _ _ /\ _ ==> _`
      (qspecl_then [`x`, `y`] ACCEPT_TAC)]
QED

Finalise rename_site_own_read_trace[local]

Theorem merge_jumpdests_own_read_trace_wf:
  !p. asm_static_wf p ==>
    asm_static_wf (FST (merge_jumpdests p)) /\
    !Exit Cond env own h start.
      (!p q.
        (!r. Exit p r ==> sym_terminal r \/ ?a. r = SymOK a) /\
        (!r r'. sym_terminal r /\ sym_result_rel r r' /\ Exit p r ==> Exit q r') /\
        (!a. Exit p (SymOK a) ==>
             a.sym_base.as_pc < LENGTH p /\ asm_own_protected_mark (EL a.sym_base.as_pc p)) /\
        (!a b. b = sym_with_pc b.sym_base.as_pc a /\ Exit p (SymOK a) /\
               b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = EL a.sym_base.as_pc p ==>
               Exit q (SymOK b)) /\
        (!x y a b. rn_rel x y a b /\ Exit p (SymOK a) /\
                   b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = EL a.sym_base.as_pc p ==>
                   Exit q (SymOK b)) /\
        (!a b. a.sym_base.as_requests = b.sym_base.as_requests /\ Cond a ==> Cond b)) /\
      asm_own_read_trace Exit Cond p env own h (sym_init start) ==>
      asm_own_read_trace Exit Cond (FST (merge_jumpdests p)) env own h (sym_init start)
Proof
  mp_tac (Q.SPEC `\p q. !Exit Cond env own h start.
    (!p q.
      (!r. Exit p r ==> sym_terminal r \/ ?a. r = SymOK a) /\
      (!r r'. sym_terminal r /\ sym_result_rel r r' /\ Exit p r ==> Exit q r') /\
      (!a. Exit p (SymOK a) ==>
           a.sym_base.as_pc < LENGTH p /\ asm_own_protected_mark (EL a.sym_base.as_pc p)) /\
      (!a b. b = sym_with_pc b.sym_base.as_pc a /\ Exit p (SymOK a) /\
             b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = EL a.sym_base.as_pc p ==>
             Exit q (SymOK b)) /\
      (!x y a b. rn_rel x y a b /\ Exit p (SymOK a) /\
                 b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = EL a.sym_base.as_pc p ==>
                 Exit q (SymOK b)) /\
      (!a b. a.sym_base.as_requests = b.sym_base.as_requests /\ Cond a ==> Cond b)) /\
    asm_own_read_trace Exit Cond p env own h (sym_init start) ==>
    asm_own_read_trace Exit Cond q env own h (sym_init start)`
    merge_jumpdests_prefix_transport_wf_for) >>
  BETA_TAC >> impl_tac >- (
    conj_tac >- simp[] >>
    reverse conj_tac >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      first_x_assum irule >> conj_tac >- metis_tac[] >> first_x_assum irule >> metis_tac[]) >>
    rpt gen_tac >> disch_tac >>
    match_mp_tac rename_site_own_read_trace >> simp[]) >>
  simp[]
QED

val read_trace_program_rel = ``\p q.
  asm_static_wf p ==> asm_static_wf q /\
  !Exit Cond env own h start.
    start.as_pc = 0 /\
    (!p q.
      (!r. Exit p r ==> sym_terminal r \/ ?a. r = SymOK a) /\
      (!r r'. sym_terminal r /\ sym_result_rel r r' /\ Exit p r ==> Exit q r') /\
      (!a. Exit p (SymOK a) ==>
           a.sym_base.as_pc < LENGTH p /\ asm_own_protected_mark (EL a.sym_base.as_pc p)) /\
      (!a b. b = sym_with_pc b.sym_base.as_pc a /\ Exit p (SymOK a) /\
             b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = EL a.sym_base.as_pc p ==>
             Exit q (SymOK b)) /\
      (!x y a b. rn_rel x y a b /\ Exit p (SymOK a) /\
                 b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = EL a.sym_base.as_pc p ==>
                 Exit q (SymOK b)) /\
      (!a b. a.sym_base.as_requests = b.sym_base.as_requests /\ Cond a ==> Cond b)) /\
    asm_own_read_trace Exit Cond p env own h (sym_init start) ==>
    asm_own_read_trace Exit Cond q env own h (sym_init start)``;

Triviality read_trace_splice_site:
  !pre pat repl post. asm_own_protected_window pre pat repl post ==>
    ^read_trace_program_rel (pre ++ pat ++ post) (pre ++ repl ++ post)
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >> strip_tac >>
  conj_tac >- (gvs[asm_own_protected_window_def] >>
               drule_all asm_splice_static_wf_src >> simp[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.SPECL [`pre ++ pat ++ post : asm_inst list`,
                   `pre ++ repl ++ post : asm_inst list`, `env`, `own`,
                   `asm_own_protected_splice_rel pre pat (repl:asm_inst list) post`,
                   `Exit`, `Cond`, `asm_own_protected_mark`]
           asm_own_read_trace_if_handoffs) >>
  (impl_tac >- suspend "handoffs") >>
  disch_then (qspecl_then [`h`, `sym_init start`, `sym_init start`] mp_tac) >>
  simp[asm_own_protected_splice_init]
QED

Resume read_trace_splice_site[handoffs]:
  conj_tac
  >- (match_mp_tac (Q.SPECL [`pre ++ pat ++ post : asm_inst list`,
                             `pre ++ repl ++ post : asm_inst list`, `env`, `own`,
                             `asm_own_protected_splice_rel pre pat (repl:asm_inst list) post`,
                             `asm_own_protected_mark`] asm_own_marked_prefix_if_chunks) >>
      rpt strip_tac >> irule asm_own_protected_splice_chunks >> simp[]) >>
  conj_tac >- simp[asm_own_protected_splice_rel_def, sym_with_pc_def] >>
  conj_tac >- (rpt strip_tac >>
      `!w. asm_own_protected_splice_rel pre pat (repl:asm_inst list) post
         (own_decode_read_result off read_size w a) (own_decode_read_result off read_size w b)` by
        (irule asm_own_protected_splice_read >> simp[own_decode_read_opcode_cases]) >>
      gvs[asm_own_protected_splice_rel_def, sym_with_pc_def]) >>
  conj_tac >- ACCEPT_TAC own_decode_read_marked >>
  qpat_assum `!p q. _` (qspecl_then [`pre ++ pat ++ post : asm_inst list`,
    `pre ++ repl ++ post : asm_inst list`] (map_every assume_tac o CONJUNCTS)) >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
    rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
    `b = sym_with_pc b.sym_base.as_pc a` by
      (fs[asm_own_protected_splice_rel_def] >>
       qpat_assum `b = sym_with_pc _ a` (PURE_ONCE_REWRITE_TAC o single) >>
       simp[sym_with_pc_def]) >>
    qpat_assum `!a b. b = sym_with_pc _ a /\ _ ==> _`
      (qspecl_then [`a`, `b`] match_mp_tac) >>
    rpt conj_tac >> first_assum ACCEPT_TAC]
QED

Finalise read_trace_splice_site[local]

Triviality read_trace_splice_callbacks:
  (!p. ^read_trace_program_rel p p) /\
  (!p q r. ^read_trace_program_rel p q /\ ^read_trace_program_rel q r ==>
           ^read_trace_program_rel p r) /\
  (!pre pat repl post. asm_own_protected_window pre pat repl post ==>
    ^read_trace_program_rel (pre ++ pat ++ post) (pre ++ repl ++ post))
Proof
  conj_tac >- simp[] >>
  conj_tac
  >- (BETA_TAC >> rpt gen_tac >> strip_tac >> strip_tac >> conj_tac
      >- metis_tac[] >>
      rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      `asm_static_wf q` by metis_tac[] >>
      first_assum (fn th =>
        match_mp_tac (Q.SPECL [`Exit`, `Cond`, `env`, `own`, `h`, `start`]
          (CONJUNCT2 (MATCH_MP th (ASSUME ``asm_static_wf q``))))) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      first_assum (fn th =>
        match_mp_tac (Q.SPECL [`Exit`, `Cond`, `env`, `own`, `h`, `start`]
          (CONJUNCT2 (MATCH_MP th (ASSUME ``asm_static_wf p``))))) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  ACCEPT_TAC read_trace_splice_site
QED

fun read_trace_pass th =
  gen_tac >> Cases_on `asm_static_wf p`
  >- (match_mp_tac (MATCH_MP th read_trace_splice_callbacks) >> simp[]) >>
  simp[];

Triviality asm_opt_read_trace_program_rel:
  !rp p q. asm_opt_finalizer rp p = SOME q ==> ^read_trace_program_rel p q
Proof
  match_mp_tac (Q.SPEC `^read_trace_program_rel` asm_opt_finalizer_relation) >>
  conj_tac >- ACCEPT_TAC (CONJUNCT1 read_trace_splice_callbacks) >>
  conj_tac >- ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 read_trace_splice_callbacks)) >>
  conj_tac >- read_trace_pass prune_unreachable_own_protected_if_splice >>
  conj_tac >- read_trace_pass merge_iszero_own_protected_if_splice >>
  conj_tac
  >- (BETA_TAC >> gen_tac >> strip_tac >>
      drule merge_jumpdests_own_read_trace_wf >>
      disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      first_assum (qspecl_then [`Exit`, `Cond`, `env`, `own`, `h`, `start`] match_mp_tac) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- read_trace_pass prune_inefficient_jumps_own_protected_if_splice >>
  conj_tac >- read_trace_pass optimize_inefficient_jumps_own_protected_if_splice >>
  conj_tac >- read_trace_pass prune_unused_jumpdests_own_protected_if_splice >>
  rpt gen_tac >> strip_tac >>
  Cases_on `asm_static_wf p`
  >- (irule (MATCH_MP (Q.SPEC `^read_trace_program_rel` stack_peephole_opts_own_protected_if_splice)
        read_trace_splice_callbacks) >> simp[] >> qexists_tac `c` >> simp[]) >>
  simp[]
QED

Theorem asm_opt_finalizer_own_read_trace:
  asm_opt_finalizer rp p = SOME q /\ asm_static_wf p /\ start.as_pc = 0 /\
  (!p q.
    (!r. Exit p r ==> sym_terminal r \/ ?a. r = SymOK a) /\
    (!r r'. sym_terminal r /\ sym_result_rel r r' /\ Exit p r ==> Exit q r') /\
    (!a. Exit p (SymOK a) ==>
         a.sym_base.as_pc < LENGTH p /\ asm_own_protected_mark (EL a.sym_base.as_pc p)) /\
    (!a b. b = sym_with_pc b.sym_base.as_pc a /\ Exit p (SymOK a) /\
           b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = EL a.sym_base.as_pc p ==>
           Exit q (SymOK b)) /\
    (!x y a b. rn_rel x y a b /\ Exit p (SymOK a) /\
               b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = EL a.sym_base.as_pc p ==>
               Exit q (SymOK b)) /\
    (!a b. a.sym_base.as_requests = b.sym_base.as_requests /\ Cond a ==> Cond b)) /\
  asm_own_read_trace Exit Cond p env own h (sym_init start) ==>
  asm_own_read_trace Exit Cond q env own h (sym_init start)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule asm_opt_read_trace_program_rel >>
  disch_then (mp_tac o BETA_RULE) >> (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`Exit`, `Cond`, `env`, `own`, `h`, `start`] match_mp_tac o CONJUNCT2) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
