Theory asmOptOwnReadTrace
Ancestors
  asmOwnReadTraceHandoff asmOwnReadTrace asmOwnProtectedRename asmOwnProtectedWindow
  asmOwnMarkedChunks asmOwnDecodeReadRename asmOwnDecodeReadValue
  asmFinalizerPrefixRename asmOptMergeJumpdests
  asmSymSem asmSem asmSpliceOwn asmSymPc asmWf asmOptimizer asmIR list

val closed_all = ``
  !p q.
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
    (!a b. a.sym_base.as_requests = b.sym_base.as_requests /\ Cond a ==> Cond b)``;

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
    ^closed_all /\ asm_own_read_trace Exit Cond p env own h (sym_init start) ==>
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

Finalise rename_site_own_read_trace

Theorem merge_jumpdests_own_read_trace_wf:
  !p. asm_static_wf p ==>
    asm_static_wf (FST (merge_jumpdests p)) /\
    !Exit Cond env own h start.
      ^closed_all /\
      asm_own_read_trace Exit Cond p env own h (sym_init start) ==>
      asm_own_read_trace Exit Cond (FST (merge_jumpdests p)) env own h (sym_init start)
Proof
  mp_tac (Q.SPEC `\p q. !Exit Cond env own h start.
    ^closed_all /\ asm_own_read_trace Exit Cond p env own h (sym_init start) ==>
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
