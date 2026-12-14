(* Protected read/exit traces survive merge-jumpdests label renaming. *)
Theory asmOwnProtectedMergeJumpdests
Ancestors
  asmOwnProtectedRename asmOwnMarkedChunks asmOwnProtectedHandoff
  asmOwnDecodeReadRename asmFinalizerPrefixRename asmOptMergeJumpdests
  asmSymSem asmSem asmWf asmOptimizer asmIR list

Theorem rename_site_own_protected_trace[local]:
  p = pre ++ AsmLabel x :: next :: third :: more /\ asm_static_wf p /\
  (next = AsmLabel y /\ y <> x \/ next = AsmPushLabel y /\ third = AsmOp "JUMP") /\
  q = MAP (rename_push_label x y) p ==>
  !env own rq h start.
    asm_own_protected_trace p env own rq h (sym_init start) ==>
    asm_own_protected_trace q env own rq h (sym_init start)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> rpt strip_tac >>
  irule asm_own_protected_trace_if_handoffs >> qexists `rn_rel x y` >>
  qexistsl_tac [`p`, `sym_init start`] >>
  conj_tac
  >- (match_mp_tac (BETA_RULE (Q.INST
        [`Mark` |-> `\i. i = AsmOp "MLOAD" \/ i = AsmOp "MCOPY" \/ i = AsmOp "SHA3"`]
        (SPEC_ALL asm_own_marked_prefix_if_chunks))) >>
      match_mp_tac asm_own_protected_rename_chunks >> simp[]) >>
  conj_tac >- (rpt strip_tac >> irule own_decode_read_result_rename >> simp[] >>
               goal_assum ACCEPT_TAC) >>
  conj_tac >- simp[rn_rel_def] >>
  simp[rn_rel_def, sym_init_def, ml_rel_def, mem_blocks_ok_def]
QED

Theorem merge_jumpdests_own_protected_trace_wf:
  !p. asm_static_wf p ==>
    asm_static_wf (FST (merge_jumpdests p)) /\
    !env own rq h start.
      asm_own_protected_trace p env own rq h (sym_init start) ==>
      asm_own_protected_trace (FST (merge_jumpdests p)) env own rq h (sym_init start)
Proof
  mp_tac (Q.SPEC `\p q. !env own rq h start.
    asm_own_protected_trace p env own rq h (sym_init start) ==>
    asm_own_protected_trace q env own rq h (sym_init start)`
    merge_jumpdests_prefix_transport_wf_for) >>
  BETA_TAC >> impl_tac >- (
    conj_tac >- simp[] >>
    reverse conj_tac >- metis_tac[] >>
    rpt gen_tac >> disch_tac >>
    match_mp_tac rename_site_own_protected_trace >> fs[]) >>
  simp[]
QED

Theorem merge_jumpdests_own_protected_trace:
  !p. asm_static_wf p ==>
    !env own rq h start.
      asm_own_protected_trace p env own rq h (sym_init start) ==>
      asm_own_protected_trace (FST (merge_jumpdests p)) env own rq h (sym_init start)
Proof
  metis_tac[merge_jumpdests_own_protected_trace_wf]
QED
