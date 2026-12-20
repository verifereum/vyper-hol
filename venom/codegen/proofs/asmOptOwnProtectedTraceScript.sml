(* Compose site-checked protected trace transport across the finalizer. *)
Theory asmOptOwnProtectedTrace
Ancestors
  asmOwnProtectedSpliceSite asmOwnProtectedSplice asmOwnMarkedChunks asmOwnProtectedHandoff
  asmOwnProtectedPeephole asmOwnProtectedControl asmOwnProtectedDelete
  asmOwnProtectedMergeJumpdests asmOptOwnMergeJumpdests asmOptNonemptyCompose
  asmOwnProtectedTrace asmOwnDecodeReadValue asmOwnProtectedWindow asmSymOwnCode asmSymSem
  asmSymPc asmSplice asmOptimizer asmOptFinalizerWithinOwn asmSpliceWithinOwn
  asmSymSemWithin asmSpliceOwn asmIR list arithmetic

Definition protected_program_rel_def[local]:
  protected_program_rel p q <=>
    asm_static_wf p ==> asm_static_wf q /\
    !env own rq h start.
      start.as_pc = 0 /\ asm_own_protected_trace p env own rq h (sym_init start) ==>
      asm_own_protected_trace q env own rq h (sym_init start)
End

Theorem protected_program_rel_trans[local]:
  !p q r. protected_program_rel p q /\ protected_program_rel q r ==>
          protected_program_rel p r
Proof
  simp[protected_program_rel_def] >> metis_tac[]
QED

Theorem protected_splice_site[local]:
  !pre pat repl post. asm_own_protected_window pre pat repl post ==>
    protected_program_rel (pre ++ pat ++ post) (pre ++ repl ++ post)
Proof
  rpt gen_tac >> strip_tac >> simp[protected_program_rel_def] >> strip_tac >>
  conj_tac >- (gvs[asm_own_protected_window_def] >> drule_all asm_splice_static_wf_src >> simp[]) >>
  rpt gen_tac >> strip_tac >> irule asm_own_protected_trace_if_handoffs >>
  qexists `asm_own_protected_splice_rel pre pat (repl:asm_inst list) post` >>
  qexistsl_tac [`pre ++ pat ++ post`, `sym_init start`] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      mp_tac (Q.SPECL [`pre ++ pat ++ post : asm_inst list`,
                       `pre ++ repl ++ post : asm_inst list`, `env`, `own`,
                       `asm_own_protected_splice_rel pre pat (repl:asm_inst list) post`,
                       `asm_own_protected_mark`] asm_own_marked_prefix_if_chunks) >>
      (impl_tac >- (map_every qx_gen_tac [`src`, `dst`] >> strip_tac >>
        mp_tac (Q.SPECL [`pre`, `pat`, `repl`, `post`, `env`, `own`, `src`, `dst`]
          asm_own_protected_splice_chunks) >>
        asm_rewrite_tac [])) >>
      disch_then (qspecl_then [`n`, `u`, `v`] mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      conj_tac
      >- (gen_tac >> disch_tac >> first_x_assum irule >>
          fs[asm_own_protected_mark_def]) >>
      first_assum ACCEPT_TAC) >>
  conj_tac >- (rpt strip_tac >>
      `!w. asm_own_protected_splice_rel pre pat repl post
         (own_decode_read_result off read_size w a) (own_decode_read_result off read_size w b)` by
        (irule asm_own_protected_splice_read >> simp[own_decode_read_opcode_cases]) >>
      gvs[asm_own_protected_splice_rel_def, sym_with_pc_def]) >>
  conj_tac >- simp[asm_own_protected_splice_rel_def, sym_with_pc_def] >>
  conj_tac >- (irule asm_own_protected_splice_init >> first_assum ACCEPT_TAC) >>
  first_assum ACCEPT_TAC
QED

Theorem protected_splice_callbacks[local]:
  (!p. protected_program_rel p p) /\
  (!p q r. protected_program_rel p q /\ protected_program_rel q r ==>
           protected_program_rel p r) /\
  (!pre pat repl post. asm_own_protected_window pre pat repl post ==>
    protected_program_rel (pre ++ pat ++ post) (pre ++ repl ++ post))
Proof
  conj_tac >- simp[protected_program_rel_def] >>
  conj_tac >- ACCEPT_TAC protected_program_rel_trans >>
  ACCEPT_TAC protected_splice_site
QED

Theorem merge_jumpdests_protected_program_rel[local]:
  !p. protected_program_rel p (FST (merge_jumpdests p))
Proof
  simp[protected_program_rel_def] >>
  metis_tac[merge_jumpdests_own_protected_trace_wf]
QED

fun protected_pass th =
  gen_tac >> Cases_on `asm_static_wf p`
  >- (match_mp_tac (MATCH_MP th protected_splice_callbacks) >> simp[]) >>
  simp[protected_program_rel_def];

Theorem asm_opt_finalizer_protected_program_rel[local]:
  !rp p q. asm_opt_finalizer rp p = SOME q ==> protected_program_rel p q
Proof
  match_mp_tac (Q.SPEC `protected_program_rel` asm_opt_finalizer_relation) >>
  conj_tac >- simp[protected_program_rel_def] >>
  conj_tac >- ACCEPT_TAC protected_program_rel_trans >>
  conj_tac >- protected_pass prune_unreachable_own_protected_if_splice >>
  conj_tac >- protected_pass merge_iszero_own_protected_if_splice >>
  conj_tac >- ACCEPT_TAC merge_jumpdests_protected_program_rel >>
  conj_tac >- protected_pass prune_inefficient_jumps_own_protected_if_splice >>
  conj_tac >- protected_pass optimize_inefficient_jumps_own_protected_if_splice >>
  conj_tac >- protected_pass prune_unused_jumpdests_own_protected_if_splice >>
  rpt gen_tac >> strip_tac >> Cases_on `asm_static_wf p`
  >- (irule (MATCH_MP
        (Q.SPEC `protected_program_rel` stack_peephole_opts_own_protected_if_splice)
        protected_splice_callbacks) >> simp[] >> qexists_tac `c` >> simp[]) >>
  simp[protected_program_rel_def]
QED

Theorem asm_opt_finalizer_own_protected_trace:
  asm_opt_finalizer rp p = SOME q /\ asm_static_wf p /\ start.as_pc = 0 /\
  asm_own_protected_trace p env own rq h (sym_init start) ==>
  asm_own_protected_trace q env own rq h (sym_init start)
Proof
  strip_tac >> drule asm_opt_finalizer_protected_program_rel >>
  simp[protected_program_rel_def]
QED
