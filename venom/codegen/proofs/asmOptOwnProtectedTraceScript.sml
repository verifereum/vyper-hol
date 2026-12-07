(* Compose site-checked protected trace transport across the finalizer. *)
Theory asmOptOwnProtectedTrace
Ancestors
  asmOwnProtectedSplice asmOwnMarkedChunks asmOwnProtectedHandoff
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

Theorem protected_window_target_wf[local]:
  asm_own_protected_window pre pat repl post ==>
  asm_static_wf (pre ++ repl ++ post)
Proof
  simp[asm_own_protected_window_def] >> strip_tac >>
  `!l. MEM l (asm_label_refs (pre ++ repl ++ post)) ==>
       MEM l (asm_label_refs (pre ++ pat ++ post))` by
    (fs[asm_splice_ok_def, asm_label_refs_def] >> metis_tac[]) >>
  `!l. MEM (AsmLabel l) pat ==> ~MEM l (asm_label_refs (pre ++ repl ++ post))`
    by metis_tac[] >>
  drule_all asm_splice_static_wf >> simp[]
QED

Theorem protected_splice_site[local]:
  !pre pat repl post. asm_own_protected_window pre pat repl post ==>
    protected_program_rel (pre ++ pat ++ post) (pre ++ repl ++ post)
Proof
  rpt gen_tac >> strip_tac >> simp[protected_program_rel_def] >> strip_tac >>
  conj_tac >- (drule protected_window_target_wf >> simp[]) >>
  rpt gen_tac >> strip_tac >> irule asm_own_protected_trace_if_handoffs >>
  qexists `asm_own_protected_splice_rel pre pat repl post` >>
  qexistsl_tac [`pre ++ pat ++ post`, `sym_init start`] >>
  conj_tac
  >- (match_mp_tac (BETA_RULE (Q.INST
        [`Mark` |-> `\i. i = AsmOp "MLOAD" \/ i = AsmOp "MCOPY" \/ i = AsmOp "SHA3"`]
        (SPEC_ALL asm_own_marked_prefix_if_chunks))) >>
      rpt strip_tac >> irule asm_own_protected_splice_chunks >> simp[]) >>
  conj_tac >- (rpt strip_tac >> gvs[asm_own_protected_splice_rel_def, sym_with_pc_def]) >>
  conj_tac >- (rpt strip_tac >>
      `!w. asm_own_protected_splice_rel pre pat repl post
         (own_decode_read_result off read_size w a) (own_decode_read_result off read_size w b)` by
        (irule asm_own_protected_splice_read >> simp[own_decode_read_opcode_cases]) >>
      gvs[asm_own_protected_splice_rel_def, sym_with_pc_def]) >>
  simp[asm_own_protected_splice_rel_def, sym_with_pc_def, splice_pc_def,
       sym_init_def, sym_state_labels_in_def, MEM_MAP] >>
  Cases_on `pre` >> simp[]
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
  gen_tac >> simp[protected_program_rel_def] >> strip_tac >> conj_tac
  >- (mp_tac (Q.SPEC `p` merge_jumpdests_refines_own) >> simp[asm_refines_own_def]) >>
  metis_tac[merge_jumpdests_own_protected_trace]
QED

fun protected_pass th =
  gen_tac >> Cases_on `asm_static_wf p`
  >- (match_mp_tac (MATCH_MP th protected_splice_callbacks) >> simp[]) >>
  simp[protected_program_rel_def];

Theorem optimize_round_protected_program_rel[local]:
  !p q c. optimize_round p = SOME (q,c) ==> protected_program_rel p q
Proof
  match_mp_tac (Q.SPEC `protected_program_rel` optimize_round_relation) >>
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

Theorem optimize_rounds_protected_program_rel[local]:
  !n p q. optimize_assembly_rounds n p = SOME q ==> protected_program_rel p q
Proof
  match_mp_tac (Q.SPEC `protected_program_rel` optimize_rounds_relation) >>
  conj_tac >- ACCEPT_TAC protected_program_rel_trans >>
  ACCEPT_TAC optimize_round_protected_program_rel
QED

Theorem asm_opt_finalizer_own_protected_trace:
  asm_opt_finalizer rp p = SOME q /\ asm_static_wf p /\ start.as_pc = 0 /\
  asm_own_protected_trace p env own rq h (sym_init start) ==>
  asm_own_protected_trace q env own rq h (sym_init start)
Proof
  strip_tac >> `protected_program_rel p q` by
    (Cases_on `rp.rpol_final_assembly = FAP_Optimize` >>
     gvs[asm_opt_finalizer_def, optimize_assembly_def]
     >- (drule optimize_rounds_protected_program_rel >> simp[]) >>
     simp[protected_program_rel_def]) >>
  fs[protected_program_rel_def]
QED

Triviality sym_steps_own_within_protected_cut:
  !n ss.
    ((?out. sym_steps_own p env own n ss = SymRevert out) \/
     (?at. sym_steps_own p env own n ss = SymOK at /\
          at.sym_base.as_pc < LENGTH p /\
          (EL at.sym_base.as_pc p = AsmOp "MLOAD" \/
         EL at.sym_base.as_pc p = AsmOp "MCOPY" \/
         EL at.sym_base.as_pc p = AsmOp "SHA3"))) ==>
    sym_run_within_for (sym_step_own p env own) (\i stk. T)
      (\i. i = AsmOp "MLOAD" \/ i = AsmOp "MCOPY" \/ i = AsmOp "SHA3") p (SUC n) ss
Proof
  Induct >- simp[sym_steps_own_def, sym_run_within_for_def] >>
  gen_tac >> simp[Once sym_run_within_for_def, sym_steps_own_def] >>
  Cases_on `ss.sym_base.as_pc < LENGTH p` >> simp[] >>
  Cases_on `sym_step_own p env own (EL ss.sym_base.as_pc p) ss` >>
  simp[] >> metis_tac[]
QED

Theorem asm_opt_protected_cut_within:
  asm_opt_finalizer rp p = SOME q /\ asm_static_wf p ==>
  ?c. !h env own rq start.
    asm_own_protected_trace p env own rq h (sym_init start) ==>
    ?k. sym_run_within_for (sym_step_own p env own) (\i stk. T)
          (\i. i = AsmOp "MLOAD" \/ i = AsmOp "MCOPY" \/ i = AsmOp "SHA3") p k (sym_init start) /\
        sym_run_within_for (sym_step_own q env own) (\i stk. T)
          (\i. i = AsmOp "MLOAD" \/ i = AsmOp "MCOPY" \/ i = AsmOp "SHA3") q (c * k) (sym_init start)
Proof
  strip_tac >> drule asm_opt_finalizer_within_own >> BETA_TAC >> simp[] >>
  strip_tac >> qexists_tac `c` >> rpt gen_tac >> strip_tac >>
  `sym_within_ok (\i stk. T) (\i. i = AsmOp "MLOAD" \/ i = AsmOp "MCOPY" \/ i = AsmOp "SHA3")` by
    (simp[asm_plain_inst_def, sym_within_ok_def] >> metis_tac[]) >>
  `?j. (?out. sym_steps_own p env own j (sym_init start) = SymRevert out) \/
       (?at. sym_steps_own p env own j (sym_init start) = SymOK at /\
             at.sym_base.as_pc < LENGTH p /\
             (EL at.sym_base.as_pc p = AsmOp "MLOAD" \/
         EL at.sym_base.as_pc p = AsmOp "MCOPY" \/
         EL at.sym_base.as_pc p = AsmOp "SHA3"))` by
    (Cases_on `h` >> fs[asm_own_protected_trace_def, asm_own_protected_exit_def] >> metis_tac[own_decode_read_opcode_cases]) >>
  `sym_run_within_for (sym_step_own p env own) (\i stk. T)
      (\i. i = AsmOp "MLOAD" \/ i = AsmOp "MCOPY" \/ i = AsmOp "SHA3") p (SUC j) (sym_init start)` by
    (irule sym_steps_own_within_protected_cut >> metis_tac[]) >>
  qexists_tac `SUC j` >> metis_tac[]
QED
