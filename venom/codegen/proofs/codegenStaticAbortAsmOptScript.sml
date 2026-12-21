(* Concrete optimized entry progress after a source abort. The pending
   static-abort window permits arbitrary memory and spill contents. ASSERT
   can choose either its revert sink or its continuation; ASSERT_UNREACHABLE
   can choose its INVALID arm or continuation. Neither case needs a symbolic
   terminal run inside that window. *)
Theory codegenStaticAbortAsmOpt
Ancestors
  staticAbortMixedSeed staticAbortMixedObserve asmOptProtectedAbort asmOwnProtectedTrace
  staticAbortOptPruneUnreachable staticAbortOptMergeIszero
  staticAbortOptMergeJumpdests staticAbortOptPruneJumps
  staticAbortOptConditionalJumps staticAbortOptUnusedLabels staticAbortOptStack
  asmOptNonemptyCompose asmSymOwnCode asmSymOwnStep asmDataEnv asmSymSem
  codegenLabelDisciplined asmOptFinalizerOwn asmRelocDataEnv codegenAsmStaticWf
  fnPlanPlaceRevertPostamble
  codegenEntrySim codegenSymRel contextStaticAbortRel asmOptimizer asmSem symbolResolve

val _ = Parse.hide "cp";

(* Compare the workers' lexical presentations without unfolding semantics. *)
val outer_lets = REPEATC (REWR_CONV LET_THM THENC BETA_CONV);
val certificate_nf =
  REDEPTH_CONV (FIRST_CONV [REWR_CONV LET_THM, BETA_CONV]) THENC
  PURE_REWRITE_CONV [pred_setTheory.DIFF_EMPTY, GSYM CONJ_ASSOC];

fun split_protected_seed th =
  case List.rev (CONJUNCTS th) of
    seed :: common => map_every assume_tac (List.rev common) >> DISJ_CASES_TAC seed
  | [] => NO_TAC;

Theorem codegen_entry_asm_sim_abort_asm_opt:
  !fuel rpolicy unit cp prog prog' Inv vs s a vs'.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    asm_opt_finalizer rpolicy prog = SOME prog' /\
    unit_shape_ok unit /\
    codegen_context_obligations_abort Inv unit.cu_context cp /\
    codegen_reachability_package Inv unit.cu_context vs /\
    (!fn inst l.
      MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
      inst.inst_opcode <> PHI /\ MEM (Label l) (compute_operands inst) ==>
      IS_SOME (FLOOKUP (SND (compute_label_offsets prog)) l)) /\
    label_flow_ok unit.cu_context /\
    code_end_offset_ok
      (\ctx fn inst s. Inv ctx fn inst s /\ ~in_static_abort_prefix fn s)
      unit.cu_context /\ sym_unit_static_ok unit /\
    vs.vs_code = assemble prog ++ vs.vs_data_section /\
    s.as_code = assemble prog ++ vs.vs_data_section /\
    codegen_asm_entry_rel cp prog vs s /\
    run_context fuel unit.cu_context vs = Abort a vs' ==>
    ?n ast.
      (asm_steps (SND (compute_label_offsets prog'))
         (build_offset_to_pc prog') prog' n
         (s with as_code := assemble prog' ++ vs.vs_data_section) =
           AsmRevert ast \/
       asm_steps (SND (compute_label_offsets prog'))
         (build_offset_to_pc prog') prog' n
         (s with as_code := assemble prog' ++ vs.vs_data_section) =
           AsmFault ast) /\
      ast.as_requests <<= vs'.vs_requests
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`fuel`, `rpolicy`, `unit`, `cp`, `prog`, `Inv`, `vs`, `s`, `a`, `vs'`]
    (mp_tac o CONV_RULE (RAND_CONV
      (SIMP_CONV (bool_ss ++ boolSimps.UNWIND_ss) [] THENC
       certificate_nf THENC SIMP_CONV bool_ss []))) codegen_entry_abort_mixed_seed >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then split_protected_seed
  >- (qabbrev_tac `start = s with as_code := assemble prog' ++ vs.vs_data_section` >>
      `asm_static_wf prog' /\ FILTER is_data_inst prog' = FILTER is_data_inst prog` by
        (drule asm_opt_finalizer_refines_own >> simp[asm_refines_own_def]) >>
      `asm_data_env prog' start.as_code = asm_data_env prog (assemble prog ++ vs.vs_data_section)` by
        (simp[Abbr `start`] >> sym_tac >> irule asm_data_env_agree >> simp[]) >>
      `sym_init start = sym_init s` by simp[Abbr `start`, sym_init_def] >>
      `asm_own_protected_trace prog (asm_data_env prog' start.as_code) start.as_code
        vs'.vs_requests 1 (sym_init start)` by
        (qpat_assum `asm_data_env prog' start.as_code = _` (pure_once_rewrite_tac o single) >>
         qpat_assum `sym_init start = _` (pure_once_rewrite_tac o single) >>
         first_assum (qspec_then `start.as_code` ACCEPT_TAC)) >>
      `start.as_pc = 0` by simp[Abbr `start`] >>
      drule_all (SIMP_RULE bool_ss [] (Q.INST
        [`env` |-> `asm_data_env prog' start.as_code`, `start` |-> `start`, `q` |-> `prog'`]
        asm_opt_finalizer_protected_abort)) >>
      simp[Abbr `start`] >> strip_tac >> qexistsl [`n`, `out`] >>
      simp[rich_listTheory.IS_PREFIX_REFL]) >>
  qspecl_then [`prog`, `s`, `vs.vs_data_section`, `vs'.vs_requests`, `prog'`]
    (mp_tac o CONV_RULE (outer_lets THENC
       SIMP_CONV (bool_ss ++ boolSimps.UNWIND_ss) [])) mixed_certificate_exception >>
  (impl_tac >- (
    CONV_TAC (UNBETA_CONV ``prog':asm_inst list``) >>
    qmatch_abbrev_tac `M_R prog'` >>
    `!p q ch. M_R p /\ optimize_round p = SOME (q,ch) ==> M_R q` by
      (match_mp_tac (Q.INST [`P` |-> `M_R:asm_inst list -> bool`]
         optimize_round_preserves_predicate) >>
       qpat_x_assum `Abbrev (M_R = _)` (rewrite_tac o single o
         REWRITE_RULE [markerTheory.Abbrev_def]) >>
       CONV_TAC (certificate_nf THENC SIMP_CONV bool_ss []) >>
       conj_tac >- MATCH_ACCEPT_TAC (CONV_RULE
         (SIMP_CONV (bool_ss ++ boolSimps.UNWIND_ss) [] THENC
          certificate_nf THENC SIMP_CONV bool_ss []) prune_unreachable_abort_certificate) >>
       conj_tac >- MATCH_ACCEPT_TAC (CONV_RULE
         (SIMP_CONV (bool_ss ++ boolSimps.UNWIND_ss) [] THENC
          certificate_nf THENC SIMP_CONV bool_ss []) merge_iszero_abort_certificate) >>
       conj_tac >- MATCH_ACCEPT_TAC (CONV_RULE
         (SIMP_CONV (bool_ss ++ boolSimps.UNWIND_ss) [] THENC
          certificate_nf THENC SIMP_CONV bool_ss []) merge_jumpdests_abort_certificate) >>
       conj_tac >- MATCH_ACCEPT_TAC (CONV_RULE
         (SIMP_CONV (bool_ss ++ boolSimps.UNWIND_ss) [] THENC
          certificate_nf THENC SIMP_CONV bool_ss []) prune_inefficient_jumps_abort_certificate) >>
       conj_tac >- MATCH_ACCEPT_TAC (CONV_RULE
         (SIMP_CONV (bool_ss ++ boolSimps.UNWIND_ss) [] THENC
          certificate_nf THENC SIMP_CONV bool_ss []) optimize_inefficient_jumps_abort_certificate) >>
       conj_tac >- MATCH_ACCEPT_TAC (CONV_RULE
         (SIMP_CONV (bool_ss ++ boolSimps.UNWIND_ss) [] THENC
          certificate_nf THENC SIMP_CONV bool_ss []) prune_unused_jumpdests_abort_certificate) >>
       MATCH_ACCEPT_TAC (CONV_RULE
         (SIMP_CONV (bool_ss ++ boolSimps.UNWIND_ss) [] THENC
          certificate_nf THENC SIMP_CONV bool_ss []) stack_peephole_abort_certificate)) >>
    drule asm_opt_finalizer_preserves_predicate >>
    disch_then (qspecl_then [`rpolicy`, `prog`, `prog'`] mp_tac) >>
    (impl_tac >- (
      reverse conj_tac >- first_assum ACCEPT_TAC >>
      qpat_x_assum `Abbrev (M_R = _)` (rewrite_tac o single o
        REWRITE_RULE [markerTheory.Abbrev_def]) >>
      CONV_TAC (certificate_nf THENC SIMP_CONV bool_ss []) >>
      rpt conj_tac >> first_assum ACCEPT_TAC)) >>
    disch_then ACCEPT_TAC)) >>
  disch_then ACCEPT_TAC
QED


val own_certificate_nf =
  certificate_nf THENC SIMP_CONV bool_ss [sym_steps_mode_def, COND_CLAUSES];

val normalize_own_certificate_goal =
  qpat_assum `s.as_code = assemble installed ++ vs.vs_data_section` (fn code =>
    CONV_TAC (own_certificate_nf THENC PURE_REWRITE_CONV [code]));

fun match_own_certificate th =
  qpat_assum `s.as_code = assemble installed ++ vs.vs_data_section` (fn code =>
    MATCH_ACCEPT_TAC (CONV_RULE
      (SIMP_CONV (bool_ss ++ boolSimps.UNWIND_ss) [] THENC
       own_certificate_nf THENC PURE_REWRITE_CONV [code])
      (Q.SPECL [`installed`, `s`, `vs.vs_data_section`, `vs'.vs_requests`]
        (Q.INST [`allow_own` |-> `T`] th))));

fun accept_own_certificate th =
  normalize_own_certificate_goal >> match_own_certificate th;

Theorem codegen_entry_asm_sim_abort_asm_opt_own:
  !fuel rpolicy unit cp prog prog' Inv vs s a vs'.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    asm_opt_finalizer rpolicy prog = SOME prog' /\
    unit_shape_ok unit /\
    codegen_context_obligations_abort Inv unit.cu_context cp /\
    codegen_reachability_package Inv unit.cu_context vs /\
    (!fn inst l.
      MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
      inst.inst_opcode <> PHI /\ MEM (Label l) (compute_operands inst) ==>
      IS_SOME (FLOOKUP (SND (compute_label_offsets prog)) l)) /\
    label_flow_own_ok unit.cu_context /\
    code_end_offset_ok
      (\ctx fn inst s. Inv ctx fn inst s /\ ~in_static_abort_prefix fn s)
      unit.cu_context /\ sym_unit_static_ok unit /\
    vs.vs_code = assemble prog' ++ vs.vs_data_section /\
    s.as_code = assemble prog' ++ vs.vs_data_section /\
    codegen_asm_entry_rel_reloc (lo_reloc prog prog') cp prog vs s /\
    run_context fuel unit.cu_context vs = Abort a vs' ==>
    ?n ast.
      (asm_steps (SND (compute_label_offsets prog'))
         (build_offset_to_pc prog') prog' n s =
           AsmRevert ast \/
       asm_steps (SND (compute_label_offsets prog'))
         (build_offset_to_pc prog') prog' n s =
           AsmFault ast) /\
      ast.as_requests <<= vs'.vs_requests
Proof
  rpt gen_tac >> strip_tac >>
  `codegen_ready unit.cu_context` by fs[codegen_context_obligations_abort_def] >>
  `asm_static_wf prog` by metis_tac[codegen_asm_static_wf] >>
  `asm_refines_own prog prog'` by metis_tac[asm_opt_finalizer_refines_own] >>
  `asm_static_wf prog'` by fs[asm_refines_own_def] >>
  `FILTER is_data_inst prog = FILTER is_data_inst prog'` by fs[asm_refines_own_def] >>
  `code_labels_agree prog (lo_reloc prog prog')` by simp[lo_reloc_code_labels_agree] >>
  `FDOM (SND (compute_label_offsets prog)) SUBSET FDOM (lo_reloc prog prog')` by
    metis_tac[lo_reloc_domain_contains] >>
  `(!l. MEM (AsmDataHeader l) prog ==> l IN FDOM (asm_data_env prog' vs.vs_code)) /\
   asm_data_env_lo_ok (lo_reloc prog prog') prog (asm_data_env prog' vs.vs_code) vs.vs_code` by
    metis_tac[lo_reloc_data_env] >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `installed = prog'` >>
  `s.as_code = assemble installed ++ vs.vs_data_section /\
   vs.vs_code = assemble installed ++ vs.vs_data_section` by simp[Abbr `installed`] >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  qspecl_then [`fuel`, `rpolicy`, `unit`, `cp`, `prog`,
                `lo_reloc prog installed`, `asm_data_env installed vs.vs_code`,
                `Inv`, `vs`, `s`, `a`, `vs'`]
    (mp_tac o CONV_RULE (RAND_CONV
      (SIMP_CONV (bool_ss ++ boolSimps.UNWIND_ss) [] THENC
       certificate_nf THENC SIMP_CONV bool_ss []))) codegen_entry_abort_mixed_seed_own >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then split_protected_seed
  >- (`asm_own_protected_trace prog (asm_data_env installed s.as_code) s.as_code
        vs'.vs_requests 1 (sym_init s)` by
        (qpat_assum `s.as_code = vs.vs_code` (pure_once_rewrite_tac o single) >>
         first_assum ACCEPT_TAC) >>
      drule_all (SIMP_RULE bool_ss [] (Q.INST
        [`env` |-> `asm_data_env installed s.as_code`, `start` |-> `s`, `q` |-> `installed`]
        asm_opt_finalizer_protected_abort)) >>
      strip_tac >> qexistsl [`n`, `out`] >> simp[rich_listTheory.IS_PREFIX_REFL]) >>
  (* Keep the installed program fixed when abstracting the current program. *)
  qspecl_then [`installed`, `s`, `vs.vs_data_section`, `vs'.vs_requests`, `prog'`]
    (fn th => qpat_assum `Abbrev (installed = _)` (fn eq =>
      mp_tac (MP (CONV_RULE (outer_lets THENC
                  SIMP_CONV (simpLib.remove_ssfrags ["CONG"] bool_ss)
                    [IMP_CLAUSES, COND_CLAUSES, sym_steps_mode_def]) th)
                (PURE_REWRITE_RULE [markerTheory.Abbrev_def] eq))))
    (Q.INST [`allow_own` |-> `T`] mixed_certificate_exception_mode) >>
  (impl_tac >- (
    CONV_TAC (UNBETA_CONV ``prog':asm_inst list``) >>
    qmatch_abbrev_tac `M_R prog'` >>
    `!p q ch. M_R p /\ optimize_round p = SOME (q,ch) ==> M_R q` by
      (match_mp_tac (Q.INST [`P` |-> `M_R:asm_inst list -> bool`]
         optimize_round_preserves_predicate) >>
       qpat_x_assum `Abbrev (M_R = _)` (rewrite_tac o single o
         REWRITE_RULE [markerTheory.Abbrev_def]) >>
       conj_tac >- (normalize_own_certificate_goal >>
                   match_own_certificate prune_unreachable_abort_certificate_mode) >>
       conj_tac >- (normalize_own_certificate_goal >> match_own_certificate merge_iszero_abort_certificate_mode) >>
       conj_tac >- accept_own_certificate merge_jumpdests_abort_certificate_mode >>
       conj_tac >- (normalize_own_certificate_goal >>
                   match_own_certificate prune_inefficient_jumps_abort_certificate_mode) >>
       conj_tac >- (normalize_own_certificate_goal >>
                   match_own_certificate optimize_inefficient_jumps_abort_certificate_mode) >>
       conj_tac >- accept_own_certificate prune_unused_jumpdests_abort_certificate_mode >>
       normalize_own_certificate_goal >>
       qpat_assum `s.as_code = assemble installed ++ vs.vs_data_section` (fn code =>
         qspecl_then [`installed`, `s`, `vs.vs_data_section`, `vs'.vs_requests`]
           (ACCEPT_TAC o CONV_RULE (HO_REWR_CONV UNWIND_FORALL_THM2 THENC
             own_certificate_nf THENC PURE_REWRITE_CONV [code, GSYM CONJ_ASSOC]))
           (Q.INST [`allow_own` |-> `T`] stack_peephole_abort_certificate_mode))) >>
    drule asm_opt_finalizer_preserves_predicate >>
    disch_then (qspecl_then [`rpolicy`, `prog`, `prog'`] mp_tac) >>
    (impl_tac >- (
      reverse conj_tac >- fs[Abbr `installed`] >>
      qpat_x_assum `Abbrev (M_R = _)` (rewrite_tac o single o
        REWRITE_RULE [markerTheory.Abbrev_def]) >>
      CONV_TAC own_certificate_nf >>
      qunabbrev_tac `installed` >>
      qpat_assum `vs.vs_code = assemble prog' ++ vs.vs_data_section` (fn bytes =>
        qpat_assum `s.as_code = assemble prog' ++ vs.vs_data_section` (fn code =>
          qpat_assum `(?n out. _) \/ _`
            (assume_tac o PURE_REWRITE_RULE [bytes, code]) >>
          pure_rewrite_tac [bytes, code])) >>
      rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC))) >>
    disch_then ACCEPT_TAC)) >>
  qunabbrev_tac `installed` >> simp[lo_reloc_refl]
QED
