Theory requestCutSelectedPlacement
Ancestors
  e2eRequestCutDefs frameJointRevert jointRequestCut frameJointTrace frameJointTransition
  o1ContractCfgNormJointCursors o1PassContract unitMemInv contextPlanLayoutProps
  decodeStopReach decodeAbortDefs staticAbortDefs contextCodegenRel frameRawProjection
  ctxLookupAgree venomExecSemantics venomState venomInst venomWf list words

val selected_index_forwarding =
  `?bb a r. joint_revert_suffix fn9 bb a r
       (EL (LENGTH (evs9:origin_event option list)) (q0::qs))` by
    (qpat_assum `EL (LENGTH (evs9:origin_event option list)) (q0::qs) = _`
       (fn eq => PURE_REWRITE_TAC [eq, joint_revert_suffix_def]) >>
     qpat_assum `in_revert_forward fn9 s9`
       (mp_tac o REWRITE_RULE [in_revert_forward_def, revert_forward_at_def]) >>
     disch_then (qx_choose_then `bb` (CONJUNCTS_THEN2 assume_tac
       (qx_choose_then `ends` (DISJ_CASES_THEN assume_tac))))
     >- (qexistsl_tac [`bb`, `s9.vs_inst_idx`, `ends`] >>
         qpat_assum `revert_forward_pair bb s9.vs_inst_idx ends`
           (assume_tac o CONJUNCT1 o REWRITE_RULE [revert_forward_pair_def]) >>
         asm_rewrite_tac[] >> decide_tac)
     >- (qexistsl_tac [`bb`, `ends`, `s9.vs_inst_idx`] >>
         qpat_assum `revert_forward_pair bb ends s9.vs_inst_idx`
           (assume_tac o CONJUNCT1 o REWRITE_RULE [revert_forward_pair_def]) >>
         asm_rewrite_tac[] >> decide_tac)) >>
  disj1_tac >>
  qexistsl_tac [`bb`, `a`, `r`] >>
  conj_tac
  >- (qpat_assum `EL (LENGTH (evs9:origin_event option list)) (q0::qs) = _`
        (fn eq => qpat_assum `joint_revert_suffix fn9 bb a r _`
          (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))) >>
  qpat_assum `EL j (q0::qs) = _` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
  mp_tac (Q.INST [`es` |-> `evs`, `q` |-> `qlast`, `fn` |-> `fn9`, `i` |-> `a`]
    (Q.SPECL [`j`, `LENGTH (evs9:origin_event option list)`] joint_trace_revert_suffix)) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE decide_tac)) >>
  disch_then ACCEPT_TAC;

(* Compare a point on the request-bounded trace to the selected stop. *)
Theorem selected_index_placement:
  o1_ctx_shape C /\ generate_context_plan C = SOME cpl /\
  max_live_eom C = SOME eom /\ vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp /\
  cfg_norm_joint_cursors C8 C (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) /\
  joint_trace vs0 C q90 evs9 qs9
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) /\
  ((inst9 = inst8 /\ inst8.inst_opcode <> INVOKE /\
     ?post. step_inst 0 C inst9 s9 = Halt post \/
            ?a. step_inst 0 C inst9 s9 = Abort a post) \/
    (inst9.inst_opcode <> INVOKE /\ ~is_terminator inst9.inst_opcode /\
     (~source_memory_reads_disjoint cpl inst9 s9 \/
      ~context_source_memory_writes_disjoint cpl inst9 s9)) \/
    (?dst x sz src off. inst9.inst_opcode = CODECOPY /\
      inst9.inst_operands = [dst; Var x; sz] /\ code_end_var fn9 x /\
      eval_operand (Var x) s9 = SOME src /\ FLOOKUP asm_lo "code_end" = SOME off /\
      ~(w2n (src - n2w off) < dimword (:256) DIV 2))) /\
  joint_trace vs0 C q0 evs qs qlast /\ j <= LENGTH evs /\
  EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
  request_cut k s /\ ~in_static_abort_prefix fn s /\
  (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
     i < j /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
     lowered_mem_ok eom (w2n s1.vs_initial_fmp) C fn1 inst1 s1) /\
  (!dst x sz src off.
     inst9.inst_opcode = CODECOPY /\ inst9.inst_operands = [dst; Var x; sz] /\
     code_end_var fn9 x /\ eval_operand (Var x) s9 = SOME src /\
     FLOOKUP asm_lo "code_end" = SOME off ==>
     in_static_abort_prefix fn9 s9 \/ w2n (src - n2w off) < dimword (:256) DIV 2) /\
  run_call es0 = SOME (result,final) /\ ~frame_resource_starved es0 result final ==>
  j <= LENGTH evs9 \/
  (LENGTH evs9 < j /\
   ?bb a r.
     joint_revert_suffix fn9 bb a r (EL (LENGTH evs9) (q0::qs)) /\
     joint_revert_suffix fn9 bb a r (EL j (q0::qs))) \/
  (LENGTH evs9 < j /\
   ?bb. lookup_block s9.vs_current_bb fn9.fn_blocks = SOME bb /\
     decode_read_at fn9 inst9 s9 /\ fn = fn9 /\
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     (decode_read_at fn inst s \/ pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `j <= LENGTH evs9` >- simp[] >>
  `LENGTH evs9 < j /\ LENGTH evs9 <= LENGTH evs` by decide_tac >>
  `EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  qpat_assum `joint_trace vs0 C q90 evs9 qs9 _`
    (assume_tac o MATCH_MP joint_trace_endpoint) >>
  mp_tac (Q.SPECL
    [`LENGTH (evs9:origin_event option list)`, `q90`, `evs9`, `qs9`,
     `JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9`,
     `q0`, `evs`, `qs`, `qlast`] cut_joint_trace_execution_agrees) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE decide_tac)) >>
  Cases_on `EL (LENGTH evs9) (q0::qs)` >> simp[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (map_every (SUBST_ALL_TAC o SYM) o CONJUNCTS)) >>
  rename1 `EL (LENGTH evs9) (q0::qs) =
    JointConfig stkL PGL GL tnL fn9 inst9 s9 omsL omL hsL histL` >>
  `joint_config_reachable vs0 C
     (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9)` by
    (qpat_assum `joint_trace vs0 C q90 evs9 qs9 _`
       (ACCEPT_TAC o MATCH_MP joint_trace_reachable)) >>
  drule_all_then (map_every assume_tac o CONJUNCTS) joint_reachable_forwarding_control >>
  `lowered_mem_ok eom (w2n s9.vs_initial_fmp) C fn9 inst9 s9` by
    (qpat_assum `!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1. _`
       (qspecl_then [`LENGTH evs9`, `stkL`, `PGL`, `GL`, `tnL`, `fn9`,
         `inst9`, `s9`, `omsL`, `omL`, `hsL`, `histL`] mp_tac) >> simp[]) >>
  qpat_x_assum `(inst9 = inst8 /\ inst8.inst_opcode <> INVOKE /\ _) \/ _`
    (DISJ_CASES_THEN2 (map_every assume_tac o CONJUNCTS)
      (DISJ_CASES_THEN2 (map_every assume_tac o CONJUNCTS) assume_tac))
  >- (`inst9.inst_opcode <> INVOKE` by fs[] >>
      mp_tac (Q.INST [`n` |-> `LENGTH (evs9:origin_event option list)`, `ctx` |-> `C`, `es` |-> `evs`, `q` |-> `qlast`]
        joint_trace_edge_at) >>
      qpat_assum `EL (LENGTH (evs9:origin_event option list)) (q0::qs) = _`
        (fn eq => PURE_REWRITE_TAC [eq]) >>
      impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE decide_tac)) >>
      disch_then (CONJUNCTS_THEN2 (K all_tac) (assume_tac o CONJUNCT1)) >>
      qpat_x_assum `?post. step_inst 0 C inst9 s9 = Halt post \/ _` strip_assume_tac >>
      qpat_x_assum `joint_transition _ _ _ _` mp_tac >>
      asm_simp_tac (srw_ss()) [Once joint_transition_cases, step_inst_non_invoke] >>
      strip_tac >>
      gvs[step_inst_non_invoke])
  >- (Cases_on `in_revert_forward fn9 s9` >- selected_index_forwarding >>
      Cases_on `decode_read_at fn9 inst9 s9`
      >- (drule_then
            (mp_tac o REWRITE_RULE [in_decode_abort_prefix_def])
            decode_read_at_abort_prefix >>
          disch_then (qx_choose_then `bb` (assume_tac o CONJUNCT1)) >>
          mp_tac (Q.INST [`es` |-> `evs`, `q` |-> `qlast`,
            `stk` |-> `stkL`, `PG` |-> `PGL`, `G` |-> `GL`, `tn` |-> `tnL`,
            `fn` |-> `fn9`, `inst` |-> `inst9`, `s` |-> `s9`,
            `oms` |-> `omsL`, `om` |-> `omL`, `hs` |-> `hsL`, `h` |-> `histL`]
            (Q.SPECL [`j`, `LENGTH (evs9:origin_event option list)`] joint_trace_decode_read_suffix)) >>
          impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE decide_tac)) >>
          qpat_assum `EL j (q0::qs) = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
          strip_tac >>
          disj2_tac >> qexists_tac `bb` >> gvs[]) >>
      drule_all_then
        (assume_tac o MATCH_MP (SPEC_ALL raw_reachable_initial_fmp)) joint_config_raw >>
      drule_then (map_every assume_tac o CONJUNCTS) generate_context_plan_spill_gap >>
      `!r. MEM r cpl.cp_regions /\ r.sr_spill_base < r.sr_spill_end ==>
           eom <= r.sr_spill_base /\ r.sr_spill_end <= w2n s9.vs_initial_fmp` by
        (rpt strip_tac >>
         first_x_assum drule >>
         qpat_assum `s9.vs_initial_fmp = vs0.vs_initial_fmp` mp_tac >>
         qpat_assum `vs0.vs_initial_fmp = _` mp_tac >>
         qpat_assum `max_live_eom C = SOME cpl.cp_max_static_eom` mp_tac >>
         qpat_assum `max_live_eom C = SOME eom` (fn eq => PURE_REWRITE_TAC [eq]) >>
         simp[wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD]) >>
      `source_memory_reads_disjoint cpl inst9 s9` by
        (irule lowered_reads_disjoint >>
         qexistsl_tac [`C`, `eom`, `w2n s9.vs_initial_fmp`, `fn9`] >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
      `context_source_memory_writes_disjoint cpl inst9 s9` by
        (irule lowered_writes_disjoint >>
         qexistsl_tac [`C`, `eom`, `w2n s9.vs_initial_fmp`, `fn9`] >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
      fs[]) >>
  qpat_x_assum `?dst x sz src off. inst9.inst_opcode = CODECOPY /\ _`
    (qx_choosel_then [`dst`, `x`, `sz`, `src`, `off`] (map_every assume_tac o CONJUNCTS)) >>
  `in_static_abort_prefix fn9 s9` by
    (qpat_assum `!dst x sz src off. _ ==> in_static_abort_prefix fn9 s9 \/ _`
       (qspecl_then [`dst`,`x`,`sz`,`src`,`off`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (DISJ_CASES_THEN2 ACCEPT_TAC assume_tac) >>
     qpat_assum `~(w2n _ < _)` (fn bad =>
       ACCEPT_TAC (CONTR ``in_static_abort_prefix fn9 s9``
         (MP (NOT_ELIM bad) (ASSUME (rand (concl bad))))))) >>
  qpat_assum `in_static_abort_prefix fn9 s9`
    (mp_tac o REWRITE_RULE [in_static_abort_prefix_def, static_abort_at_def]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `bb` (CONJUNCTS_THEN2 assume_tac
      (qx_choose_then `r` assume_tac)))) >>
  mp_tac (Q.INST [`es` |-> `evs`, `qs` |-> `qs`,
    `q0` |-> `q0`, `q` |-> `qlast`, `fn` |-> `fn9`, `inst` |-> `inst9`,
    `stk` |-> `stkL`, `PG` |-> `PGL`, `G` |-> `GL`, `tn` |-> `tnL`,
    `s` |-> `s9`, `oms` |-> `omsL`, `om` |-> `omL`, `hs` |-> `hsL`,
    `h` |-> `histL`, `bb` |-> `bb`, `r` |-> `r`]
    (Q.SPECL [`j`,`LENGTH (evs9:origin_event option list)`] joint_trace_static_prefix)) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE decide_tac)) >>
  qpat_assum `EL j (q0::qs) = _` (fn th =>
    simp_tac (srw_ss()) [th]) >>
  qpat_assum `~in_static_abort_prefix fn s` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >> simp[in_static_abort_prefix_def, static_abort_at_def] >>
  metis_tac[]
QED
