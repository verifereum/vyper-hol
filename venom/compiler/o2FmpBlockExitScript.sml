Theory o2FmpBlockExit
Ancestors
  o2FmpLoweringHandoffDefs o2PassContract o1PassContract
  fmpStageBlockSimCode fmpStageFocus fmpStageRel fmpStageOpCode fmpStageTermSimBasic
  decodeStopReach decodeAbortBlock decodeAbortDefs ptrDiscipline ptrSafeRun
  o1LowerDloadShared contextCodegenRel fmpRestoreCheck passSimulationDefs
  venomExecSemantics venomState venomInst list

Theorem fmp_stretch_decode_abort:
  fmp_stretch_root D X X' vs' fmp eom /\
  frame_reachable (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  active_inst fn inst s /\ decode_stop G tn fn s /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo restored
    fn fn' PG G tn s t fl /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt ==>
  decode_abort_prefix_at bt t /\ get_instruction bt t.vs_inst_idx = SOME inst /\
  !k k'. ?se te.
    exec_block k X bb s = Abort Revert_abort se /\
    exec_block k' X' bt t = Abort Revert_abort te /\
    te.vs_returndata = se.vs_returndata /\
    LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
Proof
  DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn` by
    (fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
     res_tac >> gvs[o1_fn_shape_at_def]) >>
  `fmp_stage_input D X (fmp_src_root vs' fmp gs)` by fs[fmp_stretch_root_def] >>
  qpat_x_assum `fmp_stage_input _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_input_def, o1_static_inv_def]) >>
  `all_reachable fn /\ pre_fmp_syntax_ok fn` by fs[fmp_free_ctx_def, EVERY_MEM] >>
  qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  drule_all fmp_frame_decode_prefix >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  `decode_abort_prefix_at bb s` by metis_tac[decode_stop_at_block] >>
  rpt gen_tac >>
  mp_tac (Q.INST [`s` |-> `s`, `C` |-> `X`, `fuel` |-> `k`]
    decode_abort_block_observations) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `se` strip_assume_tac) >>
  mp_tac (Q.INST [`fn` |-> `fn'`, `bb` |-> `bt`, `s` |-> `t`, `C` |-> `X'`, `fuel` |-> `k'`]
    decode_abort_block_observations) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `te` strip_assume_tac) >>
  qexistsl [`se`, `te`] >> fs[ld_shared_agree_def]
QED

Theorem fmp_stretch_stop_sink_invalid:
  fmp_stretch_root D X X' vs' fmp eom /\
  frame_reachable (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  active_inst fn inst s /\ MEM inst.inst_opcode [STOP; SINK; INVALID] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo T fn fn' PG G tn s t fl /\
  step_inst k X inst s = r /\ terminates r ==>
  active_inst fn' inst t /\
  ?r'. (!k'. step_inst k' X' inst t = r') /\
    case (r,r') of
    | (Halt se, Halt te) => dead_result_rel D r r'
    | (Abort a se, Abort a' te) =>
        a' = a /\ te.vs_returndata = se.vs_returndata /\
        LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
    | _ => F
Proof
  DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function fn` by
    (fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
     res_tac >> gvs[o1_fn_shape_at_def]) >>
  `taint_within D X (fmp_src_root vs' fmp gs)` by
    (fs[fmp_stretch_root_def, fmp_stage_input_def, o1_static_inv_def] >> metis_tac[]) >>
  qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  `pre_fmp_opcode inst.inst_opcode /\ is_terminator inst.inst_opcode /\
    ~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM]` by
    fs[MEM, pre_fmp_opcode_def, is_terminator_def] >>
  conj_tac
  >- (irule fmp_frame_target_inst_at >> simp[] >> rpt (goal_assum (drule_at Any)) >> simp[MEM]) >>
  Cases_on `inst.inst_opcode = INVALID`
  >- (qpat_x_assum `step_inst k X inst s = r` mp_tac >>
      simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >> disch_then (SUBST1_TAC o SYM) >>
      simp[halt_state_def, set_returndata_def] >> fs[ld_shared_agree_def]) >>
  `inst.inst_opcode = STOP \/ inst.inst_opcode = SINK` by fs[MEM] >>
  `?se. r = Halt se` by
    (qpat_x_assum `step_inst k X inst s = r` mp_tac >>
     fs[step_inst_non_invoke, step_inst_base_opcode_eqs] >> metis_tac[]) >>
  qpat_x_assum `r = Halt se` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`C` |-> `X`, `C'` |-> `X'`, `vs` |-> `fmp_src_root vs' fmp gs`,
      `fuel` |-> `k`, `s1` |-> `se`] fmp_frame_stop_sink) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `te` strip_assume_tac) >>
  qexists_tac `Halt te` >> simp[] >>
  qpat_x_assum `step_inst k X' inst t = Halt te` mp_tac >> simp[step_inst_non_invoke]
QED
