Theory o2FmpBlockExit
Ancestors
  o2FmpLoweringHandoffDefs o2PassContract o1PassContract
  fmpStageBlockSimCode fmpStageFocus fmpStageRel
  decodeStopReach decodeAbortBlock decodeAbortDefs ptrDiscipline ptrSafeRun
  o1LowerDloadShared contextCodegenRel venomExecSemantics venomState venomInst list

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
