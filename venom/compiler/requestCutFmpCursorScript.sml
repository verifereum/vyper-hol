Theory requestCutFmpCursor
Ancestors
  fmpStageKeptPointOrigin
  fmpStageBlockSimCode
  fmpStageCoverInv fmpStageCoverMem fmpStageOpSteps fmpStageOpBase
  fmpStageControl fmpCoverInvokeIndex fmpStageRel fmpReclaimDefs fmpAnalysisDefs
  lowerDloadPtrRawReachable lowerDloadPtrForward concretizeLayoutLocalReturn
  contextCodegenRel o1PassContract ptrDiscipline o1LowerDloadShared
  venomExecSemantics venomWf venomInst venomState arithmetic finite_map list

(* An external request at a covered point cannot come from a restore,
   allocation expansion or rewritten call protocol instruction. *)
Theorem fmp_external_point_origin[local]:
  fmp_stage_ctx rp D C CT vs vt fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D CT sm (w2n vt.vs_initial_fmp) (w2n fmp) eom restored
    stk PG G tn fn s lo t ts /\
  inst.inst_opcode <> SETFMP /\
  lookup_function fn.fn_name CT.ctx_functions = SOME fn' /\
  active_inst fn' ti t /\ MEM ti.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] ==>
  ti = inst /\ ~in_revert_forward fn s
Proof
  strip_tac >>
  `~fmp_inserted_op ti.inst_opcode /\ ti.inst_opcode <> INVOKE` by
    (qpat_assum `MEM ti.inst_opcode _` mp_tac >>
     simp[NoAsms, fmp_inserted_op_def, DISJ_IMP_THM]) >>
  `ti = inst` by (drule_all fmp_cov_kept_point_origin >> simp[]) >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  simp[] >> irule active_inst_not_revert_forward >>
  conj_tac >- fs[o1_fn_shape_def, wf_function_def] >>
  qexists_tac `inst` >> fs[]
QED

Theorem request_cut_fmp_cursor:
  fmp_stage_ctx rp D C CT vs vt fmp eom /\
  ALL_DISTINCT (fn_labels fn') /\ active_inst fn' i t /\
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  fmp_cov D C CT vs vt fmp eom stk' fn' t ==>
  ?stk PG G tn fn s sm lo ts restored.
    frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s /\
    ~in_revert_forward fn s /\
    fmp_stage_rel D CT sm (w2n vt.vs_initial_fmp) (w2n fmp) eom restored
      stk PG G tn fn s lo t ts /\
    LENGTH s.vs_requests = LENGTH t.vs_requests /\
    s.vs_outcomes = t.vs_outcomes
Proof
  strip_tac >> drule_all active_inst_block_lookup >> strip_tac >>
  qpat_x_assum `fmp_cov _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [fmp_cov_def])
  >- (`t.vs_inst_idx = t1.vs_inst_idx` by
        (Cases_on `t.vs_inst_idx < t1.vs_inst_idx` >> fs[] >>
         qpat_x_assum `!i. t.vs_inst_idx <= i /\ _ ==> _`
           (qspec_then `t.vs_inst_idx` mp_tac) >>
         fs[get_instruction_def,fmp_inserted_op_def,MEM] >> decide_tac) >>
      `t1 = t` by
        (qpat_x_assum `!k. fmp_target_run _ _ _ _ _ _` (qspec_then `0` mp_tac) >>
         simp[] >> strip_tac >> drule fmp_target_run_zero >> simp[]) >>
      qpat_x_assum `t1 = t` SUBST_ALL_TAC >>
      drule_all fmp_external_point_origin >> strip_tac >> gvs[] >>
      qexistsl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`s`,`sm`,`lo`,`ts`,`restored`] >> simp[] >>
      fs[fmp_stage_rel_def,ld_shared_agree_def] >> metis_tac[LIST_REL_LENGTH])
  >- (`p <= t.vs_inst_idx` by decide_tac >>
      `bb' = bb` by fs[] >>
      qpat_x_assum `bb' = bb` SUBST_ALL_TAC >>
      drule_all revert_forward_pair_interval_opcode >> fs[MEM]) >>
  `bb' = bb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bb' = bb` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`n` |-> `LENGTH (DROP t.vs_inst_idx bb.bb_instructions)`, `s` |-> `t`,
    `bb` |-> `bb`, `inst` |-> `i`] decodeStopReachTheory.decode_pure_window) >>
  simp[] >> disch_then (mp_tac o CONJUNCT1) >>
  qpat_assum `MEM i.inst_opcode _` (strip_assume_tac o REWRITE_RULE [MEM]) >>
  simp[MEM, DISJ_IMP_THM, decodeAbortDefsTheory.pure_decode_opcode_def,
       decodeAbortDefsTheory.operand_only_opcode_def]
QED
