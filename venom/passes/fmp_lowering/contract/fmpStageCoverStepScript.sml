(*
 * FmpLowering's coverage (fmpStageCoverage): the invariant fmp_cov holds
 * at the context entry and is kept by a step within a block.  A step from
 * a state inside an inserted run moves along the run; a step from a
 * related point uses the step lemmas of fmpStageOpSteps and
 * fmpStageFmpSteps on the source step fmpStageCoverBack gives (first
 * restoring with fmp_stage_restore where the lemma needs restored = T); a
 * step in a revert forwarding's tail stays in it.
 *
 * TOP-LEVEL:
 *   fmp_cov_entry - the target's entry state is covered
 *   fmp_cov_next  - a non-terminator, non-INVOKE target step keeps fmp_cov
 *)
Theory fmpStageCoverStep
Ancestors
  fmpStageFmpSteps fmpRestoreEraseShape
  fmpStageBlockSimCode fmpStageCoverRun fmpStageCoverPoint fmpStageCoverFramePoint
  o1LowerDloadSourceEntry
  fmpStageCoverInv fmpStageCoverCall
  fmpStageRel ptrDiscipline contextCodegenRel o1PassContract
  passSimulationDefs venomExecSemantics venomState venomInst finite_map
  words list unitMemInv concretizeStageLookup fmpStageOpBaseActual
  fmpStepLayout fmpStepStructural fmpAnalysisProps fmpLowerDefs unitTransformDefs lowerDloadPtrRawReachable venomWf

Theorem fmp_cov_entry:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  C'.ctx_entry = SOME name /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  fn_entry_label fn' = SOME lbl /\
  enters_block fn'
    (vs' with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                 vs_inst_idx := 0 |>) t /\
  active_inst fn' ti t ==>
  fmp_cov D C C' vs vs' fmp eom [] fn' t
Proof
  rpt strip_tac >>
  `?fn sl. C.ctx_entry = SOME name /\
           lookup_function name C.ctx_functions = SOME fn /\
           fn_entry_label fn = SOME sl` by
    (fs[fmp_stage_ctx_def, o1_inv_def, o1_static_inv_def,
        mem_inv_raw_reachable, ctx_pass_stage_def] >> gvs[] >> metis_tac[]) >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
      (o1_walk_view rpolicy 3) C C'` by fs[fmp_stage_ctx_def] >>
  drule_all ctx_pass_stage_lookup >> strip_tac >>
  qpat_x_assum `_.fpo_function = _` kall_tac >> gvs[] >>
  `MEM fn C.ctx_functions /\ fn.fn_name = name` by
    metis_tac[lookup_function_MEM, lookup_function_name] >>
  `lookup_function fn.fn_name C'.ctx_functions = SOME fn'` by simp[] >>
  drule_all fmp_stage_actual_witness >> strip_tac >>
  `o1_fn_shape C fn` by
    (fs[fmp_stage_ctx_def, o1_ctx_shape_def, EVERY_MEM] >> metis_tac[]) >>
  `first_block_no_phi fn /\ wf_function fn` by fs[o1_fn_shape_def] >>
  `first_block_no_phi fn' /\ fn_entry_label fn' = fn_entry_label fn` by
    (fs[fmp_stage_lowered_def] >>
     `fmp_lower_function (strip_ctx_dalloca_restores ctx0) sp
         (strip_dalloca_restores fn) = SOME (fn',sp')` by
       simp[fmp_lower_function_def] >>
     drule fmp_lower_function_preserves_entry_label >> simp[] >> strip_tac >>
     irule fmp_lower_function_first_block_no_phi >>
     goal_assum (drule_at Any) >>
     simp[fmp_strip_wf_function, fmp_strip_first_block_no_phi]) >>
  gvs[] >>
  drule_all fmp_stage_back_entry >> strip_tac >>
  drule_all fmp_stage_entry >>
  disch_then (qx_choosel_then [`n`, `t1`, `lo`, `bt`, `target_fn`]
    (map_every assume_tac o CONJUNCTS)) >>
  `target_fn = fn'` by gvs[] >>
  qpat_x_assum `target_fn = fn'` SUBST_ALL_TAC >>
  `t = vs' with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` by
    metis_tac[dload_no_phi_entry] >>
  `frame_reachable F vs C [] [] FEMPTY entry_taint fn inst s1` by
    (irule frame_reachable_entry >> metis_tac[]) >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
     vs C [] [] FEMPTY entry_taint fn inst s1` by
    (irule frame_reachable_while_entry >> metis_tac[]) >>
  `t.vs_current_bb = lbl /\ t.vs_inst_idx = 0` by simp[] >>
  irule fmp_cov_of_initial_prefix >>
  conj_tac >- metis_tac[] >>
  qexistsl_tac [`FEMPTY`, `[]`, `bt`, `fn`, `inst`, `lo`, `n`,
                `s1`, `FEMPTY`, `[]`, `entry_taint`, `[]`, `t1`] >>
  qpat_x_assum `n = 0 /\ _ \/ _` strip_assume_tac >>
  gvs[fmp_cov_stack_def, get_instruction_def] >> metis_tac[]
QED

Theorem fmp_cov_next:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs' C' stk' PG' G' tn' fn' ti t /\
  fmp_cov D C C' vs vs' fmp eom stk' fn' t /\ active_inst fn' ti t /\
  ~is_terminator ti.inst_opcode /\ ti.inst_opcode <> INVOKE /\
  step_inst fuel C' ti t = OK t2 /\
  active_inst fn' ti' (t2 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  fmp_cov D C C' vs vs' fmp eom stk' fn'
    (t2 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  rpt strip_tac >>
  qpat_x_assum `fmp_cov _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [fmp_cov_def])
  >- (Cases_on `t.vs_inst_idx = t1.vs_inst_idx`
      >- (`t1 = t` by
            (qpat_x_assum `!k. fmp_target_run _ _ _ _ _ _`
               (qspec_then `0` mp_tac) >>
             simp[] >> MATCH_ACCEPT_TAC fmp_target_run_zero) >>
          qpat_x_assum `t1 = t` SUBST_ALL_TAC >>
          irule fmp_cov_point_next >>
          conj_tac >-
            (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
             drule_all_then ACCEPT_TAC fmp_cov_run_step) >>
          rpt conj_tac >> rpt (goal_assum (drule_at Any)) >> simp[]) >>
      `t.vs_inst_idx < t1.vs_inst_idx` by decide_tac >>
      drule_all_then ACCEPT_TAC fmp_cov_prefix_next)
  >- (irule fmp_cov_tail_next >> simp[] >>
      conj_tac >- (qexistsl_tac [`fuel`, `ti`] >> simp[]) >>
      qexistsl_tac [`j`, `p`] >> simp[]) >>
  `get_instruction bb' t.vs_inst_idx = SOME ti` by
    metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup, optionTheory.SOME_11] >>
  `~MEM ti.inst_opcode [MLOAD; ILOAD; SHA3]` by
    (mp_tac (Q.INST [`n` |-> `LENGTH (DROP t.vs_inst_idx bb'.bb_instructions)`, `s` |-> `t`,
       `bb` |-> `bb'`, `inst` |-> `ti`] decodeStopReachTheory.decode_pure_window) >>
     simp[] >> disch_then (strip_assume_tac o CONJUNCT1) >>
     gvs[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `decode_abort_prefix_at bb' t` by
    gvs[decodeAbortDefsTheory.decode_abort_prefix_at_def, get_instruction_def, AllCaseEqs()] >>
  irule fmp_cov_decode_next >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`bb'`, `fuel`, `ti`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
