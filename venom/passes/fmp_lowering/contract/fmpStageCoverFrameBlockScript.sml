(* Coverage across a block edge, starting from a restored related point. *)
Theory fmpStageCoverFrameBlock
Ancestors
  fmpRestoreEraseShape
  fmpStageCoverInv fmpStageCoverBack
  fmpStageOpBase fmpStageRel fmpStepLayout fmpLowerDefs
  fmpStageBlockSimEntryAssembly frameCfgBoundary fmpStageBlockSimCode fmpStageOpCode
  ptrDiscipline contextCodegenRel o1PassContract passSimulationDefs
  fnBlockBodyHelpers lowerDloadPtrRawReachable stackPlanGen
  venomExecSemantics venomStepProps venomState venomInst
  finite_map words list

Theorem fmp_cov_block_point:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs' C' stk' PG' G' tn' fn' ti t /\
  active_inst fn' ti t /\ is_terminator ti.inst_opcode /\
  step_inst fuel C' ti t = OK t2 /\ ~t2.vs_halted /\
  enters_block fn' t2 t3 /\ active_inst fn' ti' t3 /\
  frame_reachable F vs C stk PG G tn fn ti s /\ active_inst fn ti s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s) vs C stk PG G tn fn ti s /\
  ~s.vs_halted /\
  fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom T
    stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_cov_stack C' stk ts stk' ==>
  ?G1 tn1 inst s1 n u next_lo bt.
    n <= 1 /\ (!k. fmp_target_run k C' fn.fn_name t3 n u) /\
    lookup_block t3.vs_current_bb fn'.fn_blocks = SOME bt /\
    (n = 0 \/ ?id bound runner. get_instruction bt t3.vs_inst_idx =
      SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])) /\
    frame_reachable F vs C stk PG G1 tn1 fn inst s1 /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s) vs C stk PG G1 tn1 fn inst s1 /\
    active_inst fn inst s1 /\
    fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom F
      stk PG G1 tn1 fn s1 next_lo u ts /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    fmp_cov_stack C' stk ts stk'
Proof
  strip_tac >>
  `MEM ti.inst_opcode [JMP; JNZ; DJMP]` by
    metis_tac[step_ok_terminator_jump, MEM] >>
  `terminates (step_inst fuel C' ti t)` by simp[terminates_def] >>
  `~MEM ti.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI]` by
    (gvs[MEM] >> simp[]) >>
  `terminates (step_inst fuel C ti s)` by
    (irule fmp_stage_back_kept >> goal_assum (drule_at Any) >>
     simp[] >> metis_tac[]) >>
  `?lbl inst'. step_inst fuel C ti s = OK (jump_to lbl s) /\
     active_inst fn' inst' t /\
     !k'. step_inst k' C' inst' t = OK (jump_to lbl t)` by
    (irule fmp_stage_jump_step >> goal_assum (drule_at Any) >>
     simp[] >> metis_tac[MEM]) >>
  drule_all fmp_cov_target_labels >> strip_tac >>
  `inst' = ti` by
    metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
  `t2 = jump_to lbl t` by metis_tac[exec_result_11] >>
  drule_all fmp_cov_frame_pos >> strip_tac >>
  `fn_labels fn' = fn_labels fn` by
    (fs[fmp_stage_lowered_def] >>
     `fmp_lower_function (strip_ctx_dalloca_restores ctx) sp
         (strip_dalloca_restores fn) = SOME (fn',sp')` by
       simp[fmp_lower_function_def] >>
     drule fmp_lower_function_preserves_labels >> simp[]) >>
  `MEM lbl (MAP (\bb. bb.bb_label) fn.fn_blocks)` by
    (fs[enters_block_def, jump_to_def] >>
     metis_tac[lookup_block_mem_fn_labels, fn_labels_def]) >>
  drule_all fmp_stage_back_block_entry >> strip_tac >>
  `?u n t1 next_lo bt. enters_block fn' (jump_to lbl t) u /\ n <= 1 /\
     lookup_block lbl fn'.fn_blocks = SOME bt /\
     (n = 0 \/ ?id bound runner. get_instruction bt u.vs_inst_idx =
       SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])) /\
     (!kf. fmp_target_run kf C' fn.fn_name u n t1) /\
     fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom F
       stk PG (entry_prov fn (jump_to lbl s) G)
       (entry_taint_vars fn (jump_to lbl s) tn) fn s1 next_lo t1 ts` by
    (mp_tac (Q.INST [`k` |-> `fuel`, `lbl` |-> `lbl`,
                     `bi` |-> `ti`, `sb` |-> `s`, `tb` |-> `t`,
                     `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n fmp`]
              fmp_stage_block_entry_prefix) >>
     impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     metis_tac[]) >>
  `u = t3` by gvs[enters_block_def] >>
  `t3.vs_current_bb = lbl` by
    (drule enters_block_control_labels >> simp[jump_to_def]) >>
  `frame_reachable F vs C stk PG (entry_prov fn (jump_to lbl s) G)
      (entry_taint_vars fn (jump_to lbl s) tn) fn inst s1` by
    (irule (cj 3 frame_reachable_rules) >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[jump_to_halted]) >>
  `~decode_stop G tn fn s` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `inst` |-> `ti`, `s` |-> `s`, `G` |-> `G`,
      `tn` |-> `tn`] decodeStopReachTheory.decode_frame_window) >>
     simp[] >> metis_tac[]) >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s) vs C stk PG (entry_prov fn (jump_to lbl s) G)
      (entry_taint_vars fn (jump_to lbl s) tn) fn inst s1` by
    (irule frame_reachable_while_block >> simp[] >> metis_tac[jump_to_halted]) >>
  qexistsl_tac [`entry_prov fn (jump_to lbl s) G`, `entry_taint_vars fn (jump_to lbl s) tn`,
                `inst`, `s1`, `n`, `t1`, `next_lo`, `bt`] >> gvs[] >> metis_tac[]
QED
