(* Progress of coverage from a related source point. *)
Theory fmpStageCoverPoint
Ancestors
  fmpStageOpCode
  fmpCoverInvokeIndex
  fmpStageCoverPointBase fmpStageCoverRestore fmpStageCoverPointAlloc
  fmpStageCoverPointRetpc fmpStageCoverPointOrdinary
  fmpStageCoverInv fmpStageFmpStepsRetInvokeCode
  fmpStageFmpStepsInvokePosition fmpStageOpBase fmpStageControl fmpStageRel
  o1LowerDloadReadiness o1PassContract ptrDiscipline contextCodegenRel
  venomStepProps venomInstProps venomExecSemantics venomExecProps venomWf
  venomState venomInst finite_map words list

Theorem fmp_cov_point_restored_next[local]:
  (!fn' C' name bb' ti t fuel t2 n u.
    ALL_DISTINCT (fn_labels fn') /\
    lookup_function name C'.ctx_functions = SOME fn' /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    active_inst fn' ti t /\
    ~is_terminator ti.inst_opcode /\ ti.inst_opcode <> INVOKE /\
    step_inst fuel C' ti t = OK t2 /\ 0 < n /\
    (!k. fmp_target_run k C' name t n u) /\
    (!i. t.vs_inst_idx < i /\ i < t.vs_inst_idx + n ==>
      ~is_terminator (EL i bb'.bb_instructions).inst_opcode /\
      (EL i bb'.bb_instructions).inst_opcode <> INVOKE) ==>
    !k. fmp_target_run k C' name
      (t2 with vs_inst_idx := SUC t.vs_inst_idx) (n-1) u) /\
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs' C' stk' PG' G' tn' fn' ti t /\ active_inst fn' ti t /\
  ~is_terminator ti.inst_opcode /\ ti.inst_opcode <> INVOKE /\
  step_inst fuel C' ti t = OK t2 /\
  active_inst fn' ti' (t2 with vs_inst_idx := SUC t.vs_inst_idx) /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s) vs C stk PG G tn fn inst s /\
  ~s.vs_halted /\
  (MEM inst.inst_opcode [DALLOCA; INVOKE] \/ is_terminator inst.inst_opcode) /\
  fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom T
    stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_cov_stack C' stk ts stk' ==>
  fmp_cov D C C' vs vs' fmp eom stk' fn'
    (t2 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_cov_target_labels >> strip_tac >>
  `inst.inst_opcode <> SETFMP` by (strip_tac >> fs[MEM, is_terminator_def]) >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_stage_active_facts >>
  qpat_assum `inst.inst_opcode <> SETFMP`
    (fn th => disch_then (strip_assume_tac o SIMP_RULE bool_ss [th])) >>
  drule_all fmp_cov_frame_pos >> strip_tac >>
  qpat_x_assum `!bb. lookup_block _ _ = _ ==> _` drule >> strip_tac >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (qpat_assum `fmp_stage_rel _ _ _ _ _ _ T _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
      gvs[] >>
      drule_all fmpStageFmpStepsRetInvokeCodeTheory.fmp_return_saved_invoke_code >>
      strip_tac >>
      `j = ti` by
        (irule fmpStageBlockSimCodeTheory.active_inst_unique >>
         qexistsl_tac [`fn'`, `t`] >> simp[]) >>
      gvs[]) >>
  Cases_on `is_terminator inst.inst_opcode`
  >- (`~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM; SETFMP]` by
        (rpt strip_tac >> gvs[is_terminator_def]) >>
      `~T ==> ~is_terminator inst.inst_opcode` by simp[] >>
      drule_all fmp_stage_target_inst >> strip_tac >>
      `inst = ti` by
        (irule fmpStageBlockSimCodeTheory.active_inst_unique >>
         qexistsl_tac [`fn'`, `t`] >> simp[]) >> gvs[]) >>
  `inst.inst_opcode = DALLOCA` by gvs[] >>
  mp_tac (Q.INST [`rpolicy` |-> `rpolicy`, `D` |-> `D`, `C` |-> `C`, `C'` |-> `C'`,
      `vs` |-> `vs`, `vs'` |-> `vs'`, `fmp` |-> `fmp`, `eom` |-> `eom`,
      `stk'` |-> `stk'`, `PG'` |-> `PG'`, `G'` |-> `G'`, `tn'` |-> `tn'`,
      `fn'` |-> `fn'`, `ti` |-> `ti`, `t` |-> `t`, `fuel` |-> `fuel`,
      `t2` |-> `t2`, `ti'` |-> `ti'`, `stk` |-> `stk`, `PG` |-> `PG`,
      `G` |-> `G`, `tn` |-> `tn`, `fn` |-> `fn`, `inst` |-> `inst`,
      `s` |-> `s`, `sm` |-> `sm`, `lo` |-> `lo`, `ts` |-> `ts`] fmp_cov_point_alloc) >>
  impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- (rpt gen_tac >> MATCH_ACCEPT_TAC fmp_cov_source_next) >>
      conj_tac >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
                   drule_all_then ACCEPT_TAC fmp_cov_endpoint_next) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  DISCH_THEN ACCEPT_TAC
QED

Theorem fmp_cov_point_next:
  (!fn' C' name bb' ti t fuel t2 n u.
    ALL_DISTINCT (fn_labels fn') /\
    lookup_function name C'.ctx_functions = SOME fn' /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    active_inst fn' ti t /\
    ~is_terminator ti.inst_opcode /\ ti.inst_opcode <> INVOKE /\
    step_inst fuel C' ti t = OK t2 /\ 0 < n /\
    (!k. fmp_target_run k C' name t n u) /\
    (!i. t.vs_inst_idx < i /\ i < t.vs_inst_idx + n ==>
      ~is_terminator (EL i bb'.bb_instructions).inst_opcode /\
      (EL i bb'.bb_instructions).inst_opcode <> INVOKE) ==>
    !k. fmp_target_run k C' name
      (t2 with vs_inst_idx := SUC t.vs_inst_idx) (n-1) u) /\
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs' C' stk' PG' G' tn' fn' ti t /\ active_inst fn' ti t /\
  ~is_terminator ti.inst_opcode /\ ti.inst_opcode <> INVOKE /\
  step_inst fuel C' ti t = OK t2 /\
  active_inst fn' ti' (t2 with vs_inst_idx := SUC t.vs_inst_idx) /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s) vs C stk PG G tn fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode <> SETFMP /\
  (restored ==> MEM inst.inst_opcode [DALLOCA; INVOKE] \/
               is_terminator inst.inst_opcode) /\
  fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom restored
    stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_cov_stack C' stk ts stk' ==>
  fmp_cov D C C' vs vs' fmp eom stk' fn'
    (t2 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_cov_target_labels >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_stage_active_facts >>
  qpat_assum `inst.inst_opcode <> SETFMP`
    (fn th => disch_then (strip_assume_tac o SIMP_RULE bool_ss [th])) >>
  drule_all fmp_cov_frame_pos >> strip_tac >>
  qpat_x_assum `!bb. lookup_block _ _ = _ ==> _` drule >> strip_tac >>
  Cases_on `restored`
  >- (`MEM inst.inst_opcode [DALLOCA; INVOKE] \/ is_terminator inst.inst_opcode` by fs[] >>
      mp_tac fmp_cov_point_restored_next >> simp[] >>
      disch_then irule >> fs[arithmeticTheory.ADD_COMM]) >>
  Cases_on `(s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn) \/
            inst.inst_opcode = DALLOCA`
  >- (`MEM inst.inst_opcode [DALLOCA; INVOKE] \/ is_terminator inst.inst_opcode` by
        (Cases_on `inst.inst_opcode = DALLOCA` >- simp[] >>
         Cases_on `inst.inst_opcode = INVOKE` >- simp[] >>
         `(s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)` by fs[] >>
         `fmp_is_reclaim_point infos inst` by
           (qpat_assum `inst = EL _ _` SUBST1_TAC >>
            drule_all_then (ACCEPT_TAC o CONJUNCT2) fmp_stage_plan_point) >>
         fs[fmpReclaimDefsTheory.fmp_is_reclaim_point_def,
            fmpReclaimDefsTheory.fmp_callee_info_def,
            fmpAnalysisDefsTheory.fmp_invoke_target_def, is_terminator_def] >> gvs[]) >>
      `fmp_cov D C C' vs vs' fmp eom stk' fn'
         (t2 with vs_inst_idx := SUC t.vs_inst_idx) \/
       (?sm1 lo1. fmp_stage_rel D C' sm1 (w2n vs'.vs_initial_fmp)
          (w2n fmp) eom T stk PG G tn fn s lo1 t ts)` by
        (mp_tac fmp_cov_point_restore >>
         impl_tac >- (simp[] >> fs[arithmeticTheory.ADD_COMM]) >>
         DISCH_THEN ACCEPT_TAC) >>
      mp_tac (Q.INST [`sm` |-> `sm1`, `lo` |-> `lo1`] fmp_cov_point_restored_next) >>
      simp[] >> disch_then irule >> fs[arithmeticTheory.ADD_COMM]) >>
  suspend "unrestored"
QED

Resume fmp_cov_point_next[unrestored]:
  `inst.inst_opcode <> DALLOCA /\
   ~((s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn))` by fs[] >>
  Cases_on `inst.inst_opcode = RETPC_PARAM`
  >- (mp_tac fmp_cov_point_retpc >> impl_tac
      >- (conj_tac >- (rpt gen_tac >> MATCH_ACCEPT_TAC fmp_cov_source_next) >>
          conj_tac >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
                       drule_all_then ACCEPT_TAC fmp_cov_endpoint_next) >>
          simp[] >> fs[arithmeticTheory.ADD_COMM]) >>
      DISCH_THEN ACCEPT_TAC) >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        get_instruction bt t.vs_inst_idx = SOME ti` by
    (irule lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> simp[]) >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (`(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE` by
        (qpat_assum `inst = EL _ _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
      drule_all fmpStageFmpStepsInvokePositionTheory.fmp_stage_invoke_at >>
      disch_then (qx_choosel_then [`ib`, `j`] (map_every assume_tac o CONJUNCTS)) >>
      `bt = ib` by
        (qpat_assum `t.vs_current_bb = s.vs_current_bb` (fn lab =>
           qpat_assum `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt`
             (mp_tac o REWRITE_RULE [lab])) >> simp[]) >>
      `j = t.vs_inst_idx` by asm_simp_tac bool_ss [arithmeticTheory.ADD_0] >>
      `ti = EL j ib.bb_instructions` by
        (qpat_assum `bt = ib` (fn block =>
           qpat_assum `j = t.vs_inst_idx` (fn index =>
             qpat_assum `get_instruction bt t.vs_inst_idx = SOME ti`
               (mp_tac o REWRITE_RULE [block, SYM index]))) >>
         asm_simp_tac bool_ss [get_instruction_def, optionTheory.SOME_11] >>
         DISCH_THEN (ACCEPT_TAC o SYM)) >>
      qpat_x_assum `fmp_stage_root _ _ _ = NONE /\ _ \/ _` strip_assume_tac
      >- gvs[] >>
      drule_all fmpStageFmpStepsInvokePositionTheory.fmp_lower_invoke_inst >>
      strip_tac >> gvs[]) >>
  `ti = inst` by
    (`bb_well_formed bb` by
       (qpat_assum `o1_fn_shape C fn` (mp_tac o REWRITE_RULE [o1_fn_shape_def, wf_function_def]) >>
        qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
          (assume_tac o MATCH_MP venomExecProofsTheory.lookup_block_MEM) >>
        simp[listTheory.EVERY_MEM]) >>
     qpat_x_assum `inst = EL _ _` SUBST_ALL_TAC >>
     drule_all fmpStageOpCodeTheory.fmp_stage_kept_inst_at >>
     disch_then (qx_choosel_then [`kb`, `j`] (map_every assume_tac o CONJUNCTS)) >>
     `bt = kb` by
       (qpat_assum `t.vs_current_bb = s.vs_current_bb` (fn lab =>
           qpat_assum `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt`
             (mp_tac o REWRITE_RULE [lab])) >> simp[]) >>
     `j = t.vs_inst_idx` by asm_simp_tac bool_ss [arithmeticTheory.ADD_0] >>
     qpat_assum `bt = kb` (fn block =>
       qpat_assum `j = t.vs_inst_idx` (fn index =>
         qpat_assum `get_instruction bt t.vs_inst_idx = SOME ti`
           (mp_tac o REWRITE_RULE [block, SYM index]))) >>
     asm_simp_tac bool_ss [get_instruction_def, optionTheory.SOME_11] >>
     DISCH_THEN (ACCEPT_TAC o SYM)) >>
  irule fmp_cov_point_ordinary >>
  conj_tac >-
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `fmp_stage_rel _ _ _ _ _ _ restored _ _ _ _ _ _ _ _ _`
       (assume_tac) >>
     drule_all fmp_cov_target_labels >> strip_tac >>
     drule_all_then ACCEPT_TAC fmp_cov_endpoint_zero) >>
  conj_tac >- (qexistsl_tac [`fuel`, `ti`] >> simp[]) >>
  simp[] >>
  conj_tac >- (qexists_tac `ti'` >> fs[]) >>
  conj_tac >- (qexists_tac `rpolicy` >> first_assum ACCEPT_TAC) >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (irule_at Any) >>
  simp[] >>
  qexistsl_tac [`runner`, `inst`, `infos`, `ctx`] >> simp[] >>
  rpt strip_tac >>
  gvs[] >> drule_all fmp_cov_source_next >> strip_tac >>
  qexists_tac `inst2` >> simp[] >>
  reverse conj_tac >- fs[] >>
  irule (SIMP_RULE (srw_ss()) [] (Q.SPEC `F` frame_reachable_while_next)) >>
  simp[] >> metis_tac[]
QED

Finalise fmp_cov_point_next
