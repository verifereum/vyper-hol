(* Zero/one-step normalization at a restore-relevant source point. *)
Theory fmpStageCoverRestore
Ancestors
  fmpStageRelWithMarks
  fmpStageBlockSimCode
  fmpStageCoverPointBase fmpStageFmpStepsRestoreMarks fmpStageCoverInv fmpStageRel
  venomExecSemantics venomState venomInst finite_map words list

Theorem fmp_cov_point_restore:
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
  frame_reachable vs' C' stk' PG' G' tn' fn' ti t /\ active_inst fn' ti t /\
  ~is_terminator ti.inst_opcode /\ ti.inst_opcode <> INVOKE /\
  step_inst fuel C' ti t = OK t2 /\
  active_inst fn' ti' (t2 with vs_inst_idx := SUC t.vs_inst_idx) /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\
  (MEM inst.inst_opcode [DALLOCA; INVOKE] \/ is_terminator inst.inst_opcode) /\
  fmp_stage_rel_with_marks D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom F
    stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_cov_stack C' stk ts stk' ==>
  fmp_cov D C C' vs vs' fmp eom stk' fn'
    (t2 with vs_inst_idx := SUC t.vs_inst_idx) \/
  (?sm1 lo1. fmp_stage_rel_with_marks D C' sm1 (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom T stk PG G tn fn s lo1 t ts)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_stage_rel_with_marks_imp >> strip_tac >>
  drule fmp_stage_restore_with_marks >> simp[] >>
  disch_then drule_all >> strip_tac >>
  Cases_on `n = 0`
  >- (disj2_tac >> `t1 = t` by metis_tac[fmp_target_run_zero] >>
      gvs[] >> metis_tac[]) >>
  `n = 1` by decide_tac >> gvs[] >>
  disj1_tac >>
  drule_all fmp_cov_target_labels >> strip_tac >>
  `t.vs_current_bb = t1.vs_current_bb` by
    metis_tac[fmp_stage_rel_with_marks_imp, fmp_cov_frame_pos] >>
  `t1.vs_inst_idx = t.vs_inst_idx + 1` by
    (qpat_x_assum `!k. fmp_target_run k _ _ _ _ _`
       (qspec_then `0` mp_tac) >>
     simp[fmp_target_run_def] >> strip_tac >> gvs[]) >>
  mp_tac (Q.INST [`n` |-> `1 : num`, `u` |-> `t1`, `bb'` |-> `bb'`,
      `restored` |-> `T`, `lo` |-> `lo'`,
      `sm` |-> `DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < lo'}`]
    fmp_cov_endpoint_next) >>
  simp[] >> disch_then irule >> first_assum ACCEPT_TAC
QED
