Theory fmpStageDallocaMarks
Ancestors
  fmpStageRelWithMarks fmpStageOpBase fmpStageRel fmpStageControl
  fmpStageFmpStepsDallocaExec fmpStageFmpStepsDallocaFrame
  fmpStageFmpStepsDallocaFloor fmpStageFmpStepsDallocaSaved fmpStageFmpStepsDallocaShared
  fmpStageFmpStepsDallocaMarkFresh fmpStageFmpStepsLedgerSaved
  fmpLowerDefs fmpStageReclaimSound o1PassContract venomPassDispatcher venomPassSchedule
  venomExecSemantics venomState venomInst finite_map words list

Triviality fmp_stage_dalloca_step_core:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode = DALLOCA /\
  (if marked then fmp_stage_rel_with_marks else fmp_stage_rel) D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  step_inst k C inst s = r /\ terminates r ==>
  ?s1 t1.
    r = OK s1 /\ (!k'. fmp_target_run k' C' fn.fn_name t 4 t1) /\
    (if marked then fmp_stage_rel_with_marks else fmp_stage_rel) D C'
      (if w2n s1.vs_fmp = w2n s.vs_fmp then sm
       else sm |+ ((w2n s.vs_fmp, w2n s1.vs_fmp - w2n s.vs_fmp),
                  (lo, inst.inst_id)))
      fmp0 raw0 eom F stk PG (step_prov PG G inst s1)
      (step_taint inst s s1 tn) fn
      (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (lo + (w2n s1.vs_fmp - w2n s.vs_fmp)) t1 ts
Proof
  strip_tac >>
  `fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts` by
    (Cases_on `marked` >> fs[fmp_stage_rel_with_marks_imp]) >>
  drule_all fmp_dalloca_execution >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn /\ all_reachable fn` by fs[o1_fn_shape_def, make_ssa_input_ok_def] >>
  `EVERY (\v. ~MEM v (MAP (\r. r.fr_mark) regions))
    ([plus31;mask;aligned;runner] ++ [out])` by
    (irule fmp_dalloca_erased_retained_marks_fresh >>
     qexistsl_tac [`bb`, `env`, `fn`, `infos`, `inst`, `s`, `st`, `states`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\
   fmp_frame_rel sm fmp0 raw0 (fmp_frame_base raw0 stk)
    (fmp_frame_lo fmp0 ts) lo T fn fn' PG G tn.t_var s t` by
    fs[fmp_stage_rel_def] >>
  `raw0 <= w2n s.vs_fmp` by
    (drule_all fmp_source_memory >> strip_tac >>
     qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
     qpat_assum `w2n s.vs_initial_fmp = raw0` (SUBST1_TAC o SYM) >>
     first_assum ACCEPT_TAC) >>
  `fmp0 <= lo` by
    (qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
     drule fmp_restore_saved_lower >> strip_tac >>
     qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
     qpat_assum `fmp0 <= fmp_frame_lo fmp0 ts` mp_tac >>
     qpat_assum `fmp_frame_lo fmp0 ts <= lo` mp_tac >> decide_tac) >>
  qabbrev_tac `sm1 = if z=0 then sm else
    sm |+ ((w2n s.vs_fmp,z),(lo,inst.inst_id))` >>
  `(if marked then fmp_frame_rel_with_marks else fmp_frame_rel) sm fmp0 raw0
    (fmp_frame_base raw0 stk) (fmp_frame_lo fmp0 ts) lo T
    fn fn' PG G tn.t_var s t` by
    (Cases_on `marked` >> gvs[fmp_stage_rel_with_marks_def]) >>
  `(if marked then fmp_frame_rel_with_marks else fmp_frame_rel) sm1 fmp0 raw0
    (fmp_frame_base raw0 stk) (fmp_frame_lo fmp0 ts) (lo+z) F fn fn' PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1` by
    (Cases_on `marked` >> PURE_REWRITE_TAC [COND_CLAUSES] >>
     FIRST [drule fmp_dalloca_frame_with_marks >> disch_then irule,
            drule fmp_dalloca_frame >> disch_then irule] >>
     rpt conj_tac >> rpt (goal_assum (drule_at Any)) >>
     gvs[Abbr `sm1`] >> metis_tac[]) >>
  `(if marked then fmp_saved_rel_with_marks else fmp_saved_rel) C' sm1 fmp0 raw0 stk ts` by
    (Cases_on `marked` >> simp[Abbr `sm1`] >>
     FIRST [irule fmp_dalloca_saved_with_marks, irule fmp_dalloca_saved] >> metis_tac[]) >>
  qabbrev_tac `snext = s1 with vs_inst_idx := SUC s.vs_inst_idx` >>
  `w2n snext.vs_fmp = w2n s.vs_fmp + z` by
    simp[Abbr `snext`, update_var_def, w2n_n2w, arithmeticTheory.ADD_COMM] >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
   o1_ctx_shape C /\ o1_pre 3 C C' /\ fmp_free_ctx C /\
   ?names. callee_first names C.ctx_functions` by
    (fs[fmp_stage_ctx_def, o1_inv_def, o1_static_inv_def] >> metis_tac[]) >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  `?seed. floor = SOME seed /\ seed <= lo /\
     fmp_locked_floor C' fmp0 raw0 fn snext (lo+z) stk ts (SOME seed)` by
    (irule fmp_dalloca_locked_floor >>
     simp[Abbr `snext`, update_var_def, w2n_n2w, arithmeticTheory.ADD_COMM] >>
     metis_tac[]) >>
  qpat_x_assum `floor = SOME seed` SUBST_ALL_TAC >>
  `fmp_sites_ok sm seed raw0 lo s.vs_fmp` by (fs[] >> metis_tac[]) >>
  `snext.vs_fmp = n2w (w2n s.vs_fmp + z)` by
    simp[Abbr `snext`, update_var_def, arithmeticTheory.ADD_COMM] >>
  `w2n s.vs_fmp + z < dimword (:256)` by simp[arithmeticTheory.ADD_COMM] >>
  `fmp_sites_ok sm1 fmp0 raw0 (lo+z) snext.vs_fmp /\
   fmp_sites_ok sm1 seed raw0 (lo+z) snext.vs_fmp` by
    (qpat_assum `snext.vs_fmp = _` SUBST1_TAC >> conj_tac >>
     irule fmp_dalloca_sites >> simp[Abbr `sm1`] >> metis_tac[]) >>
  `w2n s1.vs_fmp = w2n s.vs_fmp + z` by
    simp[update_var_def, w2n_n2w, arithmeticTheory.ADD_COMM] >>
  `s1.vs_memory = s.vs_memory /\ t1.vs_memory = t.vs_memory` by simp[update_var_def] >>
  `ld_memory_agree (fmp_ld_sites sm1) (fmp_memory_ceiling eom (SOME seed))
     (step_taint inst s s1 tn).t_mem s1.vs_memory t1.vs_memory` by
    (irule fmp_dalloca_memory >> simp[Abbr `sm1`] >> metis_tac[]) >>
  `ld_shared_agree D s1.vs_call_ctx.cc_address (step_taint inst s s1 tn)
     (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1 /\
    s1.vs_returndata = t1.vs_returndata /\ s1.vs_halted = t1.vs_halted` by
    (irule fmp_dalloca_shared_fields >>
     simp[arithmeticTheory.ADD_COMM] >> metis_tac[]) >>
  `w2n s1.vs_fmp - w2n s.vs_fmp = z /\
   ((w2n s1.vs_fmp = w2n s.vs_fmp) <=> (z=0))` by decide_tac >>
  `(if w2n s1.vs_fmp = w2n s.vs_fmp then sm
    else sm |+ ((w2n s.vs_fmp,w2n s1.vs_fmp - w2n s.vs_fmp),(lo,inst.inst_id))) = sm1` by
    simp[Abbr `sm1`] >>
  qexistsl [`s1`, `t1`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `(if _ then sm else _) = sm1` SUBST1_TAC >>
  qpat_assum `w2n s1.vs_fmp - w2n s.vs_fmp = z` SUBST1_TAC >>
  qpat_assum `Abbrev (snext = _)`
    (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on `marked` >>
  PURE_REWRITE_TAC [COND_CLAUSES, fmp_stage_rel_def, fmp_stage_rel_with_marks_def] >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [COND_CLAUSES]) >>
  (rpt conj_tac
   >- first_assum ACCEPT_TAC
   >- (qexists `fn'` >> conj_tac >- first_assum ACCEPT_TAC >> asm_rewrite_tac[])
   >- first_assum ACCEPT_TAC
   >- (qexists `SOME seed` >> gvs[Abbr `snext`]) >>
   gvs[Abbr `snext`])
QED

Theorem fmp_stage_dalloca_step:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode = DALLOCA /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  step_inst k C inst s = r /\ terminates r ==>
  ?s1 t1.
    r = OK s1 /\ (!k'. fmp_target_run k' C' fn.fn_name t 4 t1) /\
    fmp_stage_rel D C'
      (if w2n s1.vs_fmp = w2n s.vs_fmp then sm
       else sm |+ ((w2n s.vs_fmp, w2n s1.vs_fmp - w2n s.vs_fmp),
                  (lo, inst.inst_id)))
      fmp0 raw0 eom F stk PG (step_prov PG G inst s1)
      (step_taint inst s s1 tn) fn
      (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (lo + (w2n s1.vs_fmp - w2n s.vs_fmp)) t1 ts
Proof
  mp_tac (Q.INST [`marked` |-> `F`] fmp_stage_dalloca_step_core) >> simp[]
QED

Theorem fmp_stage_dalloca_step_with_marks:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode = DALLOCA /\
  fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  step_inst k C inst s = r /\ terminates r ==>
  ?s1 t1.
    r = OK s1 /\ (!k'. fmp_target_run k' C' fn.fn_name t 4 t1) /\
    fmp_stage_rel_with_marks D C'
      (if w2n s1.vs_fmp = w2n s.vs_fmp then sm
       else sm |+ ((w2n s.vs_fmp, w2n s1.vs_fmp - w2n s.vs_fmp),
                  (lo, inst.inst_id)))
      fmp0 raw0 eom F stk PG (step_prov PG G inst s1)
      (step_taint inst s s1 tn) fn
      (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (lo + (w2n s1.vs_fmp - w2n s.vs_fmp)) t1 ts
Proof
  mp_tac (Q.INST [`marked` |-> `T`] fmp_stage_dalloca_step_core) >> simp[]
QED
