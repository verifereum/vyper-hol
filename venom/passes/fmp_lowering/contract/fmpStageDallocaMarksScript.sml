Theory fmpStageDallocaMarks
Ancestors
  fmpStageOpBase fmpStageRel fmpStageFocus fmpStageControl fmpSourceErasedPoint
  fmpStageFmpStepsDallocaExec fmpStageFmpStepsDallocaFrame
  fmpStageFmpStepsDallocaFloor fmpStageFmpStepsDallocaSaved fmpStageFmpStepsDallocaShared
  fmpStageFmpStepsDallocaMarkFresh fmpStageFmpStepsLedgerSaved
  fmpLowerDefs fmpStageReclaimSound o1PassContract venomPassDispatcher venomPassSchedule
  venomExecSemantics venomState venomInst finite_map words list
  lowerDloadPtrClosure lowerDloadPtrStatic lowerDloadPtrDynamicSupport
  ptrDiscipline unitShapeDefs pointerConfinedDefs o1LowerDloadRelocationKernel pred_set

Triviality fmp_pointer_not_retpc:
  retpc_shape_ok fn /\ v IN fn_pv P fn ==> ~retpc_var fn v
Proof
  strip_tac >>
  `!x. x IN pointer_derived_vars fn (ptr_roots P fn) ==> ~retpc_var fn x` by
    (MATCH_MP_TAC (BETA_RULE (Q.INST [`X` |-> `\x. ~retpc_var fn x`,
       `roots` |-> `ptr_roots P fn`] pointer_derived_vars_induction)) >>
     simp[FINITE_ptr_roots] >> conj_tac
     >- (simp[ptr_roots_def, alloca_roots_def, inst_output_def, AllCaseEqs()] >>
         rpt strip_tac >> fs[retpc_shape_ok_def] >>
         rename1 `retpc_var fn reg` >>
         qpat_assum `!inst x. MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\
                      retpc_var fn x ==> _` (qspecl_then [`inst`, `reg`] mp_tac) >>
         simp[]) >>
     rpt gen_tac >> disch_tac >> strip_tac >>
     fs[retpc_shape_ok_def] >>
     qpat_assum `!inst x. MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\
                  retpc_var fn x ==> _` drule_all >> strip_tac >>
     gvs[is_pointer_preserving_op_def, MEM]) >>
  fs[fn_pv_def]
QED

Theorem fmp_focus_live_site_bound:
  frame_reachable vs C stk PG G tn fn inst s /\ retpc_shape_ok fn /\
  EVERY (fn_static_ptr_ok P) C.ctx_functions /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\
  MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
         s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx)) /\
  FLOOKUP G v = SOME (b,z) /\ 0 < z ==>
  b+z <= w2n s.vs_fmp
Proof
  strip_tac >>
  `v IN FDOM G` by fs[FLOOKUP_DEF] >>
  `v IN fn_pv P fn` by
    (drule fmp_stage_prov_support >>
     disch_then (qspec_then `P` mp_tac) >> simp[SUBSET_DEF]) >>
  `~retpc_var fn v` by metis_tac[fmp_pointer_not_retpc] >>
  `?x. FLOOKUP s.vs_vars v = SOME x` by
    (drule dload_frame_prov_defined >> strip_tac >>
     `FLOOKUP s.vs_vars v <> NONE` by metis_tac[lookup_var_def] >>
     Cases_on `FLOOKUP s.vs_vars v` >> fs[]) >>
  `fmp_env_rel sm fn
     (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
       s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx))
     G tn.t_var s t` by
    (qpat_x_assum `fmp_frame_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o SRULE [fmp_frame_rel_at_def, LET_THM]) >>
     qpat_assum `fmp_env_rel sm fn _ G tn.t_var s t` mp_tac >>
     qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
       (fn th => simp[NoAsms, th])) >>
  qpat_x_assum `fmp_env_rel sm fn _ G tn.t_var s t`
    (mp_tac o PURE_REWRITE_RULE [fmp_env_rel_def]) >>
  disch_then (qspecl_then [`v`,`x`] mp_tac) >>
  fs[fmp_value_rel_def, ld_value_agree_def, FLOOKUP_fmp_ld_sites, AllCaseEqs()] >>
  strip_tac >>
  gvs[] >>
  qpat_x_assum `fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp`
    (strip_assume_tac o PURE_REWRITE_RULE [fmp_sites_ok_def]) >>
  qpat_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> 0 < z /\ _`
    (drule_then strip_assume_tac) >>
  first_assum ACCEPT_TAC
QED

Theorem fmp_focus_dalloca_step:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ all_reachable fn /\
  fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn /\
  MEM s.vs_current_bb (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre /\
  (!bb v b z. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
           s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx)) /\
    FLOOKUP G v = SOME (b,z) /\ 0 < z ==> b + z <= w2n s.vs_fmp) /\
  fmp0 <= lo /\ raw0 <= w2n s.vs_fmp /\ floor_seed <= lo /\
  active_inst fn inst s /\ ~s.vs_halted /\ inst.inst_opcode = DALLOCA /\
  dalloca_no_wrap inst s /\
  (!op sz. MEM op inst.inst_operands /\ eval_operand op s = SOME sz ==>
       eval_operand op t = SOME sz) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom eb elo lo
    T fn fn' PG G tn s t (SOME floor_seed) /\
  step_inst k C inst s = r /\ terminates r ==>
  ?s1 t1 sm1 z out size_op sz plus31 mask aligned bb' ai ni mi bi tail.
    r = OK s1 /\ (!k'. fmp_target_run k' C' fn.fn_name t 4 t1) /\
    s1.vs_current_bb = s.vs_current_bb /\ w2n s1.vs_fmp = w2n s.vs_fmp + z /\
    sm1 = (if z = 0 then sm else sm |+ ((w2n s.vs_fmp,z),(lo,inst.inst_id))) /\
    DRESTRICT sm1 {key | FST key < eb} = DRESTRICT sm {key | FST key < eb} /\
    fmp_focus_rel_at infos ctx runner seed D sm1 fmp0 raw0 eom eb elo (lo+z)
      F fn fn' PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1 (SOME floor_seed) /\
    inst.inst_outputs = [out] /\ inst.inst_operands = [size_op] /\
    eval_operand size_op t = SOME sz /\ z = venomLayout$ceil32 (w2n sz) /\
    w2n s.vs_fmp + z < dimword (:256) /\ lo+z < dimword (:256) /\
    lookup_var runner t1 = SOME (n2w (lo+z)) /\
    ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
    EVERY (\v. ~MEM v (fn_ir_vars fn)) [plus31;mask;aligned;runner] /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    DROP t.vs_inst_idx bb'.bb_instructions =
      [mk_inst ai ADD [size_op;Lit 31w] [plus31];
       mk_inst ni NOT [Lit 31w] [mask];
       mk_inst mi AND [Var plus31;Var mask] [aligned];
       mk_inst bi BUMP [Var runner;Var aligned] [out;runner]] ++ tail
Proof
  strip_tac >>
  qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [fmp_focus_rel_at_def, optionTheory.option_case_def]) >>
  drule_all fmp_dalloca_execution_at >> strip_tac >>
  `EVERY (\v. ~MEM v (MAP (\r. r.fr_mark) regions))
    ([plus31;mask;aligned;runner] ++ [out])` by
    (irule fmp_dalloca_erased_retained_marks_fresh >>
     qexistsl_tac [`bb`, `env`, `fn`, `infos`, `inst`, `s`, `st`, `states`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `fmp_stage_lowered infos ctx runner fn fn'` by fs[fmp_frame_rel_at_def] >>
  `step_inst k C inst s = OK s1` by gvs[] >>
  `!v b z. MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
           s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx)) /\
      FLOOKUP G v = SOME (b,z) /\ 0 < z ==> b + z <= w2n s.vs_fmp` by metis_tac[] >>
  qabbrev_tac `sm1 = if z = 0 then sm else
    sm |+ ((w2n s.vs_fmp,z),(lo,inst.inst_id))` >>
  `fmp_frame_rel_at infos ctx runner seed sm1 fmp0 raw0 eb elo (lo+z)
     F fn fn' PG (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
     (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1 /\
   DRESTRICT sm1 {key | FST key < eb} = DRESTRICT sm {key | FST key < eb}` by
    (mp_tac (Q.INST [
       `infos'` |-> `infos`, `ctx'` |-> `ctx`, `runner'` |-> `runner`,
       `frame_seed` |-> `seed`, `eidx` |-> `fmp_erased_index bb.bb_instructions s.vs_inst_idx`,
       `erased` |-> `strip_dalloca_restores fn`, `j` |-> `t.vs_inst_idx+4`,
       `live` |-> `liveness_analyze (strip_dalloca_restores fn)`,
       `m` |-> `~31w`, `p` |-> `sz+31w`, `a` |-> `n2w z`]
       fmp_dalloca_frame_preserve) >>
     impl_tac
     >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[Abbr `sm1`]) >>
     simp[]) >>
  `s1.vs_current_bb = s.vs_current_bb /\
   w2n s1.vs_fmp = w2n s.vs_fmp + z /\
   s1.vs_memory = s.vs_memory /\ t1.vs_memory = t.vs_memory` by
    simp[update_var_def, w2n_n2w] >>
  `lo <= w2n s.vs_fmp` by
    (`lo + z <= w2n s1.vs_fmp` by
       metis_tac[fmpLowerSequenceExecTheory.fmp_frontier_rel_le] >>
     decide_tac) >>
  `s1.vs_fmp = n2w (w2n s.vs_fmp+z)` by simp[update_var_def] >>
  `fmp_sites_ok sm1 fmp0 raw0 (lo+z) s1.vs_fmp /\
   fmp_sites_ok sm1 floor_seed raw0 (lo+z) s1.vs_fmp` by
    (qpat_assum `s1.vs_fmp = _` SUBST1_TAC >> conj_tac >>
     irule fmp_dalloca_sites >> simp[] >> qexistsl_tac [`inst.inst_id`, `sm`] >>
     simp[Abbr `sm1`]) >>
  `ld_memory_agree (fmp_ld_sites sm1) (fmp_memory_ceiling eom (SOME floor_seed))
     (step_taint inst s s1 tn).t_mem s1.vs_memory t1.vs_memory` by
    (mp_tac (Q.INST [`id` |-> `inst.inst_id`,
       `eom` |-> `fmp_memory_ceiling eom (SOME floor_seed)`] fmp_dalloca_memory) >>
     simp[Abbr `sm1`]) >>
  `ld_shared_agree D s1.vs_call_ctx.cc_address (step_taint inst s s1 tn)
     (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1 /\
   s1.vs_returndata = t1.vs_returndata /\ s1.vs_halted = t1.vs_halted` by
    (irule fmp_dalloca_shared_fields >> metis_tac[]) >>
  `lookup_var runner t1 = SOME (n2w (lo+z))` by
    simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  `fmp_focus_rel_at infos ctx runner seed D sm1 fmp0 raw0 eom eb elo (lo+z)
      F fn fn' PG (step_prov PG G inst s1) (step_taint inst s s1 tn)
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1 (SOME floor_seed)` by
    (PURE_REWRITE_TAC [fmp_focus_rel_at_def, optionTheory.option_case_def] >>
     BETA_TAC >>
     PURE_REWRITE_TAC [venom_state_accfupds] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qexistsl [`s1`, `t1`, `sm1`, `z`, `out`, `size_op`, `sz`, `plus31`, `mask`,
    `aligned`, `bb'`, `ai`, `ni`, `mi`, `bi`, `tail`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `sm1`]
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
  strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_source_memory >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ all_reachable fn` by
    fs[o1_fn_shape_def, make_ssa_input_ok_def] >>
  `EVERY wf_function C.ctx_functions` by
    gvs[fmp_stage_ctx_def, o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  drule_all fmp_source_erased_reachable >> strip_tac >>
  drule_all fmp_stage_frame_sites >> strip_tac >>
  `!op sz. MEM op inst.inst_operands /\ eval_operand op s = SOME sz ==>
       eval_operand op t = SOME sz` by
    (rpt strip_tac >> drule_all fmp_dalloca_size_agree >> simp[]) >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [fmp_stage_rel_focus_iff]) >>
  `w2n s.vs_initial_fmp = raw0 /\ fmp_frame_lo fmp0 ts <= lo` by
    fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def] >>
  drule fmp_restore_saved_lower >> strip_tac >>
  `fmp0 <= lo /\ raw0 <= w2n s.vs_fmp` by decide_tac >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
   o1_ctx_shape C /\ o1_pre 3 C C' /\ fmp_free_ctx C /\
   ?names. callee_first names C.ctx_functions` by
    (fs[fmp_stage_ctx_def, o1_inv_def, o1_static_inv_def] >> metis_tac[]) >>
  `?floor_seed. floor = SOME floor_seed /\ floor_seed <= lo` by
    (mp_tac (Q.INST [`snext` |-> `s with vs_inst_idx := SUC s.vs_inst_idx`, `z` |-> `0`]
      fmp_dalloca_locked_floor) >> simp[] >> metis_tac[]) >>
  qpat_x_assum `floor = SOME floor_seed` SUBST_ALL_TAC >>
  `!bb v b z. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
           s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx)) /\
    FLOOKUP G v = SOME (b,z) /\ 0 < z ==> b + z <= w2n s.vs_fmp` by
    (rpt strip_tac >> qpat_assum `!v b z. FLOOKUP G v = SOME (b,z) /\ 0 < z /\ MEM v _ ==> _`
       (drule_then mp_tac) >> simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`eb` |-> `fmp_frame_base raw0 stk`,
    `elo` |-> `fmp_frame_lo fmp0 ts`] fmp_focus_dalloca_step) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `fmp_saved_rel C' sm1 fmp0 raw0 stk ts` by
    (qpat_assum `sm1 = _` SUBST1_TAC >> irule fmp_dalloca_saved >> metis_tac[]) >>
  qabbrev_tac `snext = s1 with vs_inst_idx := SUC s.vs_inst_idx` >>
  `fmp_locked_floor C' fmp0 raw0 fn snext (lo+z) stk ts (SOME floor_seed)` by
    (mp_tac (Q.INST [`snext` |-> `snext`, `floor` |-> `SOME floor_seed`] fmp_dalloca_locked_floor) >>
     simp[Abbr `snext`] >> metis_tac[]) >>
  `w2n s1.vs_fmp - w2n s.vs_fmp = z /\
   ((w2n s1.vs_fmp = w2n s.vs_fmp) <=> (z = 0))` by decide_tac >>
  qexistsl [`s1`, `t1`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  PURE_REWRITE_TAC [fmp_stage_rel_focus_iff] >>
  qexistsl [`fn'`, `SOME floor_seed`, `infos`, `ctx`, `runner`, `seed`] >>
  gvs[Abbr `snext`]
QED
