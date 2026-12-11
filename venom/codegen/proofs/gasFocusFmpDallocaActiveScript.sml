(* Reconstruct the active frame after the concrete DALLOCA expansion. *)
Theory gasFocusFmpDallocaActive
Ancestors
  gasFocusFmpCutSites gasFocusFmpDallocaLedger
  fmpStageFmpStepsDallocaFrame fmpStageFmpStepsLive fmpStageOpFrame
  fmpStageReclaimSound fmpStageRel fmpStageRelWithMarks fmpLowerSequenceExec
  o1LowerDloadRelocationKernel o1PassContract dftContractGas
  fmpSourceErasedPoint fmpStageFmpStepsRetpcErasedLive fmpRestoreEraseShape
  fmpRestoreEraseProps fmpRestoreErase fmpStepStack fmpStepAnalysis fmpStepSupply
  allocaRemapSSA livenessProofs simplifyCfgDefs venomExecProofs contextCodegenRel
  ptrDiscipline venomInst venomState finite_map list words pair

Theorem focus_fmp_dalloca_active_upto:
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  EVERY pre_fmp_syntax_ok C.ctx_functions /\ raw0 = w2n vs.vs_fmp /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
               dalloca_no_wrap inst s) /\
  frame_reachable vs C stk PG G tn fn inst s /\ gas_cut n vs s /\
  wf_function fn /\ ssa_form fn /\ all_reachable fn /\
  active_inst fn inst s /\ inst.inst_opcode = DALLOCA /\ inst.inst_outputs = [out] /\
  step_inst k C inst s = OK s1 /\
  fmp_frame_rel_with_marks sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var s t /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ eb = fmp_frame_base raw0 stk /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_root infos ctx fn = SOME (rl,rp) /\
  ~(s.vs_current_bb = rl /\ s.vs_inst_idx < rp) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  erased = strip_dalloca_restores fn /\
  eidx = fmp_erased_index bb.bb_instructions s.vs_inst_idx /\
  live = liveness_analyze erased /\
  (!v b z. MEM v (live_vars_at live s.vs_current_bb eidx) /\
     FLOOKUP G v = SOME (b,z) /\ 0 < z ==> b+z <= w2n s.vs_fmp) /\
  fmp_base_analyze (fn_insts erased) = SOME env /\
  fmp_reclaim_states infos erased = SOME states /\
  df_at NONE states s.vs_current_bb eidx = SOME st /\
  MAP (\r. r.fr_mark) regions =
    SND (fmp_pop_at infos erased live env (s.vs_current_bb,eidx) inst st) /\
  fmp_ledger_ok (fn_insts fn) env t lo regions /\ EVERY (\r. elo <= r.fr_lo) regions /\
  fmp_ledger_link sm eb lo regions /\ fmp_frame_covers sm env eb lo
    (DRESTRICT G (set (live_vars_at live s.vs_current_bb eidx))) /\
  ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
  EVERY (\v. ~MEM v (fn_ir_vars fn)) [plus31;mask;aligned;runner] /\
  w2n s.vs_fmp + z < dimword (:256) /\ lo+z < dimword (:256) /\
  s1 = update_var out s.vs_fmp (s with vs_fmp := n2w (w2n s.vs_fmp+z)) /\
  t1 = (update_var runner (n2w (lo+z))
    (update_var out (n2w lo) (update_var aligned (n2w z)
      (update_var mask (~31w) (update_var plus31 (sz+31w) t)))))
    with vs_inst_idx := j /\
  j = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb bb.bb_instructions (SUC s.vs_inst_idx) /\
  sm1 = (if z=0 then sm else sm |+ ((w2n s.vs_fmp,z),(lo,inst.inst_id))) ==>
  fmp_frame_rel_with_marks sm1 fmp0 raw0 eb elo (lo+z) F fn fn' PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1
Proof
  strip_tac >>
  drule_all lowerDloadPtrRawReachableTheory.frame_reachable_raw_certificate >>
  strip_tac >>
  `fn_inst_wf fn` by fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `pre_fmp_syntax_ok fn` by fs[EVERY_MEM] >>
  `fn.fn_fmp_signature = NONE` by
    (qpat_assum `fmp_stage_root infos ctx fn = SOME _`
       (mp_tac o SRULE [fmp_stage_root_def, AllCaseEqs()]) >>
     rpt strip_tac >> gvs[]) >>
  `EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  drule_all fmp_source_erased_reachable >> strip_tac >>
  drule_all fmp_source_erased_active >>
  disch_then (qx_choose_then `raw_block` (qx_choose_then `eblk` strip_assume_tac)) >>
  `raw_block = bb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `raw_block = bb` SUBST_ALL_TAC >>
  `inst.inst_opcode <> SETFMP` by simp[] >>
  qpat_x_assum `inst.inst_opcode <> SETFMP ==> _` (drule_then strip_assume_tac) >>
  `MEM eblk erased.fn_blocks /\ eblk.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_member_label] >>
  `wf_function erased /\ ssa_form erased /\ all_reachable erased` by
    metis_tac[source_sites_erased_static] >>
  `df_at NONE states eblk.bb_label eidx = SOME st` by
    (qpat_assum `eblk.bb_label = s.vs_current_bb` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `eblk.bb_instructions = FILTER _ _` kall_tac >>
  `eidx < LENGTH eblk.bb_instructions /\ EL eidx eblk.bb_instructions = inst` by
    (qpat_assum `eidx = _` SUBST1_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `~MEM out st.frs_stack` by
    (irule fmp_stage_out_not_kept >>
     qexistsl [`eblk`, `erased`, `infos`, `eidx`, `states`] >> fs[]) >>
  `EVERY (\v. fmp_dalloca_output erased v /\ v <> out) st.frs_stack` by
    (drule_all fmp_reclaim_states_stack >> simp[EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\v. fmp_dalloca_output erased v /\ v <> out)
     (MAP (\r. r.fr_mark) regions)` by
    (qpat_assum `MAP _ regions = _` (once_rewrite_tac o single) >>
     irule (cj 2 fmp_pop_at_every) >> first_assum ACCEPT_TAC) >>
  `!v. fmp_dalloca_output erased v ==> MEM v (fn_ir_vars fn)` by
    (rpt strip_tac >> irule fmp_strip_ir_vars_subset >>
     fs[fmp_dalloca_output_def, fn_ir_vars_member, fn_insts_def, fn_insts_blocks_MEM] >>
     metis_tac[]) >>
  `EVERY (\v. ~MEM v (MAP (\r. r.fr_mark) regions)) [plus31;mask;aligned;runner;out]` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  mp_tac (SIMP_RULE bool_ss [COND_CLAUSES] (Q.INST [
    `marked` |-> `T`, `tn` |-> `tn`, `t` |-> `t`, `t1` |-> `t1`,
    `p` |-> `sz + 31w`, `m` |-> `~31w`, `a` |-> `n2w z : 256 word`]
      fmp_dalloca_frame_at_core)) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE fs[])) >>
  fs[]
QED
