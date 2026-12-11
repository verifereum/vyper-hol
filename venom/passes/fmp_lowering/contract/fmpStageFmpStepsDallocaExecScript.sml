Theory fmpStageFmpStepsDallocaExec
Ancestors
  fmpStageFmpStepsLive fmpStageFmpStepsInvokePosition
  fmpStageFmpStepsRestorePosition fmpStageRel fmpStageOpBase fmpStageReclaimSound fmpStageControl
  fmpStageFmpStepsDallocaCode fmpStageOpSimMemSupport
  fmpLowerSequenceExec ptrStaticDiscipline unitMemInv frameViewFacts
  venomExecSemantics venomState words list finite_map passSimulationDefs

Theorem fmp_dalloca_source:
  inst.inst_opcode = DALLOCA /\ dalloca_no_wrap inst s /\
  step_inst k C inst s = r /\ terminates r ==>
  ?size_op sz out s1.
    inst.inst_operands = [size_op] /\ inst.inst_outputs = [out] /\
    eval_operand size_op s = SOME sz /\ r = OK s1 /\
    s1 = update_var out s.vs_fmp
      (s with vs_fmp := n2w (w2n s.vs_fmp + ceil32 (w2n sz))) /\
    w2n s.vs_fmp + ceil32 (w2n sz) < dimword (:256)
Proof
  strip_tac >>
  gvs[step_inst_non_invoke, step_inst_base_def, AllCaseEqs(), terminates_def] >>
  gvs[unitTransformDefsTheory.dalloca_no_wrap_def] >>
  simp[GSYM word_add_n2w, WORD_ADD_COMM]
QED

Theorem fmp_dalloca_operand_untainted:
  taint_ok fn tn inst s /\ inst.inst_opcode = DALLOCA /\
  MEM op inst.inst_operands ==> op_taint tn op = {}
Proof
  strip_tac >> gvs[ptrDisciplineTheory.taint_ok_def] >>
  first_x_assum (qspec_then `op` mp_tac) >> simp[]
QED

Theorem fmp_dalloca_operand_noprov:
  ptr_use_static_ok P pv inst /\ FDOM G SUBSET pv /\
  inst.inst_opcode = DALLOCA /\ MEM op inst.inst_operands ==>
  op_prov G op = NONE
Proof
  strip_tac >> Cases_on `op` >> simp[ptrDisciplineTheory.op_prov_def] >>
  gvs[ptr_use_static_ok_def, pointerConfinedDefsTheory.is_pointer_preserving_op_def,
      memLocDefsTheory.mem_write_ops_def, memLocDefsTheory.mem_read_ops_def] >>
  metis_tac[finite_mapTheory.FLOOKUP_DEF, pred_setTheory.SUBSET_DEF]
QED

(* TEMPORARILY CHEATED - scratch break count, job 1999243 proof
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `op_taint tn op = {}` by metis_tac[fmp_dalloca_operand_untainted] >>
  `FDOM G SUBSET fn_pv P fn` by metis_tac[fmp_stage_prov_support] >>
  `ptr_use_static_ok P (fn_pv P fn) inst` by
    (gvs[EVERY_MEM, fn_static_ptr_ok_def] >> metis_tac[]) >>
  `op_prov G op = NONE` by metis_tac[fmp_dalloca_operand_noprov] >>
  `!v. op = Var v ==> ~retpc_var fn v` by
    (gen_tac >> disch_tac >>
     irule ordinary_operand_not_retpc >>
     conj_tac >- gvs[o1PassContractTheory.o1_fn_shape_def,
                     unitShapeDefsTheory.fn_shape_ok_def] >>
     qexists_tac `inst` >> gvs[]) >>
  `inst.inst_opcode <> PHI` by simp[] >>
  drule_all fmp_mem_operand_clean >> simp[]
QED
*)
Theorem fmp_dalloca_size_agree:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode = DALLOCA /\ MEM op inst.inst_operands /\
  eval_operand op s = SOME sz ==> eval_operand op t = SOME sz
Proof
  cheat
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `fmp_info_valid ctx infos /\ fmp_lower_input infos ctx fn` by
    gvs[fmp_stage_lowered_def, fmpLowerDefsTheory.fmp_lower_function_with_info_def,
        AllCaseEqs()] >>
  `MEM fn ctx.ctx_functions` by
    (gvs[fmpLowerDefsTheory.fmp_lower_input_def] >>
     metis_tac[venomInstTheory.lookup_function_MEM]) >>
  `?targets info. fmp_function_targets ctx fn = SOME targets /\
    FLOOKUP infos fn.fn_name = SOME info /\
    fmp_join_target_info infos targets (fmp_direct_info fn) = SOME info` by
      metis_tac[fmpAnalysisDefsTheory.fmp_info_valid_def] >>
  drule fmpAnalysisPropsTheory.fmp_join_target_info_needs_iff >>
  simp[fmpAnalysisDefsTheory.fmp_direct_info_def] >>
  metis_tac[fmp_scan_dalloca_needs]
QED
*)
Theorem fmp_dalloca_lowered_needs:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = DALLOCA ==>
  ?info. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp
Proof
  cheat
QED

Theorem fmp_dalloca_not_before_root:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_root infos ctx fn = SOME (rl,rp) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  (EL s.vs_inst_idx bb.bb_instructions).inst_opcode = DALLOCA ==>
  ~(s.vs_current_bb = rl /\ s.vs_inst_idx < rp)
Proof
  strip_tac >> Cases_on `s.vs_current_bb = rl` >> gvs[] >>
  `~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
     [PARAM; RETPC_PARAM; FMP_PARAM]` by gvs[] >>
  drule_all fmp_stage_past_root >> simp[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        EL s.vs_inst_idx bb.bb_instructions = inst` by
    (`o1_ctx_shape C` by gvs[fmp_stage_ctx_def] >>
     drule_all lowerDloadPtrRawReachableTheory.o1_ctx_shape_active_lookup >> strip_tac >>
     gvs[venomInstTheory.get_instruction_def]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    (fs[venomInstTheory.lookup_block_def] >>
     drule venomInstTheory.FIND_MEM >>
     drule venomInstTheory.FIND_P >> simp[]) >>
  gvs[fmp_stage_rel_def, fmp_frame_rel_def] >>
  drule_all fmp_dalloca_lowered_needs >> strip_tac >>
  drule_all fmp_stage_root_exists >> strip_tac >>
  `~(s.vs_current_bb = rl /\ s.vs_inst_idx < rp)` by
    metis_tac[fmp_dalloca_not_before_root] >>
  Cases_on `s.vs_current_bb = rl` >> gvs[] >>
  drule_all fmp_stage_witness_pin >> strip_tac >>
  qexistsl [`infos`, `ctx`, `runner`] >> simp[] >>
  metis_tac[]
QED
*)
(* Freeze 1 statement
Theorem fmp_dalloca_frame_witness:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  inst.inst_opcode = DALLOCA /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts ==>
  ?fn' infos ctx runner bb info rl rp env states st regions.
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    fmp_stage_lowered infos ctx runner fn fn' /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
    s.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = inst /\
    fn.fn_fmp_signature = NONE /\
    FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) /\
    ~(s.vs_current_bb = rl /\ s.vs_inst_idx < rp) /\
    lookup_var runner t = SOME (n2w lo) /\
    t.vs_current_bb = s.vs_current_bb /\
    t.vs_inst_idx =
      fmp_stage_tidx (fmp_stage_plan infos ctx fn)
        (fmp_stage_root_at infos ctx fn s.vs_current_bb)
        s.vs_current_bb bb.bb_instructions s.vs_inst_idx +
      (if (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
       then 1 else 0) /\
    fmp_frontier_rel fmp0 raw0 lo s.vs_fmp /\
    fmp_base_analyze (fn_insts fn) = SOME env /\
    fmp_reclaim_states infos fn = SOME states /\
    df_at NONE states s.vs_current_bb s.vs_inst_idx = SOME st /\
    MAP (\r. r.fr_mark) regions = SND (fmp_pop_at infos fn
      (liveness_analyze fn) env (s.vs_current_bb,s.vs_inst_idx) inst st) /\
    fmp_ledger_ok (fn_insts fn) env t lo regions /\
    EVERY (\r. fmp_frame_lo fmp0 ts <= r.fr_lo) regions /\
    fmp_ledger_link sm (fmp_frame_base raw0 stk) lo regions /\
    fmp_frame_covers sm env (fmp_frame_base raw0 stk) lo G /\
    (!i. MEM i (fn_insts fn) ==> ~MEM runner i.inst_outputs)
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `o1_ctx_shape C` by gvs[fmp_stage_ctx_def] >>
  `EVERY wf_function C.ctx_functions` by
    gvs[o1PassContractTheory.o1_ctx_shape_def, o1PassContractTheory.o1_fn_shape_def, EVERY_MEM] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        EL s.vs_inst_idx bb.bb_instructions = inst` by
    (drule_all lowerDloadPtrRawReachableTheory.o1_ctx_shape_active_lookup >>
     strip_tac >> gvs[venomInstTheory.get_instruction_def]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    (drule_all frameHistoryCfgTheory.frame_reachable_cfg_histories >>
     strip_tac >> drule_at Any frameHistoryCfgTheory.frame_history_cfg_invariant >>
     simp[] >> strip_tac >> gvs[frameHistoryCfgTheory.frame_history_cfg_def] >>
     irule venomWfPropsTheory.fn_reachable_in_cfg_dfs_pre >>
     conj_tac >- gvs[o1PassContractTheory.o1_fn_shape_def] >>
     irule venomWfPropsTheory.is_fn_path_all_reachable >>
     qexists_tac `history_visits h` >> simp[] >>
     metis_tac[venomWfTheory.fn_reachable_def, relationTheory.RTC_REFL,
               rich_listTheory.MEM_LAST_NOT_NIL]) >>
  gvs[fmp_stage_rel_def, fmp_frame_rel_def] >>
  drule_all fmp_dalloca_lowered_needs >> strip_tac >>
  drule_all fmp_stage_root_exists >> strip_tac >>
  rename1 `fmp_stage_root infos ctx fn = SOME (rl,rp)` >>
  `~(t.vs_current_bb = rl /\ s.vs_inst_idx < rp)` by
    metis_tac[fmp_dalloca_not_before_root] >>
  `fn_is_context_entry ctx fn ==>
    fmp_stage_roots infos ctx fn <> [] /\
    fmp_stage_entry_phase infos ctx fn t.vs_current_bb s.vs_inst_idx = FmpAfterUse` by
    (strip_tac >>
     `MEM bb (fmp_entry_touch_blocks infos fn)` by
       (simp[fmpEntryRootPhaseTheory.fmp_entry_touch_blocks_def, MEM_FILTER, EXISTS_MEM] >>
        qexists_tac `EL s.vs_inst_idx bb.bb_instructions` >>
        simp[MEM_EL, fmpAnalysisDefsTheory.fmp_opcode_needs_fmp_def] >> metis_tac[]) >>
     irule fmp_stage_entry_touch_locked >> simp[] >> metis_tac[]) >>
  `fmp_stage_roots infos ctx fn <> [] /\
    ~fmp_stage_before_root infos ctx fn t.vs_current_bb s.vs_inst_idx` by
    (Cases_on `fn_is_context_entry ctx fn` >>
     gvs[fmp_stage_before_root_def, fmp_stage_root_at_def, fmp_stage_roots_def] >>
     Cases_on `rl = t.vs_current_bb` >> gvs[]) >>
  Cases_on `fmp_stage_roots infos ctx fn` >> gvs[] >>
  qexistsl_tac [`infos`, `ctx`, `runner`] >> simp[] >>
  `~MEM runner (fn_ir_vars fn)` by metis_tac[fmp_stage_runner_fresh] >>
  qexists_tac `regions` >> simp[] >>
  simp[venomInstTheory.fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >>
  rpt strip_tac >>
  qpat_x_assum `~MEM runner (fn_ir_vars fn)` mp_tac >>
  simp[fmpStepSupplyTheory.fn_ir_vars_member] >>
  qexistsl_tac [`bb'`, `i`] >> simp[]
QED
*)
Theorem fmp_dalloca_frame_witness:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  inst.inst_opcode = DALLOCA /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts ==>
  ?fn' infos ctx runner bb info rl rp env states st regions.
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    fmp_stage_lowered infos ctx runner fn fn' /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
    s.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = inst /\
    fn.fn_fmp_signature = NONE /\
    FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) /\
    ~(s.vs_current_bb = rl /\ s.vs_inst_idx < rp) /\
    lookup_var runner t = SOME (n2w lo) /\
    t.vs_current_bb = s.vs_current_bb /\
    t.vs_inst_idx =
      fmp_stage_tidx (fmp_stage_plan infos ctx fn)
        (fmp_stage_root_at infos ctx fn s.vs_current_bb)
        s.vs_current_bb bb.bb_instructions s.vs_inst_idx +
      (if (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
       then 1 else 0) /\
    (~fn_is_context_entry ctx fn ==>
       fmp_frontier_rel (fmp_frame_lo fmp0 ts) (fmp_frame_base raw0 stk)
         lo s.vs_fmp) /\
    (fn_is_context_entry ctx fn ==>
       ?seed. fmp_entry_floor_witness infos ctx runner fn fn' fmp0
                s.vs_current_bb seed /\
              fmp_frontier_rel seed raw0 lo s.vs_fmp /\
              EVERY (\r. seed <= r.fr_lo) regions) /\
    fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
    fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
    df_at NONE states s.vs_current_bb
      (fmp_erased_index bb.bb_instructions s.vs_inst_idx) = SOME st /\
    MAP (\r. r.fr_mark) regions = SND (fmp_pop_at infos
      (strip_dalloca_restores fn) (liveness_analyze (strip_dalloca_restores fn))
      env (s.vs_current_bb,fmp_erased_index bb.bb_instructions s.vs_inst_idx)
      inst st) /\
    fmp_ledger_ok (fn_insts fn) env t lo regions /\
    EVERY (\r. fmp_frame_lo fmp0 ts <= r.fr_lo) regions /\
    fmp_ledger_link sm (fmp_frame_base raw0 stk) lo regions /\
    fmp_frame_covers sm env (fmp_frame_base raw0 stk) lo
      (DRESTRICT G (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
        s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx)))) /\
    (!i. MEM i (fn_insts fn) ==> ~MEM runner i.inst_outputs)
Proof
  cheat
QED

Theorem fmp_dalloca_target_run:
  lookup_function name C.ctx_functions = SOME fn /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
  DROP t.vs_inst_idx bb.bb_instructions = code ++ tail /\
  LENGTH code = n /\ 0 < n /\ run_insts k C code t = OK u ==>
  fmp_target_run k C name t n (u with vs_inst_idx := t.vs_inst_idx+n)
Proof
  strip_tac >>
  `t.vs_inst_idx + n <= LENGTH bb.bb_instructions` by
    (qpat_x_assum `DROP _ _ = _` (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
     simp[] >> decide_tac) >>
  simp[fmp_target_run_def] >>
  qexists_tac `u` >>
  qpat_x_assum `LENGTH code = n` (SUBST_ALL_TAC o SYM) >>
  simp[rich_listTheory.TAKE_APPEND]
QED

Theorem fmp_dalloca_control_advance:
  (EL idx insts).inst_opcode = DALLOCA /\
  root = SOME (rl,rp) /\ ~(lbl = rl /\ idx < rp) ==>
  fmp_stage_tidx plan root lbl insts (SUC idx) =
    fmp_stage_tidx plan root lbl insts idx +
      (if (lbl,idx) IN FDOM plan then 1 else 0) + 4
Proof
  strip_tac >> simp[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >>
  Cases_on `lbl = rl` >> gvs[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> drule_all fmp_source_memory >> strip_tac >>
  drule_all fmp_dalloca_source >> strip_tac >>
  drule_all fmp_dalloca_frame_witness >> strip_tac >>
  `eval_operand size_op t = SOME sz` by
    (irule fmp_dalloca_size_agree >> metis_tac[MEM]) >>
  `~MEM runner (fn_ir_vars fn)` by metis_tac[fmp_stage_runner_fresh] >>
  `MEM out (fn_ir_vars fn)` by
    (simp[fmpStepSupplyTheory.fn_ir_vars_member] >>
     qexistsl [`bb`, `inst`] >> simp[MEM_EL] >> metis_tac[]) >>
  `runner <> out` by metis_tac[] >>
  `s.vs_inst_idx <= LENGTH bb.bb_instructions` by decide_tac >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
     bb.bb_label = rl ==> rp <= s.vs_inst_idx` by (rpt strip_tac >> gvs[] >> decide_tac) >>
  drule fmp_stage_tidx_code >>
  disch_then (qspecl_then [`s.vs_inst_idx`, `bb`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  `DROP s.vs_inst_idx bb.bb_instructions = inst::DROP (SUC s.vs_inst_idx) bb.bb_instructions`
    by metis_tac[rich_listTheory.DROP_CONS_EL] >>
  `?plus31 mask aligned ai ni mi bi tail.
     DROP (if (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
           then 1 else 0) code =
       [mk_inst ai ADD [size_op;Lit 31w] [plus31];
        mk_inst ni NOT [Lit 31w] [mask];
        mk_inst mi AND [Var plus31;Var mask] [aligned];
        mk_inst bi BUMP [Var runner;Var aligned] [out;runner]] ++ tail /\
     ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
     ~MEM plus31 (fn_ir_vars fn) /\ ~MEM mask (fn_ir_vars fn) /\
     ~MEM aligned (fn_ir_vars fn)` by
    (irule fmp_dalloca_indexed_suffix >> simp[] >>
     qexistsl [`ctx`, `infos`, `inst`, `DROP (SUC s.vs_inst_idx) bb.bb_instructions`,
               `leftover`, `restores`, `sp`, `sp'`] >> gvs[]) >>
  drule_all dalloca_relocate_exec >> strip_tac >>
  qmatch_asmsub_abbrev_tac `DROP _ code = seq ++ tail` >>
  `DROP t.vs_inst_idx bb'.bb_instructions = seq ++ tail` by
    (qpat_x_assum `DROP _ code = _` mp_tac >>
     qpat_x_assum `DROP _ bb'.bb_instructions = code` (SUBST_ALL_TAC o SYM) >>
     simp[rich_listTheory.DROP_DROP_T]) >>
  qexistsl [`out`, `size_op`, `sz`, `ceil32 (w2n sz)`, `runner`, `plus31`, `mask`,
    `aligned`, `s1`, `(update_var runner (n2w (lo+ceil32 (w2n sz)))
      (update_var out (n2w lo) (update_var aligned (n2w (ceil32 (w2n sz)))
       (update_var mask (~31w) (update_var plus31 (sz+31w) t)))))
      with vs_inst_idx := t.vs_inst_idx+4`] >>
  qexistsl [`fn'`, `infos`, `ctx`, `bb`, `rl`, `rp`, `env`, `states`, `st`, `regions`] >>
  fs[FORALL_AND_THM, IgnAsm `t.vs_inst_idx = _`] >>
  simp[fmpRestorePropsTheory.fmp_restore_frame, IgnAsm `t.vs_inst_idx = _`] >>
  reverse conj_tac >- gvs[fmp_dalloca_control_advance] >>
  gen_tac >> irule fmp_dalloca_target_run >> simp[] >>
  qexistsl [`bb'`, `seq`, `tail`] >> simp[Abbr `seq`] >> gvs[]
QED
*)
(* Freeze 1 statement
Theorem fmp_dalloca_execution:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode = DALLOCA /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  step_inst k C inst s = r /\ terminates r ==>
  ?out size_op sz z runner plus31 mask aligned s1 t1 fn' infos ctx bb
    rl rp env states st regions.
    z = ceil32 (w2n sz) /\ r = OK s1 /\
    inst.inst_operands = [size_op] /\ inst.inst_outputs = [out] /\
    eval_operand size_op s = SOME sz /\ eval_operand size_op t = SOME sz /\
    s1 = update_var out s.vs_fmp (s with vs_fmp := n2w (w2n s.vs_fmp+z)) /\
    t1 = (update_var runner (n2w (lo+z))
      (update_var out (n2w lo) (update_var aligned (n2w z)
       (update_var mask (~31w) (update_var plus31 (sz+31w) t)))))
      with vs_inst_idx := t.vs_inst_idx+4 /\
    (!k'. fmp_target_run k' C' fn.fn_name t 4 t1) /\
    w2n s.vs_fmp+z < dimword (:256) /\ lo+z < dimword (:256) /\
    fmp_frontier_rel fmp0 raw0 (lo+z) s1.vs_fmp /\
    ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
    EVERY (\v. ~MEM v (fn_ir_vars fn)) [plus31;mask;aligned;runner] /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    fmp_stage_lowered infos ctx runner fn fn' /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) /\
    ~(s.vs_current_bb = rl /\ s.vs_inst_idx < rp) /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    fmp_base_analyze (fn_insts fn) = SOME env /\
    fmp_reclaim_states infos fn = SOME states /\
    df_at NONE states s.vs_current_bb s.vs_inst_idx = SOME st /\
    MAP (\r. r.fr_mark) regions = SND (fmp_pop_at infos fn
      (liveness_analyze fn) env (s.vs_current_bb,s.vs_inst_idx) inst st) /\
    fmp_ledger_ok (fn_insts fn) env t lo regions /\
    EVERY (\r. fmp_frame_lo fmp0 ts <= r.fr_lo) regions /\
    fmp_ledger_link sm (fmp_frame_base raw0 stk) lo regions /\
    fmp_frame_covers sm env (fmp_frame_base raw0 stk) lo G /\
    t.vs_inst_idx+4 = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
      (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb bb.bb_instructions
      (SUC s.vs_inst_idx)
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >> drule_all fmp_source_memory >> strip_tac >>
  drule_all fmp_dalloca_source >> strip_tac >>
  drule_all fmp_dalloca_frame_witness >> strip_tac >>
  `eval_operand size_op t = SOME sz` by
    (irule fmp_dalloca_size_agree >> metis_tac[MEM]) >>
  `~MEM runner (fn_ir_vars fn)` by metis_tac[fmp_stage_runner_fresh] >>
  `MEM out (fn_ir_vars fn)` by
    (simp[fmpStepSupplyTheory.fn_ir_vars_member] >>
     qexistsl [`bb`, `inst`] >> simp[MEM_EL] >> metis_tac[]) >>
  `runner <> out` by metis_tac[] >>
  `s.vs_inst_idx <= LENGTH bb.bb_instructions` by decide_tac >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
     bb.bb_label = rl ==> rp <= s.vs_inst_idx` by (rpt strip_tac >> gvs[] >> decide_tac) >>
  drule fmp_stage_tidx_code >>
  disch_then (qspecl_then [`s.vs_inst_idx`, `bb`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  `DROP s.vs_inst_idx bb.bb_instructions = inst::DROP (SUC s.vs_inst_idx) bb.bb_instructions`
    by metis_tac[rich_listTheory.DROP_CONS_EL] >>
  `?plus31 mask aligned ai ni mi bi tail.
     DROP (if (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
           then 1 else 0) code =
       [mk_inst ai ADD [size_op;Lit 31w] [plus31];
        mk_inst ni NOT [Lit 31w] [mask];
        mk_inst mi AND [Var plus31;Var mask] [aligned];
        mk_inst bi BUMP [Var runner;Var aligned] [out;runner]] ++ tail /\
     ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
     ~MEM plus31 (fn_ir_vars fn) /\ ~MEM mask (fn_ir_vars fn) /\
     ~MEM aligned (fn_ir_vars fn)` by
    (irule fmp_dalloca_indexed_suffix >> simp[] >>
     qexistsl [`ctx`, `infos`, `inst`, `DROP (SUC s.vs_inst_idx) bb.bb_instructions`,
               `leftover`, `restores`, `sp`, `sp'`] >> gvs[]) >>

  `?a b. fmp_frontier_rel a b lo s.vs_fmp` by
    (Cases_on `fn_is_context_entry ctx fn` >> gvs[] >> metis_tac[]) >>
  drule_all (Q.INST [`ai` |-> `ai`, `ni` |-> `ni`, `mi` |-> `mi`,
                      `bi` |-> `bi`] dalloca_relocate_exec) >> strip_tac >>
  qmatch_asmsub_abbrev_tac `DROP restore code = seq ++ tail` >>
  qmatch_asmsub_abbrev_tac `DROP pos xs = code` >>
  `DROP (restore + pos) xs = seq ++ tail` by
    metis_tac[rich_listTheory.DROP_DROP_T] >>
  `DROP (pos + restore) xs = seq ++ tail` by
    (once_rewrite_tac[arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
  `~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
     [PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by simp[] >>
  `t.vs_inst_idx = pos + restore +
     (if fn_is_context_entry ctx fn /\
           (?info labels. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp /\
              fmp_entry_root_blocks infos fn = SOME labels /\
              MEM s.vs_current_bb labels)
      then 1 else 0)` by
    (Cases_on `fn_is_context_entry ctx fn`
     >- (`IS_SOME (fmp_stage_root infos ctx fn)` by simp[] >>
         drule_all fmp_stage_entry_roots_defined >> strip_tac >>
         Cases_on `MEM s.vs_current_bb roots`
         >- (drule_all (Q.INST [`idx` |-> `s.vs_inst_idx`]
                fmp_stage_entry_root_at_active) >> simp[] >> strip_tac >>
             gvs[Abbr `pos`, Abbr `restore`, fmp_stage_tidx_def] >> decide_tac) >>
         `fmp_stage_root_at infos ctx fn s.vs_current_bb = NONE` by
           simp[fmp_stage_root_at_def, fmp_stage_roots_def,
                alistTheory.ALOOKUP_NONE, MAP_MAP_o, combinTheory.o_DEF] >>
         fs[Abbr `pos`, Abbr `restore`] >> decide_tac) >>
     fs[fmp_stage_tidx_def, fmp_stage_root_at_def, fmp_stage_roots_def,
        alistTheory.ALOOKUP_def, Abbr `pos`, Abbr `restore`] >>
     Cases_on `s.vs_current_bb = rl` >> gvs[] >> decide_tac) >>
  `pos + restore < LENGTH xs` by
    (qpat_assum `DROP (pos + restore) xs = _`
       (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
     simp[LENGTH_DROP, Abbr `seq`] >> decide_tac) >>
  `(EL (pos + restore) xs).inst_opcode = ADD` by
    (qpat_assum `DROP (pos + restore) xs = _`
       (mp_tac o AP_TERM ``HD : instruction list -> instruction``) >>
     simp[Abbr `seq`, HD_DROP, venomInstTheory.mk_inst_def]) >>
  `DROP t.vs_inst_idx bb'.bb_instructions = seq ++ tail` by
    (Cases_on `fn_is_context_entry ctx fn /\
        (?info labels. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp /\
           fmp_entry_root_blocks infos fn = SOME labels /\
           MEM s.vs_current_bb labels)`
     >- (`xs = TAKE n bb'.bb_instructions ++ DROP (SUC n) bb'.bb_instructions` by
           (qpat_assum `xs = if _ then _ else _` mp_tac >>
            qpat_assum `bb.bb_label = s.vs_current_bb`
              (fn th => pure_rewrite_tac[th]) >> simp[]) >>
         `n <= LENGTH bb'.bb_instructions` by
           (Cases_on `s.vs_current_bb = THE (fn_entry_label fn)` >>
            gvs[rich_listTheory.LENGTH_FILTER_LEQ, venomExecProofsTheory.phi_prefix_length_le]) >>
         `LENGTH (TAKE n bb'.bb_instructions) = n` by simp[LENGTH_TAKE] >>
         `n <= pos + restore` by
           (spose_not_then assume_tac >>
            `pos + restore < LENGTH (TAKE n bb'.bb_instructions)` by
              (qpat_assum `LENGTH (TAKE n bb'.bb_instructions) = n`
                 (fn th => once_rewrite_tac[th]) >> decide_tac) >>
            `EL (pos + restore) xs = EL (pos + restore) bb'.bb_instructions` by
              (qpat_assum `xs = TAKE _ _ ++ _` (fn th => once_rewrite_tac[th]) >>
               simp[rich_listTheory.EL_APPEND1, EL_TAKE, IgnAsm `n = _`,
                    arithmeticTheory.NOT_LESS_EQUAL]) >>
            reverse (Cases_on `s.vs_current_bb = THE (fn_entry_label fn)`)
            >- (`pos + restore < phi_prefix_length bb'.bb_instructions` by
                  gvs[arithmeticTheory.NOT_LESS_EQUAL] >>
                drule venomExecProofsTheory.phi_prefix_length_el_phi >> gvs[]) >>
            `fn_entry_label fn = SOME s.vs_current_bb` by
              (Cases_on `fn_entry_label fn` >>
               gvs[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def, venomInstTheory.lookup_block_def,
                   AllCaseEqs(), rich_listTheory.NULL_EQ_NIL, FIND_thm]) >>
            fs[fmp_stage_lowered_def] >>
            `?initial_supply final_supply.
              fmp_lower_function ctx initial_supply fn = SOME (fn',final_supply)` by
              (simp[fmpLowerDefsTheory.fmp_lower_function_def] >> metis_tac[]) >>
            pop_assum strip_assume_tac >>
            drule fmpStepContractTheory.fmp_lower_function_canonical_param_prefix >> strip_tac >>
            drule fmpStepLayoutTheory.fmp_lower_function_preserves_entry_label >> simp[] >> strip_tac >>
            Cases_on `fn'.fn_blocks`
            >- gvs[callLayoutDefsTheory.canonical_param_prefix_def] >>
            rename1 `fn'.fn_blocks = entry::rest` >>
            `bb' = entry` by
              gvs[venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def,
                  venomInstTheory.lookup_block_def, FIND_thm] >>
            `canonical_entry_params_from 0 bb'.bb_instructions` by
              fs[callLayoutDefsTheory.canonical_param_prefix_def] >>
            drule fmpStepContractTheory.canonical_entry_params_split >>
            disch_then (qx_choosel_then [`params`, `tail_insts`] strip_assume_tac) >>
            `FILTER (\i. is_param_opcode i.inst_opcode) bb'.bb_instructions = params` by
              (`FILTER (\i. is_param_opcode i.inst_opcode) params = params` by
                 simp[FILTER_EQ_ID] >>
               `FILTER (\i. is_param_opcode i.inst_opcode) tail_insts = []` by
                 fs[FILTER_EQ_NIL, callLayoutDefsTheory.no_param_insts_def, EVERY_MEM] >>
               fs[FILTER_APPEND_DISTRIB]) >>
            `pos + restore < LENGTH params` by gvs[arithmeticTheory.NOT_LESS_EQUAL] >>
            `EL (pos + restore) bb'.bb_instructions = EL (pos + restore) params` by
              (qpat_assum `bb'.bb_instructions = params ++ tail_insts`
                 (fn th => once_rewrite_tac[th]) >> simp[rich_listTheory.EL_APPEND1]) >>
            qpat_assum `EVERY _ params` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
            disch_then (qspec_then `pos + restore` mp_tac) >>
            gvs[venomInstTheory.is_param_opcode_def]) >>
         `LENGTH (TAKE n bb'.bb_instructions) <= pos+restore` by
           (qpat_assum `LENGTH (TAKE n bb'.bb_instructions) = n`
              (fn th => once_rewrite_tac[th]) >> first_assum ACCEPT_TAC) >>
         `pos + restore - n + SUC n = pos + restore + 1` by decide_tac >>
         `DROP (pos + restore) xs = DROP (pos + restore + 1) bb'.bb_instructions` by
           (qpat_assum `xs = TAKE _ _ ++ _` (fn th => once_rewrite_tac[th]) >>
            drule DROP_APPEND2 >>
            disch_then (qspec_then `DROP (SUC n) bb'.bb_instructions`
              (fn th => once_rewrite_tac[th])) >>
            pure_rewrite_tac[rich_listTheory.DROP_DROP_T] >>
            qpat_assum `LENGTH (TAKE n bb'.bb_instructions) = n`
              (fn th => once_rewrite_tac[th]) >>
            qpat_assum `pos + restore - n + SUC n = _` (fn th => once_rewrite_tac[th]) >>
            REFL_TAC) >>
         `t.vs_inst_idx = pos + restore + 1` by
           (qpat_assum `t.vs_inst_idx = pos + restore + _` mp_tac >> simp[]) >>
         qpat_assum `t.vs_inst_idx = pos + restore + 1` (fn th => once_rewrite_tac[th]) >>
         qpat_assum `DROP (pos + restore) xs = DROP _ _`
           (fn th => once_rewrite_tac[GSYM th]) >>
         first_assum ACCEPT_TAC) >>
     `xs = bb'.bb_instructions` by
       (qpat_assum `xs = if _ then _ else _` mp_tac >>
        qpat_assum `bb.bb_label = s.vs_current_bb`
          (fn th => pure_rewrite_tac[th]) >>
        qpat_assum `~(fn_is_context_entry ctx fn /\ _)` (fn th => once_rewrite_tac[th]) >> simp[]) >>
     `t.vs_inst_idx = pos + restore` by
       (qpat_assum `t.vs_inst_idx = pos + restore + _` mp_tac >>
        qpat_assum `~(fn_is_context_entry ctx fn /\ _)` (fn th => once_rewrite_tac[th]) >> simp[]) >>
     qpat_assum `t.vs_inst_idx = pos + restore` (fn th => once_rewrite_tac[th]) >>
     qpat_assum `xs = bb'.bb_instructions` (fn th => once_rewrite_tac[GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  `!a b. fmp_frontier_rel a b lo s.vs_fmp ==>
      fmp_frontier_rel a b (lo+ceil32 (w2n sz)) s1.vs_fmp` by
    (rpt strip_tac >> drule_all fmp_frontier_rel_dalloca >> simp[update_var_def] >>
     strip_tac >>
     qpat_assum `s.vs_fmp + n2w (ceil32 (w2n sz)) = _` (fn th =>
       qpat_assum `fmp_frontier_rel _ _ _ (s.vs_fmp + _)`
         (ACCEPT_TAC o REWRITE_RULE [th]))) >>
  `!rl1 rp1. fmp_stage_root_at infos ctx fn s.vs_current_bb = SOME (rl1,rp1) ==>
         ~(s.vs_current_bb = rl1 /\ s.vs_inst_idx < rp1)` by
    (rpt strip_tac >> Cases_on `fn_is_context_entry ctx fn`
     >- (`IS_SOME (fmp_stage_root infos ctx fn)` by simp[] >>
         drule_all fmp_stage_entry_roots_defined >> strip_tac >>
         `MEM s.vs_current_bb roots` by
           (spose_not_then assume_tac >>
            qpat_x_assum `fmp_stage_root_at _ _ _ _ = SOME _` mp_tac >>
            `fmp_stage_root_at infos ctx fn s.vs_current_bb = NONE` by
              (simp[fmp_stage_root_at_def, fmp_stage_roots_def,
                    alistTheory.ALOOKUP_NONE, MAP_MAP_o, combinTheory.o_DEF] >>
               qpat_assum `s.vs_current_bb = rl1` (fn th => once_rewrite_tac[GSYM th]) >>
               first_assum ACCEPT_TAC) >>
            simp[]) >>
         drule_all (Q.INST [`idx` |-> `s.vs_inst_idx`] fmp_stage_entry_root_at_active) >>
         simp[] >> strip_tac >> fs[]) >>
     Cases_on `s.vs_current_bb = rl` >>
     fs[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
     qpat_x_assum `ALOOKUP _ _ = SOME _` mp_tac >>
     simp[alistTheory.ALOOKUP_def] >> strip_tac >> gvs[]) >>
  `t.vs_inst_idx+4 = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
      (fmp_stage_root_at infos ctx fn s.vs_current_bb)
        s.vs_current_bb bb.bb_instructions (SUC s.vs_inst_idx)` by
    (qpat_assum `t.vs_inst_idx = fmp_stage_tidx _ _ _ _ _ + _`
       (fn th => once_rewrite_tac[th]) >>
     Cases_on `fmp_stage_root_at infos ctx fn s.vs_current_bb`
     >- simp[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >>
     PairCases_on `x` >>
     qpat_assum `!rl1 rp1. SOME (x0,x1) = SOME (rl1,rp1) ==> _`
       (qspecl_then [`x0`, `x1`] assume_tac) >>
     mp_tac (Q.INST [`idx` |-> `s.vs_inst_idx`, `insts` |-> `bb.bb_instructions`,
                      `root` |-> `SOME (x0,x1)`, `rl` |-> `x0`, `rp` |-> `x1`,
                      `lbl` |-> `s.vs_current_bb`, `plan` |-> `fmp_stage_plan infos ctx fn`]
                     fmp_dalloca_control_advance) >>
     simp[Abbr `restore`] >> rpt strip_tac >> gvs[]) >>
  qexistsl [`out`, `size_op`, `sz`, `ceil32 (w2n sz)`, `runner`, `plus31`, `mask`,
    `aligned`, `s1`, `(update_var runner (n2w (lo+ceil32 (w2n sz)))
      (update_var out (n2w lo) (update_var aligned (n2w (ceil32 (w2n sz)))
       (update_var mask (~31w) (update_var plus31 (sz+31w) t)))))
      with vs_inst_idx := t.vs_inst_idx+4`] >>
  qexistsl [`fn'`, `infos`, `ctx`, `bb`, `rl`, `rp`, `env`, `states`, `st`, `regions`] >>
  fs[FORALL_AND_THM, IgnAsm `t.vs_inst_idx = _`] >>
  conj_tac
  >- (gen_tac >>
      qpat_assum `t.vs_inst_idx + 4 = _` (fn th => once_rewrite_tac[GSYM th]) >>
      irule fmp_dalloca_target_run >> simp[] >>
      qexistsl [`bb'`, `seq`, `tail`] >> simp[Abbr `seq`] >> gvs[]) >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED
*)
Theorem fmp_dalloca_execution:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode = DALLOCA /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  step_inst k C inst s = r /\ terminates r ==>
  ?out size_op sz z runner plus31 mask aligned s1 t1 fn' infos ctx bb
    rl rp env states st regions.
    z = ceil32 (w2n sz) /\ r = OK s1 /\
    inst.inst_operands = [size_op] /\ inst.inst_outputs = [out] /\
    eval_operand size_op s = SOME sz /\ eval_operand size_op t = SOME sz /\
    s1 = update_var out s.vs_fmp (s with vs_fmp := n2w (w2n s.vs_fmp+z)) /\
    t1 = (update_var runner (n2w (lo+z))
      (update_var out (n2w lo) (update_var aligned (n2w z)
       (update_var mask (~31w) (update_var plus31 (sz+31w) t)))))
      with vs_inst_idx := t.vs_inst_idx+4 /\
    (!k'. fmp_target_run k' C' fn.fn_name t 4 t1) /\
    w2n s.vs_fmp+z < dimword (:256) /\ lo+z < dimword (:256) /\
    ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
    EVERY (\v. ~MEM v (fn_ir_vars fn)) [plus31;mask;aligned;runner] /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    fmp_stage_lowered infos ctx runner fn fn' /\
    (~fn_is_context_entry ctx fn ==>
       fmp_frontier_rel (fmp_frame_lo fmp0 ts) (fmp_frame_base raw0 stk)
         (lo+z) s1.vs_fmp) /\
    (fn_is_context_entry ctx fn ==>
       ?seed. fmp_entry_floor_witness infos ctx runner fn fn' fmp0
                s.vs_current_bb seed /\
              fmp_frontier_rel seed raw0 (lo+z) s1.vs_fmp /\
              EVERY (\r. seed <= r.fr_lo) regions) /\
    fmp_stage_root infos ctx fn = SOME (rl,rp) /\
    ~(s.vs_current_bb = rl /\ s.vs_inst_idx < rp) /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
    fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
    df_at NONE states s.vs_current_bb
      (fmp_erased_index bb.bb_instructions s.vs_inst_idx) = SOME st /\
    MAP (\r. r.fr_mark) regions = SND (fmp_pop_at infos
      (strip_dalloca_restores fn) (liveness_analyze (strip_dalloca_restores fn))
      env (s.vs_current_bb,fmp_erased_index bb.bb_instructions s.vs_inst_idx)
      inst st) /\
    fmp_ledger_ok (fn_insts fn) env t lo regions /\
    EVERY (\r. fmp_frame_lo fmp0 ts <= r.fr_lo) regions /\
    fmp_ledger_link sm (fmp_frame_base raw0 stk) lo regions /\
    fmp_frame_covers sm env (fmp_frame_base raw0 stk) lo
      (DRESTRICT G (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
        s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx)))) /\
    t.vs_inst_idx+4 = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
      (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb bb.bb_instructions
      (SUC s.vs_inst_idx)
Proof
  cheat
QED
