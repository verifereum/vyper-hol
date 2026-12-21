Theory o2FmpSplice
Ancestors
  o2FmpLoweringHandoffDefs o1LowerDloadRunnerBoundary fmpRestoreCheck
  contextActiveInstProps contextCodegenRel unitShapeDefs
  opcodeClass venomExecProofs venomInstProps
  venomExecSemantics venomState venomInst venomWf ptrDiscipline
  fmpStageRel o1LowerDloadRelocationKernel o1LowerDloadShared
  fmpStageFmpStepsRetCaller fmpStageFocus fmpLedgerProps ptrDisciplineCallCtx
  o1LowerDloadJointRestore list finite_map

Theorem fmp_raw_ret_step[local]:
  inst.inst_opcode <> DRET /\ inst.inst_opcode <> RETFMP /\
  step_inst k X inst s = IntRet ret se ==>
  inst.inst_opcode = RET /\ se = s /\ !fuel. step_inst fuel X inst se = IntRet ret se
Proof
  strip_tac >>
  `inst.inst_opcode <> INVOKE` by
    (strip_tac >> gvs[Once step_inst_def, AllCaseEqs()]) >>
  fs[step_inst_non_invoke] >>
  `inst.inst_opcode = RET` by
    (drule step_inst_base_intret_opcodes >> simp[]) >>
  qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
  simp[step_inst_base_def] >> Cases_on `eval_operands inst.inst_operands s` >>
  simp[] >> rename1 `SOME vals` >> Cases_on `vals` >> simp[] >> strip_tac >> gvs[]
QED

Theorem fmp_raw_ret_block[local]:
  !s ret se.
    EVERY (\i. i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP) bb.bb_instructions /\
    exec_block k X bb s = IntRet ret se ==>
    se.vs_current_bb = s.vs_current_bb /\
    ?inst. get_instruction bb se.vs_inst_idx = SOME inst /\
           !fuel. step_inst fuel X inst se = IntRet ret se
Proof
  completeInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  qpat_x_assum `exec_block _ _ _ _ = _`
    (assume_tac o ONCE_REWRITE_RULE [exec_block_def]) >>
  Cases_on `get_instruction bb s.vs_inst_idx` >> gvs[] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  Cases_on `step_inst k X inst s` >> gvs[]
  >>~- ([`step_inst k X inst s = OK _`],
      rename1 `step_inst k X inst s = OK u` >>
      Cases_on `is_terminator inst.inst_opcode` >> gvs[]
      >- (Cases_on `u.vs_halted` >> gvs[]) >>
      `u.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
      first_x_assum (qspec_then `LENGTH bb.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
      impl_tac >- (gvs[get_instruction_def, AllCaseEqs()] >> decide_tac) >>
      disch_then (qspecl_then [`bb`, `u with vs_inst_idx := SUC s.vs_inst_idx`] mp_tac) >>
      simp[] >> disch_then (qspecl_then [`ret`, `se`] mp_tac) >> simp[]) >>
  `inst.inst_opcode <> DRET /\ inst.inst_opcode <> RETFMP` by
    (fs[get_instruction_def, AllCaseEqs(), EVERY_EL] >> metis_tac[]) >>
  drule_all fmp_raw_ret_step >> strip_tac >> gvs[] >>
  qexists_tac `inst` >> simp[]
QED

Theorem fmp_raw_ret_run[local]:
  !k s ret se.
    pre_fmp_syntax_ok fn /\ run_blocks k X fn s = IntRet ret se ==>
    ?inst. active_inst fn inst se /\ !fuel. step_inst fuel X inst se = IntRet ret se
Proof
  Induct >- simp[Once run_blocks_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `run_blocks _ _ _ _ = _` mp_tac >> simp[Once run_blocks_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >> simp[] >>
  rename1 `eval_phis s bb.bb_instructions = OK sp` >>
  Cases_on `exec_block k X bb (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  simp[]
  >- (rename1 `exec_block _ _ _ _ = OK u` >>
      Cases_on `u.vs_halted` >> simp[] >> strip_tac >>
      first_x_assum (qspecl_then [`u`, `ret`, `se`] mp_tac) >> simp[]) >>
  strip_tac >> gvs[] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `EVERY (\i. i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP) bb.bb_instructions` by
    (simp[EVERY_MEM] >> qx_gen_tac `rinst` >> strip_tac >>
     `MEM rinst (fn_insts fn)` by
       (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
     fs[pre_fmp_syntax_ok_def, pre_fmp_opcode_def, EVERY_MEM] >> res_tac >> gvs[]) >>
  drule_all fmp_raw_ret_block >> simp[] >> strip_tac >>
  `sp.vs_current_bb = s.vs_current_bb` by
    (drule eval_phis_only_updates_vs_vars >> disch_then SUBST1_TAC >> simp[]) >>
  qexists_tac `inst` >> fs[active_inst_def, get_instruction_def, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem fmp_splice_raw_return:
  wf_function fn /\ pre_fmp_syntax_ok fn /\
  run_blocks k X fn cs = IntRet ret se /\
  fmp_stretch_res D X vr eom sm fl (f::stk) fn (IntRet ret se) (IntRet ret' te) /\
  wf_function f.cf_fn /\ active_inst f.cf_fn f.cf_inst f.cf_state /\
  f.cf_inst.inst_opcode = INVOKE /\
  bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f.cf_state se)) = SOME s1 ==>
  ?stk1 tn1 next.
    stack_gas_variant stk stk1 /\
    active_inst f.cf_fn next (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
    tn1.t_var = DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)) /\
    frame_reachable F vr X stk1 f.cf_params
      (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs))) tn1
      f.cf_fn next (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
    ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom fl)
      tn1.t_mem se.vs_memory te.vs_memory /\
    ld_shared_agree D f.cf_state.vs_call_ctx.cc_address tn1 se te /\
    se.vs_returndata = te.vs_returndata
Proof
  strip_tac >> drule_all fmp_raw_ret_run >> strip_tac >>
  qpat_x_assum `fmp_stretch_res _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_stretch_res_def]) >>
  rename1 `active_inst fn ri se` >>
  `!j. active_inst fn j se ==> j = ri` by
    (fs[active_inst_def] >> rpt strip_tac >> fs[] >>
      metis_tac[wf_lookup_block, optionTheory.SOME_11]) >>
  `step_inst 0 X ri se = IntRet ret se` by metis_tac[] >>
  qpat_x_assum `stack_gas_variant (f::stk) _` mp_tac >>
  rename1 `frame_reachable F vr X stk' PG G tn fn ri se` >>
  Cases_on `stk'` >> simp[stack_gas_variant_def] >> strip_tac >>
  rename1 `frame_reachable F vr X (saved::stk1) PG G tn fn ri se` >>
  `se.vs_call_ctx = f.cf_state.vs_call_ctx` by
    (drule ptr_reachable_stack_call_ctx >>
     disch_then (qspec_then `saved` mp_tac) >>
     qpat_assum `saved = _`
       (mp_tac o AP_TERM (Term `\fr. fr.cf_state.vs_call_ctx`)) >> simp[]) >>
  qabbrev_tac `gs = saved.cf_state.vs_gas_readings` >>
  qpat_x_assum `Abbrev (gs = _)` kall_tac >>
  qpat_x_assum `saved = _` SUBST_ALL_TAC >>
  drule_all ld_invoke_bind_successor >> strip_tac >>
  rename1 `active_inst f.cf_fn next _` >>
  qexistsl [`stk1`, `tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs))`, `next`] >>
  simp[stack_gas_variant_def, ld_shared_agree_def] >>
  mp_tac (Q.SPECL [`vr`, `X`, `f with cf_state := f.cf_state with vs_gas_readings := gs`,
                   `stk1`, `PG`, `G`, `tn`, `fn`,
                   `ri`, `se`, `ret`, `se`, `s1`, `next`, `0`] (Q.SPEC `F` frame_reachable_ret)) >>
  fs[merge_callee_state_def, venom_state_component_equality, ld_shared_agree_def]
QED

Theorem fmp_frame_rel_at_readings:
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored fn fn' PG G tv
    (s with vs_gas_readings := gs) (t with vs_gas_readings := gt) <=>
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored fn fn' PG G tv s t
Proof
  `!regions top insts env.
     fmp_ledger_ok insts env (t with vs_gas_readings := gt) top regions <=>
     fmp_ledger_ok insts env t top regions` by
    (Induct >> simp[fmp_ledger_ok_def, lookup_var_def]) >>
  simp[fmp_frame_rel_at_def, fmp_env_rel_def, fmp_params_rel_def,
       fmp_ledger_source_marks_def, lookup_var_def]
QED


Theorem fmp_stack_gas_floor:
  !stk stk'. stack_gas_variant stk stk' ==>
    (!f f'. f'.cf_fn = f.cf_fn /\
            f'.cf_state.vs_current_bb = f.cf_state.vs_current_bb ==>
      (fmp_stretch_floor sm raw0 lo eom (f::stk) w fl <=>
       fmp_stretch_floor sm raw0 lo eom (f'::stk') w fl))
Proof
  Induct >> Cases_on `stk'` >>
  simp[stack_gas_variant_def, fmp_stretch_floor_def, LAST_DEF] >>
  rpt strip_tac >>
  first_x_assum (qspec_then `t` mp_tac) >>
  simp[stack_gas_variant_def] >>
  disch_then (qspecl_then [`h'`, `h`] mp_tac) >>
  simp[fmp_stretch_floor_def, LAST_DEF] >> gvs[call_frame_component_equality, venom_state_component_equality]
QED

Theorem fmp_stack_gas_variant_equiv:
  !stk stk1 stk2. stack_gas_variant stk stk1 ==>
    (stack_gas_variant stk stk2 <=> stack_gas_variant stk1 stk2)
Proof
  Induct >> Cases_on `stk1` >> Cases_on `stk2` >>
  simp[stack_gas_variant_def] >> rpt strip_tac >>
  qpat_x_assum `!x y. stack_gas_variant _ _ ==> _`
    (mp_tac o REWRITE_RULE [stack_gas_variant_def]) >>
  disch_then drule >>
  qpat_assum `_ = _ with cf_state := _` (fn th => ONCE_REWRITE_TAC [th]) >>
  simp[]
QED

Theorem fmp_stack_gas_variant_base:
  stack_gas_variant stk stk1 ==>
  fmp_frame_base raw0 stk1 = fmp_frame_base raw0 stk
Proof
  Cases_on `stk` >> Cases_on `stk1` >>
  simp[stack_gas_variant_def, fmp_frame_base_def] >>
  strip_tac >>
  qpat_assum `_ = _ with cf_state := _`
    (mp_tac o AP_TERM (Term `\f. f.cf_state.vs_fmp`)) >>
  simp[]
QED

Theorem fmp_stack_gas_variant_refl[simp]:
  !stk. stack_gas_variant stk stk
Proof
  Induct >> fs[stack_gas_variant_def]
QED

Theorem fmp_stack_gas_variant_floor:
  stack_gas_variant (f::stk) (f'::stk') ==>
  (fmp_stretch_floor sm raw0 lo eom (f::stk) w fl <=>
   fmp_stretch_floor sm raw0 lo eom (f'::stk') w fl)
Proof
  simp[stack_gas_variant_def] >> strip_tac >>
  `f'.cf_fn = f.cf_fn /\ f'.cf_state.vs_current_bb = f.cf_state.vs_current_bb` by
    (qpat_assum `_ = _ with cf_state := _` (fn th => ONCE_REWRITE_TAC [th]) >> simp[]) >>
  fs[GSYM stack_gas_variant_def] >> metis_tac[fmp_stack_gas_floor]
QED

Theorem fmp_splice_return_focus:
  EVERY wf_function X.ctx_functions /\ wf_function g /\ pre_fmp_syntax_ok g /\
  run_blocks k X g cs = IntRet ret se /\
  fmp_stretch_res D X vr eom sm fl (f::stk) g (IntRet ret se) (IntRet ret' te) /\
  f.cf_state = s /\ f.cf_fn = fn /\ f.cf_inst = callinst /\
  f.cf_params = PG /\ f.cf_prov = G /\ f.cf_tvar = tn.t_var /\
  fmp_stretch_floor sm raw0 lo eom (f::stk) s.vs_fmp fl /\
  wf_function fn /\ ssa_form fn /\ pre_fmp_syntax_ok fn /\
  frame_reachable F vr X stk PG G tn fn callinst s /\
  active_inst fn callinst s /\ callinst.inst_opcode = INVOKE /\
  active_inst fn' callinst' t /\ callinst'.inst_outputs = callinst.inst_outputs /\
  fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom eb elo lo T fn fn' PG G tn
    (s with vs_gas_readings := t.vs_gas_readings) t fl /\
  bind_outputs callinst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state s se)) = SOME s1 ==>
  ?t1 stk1 tn1 next.
    bind_outputs callinst'.inst_outputs ret'.iret_values
      (adopt_return_fmp ret' (merge_callee_state t te)) = SOME t1 /\
    stack_gas_variant stk stk1 /\
    active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
    frame_reachable F vr X stk1 PG (DRESTRICT G (COMPL (set callinst.inst_outputs)))
      tn1 fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
    fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom eb elo lo F fn fn' PG
      (DRESTRICT G (COMPL (set callinst.inst_outputs))) tn1
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
    fmp_stretch_floor sm raw0 lo eom (f::stk1) s1.vs_fmp fl
Proof
  strip_tac >>
  drule_at (Pos (el 4)) fmp_splice_raw_return >> simp[] >>
  disch_then (qspecl_then [`k`, `cs`] mp_tac) >> simp[] >> strip_tac >>
  qpat_assum `fmp_stretch_res _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stretch_res_def]) >>
  qpat_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE
      [fmp_focus_rel_at_def]) >>
  `fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var s t` by
    (qpat_x_assum `fmp_frame_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[SRULE [] (Q.INST [`gt` |-> `t.vs_gas_readings`] fmp_frame_rel_at_readings)]) >>
  drule_all fmp_return_caller_frame_at >>
  disch_then (qspec_then `te` strip_assume_tac) >>
  rename1 `bind_outputs callinst'.inst_outputs ret'.iret_values _ = SOME t1` >>
  qexistsl_tac [`t1`, `stk1`, `tn1`, `next`] >>
  conj_tac >- metis_tac[] >>
  simp[] >>
  `s1 = (merge_callee_state s se) with vs_vars := s1.vs_vars /\
    t1 = (merge_callee_state t te) with vs_vars := t1.vs_vars` by
    (conj_tac
     >- (qpat_assum `ret.iret_adopt_fmp = NONE` (fn ad =>
           qpat_assum `bind_outputs _ _ _ = SOME s1`
             (ACCEPT_TAC o MATCH_MP ld_bind_outputs_vars_only o
              SRULE [adopt_return_fmp_def, ad])))
     >- (qpat_assum `ret'.iret_adopt_fmp = NONE` (fn ad =>
           qpat_assum `bind_outputs _ _ _ = SOME t1`
             (ACCEPT_TAC o MATCH_MP ld_bind_outputs_vars_only o
              SRULE [adopt_return_fmp_def, ad])))) >>
  conj_tac >-
    (PURE_REWRITE_TAC [fmp_focus_rel_at_def] >>
     conj_tac >-
       (qpat_assum `s1 = _` (fn th => ONCE_REWRITE_TAC [th]) >>
        simp[merge_callee_state_def]) >>
     conj_tac >- fs[] >>
     qpat_assum `s1 = _` (fn th => ONCE_REWRITE_TAC [th]) >>
     qpat_assum `t1 = _` (fn th => ONCE_REWRITE_TAC [th]) >>
     fs[merge_callee_state_def, ld_shared_agree_def]) >>
  `s1.vs_fmp = s.vs_fmp` by
    (qpat_assum `s1 = _` (fn th => ONCE_REWRITE_TAC [th]) >>
     simp[merge_callee_state_def]) >>
  metis_tac[fmp_stack_gas_floor]
QED
