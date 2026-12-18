Theory functionInlinerSiteFitRet
Ancestors
  frameRelocationCleanOperands[qualified,ignore_grammar] contextActiveInstProps
  functionInlinerSiteShape
  functionInlinerSiteFitBoundary functionInlinerSiteCall functionInlinerSiteGuard
  functionInlinerSiteReplayReturnBind functionInlinerSiteReplayAdvanceCode
  allocaFrontierBound unitTransformDefs
  o1LowerDloadShared fmpRestoreEraseProps
  functionInlinerContract o1PassContract contextCodegenRelProps
  frameAllocationOwnership[qualified,ignore_grammar]
  frameJointTransition opcodeClass ptrSafeRun
  o1LowerDloadOccurrence o1LowerDloadJointPop o1LowerDloadJointRelation
  functionInlinerSiteRun functionInlinerSiteRel functionInlinerDefs
  functionInlinerSiteLayout lowerDloadPtrRawReachable frameExecutionPrefix
  ptrDiscipline unitShapeDefs o1LowerDloadGhost pointerConfinedDefs memLocDefs stackPlanTypes
  venomExecSemantics venomState venomInst venomWf venomOperandProps words finite_map list pred_set option

(* IntRet is allocation-free. Before FmpLowering only the plain RET can
   produce this result, so the callee does not adopt an FMP on return. *)
Theorem inl_fit_ret_source_pre_fmp:
  fmp_free_ctx C /\
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  active_inst fn i s /\ step_inst fuel C i s = IntRet ret send ==>
  i.inst_opcode = RET /\ send = s /\ ret.iret_adopt_fmp = NONE /\
  step_inst_base i s = IntRet ret s /\ inliner_allocation_fits vs C i s /\
  ?ops pc. i.inst_operands = ops ++ [pc]
Proof
  strip_tac >>
  `MEM fn C.ctx_functions` by
    metis_tac[occ_frame_reachable_projection,
              ptrSafeRunTheory.frame_reachable_functions_member] >>
  `i.inst_opcode <> INVOKE` by metis_tac[step_inst_intret_not_invoke] >>
  `step_inst_base i s = IntRet ret send` by fs[step_inst_non_invoke] >>
  `pre_fmp_syntax_ok fn` by fs[fmp_free_ctx_def, EVERY_MEM] >>
  `pre_fmp_opcode i.inst_opcode \/ i.inst_opcode = SETFMP` by
    metis_tac[pre_fmp_syntax_ok_opcode, active_inst_mem_fn_insts] >>
  `i.inst_opcode = RET` by
    (drule step_inst_base_intret_opcodes >> strip_tac >>
     fs[fmpRestoreCheckTheory.pre_fmp_opcode_def]) >>
  `i.inst_operands <> []` by (strip_tac >> fs[step_inst_base_opcode_eqs,eval_operands_def]) >>
  `?ops pc. i.inst_operands = ops ++ [pc]` by
    (qexistsl_tac [`FRONT i.inst_operands`,`LAST i.inst_operands`] >> simp[APPEND_FRONT_LAST]) >>
  `send = s /\ ret.iret_adopt_fmp = NONE` by
    (qpat_x_assum `step_inst_base i s = _` mp_tac >>
     asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs, AllCaseEqs()] >>
     strip_tac >> gvs[]) >>
  simp[inliner_allocation_fits_def, dalloca_no_wrap_def] >> metis_tac[]
QED

Theorem inl_fit_ret_source:
  inliner_shape_ok C /\ fmp_free_ctx C /\
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  active_inst fn i s /\ step_inst fuel C i s = IntRet ret send ==>
  i.inst_opcode = RET /\ send = s /\ ret.iret_adopt_fmp = NONE /\
  step_inst_base i s = IntRet ret s /\ inliner_allocation_fits vs C i s /\
  ?ops pc. i.inst_operands = ops ++ [pc]
Proof
  strip_tac >> drule_all inl_fit_ret_source_pre_fmp >> simp[]
QED

Theorem inl_fit_ret_source_pop:
  guarded_frame_reachable vs C (cf::stk) PG G tn fn i s /\
  occ_frame_reachable vs C (cf::stk) PG G tn fn i s n owner (u::U) B HP H /\
  occurrence_annotation_ok (dyn_floor C vs) n owner (u::U) B HP H (cf::stk) PG G s /\
  active_inst fn i s /\ inliner_allocation_fits vs C i s /\
  step_inst fuel C i s = IntRet ret send /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state cf.cf_state send)) = SOME post /\
  active_inst cf.cf_fn next (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) ==>
  guarded_frame_reachable vs C stk cf.cf_params (DRESTRICT cf.cf_prov (COMPL (set
    cf.cf_inst.inst_outputs))) (tn with t_var := DRESTRICT cf.cf_tvar (COMPL (set
    cf.cf_inst.inst_outputs))) cf.cf_fn next (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)
    /\
  occ_frame_reachable vs C stk cf.cf_params (DRESTRICT cf.cf_prov (COMPL (set
    cf.cf_inst.inst_outputs))) (tn with t_var := DRESTRICT cf.cf_tvar (COMPL (set
    cf.cf_inst.inst_outputs))) cf.cf_fn next (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)
    n u.of_owner U (DRESTRICT B {key | FST key <> owner}) u.of_params (DRESTRICT u.of_prov (COMPL
      (set cf.cf_inst.inst_outputs))) /\
  occurrence_annotation_ok (dyn_floor C vs) n u.of_owner U (DRESTRICT B {key | FST key <> owner})
    u.of_params (DRESTRICT u.of_prov (COMPL (set cf.cf_inst.inst_outputs)))
    stk cf.cf_params (DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs))) (post with
      vs_inst_idx := SUC cf.cf_state.vs_inst_idx)
Proof
  simp[LET_THM] >> strip_tac >>
  drule_all guarded_frame_reachable_ret >> strip_tac >>
  drule_all occ_frame_reachable_ret >> strip_tac >>
  drule_all occurrence_annotation_return >> simp[]
QED

Theorem inl_fit_ret_operands:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  active_inst fn i s /\ opaque_use_ok fn /\ inst_shape_ok i /\ taint_ok fn tn i s /\
  i.inst_opcode = RET /\ i.inst_operands = ops ++ [pc] ==>
  EVERY (\op. ~is_label_op op) ops /\
  !v. MEM (Var v) ops ==> ~retpc_var fn v /\
    FLOOKUP H v = NONE /\ FLOOKUP G v = NONE /\
    op_taint (entry_taint with t_var := tn.t_var) (Var v) = {}
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  conj_tac
  >- (fs[inst_shape_ok_def, label_positions_ok_def, EVERY_APPEND] >>
      simp[inline_label_test_eq]) >>
  gen_tac >> strip_tac >>
  `MEM (Var v) i.inst_operands /\ MEM i (fn_insts fn)` by
    metis_tac[MEM_APPEND, active_inst_mem_fn_insts] >>
  `~retpc_var fn v` by
    (strip_tac >> drule_all opaque_use_ok_retpc_use >>
     gvs[retpc_use_ok_def,APPEND_11_LENGTH]) >>
  `op_prov G (Var v) = NONE` by
    (qpat_assum `occ_frame_reachable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (assume_tac o MATCH_MP occ_frame_reachable_projection) >>
     metis_tac[frame_reachable_ret_no_provenance]) >>
  `op_prov H (Var v) = NONE` by
    (gs[occurrence_env_ok_def,op_prov_def] >> Cases_on `FLOOKUP H v` >> metis_tac[optionTheory.NOT_SOME_NONE]) >>
  `op_taint tn (Var v) = {}` by
    (`~MEM i.inst_opcode [ASSIGN;MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by simp[] >>
     drule_all frameRelocationCleanOperandsTheory.taint_ok_operand_exclusion >> simp[]) >>
  fs[op_prov_def,op_taint_def]
QED

Theorem inl_fit_retained_ret_step:
  inl_site_layout C C' id ist ist' site /\ inl_site_frame_position site f [] a /\
  inl_at_activation vs C' a /\ wf_function f.if_fn /\
  active_inst f.if_fn i f.if_state /\ i.inst_opcode = RET /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) [f] a.ia_state /\
  inl_available f.if_var f.if_state a.ia_state /\
  i.inst_operands = ops ++ [pc] /\ step_inst_base i f.if_state = IntRet ret f.if_state /\
  (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v /\
    FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = NONE /\
    op_taint (entry_taint with t_var := f.if_tvar) (Var v) = {}) ==>
  a.ia_inst = i /\ !fuel. step_inst fuel C' a.ia_inst a.ia_state = IntRet ret a.ia_state
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE` by simp[] >>
  drule_all inl_site_replay_retained_code >> strip_tac >>
  `f.if_var = I` by fs[inl_site_frame_position_def] >>
  `?x. eval_operand pc f.if_state = SOME x` by
    (qpat_x_assum `step_inst_base i f.if_state = _` mp_tac >>
     asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs,eval_operands_append,
                               eval_operands_def,AllCaseEqs()] >> metis_tac[]) >>
  `?token. eval_operand pc a.ia_state = SOME token` by
    (Cases_on `pc` >> fs[eval_operand_def,inl_available_def,IS_SOME_EXISTS] >> metis_tac[]) >>
  `inl_vars_agree sites dyn f a.ia_state /\ f.if_state.vs_labels = a.ia_state.vs_labels` by
    (drule inl_R_vars_labels >> simp[]) >>
  drule_all inl_retained_ret_step >>
  simp[step_inst_non_invoke]
QED

(* Replay a retained callee's return with the saved pair, not by executing
   the whole INVOKE in one base step. The memory is that of the completed
   callee, while both FMPs and the parameter lists come from the callers. *)
Theorem inl_fit_retained_resume_edges:
  inl_at_activation vs C' a0 /\ inl_at_activation vs C' a /\
  wf_function a0.ia_fn /\ wf_function a.ia_fn /\ inl_target_call C' a0 a /\
  step_inst k C' a.ia_inst a.ia_state = IntRet ret a.ia_state /\
  inl_site_frame_position site f fs a0 /\
  ~(fs = [] /\ f.if_fn = site.site_caller /\
    f.if_state.vs_current_bb = site.site_block.bb_label /\
    f.if_state.vs_inst_idx = site.site_index) /\
  inl_R lo D before sites dyn (inl_site_clone_ids site) (f::fs) a0.ia_state /\
  EVERY (\g. inl_available g.if_var g.if_state a0.ia_state) (f::fs) /\
  inl_site_memory_agree sites dyn lo tn.t_mem s.vs_memory a.ia_state.vs_memory /\
  ld_shared_agree D f.if_state.vs_call_ctx.cc_address tn s a.ia_state /\
  s.vs_returndata = a.ia_state.vs_returndata /\
  ALL_DISTINCT outs /\ INJ f.if_var UNIV UNIV /\
  (!g v k. MEM g fs /\ MEM v outs /\ k IN FDOM g.if_state.vs_vars ==>
    g.if_var k <> f.if_var v) /\
  a0.ia_inst.inst_outputs = MAP f.if_var outs /\ ret.iret_adopt_fmp = NONE /\
  bind_outputs outs ret.iret_values (merge_callee_state f.if_state s) = SOME post ==>
  ?b q. bind_outputs a0.ia_inst.inst_outputs ret.iret_values
      (merge_callee_state a0.ia_state a.ia_state) = SOME q /\
       b.ia_state = q with vs_inst_idx := SUC a0.ia_state.vs_inst_idx /\
       inl_at_activation vs C' b /\ b.ia_fn = a0.ia_fn /\ b.ia_entry = a0.ia_entry /\
       inl_site_frame_position site (f with <|if_state := (post with vs_inst_idx := SUC
         f.if_state.vs_inst_idx); if_occ := DRESTRICT f.if_occ (COMPL (set outs)); if_prov :=
         DRESTRICT f.if_prov (COMPL (set outs)); if_tvar := DRESTRICT f.if_tvar (COMPL (set
         outs))|>) fs b /\
       inl_R lo D tn sites dyn (inl_site_clone_ids site) ((f with <|if_state := (post with
         vs_inst_idx := SUC f.if_state.vs_inst_idx); if_occ := DRESTRICT f.if_occ (COMPL (set
         outs)); if_prov := DRESTRICT f.if_prov (COMPL (set outs)); if_tvar := DRESTRICT f.if_tvar
         (COMPL (set outs))|>)::fs) b.ia_state /\
       EVERY (\g. inl_available g.if_var g.if_state b.ia_state) ((f with <|if_state := (post with
         vs_inst_idx := SUC f.if_state.vs_inst_idx); if_occ := DRESTRICT f.if_occ (COMPL (set
         outs)); if_prov := DRESTRICT f.if_prov (COMPL (set outs)); if_tvar := DRESTRICT f.if_tvar
         (COMPL (set outs))|>)::fs) /\
       (post with vs_inst_idx := SUC f.if_state.vs_inst_idx).vs_fmp = f.if_state.vs_fmp /\
         b.ia_state.vs_fmp = a0.ia_state.vs_fmp /\
       (post with vs_inst_idx := SUC f.if_state.vs_inst_idx).vs_params = f.if_state.vs_params /\
         b.ia_state.vs_params = a0.ia_state.vs_params
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  SIMP_TAC bool_ss [LET_THM] >>
  drule_all inl_replay_retained_binding >> strip_tac >>
  `bind_outputs a0.ia_inst.inst_outputs ret.iret_values
      (merge_callee_state a0.ia_state a.ia_state) = SOME q` by simp[] >>
  drule_all inl_replay_retained_return_activation >> strip_tac >>
  drule inl_replay_bind_fields >> strip_tac >>
  qpat_assum `bind_outputs outs _ _ = SOME post`
    (strip_assume_tac o MATCH_MP inl_replay_bind_fields) >>
  qexistsl_tac [`b`,`q`] >> simp[] >> rpt conj_tac
  >- (irule inl_replay_retained_position >> simp[] >> conj_tac
      >- metis_tac[] >> qexists_tac `a0` >> simp[])
  >- (drule inl_replay_return_bump_rel >> simp[])
  >- (irule inl_replay_available_set_idx >> fs[]) >>
  fs[EVERY_MEM,inl_available_def,lookup_var_def] >> metis_tac[]
QED

Theorem inl_fit_retained_resume:
  inl_at_activation vs C' a0 /\ inl_at_activation vs C' a /\
  wf_function a0.ia_fn /\ wf_function a.ia_fn /\ inl_target_call C' a0 a /\
  step_inst k C' a.ia_inst a.ia_state = IntRet ret a.ia_state /\
  inl_site_frame_position site f fs a0 /\
  ~(fs = [] /\ f.if_fn = site.site_caller /\
    f.if_state.vs_current_bb = site.site_block.bb_label /\
    f.if_state.vs_inst_idx = site.site_index) /\
  inl_R lo D before sites dyn (inl_site_clone_ids site) (f::fs) a0.ia_state /\
  EVERY (\g. inl_available g.if_var g.if_state a0.ia_state) (f::fs) /\
  inl_site_memory_agree sites dyn lo tn.t_mem s.vs_memory a.ia_state.vs_memory /\
  ld_shared_agree D f.if_state.vs_call_ctx.cc_address tn s a.ia_state /\
  s.vs_returndata = a.ia_state.vs_returndata /\
  ALL_DISTINCT outs /\ INJ f.if_var UNIV UNIV /\
  (!g v k. MEM g fs /\ MEM v outs /\ k IN FDOM g.if_state.vs_vars ==>
    g.if_var k <> f.if_var v) /\
  a0.ia_inst.inst_outputs = MAP f.if_var outs /\ ret.iret_adopt_fmp = NONE /\
  bind_outputs outs ret.iret_values (merge_callee_state f.if_state s) = SOME post ==>
  ?b. inl_at_activation vs C' b /\ b.ia_fn = a0.ia_fn /\ b.ia_entry = a0.ia_entry /\
       inl_site_frame_position site (f with <|if_state := (post with vs_inst_idx := SUC
         f.if_state.vs_inst_idx); if_occ := DRESTRICT f.if_occ (COMPL (set outs)); if_prov :=
         DRESTRICT f.if_prov (COMPL (set outs)); if_tvar := DRESTRICT f.if_tvar (COMPL (set
         outs))|>) fs b /\
       inl_R lo D tn sites dyn (inl_site_clone_ids site) ((f with <|if_state := (post with
         vs_inst_idx := SUC f.if_state.vs_inst_idx); if_occ := DRESTRICT f.if_occ (COMPL (set
         outs)); if_prov := DRESTRICT f.if_prov (COMPL (set outs)); if_tvar := DRESTRICT f.if_tvar
         (COMPL (set outs))|>)::fs) b.ia_state /\
       EVERY (\g. inl_available g.if_var g.if_state b.ia_state) ((f with <|if_state := (post with
         vs_inst_idx := SUC f.if_state.vs_inst_idx); if_occ := DRESTRICT f.if_occ (COMPL (set
         outs)); if_prov := DRESTRICT f.if_prov (COMPL (set outs)); if_tvar := DRESTRICT f.if_tvar
         (COMPL (set outs))|>)::fs) /\
       (post with vs_inst_idx := SUC f.if_state.vs_inst_idx).vs_fmp = f.if_state.vs_fmp /\
         b.ia_state.vs_fmp = a0.ia_state.vs_fmp /\
       (post with vs_inst_idx := SUC f.if_state.vs_inst_idx).vs_params = f.if_state.vs_params /\
         b.ia_state.vs_params = a0.ia_state.vs_params
Proof
  strip_tac >> drule_all inl_fit_retained_resume_edges >> strip_tac >> metis_tac[]
QED
