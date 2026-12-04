Theory functionInlinerSiteReplayReturnSource
Ancestors
  functionInlinerSiteRun functionInlinerSiteInv functionInlinerSiteFitVarSupport
  functionInlinerWf functionInlinerContract frameRawProjection
  frameReachableAssignAlias allocaFrontierBound cfgTransform list string
  finite_map pred_set combin venomWf cfgTransformProofs functionInlinerDefs
  functionInlinerSiteReachCalls functionInlinerSiteReachSync functionInlinerSiteShape o1PassContract
  callLayoutDefs rich_list venomExecSemantics venomState venomInst

Theorem inl_replay_frame_function:
  inliner_shape_ok C /\ mem_inv raw_mem_ok C vs /\
  frame_reachable vs C stk PG G tn fn i s ==>
  MEM fn (reachable_ctx C).ctx_functions /\ wf_function fn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `EVERY wf_function C.ctx_functions /\ ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions)` by
    fs[inliner_shape_ok_def, LET_THM] >>
  drule_all frame_reachable_inliner_ctx >> strip_tac >>
  fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM]
QED

Theorem inl_replay_saved_invoke_outputs:
  inliner_shape_ok C /\ mem_inv raw_mem_ok C vs /\
  frame_reachable vs C (cf::stk) PG G tn fn i s /\
  frame_reachable vs C stk cf.cf_params cf.cf_prov before cf.cf_fn cf.cf_inst cf.cf_state ==>
  ALL_DISTINCT cf.cf_inst.inst_outputs /\ cf.cf_inst.inst_opcode = INVOKE /\
  active_inst cf.cf_fn cf.cf_inst cf.cf_state
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `MEM cf.cf_fn (reachable_ctx C).ctx_functions /\ wf_function cf.cf_fn` by
    (qpat_assum `frame_reachable _ _ stk _ _ _ _ _ _`
       (fn th => mp_tac th) >> strip_tac >> drule_all inl_replay_frame_function >> simp[]) >>
  qpat_assum `frame_reachable _ _ (_::_) _ _ _ _ _ _`
    (mp_tac o MATCH_MP frame_alias_reachable_invariant) >> simp[] >> strip_tac >>
  simp[] >> drule active_inst_mem_fn_insts >> strip_tac >>
  qpat_x_assum `inliner_shape_ok _` mp_tac >>
  simp_tac (srw_ss()) [inliner_shape_ok_def, LET_THM, EVERY_MEM] >>
  strip_tac >> qpat_x_assum `!fn. MEM fn _ ==> canonical_param_prefix fn /\ _`
    (qspec_then `cf.cf_fn` mp_tac) >> simp[] >>
  strip_tac >> first_x_assum (qspec_then `cf.cf_inst` mp_tac) >> simp[]
QED

Triviality inl_replay_caller_namespace:
  inliner_site_fresh C ist /\ MEM fn (reachable_ctx C).ctx_functions /\
  MEM x (fn_all_vars fn) ==> ~isPREFIX (inline_prefix ist.is_inline_count) x
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  irule inline_label_bound_fresh >>
  qpat_x_assum `inliner_site_fresh _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss())
      [inliner_site_fresh_def, EVERY_MEM, Excl "isPREFIX", Excl "isPREFIX_def"]) >>
  qpat_x_assum `!fn. MEM fn _ ==> _ /\ _` (drule_then strip_assume_tac) >>
  first_x_assum (qspec_then `x` mp_tac) >> asm_rewrite_tac[]
QED

Theorem inl_replay_retained_write_disjoint:
  inl_site_frame_position site f fs a /\ inl_site_layout C C' id ist ist' site /\
  inliner_site_fresh C ist /\ inliner_shape_ok C /\ vs.vs_vars = FEMPTY /\
  EVERY (\g. ?j. raw_reachable vs C g.if_fn j g.if_state) fs ==>
  INJ f.if_var UNIV UNIV /\
  !g v k. MEM g fs /\ MEM v outs /\ k IN FDOM g.if_state.vs_vars ==>
    g.if_var k <> f.if_var v
Proof
  Cases_on `fs` >- simp[inl_site_frame_position_def, INJ_I] >>
  simp[inl_site_frame_position_def, INJ_DEF, stringTheory.STRCAT_11] >>
  disch_then (fn th => MAP_EVERY strip_assume_tac (CONJUNCTS th)) >>
  gvs[] >> rpt gen_tac >> disj2_tac >> strip_tac >>
  `site.site_prefix = inline_prefix ist.is_inline_count /\
   MEM site.site_caller (reachable_ctx C).ctx_functions` by fs[inl_site_layout_def, LET_THM] >>
  drule_all inl_fit_raw_var_support >>
  disch_then (assume_tac o SIMP_RULE (srw_ss()) [SUBSET_DEF]) >>
  `MEM (STRCAT (inline_prefix ist.is_inline_count) v) (fn_all_vars site.site_caller)` by
    metis_tac[] >>
  `isPREFIX (inline_prefix ist.is_inline_count) (STRCAT (inline_prefix ist.is_inline_count) v)` by
    metis_tac[stringTheory.isPREFIX_STRCAT] >>
  metis_tac[inl_replay_caller_namespace]
QED

Theorem inl_replay_clone_output_disjoint:
  inl_site_layout C C' id ist ist' site /\ inliner_site_fresh C ist /\
  active_inst site.site_caller call s ==>
  !v. MEM v call.inst_outputs ==>
      ~MEM (Var v) (MAP (clone_operand site.site_prefix labs) ops)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `site.site_prefix = inline_prefix ist.is_inline_count /\
   MEM site.site_caller (reachable_ctx C).ctx_functions` by fs[inl_site_layout_def, LET_THM] >>
  rpt strip_tac >>
  `MEM v (fn_all_vars site.site_caller)` by
    (qpat_x_assum `active_inst _ _ _` (strip_assume_tac o PURE_REWRITE_RULE [contextCodegenRelTheory.active_inst_def]) >>
     irule inst_output_in_fn_all_vars >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any) >> metis_tac[EL_MEM]) >>
  `~isPREFIX (inline_prefix ist.is_inline_count) v` by
    (irule inl_replay_caller_namespace >> metis_tac[]) >>
  qpat_x_assum `MEM (Var _) (MAP _ _)` (strip_assume_tac o PURE_REWRITE_RULE [MEM_MAP]) >>
  rename1 `Var v = clone_operand _ _ op` >>
  Cases_on `op` >> fs[clone_operand_def, AllCaseEqs()] >>
  metis_tac[stringTheory.isPREFIX_STRCAT]
QED

Theorem inl_reach_clone_ret_static:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ fmp_free_ctx C /\
  active_inst site.site_callee i s /\ MEM i.inst_opcode [RET;RETFMP] /\
  get_instruction site.site_block site.site_index = SOME call ==>
  i.inst_opcode = RET /\ ALL_DISTINCT call.inst_outputs /\
  ?ops pc. i.inst_operands = ops ++ [pc] /\
    EVERY (\a. ~is_label_op a) ops /\ LENGTH ops = LENGTH call.inst_outputs
Proof
  strip_tac >>
  `MEM i (fn_insts site.site_callee)` by metis_tac[active_inst_mem_fn_insts] >>
  `MEM site.site_callee (reachable_ctx C).ctx_functions /\
   MEM site.site_caller (reachable_ctx C).ctx_functions /\
   (?args. call.inst_operands = Label site.site_callee.fn_name::args) /\
   call.inst_opcode = INVOKE /\
   lookup_block site.site_block.bb_label site.site_caller.fn_blocks = SOME site.site_block` by
    (fs[inl_site_layout_def, LET_THM] >> metis_tac[optionTheory.SOME_11]) >>
  `MEM site.site_callee C.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
  `i.inst_opcode = RET` by
    (fs[fmp_free_ctx_def, pre_fmp_ops_def, EVERY_MEM] >>
     `pre_fmp_opcode i.inst_opcode` by metis_tac[] >>
     fs[pre_fmp_opcode_def]) >>
  `MEM call (fn_insts site.site_caller)` by
    metis_tac[fragFuelTheory.lookup_block_get_instruction_fn_insts] >>
  `MEM i (fn_return_insts site.site_callee)` by
    fs[fn_return_insts_def, fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
       MEM_FILTER, is_raw_return_opcode_def] >>
  `label_positions_ok i /\ ALL_DISTINCT call.inst_outputs /\
   raw_return_user_arity i = SOME (LENGTH call.inst_outputs)` by
    (fs[inliner_shape_ok_def, LET_THM, EVERY_MEM] >> metis_tac[]) >>
  simp[] >>
  `i.inst_operands <> []` by
    (Cases_on `i.inst_operands` >> gvs[raw_return_user_arity_def]) >>
  `?ops pc. i.inst_operands = ops ++ [pc]` by
    (qspec_then `i.inst_operands` mp_tac (INST_TYPE [alpha |-> ``:operand``] SNOC_CASES) >>
     simp[SNOC_APPEND] >> metis_tac[]) >>
  `EVERY (\a. ~is_label_op a) i.inst_operands` by
    metis_tac[inline_da_clone_return_operands] >>
  gvs[raw_return_user_arity_def]
QED

Theorem inl_reach_clone_ret_source_step:
  inliner_shape_ok C /\ o1_run_state_ok vs /\ inl_reach_guarded vs C s /\
  inl_reach_active s /\ MEM s.rc_fn (reachable_ctx C).ctx_functions /\
  s.rc_inst.inst_opcode = RET /\ s.rc_inst.inst_operands = ops ++ [pc] /\
  LENGTH ops = LENGTH outs ==>
  ?ret sp. step_inst_base s.rc_inst s.rc_state = IntRet ret s.rc_state /\
    step_inst fuel C s.rc_inst s.rc_state = IntRet ret s.rc_state /\
    ret.iret_adopt_fmp = NONE /\
    bind_outputs outs ret.iret_values (merge_callee_state caller s.rc_state) = SOME sp
Proof
  strip_tac >>
  `IS_SOME (eval_operands s.rc_inst.inst_operands s.rc_state)` by
    (simp[eval_operands_IS_SOME_EVERY, EVERY_MEM] >> rpt strip_tac >>
     irule inl_reach_return_operand_defined >> simp[] >>
     qexistsl_tac [`C`,`vs`] >> simp[]) >>
  Cases_on `eval_operands (ops ++ [pc]) s.rc_state` >> gvs[] >>
  `LENGTH x = SUC (LENGTH outs)` by
    (drule logEmitSimTheory.eval_operands_length >> simp[]) >>
  Cases_on `x` >> gvs[step_inst_non_invoke, step_inst_base_opcode_eqs,
                     bind_outputs_def, LENGTH_FRONT]
QED

Theorem inl_reach_clone_ret_resume_source:
  inl_site_layout C C' id ist ist' site /\
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes = [g] /\
  s.rc_stack = cf::stk /\ s.rc_inst.inst_opcode = RET /\
  step_inst 0 C s.rc_inst s.rc_state = IntRet ret s.rc_state /\ ret.iret_adopt_fmp = NONE /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values (merge_callee_state cf.cf_state s.rc_state) = SOME sp ==>
  ?next. get_instruction site.site_block (SUC site.site_index) = SOME next /\
    inl_reach_active (inl_reach_return_cursor s cf stk next sp) /\
    inl_reach_guarded vs C (inl_reach_return_cursor s cf stk next sp)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `cf.cf_fn = site.site_caller /\ cf.cf_state.vs_current_bb = site.site_block.bb_label /\
   cf.cf_state.vs_inst_idx = site.site_index` by
    (fs[inl_reach_aligned_def, inl_site_boundary_def, inl_saved_frame_def,
        inl_site_frame_position_def] >> metis_tac[]) >>
  `wf_function cf.cf_fn /\
   lookup_block site.site_block.bb_label cf.cf_fn.fn_blocks = SOME site.site_block /\
   SUC site.site_index < LENGTH site.site_block.bb_instructions` by
    fs[inl_site_layout_def, LET_THM] >>
  `?next. get_instruction site.site_block (SUC site.site_index) = SOME next` by
    simp[get_instruction_def] >>
  qexists_tac `next` >> simp[] >>
  `sp.vs_current_bb = cf.cf_state.vs_current_bb` by metis_tac[inl_reach_return_effect_fields] >>
  `active_inst cf.cf_fn next (sp with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)` by
    (simp[contextCodegenRelTheory.active_inst_def] >> qexists_tac `site.site_block` >>
     fs[get_instruction_def, AllCaseEqs()] >> metis_tac[venomExecProofsTheory.lookup_block_MEM]) >>
  `inl_reach_guarded vs C s /\ inl_reach_active s` by fs[inl_reach_aligned_def] >>
  conj_tac >- (simp[inl_reach_active_def, inl_reach_return_cursor_def, LET_THM] >> metis_tac[]) >>
  metis_tac[inl_reach_return_guarded]
QED
