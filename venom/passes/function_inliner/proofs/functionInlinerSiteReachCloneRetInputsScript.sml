Theory functionInlinerSiteReachCloneRetInputs
Ancestors
  functionInlinerSiteReachCalls functionInlinerSiteReachSync functionInlinerSiteReachCallOrigin
  lowerDloadPtrRawReachable contextCodegenRel venomWf
  functionInlinerSiteRun functionInlinerDefs functionInlinerContract functionInlinerSiteCall
  functionInlinerSiteReplayCloneCode functionInlinerSiteReplayReturnSource venomExecSemantics
  functionInlinerSiteGuard o1PassContract o1LowerDloadOccurrence
  ptrDiscipline venomState venomInst finite_map pred_set list

(* Clean user results, unlike the final return-PC operand, survive cloning
   as ordinary values. Their occurrence tags and target ghosts are empty. *)
Theorem inl_reach_clone_ret_clean:
  inliner_shape_ok C /\ o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\ MEM s.rc_fn (reachable_ctx C).ctx_functions /\
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes = [g] /\
  inliner_headroom_at C s.rc_state /\
  s.rc_inst.inst_opcode = RET /\ s.rc_inst.inst_operands = ops ++ [pc] ==>
  (!v. MEM (Var v) ops ==>
    ~retpc_var w.rw_frame.if_fn v /\ FLOOKUP w.rw_frame.if_occ v = NONE /\
    FLOOKUP w.rw_frame.if_prov v = NONE /\
    op_taint (entry_taint with t_var := w.rw_frame.if_tvar) (Var v) = {}) /\
  (!a. MEM a (MAP (clone_operand site.site_prefix labs) ops) ==>
    op_prov t.rc_prov a = NONE /\ op_taint t.rc_taint a = {})
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_checked_reachable vs C s.rc_stack s.rc_params s.rc_prov s.rc_taint
    s.rc_fn s.rc_inst s.rc_state` by fs[inl_reach_aligned_def] >>
  `!op. MEM op ops ==> op_prov s.rc_prov op = NONE /\ op_taint s.rc_taint op = {} /\
    (!v. op = Var v ==> ~retpc_var s.rc_fn v)` by
    (rpt strip_tac >> metis_tac[inl_reach_return_clean]) >>
  `inl_reach_active s /\ inl_reach_guarded vs C s` by fs[inl_reach_aligned_def] >>
  `!op. MEM op ops ==> IS_SOME (eval_operand op s.rc_state)` by
    (rpt strip_tac >> irule inl_reach_return_operand_defined >> simp[] >>
     qexistsl_tac [`C`,`vs`] >> fs[inl_reach_aligned_def]) >>
  `!v id. FLOOKUP w.rw_occ v = SOME id ==> IS_SOME (FLOOKUP s.rc_prov v)` by
    (fs[inl_reach_aligned_def, occurrence_annotation_ok_def, occurrence_env_ok_def] >>
     metis_tac[optionTheory.IS_SOME_EXISTS]) >>
  fs[inl_reach_aligned_def, inl_site_boundary_def, inl_site_frame_position_def] >>
  conj_asm1_tac >-
    (gen_tac >> disch_tac >>
     qpat_assum `!a. MEM a ops ==> op_prov _ a = NONE /\ _`
       (drule_then strip_assume_tac) >> fs[op_prov_def, op_taint_def] >>
     Cases_on `FLOOKUP w.rw_occ v` >> simp[] >>
     qpat_x_assum `!x id. FLOOKUP w.rw_occ x = SOME id ==> _` drule >> simp[]) >>
  simp[MEM_MAP, PULL_EXISTS] >> Cases >> simp[clone_operand_def, op_prov_def, op_taint_def]
  >- (disch_tac >> rename1 `MEM (Var v) ops` >>
      `v IN FDOM s.rc_state.vs_vars` by
        (qpat_x_assum `!a. MEM a ops ==> IS_SOME (eval_operand _ _)`
           (qspec_then `Var v` mp_tac) >> simp[eval_operand_def, lookup_var_def, FLOOKUP_DEF]) >>
      qpat_assum `!v. MEM (Var v) ops ==> _` (drule_then strip_assume_tac) >>
      qpat_x_assum `inl_reach_frame_ghost _ _ w.rw_frame _ _`
        (mp_tac o Q.SPEC `v` o REWRITE_RULE [inl_reach_frame_ghost_def]) >>
      fs[inl_reach_prov_def, op_taint_def]) >>
  Cases_on `MEM s' labs` >> simp[]
QED

Theorem inl_reach_clone_ret_origin:
  inl_site_layout C C' id ist ist' site /\
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes = [g] /\
  s.rc_stack = cf::stk ==>
  s.rc_fn = site.site_callee /\ t.rc_fn = site.site_target /\
  inl_clone_pc site.site_prefix s.rc_state t.rc_state /\
  active_inst cf.cf_fn cf.cf_inst cf.cf_state /\ cf.cf_fn = site.site_caller /\
  g.if_state = cf.cf_state /\ get_instruction site.site_block site.site_index = SOME cf.cf_inst
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `wf_function site.site_caller /\
   lookup_block site.site_block.bb_label site.site_caller.fn_blocks = SOME site.site_block` by
    fs[inl_site_layout_def, LET_THM] >>
  fs[inl_reach_aligned_def, inl_site_boundary_def, inl_site_frame_position_def, inl_saved_frame_def] >>
  `active_inst cf.cf_fn cf.cf_inst cf.cf_state` by
    (drule inl_reach_occ_call_origin >> simp[inl_reach_call_origin_def] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels cf.cf_fn)` by metis_tac[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `get_instruction site.site_block site.site_index = SOME cf.cf_inst` by
    metis_tac[optionTheory.SOME_11] >>
  metis_tac[]
QED

Theorem inl_reach_clone_ret_exec:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes = [g] /\
  inliner_headroom_at C s.rc_state /\
  s.rc_stack = cf::stk /\ MEM s.rc_inst.inst_opcode [RET;RETFMP] ==>
  ?ops pc bb ret sp tp.
    s.rc_inst.inst_opcode = RET /\ s.rc_inst.inst_operands = ops ++ [pc] /\
    ALL_DISTINCT cf.cf_inst.inst_outputs /\ ~t.rc_state.vs_halted /\
    ALL_DISTINCT (fn_labels t.rc_fn) /\
    EVERY (\a. ~is_label_op a) ops /\ LENGTH ops = LENGTH cf.cf_inst.inst_outputs /\
    (!a. MEM a (MAP (clone_operand site.site_prefix (fn_labels site.site_callee)) ops) ==>
         op_prov t.rc_prov a = NONE /\ op_taint t.rc_taint a = {}) /\
    (!v. MEM v cf.cf_inst.inst_outputs ==>
         ~MEM (Var v) (MAP (clone_operand site.site_prefix (fn_labels site.site_callee)) ops)) /\
    lookup_block t.rc_state.vs_current_bb t.rc_fn.fn_blocks = SOME bb /\
    MAP inline_inst_fields (DROP t.rc_state.vs_inst_idx bb.bb_instructions) =
      MAP inline_inst_fields
        (FST (rewrite_inline_inst [] cf.cf_inst.inst_outputs site.site_return
           (clone_instruction site.site_prefix (fn_labels site.site_callee) s.rc_inst) 0)) /\
    step_inst 0 C s.rc_inst s.rc_state = IntRet ret s.rc_state /\ ret.iret_adopt_fmp = NONE /\
    bind_outputs cf.cf_inst.inst_outputs ret.iret_values (merge_callee_state cf.cf_state s.rc_state) = SOME sp /\
    bind_outputs cf.cf_inst.inst_outputs ret.iret_values t.rc_state = SOME tp /\
    exec_block fuel C' bb t.rc_state = OK (jump_to site.site_return tp)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_reach_clone_ret_origin >> strip_tac >>
  `fmp_free_ctx C /\ inliner_site_fresh C ist` by fs[inliner_guarded_site_inv_def] >>
  drule inliner_guarded_shape_ptr >> strip_tac >>
  `active_inst site.site_callee s.rc_inst s.rc_state /\ inl_reach_active s /\
   inl_reach_guarded vs C s` by fs[inl_reach_aligned_def, inl_reach_active_def] >>
  `MEM s.rc_fn (reachable_ctx C).ctx_functions` by fs[inl_site_layout_def, LET_THM] >>
  drule_all inl_reach_clone_ret_static >> strip_tac >>
  drule_all inl_replay_clone_ret_fetch >> strip_tac >>
  `inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site) [w.rw_frame;g] t.rc_state /\
   w.rw_frame.if_state = s.rc_state /\ w.rw_frame.if_var = STRCAT site.site_prefix /\ g.if_var = I` by
    (fs[inl_reach_aligned_def, inl_site_boundary_def, inl_site_frame_position_def] >> metis_tac[]) >>
  `~t.rc_state.vs_halted` by
    (`~vs.vs_halted` by fs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
     `~s.rc_state.vs_halted` by
       (fs[inl_reach_guarded_def] >> drule guarded_frame_reachable_plain >>
        metis_tac[reachableNonhaltedTheory.frame_reachable_not_halted]) >>
     fs[functionInlinerSiteRelTheory.inl_R_def, LET_THM]) >>
  `active_inst site.site_caller cf.cf_inst cf.cf_state` by metis_tac[] >>
  `!v. MEM v cf.cf_inst.inst_outputs ==>
       ~MEM (Var v) (MAP (clone_operand site.site_prefix (fn_labels site.site_callee)) ops)` by
    metis_tac[inl_replay_clone_output_disjoint] >>
  drule_all inl_reach_clone_ret_clean >>
  disch_then (qspec_then `fn_labels site.site_callee` strip_assume_tac) >>
  `?ret sp. step_inst_base s.rc_inst s.rc_state = IntRet ret s.rc_state /\
     step_inst 0 C s.rc_inst s.rc_state = IntRet ret s.rc_state /\ ret.iret_adopt_fmp = NONE /\
     bind_outputs cf.cf_inst.inst_outputs ret.iret_values (merge_callee_state cf.cf_state s.rc_state) = SOME sp` by
    (drule_all inl_reach_clone_ret_source_step >> simp[]) >>
  `?tp. bind_outputs cf.cf_inst.inst_outputs ret.iret_values t.rc_state = SOME tp /\
        exec_block fuel C' tb t.rc_state = OK (jump_to site.site_return tp)` by
    (`s.rc_inst.inst_opcode = RET \/ s.rc_inst.inst_opcode = RETFMP` by simp[] >>
     `step_inst_base s.rc_inst w.rw_frame.if_state = IntRet ret s.rc_state` by metis_tac[] >>
     `bind_outputs cf.cf_inst.inst_outputs ret.iret_values
        (adopt_return_fmp ret (merge_callee_state g.if_state s.rc_state)) = SOME sp` by
       simp[adopt_return_fmp_def] >>
     metis_tac[inl_return_step]) >>
  `ALL_DISTINCT (fn_labels t.rc_fn)` by
    fs[inl_site_layout_def, LET_THM, wf_function_def] >>
  map_every qexists_tac [`ops`,`pc`,`tb`,`ret`,`sp`,`tp`] >> simp[]
QED
