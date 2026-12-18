Theory functionInlinerSiteReachCalls
Ancestors
  fcgReachableContext
  functionInlinerSiteReplayReturnBind contextActiveInstProps
  functionInlinerSiteShape
  functionInlinerSiteReachSync functionInlinerSiteReachOperands
  functionInlinerSiteCall functionInlinerSiteStep functionInlinerSiteRun
  o1LowerDloadJointPop lowerDloadPtrInvoke fnFrameBoundaryInvoke
  o1ContractSimplifyCfgSrcFrame functionInlinerOrigin frameRawProjection
  venomExecProps contextCodegenRelProps combin o1LowerDloadJointRelation
  finite_map venomExecSemantics functionInlinerSiteRel o1LowerDloadShared
  venomState frameExecutionPrefix functionInlinerSiteGuard unitTransformDefs
  o1LowerDloadOccurrence ptrDiscipline list venomInst venomWf
  functionInlinerContract o2FunctionInlinerContract o2PassContract o2UnitShapeDefs o2UnitShapeProps
  o1PassContract contextRawReachable contextCodegenRel
  o1LowerDloadSourceEntry o1LowerDloadEntryFetch allocaFrontierBound
  simplifyCfgAvailability unitShapeDefs ptrDisciplineCallCtx
  frameJointTransition o1LowerDloadJointInternalEffects ctxLookupAgreeHelpers
  functionInlinerSiteReachParamRoute functionInlinerSiteReplayReturnFrames
  venomInstProofs arithmetic words callLayoutDefs frameOriginHistory
  o1LowerDloadReadiness fnBlockBodyHelpers functionInlinerDefs
  frameOriginReachable o1LowerDloadJointRestore

Definition inl_reach_call_frame_def:
  inl_reach_call_frame c =
    <|cf_fn := c.rc_fn; cf_inst := c.rc_inst; cf_state := c.rc_state;
      cf_params := c.rc_params; cf_prov := c.rc_prov; cf_tvar := c.rc_taint.t_var|>
End

Definition inl_reach_call_occ_def:
  inl_reach_call_occ w =
    <|of_owner := w.rw_owner; of_prov := w.rw_occ; of_params := w.rw_occ_params|>
End

Definition inl_reach_call_cursor_def:
  inl_reach_call_cursor c ops fn i st =
    <|rc_stack := inl_reach_call_frame c :: c.rc_stack;
      rc_params := MAP (op_prov c.rc_prov) ops; rc_prov := FEMPTY;
      rc_taint := c.rc_taint with t_var := FEMPTY;
      rc_fn := fn; rc_inst := i; rc_state := st|>
End

Theorem inl_reach_call_param_ghost[local]:
  (!op. MEM op ops ==>
    inl_reach_prov sites dyn (op_prov H op) (op_prov G op)
      (op_prov tG (inl_map_operand ren op))) ==>
  inl_reach_param_ghost sites dyn
    (MAP (op_prov H) ops) (MAP (op_prov G) ops)
    (MAP (op_prov tG) (MAP (inl_map_operand ren) ops))
Proof
  simp[inl_reach_param_ghost_def, listTheory.LIST_REL_EL_EQN,
       listTheory.EL_ZIP, listTheory.EL_MAP] >> metis_tac[listTheory.EL_MEM]
QED

Triviality inl_reach_call_zero_params:
  inl_reach_zero_offsets f tG t /\
  (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v) /\
  eval_operands ops f.if_state = SOME args /\
  eval_operands (MAP (inl_map_operand f.if_var) ops) t = SOME targs ==>
  inl_reach_zero_param_offsets
    (MAP (op_prov f.if_occ) ops) (MAP (op_prov f.if_prov) ops)
    (MAP (op_prov tG) (MAP (inl_map_operand f.if_var) ops)) args targs
Proof
  simp[inl_eval_operands_list_rel, LIST_REL_EL_EQN, inl_reach_zero_param_offsets_def,
       EL_MAP, inl_reach_zero_offsets_def] >>
  rpt strip_tac >>
  `k < LENGTH ops` by decide_tac >>
  `?v. EL k ops = Var v` by
    (Cases_on `EL k ops` >> fs[EL_MAP, op_prov_def]) >>
  `~retpc_var f.if_fn v` by metis_tac[EL_MEM] >>
  qpat_assum `!n. _ ==> eval_operand (EL n ops) _ = _`
    (qspec_then `k` (drule_then assume_tac)) >>
  qpat_assum `!n. _ ==> eval_operand (inl_map_operand _ _) _ = _`
    (qspec_then `k` (drule_then assume_tac)) >>
  qpat_assum `EL k ops = Var v` (fn th =>
    qpat_x_assum `eval_operand (EL k ops) _ = _`
      (assume_tac o REWRITE_RULE [th, eval_operand_def]) >>
    qpat_x_assum `eval_operand (inl_map_operand _ (EL k ops)) _ = _`
      (assume_tac o REWRITE_RULE [th, inl_map_operand_def, eval_operand_def])) >>
  fs[EL_MAP, op_prov_def, inl_map_operand_def] >>
  qpat_assum `!v b0 b1 x. _ ==> ?y. _`
    (qspecl_then [`v`, `b0`, `b1`, `EL k args`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `y = EL k targs` by
    (qpat_assum `lookup_var (f.if_var v) t = SOME (EL k targs)`
       (fn th => fs[th])) >>
  metis_tac[]
QED

Theorem inl_reach_projected_call_params:
  inl_frame_projection discarded f s G H tv /\
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\
  inl_reach_zero_offsets f tG t /\
  (!v. MEM (Var v) ops ==> v NOTIN discarded /\ ~retpc_var f.if_fn v) /\
  eval_operands ops s = SOME args /\
  eval_operands (MAP (inl_map_operand f.if_var) ops) t = SOME targs ==>
  inl_reach_param_ghost sites dyn (MAP (op_prov H) ops)
    (MAP (op_prov G) ops) (MAP (op_prov tG) (MAP (inl_map_operand f.if_var) ops)) /\
  inl_reach_zero_param_offsets (MAP (op_prov H) ops) (MAP (op_prov G) ops)
    (MAP (op_prov tG) (MAP (inl_map_operand f.if_var) ops)) args targs
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `!op. MEM op ops ==> op_prov f.if_occ op = op_prov H op /\
    op_prov f.if_prov op = op_prov G op` by
    (Cases >> simp[op_prov_def] >>
     fs[inl_frame_projection_def, FLOOKUP_DRESTRICT] >> metis_tac[]) >>
  `MAP (op_prov f.if_occ) ops = MAP (op_prov H) ops /\
    MAP (op_prov f.if_prov) ops = MAP (op_prov G) ops` by simp[MAP_EQ_f] >>
  ntac 2 (qpat_x_assum `MAP _ ops = MAP _ ops` (SUBST1_TAC o GSYM)) >>
  conj_tac
  >- (irule inl_reach_call_param_ghost >> rpt strip_tac >>
      irule (cj 2 inl_reach_live_operand) >>
      conj_tac >- (qexists_tac `tt with t_var := f.if_tvar` >> simp[]) >>
      qexistsl_tac [`discarded`,`tt`] >>
      simp[] >> qx_gen_tac `v` >> disch_then SUBST_ALL_TAC >>
      `IS_SOME (eval_operand (Var v) s)` by
        (fs[inl_eval_operands_list_rel, LIST_REL_EL_EQN] >>
         metis_tac[MEM_EL, optionTheory.IS_SOME_EXISTS]) >>
      fs[eval_operand_def, lookup_var_def, FLOOKUP_DEF] >> metis_tac[]) >>
  irule inl_reach_call_zero_params >> simp[] >> metis_tac[]
QED

Theorem inl_reach_call_saved_push[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  inl_target_call C' w.rw_activation b ==>
  inl_saved_activations vs C' lo D site w.rw_sites w.rw_dyn b
    (inl_reach_call_frame s::s.rc_stack)
    (inl_reach_call_occ w::w.rw_occ_stack)
    ((w.rw_frame,w.rw_coframes,w.rw_activation)::w.rw_suspended) /\
  inl_reach_saved w.rw_sites w.rw_dyn
    (inl_reach_call_frame s::s.rc_stack)
    (inl_reach_call_occ w::w.rw_occ_stack)
    ((w.rw_frame,w.rw_coframes,w.rw_activation)::w.rw_suspended)
    (inl_reach_call_frame t::t.rc_stack)
Proof
  strip_tac >>
  fs[inl_reach_aligned_def, inl_site_boundary_def] >>
  simp[Once inl_saved_activations_def] >>
  simp[Once inl_reach_saved_def, inl_reach_call_frame_def,
       inl_reach_call_occ_def, inl_saved_frame_def] >>
  Cases_on `w.rw_coframes` >> fs[] >- metis_tac[SUBMAP_REFL] >>
  Cases_on `t'` >> gvs[inl_saved_frame_def] >> metis_tac[SUBMAP_REFL]
QED

Theorem inl_reach_call_setup_rel[local]:
  inl_R lo D tn sites dyn ids (f::fs) t /\
  setup_callee fn args f.if_state = SOME cs /\
  setup_callee tf targs t = SOME ct ==>
  inl_R lo D (tn with t_var := FEMPTY) sites dyn ids
    [<|if_fn := fn; if_state := cs; if_owner := n; if_var := I;
       if_alloca_id := I; if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY|>] ct /\
  inl_available I cs ct /\
  cs.vs_params = args /\ ct.vs_params = targs /\
  cs.vs_fmp = f.if_state.vs_fmp /\ ct.vs_fmp = t.vs_fmp
Proof
  strip_tac >>
  `~NULL tf.fn_blocks` by (Cases_on `tf.fn_blocks` >> fs[setup_callee_def]) >>
  drule_all inl_retained_invoke_entry >>
  disch_then (qspecl_then [`targs`, `n`, `ids`, `I`] strip_assume_tac) >>
  gvs[inl_R_def, LET_THM, inl_available_def, ld_shared_agree_def,
      setup_callee_def, lookup_var_def, AllCaseEqs()]
QED

Theorem inl_reach_call_resolve[local]:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  active_inst caller ci s /\ MEM caller (reachable_ctx C).ctx_functions /\
  ci.inst_opcode = INVOKE /\ decode_invoke ci = SOME (nm,ops) /\
  lookup_function nm C'.ctx_functions = SOME tf ==>
  ?fn. lookup_function nm C.ctx_functions = SOME fn /\
       MEM fn (reachable_ctx C).ctx_functions /\
       o1_fn_shape (reachable_ctx C) fn /\
       tf = (if fn = site.site_caller then site.site_target else fn)
Proof
  strip_tac >>
  `MEM ci (fn_insts caller)` by metis_tac[active_inst_mem_fn_insts] >>
  drule_all inliner_root_invoke >> strip_tac >>
  `nm = callee.fn_name` by fs[decode_invoke_def, AllCaseEqs()] >>
  `MEM callee C.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
  `lookup_function nm C.ctx_functions = SOME callee` by
    metis_tac[inliner_reachable_fn_lookup_self] >>
  `o1_fn_shape (reachable_ctx C) callee` by
    fs[inliner_shape_ok_def, LET_THM, o1_ctx_shape_def, EVERY_MEM] >>
  qexists_tac `callee` >> asm_rewrite_tac[] >>
  fs[inl_site_layout_def, LET_THM] >>
  `nm = site.site_caller.fn_name <=> callee = site.site_caller` by
    metis_tac[optionTheory.SOME_11] >>
  qpat_assum `!nm. lookup_function nm C'.ctx_functions = _`
    (qspec_then `callee.fn_name` assume_tac) >>
  Cases_on `callee = site.site_caller` >> gvs[]
QED

Triviality inl_reach_source_call_entry_at:
  o1_fn_shape_at shape (reachable_ctx C) fn ==>
  ?cs i. setup_callee fn args s = SOME cs /\
        enters_block fn cs cs /\ active_inst fn i cs
Proof
  Cases_on `shape` >> strip_tac >>
  fs[o1_fn_shape_at_def, o1_fn_shape_def, fn_shape_ok_def, fn_shape_ok_at_components] >>
  `?cs. setup_callee fn args s = SOME cs` by
    (Cases_on `fn.fn_blocks` >> fs[fn_entry_label_def, entry_block_def, setup_callee_def]) >>
  `enters_block fn cs cs` by metis_tac[dload_setup_no_phi_entry] >>
  `?i. active_inst fn i cs` by metis_tac[ld_wf_enters_block_fetch] >>
  metis_tac[]
QED

Triviality inl_reach_source_call_entry:
  o1_fn_shape (reachable_ctx C) fn ==>
  ?cs i. setup_callee fn args s = SOME cs /\
        enters_block fn cs cs /\ active_inst fn i cs
Proof
  ACCEPT_TAC (REWRITE_RULE [o1_fn_shape_at_def]
    (Q.INST [`shape` |-> `ShapeO1`] inl_reach_source_call_entry_at))
QED

Theorem inl_reach_plain_operands:
  EVERY (\op. ~is_label_operand op) ops /\
  (!v. MEM (Var v) ops ==> IS_SOME (lookup_var v s)) ==>
  EVERY (\op. IS_SOME (eval_operand op s)) ops
Proof
  simp[EVERY_MEM] >> strip_tac >> Cases >> simp[eval_operand_def] >>
  strip_tac >> qpat_assum `!op. MEM op ops ==> ~is_label_operand op` drule >>
  simp[stackPlanTypesTheory.is_label_operand_def]
QED

Theorem inl_reach_invoke_progress_at:
  inliner_shape_ok_at shape C /\ o1_run_state_ok vs /\
  frame_reachable vs C stk PG G tn fn i s /\ i.inst_opcode = INVOKE ==>
  ?dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) NONE dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac inl_reach_source_shape_at >>
  drule_all_then strip_assume_tac inl_reach_source_cursor_at >>
  drule_then assume_tac scfg_frame_reachable_active >>
  drule_all_then strip_assume_tac inliner_root_invoke_at >>
  `MEM callee C.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
  `lookup_function callee.fn_name C.ctx_functions = SOME callee` by
    metis_tac[inliner_shape_ctx_wf_at, ctx_wf_lookup_function_self] >>
  `o1_fn_shape_at shape (reachable_ctx C) callee` by
    metis_tac[inliner_reachable_fn_shape_at] >>
  `EVERY (\op. ~is_label_operand op) args` by
    metis_tac[inst_shape_ok_at_invoke_args] >>
  `EVERY (\op. IS_SOME (eval_operand op s)) args` by
    (irule inl_reach_plain_operands >> simp[]) >>
  `?vals. eval_operands args s = SOME vals` by
    fs[GSYM ld_eval_operands_defined, optionTheory.IS_SOME_EXISTS] >>
  `?cs j. setup_callee callee vals s = SOME cs /\
          enters_block callee cs cs /\ active_inst callee j cs` by
    metis_tac[inl_reach_source_call_entry_at] >>
  simp[joint_transition_call_iff] >>
  qexistsl_tac [`callee.fn_name`,`args`,`callee`,`vals`,`cs`,`cs`,`j`] >>
  simp[decode_invoke_def]
QED

Theorem inl_reach_invoke_progress:
  inliner_shape_ok C /\ o1_run_state_ok vs /\
  frame_reachable vs C stk PG G tn fn i s /\ i.inst_opcode = INVOKE ==>
  ?dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) NONE dst
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_reach_invoke_progress_at))
QED

Theorem inl_reach_entry_frame:
  !vs C stk PG G tn fn i s.
    frame_reachable vs C stk PG G tn fn i s ==>
    C.ctx_entry = SOME (if stk = [] then fn.fn_name else (LAST stk).cf_fn.fn_name)
Proof
  ho_match_mp_tac frame_reachable_ind >> simp[] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- metis_tac[lookup_function_selected_name]
  >> Cases_on `stk` >> gvs[]
QED

Triviality inl_reach_prefix_parameters:
  !C fn entry i s. execution_prefix C fn entry i s ==> s.vs_params = entry.vs_params
Proof
  ho_match_mp_tac execution_prefix_ind >> simp[] >>
  metis_tac[inl_replay_enter_fields, inl_replay_term_fields, step_preserves_params]
QED

Theorem inl_reach_source_call_layout_at:
  inliner_shape_ok_at shape C /\
  frame_reachable vs C (f::stk) PG G tn fn i s ==>
  active_inst f.cf_fn f.cf_inst f.cf_state /\ f.cf_inst.inst_opcode = INVOKE /\
  wf_function f.cf_fn /\
  IS_SOME (fn_retpc_param fn) /\
  SUC (LENGTH s.vs_params) = LENGTH (get_params (fn_entry_insts fn)) /\
  EVERY (\r. raw_return_user_arity r = SOME (LENGTH f.cf_inst.inst_outputs))
    (fn_return_insts fn)
Proof
  strip_tac >>
  drule_all_then strip_assume_tac inl_reach_source_shape_at >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  drule_all frame_reachable_prefix_stack >>
  simp[matched_prefix_stack_def] >> strip_tac >>
  `MEM f.cf_fn (reachable_ctx C).ctx_functions` by
    metis_tac[raw_prefix_in_reachable_ctx, inliner_shape_ctx_wf_at] >>
  `MEM f.cf_inst (fn_insts f.cf_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `f.cf_inst.inst_operands = Label fn.fn_name :: ops` by
    (drule_then assume_tac lookup_function_selected_name >>
     gvs[decode_invoke_def, AllCaseEqs()]) >>
  `s.vs_params = args` by
    metis_tac[inl_reach_prefix_parameters, setup_callee_frame] >>
  `LENGTH args = LENGTH ops` by metis_tac[eval_operands_some_length] >>
  Cases_on `shape` >>
  qpat_x_assum `inliner_shape_ok_at _ C` mp_tac >>
  simp[inliner_shape_ok_at_def, inliner_shape_ok_def, LET_THM] >> strip_tac >>
  qpat_assum `!caller inst callee args. _ ==> IS_SOME (fn_retpc_param callee) /\ _`
    (qspecl_then [`f.cf_fn`,`f.cf_inst`,`fn`,`ops`] mp_tac) >>
  simp[rotate_invoke_ops_def]
QED

Theorem inl_reach_source_call_layout:
  inliner_shape_ok C /\
  frame_reachable vs C (f::stk) PG G tn fn i s ==>
  active_inst f.cf_fn f.cf_inst f.cf_state /\ f.cf_inst.inst_opcode = INVOKE /\
  wf_function f.cf_fn /\
  IS_SOME (fn_retpc_param fn) /\
  SUC (LENGTH s.vs_params) = LENGTH (get_params (fn_entry_insts fn)) /\
  EVERY (\r. raw_return_user_arity r = SOME (LENGTH f.cf_inst.inst_outputs))
    (fn_return_insts fn)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_reach_source_call_layout_at))
QED

Theorem inl_reach_param_source_step_at:
  inliner_shape_ok_at shape C /\ frame_reachable vs C stk PG G tn fn i s /\
  i.inst_opcode = PARAM ==>
  ?post. step_inst_base i s = OK post
Proof
  strip_tac >> drule_all_then strip_assume_tac inl_reach_source_shape_at >>
  Cases_on `stk`
  >- (drule_then assume_tac inl_reach_entry_frame >>
      `(reachable_ctx C).ctx_entry = SOME fn.fn_name` by fs[reachable_ctx_def] >>
      Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def, entry_fn_no_params_def, EVERY_MEM] >>
      qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> ~is_param_opcode inst.inst_opcode`
        (qspec_then `i` mp_tac) >> simp[is_param_opcode_def]) >>
  drule_all_then strip_assume_tac inl_reach_source_call_layout_at >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  `canonical_param_prefix fn` by
    (drule_all_then assume_tac frameRawProjectionTheory.frame_reachable_raw >>
     drule_all_then strip_assume_tac inliner_raw_prefix_shape_at >> simp[]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_then assume_tac scfg_frame_reachable_active >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  `is_param_opcode i.inst_opcode` by simp[is_param_opcode_def] >>
  drule_all_then strip_assume_tac inl_reach_param_source_fetch >>
  `s.vs_inst_idx < LENGTH s.vs_params` by
    (qpat_x_assum `i.inst_opcode = PARAM ==> _` mp_tac >>
     fs[GSYM arithmeticTheory.ADD1, optionTheory.IS_SOME_EXISTS]) >>
  `w2n ((n2w s.vs_inst_idx):256 word) < LENGTH s.vs_params` by
    (simp[w2n_n2w] >> irule LESS_EQ_LESS_TRANS >>
     qexists_tac `s.vs_inst_idx` >> simp[MOD_LESS_EQ]) >>
  simp[step_inst_base_opcode_eqs, LET_THM]
QED

Theorem inl_reach_param_source_step:
  inliner_shape_ok C /\ frame_reachable vs C stk PG G tn fn i s /\
  i.inst_opcode = PARAM ==>
  ?post. step_inst_base i s = OK post
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_reach_param_source_step_at))
QED

Theorem inl_reach_return_progress_at:
  inliner_shape_ok_at shape C /\ o1_run_state_ok vs /\
  joint_config_reachable vs C (JointConfig stk PG G tn fn i s oms om hs h) /\
  MEM i.inst_opcode [RET; RETFMP] ==>
  ?ev dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `joint_config_reachable _ _ _`
    (assume_tac o REWRITE_RULE [joint_config_reachable_def]) >>
  `frame_reachable vs C stk PG G tn fn i s` by
    metis_tac[joint_origin_history_erasure, origin_frame_erasure] >>
  drule_all_then strip_assume_tac inl_reach_source_shape_at >>
  Cases_on `stk`
  >- (drule_then assume_tac inl_reach_entry_frame >>
      `(reachable_ctx C).ctx_entry = SOME fn.fn_name` by fs[reachable_ctx_def] >>
      Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def, entry_fn_no_return_def, EVERY_MEM] >>
      qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> ~MEM inst.inst_opcode _`
        (qspec_then `i` mp_tac) >> simp[MEM] >> fs[MEM]) >>
  rename1 `frame_reachable _ _ (f::stk) _ _ _ _ _ _` >>
  drule_all_then strip_assume_tac inl_reach_source_call_layout_at >>
  `MEM i (fn_return_insts fn)` by
    fs[fn_return_insts_def, fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
       MEM_FILTER, is_raw_return_opcode_def] >>
  `raw_return_user_arity i = SOME (LENGTH f.cf_inst.inst_outputs)` by
    fs[EVERY_MEM] >>
  `~NULL i.inst_operands /\ LENGTH i.inst_operands - 1 = LENGTH f.cf_inst.inst_outputs` by
    gvs[MEM, raw_return_user_arity_def, AllCaseEqs()] >>
  drule_all_then strip_assume_tac inl_reach_source_cursor_at >>
  `label_positions_ok i` by
    (mp_tac (Q.INST [`shape` |-> `shape`, `inst` |-> `i`]
       (SPEC_ALL inst_shape_ok_at_regular_opcode)) >>
     fs[MEM, inst_shape_ok_def]) >>
  `EVERY (\op. ~is_label_operand op) i.inst_operands` by
    (irule label_positions_ok_other >> fs[MEM]) >>
  `EVERY (\op. IS_SOME (eval_operand op s)) i.inst_operands` by
    (irule inl_reach_plain_operands >> simp[]) >>
  `?vals. eval_operands i.inst_operands s = SOME vals` by
    fs[GSYM ld_eval_operands_defined, optionTheory.IS_SOME_EXISTS] >>
  `LENGTH vals = LENGTH i.inst_operands` by metis_tac[eval_operands_some_length] >>
  `vals <> []` by (Cases_on `vals` >> gvs[]) >>
  `?ret. step_inst 0 C i s = IntRet ret s /\ ret.iret_values = FRONT vals` by
    (Cases_on `vals` >> gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, MEM]) >>
  `?post. bind_outputs f.cf_inst.inst_outputs ret.iret_values
     (adopt_return_fmp ret (merge_callee_state f.cf_state s)) = SOME post` by
    simp[bind_outputs_def, rich_listTheory.LENGTH_FRONT] >>
  `post.vs_current_bb = f.cf_state.vs_current_bb` by
    (drule ld_bind_outputs_vars_only >> disch_then (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  `?j. active_inst f.cf_fn j (post with vs_inst_idx := SUC f.cf_state.vs_inst_idx)` by
    (irule ld_nonterminator_successor >> simp[] >>
     qexists_tac `f.cf_inst` >> simp[is_terminator_def]) >>
  drule_then strip_assume_tac joint_origin_history_endpoints >>
  Cases_on `oms` >> Cases_on `hs` >> gvs[] >>
  qexists_tac `SOME (OriginResume 0 fn i s ret s post)` >>
  simp[joint_transition_return] >> metis_tac[scfg_frame_reachable_active]
QED

Theorem inl_reach_return_progress:
  inliner_shape_ok C /\ o1_run_state_ok vs /\
  joint_config_reachable vs C (JointConfig stk PG G tn fn i s oms om hs h) /\
  MEM i.inst_opcode [RET; RETFMP] ==>
  ?ev dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev dst
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_reach_return_progress_at))
QED

Theorem inl_reach_call_entry[local]:
  inl_site_layout C C' id ist ist' site /\
  o1_fn_shape (reachable_ctx C) fn /\
  tf = (if fn = site.site_caller then site.site_target else fn) /\
  setup_callee tf targs t = SOME ct /\ enters_block tf ct ts ==>
  ts = ct /\ fn_entry_label fn = fn_entry_label tf /\
  ?cs i. setup_callee fn args s = SOME cs /\
        enters_block fn cs cs /\ active_inst fn i cs
Proof
  strip_tac >>
  `?cs i. setup_callee fn args s = SOME cs /\
          enters_block fn cs cs /\ active_inst fn i cs` by
    metis_tac[inl_reach_source_call_entry] >>
  fs[o1_fn_shape_def, fn_shape_ok_def] >>
  `ct.vs_prev_bb = NONE` by
    metis_tac[frameOriginHistoryCompletedWritesTheory.setup_callee_no_predecessor] >>
  `cs.vs_current_bb = fn.fn_name /\ cs.vs_prev_bb = NONE` by
    metis_tac[setup_callee_props, optionTheory.SOME_11,
      frameOriginHistoryCompletedWritesTheory.setup_callee_no_predecessor] >>
  `fn_entry_label tf = SOME fn.fn_name` by
    (Cases_on `fn = site.site_caller` >> fs[inl_site_layout_def, LET_THM] >>
     irule (cj 1 inl_site_caller_entry) >> simp[] >> metis_tac[]) >>
  `ct.vs_current_bb = fn.fn_name` by
    (qpat_assum `setup_callee tf targs t = SOME ct` (mp_tac o MATCH_MP setup_callee_props) >> simp[]) >>
  `ct.vs_inst_idx = 0` by metis_tac[setup_callee_props] >>
  `ct = ct with <|vs_prev_bb := NONE; vs_current_bb := fn.fn_name; vs_inst_idx := 0|>` by
    simp[venom_state_component_equality] >>
  `enters_block fn ct ct` by
    (qpat_assum `ct = ct with <|vs_prev_bb := NONE; vs_current_bb := _; vs_inst_idx := 0|>` (fn th =>
       drule_all dload_no_phi_entry >>
       disch_then (qspecl_then [`ct`, `ct`] (mp_tac o REWRITE_RULE [GSYM th]))) >>
     simp[]) >>
  `enters_block tf ct ct` by
    (Cases_on `fn = site.site_caller` >> gvs[] >>
     fs[inl_site_layout_def, LET_THM] >>
     drule (cj 2 inl_site_caller_entry) >> disch_then irule >>
     fs[] >> metis_tac[]) >>
  `ts = ct` by (gvs[enters_block_def] >> metis_tac[optionTheory.SOME_11, exec_result_11]) >>
  simp[] >> metis_tac[]
QED

Theorem inl_reach_call_values[local]:
  !ops ys.
  inl_R lo D tn sites dyn ids (f::fs) t /\ f.if_tvar = tn.t_var /\
  (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v /\ IS_SOME (lookup_var v f.if_state)) /\
  (!op. MEM op ops ==> op_taint tn op = {}) /\
  eval_operands (MAP (inl_map_operand f.if_var) ops) t = SOME ys ==>
  ?xs. eval_operands ops f.if_state = SOME xs /\
       inl_param_values sites dyn (w2n t.vs_fmp) (MAP (op_prov f.if_occ) ops)
         (MAP (op_prov f.if_prov) ops) xs ys
Proof
  Induct >> simp[eval_operands_def, inl_param_values_def] >>
  rpt gen_tac >> strip_tac >>
  gvs[eval_operands_def, AllCaseEqs()] >>
  rename1 `eval_operand (inl_map_operand f.if_var h) t = SOME y` >>
  drule inl_R_vars_labels >> strip_tac >>
  `?x. eval_operand h f.if_state = SOME x` by
    metis_tac[inl_mapped_eval_defined_back, optionTheory.IS_SOME_EXISTS] >>
  `inl_value_agree_bounded sites dyn (w2n t.vs_fmp) (op_prov f.if_occ h) (op_prov f.if_prov h) {} x y` by
    (`!v. h = Var v ==> ~retpc_var f.if_fn v` by metis_tac[] >>
     drule_all inl_eval_mapped_operand_vars_bounded >> simp[]) >>
  qexists_tac `x::xs` >> fs[inl_param_values_def] >>
  Cases >> simp[]
QED

Theorem inl_reach_call_source_shape[local]:
  inliner_shape_ok C /\ o1_run_state_ok vs /\
  inl_reach_guarded vs C s /\ inl_reach_active s /\
  MEM s.rc_fn (reachable_ctx C).ctx_functions /\
  s.rc_inst.inst_opcode = INVOKE /\ decode_invoke s.rc_inst = SOME (nm,ops) ==>
  !v. MEM (Var v) ops ==> ~retpc_var s.rc_fn v /\ IS_SOME (lookup_var v s.rc_state)
Proof
  strip_tac >> gen_tac >> strip_tac >>
  `s.rc_inst.inst_operands = Label nm::ops /\ MEM (Var v) s.rc_inst.inst_operands` by
    gvs[decode_invoke_def, AllCaseEqs()] >>
  fs[inl_reach_guarded_def] >> drule guarded_frame_reachable_plain >> strip_tac >>
  drule_all inl_reach_source_shape >> strip_tac >>
  conj_tac >- metis_tac[invoke_arguments_not_retpc] >>
  metis_tac[inl_reach_source_cursor]
QED

Definition inl_reach_return_cursor_def:
  inl_reach_return_cursor c cf stk i st =
    let keep = COMPL (set cf.cf_inst.inst_outputs) in
      <|rc_stack := stk; rc_params := cf.cf_params;
        rc_prov := DRESTRICT cf.cf_prov keep;
        rc_taint := c.rc_taint with t_var := DRESTRICT cf.cf_tvar keep;
        rc_fn := cf.cf_fn; rc_inst := i;
        rc_state := st with vs_inst_idx := SUC cf.cf_state.vs_inst_idx|>
End

Theorem inl_reach_return_step:
  si.inst_opcode = RET /\ ti.inst_opcode = RET /\
  si.inst_operands = ops ++ [pc] /\ ti.inst_operands = ops ++ [pc] /\
  eval_operands ops s = eval_operands ops t /\ IS_SOME (eval_operand pc s) /\
  step_inst fuel C' ti t = IntRet ret te ==>
  step_inst 0 C si s = IntRet ret s /\ ret.iret_adopt_fmp = NONE /\ te = t
Proof
  strip_tac >>
  `ti.inst_opcode <> INVOKE /\ si.inst_opcode <> INVOKE` by simp[] >>
  `step_inst_base ti t = IntRet ret te` by
    (qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >> simp[step_inst_non_invoke]) >>
  `eval_operands ops t = SOME ret.iret_values /\ ret.iret_adopt_fmp = NONE /\ te = t` by
    metis_tac[inl_ret_values] >>
  `?tok. eval_operand pc s = SOME tok` by (Cases_on `eval_operand pc s` >> gvs[]) >>
  `eval_operands si.inst_operands s = SOME (ret.iret_values ++ [tok])` by
    simp[venomOperandPropsTheory.eval_operands_append, eval_operands_def] >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >>
  Cases_on `ret` >> Cases_on `l` >>
  gvs[rich_listTheory.FRONT_APPEND, FRONT_DEF, internal_return_component_equality]
QED

Theorem inl_reach_return_guarded:
  inl_reach_guarded vs C s /\ inl_reach_active s /\ s.rc_stack = cf::stk /\
  inliner_checked_reachable vs C s.rc_stack s.rc_params s.rc_prov
    s.rc_taint s.rc_fn s.rc_inst s.rc_state /\ inliner_headroom_at C s.rc_state /\
  s.rc_inst.inst_opcode = RET /\ step_inst fuel C s.rc_inst s.rc_state = IntRet ret s.rc_state /\
  ret.iret_adopt_fmp = NONE /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (merge_callee_state cf.cf_state s.rc_state) = SOME sp /\
  active_inst cf.cf_fn i (sp with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) ==>
  inl_reach_guarded vs C (inl_reach_return_cursor s cf stk i sp) /\
  inliner_checked_reachable vs C stk cf.cf_params
    (DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)))
    (s.rc_taint with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs)))
    cf.cf_fn i (sp with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)
Proof
  simp[inl_reach_guarded_def, inl_reach_active_def, inl_reach_return_cursor_def, LET_THM] >>
  strip_tac >>
  `inliner_allocation_fits vs C s.rc_inst s.rc_state` by
    simp[inliner_allocation_fits_def, dalloca_no_wrap_def] >>
  `~cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state` by
    (drule_then assume_tac guarded_frame_reachable_plain >>
     drule inliner_nonwindow_checked_reach >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def]) >>
  conj_tac
  >- (irule guarded_frame_reachable_ret >> simp[] >>
      qexistsl_tac [`s.rc_prov`, `s.rc_params`, `s.rc_fn`, `fuel`, `ret`,
                    `s.rc_inst`, `s.rc_state`, `s.rc_state`] >>
      simp[adopt_return_fmp_def] >> metis_tac[]) >>
  fs[inliner_checked_reachable_def] >>
  irule frame_reachable_while_ret >> simp[] >>
  qexistsl_tac [`s.rc_prov`, `s.rc_params`, `s.rc_fn`, `fuel`, `ret`,
                `s.rc_inst`, `s.rc_state`, `s.rc_state`] >>
  simp[adopt_return_fmp_def] >> metis_tac[]
QED

Theorem inl_reach_return_occurrence:
  occ_frame_reachable vs C (cf::stk) s.rc_params s.rc_prov s.rc_taint
    s.rc_fn s.rc_inst s.rc_state n owner (ofr::U) B HP H /\
  occurrence_annotation_ok (dyn_floor C vs) n owner (ofr::U) B HP H
    (cf::stk) s.rc_params s.rc_prov s.rc_state /\
  inl_reach_active s /\
  step_inst fuel C s.rc_inst s.rc_state = IntRet ret s.rc_state /\
  ret.iret_adopt_fmp = NONE /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (merge_callee_state cf.cf_state s.rc_state) = SOME sp /\
  active_inst cf.cf_fn i (sp with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) ==>
  occ_frame_reachable vs C stk (inl_reach_return_cursor s cf stk i sp).rc_params (inl_reach_return_cursor s cf stk i sp).rc_prov (inl_reach_return_cursor s cf stk i sp).rc_taint (inl_reach_return_cursor s cf stk i sp).rc_fn (inl_reach_return_cursor s cf stk i sp).rc_inst
    (inl_reach_return_cursor s cf stk i sp).rc_state n ofr.of_owner U (DRESTRICT B {id | FST id <> owner}) ofr.of_params (DRESTRICT ofr.of_prov (COMPL (set cf.cf_inst.inst_outputs))) /\
  occurrence_annotation_ok (dyn_floor C vs) n ofr.of_owner U (DRESTRICT B {id | FST id <> owner}) ofr.of_params (DRESTRICT ofr.of_prov (COMPL (set cf.cf_inst.inst_outputs)))
    stk (inl_reach_return_cursor s cf stk i sp).rc_params (inl_reach_return_cursor s cf stk i sp).rc_prov (inl_reach_return_cursor s cf stk i sp).rc_state
Proof
  simp[inl_reach_active_def, inl_reach_return_cursor_def, LET_THM] >> strip_tac >>
  `bind_outputs cf.cf_inst.inst_outputs ret.iret_values
     (adopt_return_fmp ret (merge_callee_state cf.cf_state s.rc_state)) = SOME sp` by
    simp[adopt_return_fmp_def] >>
  conj_tac >- metis_tac[occ_frame_reachable_ret] >>
  drule_all occurrence_annotation_return >> simp[]
QED

Theorem inl_reach_return_activation:
  inl_at_activation vs C a /\ inl_at_activation vs C child /\
  inl_target_call C a child /\ wf_function child.ia_fn /\
  step_inst fuel C child.ia_inst child.ia_state = IntRet ret child.ia_state /\
  ret.iret_adopt_fmp = NONE /\
  bind_outputs a.ia_inst.inst_outputs ret.iret_values
    (merge_callee_state a.ia_state child.ia_state) = SOME post /\
  active_inst a.ia_fn i (post with vs_inst_idx := SUC a.ia_state.vs_inst_idx) ==>
  inl_at_activation vs C
    (a with <|ia_inst := i; ia_state := post with vs_inst_idx := SUC a.ia_state.vs_inst_idx|>)
Proof
  simp[inl_at_activation_def, inl_target_call_def] >> strip_tac >>
  `bind_outputs a.ia_inst.inst_outputs ret.iret_values
     (adopt_return_fmp ret (merge_callee_state a.ia_state child.ia_state)) = SOME post` by
    simp[adopt_return_fmp_def] >>
  drule_all inl_retained_return_prefix >> simp[]
QED

Definition inl_reach_return_frame_def:
  inl_reach_return_frame f outs post =
    let keep = COMPL (set outs) in
      f with <|if_state := post;
        if_occ := DRESTRICT f.if_occ keep;
        if_prov := DRESTRICT f.if_prov keep;
        if_tvar := DRESTRICT f.if_tvar keep|>
End

Theorem inl_reach_return_zero_offsets:
  inl_reach_zero_offsets f tG t /\ t0.vs_vars = t.vs_vars /\
  bind_outputs outs vals (merge_callee_state f.if_state u) = SOME sp /\
  bind_outputs touts tvals t0 = SOME tp /\ post.vs_vars = tp.vs_vars /\
  source_post.vs_vars = sp.vs_vars ==>
  inl_reach_zero_offsets
    (inl_reach_return_frame f outs source_post)
    (DRESTRICT tG (COMPL (set touts))) post
Proof
  simp[inl_reach_zero_offsets_def, inl_reach_return_frame_def, LET_THM,
       FLOOKUP_DRESTRICT] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  `~MEM v outs /\ ~MEM (f.if_var v) touts` by gvs[AllCaseEqs()] >>
  `lookup_var v sp = lookup_var v (merge_callee_state f.if_state u) /\
   lookup_var (f.if_var v) tp = lookup_var (f.if_var v) t0` by
    metis_tac[tailMergeStepTheory.bind_outputs_lookup_outside] >>
  fs[lookup_var_def, merge_callee_state_def] >>
  metis_tac[]
QED

Theorem inl_reach_return_coframe_zero_offsets:
  EVERY (\g. inl_reach_zero_offsets g tG t) fs /\
  bind_outputs outs vals (merge_callee_state t tu) = SOME tp ==>
  EVERY (\g. inl_reach_zero_offsets g
    (DRESTRICT tG (COMPL (set outs))) (tp with vs_inst_idx := i)) fs
Proof
  simp[EVERY_MEM, inl_reach_zero_offsets_def, FLOOKUP_DRESTRICT] >>
  rpt strip_tac >>
  `~MEM (g.if_var v) outs` by gvs[AllCaseEqs()] >>
  `lookup_var (g.if_var v) tp = lookup_var (g.if_var v) (merge_callee_state t tu)` by
    metis_tac[tailMergeStepTheory.bind_outputs_lookup_outside] >>
  fs[lookup_var_def, merge_callee_state_def] >>
  metis_tac[]
QED

Theorem inl_reach_return_live_ghost:
  inl_reach_live_ghost discarded sites dyn f tG tv /\ INJ f.if_var UNIV UNIV /\
  bind_outputs outs vals (merge_callee_state f.if_state u) = SOME post ==>
  inl_reach_live_ghost (discarded DIFF set outs) sites dyn
    (inl_reach_return_frame f outs (post with vs_inst_idx := idx))
    (DRESTRICT tG (COMPL (set (MAP f.if_var outs))))
    (DRESTRICT tv (COMPL (set (MAP f.if_var outs))))
Proof
  simp[inl_reach_live_ghost_def, inl_reach_return_frame_def, LET_THM] >>
  strip_tac >> gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `MEM v outs`
  >- (`MEM (f.if_var v) (MAP f.if_var outs)` by metis_tac[MEM_MAP] >>
      simp[FLOOKUP_DRESTRICT, inl_reach_prov_def, op_taint_def]) >>
  `~MEM (f.if_var v) (MAP f.if_var outs)` by
    (fs[MEM_MAP, pred_setTheory.INJ_DEF] >> metis_tac[]) >>
  `lookup_var v post = lookup_var v (merge_callee_state f.if_state u)` by
    metis_tac[tailMergeStepTheory.bind_outputs_lookup_outside] >>
  `v IN FDOM f.if_state.vs_vars` by
    (Cases_on `v IN FDOM f.if_state.vs_vars` >>
     gvs[lookup_var_def, merge_callee_state_def, FLOOKUP_DEF]) >>
  `v NOTIN discarded` by fs[] >>
  first_x_assum (drule_then assume_tac) >>
  fs[FLOOKUP_DRESTRICT, op_taint_def]
QED

Theorem inl_reach_return_ghost:
  inl_reach_frame_ghost sites dyn f tG tv /\ INJ f.if_var UNIV UNIV /\
  bind_outputs outs vals (merge_callee_state f.if_state u) = SOME post ==>
  inl_reach_frame_ghost sites dyn
    (inl_reach_return_frame f outs (post with vs_inst_idx := idx))
    (DRESTRICT tG (COMPL (set (MAP f.if_var outs))))
    (DRESTRICT tv (COMPL (set (MAP f.if_var outs))))
Proof
  mp_tac (Q.INST [`discarded` |-> `{}:string set`] (SPEC_ALL inl_reach_return_live_ghost)) >>
  simp[inl_reach_live_ghost_def, inl_reach_frame_ghost_def]
QED

Theorem inl_reach_return_coframe_live_ghost:
  EVERY (\g. inl_reach_live_ghost (discarded g.if_owner) sites dyn g tG tv) fs /\
  (!g v k. MEM g fs /\ MEM v outs /\ k IN FDOM g.if_state.vs_vars ==>
    g.if_var k <> ren v) ==>
  EVERY (\g. inl_reach_live_ghost (discarded g.if_owner) sites dyn g
    (DRESTRICT tG (COMPL (set (MAP ren outs))))
    (DRESTRICT tv (COMPL (set (MAP ren outs))))) fs
Proof
  simp[EVERY_MEM, inl_reach_live_ghost_def] >> rpt strip_tac >>
  `~MEM (g.if_var v) (MAP ren outs)` by (simp[MEM_MAP] >> metis_tac[]) >>
  fs[FLOOKUP_DRESTRICT, op_taint_def] >> metis_tac[]
QED

Theorem inl_reach_return_coframe_ghost:
  EVERY (\g. inl_reach_frame_ghost sites dyn g tG tv) fs /\
  (!g v k. MEM g fs /\ MEM v outs /\ k IN FDOM g.if_state.vs_vars ==>
    g.if_var k <> ren v) ==>
  EVERY (\g. inl_reach_frame_ghost sites dyn g
    (DRESTRICT tG (COMPL (set (MAP ren outs))))
    (DRESTRICT tv (COMPL (set (MAP ren outs))))) fs
Proof
  mp_tac (Q.INST [`discarded` |-> `K ({}:string set)`]
    (SPEC_ALL inl_reach_return_coframe_live_ghost)) >>
  simp[inl_reach_live_ghost_def, inl_reach_frame_ghost_def]
QED

Theorem inl_reach_return_position:
  inl_site_frame_position site f fs a /\
  (f.if_fn = site.site_caller /\ fs = [] ==>
   ~(f.if_state.vs_current_bb = site.site_block.bb_label /\
     f.if_state.vs_inst_idx = site.site_index)) /\
  bind_outputs outs vals (merge_callee_state f.if_state s) = SOME post /\
  bind_outputs touts vals (merge_callee_state a.ia_state t) = SOME tp ==>
  inl_site_frame_position site
    (inl_reach_return_frame f outs (next_inst post)) fs
    (a with <|ia_inst := i; ia_state := next_inst tp|>)
Proof
  strip_tac >> imp_res_tac inl_replay_bind_fields >>
  Cases_on `fs`
  >- (Cases_on `f.if_fn = site.site_caller`
      >- (fs[inl_site_frame_position_def, inl_reach_return_frame_def, LET_THM] >>
          `inl_caller_pc site.site_block.bb_label site.site_index site.site_return post tp` by
            fs[inl_caller_pc_def] >>
          irule inl_caller_pc_next >> fs[]) >>
      fs[inl_site_frame_position_def, inl_reach_return_frame_def, LET_THM, next_inst_def]) >>
  fs[inl_site_frame_position_def, inl_reach_return_frame_def, LET_THM,
     next_inst_def, inl_clone_pc_def]
QED

Theorem inl_reach_return_values_exact:
  inl_R lo D tn0 sites dyn clone_ids (f::fs) a /\
  inl_site_memory_agree sites dyn lo tn.t_mem s.vs_memory t.vs_memory /\
  ld_shared_agree D f.if_state.vs_call_ctx.cc_address tn s t /\
  s.vs_returndata = t.vs_returndata /\
  ALL_DISTINCT outs /\ INJ f.if_var UNIV UNIV /\
  (!g v k. MEM g fs /\ MEM v outs /\ k IN FDOM g.if_state.vs_vars ==>
    g.if_var k <> f.if_var v) /\
  ret.iret_adopt_fmp = NONE /\
  bind_outputs (MAP f.if_var outs) ret.iret_values (merge_callee_state a t) = SOME tp ==>
  ?sp. bind_outputs outs ret.iret_values (merge_callee_state f.if_state s) = SOME sp /\
      inl_R lo D (tn with t_var := DRESTRICT f.if_tvar (COMPL (set outs))) sites dyn clone_ids
        (inl_reach_return_frame f outs (next_inst sp)::fs) (next_inst tp)
Proof
  strip_tac >>
  `?sp. bind_outputs outs ret.iret_values (merge_callee_state f.if_state s) = SOME sp` by
    (Cases_on `LENGTH outs = LENGTH ret.iret_values` >> fs[bind_outputs_def]) >>
  qexists_tac `sp` >> simp[] >>
  `inl_R lo D tn sites dyn clone_ids (inl_reach_return_frame f outs sp::fs) tp` by
    (drule_all inl_retained_return >> simp[inl_reach_return_frame_def, LET_THM]) >>
  `!xs st. inl_R lo D (tn with t_var := DRESTRICT f.if_tvar (COMPL (set outs)))
                sites dyn clone_ids xs st = inl_R lo D tn sites dyn clone_ids xs st` by
    simp[inl_R_def, LET_THM, ld_shared_agree_def, inl_site_memory_agree_def] >>
  qpat_x_assum `inl_R _ _ _ _ _ _ (inl_reach_return_frame _ _ _ :: _) _`
    (mp_tac o MATCH_MP inl_R_next_inst) >>
  simp[inl_reach_return_frame_def, LET_THM]
QED

Theorem inl_reach_return_available:
  inl_available ren s t /\ ALL_DISTINCT outs /\ INJ ren UNIV UNIV /\
  bind_outputs outs vals (merge_callee_state s u) = SOME sp /\
  bind_outputs (MAP ren outs) vals (merge_callee_state t v) = SOME tp ==>
  inl_available ren (next_inst sp) (next_inst tp)
Proof
  simp[inl_available_def, next_inst_def, lookup_var_def] >> strip_tac >>
  imp_res_tac inl_replay_bind_fields >> simp[] >>
  gen_tac >> strip_tac >> rename1 `IS_SOME (FLOOKUP tp.vs_vars (ren k))` >>
  Cases_on `MEM k outs`
  >- (`ALL_DISTINCT (MAP ren outs)` by
        (irule ALL_DISTINCT_MAP_INJ >> fs[pred_setTheory.INJ_DEF, EVERY_MEM]) >>
      fs[MEM_EL] >>
      `lookup_var (EL n (MAP ren outs)) tp = SOME (EL n vals)` by
        (irule tailMergeStepTheory.bind_outputs_lookup_position >> simp[] >>
         qexists_tac `merge_callee_state t v` >> simp[]) >>
      qpat_x_assum `lookup_var (EL _ (MAP _ _)) _ = _` mp_tac >>
      simp[EL_MAP, lookup_var_def]) >>
  `~MEM (ren k) (MAP ren outs)` by
    (fs[MEM_MAP, pred_setTheory.INJ_DEF] >> metis_tac[]) >>
  `lookup_var k sp = lookup_var k (merge_callee_state s u) /\
   lookup_var (ren k) tp = lookup_var (ren k) (merge_callee_state t v)` by
    metis_tac[tailMergeStepTheory.bind_outputs_lookup_outside] >>
  fs[lookup_var_def, merge_callee_state_def]
QED

Theorem inl_reach_return_coframe_available:
  EVERY (\g. inl_available g.if_var g.if_state t) fs /\
  (!g v k. MEM g fs /\ MEM v outs /\ k IN FDOM g.if_state.vs_vars ==>
    g.if_var k <> ren v) /\
  bind_outputs (MAP ren outs) vals (merge_callee_state t u) = SOME tp ==>
  EVERY (\g. inl_available g.if_var g.if_state (next_inst tp)) fs
Proof
  simp[EVERY_MEM, inl_available_def, next_inst_def, lookup_var_def] >>
  strip_tac >> gen_tac >> strip_tac >>
  qpat_assum `!g. _` (drule_then strip_assume_tac) >>
  drule inl_replay_bind_fields >> simp[] >> rpt strip_tac >>
  `v IN FDOM g.if_state.vs_vars` by fs[FLOOKUP_DEF] >>
  `~MEM (g.if_var v) (MAP ren outs)` by (simp[MEM_MAP] >> metis_tac[]) >>
  `lookup_var (g.if_var v) tp = lookup_var (g.if_var v) (merge_callee_state t u)` by
    metis_tac[tailMergeStepTheory.bind_outputs_lookup_outside] >>
  fs[lookup_var_def, merge_callee_state_def]
QED

Theorem inl_reach_return_operand_defined:
  inliner_shape_ok C /\ o1_run_state_ok vs /\ inl_reach_guarded vs C s /\
  inl_reach_active s /\ MEM s.rc_fn (reachable_ctx C).ctx_functions /\
  s.rc_inst.inst_opcode = RET /\ MEM op s.rc_inst.inst_operands ==>
  IS_SOME (eval_operand op s.rc_state)
Proof
  strip_tac >>
  fs[inl_reach_guarded_def] >> drule guarded_frame_reachable_plain >> strip_tac >>
  drule_all inl_reach_source_shape >> strip_tac >>
  Cases_on `op` >> simp[eval_operand_def]
  >- metis_tac[inl_reach_source_cursor] >>
  qpat_x_assum `label_positions_ok _` mp_tac >>
  simp[label_positions_ok_def, EVERY_MEM] >>
  disch_then (qspec_then `Label s'` mp_tac) >> simp[stackPlanTypesTheory.is_label_operand_def]
QED

Theorem inl_reach_return_clean:
  inliner_shape_ok C /\ inliner_guarded_access lo C vs /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  MEM s.rc_fn (reachable_ctx C).ctx_functions /\
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  s.rc_inst.inst_opcode = RET /\
  s.rc_inst.inst_operands = ops ++ [pc] /\ MEM op ops ==>
  op_prov s.rc_prov op = NONE /\ op_taint s.rc_taint op = {} /\
  (!v. op = Var v ==> ~retpc_var s.rc_fn v)
Proof
  strip_tac >>
  `opaque_use_ok s.rc_fn /\ wf_function s.rc_fn` by
    fs[inliner_shape_ok_def, LET_THM, o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  fs[inl_reach_aligned_def, inl_site_boundary_def, inl_reach_active_def,
     inl_reach_guarded_def] >>
  `MEM s.rc_inst (fn_insts s.rc_fn) /\ MEM op s.rc_inst.inst_operands` by
    (simp[] >> metis_tac[active_inst_mem_fn_insts]) >>
  `taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state` by
    (`frame_reachable vs C s.rc_stack s.rc_params s.rc_prov s.rc_taint
         s.rc_fn s.rc_inst s.rc_state` by
       metis_tac[inl_reach_guarded_def, guarded_frame_reachable_plain] >>
     drule inliner_nonwindow_checked_reach >>
     fs[decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def] >>
     strip_tac >>
     drule_all_then (ACCEPT_TAC o CONJUNCT2) inliner_guarded_frame_access) >>
  conj_tac
  >- (`~MEM s.rc_inst.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\
       ~is_pointer_preserving_op s.rc_inst.inst_opcode /\
       (FILTER ($= op) s.rc_inst.inst_operands = [op] ==>
         !mo. mem_read_ops s.rc_inst = SOME mo \/ mem_write_ops s.rc_inst = SOME mo ==>
           mo.iao_ofst <> op)` by
        simp[pointerConfinedDefsTheory.is_pointer_preserving_op_def,
             memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def] >>
      metis_tac[inl_annotated_scalar_operand_provenance]) >>
  conj_tac >- metis_tac[o1LowerDloadGhostTheory.ret_operand_untainted] >>
  gen_tac >> disch_tac >> irule o1LowerDloadOpaqueTheory.ret_front_non_retpc >>
  simp[] >> qexists_tac `s.rc_inst` >> fs[rich_listTheory.FRONT_APPEND, FRONT_DEF]
QED

Theorem inl_reach_return_replay:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ o1_run_state_ok vs /\
  inliner_guarded_access lo C vs /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  MEM s.rc_fn (reachable_ctx C).ctx_functions /\
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  w.rw_coframes = [] /\
  t.rc_inst.inst_opcode = RET /\ step_inst fuel C' t.rc_inst t.rc_state = IntRet ret te ==>
  s.rc_inst.inst_opcode = RET /\ step_inst 0 C s.rc_inst s.rc_state = IntRet ret s.rc_state /\
  ret.iret_adopt_fmp = NONE /\ te = t.rc_state
Proof
  strip_tac >>
  `w.rw_frame.if_var = I` by
    fs[inl_reach_aligned_def, inl_site_boundary_def, inl_site_frame_position_def] >>
  drule_all inl_reach_aligned_operands >> simp[LET_THM] >> strip_tac >>
  `(\op. case op of Var v => Var v | _ => op) = (I : operand -> operand)` by
    (simp[FUN_EQ_THM] >> Cases >> simp[]) >>
  `s.rc_inst.inst_opcode = RET /\ t.rc_inst.inst_operands = s.rc_inst.inst_operands` by fs[] >>
  `t.rc_inst.inst_opcode <> INVOKE` by simp[] >>
  `s.rc_inst.inst_operands <> []` by
    (Cases_on `s.rc_inst.inst_operands = []` >> simp[] >>
     `t.rc_inst.inst_operands = []` by metis_tac[] >>
     `step_inst_base t.rc_inst t.rc_state = IntRet ret te` by
       metis_tac[step_inst_non_invoke] >>
     qpat_x_assum `t.rc_inst.inst_operands = s.rc_inst.inst_operands` kall_tac >>
     qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
     simp[step_inst_base_opcode_eqs, eval_operands_def]) >>
  `?ops pc. s.rc_inst.inst_operands = ops ++ [pc]` by
    (qspec_then `s.rc_inst.inst_operands` mp_tac (INST_TYPE [alpha |-> ``:operand``] SNOC_CASES) >>
     simp[SNOC_APPEND] >> metis_tac[]) >>
  `eval_operands ops s.rc_state = eval_operands ops t.rc_state` by
    (irule eval_operands_agree >> rpt strip_tac >>
     `MEM op s.rc_inst.inst_operands` by simp[] >>
     `op_prov s.rc_prov op = NONE /\ op_taint s.rc_taint op = {} /\
      (!v. op = Var v ==> ~retpc_var s.rc_fn v)` by
       metis_tac[inl_reach_return_clean] >>
     qpat_assum `!op. MEM op _ ==> _ /\ _` (qspec_then `op` mp_tac) >>
     `!x:operand. (case x of Var v => Var v | _ => x) = x` by (Cases >> simp[]) >>
     simp[] >> metis_tac[]) >>
  `IS_SOME (eval_operand pc s.rc_state)` by
    (`inl_reach_guarded vs C s /\ inl_reach_active s /\ MEM pc s.rc_inst.inst_operands` by
       simp[inl_reach_guarded_def, inl_reach_active_def] >>
     metis_tac[inl_reach_return_operand_defined]) >>
  metis_tac[inl_reach_return_step]
QED

Definition inl_reach_return_snapshot_def:
  inl_reach_return_snapshot vs C C' lo D site s t w tf tstk
      cf stk ofr U f fs a suspended dyn <=>
    let sites = DRESTRICT w.rw_sites {id | FST id <> w.rw_owner} in
    s.rc_stack = cf::stk /\ t.rc_stack = tf::tstk /\ w.rw_occ_stack = ofr::U /\
    w.rw_suspended = (f,fs,a)::suspended /\
    inl_saved_frame f cf ofr /\
    tf.cf_fn = a.ia_fn /\ tf.cf_inst = a.ia_inst /\ tf.cf_state = a.ia_state /\
    inl_at_activation vs C' a /\ inl_target_call C' a w.rw_activation /\
    inl_site_frame_position site f fs a /\
    (f.if_fn = site.site_caller /\ fs = [] ==>
      ~(f.if_state.vs_current_bb = site.site_block.bb_label /\
        f.if_state.vs_inst_idx = site.site_index)) /\
    (?tn0. inl_R lo D tn0 sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state) /\
    EVERY (\g. inl_available g.if_var g.if_state a.ia_state) (f::fs) /\
    EVERY (\g. inl_reach_frame_ghost sites dyn g tf.cf_prov tf.cf_tvar) (f::fs) /\
    tf.cf_inst.inst_outputs = MAP f.if_var cf.cf_inst.inst_outputs /\
    ALL_DISTINCT cf.cf_inst.inst_outputs /\ INJ f.if_var UNIV UNIV /\
    (!g v k. MEM g fs /\ MEM v cf.cf_inst.inst_outputs /\
             k IN FDOM g.if_state.vs_vars ==> g.if_var k <> f.if_var v) /\
    active_inst cf.cf_fn cf.cf_inst cf.cf_state /\ cf.cf_inst.inst_opcode = INVOKE /\
    wf_function cf.cf_fn /\
    dyn SUBMAP w.rw_dyn /\ inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state a.ia_state /\
    (case fs of
       [] =>
         inl_reach_param_ghost sites dyn ofr.of_params cf.cf_params tf.cf_params /\
         inl_param_values sites dyn (w2n a.ia_state.vs_fmp) ofr.of_params cf.cf_params f.if_state.vs_params a.ia_state.vs_params /\
         inl_saved_activations vs C' lo D site sites dyn a stk U suspended /\
         inl_reach_saved sites dyn stk U suspended tstk
     | [g] => ?cg stk' og U'.
         stk = cg::stk' /\ U = og::U' /\ inl_saved_frame g cg og /\
         inl_reach_param_ghost sites dyn og.of_params cg.cf_params tf.cf_params /\
         inl_param_values sites dyn (w2n a.ia_state.vs_fmp) og.of_params cg.cf_params g.if_state.vs_params a.ia_state.vs_params /\
         inl_saved_activations vs C' lo D site sites dyn a stk' U' suspended /\
         inl_reach_saved sites dyn stk' U' suspended tstk
     | _ => F)
End

Theorem inl_reach_return_next_active:
  wf_function fn /\ active_inst fn i s /\ i.inst_opcode = INVOKE /\
  bind_outputs outs vals (merge_callee_state s u) = SOME post ==>
  ?j. active_inst fn j (next_inst post)
Proof
  strip_tac >> drule inl_replay_bind_fields >> strip_tac >>
  fs[active_inst_def, next_inst_def] >>
  `bb_well_formed bb` by fs[wf_function_def, EVERY_MEM] >>
  `bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode` by
    fs[bb_well_formed_def] >>
  `SUC s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (CCONTR_TAC >>
     `s.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by decide_tac >>
     `LAST bb.bb_instructions = i` by metis_tac[LAST_EL] >>
     `is_terminator INVOKE` by metis_tac[] >> fs[is_terminator_def]) >>
  qexists_tac `bb` >> simp[] >> decide_tac
QED

Theorem inl_reach_return_maps:
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_occ_stack = ofr::U /\
  dyn SUBMAP w.rw_dyn ==>
  ld_joint_erasure (DRESTRICT w.rw_sites {id | FST id <> w.rw_owner}) (DRESTRICT w.rw_births {id | FST id <> w.rw_owner}) /\
    ld_joint_geometry (DRESTRICT w.rw_sites {id | FST id <> w.rw_owner}) (FEMPTY : (num # num) |-> (num # num)) lo
      (ofr.of_owner::MAP (\u. u.of_owner) U) /\
    (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo (DRESTRICT w.rw_sites {id | FST id <> w.rw_owner})
      (FEMPTY : (num # num) |-> (num # num))) /\
    inl_reach_mem_taint lo (DRESTRICT w.rw_sites {id | FST id <> w.rw_owner}) dyn (s.rc_taint with t_var := m) (t.rc_taint with t_var := n)
Proof
  simp[inl_reach_aligned_def, inl_site_boundary_def, LET_THM] >> strip_tac >>
  rpt conj_tac
  >- metis_tac[ld_joint_erasure_restrict]
  >- (drule ld_joint_geometry_drop_owner >> simp[] >> metis_tac[])
  >- (fs[ld_dyn_floor_ok_def] >> rpt strip_tac >> fs[FLOOKUP_DRESTRICT, AllCaseEqs()] >> metis_tac[]) >>
  fs[inl_reach_mem_taint_def, FLOOKUP_DRESTRICT] >> metis_tac[FLOOKUP_SUBMAP]
QED

Theorem inl_reach_return_memory:
  inl_R lo D tn sites dyn ids (f::fs) t /\ sites' SUBMAP sites /\ dyn' SUBMAP dyn ==>
  inl_site_memory_agree sites' dyn' lo tn.t_mem f.if_state.vs_memory t.vs_memory /\
  ld_shared_agree D f.if_state.vs_call_ctx.cc_address tn f.if_state t /\
  f.if_state.vs_returndata = t.vs_returndata
Proof
  simp[inl_R_def, LET_THM, inl_site_memory_agree_def,
       o1LowerDloadRelocationKernelTheory.ld_memory_agree_def] >>
  metis_tac[FLOOKUP_SUBMAP]
QED

(* Pack the exact new owner and the exact saved row into the same witness
   used by the aligned call boundary. *)
Theorem inl_reach_call_pack_selected[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  s.rc_inst.inst_opcode = INVOKE /\ t.rc_inst.inst_opcode = INVOKE /\
  decode_invoke s.rc_inst = SOME (nm,ops) /\
  decode_invoke t.rc_inst = SOME (nm,tops) /\
  lookup_function nm C.ctx_functions = SOME fn /\
  lookup_function nm C'.ctx_functions = SOME tf /\
  ALL_DISTINCT (fn_labels t.rc_fn) /\
  eval_operands ops s.rc_state = SOME args /\
  eval_operands tops t.rc_state = SOME targs /\
  setup_callee fn args s.rc_state = SOME cs /\
  setup_callee tf targs t.rc_state = SOME ct /\
  enters_block fn cs cs /\ active_inst fn i cs /\
  enters_block tf ct ct /\ active_inst tf ti ct /\
  tf = (if fn = site.site_caller then site.site_target else fn) /\
  fn_entry_label fn = fn_entry_label tf /\
  inl_param_values w.rw_sites w.rw_dyn (w2n t.rc_state.vs_fmp)
    (MAP (op_prov w.rw_occ) ops) (MAP (op_prov s.rc_prov) ops) args targs /\
  inl_reach_param_ghost w.rw_sites w.rw_dyn
    (MAP (op_prov w.rw_occ) ops) (MAP (op_prov s.rc_prov) ops)
    (MAP (op_prov t.rc_prov) tops) /\
  inl_reach_zero_param_offsets
    (MAP (op_prov w.rw_occ) ops) (MAP (op_prov s.rc_prov) ops)
    (MAP (op_prov t.rc_prov) tops) args targs ==>
  ?w'. inl_reach_aligned vs C C' lo D site
    (inl_reach_call_cursor s ops fn i cs) (inl_reach_call_cursor t tops tf ti ct) w' /\
    w'.rw_coframes = [] /\
    w'.rw_occ_stack = inl_reach_call_occ w::w.rw_occ_stack /\
    w'.rw_suspended = (w.rw_frame,w.rw_coframes,w.rw_activation)::w.rw_suspended /\
    w'.rw_sites = w.rw_sites /\ w'.rw_dyn = w.rw_dyn /\
    w'.rw_owner = w.rw_next /\ w'.rw_next = SUC w.rw_next
Proof
  strip_tac >>
  qabbrev_tac `b = <|ia_fn := tf; ia_entry := ct; ia_inst := ti; ia_state := ct|>` >>
  `inl_target_call C' w.rw_activation b` by
    (fs[inl_reach_aligned_def] >> simp[inl_target_call_def, Abbr`b`] >> metis_tac[]) >>
  drule_all inl_reach_call_saved_push >> strip_tac >>
  fs[inl_reach_aligned_def, inl_reach_guarded_def, inl_reach_active_def] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `inl_at_activation vs C' b` by
    (fs[inl_at_activation_def, Abbr`b`] >> conj_tac
     >- (irule inl_pending_context_call >> metis_tac[]) >>
     metis_tac[execution_prefix_entry]) >>
  `inliner_allocation_fits vs C s.rc_inst s.rc_state` by
    simp[inliner_allocation_fits_def, dalloca_no_wrap_def] >>
  `~cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state` by
    (drule_then assume_tac guarded_frame_reachable_plain >>
     drule inliner_nonwindow_checked_reach >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `setup_callee fn args w.rw_frame.if_state = SOME cs /\
   setup_callee tf targs w.rw_activation.ia_state = SOME ct` by simp[] >>
  drule_all inl_reach_call_setup_rel >>
  disch_then (qspec_then `w.rw_next` strip_assume_tac) >>
  `ct.vs_fmp = t.rc_state.vs_fmp` by metis_tac[setup_callee_frame] >>
  `cs.vs_vars = FEMPTY /\ cs.vs_current_bb = ct.vs_current_bb /\
   cs.vs_inst_idx = 0 /\ ct.vs_inst_idx = 0` by
    (qpat_assum `setup_callee fn args s.rc_state = SOME cs`
       (strip_assume_tac o MATCH_MP setup_callee_props) >>
     qpat_assum `setup_callee tf targs w.rw_activation.ia_state = SOME ct`
       (strip_assume_tac o MATCH_MP setup_callee_props) >>
     fs[FDOM_EQ_EMPTY]) >>
  qexists_tac `w with <|rw_next := SUC w.rw_next; rw_owner := w.rw_next;
    rw_occ_stack := inl_reach_call_occ w::w.rw_occ_stack;
    rw_occ_params := MAP (op_prov w.rw_occ) ops; rw_occ := FEMPTY;
    rw_frame := <|if_fn := fn; if_state := cs; if_owner := w.rw_next;
      if_var := I; if_alloca_id := I; if_occ := FEMPTY; if_prov := FEMPTY;
      if_tvar := FEMPTY|>; rw_coframes := []; rw_activation := b;
    rw_suspended := (w.rw_frame,w.rw_coframes,w.rw_activation)::w.rw_suspended|>` >>
  simp[inl_reach_aligned_def, inl_reach_active_def, inl_reach_guarded_def,
       inl_site_boundary_def, inl_reach_call_cursor_def] >>
  simp[Abbr`b`, inl_site_frame_position_def, inl_reach_frame_ghost_def, inl_reach_zero_offsets_def] >>
  conj_tac >-
    (simp[inl_reach_call_frame_def] >> drule_all guarded_frame_reachable_call >> simp[]) >>
  conj_tac >-
    (fs[inliner_checked_reachable_def, inl_reach_call_frame_def] >>
     irule frame_reachable_while_call >> simp[] >> metis_tac[]) >>
  conj_tac >-
    (conj_tac >-
       (simp[inl_reach_call_frame_def, inl_reach_call_occ_def] >>
        drule_all occ_frame_reachable_call >> simp[]) >>
     simp[inl_reach_call_occ_def] >> Cases_on `fn = site.site_caller` >>
     gvs[inl_caller_pc_def, LET_THM, inl_dynamic_geometry_def] >>
     metis_tac[inl_joint_geometry_push_owner]) >>
  conj_tac >-
    (simp[inl_reach_call_frame_def, inl_reach_call_occ_def] >>
     irule occurrence_annotation_call >> asm_rewrite_tac[] >> metis_tac[]) >>
  fs[inl_reach_shared_taint_def, inl_reach_mem_taint_def] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem inl_reach_retained_call_select:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ o1_run_state_ok vs /\
  inliner_guarded_access lo C vs /\ inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  MEM s.rc_fn (reachable_ctx C).ctx_functions /\ ALL_DISTINCT (fn_labels t.rc_fn) /\
  t.rc_inst.inst_opcode = INVOKE /\ decode_invoke t.rc_inst = SOME (nm,tops) /\
  lookup_function nm C'.ctx_functions = SOME tf /\ eval_operands tops t.rc_state = SOME targs /\
  setup_callee tf targs t.rc_state = SOME ct /\ enters_block tf ct ts /\ active_inst tf ti ts ==>
  ?ops fn i cs w' args.
    inl_reach_aligned vs C C' lo D site
      (inl_reach_call_cursor s ops fn i cs) (inl_reach_call_cursor t tops tf ti ts) w' /\
    w'.rw_coframes = [] /\
    w'.rw_occ_stack = inl_reach_call_occ w::w.rw_occ_stack /\
    w'.rw_suspended = (w.rw_frame,w.rw_coframes,w.rw_activation)::w.rw_suspended /\
    w'.rw_sites = w.rw_sites /\ w'.rw_dyn = w.rw_dyn /\
    w'.rw_owner = w.rw_next /\ w'.rw_next = SUC w.rw_next /\
    s.rc_inst.inst_opcode = INVOKE /\ decode_invoke s.rc_inst = SOME (nm,ops) /\
    tops = MAP (inl_map_operand w.rw_frame.if_var) ops /\
    lookup_function nm C.ctx_functions = SOME fn /\
    eval_operands ops s.rc_state = SOME args /\ setup_callee fn args s.rc_state = SOME cs /\
    enters_block fn cs cs /\ active_inst fn i cs /\ ts = ct
Proof
  strip_tac >> drule_all inl_reach_aligned_operands >> simp[LET_THM] >> strip_tac >>
  `s.rc_inst.inst_opcode = INVOKE` by fs[] >>
  `?ops. decode_invoke s.rc_inst = SOME (nm,ops) /\
         tops = MAP (inl_map_operand w.rw_frame.if_var) ops` by
    (`(\op. case op of Var v => Var (w.rw_frame.if_var v) | _ => op) =
       inl_map_operand w.rw_frame.if_var` by
       simp[inl_map_operand_fn] >>
     gvs[decode_invoke_def, AllCaseEqs()] >>
     Cases_on `s.rc_inst.inst_operands` >> gvs[] >>
     Cases_on `h` >> gvs[inl_map_operand_def]) >>
  `active_inst s.rc_fn s.rc_inst s.rc_state /\ inl_reach_active s /\
   inl_reach_guarded vs C s` by simp[inl_reach_active_def, inl_reach_guarded_def] >>
  `!v. MEM (Var v) ops ==> ~retpc_var s.rc_fn v /\ IS_SOME (lookup_var v s.rc_state)` by
    metis_tac[inl_reach_call_source_shape] >>
  `inliner_checked_reachable vs C s.rc_stack s.rc_params s.rc_prov
     s.rc_taint s.rc_fn s.rc_inst s.rc_state` by fs[inl_reach_aligned_def] >>
  `~cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state` by
    (fs[inl_reach_guarded_def] >> drule_then assume_tac guarded_frame_reachable_plain >>
     drule inliner_nonwindow_checked_reach >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state` by
    (fs[inl_reach_guarded_def] >>
     drule_all_then (ACCEPT_TAC o CONJUNCT2) inliner_guarded_frame_access) >>
  `!op. MEM op ops ==> op_taint s.rc_taint op = {}` by
    (rpt strip_tac >> `MEM op s.rc_inst.inst_operands` by
       gvs[decode_invoke_def, AllCaseEqs()] >> metis_tac[taint_ok_invoke_operand]) >>
  `w.rw_frame.if_occ = w.rw_occ` by
    fs[inl_reach_aligned_def, inl_site_boundary_def] >>
  `?args. eval_operands ops s.rc_state = SOME args /\
    inl_param_values w.rw_sites w.rw_dyn (w2n t.rc_state.vs_fmp)
      (MAP (op_prov w.rw_occ) ops) (MAP (op_prov s.rc_prov) ops) args targs` by
    (qsuff_tac `?args. eval_operands ops w.rw_frame.if_state = SOME args /\
      inl_param_values w.rw_sites w.rw_dyn (w2n t.rc_state.vs_fmp)
        (MAP (op_prov w.rw_frame.if_occ) ops) (MAP (op_prov w.rw_frame.if_prov) ops) args targs`
     >- simp[] >>
     `eval_operands (MAP (inl_map_operand w.rw_frame.if_var) ops) t.rc_state =
        SOME targs` by metis_tac[] >>
     irule inl_reach_call_values >> simp[] >>
     qexistsl_tac [`D`, `w.rw_coframes`, `inl_site_clone_ids site`, `lo`, `s.rc_taint`] >>
     fs[]) >>
  `inl_reach_param_ghost w.rw_sites w.rw_dyn (MAP (op_prov w.rw_occ) ops)
    (MAP (op_prov s.rc_prov) ops) (MAP (op_prov t.rc_prov) tops)` by
    (simp[] >> irule inl_reach_call_param_ghost >> rpt strip_tac >>
     `MEM op s.rc_inst.inst_operands` by gvs[decode_invoke_def, AllCaseEqs()] >>
     `inl_map_operand w.rw_frame.if_var op =
       (case op of Var v => Var (w.rw_frame.if_var v) | _ => op)` by
       simp[inl_map_operand_case] >>
     fs[inl_reach_prov_def] >> metis_tac[]) >>
  `inl_reach_zero_param_offsets
      (MAP (op_prov w.rw_occ) ops) (MAP (op_prov s.rc_prov) ops)
      (MAP (op_prov t.rc_prov) tops) args targs` by
    (qsuff_tac `inl_reach_zero_param_offsets
        (MAP (op_prov w.rw_frame.if_occ) ops) (MAP (op_prov w.rw_frame.if_prov) ops)
        (MAP (op_prov t.rc_prov) (MAP (inl_map_operand w.rw_frame.if_var) ops)) args targs`
     >- metis_tac[] >>
     irule inl_reach_call_zero_params >>
     fs[inl_reach_aligned_def, inl_site_boundary_def] >> metis_tac[]) >>
  drule_all inl_reach_call_resolve >> strip_tac >>
  drule_all inl_reach_call_entry >>
  disch_then (qspecl_then [`s.rc_state`, `args`] strip_assume_tac) >>
  `enters_block tf ct ct /\ active_inst tf ti ct` by metis_tac[] >>
  drule_all inl_reach_call_pack_selected >> strip_tac >>
  qexistsl_tac [`ops`,`fn`,`i`,`cs`,`w'`,`args`] >> gvs[]
QED

(* The legacy call interface forgets the selected owner and saved row. *)
(* Select the physical caller from the snapshot, retaining the fresh-name
   counter but rolling back both the owner-scoped sites and the dynamic map. *)
Definition inl_reach_return_witness_def:
  inl_reach_return_witness w cf sp ti tp ofr U f fs a suspended dyn =
    let f' = inl_reach_return_frame f cf.cf_inst.inst_outputs (next_inst sp) in
    w with <|rw_owner := ofr.of_owner; rw_occ_stack := U;
      rw_births := DRESTRICT w.rw_births {id | FST id <> w.rw_owner};
      rw_occ_params := ofr.of_params; rw_occ := f'.if_occ;
      rw_frame := f'; rw_coframes := fs;
      rw_activation := a with <|ia_inst := ti; ia_state := next_inst tp|>;
      rw_suspended := suspended;
      rw_sites := DRESTRICT w.rw_sites {id | FST id <> w.rw_owner};
      rw_dyn := dyn|>
End

Theorem inl_reach_return_select_pack[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\ w.rw_coframes = [] /\
  inl_reach_return_snapshot vs C C' lo D site s t w tf tstk cf stk ofr U f fs a suspended dyn /\
  wf_function t.rc_fn /\
  s.rc_inst.inst_opcode = RET /\ step_inst 0 C s.rc_inst s.rc_state = IntRet ret s.rc_state /\
  step_inst fuel C' t.rc_inst t.rc_state = IntRet ret t.rc_state /\ ret.iret_adopt_fmp = NONE /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values (merge_callee_state cf.cf_state s.rc_state) = SOME sp /\
  bind_outputs tf.cf_inst.inst_outputs ret.iret_values (merge_callee_state tf.cf_state t.rc_state) = SOME tp /\
  active_inst cf.cf_fn i (sp with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) /\
  active_inst tf.cf_fn ti (tp with vs_inst_idx := SUC tf.cf_state.vs_inst_idx) /\
  inl_R lo D ((inl_reach_return_cursor s cf stk i sp).rc_taint)
    (DRESTRICT w.rw_sites {id | FST id <> w.rw_owner}) dyn (inl_site_clone_ids site)
    (inl_reach_return_frame f cf.cf_inst.inst_outputs (next_inst sp)::fs) (next_inst tp) ==>
  inl_reach_aligned vs C C' lo D site
    (inl_reach_return_cursor s cf stk i sp) (inl_reach_return_cursor t tf tstk ti tp)
    (inl_reach_return_witness w cf sp ti tp ofr U f fs a suspended dyn)
Proof
  strip_tac >>
  mp_tac (Q.INST [`fuel` |-> `0`, `s` |-> `s`, `cf` |-> `cf`,
    `stk` |-> `stk`, `i` |-> `i`, `sp` |-> `sp`, `ret` |-> `ret`,
    `vs` |-> `vs`, `C` |-> `C`] inl_reach_return_guarded) >>
  impl_tac >- fs[inl_reach_aligned_def, inl_reach_return_snapshot_def, LET_THM] >>
  strip_tac >>
  qabbrev_tac `sites = DRESTRICT w.rw_sites {id | FST id <> w.rw_owner}` >>
  qabbrev_tac `q = inl_reach_return_cursor s cf stk i sp` >>
  qabbrev_tac `r = inl_reach_return_cursor t tf tstk ti tp` >>
  qabbrev_tac `f' = inl_reach_return_frame f cf.cf_inst.inst_outputs (next_inst sp)` >>
  qabbrev_tac `a' = a with <|ia_inst := ti; ia_state := next_inst tp|>` >>
  simp[inl_reach_return_witness_def, LET_THM, GSYM markerTheory.Abbrev_def] >>
  `dyn SUBMAP w.rw_dyn /\ w.rw_occ_stack = ofr::U` by fs[inl_reach_return_snapshot_def, LET_THM] >>
  drule_all inl_reach_return_maps >> simp[LET_THM, GSYM markerTheory.Abbrev_def] >>
  disch_then (qspecl_then [`r.rc_taint.t_var`, `q.rc_taint.t_var`] strip_assume_tac) >>
  qhdtm_x_assum `inl_reach_return_snapshot`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_reach_return_snapshot_def, LET_THM]) >>
  fs[GSYM markerTheory.Abbrev_def, Excl "inl_reach_return_cursor_def"] >>
  `EVERY (\g. inl_reach_zero_offsets g tf.cf_prov tf.cf_state) (f::fs) /\
   (case fs of [] => inl_reach_zero_param_offsets ofr.of_params cf.cf_params
                      tf.cf_params cf.cf_state.vs_params tf.cf_state.vs_params
      | [g] => ?cg stk' og U'. stk = cg::stk' /\ U = og::U' /\
              inl_saved_frame g cg og /\
              inl_reach_zero_param_offsets og.of_params cg.cf_params tf.cf_params
                cg.cf_state.vs_params tf.cf_state.vs_params
      | _ => F)` by
    (fs[inl_reach_aligned_def, Once inl_reach_saved_def] >>
     Cases_on `fs` >> fs[] >> Cases_on `t'` >> fs[] >>
     metis_tac[CONS_11]) >>
  `q.rc_state = next_inst sp /\ r.rc_state = next_inst tp` by
    (imp_res_tac inl_replay_bind_fields >>
     simp[Abbr `q`, Abbr `r`, inl_reach_return_cursor_def, LET_THM, next_inst_def,
          arithmeticTheory.ADD1]) >>
  `inliner_checked_reachable vs C q.rc_stack q.rc_params q.rc_prov
     q.rc_taint q.rc_fn q.rc_inst q.rc_state` by
    (imp_res_tac inl_replay_bind_fields >>
     fs[Abbr `q`, inl_reach_return_cursor_def, LET_THM, next_inst_def, arithmeticTheory.ADD1]) >>
  `inl_reach_active q /\ inl_reach_active r` by
    (imp_res_tac inl_replay_bind_fields >>
     fs[Abbr `q`, Abbr `r`, inl_reach_active_def, inl_reach_return_cursor_def,
        LET_THM, next_inst_def, arithmeticTheory.ADD1]) >>
  `inl_site_frame_position site f' fs a'` by
    (qunabbrev_tac `f'` >> qunabbrev_tac `a'` >>
     irule inl_reach_return_position >> simp[] >>
     qexistsl_tac [`s.rc_state`, `t.rc_state`, `tf.cf_inst.inst_outputs`, `ret.iret_values`] >>
     fs[inl_saved_frame_def]) >>
  `occ_frame_reachable vs C (cf::stk) s.rc_params s.rc_prov s.rc_taint
    s.rc_fn s.rc_inst s.rc_state w.rw_next w.rw_owner (ofr::U) w.rw_births w.rw_occ_params w.rw_occ /\
   occurrence_annotation_ok (dyn_floor C vs) w.rw_next w.rw_owner
    (ofr::U) w.rw_births w.rw_occ_params w.rw_occ (cf::stk) s.rc_params s.rc_prov s.rc_state /\
   inl_reach_active s /\ inl_at_activation vs C' w.rw_activation /\
   w.rw_activation.ia_fn = t.rc_fn /\ w.rw_activation.ia_inst = t.rc_inst /\
   w.rw_activation.ia_state = t.rc_state /\ inl_reach_shared_taint s.rc_taint t.rc_taint` by
    fs[inl_reach_aligned_def, inl_site_boundary_def] >>
  qhdtm_x_assum `inl_reach_aligned` kall_tac >>
  drule_all inl_reach_return_occurrence >> simp[LET_THM, GSYM markerTheory.Abbrev_def] >> strip_tac >>
  `inl_at_activation vs C' a'` by
    (qunabbrev_tac `a'` >>
     `next_inst tp = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx` by
       (imp_res_tac inl_replay_bind_fields >>
        simp[next_inst_def, arithmeticTheory.ADD1]) >>
     asm_rewrite_tac[] >> irule inl_reach_return_activation >> simp[] >>
     qexistsl_tac [`w.rw_activation`, `fuel`, `ret`] >> fs[] >> metis_tac[]) >>
  imp_res_tac inl_replay_bind_fields >>
  `q.rc_stack = stk /\ r.rc_stack = tstk /\ q.rc_params = cf.cf_params /\ r.rc_params = tf.cf_params /\
   f'.if_fn = q.rc_fn /\ f'.if_state = q.rc_state /\ f'.if_owner = ofr.of_owner /\
   f'.if_prov = q.rc_prov /\ f'.if_tvar = q.rc_taint.t_var /\ f'.if_var = f.if_var /\
   f'.if_occ = DRESTRICT ofr.of_prov (COMPL (set cf.cf_inst.inst_outputs)) /\
   a'.ia_fn = r.rc_fn /\ a'.ia_inst = r.rc_inst /\ a'.ia_state = r.rc_state /\
   a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry` by
    fs[Abbr `q`, Abbr `r`, Abbr `f'`, Abbr `a'`, inl_saved_frame_def,
       inl_reach_return_cursor_def, inl_reach_return_frame_def, LET_THM] >>
  qpat_assum `Abbrev (sites = _)` (SUBST_ALL_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[inl_reach_aligned_def, inl_site_boundary_def] >>
  rpt conj_tac
  >- metis_tac[]
  >- (irule inl_reach_return_available >> simp[] >>
      qexistsl_tac [`cf.cf_inst.inst_outputs`, `cf.cf_state`, `a.ia_state`,
        `s.rc_state`, `t.rc_state`, `ret.iret_values`] >> fs[inl_saved_frame_def] >> metis_tac[])
  >- (irule (INST_TYPE [alpha |-> ``:string``] inl_reach_return_coframe_available) >> simp[] >>
      qexistsl_tac [`cf.cf_inst.inst_outputs`, `f.if_var`, `a.ia_state`,
        `t.rc_state`, `ret.iret_values`] >> simp[])
  >- (strip_tac >> fs[next_inst_def, inl_saved_frame_def] >> metis_tac[])
  >- (fs[next_inst_def, inl_dynamic_geometry_def, inl_saved_frame_def] >> metis_tac[])
  >- (Cases_on `fs`
      >- (fs[] >> irule inl_saved_activations_update >> qexists_tac `a` >> simp[]) >>
      rename1 `w.rw_suspended = (f,g::gs,a)::suspended` >>
      Cases_on `gs` >> fs[next_inst_def, inl_saved_frame_def] >>
      `cg' = cg /\ stk'' = stk' /\ og' = og /\ U'' = U'` by
        metis_tac[CONS_11] >>
      qpat_assum `cg' = cg` SUBST_ALL_TAC >>
      qpat_assum `stk'' = stk'` SUBST_ALL_TAC >>
      qpat_assum `og' = og` SUBST_ALL_TAC >>
      qpat_assum `U'' = U'` SUBST_ALL_TAC >>
      conj_tac >- metis_tac[] >>
      irule inl_saved_activations_update >> qexists_tac `a` >> simp[])
  >- metis_tac[]
  >- metis_tac[]
  >- (simp[Abbr `r`, Abbr `f'`, inl_reach_return_cursor_def, LET_THM, next_inst_def] >>
      irule inl_reach_return_ghost >> simp[] >>
      qexistsl_tac [`s.rc_state`, `ret.iret_values`] >> fs[inl_saved_frame_def] >> metis_tac[])
  >- (simp[Abbr `r`, inl_reach_return_cursor_def, LET_THM] >>
      irule inl_reach_return_coframe_ghost >> simp[])
  >- (simp[Abbr `r`, Abbr `f'`, inl_reach_return_cursor_def, LET_THM, next_inst_def] >>
      irule inl_reach_return_zero_offsets >> conj_tac
      >- (qexistsl_tac [`sp`,`s.rc_state`,`ret.iret_values`] >> fs[inl_saved_frame_def]) >>
      qexistsl_tac [`tf.cf_state`,`merge_callee_state tf.cf_state t.rc_state`,`tp`,`ret.iret_values`] >>
      fs[EVERY_DEF, merge_callee_state_def])
  >- (simp[Abbr `r`, inl_reach_return_cursor_def, LET_THM, next_inst_def] >>
      irule inl_reach_return_coframe_zero_offsets >>
      fs[EVERY_DEF] >> metis_tac[])
  >- fs[inl_reach_shared_taint_def, Abbr `q`, Abbr `r`, inl_reach_return_cursor_def, LET_THM]
  >- fs[Abbr `q`, Abbr `r`, inl_reach_return_cursor_def, LET_THM]
  >> qpat_assum `tf.cf_state = a.ia_state`
       (fn th => RULE_ASSUM_TAC (ONCE_REWRITE_RULE [th])) >>
  Cases_on `fs` >>
  fs[next_inst_def, inl_saved_frame_def, Abbr `q`, Abbr `r`,
     inl_reach_return_cursor_def, LET_THM] >>
  Cases_on `t'` >> fs[] >>
  metis_tac[CONS_11]
QED

(* Replay once at the same restored row and rollback maps used by both APIs. *)
Theorem inl_reach_retained_return_exact:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ o1_run_state_ok vs /\
  inliner_guarded_access lo C vs /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  MEM s.rc_fn (reachable_ctx C).ctx_functions /\
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  w.rw_coframes = [] /\
  wf_function t.rc_fn /\
  inl_reach_return_snapshot vs C C' lo D site s t w tf tstk cf stk ofr U f fs a suspended dyn /\
  t.rc_inst.inst_opcode = RET /\ step_inst fuel C' t.rc_inst t.rc_state = IntRet ret te /\
  bind_outputs tf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state tf.cf_state te)) = SOME tp /\
  active_inst tf.cf_fn ti (tp with vs_inst_idx := SUC tf.cf_state.vs_inst_idx) ==>
  ?i sp.
    inl_reach_aligned vs C C' lo D site
      (inl_reach_return_cursor s cf stk i sp) (inl_reach_return_cursor t tf tstk ti tp)
      (inl_reach_return_witness w cf sp ti tp ofr U f fs a suspended dyn) /\
    sp.vs_params = cf.cf_state.vs_params /\ tp.vs_params = tf.cf_state.vs_params /\
    tp.vs_fmp = tf.cf_state.vs_fmp
Proof
  strip_tac >>
  `s.rc_inst.inst_opcode = RET /\ step_inst 0 C s.rc_inst s.rc_state = IntRet ret s.rc_state /\
   ret.iret_adopt_fmp = NONE /\ te = t.rc_state` by metis_tac[inl_reach_return_replay] >>
  `s.rc_state.vs_call_ctx = cf.cf_state.vs_call_ctx` by
    (`inl_reach_guarded vs C s` by fs[inl_reach_aligned_def] >>
     `s.rc_stack = cf::stk` by fs[inl_reach_return_snapshot_def] >>
     fs[inl_reach_guarded_def] >> drule guarded_frame_reachable_plain >>
     disch_then (mp_tac o MATCH_MP ptr_reachable_stack_call_ctx) >> simp[]) >>
  qabbrev_tac `sites = DRESTRICT w.rw_sites {id | FST id <> w.rw_owner}` >>
  `sites SUBMAP w.rw_sites` by simp[Abbr `sites`] >>
  `inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
    (w.rw_frame::w.rw_coframes) t.rc_state /\ w.rw_frame.if_state = s.rc_state` by
    gvs[inl_reach_aligned_def,inl_site_boundary_def] >>
  `dyn SUBMAP w.rw_dyn` by fs[inl_reach_return_snapshot_def] >>
  `inl_site_memory_agree sites dyn lo s.rc_taint.t_mem s.rc_state.vs_memory t.rc_state.vs_memory /\
   ld_shared_agree D s.rc_state.vs_call_ctx.cc_address s.rc_taint s.rc_state t.rc_state /\
   s.rc_state.vs_returndata = t.rc_state.vs_returndata` by
    (drule_all inl_reach_return_memory >> simp[]) >>
  `bind_outputs tf.cf_inst.inst_outputs ret.iret_values
      (merge_callee_state tf.cf_state t.rc_state) = SOME tp` by
    fs[adopt_return_fmp_def] >>
  `?sp. bind_outputs cf.cf_inst.inst_outputs ret.iret_values
           (merge_callee_state cf.cf_state s.rc_state) = SOME sp /\
        inl_R lo D (s.rc_taint with t_var := DRESTRICT f.if_tvar
          (COMPL (set cf.cf_inst.inst_outputs))) sites dyn (inl_site_clone_ids site)
          (inl_reach_return_frame f cf.cf_inst.inst_outputs (next_inst sp)::fs) (next_inst tp)` by
    (qhdtm_assum `inl_reach_return_snapshot`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_reach_return_snapshot_def, LET_THM]) >>
     `f.if_state = cf.cf_state` by fs[inl_saved_frame_def] >>
     `ld_shared_agree D f.if_state.vs_call_ctx.cc_address s.rc_taint s.rc_state t.rc_state` by
       metis_tac[] >>
     qpat_assum `Abbrev (sites = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     `bind_outputs (MAP f.if_var cf.cf_inst.inst_outputs) ret.iret_values
         (merge_callee_state a.ia_state t.rc_state) = SOME tp` by metis_tac[] >>
     drule_all inl_reach_return_values_exact >> simp[]) >>
  `?i. active_inst cf.cf_fn i (sp with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)` by
    (fs[inl_reach_return_snapshot_def] >>
     drule_all inl_reach_return_next_active >>
     drule inl_replay_bind_fields >> simp[next_inst_def, arithmeticTheory.ADD1]) >>
  qexistsl_tac [`i`,`sp`] >>
  reverse conj_tac >- (imp_res_tac inl_replay_bind_fields >> simp[]) >>
  `f.if_tvar = cf.cf_tvar` by fs[inl_reach_return_snapshot_def, inl_saved_frame_def] >>
  qunabbrev_tac `sites` >>
  irule inl_reach_return_select_pack >> simp[inl_reach_return_cursor_def, LET_THM] >>
  reverse conj_tac >- fs[] >> qexists_tac `fuel` >> fs[]
QED
