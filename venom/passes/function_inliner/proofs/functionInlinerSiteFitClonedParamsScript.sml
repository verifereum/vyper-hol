Theory functionInlinerSiteFitClonedParams
Ancestors
  functionInlinerSiteShape contextActiveInstProps
  concretizePtrDallocaRuntimeBlock
  functionInlinerSiteFitOrdinarySupport functionInlinerSiteFitVars
  functionInlinerSiteReachCallOrigin functionInlinerSiteReachParamRoute
  functionInlinerSiteRun functionInlinerSiteStep functionInlinerSiteRel
  functionInlinerSiteGuard functionInlinerContract functionInlinerDefs
  o1LowerDloadOccurrence ptrDiscipline lowerDloadPtrReturn
  lowerDloadPtrRawReachable ctxLookupAgreeHelpers contextCodegenRel
  frameRawProjection contextRawReachable frameExecutionPrefix venomExecProofs venomInstProofs
  venomExecSemantics venomState venomInst unitShapeDefs unitTransformDefs
  codegenRel o1PassContract allocaFrontierBound stackPlanTypes
  finite_map pred_set words list rich_list arithmetic

(* Each stack link records the arguments and annotations of that exact call.
   Keeping the tail link is essential when a child returns. *)
Definition inl_fit_call_arguments_def:
  (inl_fit_call_arguments C [] U fn args PG HP <=> T) /\
  (inl_fit_call_arguments C (cf::stk) [] fn args PG HP <=> F) /\
  (inl_fit_call_arguments C (cf::stk) (ofr::U) fn args PG HP <=>
     active_inst cf.cf_fn cf.cf_inst cf.cf_state /\
     cf.cf_inst.inst_opcode = INVOKE /\
     (?nm ops. decode_invoke cf.cf_inst = SOME (nm,ops) /\
       lookup_function nm C.ctx_functions = SOME fn /\
       eval_operands ops cf.cf_state = SOME args /\
       PG = MAP (op_prov cf.cf_prov) ops /\
       HP = MAP (op_prov ofr.of_prov) ops) /\
     inl_fit_call_arguments C stk U cf.cf_fn cf.cf_state.vs_params
       cf.cf_params ofr.of_params)
End

Triviality inl_fit_jump_params:
  is_terminator i.inst_opcode /\ step_inst fuel C i s = OK t ==>
  t.vs_params = s.vs_params
Proof
  strip_tac >> drule_all step_inst_ok_terminator_jump >> strip_tac >>
  gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs(), jump_to_def]
QED

Theorem inl_fit_occ_call_arguments:
  !vs C stk PG G tn fn i s n a U B HP H.
    occ_frame_reachable vs C stk PG G tn fn i s n a U B HP H ==>
    inl_fit_call_arguments C stk U fn s.vs_params PG HP
Proof
  ho_match_mp_tac occ_frame_reachable_ind >> simp[inl_fit_call_arguments_def] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- metis_tac[step_preserves_params]
  >- metis_tac[ptr_dalloca_runtime_block_params, inl_fit_jump_params]
  >- metis_tac[setup_callee_frame, ptr_dalloca_runtime_block_params] >>
  `s'.vs_params = f.cf_state.vs_params` by
    (drule dload_bind_outputs_frame >> disch_then (fn th => once_rewrite_tac[th]) >>
     Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  fs[inl_fit_call_arguments_def]
QED

Theorem inl_fit_cloned_param_write:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ i.inst_operands = [Lit idx] /\
  i.inst_outputs = [v] /\ j.inst_opcode = ASSIGN /\ j.inst_operands = [op] /\
  eval_operand op t = SOME y /\
  (i.inst_opcode = PARAM /\ w2n idx < LENGTH f.if_state.vs_params /\
     x = EL (w2n idx) f.if_state.vs_params /\
     inl_value_agree_bounded sites dyn (w2n t.vs_fmp)
       (if w2n idx < LENGTH HP then EL (w2n idx) HP else NONE)
       (if w2n idx < LENGTH PG then EL (w2n idx) PG else NONE) {} x y \/
   i.inst_opcode = RETPC_PARAM /\ retpc_var f.if_fn v /\
     x = f.if_state.vs_return_pc_token) /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post)
    (step_inst_base j t)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `post = update_var v x f.if_state /\
   step_inst_base j t = OK (update_var (f.if_var v) y t)` by
    (Cases_on `i.inst_opcode = PARAM` >>
     gvs[step_inst_base_opcode_eqs, AllCaseEqs(), inl_effect_outputs_def]) >>
  asm_simp_tac (srw_ss()) [inl_effect_result_def, LET_THM] >>
  irule (SIMP_RULE (srw_ss()) [LET_THM] inl_R_write_result) >>
  Cases_on `i.inst_opcode = PARAM` >>
  gvs[source_memory_write_ranges_def, inl_effect_outputs_def,
      occurrence_out_def, out_prov_def, out_taint_def, eval_operand_def] >>
  metis_tac[]
QED

Theorem inl_fit_cloned_param_operand:
  inl_vars_agree sites dyn g t /\ g.if_var = I /\ eval_operand op g.if_state = SOME x /\
  ~is_label_operand op /\ (!u. op = Var u ==> ~retpc_var g.if_fn u) /\
  op_taint (entry_taint with t_var := g.if_tvar) op = {} ==>
  ?y. eval_operand op t = SOME y /\
      inl_value_agree_bounded sites dyn (w2n t.vs_fmp)
        (op_prov g.if_occ op) (op_prov g.if_prov op) {} x y
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `op` >> fs[is_label_operand_def, eval_operand_def, op_prov_def]
  >- simp[inl_value_agree_bounded_def, inl_value_agree_def, word_agree_except_def] >>
  qpat_x_assum `inl_vars_agree sites dyn g t`
    (mp_tac o REWRITE_RULE[inl_vars_agree_def]) >>
  disch_then (qspecl_then [`s`,`x`] mp_tac) >> simp[]
QED

Theorem inl_fit_cloned_param_effect:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\ fs <> [] /\
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\ o1_run_state_ok vs /\
  inliner_checked_reachable vs C stk PG G tn fn i s /\
  is_param_opcode i.inst_opcode /\ step_inst_base i s = OK post ==>
  a.ia_inst.inst_opcode = ASSIGN /\ a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i
    (OK post) (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule_then assume_tac inliner_checked_reachable_guarded >>
  `?g. fs = [g]` by
    (Cases_on `fs` >> fs[inl_site_boundary_def, inl_site_frame_position_def]) >>
  gvs[] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_site_boundary_def]) >>
  fs[inl_site_frame_position_def, inl_saved_frame_def] >>
  drule inl_fit_occ_call_arguments >> simp[inl_fit_call_arguments_def] >> strip_tac >>
  `inliner_shape_ok C /\ inliner_site_fresh C ist` by fs[inliner_guarded_site_inv_def] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
  `?P. EVERY (fn_ptr_ok P) C.ctx_functions` by metis_tac[inliner_guarded_shape_ptr] >>
  `raw_reachable vs C fn i s` by metis_tac[occ_frame_reachable_projection, frame_reachable_raw] >>
  `active_inst site.site_callee i s` by metis_tac[raw_reachable_active] >>
  `active_inst site.site_target a.ia_inst a.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `MEM fn C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `i.inst_opcode <> FMP_PARAM` by
    (qpat_assum `EVERY (fn_ptr_ok _) _`
       (qspec_then `fn` mp_tac o REWRITE_RULE[EVERY_MEM]) >>
     simp[fn_ptr_ok_def] >>
     disch_then (drule_at (Pat `MEM i _`) o CONJUNCT1 o CONJUNCT2) >>
     strip_tac >> gvs[]) >>
  `MEM i.inst_opcode [PARAM;RETPC_PARAM]` by fs[is_param_opcode_iff] >>
  `active_inst site.site_caller cf.cf_inst cf.cf_state /\
   cf.cf_state.vs_current_bb = site.site_block.bb_label /\
   cf.cf_state.vs_inst_idx = site.site_index /\
   inl_clone_pc site.site_prefix s a.ia_state` by metis_tac[] >>
  qabbrev_tac `ordinal = LENGTH (FILTER (\x. is_param_opcode x.inst_opcode)
    (TAKE s.vs_inst_idx (fn_entry_insts site.site_callee)))` >>
  `ordinal = LENGTH (FILTER (\x. is_param_opcode x.inst_opcode)
    (TAKE s.vs_inst_idx (fn_entry_insts site.site_callee)))` by simp[Abbr`ordinal`] >>
  `?xs v. cf.cf_inst.inst_operands = Label site.site_callee.fn_name::xs /\
    s.vs_inst_idx < dimword (:256) /\ i.inst_operands = [Lit (n2w ordinal)] /\
    i.inst_outputs = [v] /\ (i.inst_opcode = PARAM ==> ordinal < LENGTH xs) /\
    (i.inst_opcode = RETPC_PARAM ==> ordinal = LENGTH xs /\ retpc_var site.site_callee v) /\
    a.ia_inst.inst_opcode = ASSIGN /\ a.ia_inst.inst_operands = [EL ordinal (xs ++ [Lit 0w])] /\
    a.ia_inst.inst_outputs = [STRCAT site.site_prefix v]` by
    (drule_all inl_reach_param_layout_fetch >> simp[Abbr`ordinal`]) >>
  `ordinal <= s.vs_inst_idx` by
    (simp_tac bool_ss [Abbr`ordinal`] >> irule LESS_EQ_TRANS >>
     qexists_tac `LENGTH (TAKE s.vs_inst_idx (fn_entry_insts site.site_callee))` >>
     conj_tac >- MATCH_ACCEPT_TAC LENGTH_FILTER_LEQ >>
     simp[LENGTH_TAKE_EQ]) >>
  `ordinal < dimword (:256)` by decide_tac >>
  qpat_x_assum `Abbrev (ordinal = _)` (K ALL_TAC) >>
  qpat_x_assum `ordinal = LENGTH _` (K ALL_TAC) >>
  `xs = ops` by
    (qpat_assum `decode_invoke cf.cf_inst = SOME (_,ops)` mp_tac >>
     qpat_assum `cf.cf_inst.inst_operands = Label _::xs` (fn operands =>
       simp[NoAsms,decode_invoke_def,operands])) >>
  `a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs` by simp[] >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `!g j t. raw_reachable vs C g j t ==> inst_wf j` by metis_tac[inliner_raw_prefix_shape] >>
  `inl_effect_outputs f [g] i a.ia_inst` by (drule_all inl_fit_boundary_outputs >> simp[]) >>
  simp[] >> Cases_on `i.inst_opcode = PARAM`
  >- suspend "parameter" >> suspend "return_pc"
QED

Resume inl_fit_cloned_param_effect[parameter]:
  `ordinal < LENGTH ops` by fs[] >>
  qabbrev_tac `op = EL ordinal ops` >>
  `a.ia_inst.inst_operands = [op]` by simp[Abbr`op`, EL_APPEND1] >>
  `MEM op ops` by simp[Abbr`op`, EL_MEM] >>
  `MEM cf.cf_fn (reachable_ctx C).ctx_functions` by fs[inl_site_layout_def, LET_THM] >>
  qpat_x_assum `stk = cf::stk'` SUBST_ALL_TAC >>
  qpat_x_assum `xs = ops` SUBST_ALL_TAC >>
  drule_all inl_saved_call_operand_clean >> strip_tac >>
  drule (iffLR inl_eval_operands_list_rel) >> simp[LIST_REL_EL_EQN] >> strip_tac >>
  `eval_operand op g.if_state = SOME (EL ordinal s.vs_params)` by
    (qpat_x_assum `!k. k < LENGTH ops ==> _` (qspec_then `ordinal` mp_tac) >>
     simp[Abbr`op`]) >>
  `inl_vars_agree sites dyn g a.ia_state` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ _` (mp_tac o SIMP_RULE (srw_ss()) [inl_R_def,LET_THM]) >> simp[]) >>
  `~is_label_operand op /\ (!u. op = Var u ==> ~retpc_var g.if_fn u) /\
   op_taint (entry_taint with t_var := g.if_tvar) op = {}` by
    (qpat_assum `!u. op = Var u ==> _` mp_tac >> simp[]) >>
  drule_all inl_fit_cloned_param_operand >> strip_tac >>
  irule inl_fit_cloned_param_write >> simp[] >>
  simp[EL_MAP] >>
  qpat_assum `g.if_occ = _` (pure_once_rewrite_tac o single o SYM) >>
  qpat_assum `g.if_prov = _` (pure_once_rewrite_tac o single o SYM) >>
  qpat_x_assum `inl_value_agree_bounded _ _ _ _ _ _ _ _` mp_tac >> simp[Abbr`op`]
QED

Resume inl_fit_cloned_param_effect[return_pc]:
  `i.inst_opcode = RETPC_PARAM` by fs[] >>
  `a.ia_inst.inst_operands = [Lit 0w]` by fs[rich_listTheory.EL_LENGTH_APPEND_0] >>
  `retpc_var fn v` by
    (qpat_assum `site.site_callee = fn` (pure_once_rewrite_tac o single o SYM) >>
     qpat_x_assum `i.inst_opcode = RETPC_PARAM ==> _`
       (fn th => drule_then strip_assume_tac th) >> first_assum ACCEPT_TAC) >>
  irule inl_fit_cloned_param_write >> simp[eval_operand_def]
QED

Finalise inl_fit_cloned_param_effect
