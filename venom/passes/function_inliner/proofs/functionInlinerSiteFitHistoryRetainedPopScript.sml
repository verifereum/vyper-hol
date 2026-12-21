Theory functionInlinerSiteFitHistoryRetainedPop
Ancestors
  functionInlinerSiteShape contextActiveInstProps
  functionInlinerSiteFitHistory functionInlinerSiteFitHistoryMaps
  functionInlinerSiteFitRet functionInlinerSiteFitVars
  functionInlinerSiteFitOrdinarySupport functionInlinerSiteFitDynamic
  functionInlinerSiteFitAllocNext functionInlinerSiteReplayAdvanceCode
  functionInlinerSiteReplayReturnBind functionInlinerSiteRun functionInlinerSiteRel
  functionInlinerContract ptrDisciplineCallCtx contextRawReachable frameRawProjection
  o1LowerDloadOccurrence o1LowerDloadJointRelation o1LowerDloadJointPop
  o1LowerDloadRelocationKernel o1LowerDloadShared
  functionInlinerSiteStep unitTransformDefs unitShapeDefs o1PassContract
  functionInlinerSiteGuard frameJointTransition allocaFrontierBound venomExecSemantics
  venomInst venomWf venomState finite_map pred_set list

(* Transport the saved packet at the exact resumption witness. This also
   handles a suspended activation that was executing the cloned callee. *)
Triviality inl_fit_retained_restore_at:
  inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a ss sites dyn /\
  inl_fit_history vs C C' lo D site a fs ss stk U sites dyn /\
  guarded_frame_reachable vs C stk PG G' tn' fn j s' /\
  occ_frame_reachable vs C stk PG G' tn' fn j s' n' owner U B' HP H' /\
  occurrence_annotation_ok (dyn_floor C vs) n' owner U B' HP H' stk PG G' s' /\
  ld_joint_erasure sites B' /\
  f' = f with <|if_state := s'; if_occ := H'; if_prov := G'; if_tvar := tn'.t_var|> /\
  inl_at_activation vs C' b /\ inl_site_frame_position site f' fs b /\
  inl_R lo D tn' sites dyn (inl_site_clone_ids site) (f'::fs) b.ia_state /\
  EVERY (\g. inl_available g.if_var g.if_state b.ia_state) (f'::fs) /\
  b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
  b.ia_state.vs_params = a.ia_state.vs_params /\ s'.vs_params = s.vs_params /\
  b.ia_state.vs_fmp = a.ia_state.vs_fmp /\ s'.vs_fmp = s.vs_fmp ==>
  inl_fit_live_history vs C C' lo D site (JointConfig stk PG G' tn' fn j s' oms' om' hs' h')
Proof
  strip_tac >>
  `inl_fit_history vs C C' lo D site b fs ss stk U sites dyn` by
    (irule inl_fit_history_advance >> simp[] >> goal_assum (drule_at Any) >> simp[]) >>
  simp[inl_fit_live_history_def] >>
  qexistsl_tac [`n'`,`owner`,`U`,`B'`,`HP`,`H'`,`f'`,`fs`,`b`,`ss`,`sites`,`dyn`] >>
  simp[inl_fit_at_def] >>
  qhdtm_x_assum `inl_fit_at` (strip_assume_tac o PURE_REWRITE_RULE [inl_fit_at_def, inl_site_boundary_def]) >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn s' b.ia_state` by
    (qpat_x_assum `inl_dynamic_geometry _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC[inl_dynamic_geometry_def] >> metis_tac[]) >>
  qpat_x_assum `f' = _` SUBST_ALL_TAC >>
  fs[inl_site_boundary_def] >>
  Cases_on `fs` >> fs[]
  >- (irule inl_fit_saved_advance >> qexistsl_tac [`a`,`dyn`,`sites`] >> simp[SUBMAP_REFL]) >>
  Cases_on `t` >> fs[] >> metis_tac[inl_fit_saved_advance, SUBMAP_REFL]
QED

(* On the retained branch the PC operand is used by the target RET itself. *)
Triviality inl_fit_retained_exit:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ fmp_free_ctx C /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\ taint_ok fn tn i s /\
  inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f [] a ss sites dyn /\
  active_inst fn i s /\ step_inst fuel C i s = IntRet ret send ==>
  send = s /\ ret.iret_adopt_fmp = NONE /\ inliner_allocation_fits vs C i s /\
  step_inst fuel C' a.ia_inst a.ia_state = IntRet ret a.ia_state
Proof
  strip_tac >>
  qhdtm_x_assum `inl_fit_at` (strip_assume_tac o PURE_REWRITE_RULE [inl_fit_at_def, inl_site_boundary_def]) >>
  drule_all inl_fit_ret_source >> strip_tac >> simp[] >>
  `raw_reachable vs C fn i s` by
    (irule frame_reachable_raw >>
     metis_tac[inliner_shape_context_functions, occ_frame_reachable_projection]) >>
  drule_all inliner_raw_prefix_shape >> strip_tac >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
     fs[occurrence_annotation_ok_def] >>
  `EVERY (\op. ~is_label_op op) ops /\
   (!v. MEM (Var v) ops ==> ~retpc_var fn v /\
     FLOOKUP H v = NONE /\ FLOOKUP G v = NONE /\
     op_taint (entry_taint with t_var := tn.t_var) (Var v) = {})` by
    (irule inl_fit_ret_operands >> goal_assum (drule_at Any) >>
     simp[] >> metis_tac[]) >>
  gvs[] >>
  qpat_assum `f.if_tvar = _` (rule_assum_tac o REWRITE_RULE o single o SYM) >>
  drule_all inl_fit_retained_ret_step >> simp[]
QED

(* Relocation agreements are only demanded on the saved maps; however the
   memory and the shared state are from the effective callee exit. *)
Triviality inl_fit_retained_exit_memory:
  inl_R lo D tn sites dyn (inl_site_clone_ids site) [f] t /\
  sites0 SUBMAP sites /\ dyn0 SUBMAP dyn /\
  cf.cf_state.vs_call_ctx = f.if_state.vs_call_ctx ==>
  inl_site_memory_agree sites0 dyn0 lo tn.t_mem f.if_state.vs_memory t.vs_memory /\
  ld_shared_agree D cf.cf_state.vs_call_ctx.cc_address tn f.if_state t /\
  f.if_state.vs_returndata = t.vs_returndata
Proof
  simp[inl_R_def, LET_THM, inl_site_memory_agree_def, ld_memory_agree_def] >>
  metis_tac[FLOOKUP_SUBMAP]
QED

Triviality inl_fit_retained_output_names:
  inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a ss sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  i.inst_opcode = INVOKE ==>
  ALL_DISTINCT i.inst_outputs /\ INJ f.if_var UNIV UNIV /\
  (!g v k. MEM g fs /\ MEM v i.inst_outputs /\ k IN FDOM g.if_state.vs_vars ==>
    g.if_var k <> f.if_var v)
Proof
  simp[inl_fit_at_def] >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
  `!g j t. raw_reachable vs C g j t ==> inst_wf j` by
    metis_tac[inliner_raw_prefix_shape] >>
  drule_all inl_fit_boundary_outputs >> strip_tac >>
  reverse conj_tac >- fs[inl_effect_outputs_def] >>
  `raw_reachable vs C fn i s` by
    (qhdtm_assum `inl_site_boundary`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
     metis_tac[occ_frame_reachable_projection, frame_reachable_raw]) >>
  `MEM i (fn_insts fn)` by
    metis_tac[raw_reachable_active, active_inst_mem_fn_insts] >>
  drule_all inl_fit_reachable_fn_shape >> simp[EVERY_MEM] >>
  strip_tac >> first_x_assum (qspec_then `i` mp_tac) >> simp[]
QED

Theorem inl_fit_history_pop_retained_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\ fmp_free_ctx C /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\ taint_ok fn tn i s /\
  inl_fit_at vs C C' lo D site (JointConfig (cf::stk) PG G tn fn i s oms om hs h)
    n owner (u::U) B HP H f [] a ss sites dyn /\
  inl_fit_history vs C C' lo D site a [] ss (cf::stk) (u::U) sites dyn /\
  active_inst fn i s /\ step_inst fuel C i s = IntRet ret send /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state cf.cf_state send)) = SOME post /\
  active_inst cf.cf_fn next (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) ==>
  inl_fit_live_history vs C C' lo D site
    (JointConfig stk cf.cf_params (DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)))
      (tn with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs)))
      cf.cf_fn next (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) oms' om' hs' h')
Proof
  simp[LET_THM] >> strip_tac >>
  Cases_on `ss` >- fs[inl_fit_history_def] >>
  rename1 `inl_fit_history _ _ _ _ _ _ a [] (saved::ss0) _ _ _ _` >>
  PairCases_on `saved` >> rename1 `inl_fit_history _ _ _ _ _ _ a [] ((f0,fs0,a0)::ss0) _ _ _ _` >>
  drule inl_fit_history_pop_retained >> strip_tac >>
  drule_all inl_fit_retained_exit >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
  `frame_reachable F vs C (cf::stk) PG G tn fn i s` by
    (qpat_assum `inl_fit_at _ _ _ _ _ _ (JointConfig (cf::stk) _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_fit_at_def, inl_site_boundary_def]) >>
     metis_tac[occ_frame_reachable_projection]) >>
  `cf.cf_state.vs_call_ctx = s.vs_call_ctx` by
    (drule ptr_reachable_stack_call_ctx >> simp[] >> metis_tac[]) >>
  drule_all frame_reachable_prefix_stack >> simp[matched_prefix_stack_def] >> strip_tac >>
  `ALL_DISTINCT cf.cf_inst.inst_outputs /\ INJ f0.if_var UNIV UNIV /\
    (!g v k. MEM g fs0 /\ MEM v cf.cf_inst.inst_outputs /\ k IN FDOM g.if_state.vs_vars ==>
      g.if_var k <> f0.if_var v)` by
    (drule_all inl_fit_retained_output_names >> simp[]) >>
  qpat_assum `inl_fit_at _ _ _ _ _ _ (JointConfig (cf::stk) _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_fit_at_def, inl_site_boundary_def]) >>
  `ld_joint_erasure sites0 (DRESTRICT B {key | FST key <> owner})` by
    (drule_all inl_fit_saved_static_pop >> simp[LET_THM] >> metis_tac[]) >>
  drule_all inl_fit_ret_source_pop >> simp[LET_THM] >> strip_tac >>
  `inl_site_memory_agree sites0 dyn0 lo tn.t_mem s.vs_memory a.ia_state.vs_memory /\
   ld_shared_agree D cf.cf_state.vs_call_ctx.cc_address tn s a.ia_state /\
   s.vs_returndata = a.ia_state.vs_returndata` by
    (`sites0 SUBMAP sites` by simp[] >>
     `cf.cf_state.vs_call_ctx = f.if_state.vs_call_ctx` by simp[] >>
     drule_all inl_fit_retained_exit_memory >> simp[]) >>
  qpat_assum `inl_fit_at _ _ _ _ _ _ (JointConfig stk _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_fit_at_def, inl_site_boundary_def]) >>
  `wf_function a.ia_fn /\ wf_function a0.ia_fn` by
    (`wf_function f.if_fn /\ wf_function f0.if_fn` by simp[] >>
     qpat_assum `inl_site_frame_position site f [] a`
       (mp_then Any (drule_all_then (assume_tac o CONJUNCT1)) inl_site_position_wf) >>
     qpat_assum `inl_site_frame_position site f0 fs0 a0`
       (mp_then Any (drule_all_then (assume_tac o CONJUNCT1)) inl_site_position_wf) >>
     simp[]) >>
  `bind_outputs cf.cf_inst.inst_outputs ret.iret_values
      (merge_callee_state f0.if_state s) = SOME post` by
    fs[adopt_return_fmp_def] >>
  qabbrev_tac `keep = COMPL (set cf.cf_inst.inst_outputs)` >>
  qabbrev_tac `tn' = tn with t_var := DRESTRICT cf.cf_tvar keep` >>
  `inl_site_memory_agree sites0 dyn0 lo tn'.t_mem s.vs_memory a.ia_state.vs_memory /\
   ld_shared_agree D f0.if_state.vs_call_ctx.cc_address tn' s a.ia_state` by
    (fs[Abbr `tn'`, ld_shared_agree_def] >> (metisTools.METIS_TAC [])) >>
  qpat_x_assum `ld_shared_agree _ _ tn _ _` kall_tac >>
  drule_all inl_fit_retained_resume >> simp[LET_THM] >> strip_tac >>
  qpat_x_assum `Abbrev (tn' = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qabbrev_tac `res = post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx` >>
  qmatch_asmsub_abbrev_tac `inl_site_frame_position site f1 fs0 b` >>
  irule inl_fit_retained_restore_at >>
  qpat_assum `inl_fit_at _ _ _ _ _ _ _ _ _ _ _ _ _ f0 fs0 a0 ss0 sites0 dyn0` (irule_at Any) >>
  qpat_assum `inl_site_frame_position site f1 fs0 b` (irule_at Any) >>
  qexistsl_tac [`n`,`DRESTRICT u.of_prov keep`,`DRESTRICT B {key | FST key <> owner}`] >>
  simp[Abbr `f1`] >> fs[Abbr `res`]
QED
