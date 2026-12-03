Theory functionInlinerSiteReplayReturnSource
Ancestors
  functionInlinerSiteRun functionInlinerSiteInv functionInlinerSiteFitVarSupport
  functionInlinerWf functionInlinerContract frameRawProjection
  frameReachableAssignAlias allocaFrontierBound cfgTransform list string
  finite_map pred_set combin venomWf cfgTransformProofs functionInlinerDefs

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
