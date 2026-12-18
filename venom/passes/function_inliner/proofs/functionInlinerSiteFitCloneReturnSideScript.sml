Theory functionInlinerSiteFitCloneReturnSide
Ancestors
  functionInlinerSiteReachFrameFmp contextActiveInstProps
  lowerDloadPtrRuntimeSupport functionInlinerSiteShape[qualified,ignore_grammar]
  functionInlinerSiteFitFreshVars
  functionInlinerSiteFitVars functionInlinerSiteGuard functionInlinerSiteRun
  functionInlinerSiteCall functionInlinerContract o2FunctionInlinerContract o2UnitShapeDefs
  frameAllocationHistory
  frameRawProjection lowerDloadPtrRawReachable fmpStageReclaimSound
  rawReachableFmp frameActivationSeparation taintAgree o1PassContract
  unitTransformDefs venomExecSemantics venomState venomWf
  functionInlinerDefs functionInlinerSiteRel ptrDisciplineEmptyTaint
  allocaFrontierBound cfgTransformProofs venomInst unitShapeDefs
  o1LowerDloadOccurrence venomExecProofs contextRawReachable
  finite_map pred_set words list arithmetic

(* With the guarded no-wrap check, a source non-call step cannot lower FMP. *)
Triviality inl_fit_clone_cache_names:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f [g] a /\
  FDOM f.if_state.vs_allocas SUBSET
     {j.inst_id | MEM j (fn_insts f.if_fn) /\ j.inst_opcode = ALLOCA} /\
  FDOM g.if_state.vs_allocas SUBSET
     {j.inst_id | MEM j (fn_insts g.if_fn) /\ j.inst_opcode = ALLOCA} ==>
  INJ f.if_alloca_id (FDOM f.if_state.vs_allocas) UNIV /\
  DISJOINT (IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas)) (inl_paid_allocas [g]) /\
  IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas) SUBSET inl_site_clone_ids site
Proof
  strip_tac >> fs[inl_site_frame_position_def, inl_site_layout_def, LET_THM] >>
  `inl_paid_allocas [g] = FDOM g.if_state.vs_allocas` by
    simp[inl_paid_allocas_def, EXTENSION] >>
  `IMAGE site.site_alloca (FDOM f.if_state.vs_allocas) SUBSET inl_site_clone_ids site` by
    (simp[inl_site_clone_ids_def] >> metis_tac[IMAGE_SUBSET]) >>
  simp[] >> conj_tac
  >- metis_tac[INJ_SUBSET, SUBSET_REFL] >>
  irule DISJOINT_SUBSET' >> qexists_tac `inl_site_clone_ids site` >> simp[] >>
  irule DISJOINT_SUBSET >>
  qexists_tac `{j.inst_id | MEM j (fn_insts site.site_caller) /\ j.inst_opcode = ALLOCA}` >>
  gvs[]
QED

Theorem inl_fit_invoke_outputs_at:
  inliner_shape_ok_at shape C /\ MEM fn (reachable_ctx C).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE ==>
  ALL_DISTINCT inst.inst_outputs
Proof
  Cases_on `shape` >>
  rw[inliner_shape_ok_at_def, inliner_shape_ok_def, LET_THM, EVERY_MEM] >>
  qpat_x_assum `!f. MEM f (reachable_ctx C).ctx_functions ==> canonical_param_prefix f /\ _`
    (qspec_then `fn` mp_tac) >>
  simp[] >> strip_tac >>
  qpat_x_assum `!i. MEM i (fn_insts fn) ==> _`
    (qspec_then `inst` mp_tac) >> simp[]
QED

Triviality inl_fit_clone_return_outputs:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\
  active_inst site.site_caller call_inst s /\ s.vs_current_bb = site.site_block.bb_label /\
  s.vs_inst_idx = site.site_index ==>
  get_instruction site.site_block site.site_index = SOME call_inst /\
  ALL_DISTINCT call_inst.inst_outputs /\
  !v. MEM v call_inst.inst_outputs ==>
    ~MEM (Var v) (MAP (clone_operand site.site_prefix (fn_labels site.site_callee)) ops)
Proof
  strip_tac >>
  fs[inl_site_layout_def, LET_THM] >>
  `ALL_DISTINCT (fn_labels site.site_caller)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >> gvs[] >>
  rename1 `active_inst site.site_caller ivk _` >>
  `MEM ivk (fn_insts site.site_caller)` by metis_tac[active_inst_mem_fn_insts] >>
  conj_tac
  >- metis_tac[inl_fit_invoke_outputs_at] >>
  gen_tac >> strip_tac >>
  `MEM v (fn_all_vars site.site_caller)` by
    (qpat_x_assum `MEM ivk (fn_insts _)` mp_tac >>
     simp[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     metis_tac[inst_output_in_fn_all_vars]) >>
  `!w. v <> STRCAT (inline_prefix ist.is_inline_count) w` by
    metis_tac[inl_fit_reachable_var_fresh] >>
  simp[functionInlinerSiteShapeTheory.inline_da_clone_operand_var] >> metis_tac[]
QED

Theorem inl_fit_clone_return_geometry_at:
  frame_reachable vs C (cf::stk) PG G tn fn i s /\
  inl_site_frame_position site f [g] a /\
  f.if_fn = fn /\ f.if_state = s /\ g.if_fn = cf.cf_fn /\ g.if_state = cf.cf_state /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ vs.vs_allocas = FEMPTY ==>
  f.if_state.vs_alloca_next = g.if_state.vs_alloca_next + inl_alloca_bytes f.if_state.vs_allocas /\
  INJ f.if_alloca_id (FDOM f.if_state.vs_allocas) UNIV /\
  DISJOINT (IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas)) (inl_paid_allocas [g]) /\
  IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas) SUBSET inl_site_clone_ids site /\
  get_instruction site.site_block site.site_index = SOME cf.cf_inst /\
  ALL_DISTINCT cf.cf_inst.inst_outputs /\
  (!v. MEM v cf.cf_inst.inst_outputs ==>
    ~MEM (Var v) (MAP (clone_operand site.site_prefix (fn_labels site.site_callee)) ops))
Proof
  strip_tac >>
  drule inl_reachable_stack_frontier >> simp[inl_stack_frontier_def] >> strip_tac >>
  drule_all dload_frame_alloca_support >> simp[] >> strip_tac >>
  `!fn. set (MAP (\i. i.inst_id) (FILTER (\i. i.inst_opcode = ALLOCA) (fn_insts fn))) =
     {j.inst_id | MEM j (fn_insts fn) /\ j.inst_opcode = ALLOCA}` by
    (simp[EXTENSION, MEM_MAP, MEM_FILTER, GSPECIFICATION] >> metis_tac[]) >>
  `INJ f.if_alloca_id (FDOM f.if_state.vs_allocas) UNIV /\
   DISJOINT (IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas)) (inl_paid_allocas [g]) /\
   IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas) SUBSET inl_site_clone_ids site` by
    (irule inl_fit_clone_cache_names >> simp[] >> rpt conj_tac
     >- metis_tac[] >- metis_tac[] >- metis_tac[] >>
     qexistsl_tac [`C`,`C'`,`id`,`ist`,`ist'`] >> simp[]) >>
  gvs[] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[functionInlinerSiteShapeTheory.inliner_shape_context_functions_at] >>
  drule_all frame_reachable_saved_raw >> simp[] >> strip_tac >>
  `cf.cf_fn = site.site_caller /\ cf.cf_state.vs_current_bb = site.site_block.bb_label /\
   cf.cf_state.vs_inst_idx = site.site_index` by gvs[inl_site_frame_position_def] >>
  `active_inst site.site_caller cf.cf_inst cf.cf_state` by metis_tac[raw_reachable_active] >>
  drule_all inl_fit_clone_return_outputs >> simp[]
QED

Theorem inl_fit_clone_return_geometry:
  frame_reachable vs C (cf::stk) PG G tn fn i s /\
  inl_site_frame_position site f [g] a /\
  f.if_fn = fn /\ f.if_state = s /\ g.if_fn = cf.cf_fn /\ g.if_state = cf.cf_state /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_allocas = FEMPTY ==>
  f.if_state.vs_alloca_next = g.if_state.vs_alloca_next + inl_alloca_bytes f.if_state.vs_allocas /\
  INJ f.if_alloca_id (FDOM f.if_state.vs_allocas) UNIV /\
  DISJOINT (IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas)) (inl_paid_allocas [g]) /\
  IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas) SUBSET inl_site_clone_ids site /\
  get_instruction site.site_block site.site_index = SOME cf.cf_inst /\
  ALL_DISTINCT cf.cf_inst.inst_outputs /\
  (!v. MEM v cf.cf_inst.inst_outputs ==>
    ~MEM (Var v) (MAP (clone_operand site.site_prefix (fn_labels site.site_callee)) ops))
Proof
  ACCEPT_TAC (REWRITE_RULE [o2FunctionInlinerContractTheory.inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_fit_clone_return_geometry_at))
QED

(* All these facts concern the same caller saved on the source stack. *)
Theorem inl_fit_clone_return_side:
  inl_site_boundary vs C C' lo D site
    (JointConfig (cf::stk) PG G tn fn i s oms om hs h)
    n owner (u::U) B HP H f [g] a suspended sites dyn /\
  guarded_frame_reachable vs C (cf::stk) PG G tn fn i s /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ fmp_free_ctx C /\ vs.vs_allocas = FEMPTY ==>
  w2n g.if_state.vs_fmp <= w2n a.ia_state.vs_fmp /\
  f.if_state.vs_alloca_next = g.if_state.vs_alloca_next + inl_alloca_bytes f.if_state.vs_allocas /\
  INJ f.if_alloca_id (FDOM f.if_state.vs_allocas) UNIV /\
  DISJOINT (IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas)) (inl_paid_allocas [g]) /\
  IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas) SUBSET inl_site_clone_ids site /\
  get_instruction site.site_block site.site_index = SOME cf.cf_inst /\
  ALL_DISTINCT cf.cf_inst.inst_outputs /\
  (!v. MEM v cf.cf_inst.inst_outputs ==>
    ~MEM (Var v) (MAP (clone_operand site.site_prefix (fn_labels site.site_callee)) ops))
Proof
  strip_tac >>
  qpat_x_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    mp_tac >>
  simp_tac (srw_ss()) [inl_site_boundary_def] >> strip_tac >>
  `inl_saved_frame g cf u` by fs[] >>
  drule_all inl_reach_guarded_stack_fmp >> simp[sortingTheory.SORTED_DEF] >> strip_tac >>
  drule occ_frame_reachable_projection >> strip_tac >>
  `f.if_fn = fn /\ f.if_state = s /\ g.if_fn = cf.cf_fn /\ g.if_state = cf.cf_state` by
    fs[inl_saved_frame_def] >>
  `w2n s.vs_fmp <= w2n a.ia_state.vs_fmp` by gvs[inl_R_def, LET_THM] >>
  drule_all inl_fit_clone_return_geometry >> simp[] >> strip_tac >> simp[] >>
  decide_tac
QED
