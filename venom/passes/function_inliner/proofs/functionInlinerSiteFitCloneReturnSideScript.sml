Theory functionInlinerSiteFitCloneReturnSide
Ancestors
  functionInlinerSiteFitFreshVars
  functionInlinerSiteFitVars functionInlinerSiteGuard functionInlinerSiteRun
  functionInlinerSiteCall functionInlinerContract frameAllocationHistory
  frameRawProjection lowerDloadPtrRawReachable fmpStageReclaimSound
  rawReachableFmp frameActivationSeparation taintAgree o1PassContract
  unitTransformDefs venomExecSemantics venomState venomWf
  functionInlinerDefs functionInlinerSiteRel ptrDisciplineEmptyTaint
  allocaFrontierBound cfgTransformProofs venomInst unitShapeDefs
  o1LowerDloadOccurrence venomExecProofs contextRawReachable
  finite_map pred_set words list arithmetic

(* With the guarded no-wrap check, a source non-call step cannot lower FMP. *)
Triviality inl_fit_fmp_step:
  pre_fmp_opcode i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  dalloca_no_wrap i s /\ step_inst fuel C i s = OK t ==>
  w2n s.vs_fmp <= w2n t.vs_fmp
Proof
  strip_tac >>
  `step_inst_base i s = OK t` by metis_tac[step_inst_non_invoke] >>
  Cases_on `i.inst_opcode = DALLOCA`
  >- (gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
      gvs[dalloca_no_wrap_def] >>
      simp[update_var_def, word_add_n2w, w2n_n2w, w2n_add_2]) >>
  `t.vs_fmp = s.vs_fmp` by
    (irule step_inst_base_OK_fmp_frame >> qexists_tac `i` >> fs[pre_fmp_opcode_def]) >>
  simp[]
QED

Definition inl_fit_fmp_stack_def:
  (inl_fit_fmp_stack [] (s:venom_state) <=> T) /\
  (inl_fit_fmp_stack (cf::stk) s <=>
     w2n cf.cf_state.vs_fmp <= w2n s.vs_fmp /\
     inl_fit_fmp_stack stk cf.cf_state)
End

Triviality inl_fit_fmp_stack_step:
  inl_fit_fmp_stack stk s /\ w2n s.vs_fmp <= w2n t.vs_fmp ==>
  inl_fit_fmp_stack stk t
Proof
  Cases_on `stk` >> simp[inl_fit_fmp_stack_def] >> decide_tac
QED

Triviality inl_fit_pre_fmp_active:
  fmp_free_ctx C /\ MEM fn C.ctx_functions /\ active_inst fn i s ==>
  pre_fmp_opcode i.inst_opcode
Proof
  simp[fmp_free_ctx_def, pre_fmp_ops_def, EVERY_MEM] >>
  metis_tac[active_inst_mem_fn_insts]
QED

Triviality inl_fit_guarded_fmp_stack:
  !vs C stk PG G tn fn i s. guarded_frame_reachable vs C stk PG G tn fn i s ==>
  fmp_free_ctx C ==> MEM fn C.ctx_functions /\
    EVERY (\cf. MEM cf.cf_fn C.ctx_functions) stk /\ inl_fit_fmp_stack stk s
Proof
  ho_match_mp_tac guarded_frame_reachable_ind >> rpt conj_tac
  >- (simp[inl_fit_fmp_stack_def] >> metis_tac[lookup_function_MEM])
  >- (rpt strip_tac >> gvs[] >>
      irule inl_fit_fmp_stack_step >> qexists_tac `s` >> simp[] >>
      irule inl_fit_fmp_step >> fs[inliner_allocation_fits_def] >>
      metis_tac[inl_fit_pre_fmp_active])
  >- (rpt strip_tac >> gvs[] >>
      irule inl_fit_fmp_stack_step >> qexists_tac `s` >> simp[] >>
      drule fmp_enters_block_frontier >> simp[] >> strip_tac >>
      irule inl_fit_fmp_step >> fs[inliner_allocation_fits_def] >>
      metis_tac[inl_fit_pre_fmp_active,is_terminator_def])
  >- (rpt strip_tac >> drule setup_callee_frame >>
      drule fmp_enters_block_frontier >> gvs[inl_fit_fmp_stack_def] >>
      metis_tac[lookup_function_MEM]) >>
  rpt strip_tac >> gvs[inl_fit_fmp_stack_def] >>
  `pre_fmp_opcode i.inst_opcode` by metis_tac[inl_fit_pre_fmp_active] >>
  `ret.iret_adopt_fmp = NONE` by
    (fs[pre_fmp_opcode_def] >> metis_tac[CONJUNCT1 run_defs_no_adopt_fmp]) >>
  drule bind_outputs_allocation_frame >>
  simp[adopt_return_fmp_def, merge_callee_state_def] >> strip_tac >>
  irule inl_fit_fmp_stack_step >> qexists_tac `f.cf_state` >> simp[]
QED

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

Triviality inl_fit_clone_return_outputs:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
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
  >- (fs[inliner_shape_ok_def, LET_THM, EVERY_MEM] >> metis_tac[]) >>
  gen_tac >> strip_tac >>
  `MEM v (fn_all_vars site.site_caller)` by
    (qpat_x_assum `MEM ivk (fn_insts _)` mp_tac >>
     simp[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     metis_tac[inst_output_in_fn_all_vars]) >>
  `!w. v <> STRCAT (inline_prefix ist.is_inline_count) w` by
    metis_tac[inl_fit_reachable_var_fresh] >>
  simp[MEM_MAP, PULL_EXISTS] >> Cases >> simp[clone_operand_def, AllCaseEqs()]
QED

Triviality inl_fit_clone_cache_origins:
  occ_frame_reachable vs C (cf::stk) PG G tn fn i s n owner U B HP H /\
  vs.vs_allocas = FEMPTY ==>
  FDOM s.vs_allocas SUBSET {j.inst_id | MEM j (fn_insts fn) /\ j.inst_opcode = ALLOCA} /\
  FDOM cf.cf_state.vs_allocas SUBSET
    {j.inst_id | MEM j (fn_insts cf.cf_fn) /\ j.inst_opcode = ALLOCA}
Proof
  strip_tac >> simp[SUBSET_DEF, FDOM_FLOOKUP, PULL_EXISTS] >> conj_tac
  >- (rpt gen_tac >> Cases_on `y` >> strip_tac >>
      drule_all occ_frame_reachable_current_allocation_syntax >> simp[] >> metis_tac[]) >>
  rpt gen_tac >> Cases_on `y` >> strip_tac >>
  `MEM cf (cf::stk)` by simp[] >>
  drule_all occ_frame_reachable_saved_allocation_syntax >> simp[] >> metis_tac[]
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
  drule_all inl_fit_guarded_fmp_stack >> simp[inl_fit_fmp_stack_def] >> strip_tac >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule inl_reachable_stack_frontier >> simp[inl_stack_frontier_def] >> strip_tac >>
  drule_all inl_fit_clone_cache_origins >> strip_tac >>
  `f.if_fn = fn /\ f.if_state = s /\ g.if_fn = cf.cf_fn /\ g.if_state = cf.cf_state` by
    fs[inl_saved_frame_def] >>
  `INJ f.if_alloca_id (FDOM f.if_state.vs_allocas) UNIV /\
   DISJOINT (IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas)) (inl_paid_allocas [g]) /\
   IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas) SUBSET inl_site_clone_ids site` by
    (irule inl_fit_clone_cache_names >> simp[] >> conj_tac >- metis_tac[] >>
     qexistsl_tac [`C`,`C'`,`id`,`ist`,`ist'`] >> simp[]) >>
  `w2n s.vs_fmp <= w2n a.ia_state.vs_fmp` by gvs[inl_R_def, LET_THM] >>
  gvs[] >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  drule_all frame_reachable_saved_raw >> simp[] >> strip_tac >>
  `cf.cf_fn = site.site_caller /\ cf.cf_state.vs_current_bb = site.site_block.bb_label /\
   cf.cf_state.vs_inst_idx = site.site_index` by gvs[inl_site_frame_position_def] >>
  `active_inst site.site_caller cf.cf_inst cf.cf_state` by metis_tac[raw_reachable_active] >>
  drule_all inl_fit_clone_return_outputs >> simp[]
QED
