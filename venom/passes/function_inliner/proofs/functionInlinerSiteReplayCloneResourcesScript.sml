Theory functionInlinerSiteReplayCloneResources
Ancestors
  functionInlinerSiteReplayReturnFrames functionInlinerSiteCall functionInlinerSiteRun
  lowerDloadPtrRuntimeSupport functionInlinerContract functionInlinerSiteRel
  functionInlinerSiteInv frameExecutionPrefix venomState finite_map pred_set combin list words

Theorem inl_replay_clone_allocation:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f [f0] a /\ f0.if_state = cf.cf_state /\
  cf.cf_fn = f0.if_fn /\
  frame_reachable vs C (cf::stk) PG G tn f.if_fn ri f.if_state /\ vs.vs_allocas = FEMPTY ==>
  f.if_state.vs_alloca_next = f0.if_state.vs_alloca_next + inl_alloca_bytes f.if_state.vs_allocas /\
  INJ f.if_alloca_id (FDOM f.if_state.vs_allocas) UNIV /\
  DISJOINT (IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas)) (inl_paid_allocas [f0]) /\
  IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas) SUBSET inl_site_clone_ids site
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_reachable_stack_frontier >> simp_tac (srw_ss()) [inl_stack_frontier_def] >> strip_tac >>
  drule_all dload_frame_alloca_support >>
  simp_tac (srw_ss()) [MEM_MAP, MEM_FILTER, GSPECIFICATION] >> strip_tac >>
  qpat_x_assum `inl_site_frame_position _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_frame_position_def]) >>
  qpat_x_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
  gvs[inl_paid_allocas_cons, inl_paid_allocas_def, MEM_MAP, MEM_FILTER] >>
  `!fn. set (MAP (\i. i.inst_id) (FILTER (\i. i.inst_opcode = ALLOCA) (fn_insts fn))) =
        {i.inst_id | MEM i (fn_insts fn) /\ i.inst_opcode = ALLOCA}` by
    simp[EXTENSION, MEM_MAP, MEM_FILTER, CONJ_COMM] >>
  fs[] >>
  `IMAGE site.site_alloca (FDOM f.if_state.vs_allocas) SUBSET inl_site_clone_ids site` by
    (simp[inl_site_clone_ids_def] >> irule IMAGE_SUBSET >> first_assum ACCEPT_TAC) >>
  conj_tac >- (irule INJ_SUBSET >> goal_assum (drule_at Any) >> metis_tac[SUBSET_REFL]) >>
  conj_tac >- metis_tac[DISJOINT_SUBSET, DISJOINT_SUBSET'] >>
  first_assum ACCEPT_TAC
QED

Theorem inl_replay_clone_environment:
  frame_reachable vs C (cf::stk) PG G tn fn ri s /\
  inliner_shape_ok C /\ fmp_free_ctx C /\ mem_inv raw_mem_ok C vs ==>
  inl_replay_env cf.cf_state = inl_replay_env s /\
  w2n cf.cf_state.vs_fmp <= w2n s.vs_fmp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  conj_tac
  >- (drule inl_replay_reachable_env >> simp_tac (srw_ss()) [] >> metis_tac[]) >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  drule_all inl_replay_reachable_fmp >> simp[inl_replay_fmp_stack_def]
QED
