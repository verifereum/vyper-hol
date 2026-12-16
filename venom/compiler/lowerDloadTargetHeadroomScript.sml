(* The output's alloca frontier stays below the initial frame pointer on
   owned states, when the source has DALLOCA. *)
Theory lowerDloadTargetHeadroom
Ancestors
  lowerDloadCurrentSafety lowerDloadScratchSafety lowerDloadAllocationOrigins
  lowerDloadPublicTrace lowerDloadSafetyLocations lowerDloadSafetyKernel
  lowerDloadSafetyAmbient lowerDloadSafetyRelation lowerDloadSafetyBoundary
  lowerDloadScratchTransport ctxLookupAgreeHelpers lowerDloadDefs ptrDiscipline
  unitTransformDefs venomWf venomState list pred_set
Libs lowerDloadOwnedTransitionPackageLib

Theorem ld_prefix_initial_fmp[local]:
  !h t. ld_prefix C fn X p h t0 t ==> t.vs_initial_fmp = t0.vs_initial_fmp
Proof
  Induct >- simp[ld_prefix_zero] >>
  rpt strip_tac >> drule ld_prefix_predecessor >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule step_inst_initial_fmp >> simp[]
QED

Triviality ld_sync_target_frontiers:
  ld_sync lo P C vs0 stk PG G tn fn inst s t A (f::fs) N /\
  o1_ctx_shape C /\ mem_inv dload_headroom_ok C vs0 /\
  ALL_DISTINCT (MAP (\g. g.lf_fn) (f::fs)) ==>
  t.vs_alloca_next < 2 ** 254 /\
  (ctx_has_dalloca C ==> t.vs_alloca_next <= w2n t.vs_initial_fmp) /\
  (!d ai. ld_private f d ai /\ FLOOKUP t.vs_allocas ai = NONE ==>
    t.vs_alloca_next + 32 < 2 ** 254 /\
    (ctx_has_dalloca C ==> t.vs_alloca_next + 32 <= w2n t.vs_initial_fmp))
Proof
  strip_tac >>
  `dload_headroom_ok C fn inst s` by
    (irule ld_sync_source_mem_inv >> metis_tac[]) >>
  drule ld_sync_frontier >> strip_tac >>
  `ctx_has_dalloca C ==>
    t.vs_alloca_next + 32 * (ctx_dload_count C - ld_charge (f::fs)) <=
    w2n t.vs_initial_fmp` by
    (strip_tac >> drule_all ld_sync_dalloca_room >> simp[]) >>
  `s.vs_alloca_next + 32 * ctx_dload_count C < 2 ** 254` by
    fs[dload_headroom_ok_def] >>
  conj_tac >- decide_tac >>
  conj_tac >- (strip_tac >> res_tac >> decide_tac) >>
  rpt strip_tac >> drule_all ld_sync_fresh_charge >>
  strip_tac >> res_tac >> decide_tac
QED

Theorem ld_owned_target_frontiers_static:
  ^ld_owned lo P C C' vs0 Sigma names fn' ti t /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\ mem_inv dload_headroom_ok C vs0 /\
  (!fn. MEM fn C.ctx_functions ==> ir_supply_covers_fn (Sigma fn.fn_name) fn) ==>
  t.vs_alloca_next < 2 ** 254 /\
  (ctx_has_dalloca C ==> t.vs_alloca_next <= w2n t.vs_initial_fmp)
Proof
  simp[] >> strip_tac >>
  qpat_assum `ld_sync _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP ld_sync_head) >>
  qpat_x_assum `frames = _` SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (REWRITE_RULE [listTheory.HD]) >>
  `ALL_DISTINCT (MAP (\g. g.lf_fn) (f::fs))` by
    (irule ld_frames_distinct >> metis_tac[]) >>
  `ir_supply_covers_fn f.lf_supply fn` by
    (qpat_x_assum `EVERY (\f. f.lf_supply = _) _` mp_tac >>
     simp[] >> strip_tac >> metis_tac[]) >>
  `t.vs_initial_fmp = t0.vs_initial_fmp` by metis_tac[ld_prefix_initial_fmp] >>
  pop_assum (fn th => rewrite_tac[th]) >>
  drule ld_sync_source >> strip_tac >>
  drule_all ld_sync_fn_shape >> strip_tac >>
  drule o1_fn_shape_components >> strip_tac >>
  drule_all ld_sync_target_frontiers >> strip_tac >>
  `inst_wf inst` by
    (fs[fn_inst_wf_def, contextCodegenRelTheory.active_inst_def] >>
     metis_tac[MEM_EL]) >>
  Cases_on `inst.inst_opcode = DLOAD` >- suspend "dload" >>
  Cases_on `inst.inst_opcode = DLOADBYTES` >- suspend "dloadbytes" >>
  `X = [inst]` by (irule ld_envelope_ordinary >> metis_tac[]) >>
  `h = 0` by (drule ld_prefix_bound >> simp[]) >>
  gvs[ld_prefix_zero]
QED

Resume ld_owned_target_frontiers_static[dload]:
  `?off out. inst.inst_operands = [off] /\ inst.inst_outputs = [out]` by
    fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  drule ld_sync_active >> simp[] >> strip_tac >>
  drule_all ld_dload_envelope_temporary >> strip_tac >>
  drule_all ld_sync_dload_scratch_bounds_static >> strip_tac >>
  drule_all lower_dload_prefix_scratch >> strip_tac >>
  qpat_x_assum `t.vs_alloca_next <= _ + _` mp_tac >>
  Cases_on `FLOOKUP t0.vs_allocas ai = NONE`
  >- (qpat_x_assum `!d ai. ld_private _ _ _ /\ _ ==> _`
        (qspecl_then [`inst.inst_id`, `ai`] mp_tac) >>
      impl_tac >- asm_rewrite_tac[] >>
      asm_rewrite_tac[EVAL ``2 ** 254 : num``] >> decide_tac) >>
  asm_rewrite_tac[EVAL ``2 ** 254 : num``, arithmeticTheory.ADD_CLAUSES] >>
  qpat_x_assum `t0.vs_alloca_next < 2 ** 254` mp_tac >>
  qpat_x_assum `ctx_has_dalloca C ==> t0.vs_alloca_next <= _` mp_tac >>
  rewrite_tac[EVAL ``2 ** 254 : num``] >> decide_tac
QED

Resume ld_owned_target_frontiers_static[dloadbytes]:
  `?dest off len. inst.inst_operands = [dest;off;len]` by
    fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  drule_all ld_dloadbytes_envelope_temporary >> strip_tac >>
  `h < 2` by (drule ld_prefix_bound >> simp[]) >>
  Cases_on `h = 0` >- gvs[ld_prefix_zero] >>
  `h = 1` by decide_tac >>
  qpat_x_assum `h = 1` SUBST_ALL_TAC >>
  drule_all ld_dloadbytes_prefix_observations >> strip_tac >>
  qpat_x_assum `t.vs_alloca_next = _` (fn th => rewrite_tac[th]) >>
  qpat_x_assum `t0.vs_alloca_next < 2 ** 254` mp_tac >> simp[]
QED
Finalise ld_owned_target_frontiers_static

Theorem ld_owned_target_headroom_static:
  ^ld_owned lo P C C' vs0 Sigma names fn' ti t /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\ mem_inv dload_headroom_ok C vs0 /\
  (!fn. MEM fn C.ctx_functions ==> ir_supply_covers_fn (Sigma fn.fn_name) fn) /\
  ctx_has_dalloca C ==>
  t.vs_alloca_next <= w2n t.vs_initial_fmp
Proof
  strip_tac >> drule_all ld_owned_target_frontiers_static >> simp[]
QED

Theorem ld_owned_target_headroom:
  ^ld_owned lo P C C' vs0 Sigma names fn' ti t /\
  o1_ctx_shape C /\ o1_run_state_ok vs0 /\ mem_inv dload_headroom_ok C vs0 /\
  (!fn. MEM fn C.ctx_functions ==> ir_supply_covers_fn (Sigma fn.fn_name) fn) /\
  ctx_has_dalloca C ==>
  t.vs_alloca_next <= w2n t.vs_initial_fmp
Proof
  strip_tac >> irule (BETA_RULE ld_owned_target_headroom_static) >>
  fs[o1PassContractTheory.o1_run_state_ok_def] >> metis_tac[]
QED
