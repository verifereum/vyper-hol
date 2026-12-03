Theory functionInlinerSiteFitStatic
Ancestors
  functionInlinerSiteRun functionInlinerSiteInv functionInlinerSiteStep
  functionInlinerSiteRel functionInlinerContract frameRawProjection
  frameAllocationHistory o1LowerDloadOccurrence lowerDloadPtrRawReachable
  allocaCacheProps allocaFrontierBound contextRawReachable venomWf
  venomInstIdsProps venomInst vyperCompiler finite_map pred_set words list

(* Select the mapped instruction at the very same activation that supplies
   the raw target prefix. This is independent of the allocation opcode. *)

Theorem inl_fit_boundary_value_inst:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  ~MEM i.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\
  ~is_param_opcode i.inst_opcode ==>
  raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state /\ wf_function a.ia_fn /\
  MEM i (fn_insts fn) /\ a.ia_inst.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i a.ia_inst /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  (i.inst_opcode = ALLOCA ==> a.ia_inst.inst_id = f.if_alloca_id i.inst_id)
Proof
  strip_tac >>
  drule inl_site_boundary_frontier >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  qhdtm_x_assum `inl_site_boundary` mp_tac >>
  simp_tac (srw_ss()) [inl_site_boundary_def] >> strip_tac >>
  `raw_reachable vs C fn i s` by
    metis_tac[occ_frame_reachable_projection, frameRawProjectionTheory.frame_reachable_raw] >>
  drule raw_reachable_members >> strip_tac >>
  `wf_function fn /\ active_inst fn i s` by
    metis_tac[EVERY_MEM, raw_reachable_active] >>
  `wf_function site.site_target` by fs[inl_site_layout_def, LET_THM] >>
  `a.ia_fn = site.site_target \/ a.ia_fn = fn` by
    (qpat_x_assum `inl_site_frame_position _ _ _ _` mp_tac >>
     Cases_on `fs` >> simp[inl_site_frame_position_def] >> metis_tac[]) >>
  `wf_function a.ia_fn` by metis_tac[] >>
  `wf_function f.if_fn /\ active_inst f.if_fn i f.if_state` by simp[] >>
  drule_all inl_site_layout_value_inst >> strip_tac >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by metis_tac[raw_reachable_active] >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by fs[wf_function_def] >>
  `j = a.ia_inst` by metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
  fs[]
QED

Triviality inl_fit_static_unpaid:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ vs.vs_allocas = FEMPTY /\
  MEM i (fn_insts fn) /\ i.inst_opcode = ALLOCA /\
  FLOOKUP s.vs_allocas i.inst_id = NONE ==>
  f.if_alloca_id i.inst_id NOTIN inl_paid_allocas (f::fs)
Proof
  strip_tac >>
  qhdtm_x_assum `inl_site_boundary` mp_tac >>
  simp_tac (srw_ss()) [inl_site_boundary_def] >> strip_tac >>
  `i.inst_id NOTIN FDOM s.vs_allocas` by fs[FLOOKUP_DEF] >>
  Cases_on `fs`
  >- fs[inl_site_frame_position_def, inl_paid_allocas_def] >>
  `INJ site.site_alloca
     {j.inst_id | MEM j (fn_insts site.site_callee) /\ j.inst_opcode = ALLOCA} UNIV /\
   DISJOINT (inl_site_clone_ids site)
     {j.inst_id | MEM j (fn_insts site.site_caller) /\ j.inst_opcode = ALLOCA}` by
    fs[inl_site_layout_def, LET_THM] >>
  fs[inl_site_frame_position_def] >>
  simp[inl_paid_allocas_def] >>
  rpt strip_tac >> gvs[inl_saved_frame_def] >>
  Cases_on `f' = f` >> gvs[]
  >- (CCONTR_TAC >> gvs[] >>
      `?b z. FLOOKUP f.if_state.vs_allocas aid = SOME (b,z)` by
        metis_tac[venomExecProofsTheory.FDOM_FLOOKUP, pairTheory.PAIR] >>
      drule_all occ_frame_reachable_current_allocation_syntax >> strip_tac >>
      qpat_x_assum `INJ _ _ _` mp_tac >>
      simp[INJ_DEF, PULL_EXISTS] >> metis_tac[]) >>
  Cases_on `f' = h` >> gvs[] >>
  CCONTR_TAC >> gvs[] >>
  `?b z. FLOOKUP cf.cf_state.vs_allocas (site.site_alloca i.inst_id) = SOME (b,z)` by
    (simp[flookup_thm] >> Cases_on `cf.cf_state.vs_allocas ' (site.site_alloca i.inst_id)` >> simp[]) >>
  `MEM cf (cf::stk')` by simp[] >>
  drule_all occ_frame_reachable_saved_allocation_syntax >> strip_tac >>
  qpat_x_assum `DISJOINT _ _` mp_tac >>
  simp[DISJOINT_ALT, inl_site_clone_ids_def, PULL_EXISTS] >> metis_tac[]
QED

Triviality inl_fit_mapped_alloca_size:
  inl_operands_mapped v i j ==> alloca_size j = alloca_size i
Proof
  rewrite_tac[inl_operands_mapped_def, alloca_size_def] >>
  disch_then (PURE_ONCE_REWRITE_TAC o single) >>
  Cases_on `i.inst_operands` >> simp[] >>
  rename1 `opd::ops` >> Cases_on `ops` >> Cases_on `opd` >>
  simp[inl_map_operand_def]
QED

Theorem inl_fit_static_cache_credit:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  vs.vs_allocas = FEMPTY /\ i.inst_opcode = ALLOCA /\
  FLOOKUP s.vs_allocas i.inst_id = NONE ==>
  raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state /\
  a.ia_inst.inst_opcode = ALLOCA /\ alloca_size a.ia_inst = alloca_size i /\
  a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
  (!b z. FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (b,z) ==>
         z = alloca_size i)
Proof
  strip_tac >>
  `~MEM i.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\
   ~is_param_opcode i.inst_opcode` by simp[is_param_opcode_def] >>
  drule_all inl_fit_boundary_value_inst >> strip_tac >>
  drule_all inl_fit_static_unpaid >> strip_tac >>
  `alloca_size a.ia_inst = alloca_size i` by metis_tac[inl_fit_mapped_alloca_size] >>
  simp[] >>
  rpt strip_tac >>
  drule_all inl_raw_alloca_cache >>
  simp[alloca_cache_matches_def] >>
  disch_then drule >> strip_tac >>
  `fn_inst_ids_distinct a.ia_fn` by fs[wf_function_def] >>
  drule raw_reachable_members >> strip_tac >>
  `inst = a.ia_inst` by metis_tac[fn_inst_ids_distinct_inj] >>
  fs[alloca_size_def]
QED

