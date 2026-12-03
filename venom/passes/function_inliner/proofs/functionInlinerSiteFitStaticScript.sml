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
