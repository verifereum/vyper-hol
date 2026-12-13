Theory o2RemoveUnusedDropRows
Ancestors o2RemoveUnusedDropRelation o1LowerDloadJointRelation
  o1LowerDloadShared o1LowerDloadOccurrence ptrDiscipline o1SafeUpto
  lowerDloadDefs frameRawProjection contextCodegenRel venomInst venomState
  unitMemInv unitShapeDefs venomWf list words

Theorem drop_headroom_at_boundary:
  drop_boundary vs C C' lo D stk PG G tn func inst s t n a U B HP H sites ts /\
  dload_headroom_ok C func inst s /\ ctx_dload_count C' <= ctx_dload_count C /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) ==>
  dload_headroom_ok C' target next t
Proof
  simp[drop_boundary_def, drop_frame_def, ld_joint_core_def, ld_joint_local_fields_def,
       dload_headroom_ok_def, ctx_has_dalloca_def] >>
  rpt strip_tac >> res_tac >> fs[] >>
  qpat_assum `s.vs_initial_fmp = _`
    (assume_tac o AP_TERM ``w2n : bytes32 -> num``) >> decide_tac
QED

Theorem drop_reachable_next_headroom:
  frame_reachable vs C' tstk TPG TG ttn target i t /\ active_inst target i t /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  step_inst fuel C' i t = OK t1 /\
  active_inst target next (t1 with vs_inst_idx := SUC t.vs_inst_idx) /\
  drop_boundary vs C C' lo D stk PG G tn func inst s
    (t1 with vs_inst_idx := SUC t.vs_inst_idx) n a U B HP H sites ts /\
  EVERY wf_function C.ctx_functions /\ mem_inv dload_headroom_ok C vs /\
  ctx_dload_count C' <= ctx_dload_count C /\ (ctx_has_dalloca C' ==> ctx_has_dalloca C) ==>
  frame_reachable vs C' tstk TPG (step_prov TPG TG i t1) (step_taint i t t1 ttn)
    target next (t1 with vs_inst_idx := SUC t.vs_inst_idx) /\
  dload_headroom_ok C' target next (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >> conj_tac
  >- metis_tac[frame_reachable_rules] >>
  `occ_frame_reachable vs C stk PG G tn func inst s n a U B HP H` by
    fs[drop_boundary_def] >>
  `raw_reachable vs C func inst s` by
    metis_tac[occ_frame_reachable_projection, frame_reachable_raw] >>
  `dload_headroom_ok C func inst s` by fs[mem_inv_raw_reachable] >>
  irule drop_headroom_at_boundary >> metis_tac[]
QED

Theorem drop_frontier_at_cut:
  drop_boundary vs C C' lo D stk PG G tn func inst s t n a U B HP H sites ts /\
  alloca_frontier_upto cut C vs ==>
  (gas_cut cut vs t <=> gas_cut cut vs s) /\
  (gas_cut cut vs t ==> t.vs_alloca_next < dimword (:256))
Proof
  strip_tac >>
  fs[drop_boundary_def, drop_frame_def, ld_joint_core_def] >>
  `s.vs_gas_readings = t.vs_gas_readings` by metis_tac[ld_shared_gas_readings] >>
  `frame_reachable vs C stk PG G tn func inst s` by
    metis_tac[occ_frame_reachable_projection] >>
  fs[alloca_frontier_upto_def, gas_cut_def] >>
  rpt strip_tac >> res_tac >> decide_tac
QED
