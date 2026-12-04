Theory functionInlinerSiteReplayAdvanceOrdinary
Ancestors
  functionInlinerSiteRun functionInlinerSiteRel functionInlinerSiteStep functionInlinerSiteInv functionInlinerContract
  functionInlinerSiteReplayAdvanceCode functionInlinerSiteReplayAdvanceEffects functionInlinerSiteReplayAdvanceParams
  functionInlinerSiteReplayAdvanceDispatch functionInlinerSiteReplayAdvanceObserve
  contextCodegenRel o1PassContract o1LowerDloadOccurrence o1LowerDloadStackFrontier ptrDiscipline lowerDloadSourceInterface
  frameRawProjection lowerDloadPtrRawReachable unitShapeDefs unitMemInv unitTransformDefs allocaFrontierBound
  venomExecSemantics venomInst venomWf venomState finite_map list arithmetic

Theorem inl_advance_uncut_access[local]:
  ptr_discipline lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
  frame_reachable vs C stk PG G tn fn i s /\ active_inst fn i s /\ ALL_DISTINCT (fn_labels fn) /\
  ~is_terminator i.inst_opcode /\
  ~(?bb sz. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
            revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx+sz) /\ rfp_cut_safe_at fn s) ==>
  access_ok lo G (fn with fn_blocks := []) i s /\ taint_ok fn tn i s
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `access_ok lo G fn i s /\ taint_ok fn tn i s` by
    (qpat_x_assum `ptr_discipline lo C vs` mp_tac >> simp[ptr_discipline_def] >> metis_tac[]) >>
  simp[] >> Cases_on `rfp_cut_safe_at fn s`
  >- (drule_all active_inst_block_lookup >> strip_tac >>
      `!j. ~revert_forward_pair bb s.vs_inst_idx j` by
        (rpt strip_tac >>
         `s.vs_inst_idx <= j` by (fs[revert_forward_pair_def] >> decide_tac) >>
         `s.vs_inst_idx + (j - s.vs_inst_idx) = j` by decide_tac >> metis_tac[]) >>
      `!j. ~revert_forward_pair bb j s.vs_inst_idx` by
        (rpt strip_tac >> fs[revert_forward_pair_def] >> gvs[is_terminator_def]) >>
      `~in_revert_forward fn s` by simp[in_revert_forward_def, revert_forward_at_def] >>
      qpat_x_assum `access_ok lo G fn i s` mp_tac >> simp[access_ok_def] >> metis_tac[]) >>
  qpat_x_assum `inliner_uncut_rfp_checked lo C vs` mp_tac >>
  simp[inliner_uncut_rfp_checked_def] >> metis_tac[]
QED

Theorem inl_advance_source_ready[local]:
  inliner_site_inv D C vs ist /\ o1_run_state_ok vs /\ ptr_discipline lo C vs /\
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\ active_inst fn i s ==>
  frame_reachable vs C stk PG G tn fn i s /\ wf_function fn /\ inst_shape_ok i /\ opaque_use_ok fn /\
  ~(MEM i.inst_opcode [MEMTOP;DRET;SETFMP;OFFSET]) /\ pre_fmp_opcode i.inst_opcode /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\ lo <= dimword (:256) /\ taint_within D C vs
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_shape_ok C /\ mem_inv raw_mem_ok C vs /\ fmp_free_ctx C /\ taint_within D C vs` by
    fs[inliner_site_inv_def] >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all inl_advance_source_code >> strip_tac >>
  `MEM fn C.ctx_functions /\ MEM i (fn_insts fn)` by
    metis_tac[occ_frame_reachable_annotation, active_inst_mem_fn_insts] >>
  `vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    (drule occ_frame_reachable_annotation >> disch_then (qspec_then `lo` mp_tac) >>
     simp[occurrence_annotation_ok_def]) >>
  `~MEM i.inst_opcode [MEMTOP;DRET;GETFMP;SETFMP;RETFMP;FMP_PARAM]` by
    (drule_all ld_ctx_ptr_excluded_opcodes >> simp[]) >>
  `i.inst_opcode <> OFFSET` by fs[inst_shape_ok_def] >>
  `pre_fmp_opcode i.inst_opcode` by
    (qpat_x_assum `fmp_free_ctx C` mp_tac >>
     simp[fmp_free_ctx_def, pre_fmp_ops_def, EVERY_MEM] >> metis_tac[]) >>
  `(?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\ lo <= vs.vs_alloca_next` by
    (fs[ptr_discipline_def] >> qexists `P` >> fs[EVERY_MEM]) >>
  `s.vs_alloca_next < dimword (:256)` by
    (`EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def] >>
     `raw_reachable vs C fn i s` by metis_tac[frameRawProjectionTheory.frame_reachable_raw] >>
     fs[mem_inv_raw_reachable, raw_mem_ok_def] >> metis_tac[]) >>
  `vs.vs_alloca_next <= s.vs_alloca_next` by metis_tac[ld_frame_reachable_current_initial_frontier] >>
  `lo <= dimword (:256)` by decide_tac >>
  fs[] >> metis_tac[]
QED

Theorem inl_advance_ordinary_certificate:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f rest a ss sites dyn /\
  active_inst fn i s /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DALLOCA /\ step_inst_base i s = OK sp /\
  ~(?bb sz. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
            revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx+sz) /\ rfp_cut_safe_at fn s) ==>
  ~MEM i.inst_opcode [PHI;ALLOCA;DALLOCA;SETFMP;DRET] /\
  ~MEM a.ia_inst.inst_opcode [PHI;ALLOCA;DALLOCA;SETFMP;DRET;INVOKE] /\
  ~is_terminator a.ia_inst.inst_opcode /\ inst_wf a.ia_inst /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f rest HP PG i
    (OK sp) (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `is_param_opcode i.inst_opcode`
  >- (drule_all inl_advance_param_certificate >> simp[]) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  drule_all inl_advance_source_ready >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all inl_advance_uncut_access >> strip_tac >>
  `i.inst_opcode <> PHI` by (strip_tac >> fs[step_inst_base_opcode_eqs]) >>
  `~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP] /\ i.inst_opcode <> DRET` by
    (simp[] >> metis_tac[is_terminator_def]) >>
  drule_all inl_advance_value_code >> strip_tac >>
  `~MEM i.inst_opcode [INVOKE;PHI;ALLOCA;DALLOCA;MEMTOP;OFFSET]` by fs[] >>
  `inl_available f.if_var f.if_state a.ia_state /\ active_inst f.if_fn i f.if_state /\
   opaque_use_ok f.if_fn /\ step_inst_base i f.if_state = OK sp /\
   occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state n owner U B HP f.if_occ /\
   occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
   access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
   taint_ok f.if_fn tn i f.if_state /\ inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state a.ia_state` by fs[] >>
  `inl_effect_request_scope D tn f.if_state (OK sp)` by metis_tac[inl_advance_request_scope] >>
  `?P. EVERY (fn_ptr_ok P) C.ctx_functions` suffices_by
    (disch_then assume_tac >> drule_all inl_advance_value_effect >> fs[inl_effect_outputs_def]) >>
  metis_tac[]
QED
