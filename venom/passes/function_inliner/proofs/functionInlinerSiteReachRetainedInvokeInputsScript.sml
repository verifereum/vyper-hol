Theory functionInlinerSiteReachRetainedInvokeInputs
Ancestors
  functionInlinerSiteReachOperands functionInlinerSiteReachSync
  functionInlinerSiteRun functionInlinerSiteGuard functionInlinerSiteFitDynamic
  functionInlinerSiteFitVarSupport functionInlinerContract functionInlinerDefs
  functionInlinerSiteLayout o1PassContract unitTransformDefs unitShapeDefs
  o1LowerDloadOccurrence frameRawProjection contextRawReachable ctxLookupAgreeHelpers
  allocaFrontierBound lowerDloadPtrRawReachable venomWf venomInst venomExecProofs
  finite_map pred_set list option string

Theorem retained_invoke_caller_fetch[local]:
  inl_site_layout C C' id ist ist' site /\
  fn_entry_label site.site_callee = SOME lbl /\
  active_inst site.site_caller i s /\ i.inst_opcode = INVOKE /\
  inl_caller_pc site.site_block.bb_label site.site_index site.site_return s t /\
  active_inst site.site_target j t /\ j.inst_opcode = INVOKE ==>
  ~(s.vs_current_bb = site.site_block.bb_label /\ s.vs_inst_idx = site.site_index) /\
  j = i
Proof
  strip_tac >>
  `?k. active_inst site.site_target k t /\
     (if s.vs_current_bb = site.site_block.bb_label /\ s.vs_inst_idx = site.site_index
      then k.inst_opcode = JMP /\ k.inst_operands = [Label (STRCAT site.site_prefix lbl)]
      else k = i)` by
    (irule inl_site_caller_active >>
     fs[inl_site_layout_def, LET_THM, wf_function_def] >>
     metis_tac[DECIDE ``SUC n < m ==> n < m``]) >>
  `ALL_DISTINCT (fn_labels site.site_target)` by
    fs[inl_site_layout_def, LET_THM, wf_function_def] >>
  `k = j` by metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
  Cases_on `s.vs_current_bb = site.site_block.bb_label /\ s.vs_inst_idx = site.site_index` >>
  gvs[]
QED

Theorem retained_invoke_clone_outputs[local]:
  inl_site_layout C C' id ist ist' site /\
  active_inst site.site_callee i s /\ i.inst_opcode = INVOKE /\
  inl_clone_pc site.site_prefix s t /\ active_inst site.site_target j t ==>
  j.inst_outputs = MAP (STRCAT site.site_prefix) i.inst_outputs
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels site.site_callee) /\
   ALL_DISTINCT (fn_labels site.site_target)` by
    fs[inl_site_layout_def, LET_THM, wf_function_def] >>
  `?bb. lookup_block s.vs_current_bb site.site_callee.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME i` by
    metis_tac[active_inst_block_lookup] >>
  `~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP` by
    simp[is_param_opcode_def] >>
  drule_all inl_site_layout_clone_inst >> strip_tac >>
  `?tb. lookup_block t.vs_current_bb site.site_target.fn_blocks = SOME tb /\
        get_instruction tb t.vs_inst_idx = SOME j` by
    metis_tac[active_inst_block_lookup] >>
  gvs[inl_clone_pc_def, inline_inst_fields_def, clone_instruction_def] >>
  irule MAP_CONG >> simp[]
QED

Theorem retained_invoke_position_outputs[local]:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  active_inst f.if_fn i f.if_state /\ i.inst_opcode = INVOKE /\
  active_inst a.ia_fn j a.ia_state /\ j.inst_opcode = INVOKE ==>
  (f.if_fn = site.site_caller /\ fs = [] ==>
     ~(f.if_state.vs_current_bb = site.site_block.bb_label /\
       f.if_state.vs_inst_idx = site.site_index)) /\
  j.inst_outputs = MAP f.if_var i.inst_outputs
Proof
  strip_tac >> Cases_on `fs`
  >- (fs[inl_site_frame_position_def] >> Cases_on `f.if_fn = site.site_caller` >> fs[]
      >- (`fn_entry_label site.site_callee = SOME site.site_callee.fn_name` by
            (fs[inl_site_layout_def, LET_THM, inliner_shape_ok_def, o1_ctx_shape_def,
                o1_fn_shape_def, fn_shape_ok_def, EVERY_MEM] >> metis_tac[]) >>
          gvs[] >> drule_all retained_invoke_caller_fetch >> simp[]) >>
      `ALL_DISTINCT (fn_labels f.if_fn)` by fs[wf_function_def] >>
      `i = j` by metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
      simp[]) >>
  fs[inl_site_frame_position_def] >> metis_tac[retained_invoke_clone_outputs]
QED

Theorem inl_reach_retained_invoke_ledger_inputs:
  inl_site_layout C C' id ist ist' site /\
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\
  inl_reach_aligned vs C C' lo D site s t w /\
  t.rc_inst.inst_opcode = INVOKE ==>
  s.rc_inst.inst_opcode = INVOKE /\ wf_function s.rc_fn /\
  MEM s.rc_fn (reachable_ctx C).ctx_functions /\
  (w.rw_frame.if_fn = site.site_caller /\ w.rw_coframes = [] ==>
    ~(w.rw_frame.if_state.vs_current_bb = site.site_block.bb_label /\
      w.rw_frame.if_state.vs_inst_idx = site.site_index)) /\
  t.rc_inst.inst_outputs = MAP w.rw_frame.if_var s.rc_inst.inst_outputs /\
  ALL_DISTINCT s.rc_inst.inst_outputs /\ INJ w.rw_frame.if_var UNIV UNIV /\
  (!g x k. MEM g w.rw_coframes /\ MEM x s.rc_inst.inst_outputs /\
           k IN FDOM g.if_state.vs_vars ==> g.if_var k <> w.rw_frame.if_var x)
Proof
  strip_tac >>
  `inliner_shape_ok C /\ inliner_site_fresh C ist /\
   (?name fn lbl. C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
                  fn_entry_label fn = SOME lbl)` by fs[inliner_guarded_site_inv_def] >>
  `s.rc_inst.inst_opcode = INVOKE` by
    (drule_all inl_reach_aligned_operands >> simp[LET_THM] >> metis_tac[]) >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  `ctx_wf C` by
    (fs[inliner_shape_ok_def, LET_THM, ctx_wf_def, ctx_distinct_fn_names_def,
        ctx_has_entry_def, ctx_fn_names_def, MEM_MAP] >>
     metis_tac[lookup_function_MEM, lookup_function_selected_name]) >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  qpat_x_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_reach_aligned_def, inl_reach_active_def]) >>
  drule_all inl_fit_distinct_local_names >> strip_tac >>
  qhdtm_x_assum `inl_site_boundary`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  drule_all functionInlinerSiteShapeTheory.raw_prefix_in_reachable_ctx >> strip_tac >>
  `wf_function s.rc_fn /\ MEM s.rc_inst (fn_insts s.rc_fn)` by
    metis_tac[EVERY_MEM, raw_reachable_members] >>
  `ALL_DISTINCT s.rc_inst.inst_outputs` by
    (fs[inliner_shape_ok_def, LET_THM, EVERY_MEM] >> metis_tac[]) >>
  `wf_function w.rw_frame.if_fn /\
   active_inst w.rw_frame.if_fn s.rc_inst w.rw_frame.if_state /\
   active_inst w.rw_activation.ia_fn t.rc_inst w.rw_activation.ia_state` by simp[] >>
  drule_all retained_invoke_position_outputs >> strip_tac >>
  qpat_x_assum `w.rw_frame.if_fn = _ /\ _ ==> _` mp_tac >> simp[] >>
  disch_tac >> simp[] >> rpt gen_tac >> strip_tac >>
  qpat_assum `!g u v. MEM g w.rw_coframes /\ _ ==> _` irule >> simp[]
QED
