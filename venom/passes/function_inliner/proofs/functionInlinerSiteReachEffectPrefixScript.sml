Theory functionInlinerSiteReachEffectPrefix
Ancestors
  functionInlinerSiteReachPrefix functionInlinerSiteReachScalar
  functionInlinerSiteReachEffects functionInlinerSiteReachEffectInputs
  functionInlinerSiteReachOperands functionInlinerSiteReachSync
  functionInlinerSiteGuard functionInlinerContract functionInlinerSiteRun
  o1PassContract venomWf venomInst list contextCodegenRel functionInlinerSiteStep

Theorem inl_reach_prefix_effect:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\ ALL_DISTINCT (fn_labels t.rc_fn) /\
  inl_reach_live_clone_ledger vs C C' lo D site s t w L A snap /\
  MEM t.rc_inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  step_inst fuel C' t.rc_inst t.rc_state = OK raw /\
  active_inst t.rc_fn ti (raw with vs_inst_idx := SUC t.rc_state.vs_inst_idx) ==>
  inl_reach_prefix vs C C' lo D site (inl_reach_scalar_advance t ti raw)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_reach_aligned_effect_inputs >> strip_tac >>
  `inliner_shape_ok C /\ inliner_guarded_taint D C vs` by fs[inliner_guarded_site_inv_def] >>
  `s.rc_inst.inst_opcode <> PHI` by fs[MEM] >>
  `frame_reachable vs C s.rc_stack s.rc_params s.rc_prov s.rc_taint s.rc_fn s.rc_inst s.rc_state` by
    fs[inl_reach_aligned_def,inl_reach_guarded_def,guarded_frame_reachable_plain] >>
  drule_all inl_reach_nonphi_source >> strip_tac >>
  `inst_wf t.rc_inst` by
    (drule_all inl_reach_aligned_operands >> simp[LET_THM] >> strip_tac >>
     `t.rc_inst.inst_operands = MAP (\op. case op of Var v => Var (w.rw_frame.if_var v) | _ => op)
       s.rc_inst.inst_operands` by fs[MEM] >>
     `t.rc_inst.inst_outputs = MAP w.rw_frame.if_var s.rc_inst.inst_outputs` by
       fs[inl_effect_outputs_def] >>
     qpat_x_assum `MEM t.rc_inst.inst_opcode _` mp_tac >>
     simp[MEM] >> strip_tac >> fs[inst_wf_def]) >>
  drule_all inl_reach_next_effect_post >> strip_tac >>
  drule_all inl_reach_prefix_pack_ordinary >>
  simp[inl_reach_scalar_advance_def, inl_reach_cursor_component_equality]
QED
