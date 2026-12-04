Theory functionInlinerSiteReachFetchPrefix
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteRun functionInlinerSiteReachPrefixSource
  functionInlinerSiteGuard functionInlinerSiteLayout functionInlinerDefs fmpStageBlockSimCode venomWf venomInst arithmetic

Theorem inl_reach_prefix_fetch_caller:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes = [] /\
  s.rc_fn = site.site_caller /\ s.rc_inst.inst_opcode <> PHI ==>
  if s.rc_state.vs_current_bb = site.site_block.bb_label /\ s.rc_state.vs_inst_idx = site.site_index then
    t.rc_inst.inst_opcode = JMP /\ t.rc_inst.inst_operands = [Label (STRCAT site.site_prefix lbl)]
  else t.rc_inst = s.rc_inst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `t.rc_fn = site.site_target /\
   inl_caller_pc site.site_block.bb_label site.site_index site.site_return s.rc_state t.rc_state /\
   active_inst site.site_caller s.rc_inst s.rc_state /\ active_inst site.site_target t.rc_inst t.rc_state` by
    gvs[inl_reach_aligned_def,inl_site_boundary_def,inl_site_frame_position_def,inl_reach_active_def] >>
  `?j. active_inst site.site_target j t.rc_state /\
    (if s.rc_state.vs_current_bb = site.site_block.bb_label /\ s.rc_state.vs_inst_idx = site.site_index then
       j.inst_opcode = JMP /\ j.inst_operands = [Label (STRCAT site.site_prefix lbl)]
     else j = s.rc_inst)` by
    (irule inl_site_caller_active >>
     fs[inl_site_layout_def,LET_THM,wf_function_def] >> metis_tac[DECIDE ``SUC n < m ==> n < m``]) >>
  `ALL_DISTINCT (fn_labels site.site_target)` by fs[inl_site_layout_def,LET_THM,wf_function_def] >>
  `j = t.rc_inst` by metis_tac[active_inst_unique] >> fs[]
QED

Theorem inl_reach_prefix_fetch_other:
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes = [] /\
  s.rc_fn <> site.site_caller /\ wf_function s.rc_fn ==>
  t.rc_inst = s.rc_inst
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels s.rc_fn)` by fs[wf_function_def] >>
  `t.rc_fn = s.rc_fn /\ t.rc_state.vs_current_bb = s.rc_state.vs_current_bb /\
   t.rc_state.vs_inst_idx = s.rc_state.vs_inst_idx /\
   active_inst s.rc_fn s.rc_inst s.rc_state /\ active_inst t.rc_fn t.rc_inst t.rc_state` by
    gvs[inl_reach_aligned_def,inl_site_boundary_def,inl_site_frame_position_def,inl_reach_active_def] >>
  fs[] >>
  metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup, optionTheory.SOME_11]
QED

Theorem inl_reach_prefix_fetch_clone_opcode:
  inl_site_layout C C' id ist ist' site /\ wf_function s.rc_fn /\
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes <> [] /\
  ~is_param_opcode s.rc_inst.inst_opcode /\ s.rc_inst.inst_opcode <> RET /\
  s.rc_inst.inst_opcode <> RETFMP ==>
  t.rc_inst.inst_opcode = s.rc_inst.inst_opcode
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `s.rc_fn = site.site_callee /\ t.rc_fn = site.site_target /\
   t.rc_state.vs_current_bb = STRCAT site.site_prefix s.rc_state.vs_current_bb /\
   t.rc_state.vs_inst_idx = s.rc_state.vs_inst_idx /\
   active_inst s.rc_fn s.rc_inst s.rc_state /\ active_inst t.rc_fn t.rc_inst t.rc_state` by
    (Cases_on `w.rw_coframes` >>
     gvs[inl_reach_aligned_def,inl_site_boundary_def,inl_site_frame_position_def,inl_reach_active_def,inl_clone_pc_def]) >>
  `ALL_DISTINCT (fn_labels s.rc_fn) /\ ALL_DISTINCT (fn_labels t.rc_fn)` by
    fs[inl_site_layout_def,LET_THM,wf_function_def] >>
  `?bb. lookup_block s.rc_state.vs_current_bb site.site_callee.fn_blocks = SOME bb /\
        get_instruction bb s.rc_state.vs_inst_idx = SOME s.rc_inst` by
    metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup] >>
  pop_assum strip_assume_tac >>
  drule_all inl_site_layout_clone_inst >> strip_tac >>
  `?bb. lookup_block t.rc_state.vs_current_bb t.rc_fn.fn_blocks = SOME bb /\
        get_instruction bb t.rc_state.vs_inst_idx = SOME t.rc_inst` by
    metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup] >>
  `j = t.rc_inst` by metis_tac[optionTheory.SOME_11] >>
  fs[inline_inst_fields_def,clone_instruction_def]
QED
