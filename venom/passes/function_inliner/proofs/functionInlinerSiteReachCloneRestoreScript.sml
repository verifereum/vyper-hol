Theory functionInlinerSiteReachCloneRestore
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteReachCalls
  functionInlinerSiteReachFrameFmp functionInlinerSiteReachReturnEnv
  functionInlinerSiteReachCloneAllocas functionInlinerSiteCall
  functionInlinerSiteRun functionInlinerSiteRel functionInlinerSiteGuard
  o1PassContract o1LowerDloadShared o1LowerDloadJointRestore ptrDiscipline
  reachableNonhalted unitTransformDefs pred_set
  functionInlinerSiteReachCallOrigin venomExecSemantics venomState finite_map sorting words list

Theorem inl_reach_clone_restore:
  inl_site_layout C C' id ist ist' site /\ o1_run_state_ok vs /\ fmp_free_ctx C /\
  inl_reach_aligned vs C C' lo D site s first w /\ w.rw_coframes = [g] /\
  s.rc_stack = cf::stk /\ w.rw_occ_stack = ofr::U /\
  ret.iret_adopt_fmp = NONE /\ ALL_DISTINCT cf.cf_inst.inst_outputs /\
  ~first.rc_state.vs_halted /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values (merge_callee_state cf.cf_state s.rc_state) = SOME sp /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values first.rc_state = SOME tp ==>
  let q = inl_reach_return_cursor s cf stk ti sp;
      g' = inl_reach_return_frame g cf.cf_inst.inst_outputs q.rc_state;
      post = jump_to site.site_return tp
  in
  inl_R lo D q.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site) [g'] post /\
  inl_site_frame_position site g' [] (w.rw_activation with <|ia_inst := ti; ia_state := post|>)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_reach_clone_allocas >> strip_tac >>
  `inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site) [w.rw_frame;g] first.rc_state /\
   guarded_frame_reachable vs C (cf::stk) s.rc_params s.rc_prov s.rc_taint s.rc_fn s.rc_inst s.rc_state /\
   inl_saved_frame g cf ofr /\ inl_site_frame_position site w.rw_frame [g] w.rw_activation /\
   w.rw_frame.if_state = s.rc_state` by
    (fs[inl_reach_aligned_def, inl_site_boundary_def, inl_reach_guarded_def] >> metis_tac[]) >>
  drule_all inl_reach_guarded_stack_fmp >> simp[SORTED_DEF] >> strip_tac >>
  drule guarded_frame_reachable_plain >> strip_tac >>
  drule inl_reach_return_env_invariant >> simp[] >> strip_tac >>
  `~g.if_state.vs_halted` by
    (fs[inl_saved_frame_def] >> metis_tac[inl_reach_guarded_saved_calls, APPEND,
      guarded_frame_reachable_plain, frame_reachable_not_halted, o1_run_state_ok_def,
      unitTransformDefsTheory.o1_initial_state_ok_def]) >>
  `w2n g.if_state.vs_fmp <= w2n first.rc_state.vs_fmp` by
    (fs[inl_saved_frame_def, inl_R_def, LET_THM] >> decide_tac) >>
  `g.if_var = I /\ g.if_alloca_id = I /\ g.if_fn = site.site_caller /\
   g.if_state.vs_current_bb = site.site_block.bb_label /\
   g.if_state.vs_inst_idx = site.site_index /\ w.rw_activation.ia_fn = site.site_target /\
   g.if_state = cf.cf_state` by fs[inl_site_frame_position_def, inl_saved_frame_def] >>
  `inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
    [inl_reach_return_frame g cf.cf_inst.inst_outputs sp] (jump_to site.site_return tp)` by
    (simp[inl_reach_return_frame_def] >> irule inl_return_restore >>
     fs[inl_reach_return_env_def, adopt_return_fmp_def] >>
     qexistsl_tac [`w.rw_frame`,`ret`,`first.rc_state`,`ret.iret_values`] >> simp[]) >>
  simp[LET_THM, inl_reach_return_cursor_def, inl_reach_return_frame_def] >>
  conj_tac >-
    (qpat_x_assum `inl_R _ _ _ _ _ _ [inl_reach_return_frame _ _ _] _` mp_tac >>
     simp[inl_R_def, inl_vars_agree_def, inl_frontier_def, inl_paid_allocas_def,
          inl_reach_return_frame_def, ld_shared_agree_def, lookup_var_def, jump_to_def] >>
     strip_tac >> gvs[]) >>
  drule_all inl_reach_return_effect_fields >>
  simp[inl_site_frame_position_def, inl_caller_pc_def, jump_to_def] >> strip_tac >> gvs[]
QED

Theorem inl_reach_clone_bind_geometry:
  bind_outputs outs vals (merge_callee_state caller callee) = SOME sp /\
  bind_outputs outs vals first = SOME tp /\ ALL_DISTINCT outs /\
  inl_available I caller first /\
  inl_dynamic_geometry fl dyn caller saved /\
  inl_dynamic_geometry fl dyn' callee first /\ dyn SUBMAP dyn' ==>
  post = jump_to label tp ==>
  inl_available I (sp with vs_inst_idx := k) post /\
  post.vs_params = first.vs_params /\ sp.vs_params = caller.vs_params /\
  inl_dynamic_geometry fl dyn (sp with vs_inst_idx := k) post
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >> strip_tac >>
  `merge_callee_state first first = first` by simp[merge_callee_state_def, venom_state_component_equality] >>
  `bind_outputs (MAP I outs) vals (merge_callee_state first first) = SOME tp` by simp[] >>
  `INJ (I : string -> string) UNIV UNIV` by simp[INJ_DEF] >>
  `inl_available I (next_inst sp) (next_inst tp)` by
    (irule inl_reach_return_available >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`outs`,`caller`,`first`,`callee`,`first`,`vals`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `sp.vs_fmp = caller.vs_fmp /\ sp.vs_params = caller.vs_params` by
    metis_tac[inl_reach_return_effect_fields] >>
  `tp.vs_params = first.vs_params /\ tp.vs_fmp = first.vs_fmp` by
    (qpat_assum `bind_outputs outs vals first = SOME tp` (mp_tac o MATCH_MP ld_bind_outputs_vars_only) >>
     disch_then (fn th => PURE_ONCE_REWRITE_TAC[th]) >> simp[]) >>
  conj_tac >-
    fs[inl_available_def, next_inst_def, jump_to_def, lookup_var_def] >>
  simp[jump_to_def, inl_dynamic_geometry_def] >>
  fs[inl_dynamic_geometry_def] >> metis_tac[FLOOKUP_SUBMAP]
QED
