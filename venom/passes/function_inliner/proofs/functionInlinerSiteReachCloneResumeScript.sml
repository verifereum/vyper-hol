Theory functionInlinerSiteReachCloneResume
Ancestors
  functionInlinerSiteFitAllocNext
  functionInlinerSiteReachCloneLedger functionInlinerSiteReachCloneRestore
  functionInlinerSiteReachCloneGhost functionInlinerSiteReplayCloneMaps
  functionInlinerSiteReplayAdvance functionInlinerSiteReachSync functionInlinerSiteReachCalls
  functionInlinerSiteRun functionInlinerSiteRel functionInlinerSiteGuard
  o1LowerDloadOccurrence o1PassContract ptrDiscipline venomState venomExecSemantics
  finite_map pred_set list

Theorem clone_return_snapshot_side[local]:
  inl_reach_clone_snapshot vs C C' lo D site s first w (p,z,v) /\
  inl_reach_aligned vs C C' lo D site s first w /\
  s.rc_stack = cf::stk /\ w.rw_occ_stack = ofr::U /\
  w.rw_coframes = [g] /\
  a = w.rw_activation with <|ia_inst := i; ia_state := post|> ==>
  g = v.rw_frame /\ inl_saved_frame g cf ofr /\ g.if_var = I /\
  inl_R lo D p.rc_taint v.rw_sites v.rw_dyn (inl_site_clone_ids site) [g] z.rc_state /\
  inl_reach_frame_ghost v.rw_sites v.rw_dyn g z.rc_prov z.rc_taint.t_var /\
  inl_reach_frame_ghost w.rw_sites w.rw_dyn g first.rc_prov first.rc_taint.t_var /\
  inl_reach_zero_offsets g first.rc_prov first.rc_state /\
  inl_reach_zero_param_offsets ofr.of_params cf.cf_params z.rc_params
    cf.cf_state.vs_params z.rc_state.vs_params /\
  w2n z.rc_state.vs_fmp <= w2n first.rc_state.vs_fmp /\
  inl_available I cf.cf_state first.rc_state /\
  inl_dynamic_geometry (dyn_floor C vs) v.rw_dyn cf.cf_state z.rc_state /\
  inl_dynamic_geometry (dyn_floor C vs) w.rw_dyn s.rc_state first.rc_state /\
  inl_param_values v.rw_sites v.rw_dyn (w2n z.rc_state.vs_fmp) ofr.of_params cf.cf_params cf.cf_state.vs_params z.rc_state.vs_params /\
  inl_reach_param_ghost v.rw_sites v.rw_dyn ofr.of_params cf.cf_params z.rc_params /\
  inl_saved_activations vs C' lo D site v.rw_sites v.rw_dyn a stk U v.rw_suspended /\
  inl_reach_saved v.rw_sites v.rw_dyn stk U v.rw_suspended z.rc_stack /\
  ofr = inl_reach_call_occ v /\ v.rw_owner = ofr.of_owner /\
  v.rw_occ_stack = U /\ v.rw_occ_params = ofr.of_params /\ v.rw_occ = ofr.of_prov /\
  first.rc_stack = z.rc_stack /\ first.rc_params = z.rc_params /\
  first.rc_state.vs_params = z.rc_state.vs_params /\
  v.rw_sites = DRESTRICT w.rw_sites {id | FST id <> w.rw_owner} /\
  v.rw_sites SUBMAP w.rw_sites /\ v.rw_dyn SUBMAP w.rw_dyn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  fs[inl_reach_clone_snapshot_def] >>
  `g = v.rw_frame /\ cf = inl_reach_call_frame p /\ stk = p.rc_stack /\
   ofr = inl_reach_call_occ v /\ U = v.rw_occ_stack /\ v.rw_sites SUBMAP w.rw_sites` by
    metis_tac[CONS_11, DRESTRICT_SUBMAP] >>
  gvs[inl_reach_aligned_def, inl_site_boundary_def, inl_site_frame_position_def,
      inl_saved_frame_def, inl_reach_call_frame_def, inl_reach_call_occ_def,
      SUBMAP_REFL] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  irule inl_fit_saved_advance >> simp[SUBMAP_REFL] >>
  qexistsl_tac [`v.rw_activation`, `v.rw_dyn`, `DRESTRICT w.rw_sites {id | FST id <> w.rw_owner}`] >>
  simp[SUBMAP_REFL]
QED

Theorem inl_reach_clone_resume:
  inl_site_layout C C' id ist ist' site /\ o1_run_state_ok vs /\ fmp_free_ctx C /\
  inl_reach_aligned vs C C' lo D site s first w /\
  inl_reach_clone_snapshot vs C C' lo D site s first w (p,z,v) /\
  s.rc_stack = cf::stk /\ w.rw_occ_stack = ofr::U /\ w.rw_coframes = [g] /\
  ALL_DISTINCT cf.cf_inst.inst_outputs /\ ~first.rc_state.vs_halted /\ ret.iret_adopt_fmp = NONE /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values (merge_callee_state cf.cf_state s.rc_state) = SOME sp /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values first.rc_state = SOME tp /\
  post = jump_to site.site_return tp /\ active_inst first.rc_fn i post /\
  tG = DRESTRICT first.rc_prov (COMPL (set cf.cf_inst.inst_outputs)) /\
  (!v. op_taint tt (Var v) = if MEM v cf.cf_inst.inst_outputs then {} else op_taint first.rc_taint (Var v)) /\
  tt.t_mem = first.rc_taint.t_mem /\ tt.t_stor = first.rc_taint.t_stor /\
  tt.t_trans = first.rc_taint.t_trans /\ tt.t_imm = first.rc_taint.t_imm ==>
  (inl_reach_active (inl_reach_return_cursor s cf stk i sp) /\ inl_reach_guarded vs C (inl_reach_return_cursor s cf stk i sp) /\ inl_at_activation vs C' (w.rw_activation with <|ia_inst := i; ia_state := post|>) /\
   inliner_checked_reachable vs C stk (inl_reach_return_cursor s cf stk i sp).rc_params
     (inl_reach_return_cursor s cf stk i sp).rc_prov
     (inl_reach_return_cursor s cf stk i sp).rc_taint
     (inl_reach_return_cursor s cf stk i sp).rc_fn i
     (inl_reach_return_cursor s cf stk i sp).rc_state /\
   occ_frame_reachable vs C stk (inl_reach_return_cursor s cf stk i sp).rc_params (inl_reach_return_cursor s cf stk i sp).rc_prov (inl_reach_return_cursor s cf stk i sp).rc_taint (inl_reach_return_cursor s cf stk i sp).rc_fn (inl_reach_return_cursor s cf stk i sp).rc_inst (inl_reach_return_cursor s cf stk i sp).rc_state
     w.rw_next ofr.of_owner U (DRESTRICT w.rw_births {id | FST id <> w.rw_owner}) ofr.of_params (DRESTRICT ofr.of_prov (COMPL (set cf.cf_inst.inst_outputs))) /\
   occurrence_annotation_ok (dyn_floor C vs) w.rw_next ofr.of_owner U (DRESTRICT w.rw_births {id | FST id <> w.rw_owner}) ofr.of_params (DRESTRICT ofr.of_prov (COMPL (set cf.cf_inst.inst_outputs)))
     stk (inl_reach_return_cursor s cf stk i sp).rc_params (inl_reach_return_cursor s cf stk i sp).rc_prov (inl_reach_return_cursor s cf stk i sp).rc_state) ==>
  inl_reach_aligned vs C C' lo D site (inl_reach_return_cursor s cf stk i sp) (first with <|rc_state := post; rc_inst := i; rc_prov := tG; rc_taint := tt|>) (inl_reach_clone_resumed w v cf.cf_inst.inst_outputs (inl_reach_return_cursor s cf stk i sp) (w.rw_activation with <|ia_inst := i; ia_state := post|>))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >> simp[LET_THM] >>
  qabbrev_tac `q = inl_reach_return_cursor s cf stk i sp` >>
  qabbrev_tac `a = w.rw_activation with <|ia_inst := i; ia_state := post|>` >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `a = w.rw_activation with <|ia_inst := i; ia_state := post|>` by simp[Abbr `a`] >>
  drule_all clone_return_snapshot_side >> strip_tac >>
  drule_all inl_reach_clone_restore >> simp[LET_THM] >>
  disch_then (qspec_then `i` strip_assume_tac) >>
  `q.rc_state = sp with vs_inst_idx := SUC cf.cf_state.vs_inst_idx` by
    simp[Abbr `q`, inl_reach_return_cursor_def, LET_THM] >>
  `g.if_state = cf.cf_state` by fs[inl_saved_frame_def] >>
  qabbrev_tac `gf = inl_reach_return_frame g cf.cf_inst.inst_outputs q.rc_state` >>
  `inl_R lo D q.rc_taint v.rw_sites v.rw_dyn (inl_site_clone_ids site) [gf] post` by
    (irule inl_replay_clone_restore_maps >> simp[Abbr `gf`, inl_reach_return_frame_def] >>
     conj_tac >-
       (qexistsl_tac [`p.rc_taint`, `g`, `SUC cf.cf_state.vs_inst_idx`, `cf.cf_inst.inst_outputs`,
          `sp`, `ret`, `s.rc_state`, `z.rc_state`] >> (simp [adopt_return_fmp_def] >> metis_tac [])) >>
     qexistsl_tac [`w.rw_dyn`, `w.rw_sites`] >>
     fs[Abbr `q`, inl_reach_return_cursor_def, inl_reach_return_frame_def, LET_THM]) >>
  drule_all inl_reach_clone_bind_geometry >> simp[] >>
  disch_then (qspec_then `SUC cf.cf_state.vs_inst_idx` strip_assume_tac) >>
  `bind_outputs cf.cf_inst.inst_outputs ret.iret_values
     (merge_callee_state g.if_state s.rc_state) = SOME sp` by simp[] >>
  `inl_reach_frame_ghost v.rw_sites v.rw_dyn gf tG tt.t_var` by
    (drule_all inl_reach_clone_return_ghost >> simp[Abbr `gf`]) >>
  drule_all inl_reach_return_maps >> simp[LET_THM] >>
  disch_then (qspecl_then [`tt.t_var`, `q.rc_taint.t_var`] strip_assume_tac) >>
  qpat_x_assum `g = v.rw_frame` SUBST_ALL_TAC >>
  `v.rw_coframes = []` by fs[inl_reach_clone_snapshot_def] >>
  `inl_reach_return_frame v.rw_frame cf.cf_inst.inst_outputs q.rc_state = gf` by simp[Abbr `gf`] >>
  qpat_x_assum `inl_saved_frame v.rw_frame cf ofr` (strip_assume_tac o REWRITE_RULE[inl_saved_frame_def]) >>
  `q.rc_stack = stk /\ q.rc_fn = cf.cf_fn /\ q.rc_inst = i /\ q.rc_params = cf.cf_params /\
   q.rc_prov = DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)) /\
   q.rc_taint = s.rc_taint with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs))` by
    simp[Abbr `q`, inl_reach_return_cursor_def, LET_THM] >>
  `gf.if_fn = q.rc_fn /\ gf.if_state = q.rc_state /\ gf.if_owner = ofr.of_owner /\
   gf.if_occ = DRESTRICT ofr.of_prov (COMPL (set cf.cf_inst.inst_outputs)) /\
   gf.if_prov = q.rc_prov /\ gf.if_tvar = q.rc_taint.t_var /\ gf.if_var = I` by
    simp[Abbr `gf`, inl_reach_return_frame_def, LET_THM] >>
  qpat_x_assum `inl_reach_aligned vs C C' lo D site s first w`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def]) >>
  `inl_reach_shared_taint q.rc_taint tt` by
    (qpat_x_assum `inl_reach_shared_taint s.rc_taint first.rc_taint` mp_tac >>
     simp[inl_reach_shared_taint_def]) >>
  `inl_reach_mem_taint lo v.rw_sites v.rw_dyn q.rc_taint tt` by
    (qpat_x_assum `inl_reach_mem_taint lo _ v.rw_dyn _ _`
       (mp_tac o REWRITE_RULE[inl_reach_mem_taint_def]) >>
     simp[inl_reach_mem_taint_def] >> metis_tac[]) >>
  `inl_reach_zero_offsets gf tG post` by
    (simp[Abbr `gf`] >> irule inl_reach_return_zero_offsets >> conj_tac
     >- (qexistsl_tac [`sp`,`s.rc_state`,`ret.iret_values`] >> simp[]) >>
     qexistsl_tac [`first.rc_state`,`first.rc_state`,`tp`,`ret.iret_values`] >>
     fs[jump_to_def]) >>
  `w2n z.rc_state.vs_fmp <= w2n post.vs_fmp` by
    (simp[jump_to_def] >>
     qpat_assum `bind_outputs _ _ first.rc_state = SOME tp`
       (fn th => PURE_ONCE_REWRITE_TAC
         [MATCH_MP o1LowerDloadJointRestoreTheory.ld_bind_outputs_vars_only th]) >>
     simp[]) >>
  `inl_param_values v.rw_sites v.rw_dyn (w2n post.vs_fmp)
     ofr.of_params cf.cf_params q.rc_state.vs_params post.vs_params` by
    (irule inl_param_values_extend_maps >>
     qexistsl_tac [`w2n z.rc_state.vs_fmp`,`v.rw_dyn`,`v.rw_sites`] >>
     simp_tac (srw_ss()) [SUBMAP_REFL] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     `q.rc_state.vs_params = cf.cf_state.vs_params /\ post.vs_params = z.rc_state.vs_params` by
       (qpat_assum `q.rc_state = _` (fn th => PURE_ONCE_REWRITE_TAC[th]) >> simp[]) >>
     fs[]) >>
  qpat_x_assum `post = jump_to _ _` SUBST_ALL_TAC >>
  qpat_x_assum `tG = DRESTRICT _ _` SUBST_ALL_TAC >>
  qpat_x_assum `v.rw_sites = DRESTRICT _ _`
    (fn th => rule_assum_tac (ONCE_REWRITE_RULE[th]) >> assume_tac th) >>
  `inl_site_frame_position site gf [] a` by
    (qpat_x_assum `inl_site_frame_position site _ [] _` mp_tac >>
     simp[Abbr `a`, Abbr `gf`, Abbr `q`]) >>
  simp_tac (srw_ss()) [inl_reach_aligned_def, inl_site_boundary_def,
    inl_reach_clone_resumed_def] >>
  fs[inl_reach_active_def, Abbr `a`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  fs[] >>
  qpat_assum `q.rc_state = sp with vs_inst_idx := _`
    (fn state_th => qpat_assum `ofr = inl_reach_call_occ v`
      (fn occ_th => rule_assum_tac (SIMP_RULE (srw_ss()) [state_th,occ_th]))) >>
  fs[] >> metis_tac[]
QED
