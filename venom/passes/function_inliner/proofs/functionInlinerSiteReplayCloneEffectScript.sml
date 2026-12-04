Theory functionInlinerSiteReplayCloneEffect
Ancestors
  functionInlinerSiteReplayCloneCode functionInlinerSiteReplayCloneResources
  functionInlinerSiteReplayCloneMaps functionInlinerSiteReplayReturnBind
  functionInlinerSiteReplayReturnOperands functionInlinerSiteReplayReturnSource
  functionInlinerSiteReplayResumeMaps functionInlinerSiteReplayReturnFrames
  functionInlinerSiteRun functionInlinerSiteCall functionInlinerSiteRel functionInlinerSiteInv
  lowerDloadPtrRawReachable reachableNonhalted contextCodegenRel o1LowerDloadOccurrence
  o1LowerDloadJointRestore o1LowerDloadShared functionInlinerContract venomExecSemantics venomExecProofs venomState venomWf
  functionInlinerDefs words finite_map list pred_set combin

Triviality inl_replay_clone_execute:
  inl_site_layout C C' id ist ist' site /\ inliner_site_fresh C ist /\
  inl_site_frame_position site f [f0] a /\ f0.if_state = cf.cf_state /\
  active_inst site.site_caller cf.cf_inst cf.cf_state /\
  active_inst site.site_caller next (p with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) /\
  p.vs_current_bb = cf.cf_state.vs_current_bb /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) [f;f0] a.ia_state /\
  inl_at_activation vs C' a /\ ~a.ia_state.vs_halted /\
  active_inst site.site_callee ri f.if_state /\ ri.inst_opcode = RET /\
  ri.inst_operands = ops ++ [pc] /\ EVERY (\op. ~is_label_op op) ops /\
  (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v /\
     FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = NONE /\
     op_taint (entry_taint with t_var := f.if_tvar) (Var v) = {}) /\
  step_inst_base ri f.if_state = IntRet ret f.if_state /\ ALL_DISTINCT cf.cf_inst.inst_outputs /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f0.if_state f.if_state)) = SOME p ==>
  ?u. bind_outputs cf.cf_inst.inst_outputs ret.iret_values a.ia_state = SOME u /\
      inl_at_activation vs C' (a with <| ia_inst := next; ia_state := jump_to site.site_return u |>)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_frame_position _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_frame_position_def]) >>
  qpat_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
  `ALL_DISTINCT (fn_labels site.site_caller)` by fs[wf_function_def] >>
  `get_instruction site.site_block site.site_index = SOME cf.cf_inst /\
   get_instruction site.site_block (SUC site.site_index) = SOME next` by
    (rpt conj_tac >>
     qpat_assum `active_inst _ _ _` (K ALL_TAC) >>
     imp_res_tac active_inst_block_lookup >> gvs[]) >>
  drule_all inl_replay_clone_ret_fetch >> strip_tac >>
  `(!v. MEM v cf.cf_inst.inst_outputs ==>
    ~MEM (Var v) (MAP (clone_operand site.site_prefix (fn_labels site.site_callee)) ops))` by
    (gen_tac >> disch_tac >> irule inl_replay_clone_output_disjoint >>
     conj_tac >- (qexistsl_tac [`cf.cf_inst`, `cf.cf_state`] >> asm_rewrite_tac[]) >>
     qexistsl_tac [`C`, `C'`, `id`, `ist`, `ist'`] >> asm_rewrite_tac[]) >>
  `?u. bind_outputs cf.cf_inst.inst_outputs ret.iret_values a.ia_state = SOME u /\
       exec_block 0 C' tb a.ia_state = OK (jump_to site.site_return u)` by
    (qpat_x_assum `inl_site_layout _ _ _ _ _ _` kall_tac >>
     metis_tac[inl_return_step]) >>
  goal_assum (drule_at Any) >>
  irule inl_replay_clone_continuation >> metis_tac[]
QED

Triviality inl_replay_clone_restore_live:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  fmp_free_ctx C /\ mem_inv raw_mem_ok C vs /\ vs.vs_allocas = FEMPTY /\ ~vs.vs_halted /\
  inl_site_frame_position site f [f0] a /\ f0.if_state = cf.cf_state /\ cf.cf_fn = f0.if_fn /\
  frame_reachable vs C (cf::stk) PG G tn f.if_fn ri f.if_state /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) [f;f0] a.ia_state /\
  ret.iret_adopt_fmp = NONE /\ ALL_DISTINCT cf.cf_inst.inst_outputs /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f0.if_state f.if_state)) = SOME p /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values a.ia_state = SOME u ==>
  inl_R lo D (tn with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs))) sites dyn
    (inl_site_clone_ids site) [(f0 with <| if_state := p with vs_inst_idx := SUC
      cf.cf_state.vs_inst_idx; if_occ := DRESTRICT f0.if_occ (COMPL (set cf.cf_inst.inst_outputs));
      if_prov := DRESTRICT f0.if_prov (COMPL (set cf.cf_inst.inst_outputs)); if_tvar := DRESTRICT
      f0.if_tvar (COMPL (set cf.cf_inst.inst_outputs)) |>)] (jump_to site.site_return u)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_replay_clone_environment >>
  simp_tac (srw_ss()) [inl_replay_env_def] >> strip_tac >>
  drule_all inl_replay_clone_allocation >> strip_tac >>
  drule_all frame_reachable_nonhalted_stack >> simp_tac (srw_ss()) [] >> strip_tac >>
  qpat_assum `inl_site_frame_position _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_frame_position_def]) >>
  `w2n f0.if_state.vs_fmp <= w2n a.ia_state.vs_fmp /\ ~a.ia_state.vs_halted` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
     simp[] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  qabbrev_tac `keep = COMPL (set cf.cf_inst.inst_outputs)` >>
  qabbrev_tac `fp = f0 with <| if_state := p; if_occ := DRESTRICT f0.if_occ keep;
    if_prov := DRESTRICT f0.if_prov keep; if_tvar := DRESTRICT f0.if_tvar keep |>` >>
  `inl_R lo D tn sites dyn (inl_site_clone_ids site) [fp] (jump_to site.site_return u)` by
    (simp[Abbr `fp`, Abbr `keep`] >> irule inl_return_restore >>
     simp_tac bool_ss [] >>
     conj_tac >- metis_tac[] >> conj_tac >- metis_tac[] >> conj_tac >- metis_tac[] >>
     qexistsl_tac [`f`, `ret`, `a.ia_state`, `ret.iret_values`] >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  qpat_assum `inl_R _ _ _ _ _ _ [fp] _`
    (mp_tac o Q.INST [`i` |-> `SUC cf.cf_state.vs_inst_idx`, `j` |-> `0`] o
      MATCH_MP inl_replay_return_bump_rel) >>
  simp[Abbr `fp`, Abbr `keep`, LET_THM, jump_to_def, inl_R_def, ld_shared_agree_def] >>
  strip_tac >> qpat_x_assum `p.vs_call_ctx = u.vs_call_ctx`
    (pure_rewrite_tac o single o GSYM) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Theorem inl_replay_clone_effect:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_allocas = FEMPTY /\ ~vs.vs_halted /\
  mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs /\ fmp_free_ctx C /\
  inl_site_boundary vs C C' lo D site
    (JointConfig (cf::stk) PG G tn fn ri s oms om hs h)
    n owner (ofr::U) B HP H f [f0] a ss sites dyn /\
  inl_site_boundary vs C C' lo D site
    (JointConfig stk cf.cf_params cf.cf_prov before cf.cf_fn cf.cf_inst cf.cf_state oms0 om0 hs0 h0)
    k ofr.of_owner U B0 ofr.of_params ofr.of_prov f0 [] a0 ss sites0 dyn0 /\
  sites0 SUBMAP sites /\ dyn0 SUBMAP dyn /\ a.ia_fn = a0.ia_fn /\ a.ia_entry = a0.ia_entry /\
  occurrence_annotation_ok (dyn_floor C vs) n owner (ofr::U) B HP H (cf::stk) PG G s /\
  active_inst fn ri s /\ step_inst fuel C ri s = IntRet ret send /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state cf.cf_state send)) = SOME p /\
  active_inst cf.cf_fn next (p with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) ==>
  ?b. inl_at_activation vs C' b /\ b.ia_fn = a0.ia_fn /\ b.ia_entry = a0.ia_entry /\
      inl_site_frame_position site (f0 with <| if_state := p with vs_inst_idx := SUC
        cf.cf_state.vs_inst_idx; if_occ := DRESTRICT f0.if_occ (COMPL (set cf.cf_inst.inst_outputs));
        if_prov := DRESTRICT f0.if_prov (COMPL (set cf.cf_inst.inst_outputs)); if_tvar := DRESTRICT
        f0.if_tvar (COMPL (set cf.cf_inst.inst_outputs)) |>) [] b /\
      inl_R lo D (tn with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs)))
        sites0 dyn0 (inl_site_clone_ids site) [(f0 with <| if_state := p with vs_inst_idx := SUC
          cf.cf_state.vs_inst_idx; if_occ := DRESTRICT f0.if_occ (COMPL (set cf.cf_inst.inst_outputs));
          if_prov := DRESTRICT f0.if_prov (COMPL (set cf.cf_inst.inst_outputs)); if_tvar := DRESTRICT
          f0.if_tvar (COMPL (set cf.cf_inst.inst_outputs)) |>)] b.ia_state /\
      inl_available (f0 with <| if_state := p with vs_inst_idx := SUC cf.cf_state.vs_inst_idx; if_occ :=
        DRESTRICT f0.if_occ (COMPL (set cf.cf_inst.inst_outputs)); if_prov := DRESTRICT f0.if_prov
        (COMPL (set cf.cf_inst.inst_outputs)); if_tvar := DRESTRICT f0.if_tvar (COMPL (set
        cf.cf_inst.inst_outputs)) |>).if_var (f0 with <| if_state := p with vs_inst_idx := SUC
        cf.cf_state.vs_inst_idx; if_occ := DRESTRICT f0.if_occ (COMPL (set cf.cf_inst.inst_outputs));
        if_prov := DRESTRICT f0.if_prov (COMPL (set cf.cf_inst.inst_outputs)); if_tvar := DRESTRICT
        f0.if_tvar (COMPL (set cf.cf_inst.inst_outputs)) |>).if_state b.ia_state /\
      p.vs_params = cf.cf_state.vs_params /\ b.ia_state.vs_params = a0.ia_state.vs_params /\
      inl_dynamic_geometry (dyn_floor C vs) dyn0 p b.ia_state
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ (JointConfig (cf::_) _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ (JointConfig stk _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) (ofr::U)) H G` by
    fs[occurrence_annotation_ok_def] >>
  drule_all inl_replay_return_operands >> strip_tac >>
  imp_res_tac occ_frame_reachable_projection >>
  `ALL_DISTINCT cf.cf_inst.inst_outputs /\ active_inst cf.cf_fn cf.cf_inst cf.cf_state` by
    (drule_all inl_replay_saved_invoke_outputs >> simp[]) >>
  qpat_assum `inl_site_frame_position _ _ [_] _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_frame_position_def]) >>
  `~a.ia_state.vs_halted` by
    (qpat_assum `inl_R _ _ _ sites dyn _ [f;f0] _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
     qpat_assum `frame_reachable _ _ (cf::_) _ _ _ _ _ _`
       (mp_tac o MATCH_MP frame_reachable_nonhalted_stack) >>
     simp_tac (srw_ss()) [] >> metis_tac[]) >>
  `bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f0.if_state f.if_state)) = SOME p` by metis_tac[] >>
  `bind_outputs cf.cf_inst.inst_outputs ret.iret_values (merge_callee_state f0.if_state f.if_state) = SOME p` by
    (`adopt_return_fmp ret (merge_callee_state f0.if_state f.if_state) = merge_callee_state f0.if_state f.if_state` by
       simp[adopt_return_fmp_def] >> metis_tac[]) >>
  drule inl_replay_bind_fields >> strip_tac >>
  `active_inst site.site_caller cf.cf_inst cf.cf_state /\
   active_inst site.site_caller next (p with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) /\
   active_inst site.site_callee ri f.if_state /\ p.vs_current_bb = cf.cf_state.vs_current_bb /\
   step_inst_base ri f.if_state = IntRet ret f.if_state` by metis_tac[] >>
  `!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v /\
     FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = NONE /\
     op_taint (entry_taint with t_var := f.if_tvar) (Var v) = {}` by
    (gen_tac >> disch_tac >> qpat_assum `!v. MEM (Var v) ops ==> ~retpc_var fn v /\ _`
       (drule_then strip_assume_tac) >> metis_tac[]) >>
  drule_all inl_replay_clone_execute >> disch_then (qx_choose_then `u` strip_assume_tac) >>
  `cf.cf_fn = f0.if_fn /\ frame_reachable vs C (cf::stk) PG G tn f.if_fn ri f.if_state` by metis_tac[] >>
  drule_all inl_replay_clone_restore_live >>
  disch_then (assume_tac o SIMP_RULE bool_ss [LET_THM]) >>
  qabbrev_tac `keep = COMPL (set cf.cf_inst.inst_outputs)` >>
  qabbrev_tac `f1 = f0 with <| if_state := p with vs_inst_idx := SUC cf.cf_state.vs_inst_idx;
        if_occ := DRESTRICT f0.if_occ keep; if_prov := DRESTRICT f0.if_prov keep;
        if_tvar := DRESTRICT f0.if_tvar keep |>` >>
  qabbrev_tac `b = a with <| ia_inst := next; ia_state := jump_to site.site_return u |>` >>
  `inl_R lo D (tn with t_var := DRESTRICT cf.cf_tvar keep) sites0 dyn0
         (inl_site_clone_ids site) [f1] (jump_to site.site_return u)` by
    (irule inl_replay_clone_restore_maps >> conj_tac
     >- (qexistsl_tac [`before`, `f0`, `SUC cf.cf_state.vs_inst_idx`,
                       `cf.cf_inst.inst_outputs`, `p`, `ret`, `f.if_state`, `a0.ia_state`] >>
         rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `f1`, Abbr `keep`])) >>
     qexistsl_tac [`dyn`, `sites`] >> asm_rewrite_tac[]) >>
  `b.ia_state = jump_to site.site_return u /\ b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry` by
    simp_tac (srw_ss()) [Abbr `b`] >>
  `inl_available f0.if_var f0.if_state a.ia_state` by
    (qpat_assum `EVERY _ [f;f0]` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >> first_assum ACCEPT_TAC) >>
  `bind_outputs (MAP f0.if_var cf.cf_inst.inst_outputs) ret.iret_values a.ia_state = SOME u` by simp[] >>
  `INJ f0.if_var UNIV UNIV` by simp[INJ_I] >>
  drule_all inl_replay_bind_available >> strip_tac >>
  `b.ia_state.vs_fmp = a.ia_state.vs_fmp` by
    (qpat_assum `bind_outputs _ _ a.ia_state = SOME u`
       (assume_tac o MATCH_MP ld_bind_outputs_vars_only) >>
     qpat_assum `b.ia_state = _` (pure_once_rewrite_tac o single) >>
     simp_tac (srw_ss()) [jump_to_def] >>
     qpat_assum `u = _` (pure_once_rewrite_tac o single) >> simp[]) >>
  `b.ia_state.vs_params = a0.ia_state.vs_params` by
    (qpat_assum `inl_at_activation _ _ b`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_at_activation_def]) >>
     qpat_assum `inl_at_activation _ _ a0`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_at_activation_def]) >>
     imp_res_tac inl_replay_prefix_params >> metis_tac[]) >>
  `p.vs_fmp = cf.cf_state.vs_fmp /\ p.vs_params = cf.cf_state.vs_params` by metis_tac[] >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn0 p b.ia_state` by
    (irule inl_dynamic_geometry_resume >> conj_tac
     >- (qexistsl_tac [`dyn`, `s`, `a.ia_state`] >> asm_rewrite_tac[]) >>
     qexistsl_tac [`cf.cf_state`, `a0.ia_state`] >> asm_rewrite_tac[]) >>
  `f1 = (f0 with <| if_state := p with vs_inst_idx := SUC cf.cf_state.vs_inst_idx;
        if_occ := DRESTRICT f0.if_occ keep; if_prov := DRESTRICT f0.if_prov keep;
        if_tvar := DRESTRICT f0.if_tvar keep |>)` by simp_tac (srw_ss()) [Abbr `f1`] >>
  `b.ia_fn = a0.ia_fn /\ b.ia_entry = a0.ia_entry` by metis_tac[] >>
  `b.ia_fn = site.site_target /\ p.vs_current_bb = site.site_block.bb_label /\
   cf.cf_state.vs_inst_idx = site.site_index` by metis_tac[] >>
  `inl_site_frame_position site f1 [] b` by
    simp[Abbr `f1`, inl_site_frame_position_def, inl_caller_pc_def, LET_THM, jump_to_def] >>
  `inl_available f0.if_var (p with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) b.ia_state` by
    (qpat_assum `inl_available _ p u` mp_tac >>
     simp_tac (srw_ss()) [Abbr `b`, inl_available_def, lookup_var_def, jump_to_def]) >>
  `inl_R lo D (tn with t_var := DRESTRICT cf.cf_tvar keep) sites0 dyn0
     (inl_site_clone_ids site) [f1] b.ia_state` by
    (qpat_assum `b.ia_state = _` (pure_once_rewrite_tac o single) >> first_assum ACCEPT_TAC) >>
  `inl_available f1.if_var f1.if_state b.ia_state` by
    (simp_tac (srw_ss()) [Abbr `f1`] >> first_assum ACCEPT_TAC) >>
  simp_tac (srw_ss()) [LET_THM] >> qexists_tac `b` >>
  qpat_assum `Abbrev (keep = COMPL _)` (pure_rewrite_tac o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `f1 = f0 with <|if_state := _; if_occ := _; if_prov := _; if_tvar := _|>`
    (pure_rewrite_tac o single o GSYM) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
