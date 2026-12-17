Theory functionInlinerSiteFitHistoryClonePop
Ancestors
  functionInlinerSiteFitHistoryMaps functionInlinerSiteFitHistory functionInlinerSiteFitRet
  functionInlinerSiteFitOrdinarySupport functionInlinerSiteFitAllocNext
  functionInlinerSiteReplayReturnBind functionInlinerSiteStep functionInlinerSiteCall
  functionInlinerSiteRun functionInlinerSiteRel functionInlinerSiteGuard
  reachableNonhalted o1LowerDloadJointRestore o1LowerDloadRelocationKernel
  lowerDloadPtrRawReachable contextCodegenRel contextCodegenRelProps contextRawReachable
  frameFiniteExecution frameRawProjection frameJointTransition o1LowerDloadOccurrence
  o1LowerDloadJointRelation functionInlinerContract o1PassContract unitTransformDefs
  functionInlinerWf functionInlinerSiteShape ptrDiscipline tailMergeStep
  venomExecSemantics venomExecProofs venomState venomWf venomInst venomOperandProps
  finite_map pred_set list words arithmetic option
  functionInlinerSiteReplayCloneMaps functionInlinerSiteReplayCloneCode

(* Fetch the exact target return suffix, including the rewritten output bindings. *)
Triviality inl_fit_clone_suffix:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f [g] a /\
  active_inst f.if_fn i f.if_state /\ i.inst_opcode = RET /\
  get_instruction site.site_block site.site_index = SOME call ==>
  ?bb. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME bb /\
       MAP inline_inst_fields (DROP a.ia_state.vs_inst_idx bb.bb_instructions) =
       MAP inline_inst_fields (FST (rewrite_inline_inst [] call.inst_outputs site.site_return
         (clone_instruction site.site_prefix (fn_labels f.if_fn) i) 0))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule inl_site_selected_invoke >> strip_tac >>
  gvs[inl_site_frame_position_def, inl_clone_pc_def] >>
  qpat_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
  `ALL_DISTINCT (fn_labels site.site_callee)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `MEM f.if_state.vs_current_bb (fn_labels site.site_callee) /\ bb_well_formed bb` by
    (conj_tac
     >- metis_tac[fn_labels_def,MEM_MAP,lookup_block_MEM,lookup_block_label]
     >> metis_tac[wf_function_def,lookup_block_MEM]) >>
  `EL site.site_index site.site_block.bb_instructions = call` by
    gvs[get_instruction_def,AllCaseEqs()] >>
  qpat_assum `EL site.site_index _ = call` (SUBST1_TAC o SYM) >>
  irule inl_site_clone_return_suffix >> simp[] >>
  qexistsl_tac [`b`,`site.site_caller`,`ist`,`ist'`,`id`] >> fs[] >> metis_tac[]
QED

(* Only the key demanded by a value needs to survive. Its lookup in the
   saved relation also fixes the live lookup, by submap agreement. *)
Triviality inl_fit_clone_vars_pop:
  small SUBMAP sites /\ old SUBMAP dyn /\
  inl_vars_agree small old g t0 /\ inl_vars_agree sites dyn
    (g with <| if_state := post with vs_inst_idx := k;
      if_occ := DRESTRICT g.if_occ (COMPL (set outs));
      if_prov := DRESTRICT g.if_prov (COMPL (set outs));
      if_tvar := DRESTRICT g.if_tvar (COMPL (set outs)) |>) t /\
  bind_outputs outs vals (merge_callee_state g.if_state s) = SOME post ==>
  inl_vars_agree small old
    (g with <| if_state := post with vs_inst_idx := k;
      if_occ := DRESTRICT g.if_occ (COMPL (set outs));
      if_prov := DRESTRICT g.if_prov (COMPL (set outs));
      if_tvar := DRESTRICT g.if_tvar (COMPL (set outs)) |>) t
Proof
  simp[inl_vars_agree_def, FLOOKUP_DRESTRICT, lookup_var_def, op_taint_def] >>
  rpt strip_tac >>
  rename1 `FLOOKUP post.vs_vars v = SOME x` >>
  qpat_assum `!v x. FLOOKUP post.vs_vars v = SOME x /\ _ ==> _`
    (drule_all_then (qx_choose_then `y` strip_assume_tac)) >>
  qexists_tac `y` >> simp[] >>
  Cases_on `MEM v outs` >- fs[inl_value_agree_bounded_def, inl_value_agree_def] >>
  `lookup_var v post = lookup_var v (merge_callee_state g.if_state s)` by
    metis_tac[bind_outputs_lookup_outside] >>
  fs[lookup_var_def,merge_callee_state_def] >>
  qpat_assum `!v x. FLOOKUP g.if_state.vs_vars v = SOME x /\ _ ==> _`
    (drule_all_then strip_assume_tac) >>
  fs[inl_value_agree_bounded_def] >> metis_tac[inl_replay_value_saved_maps]
QED

Theorem inl_fit_clone_relation_pop:
  small SUBMAP sites /\ old SUBMAP dyn /\
  inl_R lo D before small old ids [g] t0 /\
  inl_R lo D tn sites dyn ids
    [g with <| if_state := post with vs_inst_idx := k;
      if_occ := DRESTRICT g.if_occ (COMPL (set outs));
      if_prov := DRESTRICT g.if_prov (COMPL (set outs));
      if_tvar := DRESTRICT g.if_tvar (COMPL (set outs)) |>] t /\
  bind_outputs outs vals (merge_callee_state g.if_state s) = SOME post ==>
  inl_R lo D (tn with t_var := DRESTRICT g.if_tvar (COMPL (set outs))) small old ids
    [g with <| if_state := post with vs_inst_idx := k;
      if_occ := DRESTRICT g.if_occ (COMPL (set outs));
      if_prov := DRESTRICT g.if_prov (COMPL (set outs));
      if_tvar := DRESTRICT g.if_tvar (COMPL (set outs)) |>] t
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `post.vs_allocas = g.if_state.vs_allocas` by
    (drule ld_bind_outputs_vars_only >> disch_then (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[merge_callee_state_def]) >>
  qpat_x_assum `inl_R _ _ _ small _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def,LET_THM]) >>
  qpat_x_assum `inl_R _ _ _ sites _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def,LET_THM]) >>
  simp[inl_R_def,LET_THM] >> rpt conj_tac
  >- (irule inl_fit_clone_vars_pop >> metis_tac[])
  >- (rpt strip_tac >>
      metis_tac[FLOOKUP_SUBMAP,SOME_11,pairTheory.PAIR_EQ])
  >- (fs[inl_site_memory_agree_def,ld_memory_agree_def] >> metis_tac[FLOOKUP_SUBMAP]) >>
  fs[o1LowerDloadSharedTheory.ld_shared_agree_def] >> metis_tac[]
QED

Triviality inl_fit_clone_step_environment:
  step_inst k C i s = OK t ==>
  t.vs_call_ctx = s.vs_call_ctx /\ t.vs_tx_ctx = s.vs_tx_ctx /\
  t.vs_block_ctx = s.vs_block_ctx /\ t.vs_code = s.vs_code /\
  t.vs_prev_hashes = s.vs_prev_hashes /\ t.vs_data_section = s.vs_data_section
Proof
  strip_tac >> drule fnRunFieldsTheory.step_inst_ok_fields >> simp[] >> strip_tac >>
  Cases_on `is_terminator i.inst_opcode`
  >- (Cases_on `i.inst_opcode` >> gvs[is_terminator_def] >>
      gvs[step_inst_non_invoke,step_inst_base_opcode_eqs,AllCaseEqs(),jump_to_def] >>
      pairarg_tac >> gvs[]) >>
  metis_tac[venomInstPropsTheory.step_preserves_data_section]
QED

Theorem inl_fit_clone_raw_environment:
  !vs C fn i s. raw_reachable vs C fn i s ==>
  s.vs_call_ctx = vs.vs_call_ctx /\ s.vs_tx_ctx = vs.vs_tx_ctx /\
  s.vs_block_ctx = vs.vs_block_ctx /\ s.vs_code = vs.vs_code /\
  s.vs_prev_hashes = vs.vs_prev_hashes /\ s.vs_data_section = vs.vs_data_section
Proof
  ho_match_mp_tac raw_reachable_ind >>
  rw[enters_block_def,setup_callee_def] >>
  imp_res_tac inl_fit_clone_step_environment >>
  TRY (drule_then (fn th => PURE_ONCE_REWRITE_TAC[th]) eval_phis_only_updates_vs_vars) >>
  gvs[AllCaseEqs()]
QED

(* Work at the same target state that executed the rewritten return. *)
Theorem inl_fit_clone_resume_edges:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f [g] a /\
  active_inst f.if_fn i f.if_state /\ i.inst_opcode = RET /\
  i.inst_operands = ops ++ [pc] /\ EVERY (\op. ~is_label_op op) ops /\
  (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v /\
    FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = NONE /\
    op_taint (entry_taint with t_var := f.if_tvar) (Var v) = {}) /\
  step_inst_base i f.if_state = IntRet ret f.if_state /\ ret.iret_adopt_fmp = NONE /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) [f;g] a.ia_state /\
  inl_available g.if_var g.if_state a.ia_state /\
  ~g.if_state.vs_halted /\ ~a.ia_state.vs_halted /\
  w2n g.if_state.vs_fmp <= w2n a.ia_state.vs_fmp /\
  g.if_state.vs_initial_fmp = f.if_state.vs_initial_fmp /\
  g.if_state.vs_call_ctx = f.if_state.vs_call_ctx /\
  g.if_state.vs_tx_ctx = f.if_state.vs_tx_ctx /\
  g.if_state.vs_block_ctx = f.if_state.vs_block_ctx /\
  g.if_state.vs_data_section = f.if_state.vs_data_section /\
  g.if_state.vs_labels = f.if_state.vs_labels /\
  g.if_state.vs_code = f.if_state.vs_code /\
  g.if_state.vs_prev_hashes = f.if_state.vs_prev_hashes /\
  f.if_state.vs_alloca_next = g.if_state.vs_alloca_next + inl_alloca_bytes f.if_state.vs_allocas /\
  INJ f.if_alloca_id (FDOM f.if_state.vs_allocas) UNIV /\
  DISJOINT (IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas)) (inl_paid_allocas [g]) /\
  IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas) SUBSET inl_site_clone_ids site /\
  get_instruction site.site_block site.site_index = SOME call /\
  ALL_DISTINCT call.inst_outputs /\
  (!v. MEM v call.inst_outputs ==>
    ~MEM (Var v) (MAP (clone_operand site.site_prefix (fn_labels site.site_callee)) ops)) /\
  bind_outputs call.inst_outputs ret.iret_values (merge_callee_state g.if_state f.if_state) = SOME post /\
  get_instruction site.site_block (SUC site.site_index) = SOME next ==>
  ?a' bb q. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME bb /\
    MAP inline_inst_fields (DROP a.ia_state.vs_inst_idx bb.bb_instructions) =
      MAP inline_inst_fields (FST (rewrite_inline_inst [] call.inst_outputs site.site_return
        (clone_instruction site.site_prefix (fn_labels f.if_fn) i) 0)) /\
    bind_outputs call.inst_outputs ret.iret_values a.ia_state = SOME q /\
    exec_block 0 C' bb a.ia_state = OK (jump_to site.site_return q) /\
    enters_block a.ia_fn (jump_to site.site_return q) a'.ia_state /\
    inl_at_activation vs C' a' /\ inl_site_frame_position site (g with <|if_state := (post with
    vs_inst_idx := SUC g.if_state.vs_inst_idx); if_occ := DRESTRICT g.if_occ (COMPL (set
    call.inst_outputs)); if_prov := DRESTRICT g.if_prov (COMPL (set call.inst_outputs)); if_tvar :=
    DRESTRICT g.if_tvar (COMPL (set call.inst_outputs))|>) [] a' /\
       inl_R lo D tn sites dyn (inl_site_clone_ids site) [(g with <|if_state := (post with
         vs_inst_idx := SUC g.if_state.vs_inst_idx); if_occ := DRESTRICT g.if_occ (COMPL (set
         call.inst_outputs)); if_prov := DRESTRICT g.if_prov (COMPL (set call.inst_outputs));
         if_tvar := DRESTRICT g.if_tvar (COMPL (set call.inst_outputs))|>)] a'.ia_state /\
       inl_available (g with <|if_state := (post with vs_inst_idx := SUC g.if_state.vs_inst_idx);
         if_occ := DRESTRICT g.if_occ (COMPL (set call.inst_outputs)); if_prov := DRESTRICT
         g.if_prov (COMPL (set call.inst_outputs)); if_tvar := DRESTRICT g.if_tvar (COMPL (set
         call.inst_outputs))|>).if_var (post with vs_inst_idx := SUC g.if_state.vs_inst_idx)
         a'.ia_state /\
       a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
       a'.ia_state.vs_fmp = a.ia_state.vs_fmp /\ a'.ia_state.vs_params = a.ia_state.vs_params /\
       (post with vs_inst_idx := SUC g.if_state.vs_inst_idx).vs_fmp = g.if_state.vs_fmp /\ (post
         with vs_inst_idx := SUC g.if_state.vs_inst_idx).vs_params = g.if_state.vs_params
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  simp_tac (srw_ss()) [LET_THM] >>
  drule_all inl_fit_clone_suffix >> strip_tac >>
  `a.ia_fn = site.site_target /\ f.if_fn = site.site_callee /\
   f.if_var = STRCAT site.site_prefix /\ g.if_var = I` by fs[inl_site_frame_position_def] >>
  `bind_outputs call.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state g.if_state f.if_state)) = SOME post` by
    simp[adopt_return_fmp_def] >>
  mp_tac (Q.INST [`fuel` |-> `0`, `C` |-> `C'`, `args` |-> `[]:operand list`, `idx` |-> `0`,
    `callee` |-> `f`, `caller` |-> `g`, `prefix` |-> `site.site_prefix`,
    `dest` |-> `site.site_return`, `labels` |-> `fn_labels f.if_fn`,
    `t` |-> `a.ia_state`, `inst` |-> `i`, `result` |-> `ret`, `s` |-> `f.if_state`,
    `outs` |-> `call.inst_outputs`, `s'` |-> `post`, `clone_ids` |-> `inl_site_clone_ids site`]
    (SPEC_ALL inl_return_step)) >>
  impl_tac >- fs[] >> disch_then (qx_choose_then `q` strip_assume_tac) >>
  mp_tac (Q.INST [`fuel` |-> `0`, `u` |-> `q`, `tb` |-> `bb`]
    (SPEC_ALL inl_replay_clone_continuation_edges)) >>
  impl_tac >-
    (qpat_assum `lookup_block _ a.ia_fn.fn_blocks = SOME bb`
       (assume_tac o PURE_REWRITE_RULE [ASSUME ``a.ia_fn = site.site_target``]) >>
     asm_rewrite_tac[]) >>
  strip_tac >>
  mp_tac (Q.INST [`callee` |-> `f`, `caller` |-> `g`, `t` |-> `a.ia_state`,
    `dest` |-> `site.site_return`, `t'` |-> `q`, `s'` |-> `post`,
    `clone_ids` |-> `inl_site_clone_ids site`, `outs` |-> `call.inst_outputs`,
    `vals` |-> `ret.iret_values`] (SPEC_ALL inl_return_restore)) >>
  impl_tac >- fs[] >> disch_tac >>
  `q = a.ia_state with vs_vars := q.vs_vars` by metis_tac[ld_bind_outputs_vars_only] >>
  drule inl_replay_bind_fields >> strip_tac >>
  `inl_available g.if_var post q` by
    (irule inl_replay_bind_available >> simp[INJ_DEF] >>
     qexistsl_tac [`call.inst_outputs`,`g.if_state`,`a.ia_state`,`f.if_state`,`ret.iret_values`] >> fs[]) >>
  qexistsl_tac [`a with <|ia_inst := next; ia_state := jump_to site.site_return q|>`,`bb`,`q`] >>
  simp_tac (srw_ss()) [] >>
  ntac 6 (conj_tac >- first_assum ACCEPT_TAC) >> conj_tac
  >- fs[inl_site_frame_position_def,inl_caller_pc_def,jump_to_def,LET_THM] >>
  conj_tac
  >- (drule inl_replay_return_bump_rel >>
      simp[jump_to_def] >> disch_then irule) >>
  conj_tac >- (gvs[inl_available_def,lookup_var_def,jump_to_def] >> metis_tac[]) >>
  qpat_assum `q = _` (fn th => PURE_ONCE_REWRITE_TAC[th]) >> simp[jump_to_def]
QED

Triviality inl_fit_clone_resume:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f [g] a /\
  active_inst f.if_fn i f.if_state /\ i.inst_opcode = RET /\
  i.inst_operands = ops ++ [pc] /\ EVERY (\op. ~is_label_op op) ops /\
  (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v /\
    FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = NONE /\
    op_taint (entry_taint with t_var := f.if_tvar) (Var v) = {}) /\
  step_inst_base i f.if_state = IntRet ret f.if_state /\ ret.iret_adopt_fmp = NONE /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) [f;g] a.ia_state /\
  inl_available g.if_var g.if_state a.ia_state /\
  ~g.if_state.vs_halted /\ ~a.ia_state.vs_halted /\
  w2n g.if_state.vs_fmp <= w2n a.ia_state.vs_fmp /\
  g.if_state.vs_initial_fmp = f.if_state.vs_initial_fmp /\
  g.if_state.vs_call_ctx = f.if_state.vs_call_ctx /\
  g.if_state.vs_tx_ctx = f.if_state.vs_tx_ctx /\
  g.if_state.vs_block_ctx = f.if_state.vs_block_ctx /\
  g.if_state.vs_data_section = f.if_state.vs_data_section /\
  g.if_state.vs_labels = f.if_state.vs_labels /\
  g.if_state.vs_code = f.if_state.vs_code /\
  g.if_state.vs_prev_hashes = f.if_state.vs_prev_hashes /\
  f.if_state.vs_alloca_next = g.if_state.vs_alloca_next + inl_alloca_bytes f.if_state.vs_allocas /\
  INJ f.if_alloca_id (FDOM f.if_state.vs_allocas) UNIV /\
  DISJOINT (IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas)) (inl_paid_allocas [g]) /\
  IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas) SUBSET inl_site_clone_ids site /\
  get_instruction site.site_block site.site_index = SOME call /\
  ALL_DISTINCT call.inst_outputs /\
  (!v. MEM v call.inst_outputs ==>
    ~MEM (Var v) (MAP (clone_operand site.site_prefix (fn_labels site.site_callee)) ops)) /\
  bind_outputs call.inst_outputs ret.iret_values (merge_callee_state g.if_state f.if_state) = SOME post /\
  get_instruction site.site_block (SUC site.site_index) = SOME next ==>
  ?a'. inl_at_activation vs C' a' /\ inl_site_frame_position site (g with <|if_state := (post with
    vs_inst_idx := SUC g.if_state.vs_inst_idx); if_occ := DRESTRICT g.if_occ (COMPL (set
    call.inst_outputs)); if_prov := DRESTRICT g.if_prov (COMPL (set call.inst_outputs)); if_tvar :=
    DRESTRICT g.if_tvar (COMPL (set call.inst_outputs))|>) [] a' /\
       inl_R lo D tn sites dyn (inl_site_clone_ids site) [(g with <|if_state := (post with
         vs_inst_idx := SUC g.if_state.vs_inst_idx); if_occ := DRESTRICT g.if_occ (COMPL (set
         call.inst_outputs)); if_prov := DRESTRICT g.if_prov (COMPL (set call.inst_outputs));
         if_tvar := DRESTRICT g.if_tvar (COMPL (set call.inst_outputs))|>)] a'.ia_state /\
       inl_available (g with <|if_state := (post with vs_inst_idx := SUC g.if_state.vs_inst_idx);
         if_occ := DRESTRICT g.if_occ (COMPL (set call.inst_outputs)); if_prov := DRESTRICT
         g.if_prov (COMPL (set call.inst_outputs)); if_tvar := DRESTRICT g.if_tvar (COMPL (set
         call.inst_outputs))|>).if_var (post with vs_inst_idx := SUC g.if_state.vs_inst_idx)
         a'.ia_state /\
       a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
       a'.ia_state.vs_fmp = a.ia_state.vs_fmp /\ a'.ia_state.vs_params = a.ia_state.vs_params /\
       (post with vs_inst_idx := SUC g.if_state.vs_inst_idx).vs_fmp = g.if_state.vs_fmp /\ (post
         with vs_inst_idx := SUC g.if_state.vs_inst_idx).vs_params = g.if_state.vs_params
Proof
  strip_tac >> drule_all inl_fit_clone_resume_edges >> strip_tac >> metis_tac[]
QED

(* The older caller packets remain valid at the same function and entry.
   The source's saved FMP is restored, not the target's. *)
Triviality inl_fit_clone_reclose:
  inl_fit_at vs C C' lo D site
    (JointConfig stk cf.cf_params cf.cf_prov before cf.cf_fn cf.cf_inst cf.cf_state
      oldoms oldom oldhs oldh)
    n0 u.of_owner U B0 u.of_params u.of_prov g [] a0 ss small old /\
  inl_fit_history vs C C' lo D site a0 [] ss stk U small old /\
  inl_saved_frame g cf u /\
  ld_joint_erasure sites B /\
  ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo
    (owner::MAP (\u. u.of_owner) (u::U)) /\
  (ctx_has_dalloca C ==>
    ld_dyn_floor_ok (dyn_floor C vs) lo sites (FEMPTY : (num # num) |-> (num # num))) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner (u::U) B HP H (cf::stk) PG
    (G : string |-> num # num) s /\
  inl_dynamic_geometry (dyn_floor C vs) dyn s a.ia_state /\
  small = DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) (u::U))} /\
  old SUBMAP dyn /\
  a.ia_fn = a0.ia_fn /\ a.ia_entry = a0.ia_entry /\ a.ia_state.vs_params = a0.ia_state.vs_params /\
  w2n a0.ia_state.vs_fmp <= w2n a.ia_state.vs_fmp /\
  a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
  a'.ia_state.vs_fmp = a.ia_state.vs_fmp /\ a'.ia_state.vs_params = a.ia_state.vs_params /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values (merge_callee_state g.if_state s) = SOME post /\
  (inl_at_activation vs C' a' /\ inl_site_frame_position site (g with <|if_state := (post with
    vs_inst_idx := SUC cf.cf_state.vs_inst_idx); if_occ := DRESTRICT g.if_occ (COMPL (set
    cf.cf_inst.inst_outputs)); if_prov := DRESTRICT g.if_prov (COMPL (set cf.cf_inst.inst_outputs));
    if_tvar := DRESTRICT g.if_tvar (COMPL (set cf.cf_inst.inst_outputs))|>) [] a' /\
     inl_R lo D tn sites dyn (inl_site_clone_ids site) [(g with <|if_state := (post with vs_inst_idx
       := SUC cf.cf_state.vs_inst_idx); if_occ := DRESTRICT g.if_occ (COMPL (set
       cf.cf_inst.inst_outputs)); if_prov := DRESTRICT g.if_prov (COMPL (set
       cf.cf_inst.inst_outputs)); if_tvar := DRESTRICT g.if_tvar (COMPL (set
       cf.cf_inst.inst_outputs))|>)] a'.ia_state /\
     inl_available (g with <|if_state := (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx);
       if_occ := DRESTRICT g.if_occ (COMPL (set cf.cf_inst.inst_outputs)); if_prov := DRESTRICT
       g.if_prov (COMPL (set cf.cf_inst.inst_outputs)); if_tvar := DRESTRICT g.if_tvar (COMPL (set
       cf.cf_inst.inst_outputs))|>).if_var (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)
       a'.ia_state /\
     guarded_frame_reachable vs C stk cf.cf_params (DRESTRICT cf.cf_prov (COMPL (set
       cf.cf_inst.inst_outputs))) (tn with t_var := DRESTRICT cf.cf_tvar (COMPL (set
       cf.cf_inst.inst_outputs))) cf.cf_fn next (post with vs_inst_idx := SUC
       cf.cf_state.vs_inst_idx) /\
     occ_frame_reachable vs C stk cf.cf_params (DRESTRICT cf.cf_prov (COMPL (set
       cf.cf_inst.inst_outputs))) (tn with t_var := DRESTRICT cf.cf_tvar (COMPL (set
       cf.cf_inst.inst_outputs))) cf.cf_fn next (post with vs_inst_idx := SUC
       cf.cf_state.vs_inst_idx) n u.of_owner U (DRESTRICT B {key | FST key <> owner}) u.of_params
       (DRESTRICT u.of_prov (COMPL (set cf.cf_inst.inst_outputs))) /\
     occurrence_annotation_ok (dyn_floor C vs) n u.of_owner U (DRESTRICT B {key | FST key <> owner})
       u.of_params (DRESTRICT u.of_prov (COMPL (set cf.cf_inst.inst_outputs))) stk cf.cf_params
       (DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs))) (post with vs_inst_idx := SUC
       cf.cf_state.vs_inst_idx)) ==>
  inl_fit_live_history vs C C' lo D site
    (JointConfig stk cf.cf_params (DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)))
      (tn with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs))) cf.cf_fn
      next (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) oms om hs h)
Proof
  simp_tac bool_ss [LET_THM] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_fit_saved_static_pop >> simp[LET_THM] >> strip_tac >>
  `small SUBMAP sites` by simp[] >>
  `a'.ia_fn = a0.ia_fn /\ a'.ia_entry = a0.ia_entry /\
   a'.ia_state.vs_params = a0.ia_state.vs_params` by simp[] >>
  qhdtm_x_assum `inl_fit_at`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_fit_at_def,inl_site_boundary_def]) >>
  `post.vs_fmp = cf.cf_state.vs_fmp /\ post.vs_params = cf.cf_state.vs_params` by
    (drule inl_replay_bind_fields >> fs[inl_saved_frame_def]) >>
  drule_all inl_fit_clone_relation_pop >> strip_tac >>
  `inl_dynamic_geometry (dyn_floor C vs) old post a'.ia_state` by
    (irule inl_dynamic_geometry_resume >> metis_tac[]) >>
  `inl_dynamic_geometry (dyn_floor C vs) old
     (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) a'.ia_state` by
    (qpat_assum `inl_dynamic_geometry _ old post _` mp_tac >>
     pure_rewrite_tac[inl_dynamic_geometry_def] >>
     simp_tac bool_ss [venom_state_accfupds]) >>
  `inl_saved_activations vs C' lo D site small old a' stk U ss` by
    (irule inl_fit_saved_advance >> qexistsl_tac [`a0`,`old`,`small`] >> simp[]) >>
  `inl_fit_history vs C C' lo D site a' [] ss stk U small old` by
    (irule inl_fit_history_advance >> qexistsl_tac [`a0`,`old`,`small`] >> simp[]) >>
  `ld_joint_erasure small (DRESTRICT B {key | FST key <> owner})` by
    (simp[MAP, MEM] >> metis_tac[]) >>
  simp[inl_fit_live_history_def] >>
  qexistsl_tac [`n`,`u.of_owner`,`U`,`DRESTRICT B {key | FST key <> owner}`,
    `u.of_params`,`DRESTRICT u.of_prov (COMPL (set cf.cf_inst.inst_outputs))`,
    `g with <|if_state := post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx;
      if_occ := DRESTRICT g.if_occ (COMPL (set cf.cf_inst.inst_outputs));
      if_prov := DRESTRICT g.if_prov (COMPL (set cf.cf_inst.inst_outputs));
      if_tvar := DRESTRICT g.if_tvar (COMPL (set cf.cf_inst.inst_outputs))|>`,
    `[]`,`a'`,`ss`,`small`,`old`] >>
  gvs[inl_fit_at_def,inl_site_boundary_def,inl_saved_frame_def] >>
  metis_tac[inl_param_values_extend_maps, SUBMAP_REFL]
QED

Theorem inl_fit_history_pop_clone_at:
  inliner_checked_reachable vs C (cf::stk) PG G tn fn i s /\
  inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok C /\ fmp_free_ctx C /\ o1_run_state_ok vs /\
  inliner_guarded_access lo C vs /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  inl_fit_at vs C C' lo D site
    (JointConfig (cf::stk) PG G tn fn i s (caller_om::oms) om (caller_h::hs) h)
    n owner (u::U) B HP H f [g] a ss sites dyn /\
  inl_fit_history vs C C' lo D site a [g] ss (cf::stk) (u::U) sites dyn /\
  active_inst fn i s /\ step_inst fuel C i s = IntRet ret send /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state cf.cf_state send)) = SOME post /\
  active_inst cf.cf_fn next (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) /\
  i.inst_operands = ops ++ [pc] /\
  w2n g.if_state.vs_fmp <= w2n a.ia_state.vs_fmp /\
  f.if_state.vs_alloca_next = g.if_state.vs_alloca_next + inl_alloca_bytes f.if_state.vs_allocas /\
  INJ f.if_alloca_id (FDOM f.if_state.vs_allocas) UNIV /\
  DISJOINT (IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas)) (inl_paid_allocas [g]) /\
  IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas) SUBSET inl_site_clone_ids site /\
  get_instruction site.site_block site.site_index = SOME cf.cf_inst /\
  ALL_DISTINCT cf.cf_inst.inst_outputs /\
  (!v. MEM v cf.cf_inst.inst_outputs ==>
     ~MEM (Var v) (MAP (clone_operand site.site_prefix (fn_labels site.site_callee)) ops)) ==>
  inl_fit_live_history vs C C' lo D site
    (JointConfig stk cf.cf_params
      (DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)))
      (tn with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs)))
      cf.cf_fn next (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) oms
      (DRESTRICT caller_om (COMPL (set cf.cf_inst.inst_outputs))) hs
      (caller_h ++ [OriginResume fuel fn i s ret send post; OriginObserve
        (OriginSnapshot cf.cf_fn cf.cf_params
          (DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)))
          (DRESTRICT caller_om (COMPL (set cf.cf_inst.inst_outputs))) next
          (post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx))]))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qhdtm_x_assum `inl_fit_at`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_fit_at_def,inl_site_boundary_def]) >>
  drule inl_fit_history_pop_flat >> strip_tac >>
  drule_all inl_fit_ret_source >>
  disch_then (fn th => MAP_EVERY assume_tac (List.take (CONJUNCTS th, 5))) >>
  drule_all inl_fit_ret_source_pop >> simp[LET_THM] >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
  qpat_assum `occ_frame_reachable _ _ (cf::stk) _ _ _ _ _ _ _ _ _ _ _ _`
    (assume_tac o MATCH_MP occ_frame_reachable_projection) >>
  drule_all frame_reachable_saved_raw >> simp[] >> strip_tac >>
  `raw_reachable vs C fn i s` by metis_tac[frame_reachable_raw] >>
  drule_all inliner_raw_prefix_shape >> strip_tac >>
  `taint_ok fn tn i s` by
    (drule_all_then (ACCEPT_TAC o CONJUNCT2) inliner_guarded_frame_access) >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) (u::U)) H G` by
    fs[occurrence_annotation_ok_def] >>
  drule_all inl_fit_ret_operands >> strip_tac >>
  `~vs.vs_halted` by fs[o1_run_state_ok_def,o1_initial_state_ok_def] >>
  drule_all frame_reachable_nonhalted_stack >> simp[] >> strip_tac >>
  `~a.ia_state.vs_halted` by
    (qhdtm_x_assum `inl_R` mp_tac >> simp[inl_R_def, LET_THM] >> metis_tac[]) >>
  qpat_assum `raw_reachable vs C fn i s`
    (strip_assume_tac o MATCH_MP inl_fit_clone_raw_environment) >>
  qpat_assum `raw_reachable vs C cf.cf_fn cf.cf_inst cf.cf_state`
    (strip_assume_tac o MATCH_MP inl_fit_clone_raw_environment) >>
  `g.if_state.vs_initial_fmp = f.if_state.vs_initial_fmp /\ g.if_state.vs_labels = f.if_state.vs_labels` by
    (fs[inl_saved_frame_def] >>
     metis_tac[ctxLookupAgreeTheory.raw_reachable_initial_fmp,o1PassLiftTheory.raw_reachable_labels]) >>
  `g.if_state = cf.cf_state /\ g.if_fn = cf.cf_fn` by fs[inl_saved_frame_def] >>
  `cf.cf_fn = site.site_caller /\ cf.cf_state.vs_current_bb = site.site_block.bb_label /\
   cf.cf_state.vs_inst_idx = site.site_index` by fs[inl_site_frame_position_def] >>
  `bind_outputs cf.cf_inst.inst_outputs ret.iret_values (merge_callee_state g.if_state f.if_state) = SOME post` by
    fs[adopt_return_fmp_def] >>
  `get_instruction site.site_block (SUC site.site_index) = SOME next` by
    (drule inl_replay_bind_fields >> strip_tac >>
     qhdtm_assum `inl_site_layout` (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def,LET_THM]) >>
     `ALL_DISTINCT (fn_labels cf.cf_fn)` by fs[wf_function_def] >>
     drule_all active_inst_block_lookup >> simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`call` |-> `cf.cf_inst`] (SPEC_ALL inl_fit_clone_resume)) >>
  impl_tac >- (fs[] >> metis_tac[]) >>
  simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  irule (SIMP_RULE bool_ss [LET_THM] inl_fit_clone_reclose) >>
  conj_tac >- simp[] >>
  qexistsl_tac [`B`,`B'`,`G`,`H`,`HP`,`PG`,`U`,`a`,`a'`,`a0`,`before`,
    `dyn`,`g`,`n`,`n'`,`dyn0`,`h`,`hs'`,`om`,`oms'`,`owner`,`ret`,`s`,
    `sites`,`sites0`,`ss`,`u`] >>
  gvs[]
QED
