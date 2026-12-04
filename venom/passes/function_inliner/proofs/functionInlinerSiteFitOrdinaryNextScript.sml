Theory functionInlinerSiteFitOrdinaryNext
Ancestors
  functionInlinerSiteFitOrdinarySupport functionInlinerSiteFitAllocNext
  functionInlinerSiteFitHistory functionInlinerSiteFitBoundary
  functionInlinerSiteReplayAdvanceCode
  functionInlinerSiteFitClonedParams functionInlinerSiteFitRetainedParams
  functionInlinerSiteFitScalarEffects functionInlinerSiteFitMemoryWrites
  functionInlinerSiteFitObservedEffects functionInlinerSiteFitStorageEffects
  venomInstProps frameExecutionPrefix ptrDiscipline o1LowerDloadOccurrence
  functionInlinerSiteGuard functionInlinerSiteRun functionInlinerSiteStep
  frameJointTransition frameOriginUpdates frameExecutionHistory
  contextCodegenRel o1PassContract venomExecSemantics venomInst venomWf
  venomState lowerDloadDefs unitTransformDefs o1LowerDloadJointRelation finite_map pred_set list
  functionInlinerSiteReplayAdvanceMemoryArgs

Triviality inl_fit_geometry_empty_cache:
  ld_joint_geometry sites (FEMPTY : num # num |-> 'aid # num) lo owners <=>
  ld_joint_geometry sites (FEMPTY : num # num |-> num # num) lo owners
Proof
  simp[ld_joint_geometry_def]
QED

Triviality inl_fit_floor_empty_cache:
  ld_dyn_floor_ok floor lo sites (FEMPTY : 'id |-> 'aid # num) <=>
  ld_dyn_floor_ok floor lo sites (FEMPTY : num # num |-> num # num)
Proof
  simp[ld_dyn_floor_ok_def]
QED

(* Select the effect at the given activation; all cases keep that witness. *)
Triviality inl_fit_ordinary_mapped_effect:
  inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\ o1_run_state_ok vs /\
  (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) /\
  inst_wf i /\ inst_shape_ok i /\ opaque_use_ok fn /\ active_inst fn i s /\
  ~is_terminator i.inst_opcode /\ pre_fmp_opcode i.inst_opcode /\
  ~MEM i.inst_opcode [INVOKE;PHI;ALLOCA;DALLOCA;MEMTOP;OFFSET] /\
  ~is_param_opcode i.inst_opcode /\ step_inst_base i s = OK post ==>
  a.ia_inst.inst_opcode = i.inst_opcode /\ a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i
    (OK post) (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qhdtm_x_assum `inl_fit_at` (strip_assume_tac o PURE_REWRITE_RULE [inl_fit_at_def]) >>
  qhdtm_x_assum `inliner_guarded_site_inv`
    (strip_assume_tac o PURE_REWRITE_RULE [inliner_guarded_site_inv_def]) >>
  `?P. EVERY (fn_ptr_ok P) C.ctx_functions` by
    (rename1 `EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn)) _` >>
     qexists_tac `P` >> fs[EVERY_MEM]) >>
  `i.inst_opcode <> INVOKE /\ i.inst_opcode <> MEMTOP` by fs[MEM] >>
  drule_all inl_fit_boundary_mapped_outputs >> strip_tac >>
  conj_tac >- simp[] >>
  conj_tac >- fs[inl_effect_outputs_def] >>
  `access_ok lo G (fn with fn_blocks := []) i s /\ taint_ok fn tn i s` by
    (irule inl_fit_ordinary_access >> simp[] >>
     qexistsl_tac [`C`,`PG`,`stk`,`vs`] >> simp[]) >>
  qhdtm_x_assum `inl_site_boundary`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  rename1 `EVERY (fn_ptr_ok ptrs) C.ctx_functions` >>
  Cases_on `i.inst_opcode = MLOAD`
  >- (irule inl_advance_mload_effect >> simp[] >>
      qexistsl_tac [`B`,`dyn_floor C vs`,`owner::MAP (\u. u.of_owner) U`] >>
      simp[inl_fit_geometry_empty_cache]) >>
  Cases_on `MEM i.inst_opcode [MSTORE;MCOPY;MSTORE8;CALLDATACOPY;CODECOPY;
                              RETURNDATACOPY;DLOADBYTES;EXTCODECOPY]`
  >- (irule inl_fit_memory_write_effect >> simp[] >>
      qexistsl_tac [`B`,`C`,`U`,`n`,`stk`,`vs`] >>
      simp[inl_fit_geometry_empty_cache, inl_fit_floor_empty_cache] >>
      qexists_tac `ptrs` >> simp[]) >>
  Cases_on `MEM i.inst_opcode [SLOAD;SSTORE;TLOAD;TSTORE;ILOAD;ISTORE]`
  >- (irule inl_fit_storage_immutable_effect >> simp[] >>
      qexistsl_tac [`B`,`C`,`U`,`n`,`stk`,`vs`] >>
      simp[inl_fit_geometry_empty_cache, inl_fit_floor_empty_cache] >>
      qexists_tac `ptrs` >> simp[]) >>
  Cases_on `MEM i.inst_opcode [SHA3; LOG; CREATE; CREATE2; CALL; STATICCALL; DELEGATECALL]`
  >- (irule inl_fit_observed_request_effect >> simp[] >>
      qexistsl_tac [`B`,`C`,`U`,`n`,`stk`,`vs`] >>
      simp[inl_fit_geometry_empty_cache, inl_fit_floor_empty_cache] >>
      qexists_tac `ptrs` >> simp[]) >>
  `inl_available f.if_var s a.ia_state` by
    (qpat_assum `EVERY _ (f::fs)` (mp_tac o SIMP_RULE bool_ss [EVERY_DEF]) >> simp[]) >>
  irule inl_fit_scalar_effect >> simp[] >>
  conj_tac >-
    (mp_tac (Q.SPEC `i.inst_opcode` (GEN_ALL inl_fit_ordinary_opcode_cases)) >>
     asm_rewrite_tac[] >> fs[MEM] >> metis_tac[]) >>
  qexistsl_tac [`B`,`C`,`U`,`n`,`stk`,`vs`] >>
  simp[inl_fit_geometry_empty_cache, inl_fit_floor_empty_cache] >>
  qexists_tac `ptrs` >> simp[]
QED

Triviality inl_fit_ordinary_effect:
  inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\ o1_run_state_ok vs /\
  (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) /\
  wf_function fn /\ inst_wf i /\ inst_shape_ok i /\ opaque_use_ok fn /\ active_inst fn i s /\
  ~is_terminator i.inst_opcode /\ pre_fmp_opcode i.inst_opcode /\
  ~MEM i.inst_opcode [INVOKE;PHI;ALLOCA;DALLOCA;MEMTOP;OFFSET] /\
  step_inst_base i s = OK post ==>
  (a.ia_inst.inst_opcode = i.inst_opcode \/ fs <> [] /\ a.ia_inst.inst_opcode = ASSIGN) /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i
    (OK post) (step_inst_base a.ia_inst a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `is_param_opcode i.inst_opcode`
  >- (qhdtm_x_assum `inl_fit_at` (strip_assume_tac o PURE_REWRITE_RULE [inl_fit_at_def]) >>
      Cases_on `fs`
      >- (drule_all inl_fit_retained_param_effect >> simp[inl_effect_outputs_def]) >>
      drule inl_fit_cloned_param_effect >> simp[] >>
      disch_then (qspecl_then [`ist'`,`ist`,`id`] mp_tac) >> simp[]) >>
  drule_all inl_fit_ordinary_mapped_effect >> simp[]
QED

(* A cloned parameter executes ASSIGN, so replay uses the clone PC theorem
   without the same-opcode requirement of inl_fit_value_next_position. *)
Triviality inl_fit_ordinary_clone_position:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f fs a /\ fs <> [] /\
  active_inst f.if_fn i f.if_state /\
  ~is_terminator i.inst_opcode /\ ~is_terminator a.ia_inst.inst_opcode /\
  step_inst fuel C i f.if_state = OK post /\
  step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
  active_inst f.if_fn next (post with vs_inst_idx := SUC f.if_state.vs_inst_idx) ==>
  ?a'. inl_at_activation vs C' a' /\
    inl_site_frame_position site
      (f with if_state := post with vs_inst_idx := SUC f.if_state.vs_inst_idx) fs a' /\
    a'.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry
Proof
  Cases_on `fs` >> simp[inl_site_frame_position_def, inl_at_activation_def] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `MEM f.if_state.vs_current_bb (fn_labels site.site_callee)` by
    (qpat_assum `active_inst _ i _` (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
     simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  fs[inl_site_layout_def, LET_THM] >>
  rename1 `oEL b site.site_caller.fn_blocks = SOME site.site_block` >>
  `(EL site.site_index site.site_block.bb_instructions).inst_opcode = INVOKE /\
    site.site_index < LENGTH site.site_block.bb_instructions` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `~MEM a.ia_state.vs_current_bb (fn_labels site.site_caller) /\
    a.ia_state.vs_current_bb <> site.site_return` by
    (qpat_assum `!l. MEM l (fn_labels site.site_callee) ==> _`
       (drule_then strip_assume_tac) >> metis_tac[inl_clone_pc_def]) >>
  `?j. execution_prefix C' site.site_target a.ia_entry j
         (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx) /\
       inl_clone_pc site.site_prefix (post with vs_inst_idx := SUC f.if_state.vs_inst_idx)
         (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx)` by
    (irule inl_site_clone_next >> simp[] >>
     conj_tac >- (qexistsl_tac [`C`,`fuel`,`i`] >> simp[]) >>
     conj_tac >- (qexistsl_tac [`b`,`site.site_callee`,`site.site_caller`,
       `site.site_index`,`ist`,`ist'`,`next`,`id`,`site.site_block`] >> simp[] >> metis_tac[]) >>
     qexistsl_tac [`0`,`a.ia_inst`] >> simp[]) >>
  qexists_tac `a with <|ia_inst := j; ia_state := tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx|>` >>
  simp[] >> metis_tac[]
QED

(* Use the source constructor on this packet's annotation, not an
   independently existential occurrence witness. *)
Triviality inl_fit_ordinary_source_advance:
  guarded_frame_reachable vs C stk PG G tn fn i s /\
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DALLOCA /\
  active_inst fn i s /\ active_inst fn next (post with vs_inst_idx := SUC s.vs_inst_idx) /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  step_inst fuel C i s = OK post ==>
  guarded_frame_reachable vs C stk PG (step_prov PG G i post)
    (step_taint i s post tn) fn next (post with vs_inst_idx := SUC s.vs_inst_idx) /\
  occ_frame_reachable vs C stk PG (step_prov PG G i post)
    (step_taint i s post tn) fn next (post with vs_inst_idx := SUC s.vs_inst_idx)
    n owner U B HP (occurrence_step owner HP H i post) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP
    (occurrence_step owner HP H i post) stk PG (step_prov PG G i post)
    (post with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_allocation_fits vs C i s` by simp[inliner_allocation_fits_def,dalloca_no_wrap_def] >>
  conj_tac >- (drule_all guarded_frame_reachable_next >> simp[]) >>
  conj_tac >- (drule_all occ_frame_reachable_next >> simp[occurrence_sites_step_def]) >>
  `frame_reachable vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  `(i.inst_opcode = ADD \/ i.inst_opcode = SUB) ==>
    !p q. i.inst_operands = [p;q] ==> op_prov G p = NONE \/ op_prov G q = NONE` by
    (rpt strip_tac >> `MEM i.inst_opcode [ADD;SUB]` by simp[] >>
     drule_all inl_fit_affine_prov >> simp[DISJ_COMM]) >>
  drule occurrence_annotation_next >>
  disch_then (qspecl_then [`post`,`i`,`SUC s.vs_inst_idx`,`fuel`,`C`] mp_tac) >>
  simp[occurrence_sites_step_def] >> metis_tac[]
QED

Triviality inl_fit_ordinary_position:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f fs a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  ~is_terminator i.inst_opcode /\ ~is_terminator a.ia_inst.inst_opcode /\
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI /\
  (a.ia_inst.inst_opcode = i.inst_opcode \/ fs <> []) /\
  step_inst fuel C i f.if_state = OK post /\
  step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
  active_inst f.if_fn next (post with vs_inst_idx := SUC f.if_state.vs_inst_idx) ==>
  ?a'. inl_at_activation vs C' a' /\
    inl_site_frame_position site
      (f with if_state := post with vs_inst_idx := SUC f.if_state.vs_inst_idx) fs a' /\
    a'.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `a.ia_inst.inst_opcode = i.inst_opcode`
  >- (`fs = [] ==> a.ia_inst = i` by
        (disch_then SUBST_ALL_TAC >> drule_all inl_site_replay_retained_code >> simp[]) >>
      drule_all inl_fit_value_next_position >> simp[]) >>
  `fs <> []` by fs[] >>
  drule_all inl_fit_ordinary_clone_position >> simp[]
QED

Triviality inl_fit_ordinary_next_at:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\ o1_run_state_ok vs /\
  inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DALLOCA /\
  (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?f' a'. inl_fit_at vs C C' lo D site q'
            n owner U B HP (occurrence_step owner HP H i post) f' fs a' suspended sites dyn /\
          a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
          a'.ia_state.vs_params = a.ia_state.vs_params
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qhdtm_assum `inl_fit_at` (strip_assume_tac o PURE_REWRITE_RULE [inl_fit_at_def]) >>
  `inliner_shape_ok C /\ fmp_free_ctx C /\ inliner_site_fresh C ist /\
   (?P. EVERY (fn_ptr_ok P) C.ctx_functions)` by
    (qhdtm_x_assum `inliner_guarded_site_inv`
       (strip_assume_tac o PURE_REWRITE_RULE [inliner_guarded_site_inv_def]) >>
     simp[] >> rename1 `EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn)) _` >>
     qexists_tac `P` >> fs[EVERY_MEM]) >>
  `raw_reachable vs C fn i s` by
    (`EVERY wf_function C.ctx_functions` by fs[functionInlinerContractTheory.inliner_shape_ok_def, LET_THM] >>
     qhdtm_assum `inl_site_boundary`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
     metis_tac[occ_frame_reachable_projection, frameRawProjectionTheory.frame_reachable_raw]) >>
  drule_all inl_fit_ordinary_source_syntax >> strip_tac >>
  `~MEM i.inst_opcode [INVOKE;PHI;ALLOCA;DALLOCA;MEMTOP;OFFSET]` by simp[MEM] >>
  qhdtm_assum `joint_transition` (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  rename1 `active_inst fn next (post with vs_inst_idx := SUC s.vs_inst_idx)` >>
  qhdtm_assum `inl_site_boundary` (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  drule_all inl_fit_ordinary_source_advance >> strip_tac >>
  drule_all inl_fit_ordinary_effect >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?tp. step_inst_base a.ia_inst a.ia_state = OK tp` by fs[inl_effect_result_def] >>
  `~MEM i.inst_opcode [PHI;INVOKE;DALLOCA;SETFMP;DRET] /\
   ~MEM a.ia_inst.inst_opcode [PHI;INVOKE;DALLOCA;SETFMP;DRET] /\
   ~is_terminator a.ia_inst.inst_opcode` by
    (qpat_x_assum `a.ia_inst.inst_opcode = _ \/ _` strip_assume_tac >>
     fs[pre_fmp_opcode_def, is_terminator_def, MEM]) >>
  `step_inst 0 C' a.ia_inst a.ia_state = OK tp` by fs[step_inst_non_invoke, MEM] >>
  `?na. inl_at_activation vs C' na /\
        inl_site_frame_position site (f with if_state := post with vs_inst_idx := SUC s.vs_inst_idx) fs na /\
        na.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
        na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry` by
    (qpat_assum `f.if_state = s` (SUBST1_TAC o SYM) >>
     irule inl_fit_ordinary_position >> simp[] >>
     conj_tac >- (qexists_tac `next` >> simp[]) >>
     qexistsl_tac [`C`,`fuel`,`i`,`id`,`ist`,`ist'`] >> simp[] >> metis_tac[]) >>
  qabbrev_tac `f' = f with <| if_state := post with vs_inst_idx := SUC s.vs_inst_idx;
       if_occ := occurrence_step owner HP H i post; if_prov := step_prov PG G i post;
       if_tvar := (step_taint i s post tn).t_var |>` >>
  `inl_site_frame_position site f' fs na` by
    (qpat_x_assum `f.if_fn = fn` kall_tac >>
     qpat_x_assum `inl_site_frame_position site (f with if_state := _) fs na` mp_tac >>
     Cases_on `fs` >> simp[inl_site_frame_position_def, Abbr`f'`]) >>
  `inst_wf a.ia_inst` by (drule_all inl_fit_boundary_target_wf >> simp[]) >>
  `na = a with <|ia_inst := na.ia_inst; ia_state := tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx|>` by
    simp[inl_activation_component_equality] >>
  qpat_assum `step_inst_base a.ia_inst a.ia_state = OK tp` (fn th =>
    qhdtm_assum `inl_effect_result` (assume_tac o REWRITE_RULE [th])) >>
  qpat_assum `Abbrev _` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all inl_fit_ordinary_finish_at >> strip_tac >>
  qpat_x_assum `na = a with <|ia_inst := na.ia_inst; ia_state := _|>` kall_tac >>
  `tp.vs_params = a.ia_state.vs_params` by metis_tac[step_preserves_params] >>
  qexistsl_tac [`f'`,`na`] >>
  qpat_x_assum `q' = _` SUBST1_TAC >> pure_rewrite_tac[inl_fit_at_def] >>
  conj_tac >- (first_assum MATCH_ACCEPT_TAC) >>
  asm_rewrite_tac[] >> simp[]
QED

Theorem inl_fit_live_ordinary_next:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\ o1_run_state_ok vs /\
  inl_fit_live vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h) /\
  i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DALLOCA /\
  (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  inl_fit_live vs C C' lo D site q'
Proof
  pure_rewrite_tac[inl_fit_live_def] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?n owner U B HP H f fs a suspended sites dyn. _` strip_assume_tac >>
  `inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn` by simp[inl_fit_at_def] >>
  drule_all inl_fit_ordinary_next_at >> strip_tac >>
  Cases_on `q'` >> fs[inl_fit_at_def,inl_fit_live_def] >>
  qexistsl_tac [`n`,`owner`,`U`,`B`,`HP`,`occurrence_step owner HP H i post`,
                `f'`,`fs`,`a'`,`suspended`,`sites`,`dyn`] >> simp[]
QED

Theorem inl_fit_live_history_ordinary_next:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\ o1_run_state_ok vs /\
  inl_fit_live_history vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h) /\
  i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DALLOCA /\
  (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  inl_fit_live_history vs C C' lo D site q'
Proof
  pure_rewrite_tac[inl_fit_live_history_def] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?n owner U B HP H f fs a suspended sites dyn. _` strip_assume_tac >>
  rename1 `inl_fit_history vs C C' lo D site a fs suspended stk U sites dyn` >>
  drule_all inl_fit_ordinary_next_at >> strip_tac >>
  qhdtm_x_assum `joint_transition`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  pure_rewrite_tac[inl_fit_live_history_def] >>
  qexistsl_tac [`n`,`owner`,`U`,`B`,`HP`,`occurrence_step owner HP H i post`,
                `f'`,`fs`,`a'`,`suspended`,`sites`,`dyn`] >>
  asm_rewrite_tac[] >> irule inl_fit_history_advance >>
  qexistsl_tac [`a`,`dyn`,`sites`] >> simp[SUBMAP_REFL]
QED
