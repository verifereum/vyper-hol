Theory functionInlinerSiteReachCloneRestore
Ancestors
  functionInlinerSiteReplayReturnBind
  functionInlinerSiteReplayReturnFrames
  functionInlinerSiteReachSync functionInlinerSiteReachCalls
  functionInlinerSiteReachFrameFmp
  functionInlinerSiteReachCloneAllocas functionInlinerSiteCall
  functionInlinerSiteRun functionInlinerSiteRel functionInlinerSiteGuard
  o1PassContract o1LowerDloadShared o1LowerDloadJointRestore ptrDiscipline
  reachableNonhalted unitTransformDefs pred_set
  functionInlinerSiteReachCallOrigin venomExecSemantics venomState finite_map sorting words list
  functionInlinerSiteReachCloneLedger functionInlinerSiteReachSavedLedger
  functionInlinerSiteReachSavedTransport o1LowerDloadOccurrence rich_list
  functionInlinerSiteShape functionInlinerContract contextCodegenRel venomInst

Theorem inl_reach_clone_restore:
  inl_site_layout C C' id ist ist' site /\ o1_run_state_ok vs /\ fmp_free_ctx C /\
  inl_reach_aligned vs C C' lo D site s first w /\ w.rw_coframes = [g] /\
  s.rc_stack = cf::stk /\ w.rw_occ_stack = ofr::U /\
  ret.iret_adopt_fmp = NONE /\ ALL_DISTINCT cf.cf_inst.inst_outputs /\
  ~first.rc_state.vs_halted /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values (merge_callee_state cf.cf_state s.rc_state) = SOME sp /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values first.rc_state = SOME tp ==>
  inl_R lo D (inl_reach_return_cursor s cf stk ti sp).rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site) [(inl_reach_return_frame g cf.cf_inst.inst_outputs (inl_reach_return_cursor s cf stk ti sp).rc_state)] (jump_to site.site_return tp) /\
  inl_site_frame_position site (inl_reach_return_frame g cf.cf_inst.inst_outputs (inl_reach_return_cursor s cf stk ti sp).rc_state) [] (w.rw_activation with <|ia_inst := ti; ia_state := (jump_to site.site_return tp)|>)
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
  drule inl_replay_reachable_env >> simp[] >> strip_tac >>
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
     fs[inl_replay_env_def, adopt_return_fmp_def] >>
     qexistsl_tac [`w.rw_frame`,`ret`,`first.rc_state`,`ret.iret_values`] >> simp[]) >>
  simp[LET_THM, inl_reach_return_cursor_def, inl_reach_return_frame_def] >>
  conj_tac >-
    (qpat_x_assum `inl_R _ _ _ _ _ _ [inl_reach_return_frame _ _ _] _` mp_tac >>
     simp[inl_R_def, inl_vars_agree_def, inl_frontier_def, inl_paid_allocas_def,
          inl_reach_return_frame_def, ld_shared_agree_def, lookup_var_def, jump_to_def] >>
     strip_tac >> gvs[]) >>
  drule_all inl_replay_bind_fields >>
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
    metis_tac[inl_replay_bind_fields] >>
  `tp.vs_params = first.vs_params /\ tp.vs_fmp = first.vs_fmp` by
    (qpat_assum `bind_outputs outs vals first = SOME tp` (mp_tac o MATCH_MP ld_bind_outputs_vars_only) >>
     disch_then (fn th => PURE_ONCE_REWRITE_TAC[th]) >> simp[]) >>
  conj_tac >-
    fs[inl_available_def, next_inst_def, jump_to_def, lookup_var_def] >>
  simp[jump_to_def, inl_dynamic_geometry_def] >>
  fs[inl_dynamic_geometry_def] >> metis_tac[FLOOKUP_SUBMAP]
QED

(* A synthetic caller stores the physical tail at its exact pre-clone maps.
   The annotations of those saved rows do not depend on the live maps. *)
Definition inl_reach_clone_rollback_tail_def:
  (inl_reach_clone_rollback_tail vs C C' lo D site s t w L NONE <=>
    w.rw_coframes = []) /\
  (inl_reach_clone_rollback_tail vs C C' lo D site s t w L (SOME (p,z,v)) <=>
    inl_reach_clone_snapshot vs C C' lo D site s t w (p,z,v) /\
    inl_reach_saved_ledger vs C C' lo D site p.rc_stack v.rw_occ_stack
      v.rw_suspended z.rc_stack v.rw_sites v.rw_dyn L)
End

Definition inl_reach_clone_annotations_def:
  (inl_reach_clone_annotations vs C C' lo D site [] A <=> A = []) /\
  (inl_reach_clone_annotations vs C C' lo D site ((p,q,v)::L) A <=>
    ?snap A0. A = snap::A0 /\
      inl_reach_clone_rollback_tail vs C C' lo D site p q v L snap /\
      inl_reach_clone_annotations vs C C' lo D site L A0)
Termination
  WF_REL_TAC `measure (\(vs,C,C',lo,D,site,L,A). LENGTH L)` >> simp[]
End

(* The base ledger ties the saved cursors to their physical stack entries;
   the parallel annotations attach to those same cursors. The same suffix
   annotations accompany each rollback tail, without reindexing any row. *)

Definition inl_reach_clone_rows_def:
  inl_reach_clone_rows vs C C' lo D site stk U susp tstk sites dyn L A <=>
    inl_reach_saved_ledger vs C C' lo D site stk U susp tstk sites dyn L /\
    inl_reach_clone_annotations vs C C' lo D site L A
End

Definition inl_reach_live_clone_ledger_def:
  inl_reach_live_clone_ledger vs C C' lo D site s t w L A snap <=>
    inl_reach_clone_rows vs C C' lo D site
      (DROP (LENGTH w.rw_coframes) s.rc_stack)
      (DROP (LENGTH w.rw_coframes) w.rw_occ_stack)
      w.rw_suspended t.rc_stack w.rw_sites w.rw_dyn L A /\
    inl_reach_clone_rollback_tail vs C C' lo D site s t w L snap
End

Theorem inl_reach_clone_ledger_view:
  inl_reach_live_clone_ledger vs C C' lo D site s t w L A snap ==>
  inl_reach_saved_ledger vs C C' lo D site
    (DROP (LENGTH w.rw_coframes) s.rc_stack)
    (DROP (LENGTH w.rw_coframes) w.rw_occ_stack)
    w.rw_suspended t.rc_stack w.rw_sites w.rw_dyn L /\
  ((snap = NONE /\ w.rw_coframes = []) \/
   ?p z v. snap = SOME (p,z,v) /\
     inl_reach_clone_snapshot vs C C' lo D site s t w (p,z,v) /\
     inl_reach_clone_rows vs C C' lo D site p.rc_stack v.rw_occ_stack
       v.rw_suspended z.rc_stack v.rw_sites v.rw_dyn L A)
Proof
  Cases_on `snap` >- simp[inl_reach_live_clone_ledger_def,
    inl_reach_clone_rows_def, inl_reach_clone_rollback_tail_def] >>
  rename1 `SOME h` >> PairCases_on `h` >>
  simp[inl_reach_live_clone_ledger_def, inl_reach_clone_rows_def,
       inl_reach_clone_rollback_tail_def]
QED

(* An entry block of the replaced function still belongs to the original
   caller's namespace, so the entry pair cannot already be inside a clone. *)

Theorem inl_reach_entry_no_coframes:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  inl_reach_aligned vs C C' lo D site s t w /\
  fn_entry_label t.rc_fn = SOME t.rc_state.vs_current_bb ==>
  w.rw_coframes = []
Proof
  strip_tac >> Cases_on `w.rw_coframes` >> simp[] >>
  `fn_entry_label site.site_target = fn_entry_label site.site_caller` by
    (fs[inl_site_layout_def, inliner_guarded_site_inv_def, LET_THM] >>
     drule_all inline_one_site_cfg_transport >> simp[]) >>
  `t.rc_fn = site.site_target /\ s.rc_fn = site.site_callee /\
   t.rc_state.vs_current_bb = STRCAT site.site_prefix s.rc_state.vs_current_bb /\
   inl_reach_active s` by
    (fs[inl_reach_aligned_def, inl_site_boundary_def,
        inl_site_frame_position_def, inl_clone_pc_def] >> metis_tac[]) >>
  `MEM t.rc_state.vs_current_bb (fn_labels site.site_caller)` by
    (Cases_on `site.site_caller.fn_blocks` >>
     fs[fn_labels_def, fn_entry_label_def, entry_block_def]) >>
  `MEM s.rc_state.vs_current_bb (fn_labels site.site_callee)` by
    (fs[inl_reach_active_def, active_inst_def, fn_labels_def] >> metis_tac[MEM_MAP]) >>
  fs[inl_site_layout_def, LET_THM] >> metis_tac[]
QED

Theorem inl_reach_clone_ledger_initial:
  inl_reach_saved_ledger vs C C' lo D site
    (DROP (LENGTH w.rw_coframes) s.rc_stack)
    (DROP (LENGTH w.rw_coframes) w.rw_occ_stack)
    w.rw_suspended t.rc_stack w.rw_sites w.rw_dyn [] /\
  w.rw_coframes = [] ==>
  inl_reach_live_clone_ledger vs C C' lo D site s t w [] [] NONE
Proof
  simp[inl_reach_live_clone_ledger_def, inl_reach_clone_rows_def,
       inl_reach_clone_rollback_tail_def, inl_reach_clone_annotations_def]
QED

(* Synthetic entry installs a live snapshot, not another physical row. *)

Theorem inl_reach_clone_ledger_enter:
  inl_reach_live_clone_ledger vs C C' lo D site p z v L A NONE /\
  inl_reach_clone_snapshot vs C C' lo D site s t w (p,z,v) /\
  w.rw_sites = v.rw_sites /\ w.rw_dyn = v.rw_dyn ==>
  inl_reach_live_clone_ledger vs C C' lo D site s t w L A (SOME (p,z,v))
Proof
  simp[inl_reach_live_clone_ledger_def, inl_reach_clone_rollback_tail_def,
       inl_reach_clone_rows_def] >> strip_tac >>
  `s.rc_stack = inl_reach_call_frame p::p.rc_stack /\
   w.rw_occ_stack = inl_reach_call_occ v::v.rw_occ_stack /\
   w.rw_suspended = v.rw_suspended /\ t.rc_stack = z.rc_stack /\
   w.rw_coframes = [v.rw_frame]` by fs[inl_reach_clone_snapshot_def] >>
  gvs[]
QED

Theorem inl_reach_clone_rollback_tail_advance[local]:
  inl_reach_clone_rollback_tail vs C C' lo D site s t w L snap /\
  w'.rw_coframes = w.rw_coframes /\ s'.rc_stack = s.rc_stack /\
  w'.rw_occ_stack = w.rw_occ_stack /\ w'.rw_suspended = w.rw_suspended /\
  t'.rc_stack = t.rc_stack /\ w'.rw_activation.ia_fn = w.rw_activation.ia_fn /\
  w'.rw_activation.ia_entry = w.rw_activation.ia_entry /\
  t'.rc_params = t.rc_params /\ t'.rc_state.vs_params = t.rc_state.vs_params /\
  w2n t.rc_state.vs_fmp <= w2n t'.rc_state.vs_fmp /\
  DRESTRICT w'.rw_sites {id | FST id <> w'.rw_owner} =
    DRESTRICT w.rw_sites {id | FST id <> w.rw_owner} /\
  w.rw_dyn SUBMAP w'.rw_dyn ==>
  inl_reach_clone_rollback_tail vs C C' lo D site s' t' w' L snap
Proof
  Cases_on `snap` >- simp[inl_reach_clone_rollback_tail_def] >>
  rename1 `SOME h` >> PairCases_on `h` >>
  simp[inl_reach_clone_rollback_tail_def] >> strip_tac >> simp[] >>
  irule inl_reach_clone_snapshot_advance >> simp[] >>
  reverse conj_tac >- (qexistsl_tac [`s`,`t`,`w`] >> simp[]) >>
  fs[inl_reach_clone_snapshot_def] >> metis_tac[SUBMAP_TRANS]
QED

Theorem inl_reach_clone_saved_projection[local]:
  inl_reach_aligned vs C C' lo D site s t w ==>
  !n. DRESTRICT (DRESTRICT w.rw_sites {id | FST id <> w.rw_owner})
    {id | MEM (FST id) (MAP (\u. u.of_owner) (DROP n w.rw_occ_stack))} =
  DRESTRICT w.rw_sites
    {id | MEM (FST id) (MAP (\u. u.of_owner) (DROP n w.rw_occ_stack))}
Proof
  strip_tac >> qx_gen_tac `n` >>
  `~MEM w.rw_owner (MAP (\u. u.of_owner) w.rw_occ_stack)` by
    fs[inl_reach_aligned_def, occurrence_annotation_ok_def] >>
  `~MEM w.rw_owner (MAP (\u. u.of_owner) (DROP n w.rw_occ_stack))` by
    (simp[MAP_DROP] >> metis_tac[MEM_DROP_IMP]) >>
  metis_tac[inl_reach_saved_site_projection]
QED

Theorem inl_reach_clone_ledger_advance:
  inl_reach_live_clone_ledger vs C C' lo D site s t w L A snap /\
  inl_reach_aligned vs C C' lo D site s t w /\
  inl_reach_aligned vs C C' lo D site s' t' w' /\
  w'.rw_coframes = w.rw_coframes /\ s'.rc_stack = s.rc_stack /\
  w'.rw_occ_stack = w.rw_occ_stack /\ w'.rw_suspended = w.rw_suspended /\
  t'.rc_stack = t.rc_stack /\ w'.rw_activation.ia_fn = w.rw_activation.ia_fn /\
  w'.rw_activation.ia_entry = w.rw_activation.ia_entry /\
  t'.rc_params = t.rc_params /\ t'.rc_state.vs_params = t.rc_state.vs_params /\
  w2n t.rc_state.vs_fmp <= w2n t'.rc_state.vs_fmp /\
  DRESTRICT w'.rw_sites {id | FST id <> w'.rw_owner} =
    DRESTRICT w.rw_sites {id | FST id <> w.rw_owner} /\
  w.rw_dyn SUBMAP w'.rw_dyn ==>
  inl_reach_live_clone_ledger vs C C' lo D site s' t' w' L A snap
Proof
  simp[inl_reach_live_clone_ledger_def, inl_reach_clone_rows_def] >> strip_tac >>
  `DRESTRICT w'.rw_sites
     {id | MEM (FST id) (MAP (\u. u.of_owner) (DROP (LENGTH w.rw_coframes) w.rw_occ_stack))} =
   DRESTRICT w.rw_sites
     {id | MEM (FST id) (MAP (\u. u.of_owner) (DROP (LENGTH w.rw_coframes) w.rw_occ_stack))}` by
    (qpat_assum `inl_reach_aligned _ _ _ _ _ _ s t w`
       (assume_tac o MATCH_MP inl_reach_clone_saved_projection) >>
     qpat_assum `inl_reach_aligned _ _ _ _ _ _ s' t' w'`
       (assume_tac o MATCH_MP inl_reach_clone_saved_projection) >>
     metis_tac[]) >>
  conj_tac >-
    (irule inl_reach_saved_ledger_advance >> simp[] >>
     reverse conj_tac >- (qexistsl_tac [`w.rw_dyn`,`w.rw_sites`] >> simp[]) >>
     Cases_on `L` >- simp[] >> rename1 `h::L0` >> PairCases_on `h` >>
     fs[inl_reach_saved_ledger_def] >> metis_tac[SUBMAP_TRANS]) >>
  metis_tac[inl_reach_clone_rollback_tail_advance]
QED

(* The selector and the base saved-ledger push have already certified the
   exact new physical row. Move the current annotation into that row. *)

Theorem inl_reach_clone_ledger_push:
  inl_reach_live_clone_ledger vs C C' lo D site p q v L A snap /\
  w'.rw_coframes = [] /\
  inl_reach_saved_ledger vs C C' lo D site s'.rc_stack w'.rw_occ_stack
    w'.rw_suspended t'.rc_stack w'.rw_sites w'.rw_dyn ((p,q,v)::L) ==>
  inl_reach_live_clone_ledger vs C C' lo D site s' t' w'
    ((p,q,v)::L) (snap::A) NONE
Proof
  simp[inl_reach_live_clone_ledger_def, inl_reach_clone_rows_def,
       inl_reach_clone_rollback_tail_def, inl_reach_clone_annotations_def] >>
  metis_tac[]
QED

(* Use only the first saved row. In particular neither the popped child's
   live annotation nor another saved caller can supply this snapshot. *)

Theorem inl_reach_clone_ledger_pop:
  inl_reach_live_clone_ledger vs C C' lo D site s t w ((p,q,v)::L) A live /\
  s'.rc_stack = p.rc_stack /\ w'.rw_occ_stack = v.rw_occ_stack /\
  w'.rw_coframes = v.rw_coframes /\ w'.rw_suspended = v.rw_suspended /\
  t'.rc_stack = q.rc_stack /\ w'.rw_activation.ia_fn = v.rw_activation.ia_fn /\
  w'.rw_activation.ia_entry = v.rw_activation.ia_entry /\
  t'.rc_params = q.rc_params /\ t'.rc_state.vs_params = q.rc_state.vs_params /\
  w2n q.rc_state.vs_fmp <= w2n t'.rc_state.vs_fmp /\
  w'.rw_owner = v.rw_owner /\ w'.rw_sites = v.rw_sites /\ w'.rw_dyn = v.rw_dyn ==>
  ?snap A0. A = snap::A0 /\
    inl_reach_live_clone_ledger vs C C' lo D site s' t' w' L A0 snap
Proof
  simp[inl_reach_live_clone_ledger_def, inl_reach_clone_rows_def,
       inl_reach_clone_annotations_def] >> strip_tac >>
  qexistsl_tac [`snap`,`A0`] >> simp[] >>
  conj_tac >- fs[inl_reach_saved_ledger_def] >>
  irule inl_reach_clone_rollback_tail_advance >> simp[] >>
  qexistsl_tac [`p`,`q`,`v`] >> simp[SUBMAP_REFL]
QED

Theorem inl_reach_clone_ledger_rollback:
  inl_reach_live_clone_ledger vs C C' lo D site s t w L A (SOME (p,z,v)) /\
  q.rc_stack = p.rc_stack /\ u.rc_stack = z.rc_stack ==>
  inl_reach_live_clone_ledger vs C C' lo D site q u
    (inl_reach_clone_resumed w v outs q a) L A NONE
Proof
  simp[inl_reach_live_clone_ledger_def, inl_reach_clone_rows_def,
       inl_reach_clone_rollback_tail_def, inl_reach_clone_resumed_def] >>
  strip_tac >> fs[inl_reach_clone_snapshot_def] >> metis_tac[]
QED
