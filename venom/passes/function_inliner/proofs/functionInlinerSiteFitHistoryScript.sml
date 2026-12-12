Theory functionInlinerSiteFitHistory
Ancestors
  functionInlinerSiteFitBoundary functionInlinerSiteRun functionInlinerSiteGuard
  frameJointTransition o1LowerDloadOccurrence o1LowerDloadJointRelation
  ptrDiscipline functionInlinerSiteInv functionInlinerSiteRel unitMemInv
  arithmetic finite_map pred_set list

(* One exact packet: the guarded execution, boundary and annotation all use
   the same source configuration and the same simulation witnesses. *)
Definition inl_fit_at_def:
  inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn <=>
    guarded_frame_reachable vs C stk PG G tn fn i s /\
    inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
      n owner U B HP H f fs a suspended sites dyn /\
    occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s
End

(* Each source caller is paired with its actual pre-call packet. A retained
   call suspends a target activation; a flat call shares that activation and
   must preserve its parameter vector as well as its function and entry. *)
Definition inl_fit_history_def:
  (inl_fit_history vs C C' lo D site a fs ss [] U sites dyn <=>
    fs = [] /\ ss = [] /\ U = []) /\
  (inl_fit_history vs C C' lo D site a fs ss (cf::stk) [] sites dyn <=> F) /\
  (inl_fit_history vs C C' lo D site a fs ss (cf::stk) (u::U) sites dyn <=>
    ?n B before oms om hs h f0 fs0 a0 ss0 sites0 dyn0.
      inl_fit_at vs C C' lo D site
        (JointConfig stk cf.cf_params cf.cf_prov before cf.cf_fn cf.cf_inst
           cf.cf_state oms om hs h)
        n u.of_owner U B u.of_params u.of_prov f0 fs0 a0 ss0 sites0 dyn0 /\
      before.t_var = cf.cf_tvar /\ inl_saved_frame f0 cf u /\
      sites0 = DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) (u::U))} /\
      dyn0 SUBMAP dyn /\
      inl_fit_history vs C C' lo D site a0 fs0 ss0 stk U sites0 dyn0 /\
      ((fs = [] /\ ss = (f0,fs0,a0)::ss0 /\ inl_target_call C' a0 a /\
        a0.ia_inst.inst_outputs = MAP f0.if_var cf.cf_inst.inst_outputs /\
        ~(fs0 = [] /\ f0.if_fn = site.site_caller /\
          f0.if_state.vs_current_bb = site.site_block.bb_label /\
          f0.if_state.vs_inst_idx = site.site_index)) \/
       (fs = [f0] /\ fs0 = [] /\ ss = ss0 /\
        a.ia_fn = a0.ia_fn /\ a.ia_entry = a0.ia_entry /\
        a.ia_state.vs_params = a0.ia_state.vs_params /\
        w2n a0.ia_state.vs_fmp <= w2n a.ia_state.vs_fmp)))
End

Definition inl_fit_live_history_def:
  inl_fit_live_history vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h) <=>
    ?n owner U B HP H f fs a ss sites dyn.
      inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
        n owner U B HP H f fs a ss sites dyn /\
      inl_fit_history vs C C' lo D site a fs ss stk U sites dyn
End

Theorem inl_fit_live_history_weak:
  inl_fit_live_history vs C C' lo D site q ==> inl_fit_live vs C C' lo D site q
Proof
  Cases_on `q` >> simp[inl_fit_live_history_def, inl_fit_at_def, inl_fit_live_def] >>
  metis_tac[]
QED

Theorem inl_fit_live_headroom:
  inl_fit_live_history vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h) /\
  inliner_headroom_ok vs C' /\ (ctx_has_dalloca C ==> ctx_has_dalloca C') ==>
  inliner_headroom_at C s
Proof
  strip_tac >> drule inl_fit_live_history_weak >>
  simp[inl_fit_live_def, inl_site_boundary_def] >> strip_tac >>
  `raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_at_activation_def] >>
     drule inl_pending_context_reachable >> metis_tac[]) >>
  `inliner_headroom_at C' a.ia_state` by
    (fs[inliner_headroom_ok_def, mem_inv_raw_reachable] >> metis_tac[]) >>
  `s.vs_alloca_next <= a.ia_state.vs_alloca_next /\
   w2n s.vs_fmp <= w2n a.ia_state.vs_fmp` by
    (qpat_x_assum `f.if_state = s` (SUBST1_TAC o SYM) >>
     fs[inl_R_def, LET_THM, inl_frontier_def] >>
     irule LESS_EQ_TRANS >> goal_assum (drule_at Any) >> simp[]) >>
  fs[inliner_headroom_at_def] >> metis_tac[LESS_EQ_LESS_TRANS]
QED

Theorem inl_fit_history_empty:
  inl_fit_history vs C C' lo D site a [] [] [] [] sites dyn
Proof
  simp[inl_fit_history_def]
QED

Triviality inl_fit_at_caller_support:
  inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a ss sites dyn ==>
  inl_saved_frame f
    <|cf_fn := fn; cf_inst := i; cf_state := s;
      cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|>
    <|of_owner := owner; of_prov := H; of_params := HP|> /\
  DRESTRICT sites {k | MEM (FST k) (owner::MAP (\u. u.of_owner) U)} = sites
Proof
  simp[inl_fit_at_def, inl_site_boundary_def, inl_saved_frame_def] >> strip_tac >>
  `!k. k IN FDOM sites ==> MEM (FST k) (owner::MAP (\u. u.of_owner) U)` by
    fs[ld_joint_geometry_def] >>
  simp[fmap_EXT, FDOM_DRESTRICT, DRESTRICT_DEF, EXTENSION] >>
  metis_tac[MEM]
QED

Theorem inl_fit_history_push_retained:
  inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a ss sites dyn /\
  inl_fit_history vs C C' lo D site a fs ss stk U sites dyn /\
  inl_target_call C' a b /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  ~(fs = [] /\ f.if_fn = site.site_caller /\
    f.if_state.vs_current_bb = site.site_block.bb_label /\
    f.if_state.vs_inst_idx = site.site_index) ==>
  inl_fit_history vs C C' lo D site b [] ((f,fs,a)::ss)
    (<|cf_fn := fn; cf_inst := i; cf_state := s;
      cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|> :: stk)
    (<|of_owner := owner; of_prov := H; of_params := HP|> :: U) sites dyn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule inl_fit_at_caller_support >> strip_tac >>
  pure_rewrite_tac[Once inl_fit_history_def] >>
  qexistsl_tac [`n`,`B`,`tn`,`oms`,`om`,`hs`,`h`,`f`,`fs`,`a`,`ss`,`sites`,`dyn`] >>
  fs[] >> metis_tac[]
QED

Theorem inl_fit_history_push_flat:
  inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f [] a ss sites dyn /\
  inl_fit_history vs C C' lo D site a [] ss stk U sites dyn /\
  b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
  b.ia_state.vs_params = a.ia_state.vs_params /\
  b.ia_state.vs_fmp = a.ia_state.vs_fmp ==>
  inl_fit_history vs C C' lo D site b [f] ss
    (<|cf_fn := fn; cf_inst := i; cf_state := s;
      cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|> :: stk)
    (<|of_owner := owner; of_prov := H; of_params := HP|> :: U) sites dyn
Proof
  strip_tac >> drule inl_fit_at_caller_support >> strip_tac >>
  pure_rewrite_tac[Once inl_fit_history_def] >>
  qexistsl_tac [`n`,`B`,`tn`,`oms`,`om`,`hs`,`h`,`f`,`[]`,`a`,`ss`,`sites`,`dyn`] >>
  fs[] >> metis_tac[]
QED

Triviality inl_fit_target_call_cong:
  inl_target_call C a b /\ b'.ia_fn = b.ia_fn /\ b'.ia_entry = b.ia_entry ==>
  inl_target_call C a b'
Proof
  simp[inl_target_call_def] >> metis_tac[]
QED

Theorem inl_fit_history_advance:
  inl_fit_history vs C C' lo D site a fs ss stk U sites dyn /\
  a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
  a'.ia_state.vs_params = a.ia_state.vs_params /\
  w2n a.ia_state.vs_fmp <= w2n a'.ia_state.vs_fmp /\
  DRESTRICT sites' {id | MEM (FST id) (MAP (\u. u.of_owner) U)} =
    DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) U)} /\
  dyn SUBMAP dyn' ==>
  inl_fit_history vs C C' lo D site a' fs ss stk U sites' dyn'
Proof
  Cases_on `stk` >- simp[inl_fit_history_def] >>
  Cases_on `U` >- simp[inl_fit_history_def] >>
  pure_rewrite_tac[inl_fit_history_def] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?n B before oms om hs h f0 fs0 a0 ss0 sites0 dyn0. _`
    (REPEAT_TCL CHOOSE_THEN (fn th => MAP_EVERY assume_tac (CONJUNCTS th))) >>
  qmatch_asmsub_rename_tac `JointConfig _ _ _ _ _ _ _ _ _ _ past` >>
  qexistsl_tac [`n`,`B`,`before`,`oms`,`om`,`hs`,`past`,`f0`,`fs0`,`a0`,`ss0`,`sites0`,`dyn0`] >>
  fs[] >> metis_tac[SUBMAP_TRANS, inl_fit_target_call_cong, arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem inl_fit_live_history_advance:
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q /\
  inl_fit_at vs C C' lo D site q n owner U B HP H f' fs a' ss sites' dyn' /\
  inl_fit_history vs C C' lo D site a fs ss stk U sites dyn /\
  a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
  a'.ia_state.vs_params = a.ia_state.vs_params /\
  w2n a.ia_state.vs_fmp <= w2n a'.ia_state.vs_fmp /\
  DRESTRICT sites' {id | MEM (FST id) (MAP (\u. u.of_owner) U)} =
    DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) U)} /\
  dyn SUBMAP dyn' ==>
  inl_fit_live_history vs C C' lo D site q
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qhdtm_x_assum `joint_transition`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  qpat_x_assum `q = _` SUBST_ALL_TAC >>
  pure_rewrite_tac[inl_fit_live_history_def] >>
  qexistsl_tac [`n`,`owner`,`U`,`B`,`HP`,`H`,`f'`,`fs`,`a'`,`ss`,`sites'`,`dyn'`] >>
  asm_rewrite_tac[] >> irule inl_fit_history_advance >>
  qexistsl_tac [`a`,`dyn`,`sites`] >> asm_rewrite_tac[]
QED

Theorem inl_fit_history_pop_retained:
  inl_fit_history vs C C' lo D site a [] ((f0,fs0,a0)::ss0)
    (cf::stk) (u::U) sites dyn ==>
  ?n B before oms om hs h sites0 dyn0.
    inl_fit_at vs C C' lo D site
      (JointConfig stk cf.cf_params cf.cf_prov before cf.cf_fn cf.cf_inst
         cf.cf_state oms om hs h)
      n u.of_owner U B u.of_params u.of_prov f0 fs0 a0 ss0 sites0 dyn0 /\
    before.t_var = cf.cf_tvar /\ inl_saved_frame f0 cf u /\
    sites0 = DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) (u::U))} /\
    dyn0 SUBMAP dyn /\
    inl_fit_history vs C C' lo D site a0 fs0 ss0 stk U sites0 dyn0 /\
    inl_target_call C' a0 a /\
    a0.ia_inst.inst_outputs = MAP f0.if_var cf.cf_inst.inst_outputs /\
    ~(fs0 = [] /\ f0.if_fn = site.site_caller /\
      f0.if_state.vs_current_bb = site.site_block.bb_label /\
      f0.if_state.vs_inst_idx = site.site_index)
Proof
  simp[Once inl_fit_history_def]
QED

Theorem inl_fit_history_pop_flat:
  inl_fit_history vs C C' lo D site a [f0] ss (cf::stk) (u::U) sites dyn ==>
  ?n B before oms om hs h a0 sites0 dyn0.
    inl_fit_at vs C C' lo D site
      (JointConfig stk cf.cf_params cf.cf_prov before cf.cf_fn cf.cf_inst
         cf.cf_state oms om hs h)
      n u.of_owner U B u.of_params u.of_prov f0 [] a0 ss sites0 dyn0 /\
    before.t_var = cf.cf_tvar /\ inl_saved_frame f0 cf u /\
    sites0 = DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) (u::U))} /\
    dyn0 SUBMAP dyn /\
    inl_fit_history vs C C' lo D site a0 [] ss stk U sites0 dyn0 /\
    a.ia_fn = a0.ia_fn /\ a.ia_entry = a0.ia_entry /\
    a.ia_state.vs_params = a0.ia_state.vs_params /\
    w2n a0.ia_state.vs_fmp <= w2n a.ia_state.vs_fmp
Proof
  simp[Once inl_fit_history_def]
QED
