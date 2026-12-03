Theory functionInlinerSiteReplayPrefix
Ancestors
  functionInlinerSiteReplayCallReturn functionInlinerSiteReplayResume
  functionInlinerSiteRun frameSelectedDecoration frameDecoratedEndpoints
  frameFiniteJointDecoration frameJointTransition o1LowerDloadOccurrence
  arithmetic list combin

(* Replay only the selected remainder of the original path.  The ordinary
   and block handoff sees its absolute edge, not a newly selected trace. *)
Theorem inl_site_replay_selected_prefix:
  let BR = \p n owner U B HP H f fs a ss sites dyn.
    inl_site_boundary vs C C' lo D site p n owner U B HP H f fs a ss sites dyn /\
    inl_joint_resume vs C C' lo D site p U a fs ss sites dyn in
  let stop = base_idx + LENGTH w in
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\
  ~vs.vs_halted /\ mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs /\
  fmp_free_ctx C /\
  joint_initial vs C q0 /\ joint_segment C q0 path qe /\ decoration_finish C r qe /\
  selected_segment C q0 path base_idx q w qc /\
  (?n owner U B HP H f fs a ss sites dyn. BR q n owner U B HP H f fs a ss sites dyn) /\
  (!k p ev p' tail n owner U B HP H f fs a ss sites dyn.
    base_idx <= k /\ k < stop /\ k + LENGTH ((ev,p')::tail) = stop /\
    selected_segment C q0 path k p ((ev,p')::tail) qc /\
    k < LENGTH path /\ EL k (q0::MAP SND path) = p /\
    EL k (MAP FST path) = ev /\ EL (SUC k) (q0::MAP SND path) = p' /\
    joint_transition C p ev p' /\
    ((?fuel post. ev = SOME (OriginOrdinary fuel post)) \/
     (?fuel post. ev = SOME (OriginBlock fuel post))) /\
    BR p n owner U B HP H f fs a ss sites dyn /\
    (case p of JointConfig stk PG G tn fn i s oms om hs h =>
      occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s) ==>
    ?n' owner' U' B' HP' H' f' fs' a' ss' sites' dyn'.
      BR p' n' owner' U' B' HP' H' f' fs' a' ss' sites' dyn') ==>
  ?n' owner' U' B' HP' H' f' fs' a' ss' sites' dyn'.
    BR qc n' owner' U' B' HP' H' f' fs' a' ss' sites' dyn'
Proof
  simp_tac pure_ss [LET_FORALL_ELIM, S_ABS_R, C_THM, o_THM] >>
  qx_gen_tac `BR` >> disch_tac >> qx_gen_tac `stop` >> disch_tac >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `base_idx + LENGTH w = stop` by simp[Abbr `stop`] >>
  qpat_x_assum `Abbrev (stop = _)` kall_tac >>
  `!xs k p. base_idx <= k /\ k + LENGTH xs = stop /\
    selected_segment C q0 path k p xs qc /\
    (?n owner U B HP H f fs a ss sites dyn. BR p n owner U B HP H f fs a ss sites dyn) ==>
    ?n' owner' U' B' HP' H' f' fs' a' ss' sites' dyn'.
      BR qc n' owner' U' B' HP' H' f' fs' a' ss' sites' dyn'`
    suffices_by (disch_then (qspecl_then [`w`,`base_idx`,`q`] mp_tac) >> simp[]) >>
  qpat_x_assum `selected_segment C q0 path base_idx q w qc` kall_tac >>
  qpat_x_assum `?n owner U B HP H f fs a ss sites dyn. BR q n owner U B HP H f fs a ss sites dyn` kall_tac >>
  qpat_x_assum `base_idx + LENGTH w = stop` kall_tac >>
  Induct
  >- (rpt gen_tac >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
      `p = qc` by (qpat_assum `selected_segment _ _ _ _ _ [] _` mp_tac >>
                   pure_rewrite_tac[selected_segment_def, joint_segment_def] >>
                   strip_tac >> sym_tac >> first_assum ACCEPT_TAC) >>
      qpat_x_assum `p = qc` SUBST_ALL_TAC >> first_assum ACCEPT_TAC) >>
  qx_gen_tac `edge` >> PairCases_on `edge` >> rename1 `(ev,p')::xs` >>
  rpt gen_tac >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `joint_transition C p ev p' /\ joint_segment C p' xs qc` by
    (qpat_assum `selected_segment _ _ _ _ _ (_::_) _` mp_tac >>
     pure_rewrite_tac[selected_segment_def, joint_segment_def] >> strip_tac >> simp[]) >>
  drule_all (SIMP_RULE (srw_ss()) [GSYM ADD1, joint_segment_def]
    (Q.INST [`u` |-> `[]`, `qm` |-> `q`] selected_segment_edge)) >> strip_tac >>
  `k < stop /\ base_idx <= SUC k /\ SUC k + LENGTH xs = stop` by
    (qpat_x_assum `k + LENGTH (_::_) = stop` (mp_tac o REWRITE_RULE[LENGTH]) >>
     Omega.OMEGA_TAC) >>
  qpat_assum `!k p. _ ==> _` (qspecl_then [`SUC k`,`p'`] mp_tac) >>
  simp[] >> disch_then irule >>
  qpat_x_assum `?n owner U B HP H f fs a ss sites dyn. BR p n owner U B HP H f fs a ss sites dyn`
    strip_assume_tac >>
  `(case p of JointConfig stk PG G tn fn i s oms om hs h =>
    occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s)` by
    (Cases_on `p` >> simp[] >>
     qpat_x_assum `BR _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[Abbr `BR`, inl_site_boundary_def] >> strip_tac >>
     drule occ_frame_reachable_annotation >>
     disch_then (qspec_then `lo` mp_tac) >> simp[]) >>
  `((?fuel post. ev = SOME (OriginOrdinary fuel post)) \/
    (?fuel post. ev = SOME (OriginBlock fuel post))) \/
   (ev = NONE \/ ?fuel nm i t ret send post. ev = SOME (OriginResume fuel nm i t ret send post))`
    suffices_by
    (disch_then (DISJ_CASES_THEN assume_tac)
     >- (qpat_assum `!k p ev p' tail n owner U B HP H f fs a ss sites dyn. _ ==> _`
           (qspecl_then [`k`,`p`,`ev`,`p'`,`xs`] mp_tac) >>
         disch_then irule >> simp[] >>
         goal_assum (drule_at Any) >> goal_assum (drule_at Any) >> simp[]) >>
     qpat_x_assum `!k p ev p' tail n owner U B HP H f fs a ss sites dyn. _ ==> _` kall_tac >>
     Cases_on `p` >>
     qpat_x_assum `BR _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[Abbr `BR`, inl_joint_resume_def] >>
     disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
     qhdtm_x_assum `joint_config_CASE` (assume_tac o SIMP_RULE pure_ss [joint_config_case_def]) >>
     drule_all inl_site_replay_call_return >> strip_tac >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any) >> simp[]) >>
  drule joint_transition_label_cases >> metis_tac[]
QED
