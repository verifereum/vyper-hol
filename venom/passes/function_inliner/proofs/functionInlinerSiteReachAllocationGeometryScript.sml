Theory functionInlinerSiteReachAllocationGeometry
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteRel functionInlinerSiteRun functionInlinerSiteGuard
  o1LowerDloadOccurrence o1LowerDloadJointRelation o1LowerDloadJointGeometry
  frameOriginReachable frameOriginHistory frameActivationSeparation
  lowerDloadReachableFloor ptrDiscipline allocaCacheProps venomMemDefs
  finite_map list pred_set arithmetic words

Theorem inl_reach_alloc_cache_stack:
  guarded_frame_reachable vs C stk PG G tn fn i s /\ vs.vs_allocas = FEMPTY ==>
  frame_cache_separated stk s
Proof
  strip_tac >> drule guarded_frame_reachable_plain >>
  disch_then (strip_assume_tac o MATCH_MP frame_reachable_has_origins) >>
  drule origin_frame_has_joint_history >>
  metis_tac[joint_history_cache_separated]
QED

Theorem inl_reach_alloc_live_cache[local]:
  inl_R lo D tn sites dyn ids frames t /\ MEM f frames /\
  FLOOKUP f.if_state.vs_allocas aid = SOME (b,z) /\
  FLOOKUP sites' (f.if_owner,aid) = SOME (b,c,z) /\ sites SUBMAP sites' ==>
  FLOOKUP t.vs_allocas (f.if_alloca_id aid) = SOME (c,z) /\
  f.if_alloca_id aid IN inl_paid_allocas frames
Proof
  simp[inl_R_def, LET_THM, EVERY_MEM, inl_paid_allocas_def] >>
  strip_tac >> conj_tac
  >- (qpat_assum `!f. MEM f frames ==> _` drule >> strip_tac >>
      first_x_assum drule >> strip_tac >>
      fs[SUBMAP_FLOOKUP_EQN] >>
      `FLOOKUP sites' (f.if_owner,aid) = SOME (b,c',z)` by metis_tac[] >> gvs[]) >>
  qexistsl_tac [`f`,`aid`] >> fs[FLOOKUP_DEF]
QED

(* Locate an older site's two cache entries in the actual saved frames,
   including a target frame that represents two source activations. *)
Theorem inl_reach_alloc_saved_caches[local]:
  !susp stk U tstk child.
    inl_saved_activations vs C lo D site sites dyn child stk U susp /\
    inl_reach_saved sites dyn stk U susp tstk /\
    occurrence_saved_ok fl B U stk /\
    FLOOKUP sites (owner,aid) = SOME (b,c,z) /\
    FLOOKUP B (owner,aid) = SOME (b,z) /\ MEM owner (MAP (\u. u.of_owner) U) ==>
    (?cf. MEM cf stk /\ FLOOKUP cf.cf_state.vs_allocas aid = SOME (b,z)) /\
    (?tf tid. MEM tf tstk /\ FLOOKUP tf.cf_state.vs_allocas tid = SOME (c,z))
Proof
  Induct >> simp[inl_saved_activations_def, inl_reach_saved_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[inl_saved_activations_def, inl_reach_saved_def] >>
  strip_tac >> gvs[occurrence_saved_ok_def] >>
  Cases_on `h1` >> gvs[inl_saved_frame_def] >>
  TRY (rename1 `case rest of [] => _ | _ => _` >> Cases_on `rest` >> gvs[]) >>
  fs[occurrence_saved_ok_def] >> gvs[inl_saved_frame_def] >>
  fs[occurrence_allocas_ok_def] >>
  rpt (first_x_assum (DISJ_CASES_THEN assume_tac)) >> gvs[] >>
  metis_tac[inl_reach_alloc_live_cache, MEM]
QED

Theorem inl_reach_alloc_aligned_caches:
  inl_reach_aligned vs C C' lo D site s t w /\
  FLOOKUP w.rw_sites (owner,aid) = SOME (b,c,z) ==>
  (FLOOKUP s.rc_state.vs_allocas aid = SOME (b,z) \/
   ?cf. MEM cf s.rc_stack /\ FLOOKUP cf.cf_state.vs_allocas aid = SOME (b,z)) /\
  ((?tid. tid IN inl_paid_allocas (w.rw_frame::w.rw_coframes) /\
       FLOOKUP t.rc_state.vs_allocas tid = SOME (c,z)) \/
   ?tf tid. MEM tf t.rc_stack /\ FLOOKUP tf.cf_state.vs_allocas tid = SOME (c,z))
Proof
  strip_tac >>
  fs[inl_reach_aligned_def, inl_site_boundary_def, occurrence_annotation_ok_def,
     ld_joint_erasure_def] >>
  `FLOOKUP w.rw_births (owner,aid) = SOME (b,z)` by
    (qpat_assum `!id b c z. FLOOKUP w.rw_sites id = _ ==> _` drule >> simp[]) >>
  `(owner,aid) IN FDOM w.rw_births` by fs[FLOOKUP_DEF] >>
  qpat_assum `!k. k IN FDOM w.rw_births ==> FST k = _ \/ _`
    (qspec_then `(owner,aid)` (assume_tac o REWRITE_RULE [pairTheory.FST])) >>
  qpat_assum `(owner,aid) IN FDOM w.rw_births ==> _` (drule_then assume_tac) >>
  Cases_on `owner = w.rw_owner`
  >- (`FLOOKUP w.rw_frame.if_state.vs_allocas aid = SOME (b,z)` by
        (fs[occurrence_allocas_ok_def] >> metis_tac[]) >>
      `MEM w.rw_frame (w.rw_frame::w.rw_coframes)` by simp[] >>
      `FLOOKUP w.rw_sites (w.rw_frame.if_owner,aid) = SOME (b,c,z)` by metis_tac[] >>
      `w.rw_sites SUBMAP w.rw_sites` by simp[] >>
      drule_all inl_reach_alloc_live_cache >> fs[] >> metis_tac[]) >>
  Cases_on `w.rw_coframes` >> fs[]
  >- metis_tac[inl_reach_alloc_saved_caches] >>
  rename1 `w.rw_coframes = g::rest` >>
  Cases_on `rest` >> fs[] >>
  `cf' = cf /\ stk = stk' /\ ofr' = ofr /\ U = U'` by metis_tac[CONS_11] >>
  fs[] >> Cases_on `owner = ofr.of_owner`
  >- (fs[occurrence_saved_ok_def, occurrence_allocas_ok_def, inl_saved_frame_def] >>
      `MEM g (w.rw_frame::[g])` by simp[] >>
      `FLOOKUP g.if_state.vs_allocas aid = SOME (b,z)` by metis_tac[] >>
      `FLOOKUP w.rw_sites (g.if_owner,aid) = SOME (b,c,z)` by simp[] >>
      `w.rw_sites SUBMAP w.rw_sites` by simp[] >>
      drule_all inl_reach_alloc_live_cache >> fs[] >> metis_tac[]) >>
  `MEM owner (MAP (\u. u.of_owner) U')` by
    (qpat_x_assum `MEM owner (MAP _ w.rw_occ_stack)` mp_tac >>
     qpat_assum `w.rw_occ_stack = ofr::U'` (PURE_REWRITE_TAC o single) >>
     simp[]) >>
  fs[occurrence_saved_ok_def] >> drule_all inl_reach_alloc_saved_caches >>
  metis_tac[]
QED

Theorem inl_reach_alloc_saved_span[local]:
  frame_cache_separated stk p /\ MEM cf stk /\
  FLOOKUP cf.cf_state.vs_allocas aid = SOME (b,z) /\
  FLOOKUP p.vs_allocas id = SOME (c,w) ==> b+z <= c
Proof
  simp[MEM_EL] >> strip_tac >> gvs[] >>
  drule_all frame_cache_current_saved_disjoint >> simp[]
QED

Theorem inl_reach_alloc_local_spans[local]:
  frame_cache_separated stk p /\
  FLOOKUP p.vs_allocas id = SOME (b,z) /\
  FLOOKUP p.vs_allocas aid = SOME (c,w) /\ id <> aid ==>
  b+z <= c \/ c+w <= b
Proof
  strip_tac >> drule frame_cache_separated_local >>
  simp[alloca_inv_def, allocas_non_overlapping_def] >> metis_tac[]
QED

Theorem inl_reach_alloc_fresh_disjoint:
  inl_reach_aligned vs C C' lo D site s t w /\
  FLOOKUP w.rw_sites (w.rw_owner,id) = NONE /\
  FLOOKUP s.rc_state.vs_allocas id = NONE /\
  tid NOTIN inl_paid_allocas (w.rw_frame::w.rw_coframes) /\
  frame_cache_separated s.rc_stack sp /\ frame_cache_separated t.rc_stack tp /\
  sp.vs_allocas = s.rc_state.vs_allocas |+ (id,(b,z)) /\
  tp.vs_allocas = t.rc_state.vs_allocas |+ (tid,(c,z)) ==>
  !jd d e l. FLOOKUP w.rw_sites jd = SOME (d,e,l) ==>
    (b+z <= d \/ d+l <= b) /\ (c+z <= e \/ e+l <= c)
Proof
  strip_tac >> rpt gen_tac >> Cases_on `jd` >> strip_tac >>
  drule_all inl_reach_alloc_aligned_caches >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `FLOOKUP sp.vs_allocas id = SOME (b,z) /\
   FLOOKUP tp.vs_allocas tid = SOME (c,z)` by simp[FLOOKUP_UPDATE] >>
  conj_tac
  >- (qpat_x_assum `FLOOKUP s.rc_state.vs_allocas _ = SOME _ \/ _`
        (DISJ_CASES_THEN strip_assume_tac)
      >- (rename1 `FLOOKUP s.rc_state.vs_allocas old = SOME (d,l)` >>
          `old <> id` by metis_tac[optionTheory.NOT_SOME_NONE] >>
          `FLOOKUP sp.vs_allocas old = SOME (d,l)` by simp[FLOOKUP_UPDATE] >>
          irule inl_reach_alloc_local_spans >> metis_tac[]) >>
      disj2_tac >> irule inl_reach_alloc_saved_span >> metis_tac[]) >>
  qpat_x_assum `(?tid. tid IN inl_paid_allocas _ /\ _) \/ _`
    (DISJ_CASES_THEN strip_assume_tac)
  >- (rename1 `FLOOKUP t.rc_state.vs_allocas old = SOME (e,l)` >>
      `old <> tid` by metis_tac[] >>
      `FLOOKUP tp.vs_allocas old = SOME (e,l)` by simp[FLOOKUP_UPDATE] >>
      irule inl_reach_alloc_local_spans >> metis_tac[]) >>
  disj2_tac >> irule inl_reach_alloc_saved_span >> metis_tac[]
QED

Theorem inl_reach_alloc_current_bounds:
  frame_cache_separated stk s /\ allocas_from lo s /\
  FLOOKUP s.vs_allocas id = SOME (b,z) ==>
  lo <= b /\ b+z <= s.vs_alloca_next
Proof
  strip_tac >> drule frame_cache_separated_local >>
  fs[allocas_from_def, alloca_inv_def, alloca_next_valid_def] >> metis_tac[]
QED

Theorem inl_reach_alloc_grow_geometry:
  ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo (owner::owners) /\
  (has_dyn ==> ld_dyn_floor_ok fl lo sites (FEMPTY : (num # num) |-> (num # num))) /\
  FLOOKUP sites (owner,aid) = NONE /\
  lo <= b /\ lo <= c /\ b+z < dimword (:256) /\ c+z < dimword (:256) /\
  (has_dyn ==> b+z <= fl /\ c+z <= fl) /\
  (!jd d e l. FLOOKUP sites jd = SOME (d,e,l) ==>
    (b+z <= d \/ d+l <= b) /\ (c+z <= e \/ e+l <= c)) ==>
  sites SUBMAP (sites |+ ((owner,aid),(b,c,z))) /\
  ld_joint_geometry (sites |+ ((owner,aid),(b,c,z)))
    (FEMPTY : (num # num) |-> (num # num)) lo (owner::owners) /\
  (has_dyn ==> ld_dyn_floor_ok fl lo (sites |+ ((owner,aid),(b,c,z)))
    (FEMPTY : (num # num) |-> (num # num)))
Proof
  strip_tac >>
  `(owner,aid) NOTIN FDOM sites` by fs[FLOOKUP_DEF] >>
  simp[SUBMAP_FUPDATE_FLOOKUP] >>
  conj_tac
  >- (drule_all ld_joint_geometry_extend_iff >>
      disch_then (qspecl_then [`z`,`c`,`b`] mp_tac) >>
      simp[] >> rpt strip_tac >> metis_tac[]) >>
  strip_tac >> fs[ld_dyn_floor_ok_def] >>
  PairCases >> simp[FLOOKUP_UPDATE] >> IF_CASES_TAC >> gvs[] >> metis_tac[]
QED
