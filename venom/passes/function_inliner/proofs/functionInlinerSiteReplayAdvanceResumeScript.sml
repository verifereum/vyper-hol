Theory functionInlinerSiteReplayAdvanceResume
Ancestors
  functionInlinerSiteReplayResume functionInlinerSiteRun ptrDiscipline
  o1LowerDloadOccurrence frameJointTransition o1LowerDloadJointRelation
  finite_map list

(* Allocation at the advancing instruction must not change the static
   allocation ledger of any suspended activation. *)
Theorem inl_advance_resume_ordinary:
  inl_replay_resume vs C C' lo D site a rest ss stk U sites dyn /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f rest a ss sites dyn /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q' /\
  inl_site_boundary vs C C' lo D site q' n owner U (occurrence_sites_step owner B i sp)
    HP (occurrence_step owner HP H i sp) f' rest b ss sites' dyn' /\
  b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\ sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
  vs.vs_allocas = FEMPTY /\ ptr_discipline lo C vs ==>
  inl_joint_resume vs C C' lo D site q' U b rest ss sites' dyn' /\
  (case q' of JointConfig stk' PG' G' tn' fn' i' s' oms' om' hs' h' =>
    occurrence_annotation_ok (dyn_floor C vs) n owner U
      (occurrence_sites_step owner B i sp) HP (occurrence_step owner HP H i sp) stk' PG' G' s')
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  fs[inl_site_boundary_def, inl_joint_resume_def] >>
  `~MEM owner (MAP (\u. u.of_owner) U)` by
    (`occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s` by
       metis_tac[occ_frame_reachable_annotation] >>
     fs[occurrence_annotation_ok_def]) >>
  conj_tac >- (irule inl_replay_resume_ordinary >> metis_tac[]) >>
  metis_tac[occ_frame_reachable_annotation]
QED

Theorem inl_advance_resume_block:
  inl_replay_resume vs C C' lo D site a rest ss stk U sites dyn /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginBlock fuel post)) q' /\
  inl_site_boundary vs C C' lo D site q' n owner U B HP (entry_prov fn post H)
    f' rest b ss sites dyn /\ b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
  vs.vs_allocas = FEMPTY /\ ptr_discipline lo C vs ==>
  inl_joint_resume vs C C' lo D site q' U b rest ss sites dyn /\
  (case q' of JointConfig stk' PG' G' tn' fn' i' s' oms' om' hs' h' =>
    occurrence_annotation_ok (dyn_floor C vs) n owner U B HP (entry_prov fn post H) stk' PG' G' s')
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_block_iff]) >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  fs[inl_site_boundary_def, inl_joint_resume_def] >>
  conj_tac >- (irule inl_replay_resume_advance >> qexistsl_tac [`a`, `dyn`, `sites`] >> simp[SUBMAP_REFL]) >>
  metis_tac[occ_frame_reachable_annotation]
QED
