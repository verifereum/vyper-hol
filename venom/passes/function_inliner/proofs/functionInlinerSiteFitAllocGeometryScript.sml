Theory functionInlinerSiteFitAllocGeometry
Ancestors
  lowerDloadFrameFloor
  functionInlinerSiteRun functionInlinerSiteInv functionInlinerSiteRel
  o1LowerDloadStackFrontier o1LowerDloadJointRelation o1LowerDloadJointGeometry
  o1LowerDloadOccurrence frameExecutionPrefix frameActivationSeparation
  frameOriginReachable frameOriginHistory contextRawReachable ptrSafetyTransport ptrDiscipline
  lowerDloadReachableAlloca lowerDloadFrontier unitMemInv basePtrProofs venomMemDefs venomMemProps
  venomState venomExecSemantics finite_map list pred_set arithmetic words

Triviality inl_fit_cache_bounds:
  !stk s. frame_cache_separated stk s ==>
    alloca_inv s /\ EVERY (\f. alloca_inv f.cf_state) stk
Proof
  Induct >> simp[frame_cache_separated_def] >> metis_tac[]
QED

Triviality inl_fit_source_sites_bound:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  occurrence_annotation_ok fl n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\ FLOOKUP B (a,aid) = SOME (b,z) ==>
  b+z <= s.vs_alloca_next
Proof
  strip_tac >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule frame_reachable_has_origins >> strip_tac >>
  drule origin_frame_has_joint_history >> strip_tac >>
  drule joint_history_cache_separated >> simp[] >>
  disch_then (strip_assume_tac o MATCH_MP inl_fit_cache_bounds) >>
  `MEM a (owner::MAP (\u. u.of_owner) U)` by
    (fs[occurrence_annotation_ok_def] >> metis_tac[FLOOKUP_DEF, pairTheory.FST, optionTheory.NOT_SOME_NONE]) >>
  Cases_on `a = owner`
  >- (gvs[occurrence_annotation_ok_def, occurrence_allocas_ok_def,
           alloca_inv_def, alloca_next_valid_def] >> metis_tac[]) >>
  `EVERY (\f. f.cf_state.vs_alloca_next <= s.vs_alloca_next) stk` by
    metis_tac[ld_occ_saved_frontiers] >>
  irule ld_occurrence_saved_site_bound >> fs[occurrence_annotation_ok_def] >> metis_tac[]
QED

Triviality inl_fit_prefix_allocas_from:
  !C fn entry i s. execution_prefix C fn entry i s ==>
  !lo. allocas_from lo entry /\ lo <= entry.vs_alloca_next ==>
  allocas_from lo s /\ lo <= s.vs_alloca_next
Proof
  ho_match_mp_tac execution_prefix_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- metis_tac[ld_enters_block_floor]
  >- (gen_tac >> strip_tac >>
      first_x_assum (drule_all_then strip_assume_tac) >>
      drule_all step_inst_allocas_from >> strip_tac >> fs[allocas_from_def] >>
      first_assum ACCEPT_TAC) >>
  metis_tac[ld_enters_block_floor,step_inst_allocas_from]
QED

Triviality inl_fit_raw_allocas_from:
  !vs C fn i s. raw_reachable vs C fn i s ==>
  !lo. vs.vs_allocas = FEMPTY /\ lo <= vs.vs_alloca_next ==>
  allocas_from lo s /\ lo <= s.vs_alloca_next
Proof
  ho_match_mp_tac raw_reachable_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (gen_tac >> strip_tac >> drule enters_block_allocation_frame >>
      simp[allocas_from_def] >> metis_tac[])
  >- (gen_tac >> strip_tac >>
      first_x_assum (drule_all_then strip_assume_tac) >>
      drule_all step_inst_allocas_from >> strip_tac >> fs[allocas_from_def] >>
      first_assum ACCEPT_TAC)
  >- metis_tac[ld_enters_block_floor,step_inst_allocas_from] >>
  gen_tac >> strip_tac >> first_x_assum (drule_all_then strip_assume_tac) >>
  drule setup_callee_allocation_frame >> strip_tac >>
  drule enters_block_allocation_frame >> simp[allocas_from_def]
QED

Triviality inl_fit_activation_cache_inv:
  inl_at_activation vs C a /\ vs.vs_allocas = FEMPTY ==> alloca_inv a.ia_state
Proof
  rw[inl_at_activation_def] >> drule inl_pending_context_reachable >> strip_tac >>
  metis_tac[ld_raw_reachable_alloca_inv,alloca_inv_empty]
QED

Triviality inl_fit_target_entry_cache:
  inl_target_call C parent child ==>
  child.ia_entry.vs_allocas = FEMPTY /\
  child.ia_entry.vs_alloca_next = parent.ia_state.vs_alloca_next
Proof
  rw[inl_target_call_def] >> metis_tac[setup_callee_allocation_frame]
QED

Triviality inl_fit_activation_entry_lower:
  inl_at_activation vs C a /\ a.ia_entry.vs_allocas = FEMPTY ==>
  allocas_from a.ia_entry.vs_alloca_next a.ia_state /\
  a.ia_entry.vs_alloca_next <= a.ia_state.vs_alloca_next
Proof
  strip_tac >> qpat_x_assum `inl_at_activation _ _ _` mp_tac >>
  simp[inl_at_activation_def] >> strip_tac >>
  drule inl_fit_prefix_allocas_from >>
  disch_then (qspec_then `a.ia_entry.vs_alloca_next` mp_tac) >>
  (impl_tac >- simp[allocas_from_def]) >> simp[]
QED

Triviality inl_fit_parent_site_end:
  inl_target_call C parent child /\ inl_at_activation vs C parent /\
  vs.vs_allocas = FEMPTY /\ inl_R lo D tn sites0 dyn ids fs parent.ia_state /\
  sites0 SUBMAP sites /\ MEM f fs /\ FLOOKUP f.if_state.vs_allocas aid = SOME (b,z) /\
  FLOOKUP sites (f.if_owner,aid) = SOME (b,c,z) ==>
  c+z <= child.ia_entry.vs_alloca_next
Proof
  strip_tac >> drule_all inl_matched_alloca_cache >> strip_tac >>
  drule_all inl_fit_activation_cache_inv >> strip_tac >>
  drule inl_fit_target_entry_cache >> strip_tac >>
  fs[alloca_inv_def,alloca_next_valid_def] >> metis_tac[]
QED

Triviality inl_fit_entry_end_advance:
  inl_target_call C grandparent parent /\ inl_target_call C parent child /\
  inl_at_activation vs C parent /\ e <= parent.ia_entry.vs_alloca_next ==>
  e <= child.ia_entry.vs_alloca_next
Proof
  strip_tac >>
  `parent.ia_entry.vs_allocas = FEMPTY` by metis_tac[inl_fit_target_entry_cache] >>
  drule_all inl_fit_activation_entry_lower >>
  metis_tac[inl_fit_target_entry_cache,LESS_EQ_TRANS]
QED

Triviality inl_fit_empty_saved_projection:
  inl_saved_frame_projected (\serial. {}) f cf ofr <=> inl_saved_frame f cf ofr
Proof
  simp[inl_saved_frame_projected_def, inl_saved_frame_def, inl_frame_projection_def,
       DRESTRICT_UNIV, functionInlinerDecodeHeadroomTheory.inl_decode_mask_tvar_empty] >>
  metis_tac[]
QED

Triviality inl_fit_empty_saved_activations:
  !suspended a stk U.
  inl_saved_activations_projected (\serial. {}) vs C lo D site sites dyn a stk U suspended <=>
  inl_saved_activations vs C lo D site sites dyn a stk U suspended
Proof
  Induct >> simp[inl_saved_activations_projected_def,inl_saved_activations_def] >>
  gen_tac >> PairCases_on `h` >> Cases_on `h1` >>
  simp[inl_saved_activations_projected_def,inl_saved_activations_def,
       inl_fit_empty_saved_projection] >>
  Cases_on `t` >> simp[]
QED

Triviality inl_fit_empty_boundary:
  inl_site_boundary_projected (\serial. {}) vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn <=>
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn
Proof
  simp[inl_site_boundary_projected_def,inl_site_boundary_def,
       inl_frame_projection_def,DRESTRICT_UNIV,
       functionInlinerDecodeHeadroomTheory.inl_decode_mask_tvar_empty] >>
  EQ_TAC >> strip_tac >> asm_rewrite_tac[] >>
  Cases_on `fs` >> fs[inl_fit_empty_saved_activations] >>
  Cases_on `t` >> fs[inl_fit_empty_saved_activations,inl_fit_empty_saved_projection]
QED

Triviality inl_fit_saved_site_end_projected:
  !suspended child stk U a aid b c z.
  inl_saved_activations_projected discarded vs C lo D site sites dyn child stk U suspended /\
  occurrence_saved_ok fl B U stk /\ vs.vs_allocas = FEMPTY /\
  MEM a (MAP (\u. u.of_owner) U) /\ FLOOKUP B (a,aid) = SOME (b,z) /\
  FLOOKUP sites (a,aid) = SOME (b,c,z) ==>
  suspended <> [] /\ c+z <= child.ia_entry.vs_alloca_next
Proof
  Induct >> simp[inl_saved_activations_projected_def] >>
  gen_tac >> PairCases_on `h` >> simp[inl_saved_activations_projected_def] >> rpt gen_tac >> strip_tac >> gvs[] >>
  fs[occurrence_saved_ok_def,inl_saved_frame_projected_def,inl_frame_projection_def] >> gvs[]
  >- (irule inl_fit_parent_site_end >>
      fs[occurrence_allocas_ok_def,inl_saved_frame_projected_def,inl_frame_projection_def] >> metis_tac[MEM]) >>
  Cases_on `h1`
  >- (fs[] >> first_x_assum (drule_all_then strip_assume_tac) >>
      Cases_on `suspended` >> fs[inl_saved_activations_projected_def] >>
      PairCases_on `h` >> fs[inl_saved_activations_projected_def] >>
      metis_tac[inl_fit_entry_end_advance]) >>
  Cases_on `t` >> fs[] >> gvs[] >>
  fs[occurrence_saved_ok_def,inl_saved_frame_projected_def,inl_frame_projection_def] >> gvs[]
  >- (irule inl_fit_parent_site_end >>
      fs[occurrence_allocas_ok_def,inl_saved_frame_projected_def,inl_frame_projection_def] >> metis_tac[MEM]) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  Cases_on `suspended` >> fs[inl_saved_activations_projected_def] >>
  qmatch_asmsub_rename_tac `inl_saved_activations_projected discarded _ _ _ _ _ _ _ _ _ _ (head::tail)` >>
  PairCases_on `head` >> fs[inl_saved_activations_projected_def] >>
  metis_tac[inl_fit_entry_end_advance]
QED

Triviality inl_fit_target_site_paid:
  inl_R lo D tn sites dyn ids fs t /\ MEM f fs /\
  occurrence_allocas_ok B f.if_owner f.if_state /\
  FLOOKUP B (f.if_owner,aid) = SOME (b,z) /\
  FLOOKUP sites (f.if_owner,aid) = SOME (b,c,z) ==>
  ?id. id IN inl_paid_allocas fs /\ FLOOKUP t.vs_allocas id = SOME (c,z)
Proof
  strip_tac >> qexists_tac `f.if_alloca_id aid` >>
  `FLOOKUP f.if_state.vs_allocas aid = SOME (b,z)` by metis_tac[occurrence_allocas_ok_def] >>
  `sites SUBMAP sites` by simp[] >>
  drule_all inl_matched_alloca_cache >> simp[]
QED

Triviality inl_fit_live_site_target_projected:
  inl_site_boundary_projected discarded vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok fl n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\ FLOOKUP sites (o',aid) = SOME (b,c,z) ==>
  (?id. id IN inl_paid_allocas (f::fs) /\ FLOOKUP a.ia_state.vs_allocas id = SOME (c,z)) \/
  (suspended <> [] /\ c+z <= a.ia_entry.vs_alloca_next)
Proof
  strip_tac >>
  qhdtm_x_assum `inl_site_boundary_projected` (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `FLOOKUP B (o',aid) = SOME (b,z)` by metis_tac[ld_joint_erasure_lookup] >>
  `MEM o' (owner::MAP (\u. u.of_owner) U)` by
    (fs[occurrence_annotation_ok_def] >>
     metis_tac[FLOOKUP_DEF,pairTheory.FST,optionTheory.NOT_SOME_NONE]) >>
  qhdtm_x_assum `occurrence_annotation_ok`
    (strip_assume_tac o PURE_REWRITE_RULE [occurrence_annotation_ok_def]) >>
  Cases_on `o' = owner`
  >- (disj1_tac >> irule inl_fit_target_site_paid >> gvs[] >> metis_tac[MEM]) >>
  `MEM o' (MAP (\u. u.of_owner) U)` by fs[] >>
  Cases_on `fs`
  >- (disj2_tac >> fs[] >> irule inl_fit_saved_site_end_projected >> metis_tac[]) >>
  Cases_on `t` >> fs[] >> gvs[] >>
  fs[occurrence_saved_ok_def] >> gvs[]
  >- (disj1_tac >> irule inl_fit_target_site_paid >>
      fs[inl_saved_frame_projected_def,inl_frame_projection_def] >> metis_tac[MEM]) >>
  disj2_tac >> irule inl_fit_saved_site_end_projected >> metis_tac[]
QED

Triviality inl_fit_live_site_target:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok fl n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\ FLOOKUP sites (o',aid) = SOME (b,c,z) ==>
  (?id. id IN inl_paid_allocas (f::fs) /\ FLOOKUP a.ia_state.vs_allocas id = SOME (c,z)) \/
  (suspended <> [] /\ c+z <= a.ia_entry.vs_alloca_next)
Proof
  once_rewrite_tac[GSYM inl_fit_empty_boundary] >>
  MATCH_ACCEPT_TAC (Q.INST [`discarded` |-> `\serial. {}`] (SPEC_ALL inl_fit_live_site_target_projected))
QED

Triviality inl_fit_suspended_cache_floor_projected:
  inl_saved_activations_projected discarded vs C lo D site sites dyn a stk U suspended /\
  inl_at_activation vs C a /\ suspended <> [] ==>
  allocas_from a.ia_entry.vs_alloca_next a.ia_state /\
  a.ia_entry.vs_alloca_next <= a.ia_state.vs_alloca_next
Proof
  Cases_on `suspended` >> simp[] >> PairCases_on `h` >>
  simp[inl_saved_activations_projected_def] >>
  metis_tac[inl_fit_target_entry_cache,inl_fit_activation_entry_lower]
QED

Triviality inl_fit_boundary_suspended_cache_floor_projected:
  inl_site_boundary_projected discarded vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\ suspended <> [] ==>
  allocas_from a.ia_entry.vs_alloca_next a.ia_state /\
  a.ia_entry.vs_alloca_next <= a.ia_state.vs_alloca_next
Proof
  simp[inl_site_boundary_projected_def] >> strip_tac >>
  Cases_on `fs` >> fs[] >- metis_tac[inl_fit_suspended_cache_floor_projected] >>
  Cases_on `t` >> fs[] >> metis_tac[inl_fit_suspended_cache_floor_projected]
QED

Triviality inl_fit_boundary_suspended_cache_floor:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\ suspended <> [] ==>
  allocas_from a.ia_entry.vs_alloca_next a.ia_state /\
  a.ia_entry.vs_alloca_next <= a.ia_state.vs_alloca_next
Proof
  once_rewrite_tac[GSYM inl_fit_empty_boundary] >>
  MATCH_ACCEPT_TAC (Q.INST [`discarded` |-> `\serial. {}`] (SPEC_ALL inl_fit_boundary_suspended_cache_floor_projected))
QED

Theorem inl_fit_live_site_frontier_projected:
  inl_site_boundary_projected discarded vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok fl n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\
  FLOOKUP sites (owner',aid) = SOME (b,c,z) ==>
  c+z <= a.ia_state.vs_alloca_next
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_site_boundary_projected_def, inl_at_activation_def] >>
     drule inl_pending_context_reachable >> metis_tac[]) >>
  drule_all inl_fit_live_site_target_projected >> strip_tac
  >- (`alloca_inv a.ia_state` by metis_tac[ld_raw_reachable_alloca_inv, alloca_inv_empty] >>
      metis_tac[alloca_inv_def, alloca_next_valid_def]) >>
  drule_all inl_fit_boundary_suspended_cache_floor_projected >> strip_tac >>
  decide_tac
QED

Theorem inl_fit_live_site_frontier:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok fl n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\
  FLOOKUP sites (owner',aid) = SOME (b,c,z) ==>
  c+z <= a.ia_state.vs_alloca_next
Proof
  once_rewrite_tac[GSYM inl_fit_empty_boundary] >>
  MATCH_ACCEPT_TAC
    (Q.INST [`discarded` |-> `\serial. {}`] (SPEC_ALL inl_fit_live_site_frontier_projected))
QED

Theorem inl_fit_live_site_headroom:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok fl n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\ inliner_headroom_ok vs C' /\
  FLOOKUP sites (owner',aid) = SOME (b,c,z) ==>
  c+z < 2 ** 254
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_site_boundary_def, inl_at_activation_def] >>
     drule inl_pending_context_reachable >> metis_tac[]) >>
  `a.ia_state.vs_alloca_next < 2 ** 254` by
    (fs[inliner_headroom_ok_def, mem_inv_raw_reachable, inliner_headroom_at_def] >>
     metis_tac[]) >>
  drule_all inl_fit_live_site_frontier >> decide_tac
QED

Triviality inl_fit_target_range:
  raw_reachable vs C fn i s /\ inlined_frames_fit vs C /\ vs.vs_allocas = FEMPTY /\
  i.inst_opcode = ALLOCA /\
  (case FLOOKUP s.vs_allocas i.inst_id of
    NONE => c = s.vs_alloca_next /\ z = alloca_size i
  | SOME p => p = (c,z)) ==>
  c+z < dimword (:256) /\ (ctx_has_dalloca C ==> c+z <= w2n vs.vs_initial_fmp)
Proof
  strip_tac >> Cases_on `FLOOKUP s.vs_allocas i.inst_id` >> gvs[]
  >- (once_rewrite_tac[ADD_COMM] >> metis_tac[inlined_frames_fit_def]) >>
  `alloca_inv s` by metis_tac[ld_raw_reachable_alloca_inv,alloca_inv_empty] >>
  `c+z <= s.vs_alloca_next` by metis_tac[alloca_inv_def,alloca_next_valid_def] >>
  drule_all inl_raw_alloca_next_bound >> decide_tac
QED

Triviality inl_fit_target_new_separated_projected:
  inl_site_boundary_projected discarded vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok fl n owner U B HP H stk PG G s /\ vs.vs_allocas = FEMPTY /\
  a.ia_inst.inst_opcode = ALLOCA /\ step_inst fuel C' a.ia_inst a.ia_state = OK tp /\
  a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
  FLOOKUP tp.vs_allocas a.ia_inst.inst_id = SOME (c,z) /\
  FLOOKUP sites jd = SOME (d,e,w) /\ 0 < z /\ 0 < w ==>
  c+z <= e \/ e+w <= c
Proof
  strip_tac >> PairCases_on `jd` >> drule_all inl_fit_live_site_target_projected >> strip_tac
  >- (`alloca_inv a.ia_state` by
       (irule inl_fit_activation_cache_inv >> fs[inl_site_boundary_projected_def] >> metis_tac[]) >>
      `alloca_inv tp` by metis_tac[alloca_inv_step_inst] >>
      `id <> a.ia_inst.inst_id` by metis_tac[] >>
      `FLOOKUP tp.vs_allocas id = SOME (e,w)` by metis_tac[step_inst_alloca_flookup] >>
      fs[alloca_inv_def,allocas_non_overlapping_def] >> metis_tac[]) >>
  disj2_tac >> drule_all inl_fit_boundary_suspended_cache_floor_projected >> strip_tac >>
  drule_all step_inst_allocas_from >> strip_tac >>
  `a.ia_entry.vs_alloca_next <= c` by metis_tac[allocas_from_def] >> decide_tac
QED

(* A fresh source occurrence can reuse a previously allocated target slot.
   Compare against other paid slots in this activation, and against the
   saved activations below its entry frontier. *)
Theorem inl_fit_alloca_fresh_geometry_at:
  inl_site_boundary_projected discarded vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\ lo <= vs.vs_alloca_next /\
  b = s.vs_alloca_next /\ b+z < dimword (:256) /\
  (ctx_has_dalloca C ==> b+z <= w2n vs.vs_initial_fmp) /\
  a.ia_inst.inst_opcode = ALLOCA /\ step_inst fuel C' a.ia_inst a.ia_state = OK tp /\
  a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
  FLOOKUP sites (owner,i.inst_id) = NONE /\
  FLOOKUP tp.vs_allocas a.ia_inst.inst_id = SOME (c,z) /\
  c+z < dimword (:256) /\
  (ctx_has_dalloca C ==> c+z <= w2n vs.vs_initial_fmp) ==>
  ld_joint_geometry (sites |+ ((owner,i.inst_id),(b,c,z)))
    (FEMPTY : (num # num) |-> (num # num)) lo (owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo
    (sites |+ ((owner,i.inst_id),(b,c,z))) (FEMPTY : (num # num) |-> (num # num)))
Proof
  strip_tac >>
  `raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_site_boundary_projected_def,inl_at_activation_def] >>
     drule inl_pending_context_reachable >> metis_tac[]) >>
  `lo <= s.vs_alloca_next` by
    (qpat_assum `inl_site_boundary_projected discarded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
     drule occ_frame_reachable_projection >> strip_tac >>
     drule ld_frame_reachable_current_initial_frontier >> decide_tac) >>
  drule_all inl_fit_raw_allocas_from >> strip_tac >>
  drule_all step_inst_allocas_from >> strip_tac >>
  `lo <= c` by metis_tac[allocas_from_def] >>
  conj_tac
  >- (`ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo
         (owner::MAP (\u. u.of_owner) U)` by fs[inl_site_boundary_projected_def] >>
      ` (owner,i.inst_id) NOTIN FDOM sites` by fs[FLOOKUP_DEF] >>
      drule_all ld_joint_geometry_extend_iff >>
      disch_then (qspecl_then [`z`,`c`,`b`] SUBST1_TAC) >>
      simp[] >> rpt gen_tac >> strip_tac >> reverse conj_tac
      >- metis_tac[inl_fit_target_new_separated_projected] >>
      PairCases_on `jd` >>
      `FLOOKUP B (jd0,jd1) = SOME (d,w)` by
        (imp_res_tac ld_joint_erasure_lookup >> fs[inl_site_boundary_projected_def] >>
         metis_tac[ld_joint_erasure_lookup]) >>
      qhdtm_x_assum `inl_site_boundary_projected` (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
      disj2_tac >> metis_tac[inl_fit_source_sites_bound]) >>
  strip_tac >>
  `ld_dyn_floor_ok (dyn_floor C vs) lo sites (FEMPTY : (num # num) |-> (num # num))` by
    fs[inl_site_boundary_projected_def] >>
  fs[dyn_floor_def,ld_dyn_floor_ok_def,FLOOKUP_UPDATE] >>
  rpt gen_tac >> IF_CASES_TAC >> simp[] >> metis_tac[]
QED

Theorem inl_fit_alloca_fresh_geometry_projected:
  inl_site_boundary_projected discarded vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\ lo <= vs.vs_alloca_next /\
  inlined_frames_fit vs C' /\ (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  b = s.vs_alloca_next /\ b+z < dimword (:256) /\
  (ctx_has_dalloca C ==> b+z <= w2n vs.vs_initial_fmp) /\
  a.ia_inst.inst_opcode = ALLOCA /\ step_inst fuel C' a.ia_inst a.ia_state = OK tp /\
  a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
  FLOOKUP sites (owner,i.inst_id) = NONE /\
  FLOOKUP tp.vs_allocas a.ia_inst.inst_id = SOME (c,z) /\
  (case FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id of
    NONE => c = a.ia_state.vs_alloca_next /\ z = alloca_size a.ia_inst
  | SOME p => p = (c,z)) ==>
  ld_joint_geometry (sites |+ ((owner,i.inst_id),(b,c,z)))
    (FEMPTY : (num # num) |-> (num # num)) lo (owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo
    (sites |+ ((owner,i.inst_id),(b,c,z))) (FEMPTY : (num # num) |-> (num # num)))
Proof
  strip_tac >>
  `raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_site_boundary_projected_def,inl_at_activation_def] >>
     drule inl_pending_context_reachable >> metis_tac[]) >>
  drule_all inl_fit_target_range >> strip_tac >>
  `ctx_has_dalloca C ==> c+z <= w2n vs.vs_initial_fmp` by metis_tac[] >>
  drule_all_then ACCEPT_TAC inl_fit_alloca_fresh_geometry_at
QED

Theorem inl_fit_alloca_fresh_geometry:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\ lo <= vs.vs_alloca_next /\
  inlined_frames_fit vs C' /\ (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  b = s.vs_alloca_next /\ b+z < dimword (:256) /\
  (ctx_has_dalloca C ==> b+z <= w2n vs.vs_initial_fmp) /\
  a.ia_inst.inst_opcode = ALLOCA /\ step_inst fuel C' a.ia_inst a.ia_state = OK tp /\
  a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
  FLOOKUP sites (owner,i.inst_id) = NONE /\
  FLOOKUP tp.vs_allocas a.ia_inst.inst_id = SOME (c,z) /\
  (case FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id of
    NONE => c = a.ia_state.vs_alloca_next /\ z = alloca_size a.ia_inst
  | SOME p => p = (c,z)) ==>
  ld_joint_geometry (sites |+ ((owner,i.inst_id),(b,c,z)))
    (FEMPTY : (num # num) |-> (num # num)) lo (owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo
    (sites |+ ((owner,i.inst_id),(b,c,z))) (FEMPTY : (num # num) |-> (num # num)))
Proof
  once_rewrite_tac[GSYM inl_fit_empty_boundary] >>
  MATCH_ACCEPT_TAC (Q.INST [`discarded` |-> `\serial. {}`] (SPEC_ALL inl_fit_alloca_fresh_geometry_projected))
QED
