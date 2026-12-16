Theory functionInlinerSiteReachCloneLedger
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteReachCalls functionInlinerSiteRun
  o1LowerDloadOccurrence o1LowerDloadJointRelation ptrDiscipline finite_map pred_set list

(* Like a saved physical caller, but this call did not push a target frame.
   The copied source caller is a coframe of the current target activation. *)
Definition inl_reach_clone_snapshot_def:
  inl_reach_clone_snapshot vs C C' lo D site s t w (p,z,v) <=>
    inl_reach_aligned vs C C' lo D site p z v /\ v.rw_coframes = [] /\
    w.rw_coframes = [v.rw_frame] /\
    s.rc_stack = inl_reach_call_frame p::p.rc_stack /\
    w.rw_occ_stack = inl_reach_call_occ v::v.rw_occ_stack /\
    w.rw_suspended = v.rw_suspended /\ t.rc_stack = z.rc_stack /\
    w.rw_activation.ia_fn = v.rw_activation.ia_fn /\
    w.rw_activation.ia_entry = v.rw_activation.ia_entry /\
    t.rc_params = z.rc_params /\ t.rc_state.vs_params = z.rc_state.vs_params /\
    w2n z.rc_state.vs_fmp <= w2n t.rc_state.vs_fmp /\
    v.rw_sites = DRESTRICT w.rw_sites {id | FST id <> w.rw_owner} /\
    v.rw_dyn SUBMAP w.rw_dyn
End

Theorem inl_reach_clone_snapshot_push:
  inl_reach_aligned vs C C' lo D site p z v /\ v.rw_coframes = [] /\
  w.rw_coframes = [v.rw_frame] /\ s.rc_stack = inl_reach_call_frame p::p.rc_stack /\
  w.rw_occ_stack = inl_reach_call_occ v::v.rw_occ_stack /\
  w.rw_suspended = v.rw_suspended /\ t.rc_stack = z.rc_stack /\
  w.rw_activation.ia_fn = v.rw_activation.ia_fn /\
  w.rw_activation.ia_entry = v.rw_activation.ia_entry /\
  t.rc_params = z.rc_params /\ t.rc_state.vs_params = z.rc_state.vs_params /\
  w2n z.rc_state.vs_fmp <= w2n t.rc_state.vs_fmp /\
  w.rw_owner = v.rw_next /\ w.rw_sites = v.rw_sites /\ w.rw_dyn = v.rw_dyn ==>
  inl_reach_clone_snapshot vs C C' lo D site s t w (p,z,v)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `!id. id IN FDOM v.rw_sites ==> FST id < v.rw_next` by
    (fs[inl_reach_aligned_def, inl_site_boundary_def, occurrence_annotation_ok_def,
        ld_joint_erasure_def, EVERY_MEM] >> metis_tac[]) >>
  simp[inl_reach_clone_snapshot_def, SUBMAP_REFL] >>
  simp[FLOOKUP_EXT, FUN_EQ_THM, FLOOKUP_DRESTRICT] >> gen_tac >>
  Cases_on `x IN FDOM v.rw_sites`
  >- (`FST x < v.rw_next` by metis_tac[] >> `FST x <> v.rw_next` by decide_tac >> simp[]) >>
  `FLOOKUP v.rw_sites x = NONE` by fs[flookup_thm] >> simp[]
QED

Theorem inl_reach_clone_snapshot_advance:
  inl_reach_clone_snapshot vs C C' lo D site s t w (p,z,v) /\
  w'.rw_coframes = w.rw_coframes /\ s'.rc_stack = s.rc_stack /\
  w'.rw_occ_stack = w.rw_occ_stack /\ w'.rw_suspended = w.rw_suspended /\
  t'.rc_stack = t.rc_stack /\ w'.rw_activation.ia_fn = w.rw_activation.ia_fn /\
  w'.rw_activation.ia_entry = w.rw_activation.ia_entry /\
  t'.rc_params = t.rc_params /\ t'.rc_state.vs_params = t.rc_state.vs_params /\
  w2n t.rc_state.vs_fmp <= w2n t'.rc_state.vs_fmp /\
  DRESTRICT w'.rw_sites {id | FST id <> w'.rw_owner} =
    DRESTRICT w.rw_sites {id | FST id <> w.rw_owner} /\
  v.rw_dyn SUBMAP w'.rw_dyn ==>
  inl_reach_clone_snapshot vs C C' lo D site s' t' w' (p,z,v)
Proof
  simp[inl_reach_clone_snapshot_def] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Definition inl_reach_clone_resumed_def:
  inl_reach_clone_resumed w v outs q a =
    v with <|rw_next := w.rw_next;
             rw_births := DRESTRICT w.rw_births {id | FST id <> w.rw_owner};
             rw_occ := DRESTRICT v.rw_occ (COMPL (set outs));
             rw_frame := inl_reach_return_frame v.rw_frame outs q.rc_state;
             rw_activation := a|>
End
