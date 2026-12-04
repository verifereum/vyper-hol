Theory functionInlinerSiteReachOrdinaryPost
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteRun functionInlinerSiteRel
  o1LowerDloadOccurrence venomState list

(* Select the witness at the supplied successor cursors. This also covers
   block entry: neither post-instruction nor post-state is recomputed here. *)
Definition inl_reach_ordinary_witness_def:
  inl_reach_ordinary_witness w q u H =
    w with <|
      rw_occ := H;
      rw_frame := w.rw_frame with <|
        if_state := q.rc_state; if_occ := H; if_prov := q.rc_prov;
        if_tvar := q.rc_taint.t_var |>;
      rw_activation := w.rw_activation with <|
        ia_inst := u.rc_inst; ia_state := u.rc_state |>
    |>
End

(* No physical or synthetic call boundary is crossed. The unchanged FMPs
   allow the old dynamic geometry to be reused, just as the unchanged call
   parameters allow reuse of the saved relations. The semantic facts below
   concern the actual successors; they need not already form a boundary. *)
Definition inl_reach_ordinary_post_def:
  inl_reach_ordinary_post vs C C' lo D site s t w q u H <=>
    let v = inl_reach_ordinary_witness w q u H in
      q.rc_stack = s.rc_stack /\ u.rc_stack = t.rc_stack /\
      q.rc_fn = s.rc_fn /\ u.rc_fn = t.rc_fn /\
      q.rc_params = s.rc_params /\ u.rc_params = t.rc_params /\
      q.rc_state.vs_params = s.rc_state.vs_params /\
      u.rc_state.vs_params = t.rc_state.vs_params /\
      q.rc_state.vs_fmp = s.rc_state.vs_fmp /\
      u.rc_state.vs_fmp = t.rc_state.vs_fmp /\
      inl_reach_guarded vs C q /\ inl_reach_active q /\ inl_reach_active u /\
      occ_frame_reachable vs C q.rc_stack q.rc_params q.rc_prov q.rc_taint
        q.rc_fn q.rc_inst q.rc_state
        w.rw_next w.rw_owner w.rw_occ_stack w.rw_births w.rw_occ_params H /\
      occurrence_annotation_ok (dyn_floor C vs) w.rw_next w.rw_owner
        w.rw_occ_stack w.rw_births w.rw_occ_params H
        q.rc_stack q.rc_params q.rc_prov q.rc_state /\
      inl_at_activation vs C' v.rw_activation /\
      inl_site_frame_position site v.rw_frame w.rw_coframes v.rw_activation /\
      inl_R lo D q.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
        (v.rw_frame::w.rw_coframes) u.rc_state /\
      EVERY (\g. inl_available g.if_var g.if_state u.rc_state)
        (v.rw_frame::w.rw_coframes) /\
      EVERY (\g. inl_reach_frame_ghost w.rw_sites w.rw_dyn g
                   u.rc_prov u.rc_taint.t_var) (v.rw_frame::w.rw_coframes) /\
      inl_reach_shared_taint q.rc_taint u.rc_taint /\
      inl_reach_mem_taint lo w.rw_sites w.rw_dyn q.rc_taint u.rc_taint
End

Theorem inl_reach_ordinary_witness_fields:
  (inl_reach_ordinary_witness w q u H).rw_next = w.rw_next /\ (inl_reach_ordinary_witness w q u H).rw_owner = w.rw_owner /\
    (inl_reach_ordinary_witness w q u H).rw_occ_stack = w.rw_occ_stack /\ (inl_reach_ordinary_witness w q u H).rw_births = w.rw_births /\
    (inl_reach_ordinary_witness w q u H).rw_occ_params = w.rw_occ_params /\ (inl_reach_ordinary_witness w q u H).rw_occ = H /\
    (inl_reach_ordinary_witness w q u H).rw_coframes = w.rw_coframes /\ (inl_reach_ordinary_witness w q u H).rw_suspended = w.rw_suspended /\
    (inl_reach_ordinary_witness w q u H).rw_sites = w.rw_sites /\ (inl_reach_ordinary_witness w q u H).rw_dyn = w.rw_dyn /\
    (inl_reach_ordinary_witness w q u H).rw_frame.if_fn = w.rw_frame.if_fn /\
    (inl_reach_ordinary_witness w q u H).rw_frame.if_owner = w.rw_frame.if_owner /\
    (inl_reach_ordinary_witness w q u H).rw_frame.if_var = w.rw_frame.if_var /\
    (inl_reach_ordinary_witness w q u H).rw_frame.if_alloca_id = w.rw_frame.if_alloca_id /\
    (inl_reach_ordinary_witness w q u H).rw_frame.if_state = q.rc_state /\ (inl_reach_ordinary_witness w q u H).rw_frame.if_occ = H /\
    (inl_reach_ordinary_witness w q u H).rw_frame.if_prov = q.rc_prov /\ (inl_reach_ordinary_witness w q u H).rw_frame.if_tvar = q.rc_taint.t_var /\
    (inl_reach_ordinary_witness w q u H).rw_activation.ia_entry = w.rw_activation.ia_entry /\
    (inl_reach_ordinary_witness w q u H).rw_activation.ia_fn = w.rw_activation.ia_fn /\
    (inl_reach_ordinary_witness w q u H).rw_activation.ia_inst = u.rc_inst /\ (inl_reach_ordinary_witness w q u H).rw_activation.ia_state = u.rc_state
Proof
  simp[inl_reach_ordinary_witness_def]
QED

Theorem inl_reach_ordinary_post_ledger_fields:
  inl_reach_ordinary_post vs C C' lo D site s t w q u H ==>
  DROP (LENGTH (inl_reach_ordinary_witness w q u H).rw_coframes) q.rc_stack =
      DROP (LENGTH w.rw_coframes) s.rc_stack /\
    DROP (LENGTH (inl_reach_ordinary_witness w q u H).rw_coframes) (inl_reach_ordinary_witness w q u H).rw_occ_stack =
      DROP (LENGTH w.rw_coframes) w.rw_occ_stack /\
    u.rc_stack = t.rc_stack /\ u.rc_params = t.rc_params /\
    u.rc_state.vs_params = t.rc_state.vs_params
Proof
  simp[inl_reach_ordinary_post_def, inl_reach_ordinary_witness_def] >>
  strip_tac >> simp[]
QED
