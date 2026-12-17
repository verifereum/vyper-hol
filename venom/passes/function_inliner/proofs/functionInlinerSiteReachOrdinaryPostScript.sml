Theory functionInlinerSiteReachOrdinaryPost
Ancestors
  ptrDiscipline runtimeProvenanceSources venomInstProofs
  functionInlinerSiteStep functionInlinerSiteGuard venomExecSemantics ptrTaintClean finite_map pred_set arithmetic
  functionInlinerSiteReachSync functionInlinerSiteRun functionInlinerSiteRel
  o1LowerDloadOccurrence venomState list
  functionInlinerSiteReplayAdvance functionInlinerSiteReplayAdvanceCode
  frameExecutionPrefix lowerDloadPtrRawReachable
  functionInlinerDecodeHeadroom

Theorem inl_reach_next_activation:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inl_site_frame_position site f fs a /\ inl_at_activation vs C' a /\
  active_inst f.if_fn i f.if_state /\ i.inst_opcode <> INVOKE /\
  ~is_terminator i.inst_opcode /\ ~is_terminator a.ia_inst.inst_opcode /\
  step_inst k C i f.if_state = OK sp /\ step_inst fuel C' a.ia_inst a.ia_state = OK tp /\
  active_inst f.if_fn ni (sp with vs_inst_idx := SUC f.if_state.vs_inst_idx) /\
  ni.inst_opcode <> PHI /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
  active_inst a.ia_fn nj (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx) ==>
  ?a'. inl_at_activation vs C' a' /\ a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
       a'.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\ a'.ia_inst = nj /\
       inl_site_frame_position site
         (f with if_state := sp with vs_inst_idx := SUC f.if_state.vs_inst_idx) fs a'
Proof
  strip_tac >> drule_all inl_site_replay_next_activation >> strip_tac >>
  qexists_tac `b` >> simp[] >>
  `active_inst b.ia_fn b.ia_inst b.ia_state` by
    (fs[inl_at_activation_def] >> metis_tac[execution_prefix_active]) >>
  metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup, optionTheory.SOME_11]
QED

Theorem inl_reach_ordinary_control:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inl_site_frame_position site f fs a /\ inl_at_activation vs C' a /\
  wf_function f.if_fn /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
  active_inst f.if_fn i f.if_state /\ i.inst_opcode <> INVOKE /\
  ~is_terminator i.inst_opcode /\ ~is_terminator a.ia_inst.inst_opcode /\
  step_inst k C i f.if_state = OK sp /\ step_inst fuel C' a.ia_inst a.ia_state = OK tp /\
  active_inst a.ia_fn nj (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx) ==>
  ?ni a'. active_inst f.if_fn ni (sp with vs_inst_idx := SUC f.if_state.vs_inst_idx) /\
    inl_at_activation vs C' a' /\ a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
    a'.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\ a'.ia_inst = nj /\
    inl_site_frame_position site (f with if_state := sp with vs_inst_idx := SUC f.if_state.vs_inst_idx) fs a'
Proof
  strip_tac >> drule_all inl_advance_next_fetch >> strip_tac >>
  drule_all inl_reach_next_activation >> metis_tac[]
QED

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
      inl_reach_guarded vs C q /\
      inliner_checked_reachable vs C q.rc_stack q.rc_params q.rc_prov
        q.rc_taint q.rc_fn q.rc_inst q.rc_state /\
      inl_reach_active q /\ inl_reach_active u /\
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
      EVERY (\g. inl_reach_zero_offsets g u.rc_prov u.rc_state)
        (v.rw_frame::w.rw_coframes) /\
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

Theorem scalar_ghost_write:
  inl_reach_frame_ghost sites dyn f tG tt.t_var /\ f.if_tvar = tn.t_var /\
  (i.inst_outputs = [] \/ ?v. i.inst_outputs = [v]) /\
  inl_effect_outputs f fs i j /\
  FDOM post.vs_vars SUBSET FDOM f.if_state.vs_vars UNION set i.inst_outputs /\
  inl_reach_prov sites dyn (occurrence_out f.if_owner HP f.if_occ i sp)
    (out_prov PG f.if_prov i sp) (out_prov tPG tG j tp) /\
  out_taint tt j t SUBSET out_taint tn i f.if_state ==>
  inl_reach_frame_ghost sites dyn
    (f with <| if_state := post;
               if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
               if_prov := step_prov PG f.if_prov i sp;
               if_tvar := (step_taint i f.if_state sp tn).t_var |>)
    (step_prov tPG tG j tp) (step_taint j t tp tt).t_var
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  simp[inl_reach_frame_ghost_def, occurrence_step_def, step_prov_def,
       step_taint_def, op_taint_def] >>
  qx_gen_tac `u` >> strip_tac >> Cases_on `MEM u i.inst_outputs`
  >- (`i.inst_outputs = [u] /\ j.inst_outputs = [f.if_var u]` by
       (fs[inl_effect_outputs_def] >> metis_tac[MEM]) >>
      Cases_on `occurrence_out f.if_owner HP f.if_occ i sp` >>
      Cases_on `out_prov PG f.if_prov i sp` >> Cases_on `out_prov tPG tG j tp` >>
      gvs[set_prov_def, set_var_taint_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT]) >>
  `~MEM (f.if_var u) j.inst_outputs` by
    (gvs[inl_effect_outputs_def, INJ_DEF, MEM_MAP, MEM] >> metis_tac[]) >>
  `u IN FDOM f.if_state.vs_vars` by
    (qpat_x_assum `_ SUBSET _ UNION _`
       (qspec_then `u` mp_tac o REWRITE_RULE[SUBSET_DEF, IN_UNION]) >> simp[]) >>
  rw[set_prov_non_output, set_var_taint_lookup] >>
  fs[inl_reach_frame_ghost_def, op_taint_def]
QED

Theorem inl_reach_live_ghost_coframes:
  EVERY (\g. inl_reach_live_ghost (discarded g.if_owner) sites dyn g tG tt.t_var) fs /\
  inl_effect_outputs f fs i j ==>
  EVERY (\g. inl_reach_live_ghost (discarded g.if_owner) sites dyn g
      (step_prov tPG tG j tp) (step_taint j t tp tt).t_var) fs
Proof
  simp[inl_effect_outputs_def, inl_reach_live_ghost_def, EVERY_MEM,
       MEM_MAP, step_prov_def, step_taint_def, op_taint_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  `~MEM (g.if_var v) (MAP f.if_var i.inst_outputs)` by
    (simp[MEM_MAP] >> metis_tac[]) >>
  simp[set_prov_non_output, set_var_taint_lookup]
QED

Theorem scalar_ghost_coframes:
  EVERY (\g. inl_reach_frame_ghost sites dyn g tG tt.t_var) fs /\
  inl_effect_outputs f fs i j ==>
  EVERY (\g. inl_reach_frame_ghost sites dyn g
      (step_prov tPG tG j tp) (step_taint j t tp tt).t_var) fs
Proof
  mp_tac (Q.INST [`discarded` |-> `K ({}:string set)`]
    (SPEC_ALL inl_reach_live_ghost_coframes)) >>
  simp[inl_reach_live_ghost_def, inl_reach_frame_ghost_def]
QED

Triviality projected_live_lookups:
  inl_frame_projection discarded f s G H tv /\ v NOTIN discarded ==>
  FLOOKUP f.if_occ v = FLOOKUP H v /\
  FLOOKUP f.if_prov v = FLOOKUP G v /\
  FLOOKUP f.if_tvar v = FLOOKUP tv v
Proof
  simp[inl_frame_projection_def, FLOOKUP_DRESTRICT, inl_decode_mask_tvar_unmasked]
QED

Theorem inl_reach_live_ghost_step:
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\
  inl_frame_projection discarded f s G H tn.t_var /\
  inl_frame_projection (discarded DIFF set i.inst_outputs) g post
    (step_prov PG G i sp) (occurrence_step f.if_owner HP H i sp)
    (step_taint i s sp tn).t_var /\
  g.if_var = f.if_var /\ inl_effect_outputs f fs i j /\
  (i.inst_outputs = [] \/ ?v. i.inst_outputs = [v]) /\
  FDOM post.vs_vars SUBSET FDOM s.vs_vars UNION set i.inst_outputs /\
  inl_reach_prov sites dyn (occurrence_out f.if_owner HP H i sp)
    (out_prov PG G i sp) (out_prov tPG tG j tp) /\
  out_taint tt j t SUBSET out_taint tn i s ==>
  inl_reach_live_ghost (discarded DIFF set i.inst_outputs) sites dyn g
    (step_prov tPG tG j tp) (step_taint j t tp tt).t_var
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  pure_rewrite_tac [inl_reach_live_ghost_def] >>
  qx_gen_tac `v` >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `v IN FDOM post.vs_vars` by gvs[inl_frame_projection_def] >>
  `FLOOKUP g.if_occ v = FLOOKUP (occurrence_step f.if_owner HP H i sp) v /\
   FLOOKUP g.if_prov v = FLOOKUP (step_prov PG G i sp) v /\
   FLOOKUP g.if_tvar v = FLOOKUP (step_taint i s sp tn).t_var v` by
    (mp_tac (Q.INST [`f` |-> `g`, `s` |-> `post`,
       `discarded` |-> `discarded DIFF set i.inst_outputs`,
       `G` |-> `step_prov PG G i sp`, `H` |-> `occurrence_step f.if_owner HP H i sp`,
       `tv` |-> `(step_taint i s sp tn).t_var`]
       (SPEC_ALL projected_live_lookups)) >> asm_rewrite_tac[]) >>
  asm_simp_tac (srw_ss()) [occurrence_step_def, step_prov_def, step_taint_def,
    op_taint_def] >>
  Cases_on `MEM v i.inst_outputs`
  >- (`i.inst_outputs = [v] /\ j.inst_outputs = [f.if_var v]` by
        (fs[inl_effect_outputs_def] >> metis_tac[MEM]) >>
      Cases_on `occurrence_out f.if_owner HP H i sp` >>
      Cases_on `out_prov PG G i sp` >> Cases_on `out_prov tPG tG j tp` >>
      gvs[set_prov_def, set_var_taint_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT]) >>
  `~MEM (f.if_var v) j.inst_outputs` by
    (gvs[inl_effect_outputs_def, INJ_DEF, MEM_MAP, MEM] >> metis_tac[]) >>
  `v IN FDOM s.vs_vars /\ v NOTIN discarded` by
    (qpat_assum `_ SUBSET _ UNION _`
       (qspec_then `v` mp_tac o REWRITE_RULE [SUBSET_DEF, IN_UNION]) >>
     fs[]) >>
  qpat_assum `inl_reach_live_ghost discarded sites dyn f tG tt.t_var`
    (qspec_then `v` mp_tac o PURE_REWRITE_RULE [inl_reach_live_ghost_def]) >>
  impl_tac >- fs[inl_frame_projection_def] >>
  simp[set_prov_non_output, set_var_taint_lookup] >>
  fs[inl_frame_projection_def, FLOOKUP_DRESTRICT, inl_decode_mask_tvar_unmasked,
    op_taint_def]
QED

Triviality inl_reach_zero_offset_step:
  inl_reach_zero_offsets f tG t /\ inl_effect_outputs f fs i j /\
  (!v. ~MEM v i.inst_outputs ==> lookup_var v sp = lookup_var v f.if_state) /\
  (!v. ~MEM v j.inst_outputs ==> lookup_var v tp = lookup_var v t) /\
  (!out b c x.
     i.inst_outputs = [out] /\ ~retpc_var f.if_fn out /\
     occurrence_out f.if_owner HP f.if_occ i sp = NONE /\
     out_prov PG f.if_prov i sp = SOME (b,0) /\
     out_prov tPG tG j tp = SOME (c,0) /\ lookup_var out sp = SOME x ==>
     ?y. lookup_var (f.if_var out) tp = SOME y /\ x - n2w b = y - n2w c) ==>
  inl_reach_zero_offsets
    (f with <|if_state := sp with vs_inst_idx := si;
              if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
              if_prov := step_prov PG f.if_prov i sp|>)
    (step_prov tPG tG j tp) (tp with vs_inst_idx := ti)
Proof
  simp[inl_reach_zero_offsets_def, lookup_var_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  Cases_on `MEM v i.inst_outputs`
  >- (`i.inst_outputs = [v]` by
       (Cases_on `i.inst_outputs` >> fs[] >>
        rename1 `i.inst_outputs = h::rest` >>
        Cases_on `rest` >>
        Cases_on `out_prov PG f.if_prov i sp` >>
        gvs[step_prov_def, set_prov_def, FLOOKUP_DRESTRICT]) >>
      `j.inst_outputs = [f.if_var v]` by fs[inl_effect_outputs_def] >>
      Cases_on `occurrence_out f.if_owner HP f.if_occ i sp` >>
      Cases_on `out_prov PG f.if_prov i sp` >>
      Cases_on `out_prov tPG tG j tp` >>
      gvs[occurrence_step_def, step_prov_def, set_prov_def,
          FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >>
      metis_tac[]) >>
  `~MEM (f.if_var v) j.inst_outputs` by
    (fs[inl_effect_outputs_def, MEM_MAP, INJ_DEF] >> metis_tac[]) >>
  `FLOOKUP sp.vs_vars v = FLOOKUP f.if_state.vs_vars v /\
    FLOOKUP tp.vs_vars (f.if_var v) = FLOOKUP t.vs_vars (f.if_var v)` by
    metis_tac[] >>
  fs[occurrence_step_def, step_prov_def, set_prov_non_output, lookup_var_def] >>
  metis_tac[]
QED

Triviality inl_reach_zero_coframes_step:
  EVERY (\g. inl_reach_zero_offsets g tG t) fs /\
  inl_effect_outputs f fs i j /\
  (!v. ~MEM v j.inst_outputs ==> lookup_var v tp = lookup_var v t) ==>
  EVERY (\g. inl_reach_zero_offsets g
    (step_prov tPG tG j tp) (tp with vs_inst_idx := ti)) fs
Proof
  simp[EVERY_MEM, inl_reach_zero_offsets_def] >> rpt strip_tac >>
  `v IN FDOM g.if_state.vs_vars` by fs[lookup_var_def, flookup_thm] >>
  `~MEM (g.if_var v) j.inst_outputs` by
    (fs[inl_effect_outputs_def, MEM_MAP] >> metis_tac[]) >>
  `lookup_var (g.if_var v) tp = lookup_var (g.if_var v) t` by
    metis_tac[] >>
  fs[step_prov_def, set_prov_non_output, lookup_var_def] >> metis_tac[]
QED

Theorem inl_reach_zero_offsets_step:
  EVERY (\g. inl_reach_zero_offsets g tG t) (f::fs) /\
  inl_effect_outputs f fs i j /\
  ~is_terminator i.inst_opcode /\ ~is_terminator j.inst_opcode /\
  step_inst fuel C i f.if_state = OK sp /\ step_inst tfuel C' j t = OK tp /\
  (!out b c x.
     i.inst_outputs = [out] /\ ~retpc_var f.if_fn out /\
     occurrence_out f.if_owner HP f.if_occ i sp = NONE /\
     out_prov PG f.if_prov i sp = SOME (b,0) /\
     out_prov tPG tG j tp = SOME (c,0) /\ lookup_var out sp = SOME x ==>
     ?y. lookup_var (f.if_var out) tp = SOME y /\ x - n2w b = y - n2w c) ==>
  !ti si vars. EVERY (\g. inl_reach_zero_offsets g
       (step_prov tPG tG j tp) (tp with vs_inst_idx := ti))
    ((f with <|if_state := sp with vs_inst_idx := si;
               if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
               if_prov := step_prov PG f.if_prov i sp; if_tvar := vars|>)::fs)
Proof
  simp[EVERY_DEF] >> strip_tac >> rpt gen_tac >>
  `(!v. ~MEM v i.inst_outputs ==> lookup_var v sp = lookup_var v f.if_state) /\
   (!v. ~MEM v j.inst_outputs ==> lookup_var v tp = lookup_var v t)` by
    metis_tac[step_preserves_non_output_vars] >>
  conj_tac
  >- (drule_all_then (mp_tac o Q.SPECL [`ti`, `si`]) inl_reach_zero_offset_step >>
      simp[inl_reach_zero_offsets_def]) >>
  drule_all inl_reach_zero_coframes_step >> simp[]
QED

Theorem inl_reach_checked_next:
  inliner_checked_reachable vs C stk PG G tn fn i s /\
  active_inst fn i s /\ inliner_allocation_fits vs C i s /\
  inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  step_inst fuel C i s = OK sp /\
  active_inst fn j (sp with vs_inst_idx := SUC s.vs_inst_idx) ==>
  inliner_checked_reachable vs C stk PG (step_prov PG G i sp)
    (step_taint i s sp tn) fn j (sp with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  simp[inliner_checked_reachable_def] >> strip_tac >>
  irule frame_reachable_while_next >> simp[] >> metis_tac[]
QED

Theorem inl_reach_ordinary_post_step:
  guarded_frame_reachable vs C stk PG G tn fn i s /\
  occ_frame_reachable vs C stk PG G tn fn i s n a U B HP H /\
  active_inst fn i s /\ inliner_allocation_fits vs C i s /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  occurrence_annotation_ok (dyn_floor C vs) n a U B HP H stk PG G s /\
  (i.inst_opcode = DALLOCA ==> dyn_floor C vs <= w2n s.vs_fmp) /\
  ((i.inst_opcode = ADD \/ i.inst_opcode = SUB) ==>
   !o1 o2. i.inst_operands = [o1;o2] ==>
     op_prov G o1 = NONE \/ op_prov G o2 = NONE) /\
  step_inst fuel C i s = OK sp /\
  active_inst fn j (sp with vs_inst_idx := SUC s.vs_inst_idx) ==>
  guarded_frame_reachable vs C stk PG (step_prov PG G i sp)
    (step_taint i s sp tn) fn j (sp with vs_inst_idx := SUC s.vs_inst_idx) /\
  occ_frame_reachable vs C stk PG (step_prov PG G i sp)
    (step_taint i s sp tn) fn j (sp with vs_inst_idx := SUC s.vs_inst_idx)
    n a U (occurrence_sites_step a B i sp) HP (occurrence_step a HP H i sp) /\
  occurrence_annotation_ok (dyn_floor C vs) n a U (occurrence_sites_step a B i sp) HP
    (occurrence_step a HP H i sp) stk PG (step_prov PG G i sp)
    (sp with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >> rpt conj_tac
  >- (drule_all guarded_frame_reachable_next >> simp[])
  >- (drule_all occ_frame_reachable_next >> simp[]) >>
  drule_all occurrence_annotation_next >> simp[]
QED

Theorem inl_reach_ordinary_post_step_no_dalloca_add_sub:
  guarded_frame_reachable vs C stk PG G tn fn i s /\
  occ_frame_reachable vs C stk PG G tn fn i s n a U B HP H /\
  active_inst fn i s /\ inliner_allocation_fits vs C i s /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  occurrence_annotation_ok (dyn_floor C vs) n a U B HP H stk PG G s /\
  i.inst_opcode <> DALLOCA /\ i.inst_opcode <> ADD /\ i.inst_opcode <> SUB /\
  step_inst fuel C i s = OK sp /\
  active_inst fn j (sp with vs_inst_idx := SUC s.vs_inst_idx) ==>
  guarded_frame_reachable vs C stk PG (step_prov PG G i sp)
    (step_taint i s sp tn) fn j (sp with vs_inst_idx := SUC s.vs_inst_idx) /\
  occ_frame_reachable vs C stk PG (step_prov PG G i sp)
    (step_taint i s sp tn) fn j (sp with vs_inst_idx := SUC s.vs_inst_idx)
    n a U (occurrence_sites_step a B i sp) HP (occurrence_step a HP H i sp) /\
  occurrence_annotation_ok (dyn_floor C vs) n a U (occurrence_sites_step a B i sp) HP
    (occurrence_step a HP H i sp) stk PG (step_prov PG G i sp)
    (sp with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  `i.inst_opcode = DALLOCA ==> dyn_floor C vs <= w2n s.vs_fmp` by simp[] >>
  `(i.inst_opcode = ADD \/ i.inst_opcode = SUB) ==>
   !o1 o2. i.inst_operands = [o1;o2] ==>
     op_prov G o1 = NONE \/ op_prov G o2 = NONE` by simp[] >>
  drule_all inl_reach_ordinary_post_step >> simp[]
QED

Theorem inl_reach_post_available:
  EVERY (\g. inl_available g.if_var g.if_state t) (f::fs) /\
  inl_effect_outputs f fs i j /\
  FDOM sp.vs_vars = FDOM f.if_state.vs_vars UNION set i.inst_outputs /\
  FDOM tp.vs_vars = FDOM t.vs_vars UNION set j.inst_outputs /\
  sp.vs_labels = t.vs_labels /\ tp.vs_labels = t.vs_labels ==>
  inl_available f.if_var sp tp /\ EVERY (\g. inl_available g.if_var g.if_state tp) fs
Proof
  simp[inl_effect_outputs_def, EVERY_MEM, inl_available_def, lookup_var_def,
       FLOOKUP_DEF, MEM_MAP] >> metis_tac[]
QED

Theorem inl_reach_post_available_shift:
  EVERY (\g. inl_available g.if_var g.if_state t) (f::fs) /\
  inl_effect_outputs f fs i j /\
  FDOM sp.vs_vars = FDOM f.if_state.vs_vars UNION set i.inst_outputs /\
  FDOM tp.vs_vars = FDOM t.vs_vars UNION set j.inst_outputs /\
  sp.vs_labels = t.vs_labels /\ tp.vs_labels = t.vs_labels ==>
  EVERY (\g. inl_available g.if_var g.if_state (tp with vs_inst_idx := tk))
    ((f with <|if_state := sp with vs_inst_idx := sk;
               if_occ := H; if_prov := G; if_tvar := tv|>)::fs)
Proof
  strip_tac >> drule_all inl_reach_post_available >>
  simp[EVERY_MEM, inl_available_def, lookup_var_def]
QED
