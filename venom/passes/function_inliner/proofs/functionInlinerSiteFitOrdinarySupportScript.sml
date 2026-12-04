Theory functionInlinerSiteFitOrdinarySupport
Ancestors
  functionInlinerSiteFitDynamic functionInlinerSiteFitBoundary
  functionInlinerSiteFitVars functionInlinerSiteFitStatic functionInlinerSiteShape
  functionInlinerSiteStep functionInlinerSiteRun functionInlinerSiteGuard
  functionInlinerSiteRel memLocDefs
  o1LowerDloadGhost o1LowerDloadOccurrence lowerDloadOwnership taintAgree
  pointerConfinedDefs o1PassContract contextCodegenRelProps venomExecProofs
  ptrDiscipline contextCodegenRel venomExecSemantics frameJointTransition
  frameOriginUpdates frameExecutionHistory lowerDloadDefs
  venomInstProps venomInst venomWf unitTransformDefs unitShapeDefs
  functionInlinerContract contextRawReachable frameRawProjection
  ctxLookupAgree ctxLookupAgreeHelpers vyperCompiler venomState
  frameExecutionPrefix functionInlinerSiteLayout arithmetic
  o1LowerDloadJointRelation o1LowerDloadJointScalar frameRelocationGuardedValues
  frameRelocationCleanValueSteps frameRelocationScalarSteps
  words
  finite_map pred_set list
  functionInlinerSiteFitAllocNext[qualified] functionInlinerSiteFitAvailability

(* Allocation replay imports an unrelated lowering predicate of this name. *)
val _ = Parse.hide "target_post";

(* The affine test depends only on syntactic pointer support, not on the
   global (unguarded) access invariant. *)
Theorem inl_fit_affine_prov:
  frame_reachable vs C stk PG G tn fn i s /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\ active_inst fn i s /\
  MEM i.inst_opcode [ADD; SUB] /\ i.inst_operands = [a; b] ==>
  op_prov G b = NONE \/ i.inst_opcode = ADD /\ op_prov G a = NONE
Proof
  strip_tac >>
  drule frame_reachable_prov_support >>
  disch_then (qspec_then `P` mp_tac) >> simp[] >> strip_tac >>
  `fn_ptr_ok P fn` by fs[EVERY_MEM] >>
  `affine_pointer_ops fn (ptr_roots P fn)` by fs[fn_ptr_ok_def] >>
  qpat_x_assum `fn_ptr_ok P fn` kall_tac >>
  qpat_x_assum `EVERY (fn_ptr_ok P) C.ctx_functions` kall_tac >>
  `?bb. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    (fs[active_inst_def] >> metis_tac[MEM_EL]) >>
  qpat_x_assum `affine_pointer_ops _ _`
    (mp_tac o SRULE [affine_pointer_ops_def, LET_THM]) >>
  disch_then (qspecl_then [`bb`, `i`, `a`, `b`] mp_tac) >>
  simp[] >> strip_tac >> Cases_on `a` >> Cases_on `b` >>
  gvs[op_prov_def, FLOOKUP_DEF, SUBSET_DEF, fn_pv_def] >> metis_tac[]
QED

Theorem inl_fit_ordinary_source_next:
  inl_fit_live vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h) /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\ i.inst_opcode <> ALLOCA /\
  i.inst_opcode <> DALLOCA /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?j n owner U B HP H f fs a suspended sites dyn.
    inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
      n owner U B HP H f fs a suspended sites dyn /\
    occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
    q' = JointConfig stk PG (step_prov PG G i post) (step_taint i s post tn)
      fn j (post with vs_inst_idx := SUC s.vs_inst_idx) oms
      (origin_step PG om i post) hs
      (h ++ [OriginOrdinary fuel post;
             OriginObserve (OriginSnapshot fn PG (step_prov PG G i post)
               (origin_step PG om i post) j (post with vs_inst_idx := SUC s.vs_inst_idx))]) /\
    active_inst fn j (post with vs_inst_idx := SUC s.vs_inst_idx) /\
    guarded_frame_reachable vs C stk PG (step_prov PG G i post)
      (step_taint i s post tn) fn j (post with vs_inst_idx := SUC s.vs_inst_idx) /\
    occ_frame_reachable vs C stk PG (step_prov PG G i post)
      (step_taint i s post tn) fn j (post with vs_inst_idx := SUC s.vs_inst_idx)
      n owner U B HP (occurrence_step owner HP H i post) /\
    occurrence_annotation_ok (dyn_floor C vs) n owner U B HP
      (occurrence_step owner HP H i post) stk PG (step_prov PG G i post)
      (post with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  simp[inl_fit_live_def, joint_transition_ordinary] >> strip_tac >>
  rename1 `active_inst fn j (post with vs_inst_idx := SUC s.vs_inst_idx)` >>
  qexistsl_tac [`j`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,`sites`,`dyn`] >>
  simp[] >> conj_tac
  >- (irule guarded_frame_reachable_next >>
      simp[inliner_allocation_fits_def,dalloca_no_wrap_def] >> qexists_tac `fuel` >> simp[]) >>
  `occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H` by
    fs[inl_site_boundary_def] >>
  `(i.inst_opcode = ADD \/ i.inst_opcode = SUB) ==>
   !p q. i.inst_operands = [p;q] ==> op_prov G p = NONE \/ op_prov G q = NONE` by
    (`frame_reachable vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
     rpt strip_tac >>
     `MEM i.inst_opcode [ADD; SUB]` by simp[] >>
     drule_all inl_fit_affine_prov >> simp[DISJ_COMM]) >>
  conj_tac
  >- (drule_all occ_frame_reachable_next >> simp[occurrence_sites_step_def]) >>
  drule occurrence_annotation_next >>
  disch_then (qspecl_then [`post`,`i`,`SUC s.vs_inst_idx`,`fuel`,`C`] mp_tac) >>
  simp[occurrence_sites_step_def] >> metis_tac[]
QED

Theorem inl_fit_source_shape:
  inliner_shape_ok C /\ raw_reachable vs C fn i s ==>
  wf_function fn /\ inst_wf i /\ inst_shape_ok i /\ opaque_use_ok fn /\
  canonical_param_prefix fn /\ retpc_shape_ok fn
Proof
  strip_tac >> drule_all inl_fit_reachable_fn_shape >> strip_tac >>
  `active_inst fn i s` by metis_tac[raw_reachable_active] >>
  fs[o1_fn_shape_def, fn_inst_wf_def, fn_shape_ok_def] >>
  conj_tac >- (fs[active_inst_def] >> metis_tac[MEM_EL]) >>
  metis_tac[EVERY_active_inst]
QED

Theorem inl_fit_ordinary_access:
  inliner_guarded_access lo C vs /\ guarded_frame_reachable vs C stk PG G tn fn i s /\
  (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
  access_ok lo G (fn with fn_blocks := []) i s /\ taint_ok fn tn i s
Proof
  strip_tac >> fs[inliner_guarded_access_def] >>
  first_x_assum drule >> strip_tac >>
  fs[access_ok_def, in_revert_forward_def, revert_forward_at_def, lookup_block_def, FIND_def, INDEX_FIND_def] >>
  metis_tac[]
QED

(* With an already-advanced activation and effect relation, all saved
   activations and all static occurrence geometry remain unchanged. *)

Theorem inl_fit_ordinary_reassemble_at:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occ_frame_reachable vs C stk PG G' tn' fn j s' n owner U B HP H' /\
  f' = f with <| if_state := s'; if_prov := G'; if_occ := H'; if_tvar := tn'.t_var |> /\
  inl_at_activation vs C' a' /\ inl_site_frame_position site f' fs a' /\
  inl_R lo D tn' sites dyn (inl_site_clone_ids site) (f'::fs) a'.ia_state /\
  EVERY (\p. inl_available p.if_var p.if_state a'.ia_state) (f'::fs) /\
  a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
  a'.ia_state.vs_params = a.ia_state.vs_params /\ s'.vs_params = s.vs_params /\
  a'.ia_state.vs_fmp = a.ia_state.vs_fmp /\ s'.vs_fmp = s.vs_fmp ==>
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G' tn' fn j s' oms' om' hs' h')
    n owner U B HP H' f' fs a' suspended sites dyn
Proof
  strip_tac >>
  `!xs Y. inl_saved_activations vs C' lo D site sites dyn a xs Y suspended ==>
          inl_saved_activations vs C' lo D site sites dyn a' xs Y suspended` by
    (rpt strip_tac >> irule functionInlinerSiteFitAllocNextTheory.inl_fit_saved_advance >>
     qexistsl_tac [`a`,`dyn`,`sites`] >> simp[SUBMAP_REFL]) >>
  qhdtm_x_assum `inl_site_boundary` (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  simp[inl_site_boundary_def] >>
  conj_tac >-
    (qpat_x_assum `inl_dynamic_geometry _ _ _ _` mp_tac >>
     simp[inl_dynamic_geometry_def] >> metis_tac[]) >>
  Cases_on `fs` >- (fs[] >> metis_tac[]) >>
  Cases_on `t` >> fs[] >> metis_tac[]
QED

Theorem inl_fit_ordinary_reassemble:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occ_frame_reachable vs C stk PG G' tn' fn j s' n owner U B HP H' /\
  guarded_frame_reachable vs C stk PG G' tn' fn j s' /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H' stk PG G' s' /\
  f' = f with <| if_state := s'; if_prov := G'; if_occ := H'; if_tvar := tn'.t_var |> /\
  inl_at_activation vs C' a' /\ inl_site_frame_position site f' fs a' /\
  inl_R lo D tn' sites dyn (inl_site_clone_ids site) (f'::fs) a'.ia_state /\
  EVERY (\p. inl_available p.if_var p.if_state a'.ia_state) (f'::fs) /\
  a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
  a'.ia_state.vs_params = a.ia_state.vs_params /\ s'.vs_params = s.vs_params /\
  a'.ia_state.vs_fmp = a.ia_state.vs_fmp /\ s'.vs_fmp = s.vs_fmp ==>
  inl_fit_live vs C C' lo D site (JointConfig stk PG G' tn' fn j s' oms' om' hs' h')
Proof
  strip_tac >> simp[inl_fit_live_def] >>
  qexistsl_tac [`n`,`owner`,`U`,`B`,`HP`,`H'`,`f'`,`fs`,`a'`,`suspended`,`sites`,`dyn`] >>
  simp[] >> drule inl_fit_ordinary_reassemble_at >> disch_then irule >> gvs[]
QED

Theorem inl_fit_ordinary_advance_frames:
  step_inst_base i s = OK post /\ step_inst_base j t = OK target_post /\
  ~is_terminator i.inst_opcode /\ ~is_terminator j.inst_opcode /\
  i.inst_opcode <> PHI /\ j.inst_opcode <> PHI /\
  i.inst_opcode <> INVOKE /\ j.inst_opcode <> INVOKE /\
  inst_wf i /\ inst_wf j /\ j.inst_outputs = MAP f.if_var i.inst_outputs /\
  f.if_state = s /\
  EVERY (\p. inl_available p.if_var p.if_state t) (f::fs) /\
  f0 = f with <| if_state := post; if_occ := H; if_prov := G; if_tvar := tn.t_var |> /\
  inl_R lo D tn sites dyn clone_ids (f0::fs) target_post ==>
  inl_R lo D tn sites dyn clone_ids ((f0 with if_state := (post with vs_inst_idx := SUC
    s.vs_inst_idx))::fs) (target_post with vs_inst_idx := SUC t.vs_inst_idx) /\
  EVERY (\p. inl_available p.if_var p.if_state (target_post with vs_inst_idx := SUC t.vs_inst_idx))
    ((f0 with if_state := (post with vs_inst_idx := SUC s.vs_inst_idx))::fs)
Proof
  simp[LET_THM] >> strip_tac >>
  `post.vs_inst_idx = s.vs_inst_idx /\ target_post.vs_inst_idx = t.vs_inst_idx` by
    metis_tac[step_inst_base_preserves_inst_idx] >>
  conj_tac >-
    (drule inl_R_next_inst >> simp[next_inst_def, ADD1]) >>
  `step_inst 0 C i s = OK post /\ step_inst 0 C j t = OK target_post` by
    simp[step_inst_non_invoke] >>
  `post.vs_labels = s.vs_labels /\ target_post.vs_labels = t.vs_labels` by
    metis_tac[step_preserves_labels] >>
  `FDOM post.vs_vars = FDOM s.vs_vars UNION set i.inst_outputs /\
   FDOM target_post.vs_vars = FDOM t.vs_vars UNION set j.inst_outputs` by
    metis_tac[step_inst_base_fdom] >>
  fs[] >> conj_tac >-
    (irule inl_fit_available_extend >> qexistsl_tac [`i.inst_outputs`,`s`,`t`] >> gvs[]) >>
  fs[EVERY_MEM] >> rpt strip_tac >> rename1 `MEM p fs` >>
  irule inl_fit_available_extend >> qexistsl_tac [`[]`,`p.if_state`,`t`] >>
  fs[SUBSET_DEF]
QED

Theorem inl_fit_static_floor:
  ld_joint_geometry sites FEMPTY lo owners ==>
  ld_dyn_floor_ok (MAX lo (dimword (:256))) lo sites FEMPTY
Proof
  simp[ld_dyn_floor_ok_def, ld_joint_geometry_def] >>
  rpt strip_tac >> res_tac >> decide_tac
QED

Theorem inl_fit_memory_injective:
  ld_joint_geometry sites FEMPTY lo owners /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn s t ==>
  !a b a' b'. inl_memory_demand sites dyn lo {} a b /\
                inl_memory_demand sites dyn lo {} a' b' ==>
                (a = a' <=> b = b')
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  irule inl_memory_demand_injective >>
  qexistsl_tac [`dyn`, `if ctx_has_dalloca C then dyn_floor C vs else MAX lo (dimword (:256))`,
                `lo`, `owners`, `sites`] >> simp[] >>
  Cases_on `ctx_has_dalloca C`
  >- (fs[inl_dynamic_geometry_def] >> metis_tac[]) >>
  `!b z c. FLOOKUP dyn (b,z) <> SOME c` by
    (qpat_x_assum `inl_dynamic_geometry _ _ _ _` mp_tac >>
     simp[inl_dynamic_geometry_def, dyn_floor_def] >> strip_tac >>
     rpt gen_tac >> strip_tac >>
     qpat_x_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _` (drule_then strip_assume_tac) >>
     mp_tac (Q.ISPEC `s.vs_fmp` w2n_lt) >> decide_tac) >>
  simp[] >> metis_tac[inl_fit_static_floor]
QED

Theorem inl_fit_ordinary_range_demands:
  inl_value_agree sites dyn (op_prov H op) (op_prov G op) {} x y /\
  ((MEM (w2n x,len) (source_memory_write_ranges inst s) /\ mem_write_ops inst = SOME io) \/
   (MEM (w2n x,len) (source_memory_read_ranges inst s) /\ mem_read_ops inst = SOME io)) /\
  io.iao_ofst = op /\ access_ok lo G (fn with fn_blocks := []) inst s /\
  occurrence_env_ok fl B owners H G /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo owners /\ inl_dynamic_geometry fl dyn s t ==>
  !k. k < len /\ w2n x+k NOTIN mask ==>
      inl_memory_demand sites dyn lo mask (w2n x+k) (w2n y+k)
Proof
  strip_tac >> rpt strip_tac >>
  `!b c z. FLOOKUP dyn (b,z) = SOME c ==>
            b+z < dimword (:256) /\ c+z < dimword (:256)` by
    (fs[inl_dynamic_geometry_def] >> rpt strip_tac >> res_tac >>
     mp_tac (Q.ISPEC `s.vs_fmp` w2n_lt) >>
     mp_tac (Q.ISPEC `t.vs_fmp` w2n_lt) >> decide_tac) >>
  `~in_revert_forward (fn with fn_blocks := []) s` by
    simp[in_revert_forward_def, revert_forward_at_def, lookup_block_def, FIND_def, INDEX_FIND_def] >>
  irule inl_range_demands >> (conj_tac >- first_assum ACCEPT_TAC) >>
  qexists_tac `len` >> (conj_tac >- first_assum ACCEPT_TAC) >>
  irule inl_access_range >> (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl_tac [`B`,`G`,`H`,`fl`,`fn with fn_blocks := []`,`inst`,`io`,`op`,`owners`,`s`] >> simp[]
QED

Theorem inl_fit_eval_mapped:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  f.if_tvar = tn.t_var /\ (!v. op = Var v ==> ~retpc_var f.if_fn v) /\
  eval_operand op f.if_state = SOME x ==>
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
        (op_taint tn op) x y
Proof
  strip_tac >>
  `inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels` by
    fs[inl_R_def, LET_THM] >>
  drule_all inl_eval_operand >> disch_then (qspec_then `tn` mp_tac) >>
  `(tn with t_var := f.if_tvar) = tn` by simp[taint_component_equality] >>
  Cases_on `op` >> simp[inl_map_operand_def]
QED

Theorem inl_fit_eval_clean_mapped:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  (!v. op = Var v ==> ~retpc_var f.if_fn v) /\
  op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = NONE /\ op_taint tn op = {} /\
  eval_operand op f.if_state = SOME x ==>
  eval_operand (inl_map_operand f.if_var op) t = SOME x
Proof
  strip_tac >> drule_all inl_fit_eval_mapped >>
  simp[inl_value_agree_def] >> metis_tac[word_agree_except_empty]
QED

Theorem inl_fit_ordinary_scalar_operand:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\ opaque_use_ok fn /\ active_inst fn i s /\
  MEM op i.inst_operands /\
  ~MEM i.inst_opcode [INVOKE;LT;GT;EQ;ASSIGN;PHI;RET;RETFMP;DRET] /\
  ~is_pointer_preserving_op i.inst_opcode /\
  (FILTER ($= op) i.inst_operands = [op] ==>
   !ops. mem_read_ops i = SOME ops \/ mem_write_ops i = SOME ops ==> ops.iao_ofst <> op) /\
  (i.inst_opcode = MUL ==> !b. i.inst_operands = [op;b] \/ i.inst_operands = [b;op] ==>
       op_taint tn b <> {} \/ (eval_operand b s <> SOME 0w /\ eval_operand b s <> SOME 1w)) /\
  ~MEM i.inst_opcode [SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE] ==>
  op_prov G op = NONE /\ op_prov H op = NONE /\ op_taint tn op = {} /\
  (!v. op = Var v ==> ~retpc_var fn v)
Proof
  strip_tac >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  `op_prov G op = NONE /\ op_prov H op = NONE` by
    (drule inl_scalar_operand_provenance >> disch_then (qspec_then `op` mp_tac) >>
     impl_tac >- (fs[] >> metis_tac[]) >> simp[]) >>
  `op_taint tn op = {}` by
    (Cases_on `op_taint tn op = {}` >> simp[] >>
     qpat_assum `taint_ok fn tn i s`
       (qspec_then `op` mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [taint_ok_def]) >>
     fs[] >> metis_tac[]) >>
  simp[] >> gen_tac >> disch_tac >> irule ld_active_operand_non_retpc >>
  simp[] >> qexistsl_tac [`i`,`s`] >> fs[retpc_use_ok_def]
QED

(* All opcode families discharge the same effect interface.  The activation
   supplied by layout advancement uses the target post-state, not a second
   existential execution which might end elsewhere. *)

Theorem inl_fit_ordinary_finish_at:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  guarded_frame_reachable vs C stk PG (step_prov PG G i post)
    (step_taint i s post tn) fn next (post with vs_inst_idx := SUC s.vs_inst_idx) /\
  occ_frame_reachable vs C stk PG (step_prov PG G i post)
    (step_taint i s post tn) fn next (post with vs_inst_idx := SUC s.vs_inst_idx)
    n owner U B HP (occurrence_step owner HP H i post) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP
    (occurrence_step owner HP H i post) stk PG (step_prov PG G i post)
    (post with vs_inst_idx := SUC s.vs_inst_idx) /\
  step_inst_base i s = OK post /\
  step_inst_base a.ia_inst a.ia_state = OK target_post /\
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i
    (OK post) (OK target_post) /\
  ~is_terminator i.inst_opcode /\ ~is_terminator a.ia_inst.inst_opcode /\
  ~MEM i.inst_opcode [PHI;INVOKE;DALLOCA;SETFMP;DRET] /\
  ~MEM a.ia_inst.inst_opcode [PHI;INVOKE;DALLOCA;SETFMP;DRET] /\
  inst_wf i /\ inst_wf a.ia_inst /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  f' = f with <| if_state := post with vs_inst_idx := SUC s.vs_inst_idx;
       if_occ := occurrence_step owner HP H i post;
       if_prov := step_prov PG G i post; if_tvar := (step_taint i s post tn).t_var |> /\
  a' = a with <| ia_inst := target_next;
                 ia_state := target_post with vs_inst_idx := SUC a.ia_state.vs_inst_idx |> /\
  inl_at_activation vs C' a' /\ inl_site_frame_position site f' fs a' ==>
  guarded_frame_reachable vs C stk PG (step_prov PG G i post)
    (step_taint i s post tn) fn next (post with vs_inst_idx := SUC s.vs_inst_idx) /\
  inl_site_boundary vs C C' lo D site
    (JointConfig stk PG (step_prov PG G i post) (step_taint i s post tn)
      fn next (post with vs_inst_idx := SUC s.vs_inst_idx) oms' om' hs' h')
    n owner U B HP (occurrence_step owner HP H i post) f' fs a' suspended sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP
    (occurrence_step owner HP H i post) stk PG (step_prov PG G i post)
    (post with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >> conj_tac >- simp[] >> reverse conj_tac >- simp[] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  qabbrev_tac `f0 = f with <| if_state := post;
    if_occ := occurrence_step owner HP H i post;
    if_prov := step_prov PG G i post; if_tvar := (step_taint i s post tn).t_var |>` >>
  `inl_R lo D (step_taint i s post tn) sites dyn (inl_site_clone_ids site) (f0::fs) target_post` by
    fs[inl_effect_result_def, Abbr`f0`, LET_THM] >>
  rpt (qpat_x_assum `~MEM _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  qpat_assum `Abbrev _` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all inl_fit_ordinary_advance_frames >>
  simp[LET_THM, Abbr`f0`] >> strip_tac >>
  `post.vs_fmp = s.vs_fmp /\ target_post.vs_fmp = a.ia_state.vs_fmp` by
    (fs[] >> metis_tac[step_inst_base_OK_fmp_frame]) >>
  `step_inst 0 C i s = OK post /\ step_inst 0 C a.ia_inst a.ia_state = OK target_post` by
    fs[step_inst_non_invoke] >>
  `post.vs_params = s.vs_params /\ target_post.vs_params = a.ia_state.vs_params` by
    metis_tac[step_preserves_params] >>
  drule inl_fit_ordinary_reassemble_at >> disch_then irule >> gvs[]
QED

Theorem inl_fit_ordinary_finish:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  guarded_frame_reachable vs C stk PG (step_prov PG G i post)
    (step_taint i s post tn) fn next (post with vs_inst_idx := SUC s.vs_inst_idx) /\
  occ_frame_reachable vs C stk PG (step_prov PG G i post)
    (step_taint i s post tn) fn next (post with vs_inst_idx := SUC s.vs_inst_idx)
    n owner U B HP (occurrence_step owner HP H i post) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP
    (occurrence_step owner HP H i post) stk PG (step_prov PG G i post)
    (post with vs_inst_idx := SUC s.vs_inst_idx) /\
  step_inst_base i s = OK post /\
  step_inst_base a.ia_inst a.ia_state = OK target_post /\
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f fs HP PG i
    (OK post) (OK target_post) /\
  ~is_terminator i.inst_opcode /\ ~is_terminator a.ia_inst.inst_opcode /\
  ~MEM i.inst_opcode [PHI;INVOKE;DALLOCA;SETFMP;DRET] /\
  ~MEM a.ia_inst.inst_opcode [PHI;INVOKE;DALLOCA;SETFMP;DRET] /\
  inst_wf i /\ inst_wf a.ia_inst /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  f' = f with <| if_state := post with vs_inst_idx := SUC s.vs_inst_idx;
       if_occ := occurrence_step owner HP H i post;
       if_prov := step_prov PG G i post; if_tvar := (step_taint i s post tn).t_var |> /\
  a' = a with <| ia_inst := target_next;
                 ia_state := target_post with vs_inst_idx := SUC a.ia_state.vs_inst_idx |> /\
  inl_at_activation vs C' a' /\ inl_site_frame_position site f' fs a' ==>
  inl_fit_live vs C C' lo D site
    (JointConfig stk PG (step_prov PG G i post) (step_taint i s post tn)
      fn next (post with vs_inst_idx := SUC s.vs_inst_idx) oms' om' hs' h')
Proof
  strip_tac >> drule_all inl_fit_ordinary_finish_at >> strip_tac >>
  simp[inl_fit_live_def] >>
  qexistsl_tac [`n`,`owner`,`U`,`B`,`HP`,`occurrence_step owner HP H i post`,
                `f'`,`fs`,`a'`,`suspended`,`sites`,`dyn`] >> simp[]
QED

Theorem inl_fit_boundary_target_wf:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ inst_wf i ==>
  inst_wf a.ia_inst
Proof
  strip_tac >> fs[inl_site_boundary_def] >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  Cases_on `a.ia_fn = site.site_target`
  >- (`fn_inst_wf site.site_target` by
        (fs[inl_site_layout_def, LET_THM] >> metis_tac[inline_one_site_syntax_from_context]) >>
      fs[active_inst_def, fn_inst_wf_def] >> metis_tac[MEM_EL]) >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  `raw_reachable vs C fn i s` by
    metis_tac[occ_frame_reachable_projection, frameRawProjectionTheory.frame_reachable_raw] >>
  `ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s` by
    metis_tac[raw_reachable_active, raw_reachable_members, EVERY_MEM, wf_function_def] >>
  `a.ia_fn = fn /\ a.ia_state.vs_current_bb = s.vs_current_bb /\
   a.ia_state.vs_inst_idx = s.vs_inst_idx` by
    (Cases_on `fs` >> fs[inl_site_frame_position_def, AllCaseEqs()] >> metis_tac[]) >>
  `a.ia_inst = i` by metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup,
                               optionTheory.SOME_11] >> simp[]
QED

Theorem inl_fit_boundary_mapped_outputs:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  ~is_param_opcode i.inst_opcode /\ step_inst_base i s = OK post ==>
  a.ia_inst.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i a.ia_inst /\ inl_effect_outputs f fs i a.ia_inst
Proof
  strip_tac >>
  `~MEM i.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP]` by
    (simp[MEM] >> metis_tac[is_terminator_def,step_inst_base_phi_error,exec_result_distinct]) >>
  drule_all inl_fit_boundary_value_inst >> strip_tac >> simp[] >>
  drule inl_fit_boundary_outputs >> disch_then irule >>
  simp[] >> conj_tac >- metis_tac[inl_fit_source_shape] >>
  conj_tac >- fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  conj_tac >- fs[inliner_shape_ok_def, LET_THM] >>
  metis_tac[]
QED

Theorem inl_fit_read0_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ inst_shape_ok i /\
  is_read0_opcode i.inst_opcode /\ i.inst_opcode <> MEMTOP /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  strip_tac >>
  `i.inst_operands = []` by fs[inst_shape_ok_def] >>
  `?v. i.inst_outputs = [v]` by
    (Cases_on `i.inst_opcode` >>
     fs[is_read0_opcode_def, inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  fs[inl_effect_outputs_def, inl_operands_mapped_def] >>
  simp[inl_effect_result_def, LET_THM] >>
  Cases_on `i.inst_opcode = GAS`
  >- (irule (SIMP_RULE (srw_ss()) [LET_THM] inl_gas_step) >> simp[]) >>
  irule (SIMP_RULE (srw_ss()) [LET_THM] inl_read0_step) >> simp[]
QED

Theorem inl_fit_clean_operand_list:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  (!op. MEM op ops ==> op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = NONE /\
     op_taint tn op = {} /\ (!v. op = Var v ==> ~retpc_var f.if_fn v)) ==>
  LIST_REL (\a b. !x. eval_operand a f.if_state = SOME x ==> eval_operand b t = SOME x)
    ops (MAP (inl_map_operand f.if_var) ops)
Proof
  simp[LIST_REL_MAP2] >> strip_tac >> irule EVERY2_refl >>
  BETA_TAC >> rpt strip_tac >> irule inl_fit_eval_clean_mapped >> metis_tac[]
QED

Theorem inl_fit_clean_value_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ clean_value_shape i /\ inst_wf i /\
  (!op. MEM op i.inst_operands ==> op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = NONE /\
     op_taint tn op = {} /\ (!v. op = Var v ==> ~retpc_var f.if_fn v)) /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  strip_tac >>
  `?v. i.inst_outputs = [v]` by
    (qpat_x_assum `clean_value_shape i` mp_tac >>
     simp[clean_value_shape_def, scalar_binary_opcode_def, MEM] >> strip_tac >>
     fs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  `LIST_REL (\a b. !x. eval_operand a f.if_state = SOME x ==> eval_operand b t = SOME x)
    i.inst_operands j.inst_operands` by
    (fs[inl_operands_mapped_def] >> irule inl_fit_clean_operand_list >> metis_tac[]) >>
  fs[inl_effect_outputs_def] >>
  simp[inl_effect_result_def, LET_THM] >>
  irule (SIMP_RULE (srw_ss()) [LET_THM] inl_clean_value_step) >> simp[EVERY_MEM]
QED

Theorem inl_fit_identity_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\ inst_wf i /\
  MEM i.inst_opcode [NOP; ASSERT; ASSERT_UNREACHABLE] /\
  (i.inst_opcode <> NOP ==> !op. MEM op i.inst_operands ==>
     op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = NONE /\
     op_taint tn op = {} /\ (!v. op = Var v ==> ~retpc_var f.if_fn v)) /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  strip_tac >>
  `post = f.if_state /\ step_inst_base j t = OK t` by
    (Cases_on `i.inst_opcode = NOP` >- gvs[step_inst_base_opcode_eqs] >>
     `i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE` by fs[MEM] >>
     pop_assum strip_assume_tac >>
     `?op. i.inst_operands = [op]` by fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
     `?x. eval_operand op f.if_state = SOME x /\ x <> 0w /\ post = f.if_state` by
       fs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
     `eval_operand (inl_map_operand f.if_var op) t = SOME x` by
       (irule inl_fit_eval_clean_mapped >> fs[] >> metis_tac[]) >>
     fs[inl_operands_mapped_def, step_inst_base_opcode_eqs]) >>
  drule_all o1LowerDloadJointIdentityTheory.ld_joint_identity_annotations >>
  simp[inl_effect_result_def, LET_THM] >>
  `f with <|if_state := f.if_state; if_occ := f.if_occ; if_prov := f.if_prov;
            if_tvar := tn.t_var|> = f` by simp[inl_frame_component_equality] >> simp[]
QED

Theorem inl_fit_assign_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\
  i.inst_opcode = ASSIGN /\ MEM i (fn_insts f.if_fn) /\
  inl_available f.if_var f.if_state t /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  strip_tac >>
  `(?op. i.inst_operands = [op]) /\ (?v. i.inst_outputs = [v])` by
    fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  `?x. eval_operand op f.if_state = SOME x` by
    (qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  `!u w. lookup_var u f.if_state = SOME w /\ retpc_var f.if_fn u ==>
       ?y. lookup_var (f.if_var u) t = SOME y` by
    fs[inl_available_def, optionTheory.IS_SOME_EXISTS] >>
  `j.inst_operands = [case op of Var u => Var (f.if_var u) | _ => op]` by
    (Cases_on `op` >> fs[inl_operands_mapped_def, inl_map_operand_def]) >>
  fs[inl_effect_outputs_def] >>
  drule_all inl_assign_step >> simp[inl_effect_result_def, LET_THM]
QED

(* Syntactic coverage of the ordinary branches.  Keep the opcode test separate
   from the step semantics, so dispatch never unfolds unrelated operations. *)
Theorem inl_fit_ordinary_opcode_cases:
  ~is_terminator opc /\ pre_fmp_opcode opc /\
  ~MEM opc [INVOKE; PHI; ALLOCA; DALLOCA; MEMTOP; OFFSET] ==>
  is_param_opcode opc \/ is_read0_opcode opc \/ scalar_binary_opcode opc \/
  MEM opc [ASSIGN; NOP; ASSERT; ASSERT_UNREACHABLE; ISZERO; NOT;
           ADDMOD; MULMOD; SHL; SHR; SAR] \/
  MEM opc [DLOAD; BLOCKHASH; BLOBHASH; BALANCE; EXTCODESIZE; EXTCODEHASH; CALLDATALOAD] \/
  MEM opc [MLOAD; MSTORE; MSTORE8; MCOPY; CALLDATACOPY; CODECOPY;
           RETURNDATACOPY; DLOADBYTES; EXTCODECOPY; SLOAD; SSTORE; TLOAD;
           TSTORE; ILOAD; ISTORE; SHA3; LOG; CREATE; CREATE2; CALL;
           STATICCALL; DELEGATECALL]
Proof
  Cases_on `opc` >> EVAL_TAC
QED

Theorem inl_fit_ordinary_source_syntax:
  inliner_shape_ok C /\ fmp_free_ctx C /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  raw_reachable vs C fn i s /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  raw_reachable vs C fn i s /\ MEM i (fn_insts fn) /\ wf_function fn /\ inst_wf i /\
  inst_shape_ok i /\ opaque_use_ok fn /\ canonical_param_prefix fn /\ retpc_shape_ok fn /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  pre_fmp_opcode i.inst_opcode /\ i.inst_opcode <> MEMTOP /\ i.inst_opcode <> PHI /\
  i.inst_opcode <> OFFSET /\ step_inst_base i s = OK post
Proof
  simp[joint_transition_ordinary] >> strip_tac >>
  drule raw_reachable_members >> strip_tac >>
  drule_all inl_fit_source_shape >> strip_tac >>
  `step_inst_base i s = OK post` by metis_tac[step_inst_non_invoke] >>
  simp[] >>
  conj_tac >- (fs[fmp_free_ctx_def, pre_fmp_ops_def, EVERY_MEM] >> metis_tac[]) >>
  conj_tac >- (fs[fn_ptr_ok_def, EVERY_MEM] >> metis_tac[]) >>
  conj_tac >- metis_tac[step_inst_base_phi_error, exec_result_distinct] >>
  fs[inst_shape_ok_def]
QED

(* Positive-size comparisons are either both clean scalars or both point
   into one allocation.  In a context without DALLOCA the latter must be
   an occurrence-identified static allocation. *)
Theorem inl_fit_compare_same_prov:
  inl_value_agree sites dyn h1 (SOME (b,z)) {} x y /\
  inl_value_agree sites dyn h2 (SOME (b,z)) {} u v /\
  occurrence_param_ok (dyn_floor C vs) B owners h1 (SOME (b,z)) /\
  occurrence_param_ok (dyn_floor C vs) B owners h2 (SOME (b,z)) /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo owners /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn s t /\ 0 < z /\
  b <= w2n x /\ w2n x <= b+z /\ b <= w2n u /\ w2n u <= b+z ==>
  (x = u <=> y = v) /\ (w2n x < w2n u <=> w2n y < w2n v) /\
  (w2n u < w2n x <=> w2n v < w2n y)
Proof
  strip_tac >>
  `!b c z. FLOOKUP dyn (b,z) = SOME c ==>
     b+z < dimword (:256) /\ c+z < dimword (:256)` by
    (fs[inl_dynamic_geometry_def] >> metis_tac[w2n_lt, arithmeticTheory.LESS_EQ_LESS_TRANS]) >>
  `?fl. occurrence_param_ok fl B owners h1 (SOME (b,z)) /\
        occurrence_param_ok fl B owners h2 (SOME (b,z)) /\
        ld_dyn_floor_ok fl lo sites FEMPTY` by
    (Cases_on `ctx_has_dalloca C` >-
       (qexists_tac `dyn_floor C vs` >> fs[ld_dyn_floor_ok_def] >> metis_tac[]) >>
     qexists_tac `MAX lo (dimword (:256))` >>
     Cases_on `h1` >> Cases_on `h2` >>
     gvs[occurrence_param_ok_def, dyn_floor_def] >>
     metis_tac[inl_fit_static_floor]) >>
  irule inl_same_site_comparisons >>
  qexistsl_tac [`B`,`b`,`dyn`,`fl`,`h1`,`h2`,`lo`,`owners`,`sites`,`z`] >>
  simp[ld_dyn_floor_ok_def] >> rpt conj_tac >> rpt strip_tac >>
  fs[ld_dyn_floor_ok_def] >> metis_tac[]
QED

Theorem inl_fit_regular_operand_non_retpc:
  opaque_use_ok fn /\ active_inst fn i s /\
  ~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET] /\ MEM (Var v) i.inst_operands ==>
  ~retpc_var fn v
Proof
  strip_tac >>
  irule ld_active_operand_non_retpc >> simp[] >>
  qexistsl_tac [`i`,`s`] >> fs[retpc_use_ok_def, MEM]
QED

Theorem inl_fit_mload_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ i.inst_opcode = MLOAD /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo owners /\ inl_dynamic_geometry fl dyn f.if_state t /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  strip_tac >>
  `(?op. i.inst_operands = [op]) /\ (?v. i.inst_outputs = [v])` by
    fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  `?x. eval_operand op f.if_state = SOME x` by
    (qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
     simp[step_inst_base_opcode_eqs, exec_read1_def, AllCaseEqs()] >> metis_tac[]) >>
  `!v. op = Var v ==> ~retpc_var f.if_fn v` by
    (gen_tac >> disch_tac >> irule inl_fit_regular_operand_non_retpc >> simp[] >>
     qexistsl_tac [`i`,`f.if_state`] >> simp[]) >>
  drule_all inl_fit_eval_mapped >> strip_tac >>
  `op_taint tn op = {}` by
    (qpat_x_assum `taint_ok _ _ _ _` mp_tac >> simp[taint_ok_def]) >>
  `!k. k < 32 /\ w2n x+k NOTIN tn.t_mem ==>
       inl_memory_demand sites dyn lo tn.t_mem (w2n x+k) (w2n y+k)` by
    (rpt strip_tac >> irule inl_fit_ordinary_range_demands >>
     simp[] >>
     qexistsl_tac [`B`,`f.if_prov`,`f.if_occ`,`fl`,`f.if_fn`,`i`,
       `<|iao_ofst := op; iao_size := SOME (Lit 32w); iao_max_size := SOME (Lit 32w)|>`,
       `32`,`owners`,`f.if_state`,`t`] >>
     fs[mem_read_ops_def, source_memory_read_ranges_def]) >>
  fs[inl_effect_outputs_def, inl_operands_mapped_def] >>
  `?s' t'. step_inst_base i f.if_state = OK s' /\ step_inst_base j t = OK t' /\
     (let tn' = step_taint i f.if_state s' tn in
      inl_R lo D tn' sites dyn clone_ids
        ((f with <|if_state := s'; if_occ := occurrence_step f.if_owner HP f.if_occ i s';
           if_prov := step_prov PG f.if_prov i s'; if_tvar := tn'.t_var|>)::rest) t')` suffices_by
    simp[inl_effect_result_def, LET_THM] >>
  irule inl_mload_step >>
  simp[]
QED

Theorem inl_fit_comparison_provenance:
  frame_reachable vs C stk PG G tn fn i s /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\ MEM i (fn_insts fn) /\
  MEM i.inst_opcode [EQ;LT;GT] /\ i.inst_operands = [a;b] /\
  access_ok lo G f0 i s ==>
  (op_prov G a = NONE /\ op_prov G b = NONE) \/
  ?base span x u.
     op_prov G a = SOME (base,span) /\ op_prov G b = SOME (base,span) /\
     0 < span /\ eval_operand a s = SOME x /\ eval_operand b s = SOME u /\
     base <= w2n x /\ w2n x <= base+span /\
     base <= w2n u /\ w2n u <= base+span
Proof
  strip_tac >>
  `MEM fn C.ctx_functions /\ FDOM G SUBSET fn_pv P fn` by
    (drule frame_reachable_prov_support >> disch_then (qspec_then `P` mp_tac) >> simp[]) >>
  `ptr_use_ok P (fn_pv P fn) i` by (fs[EVERY_MEM, fn_ptr_ok_def] >> metis_tac[]) >>
  `((i.inst_opcode = EQ) \/ (i.inst_opcode = LT) \/ (i.inst_opcode = GT)) /\
   mem_read_ops i = NONE /\ mem_write_ops i = NONE /\
   ~is_pointer_preserving_op i.inst_opcode` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
     simp[mem_read_ops_def, mem_write_ops_def, is_pointer_preserving_op_def]) >>
  Cases_on `op_prov G a = NONE /\ op_prov G b = NONE` >> simp[] >>
  `?v w. a = Var v /\ b = Var w` by
    (qpat_x_assum `ptr_use_ok _ _ _` mp_tac >> simp[ptr_use_ok_def] >> strip_tac >>
     Cases_on `a` >> Cases_on `b` >>
     fs[op_prov_def, FLOOKUP_DEF, SUBSET_DEF] >> metis_tac[operand_distinct]) >>
  `v IN FDOM G \/ w IN FDOM G` by
    (qpat_x_assum `~(op_prov G a = NONE /\ op_prov G b = NONE)` mp_tac >>
     simp[op_prov_def,FLOOKUP_DEF] >> metis_tac[]) >>
  qpat_x_assum `access_ok _ _ _ _ _`
    (qspec_then `v` (qspec_then `w` mp_tac) o CONJUNCT2 o REWRITE_RULE [access_ok_def]) >>
  simp[op_prov_def]
QED

Theorem inl_fit_comparison_values:
  occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo owners /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  inl_value_agree sites dyn (op_prov f.if_occ a) (op_prov f.if_prov a) {} x y /\
  inl_value_agree sites dyn (op_prov f.if_occ b) (op_prov f.if_prov b) {} u v /\
  (op_prov f.if_prov a = NONE /\ op_prov f.if_prov b = NONE \/
   ?base span. op_prov f.if_prov a = SOME (base,span) /\
     op_prov f.if_prov b = SOME (base,span) /\ 0 < span /\
     base <= w2n x /\ w2n x <= base+span /\ base <= w2n u /\ w2n u <= base+span) ==>
  (x = u <=> y = v) /\ (w2n x < w2n u <=> w2n y < w2n v) /\
  (w2n u < w2n x <=> w2n v < w2n y)
Proof
  (strip_tac >>
   `occurrence_param_ok (dyn_floor C vs) B owners (op_prov f.if_occ a) (op_prov f.if_prov a) /\
    occurrence_param_ok (dyn_floor C vs) B owners (op_prov f.if_occ b) (op_prov f.if_prov b)` by
     metis_tac[occurrence_op_erasure])
  >- (gvs[occurrence_param_ok_def, inl_value_agree_def] >>
      metis_tac[word_agree_except_empty]) >>
  irule inl_fit_compare_same_prov >>
  rename1 `op_prov _ _ = SOME (base_addr,alloc_size)` >>
  qexistsl_tac [`B`,`C`,`base_addr`,`dyn`,`op_prov f.if_occ a`,`op_prov f.if_occ b`,
                `lo`,`owners`,`f.if_state`,`sites`,`t`,`vs`,`alloc_size`] >>
  gvs[ld_dyn_floor_ok_def] >> metis_tac[]
QED

Theorem inl_fit_compare_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ MEM i.inst_opcode [EQ;LT;GT] /\
  frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  MEM i (fn_insts f.if_fn) /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  access_ok lo f.if_prov empty_fn i f.if_state /\ taint_ok f.if_fn tn i f.if_state /\
  occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo owners /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  strip_tac >>
  `(?a b. i.inst_operands = [a;b]) /\ (?w. i.inst_outputs = [w])` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
     fs[inst_wf_def,LENGTH_EQ_NUM_compute]) >>
  `?x u. eval_operand a f.if_state = SOME x /\ eval_operand b f.if_state = SOME u` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
     qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
     simp[step_inst_base_opcode_eqs, exec_pure2_def, AllCaseEqs()] >> metis_tac[]) >>
  `!op. MEM op i.inst_operands ==> op_taint tn op = {} /\
     (!v. op = Var v ==> ~retpc_var f.if_fn v)` by
    (rpt gen_tac >> disch_tac >> conj_tac
     >- (qpat_x_assum `taint_ok _ _ _ _`
           (qspec_then `op` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >>
         fs[MEM] >> metis_tac[]) >>
     gen_tac >> disch_tac >> irule inl_fit_regular_operand_non_retpc >> simp[] >>
     qexistsl_tac [`i`,`f.if_state`] >> fs[MEM]) >>
  `!op w. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME w ==>
     ?w'. eval_operand (inl_map_operand f.if_var op) t = SOME w' /\
      inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) {} w w'` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!op. MEM op i.inst_operands ==> _`
       (qspec_then `op` mp_tac) >> simp[] >> strip_tac >>
     drule inl_fit_eval_mapped >> disch_then (qspecl_then [`w'`,`op`] mp_tac) >> gs[]) >>
  `?y. eval_operand (inl_map_operand f.if_var a) t = SOME y /\
       inl_value_agree sites dyn (op_prov f.if_occ a) (op_prov f.if_prov a) {} x y` by
    (qpat_assum `!op w. _ ==> ?w'. _` (qspecl_then [`a`,`x`] mp_tac) >> simp[]) >>
  `?v. eval_operand (inl_map_operand f.if_var b) t = SOME v /\
       inl_value_agree sites dyn (op_prov f.if_occ b) (op_prov f.if_prov b) {} u v` by
    (qpat_assum `!op w. _ ==> ?w'. _` (qspecl_then [`b`,`u`] mp_tac) >> simp[]) >>
  `(x = u <=> y = v) /\ (w2n x < w2n u <=> w2n y < w2n v) /\
    (w2n u < w2n x <=> w2n v < w2n y)` by
    (irule inl_fit_comparison_values >>
     qexistsl_tac [`B`,`C`,`a`,`b`,`dyn`,`f`,`lo`,`owners`,`sites`,`t`,`vs`] >>
     simp[] >> drule_all inl_fit_comparison_provenance >> simp[]) >>
  fs[inl_effect_outputs_def, inl_operands_mapped_def] >>
  simp[inl_effect_result_def, LET_THM] >>
  irule (SIMP_RULE (srw_ss()) [LET_THM] inl_compare_step) >> simp[]
QED

Theorem inl_fit_read1_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ inst_shape_ok i /\
  MEM i.inst_opcode [DLOAD;BLOCKHASH;BLOBHASH;BALANCE;EXTCODESIZE;EXTCODEHASH;CALLDATALOAD] /\
  (!op. MEM op i.inst_operands ==> op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = NONE /\
     op_taint tn op = {} /\ (!v. op = Var v ==> ~retpc_var f.if_fn v)) /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  strip_tac >>
  `(?a. i.inst_operands = [a]) /\ (?v. i.inst_outputs = [v])` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
     fs[inst_wf_def, inst_shape_ok_def, LENGTH_EQ_NUM_compute]) >>
  `?x. eval_operand a f.if_state = SOME x` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
     qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
     Cases_on `eval_operand a f.if_state` >> simp[step_inst_base_opcode_eqs, exec_read1_def, exec_pure1_def]) >>
  `eval_operand (inl_map_operand f.if_var a) t = SOME x` by
    (irule inl_fit_eval_clean_mapped >> fs[] >> metis_tac[]) >>
  fs[inl_effect_outputs_def, inl_operands_mapped_def] >>
  simp[inl_effect_result_def, LET_THM] >>
  irule (SIMP_RULE (srw_ss()) [LET_THM] inl_read1_step) >> simp[]
QED

Theorem inl_fit_eval_unmasked_mapped:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  (!v. a = Var v ==> ~retpc_var f.if_fn v) /\ op_taint tn a = {} /\
  eval_operand a f.if_state = SOME x ==>
  ?y. eval_operand (inl_map_operand f.if_var a) t = SOME y /\
    inl_value_agree sites dyn (op_prov f.if_occ a) (op_prov f.if_prov a) {} x y
Proof
  strip_tac >> drule_all inl_fit_eval_mapped >> simp[]
QED

Theorem inl_fit_affine_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ MEM i.inst_opcode [ADD;SUB] /\
  frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  MEM i (fn_insts f.if_fn) /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  taint_ok f.if_fn tn i f.if_state /\
  occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  strip_tac >>
  `(?a b. i.inst_operands = [a;b]) /\ (?v. i.inst_outputs = [v])` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
     fs[inst_wf_def,LENGTH_EQ_NUM_compute]) >>
  `?x z. eval_operand a f.if_state = SOME x /\ eval_operand b f.if_state = SOME z` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
     qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
     simp[step_inst_base_opcode_eqs, exec_pure2_def, AllCaseEqs()] >> metis_tac[]) >>
  `!op w. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME w ==>
     ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
       inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) {} w y` by
    (rpt gen_tac >> strip_tac >> irule inl_fit_eval_unmasked_mapped >> simp[] >>
     conj_tac >- (gen_tac >> disch_tac >> irule inl_fit_regular_operand_non_retpc >>
                  simp[] >> qexistsl_tac [`i`,`f.if_state`] >> fs[MEM]) >>
     qpat_x_assum `taint_ok _ _ _ _`
       (qspec_then `op` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >>
     fs[MEM] >> metis_tac[]) >>
  `?y. eval_operand (inl_map_operand f.if_var a) t = SOME y /\
       inl_value_agree sites dyn (op_prov f.if_occ a) (op_prov f.if_prov a) {} x y` by
    (qpat_assum `!op w. _ ==> ?y. _` (qspecl_then [`a`,`x`] mp_tac) >> simp[]) >>
  `?w. eval_operand (inl_map_operand f.if_var b) t = SOME w /\
       inl_value_agree sites dyn (op_prov f.if_occ b) (op_prov f.if_prov b) {} z w` by
    (qpat_assum `!op w. _ ==> ?y. _` (qspecl_then [`b`,`z`] mp_tac) >> simp[]) >>
  `!op. op_prov f.if_prov op = NONE ==> op_prov f.if_occ op = NONE` by
    (gen_tac >> disch_tac >> drule occurrence_op_erasure >>
     disch_then (qspec_then `op` mp_tac) >> simp[occurrence_param_ok_def]) >>
  drule_all inl_fit_affine_prov >> strip_tac >>
  fs[inl_effect_outputs_def, inl_operands_mapped_def, MEM] >>
  simp[inl_effect_result_def, LET_THM] >>
  irule (SIMP_RULE (srw_ss()) [LET_THM] inl_affine_step) >> simp[]
QED

Theorem inl_fit_nooutput_effect:
  i.inst_outputs = [] /\ f.if_tvar = tn.t_var /\
  inl_R lo D (step_taint i f.if_state post tn) sites dyn clone_ids
    ((f with if_state := post)::rest) target_post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (OK target_post)
Proof
  strip_tac >>
  `occurrence_step f.if_owner HP f.if_occ i post = f.if_occ /\
   step_prov PG f.if_prov i post = f.if_prov /\
   (step_taint i f.if_state post tn).t_var = f.if_tvar` by
    simp[occurrence_step_def, step_prov_def, set_prov_def,
         step_taint_def, LET_THM, set_var_taint_def, DRESTRICT_UNIV] >>
  simp[inl_effect_result_def, LET_THM] >>
  `f with <|if_state := post; if_occ := f.if_occ; if_prov := f.if_prov; if_tvar := tn.t_var|> =
   f with if_state := post` by simp[inl_frame_component_equality] >> simp[]
QED

Theorem inl_fit_request_scope:
  inliner_guarded_taint D C vs /\ guarded_frame_reachable vs C stk PG G tn fn i s /\
  active_inst fn i s /\ i.inst_opcode <> INVOKE ==>
  inl_effect_request_scope D tn s (step_inst_base i s)
Proof
  rw[inl_effect_request_scope_def] >>
  qpat_x_assum `inliner_guarded_taint _ _ _` (mp_tac o CONJUNCT1 o
     REWRITE_RULE [inliner_guarded_taint_def]) >> rw[] >>
  first_x_assum drule >> simp[step_inst_non_invoke] >> metis_tac[]
QED

Theorem inl_fit_mapped_regular_operand:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  MEM i (fn_insts f.if_fn) /\ MEM op i.inst_operands /\
  ~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET] /\
  eval_operand op f.if_state = SOME x ==>
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) (op_taint tn op) x y
Proof
  strip_tac >> irule inl_fit_eval_mapped >> simp[] >> conj_tac
  >- (gen_tac >> disch_tac >> irule inl_fit_regular_operand_non_retpc >> simp[] >>
      qexistsl_tac [`i`,`f.if_state`] >> fs[MEM]) >>
  metis_tac[]
QED

Theorem inl_fit_value_no_prov:
  inl_value_agree sites dyn (op_prov H op) (op_prov G op) A x y /\
  op_prov H op = NONE /\ op_prov G op = NONE ==>
  word_agree_except A x y
Proof
  strip_tac >> fs[inl_value_agree_def, o1LowerDloadRelocationKernelTheory.ld_value_agree_def]
QED

Theorem inl_fit_masked_binary_side:
  MEM i.inst_opcode [SHL;SHR;SAR;MUL] /\ i.inst_operands = [a;b] /\
  eval_operand a s = SOME x /\ eval_operand b s = SOME z /\ taint_ok fn tn i s ==>
  (i.inst_opcode <> MUL ==> op_taint tn a = {}) /\
  (i.inst_opcode = MUL ==>
      (op_taint tn a = {} \/ (op_taint tn b = {} /\ (z = 0w \/ z = 1w))) /\
      (op_taint tn b = {} \/ (op_taint tn a = {} /\ (x = 0w \/ x = 1w))))
Proof
  strip_tac >> qpat_x_assum `taint_ok _ _ _ _` (fn th =>
    let val t1 = CONJUNCT1 (REWRITE_RULE [taint_ok_def] th)
    in qspec_then `a` mp_tac t1 >> qspec_then `b` mp_tac t1 end) >>
  fs[MEM] >> Cases_on `a = b` >> gvs[optionTheory.SOME_11] >> metis_tac[]
QED

Theorem inl_fit_masked_binary_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ MEM i.inst_opcode [SHL;SHR;SAR;MUL] /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\ MEM i (fn_insts f.if_fn) /\
  taint_ok f.if_fn tn i f.if_state /\
  (!op. MEM op i.inst_operands ==> op_prov f.if_prov op = NONE /\ op_prov f.if_occ op = NONE) /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  strip_tac >>
  `(?a b. i.inst_operands = [a;b]) /\ (?v. i.inst_outputs = [v])` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
     fs[inst_wf_def,LENGTH_EQ_NUM_compute]) >>
  `?x z. eval_operand a f.if_state = SOME x /\ eval_operand b f.if_state = SOME z` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
     qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
     simp[step_inst_base_opcode_eqs, exec_pure2_def, AllCaseEqs()] >> metis_tac[]) >>
  `!op w. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME w ==>
     ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
         word_agree_except (op_taint tn op) w y` by
    (rpt gen_tac >> strip_tac >>
     `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET]` by (fs[MEM] >> metis_tac[]) >>
     drule inl_fit_mapped_regular_operand >> disch_then (qspecl_then [`w`,`op`,`i`] mp_tac) >>
     simp[] >> strip_tac >> qexists_tac `y` >> simp[] >>
     irule inl_fit_value_no_prov >> metis_tac[]) >>
  `?y. eval_operand (inl_map_operand f.if_var a) t = SOME y /\
       word_agree_except (op_taint tn a) x y` by
    (qpat_assum `!op w. _ ==> ?y. _` (qspecl_then [`a`,`x`] mp_tac) >> simp[]) >>
  `?w. eval_operand (inl_map_operand f.if_var b) t = SOME w /\
       word_agree_except (op_taint tn b) z w` by
    (qpat_assum `!op w. _ ==> ?y. _` (qspecl_then [`b`,`z`] mp_tac) >> simp[]) >>
  drule_all inl_fit_masked_binary_side >> strip_tac >>
  `i.inst_opcode <> MUL ==> x = y` by metis_tac[word_agree_except_empty] >>
  fs[inl_effect_outputs_def, inl_operands_mapped_def] >>
  simp[inl_effect_result_def, LET_THM] >>
  irule (SIMP_RULE (srw_ss()) [LET_THM] inl_masked_binary_step) >> fs[word_agree_except_def]
QED
