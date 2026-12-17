Theory bodyFullSubscriptCapturedPlace
Ancestors
  exprSimVVFrame exprSimProps exprSimSource exprBopSimProps exprSimWordArgs stateRelProj
  bodyFullBuiltinConcatScratch bodyPtrBopInMemoryContents logValueFramePtr
  bodyPtrDefs bodyPtrBopHashFootprint loweringPosts
  loweringStateRelDefs ptrDiscipline valueEncodingDefs valueEncodingProofs
  vyperEvalExprPreservesScopesDom vyperState vyperAST vyperValue
  vyperTypeCallGraph vyperSubscriptOverlap vyperLocalAccessFrame
  allocLimits targetOverlapAccess context venomState
  pair list finite_map arithmetic words

Theorem captured_ptr_vv_footprint_frame[local]:
  ptr_vv_ok cx ty raw (LocatedValue t p) mid G tn s /\
  p.ptr_location = LocMemory /\
  read_result cx raw mid = (INL v,mid) /\
  read_result cx raw fin = (INL v,fin) /\
  eval_operand p.ptr_operand s = SOME w /\
  eval_operand p.ptr_operand u = SOME w /\
  evaluate_type (get_tenv cx) ty = SOME tv /\
  val_wf tv v /\
  mem_bytes_at (w2n w) (val_footprint tv v) u.vs_memory =
  mem_bytes_at (w2n w) (val_footprint tv v) s.vs_memory /\
  (!i. w2n w <= i /\ i < w2n w + val_footprint tv v /\ i IN tn'.t_mem ==>
       i IN tn.t_mem) /\
  ghost_kept_at lo ce (mid with gas_obs := gs) sm G tn s G' tn' /\
  (!x. p.ptr_operand = Var x ==> not_fresh_at sm x) ==>
  ptr_vv_ok cx ty raw (LocatedValue t p) fin G' tn' u
Proof
  strip_tac >> fs[ptr_vv_ok_def,ptr_mem_ok_def] >>
  conj_tac
  >- (Cases_on `p.ptr_operand` >> gvs[ptrDisciplineTheory.op_taint_def,ghost_kept_at_def] >>
      metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >> irule robust_val_in_memory_footprint_frame >>
      conj_tac >- simp[] >>
      qexistsl [`s.vs_memory`, `u.vs_memory`, `tn.t_mem`, `tn'.t_mem`] >> simp[]) >>
  strip_tac >>
  gvs[ghost_kept_at_def] >> metis_tac[]
QED

Theorem subscript_ctor_immutable_kept:
  ctor_immutable_kept lo (expr_accesses ce.ce_modules obj) ce cx s0 tn0 s tn /\
  ctor_immutable_kept lo (expr_accesses ce.ce_modules idx) ce cx s tn u tu ==>
  ctor_immutable_kept lo (expr_accesses ce.ce_modules (Subscript ann obj idx)) ce cx s0 tn0 u tu
Proof
  strip_tac >> drule_all_then assume_tac ctor_immutable_kept_append >>
  irule ctor_immutable_kept_accesses_mono >> goal_assum (drule_at Any) >>
  simp[expr_accesses_def, accesses_expr_def, reached_functions_def,
       vyperTypeCallGraphTheory.int_calls_expr_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[]
QED

Theorem subscript_owned_value_transport:
  vv_post H ctx fn ce cx obj es sa sm s0 mid (Value v) (LocatedValue t p) s /\
  vv_own ce cx (post_value_type ce obj) sa sm mid (Value v) (LocatedValue t p) s /\
  ptr_vv_ok cx (post_value_type ce obj) (Value v) (LocatedValue t p) mid G tn s /\
  p.ptr_location = LocMemory /\
  evaluate_type (get_tenv cx) (post_value_type ce obj) = SOME tv /\
  bind (eval_expr cx idx) (read_result cx) (mid with gas_obs := gs) = (INL key,fin) /\
  expr_post H ctx fn ce cx idx (mid with gas_obs := gs) sm sn s fin key op u /\
  ghost_kept_at lo ce (mid with gas_obs := gs) sm G tn s G' tn' /\
  local_ptrs_reserved ce sm /\
  (!x. p.ptr_operand = Var x ==> not_fresh_at sm x) /\
  (!l. p.ptr_operand <> Label l) ==>
  vv_own ce cx (post_value_type ce obj) sa sm fin (Value v) (LocatedValue t p) u /\
  ptr_vv_ok cx (post_value_type ce obj) (Value v) (LocatedValue t p) fin G' tn' u /\
  ?w. eval_operand p.ptr_operand s = SOME w /\
      eval_operand p.ptr_operand u = SOME w /\
      val_wf tv v /\
      mem_bytes_at (w2n w) (val_footprint tv v) u.vs_memory =
      mem_bytes_at (w2n w) (val_footprint tv v) s.vs_memory /\
      (!i. w2n w <= i /\ i < w2n w + val_footprint tv v /\ i IN tn'.t_mem ==>
           i IN tn.t_mem)
Proof
  strip_tac >>
  `MAP FDOM mid.scopes = MAP FDOM fin.scopes` by
    (drule (REWRITE_RULE [ETA_AX] forced_eval_expr_preserves_scopes_dom) >> simp[]) >>
  `local_ptrs_rel fn ce mid.scopes s` by
    (irule (cj 1 stmt_state_rel_local_ptrs_alloca) >> fs[vv_post_def] >>
     metis_tac[]) >>
  `val_wf tv v` by
    (fs[vv_post_def, vv_at_def, read_result_def, return_def] >> metis_tac[]) >>
  `!x a. not_fresh_at sm x /\ lookup_var x s = SOME a ==> lookup_var x u = SOME a` by
    fs[expr_post_def] >>
  qpat_x_assum `vv_own _ _ _ _ _ mid _ _ _` mp_tac >>
  simp[vv_own_def, read_result_def, return_def] >>
  disch_then (qx_choose_then `w` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  `eval_operand p.ptr_operand u = SOME w` by
    (irule eval_operand_frame >> conj_tac >- simp[] >>
     qexistsl [`sm`,`s`] >> simp[]) >>
  `mem_bytes_at (w2n w) (val_footprint tv v) u.vs_memory =
   mem_bytes_at (w2n w) (val_footprint tv v) s.vs_memory /\
   (!i. w2n w <= i /\ i < w2n w + val_footprint tv v /\ i IN tn'.t_mem ==>
        i IN tn.t_mem) /\
   vv_own ce cx (post_value_type ce obj) sa sm fin (Value v) (LocatedValue t p) u` by
    (Cases_on `val_footprint tv v = 0`
     >- (simp[valueEncodingDefsTheory.mem_bytes_at_def, vv_own_def,
              read_result_def, return_def] >> decide_tac) >>
     gvs[] >>
     `!n b' sz'. local_region ce (mid with gas_obs := gs).scopes s n b' sz' ==>
                  b + sz <= b' \/ b' + sz' <= b` by
       (simp[] >> first_assum ACCEPT_TAC) >>
     drule_all_then strip_assume_tac bodyFullBuiltinConcatScratchTheory.concat_scratch_child_frame >>
     conj_tac
     >- (drule mem_bytes_at_translated_window >>
         disch_then (qspecl_then [`w2n w - b`, `val_footprint tv v`] mp_tac) >>
         `b + (w2n w - b) = w2n w` by decide_tac >> simp[] >> decide_tac) >>
     conj_tac
     >- (rpt strip_tac >> `b <= i /\ i < b + sz` by decide_tac >> metis_tac[]) >>
     simp[vv_own_def, read_result_def, return_def] >>
     qexistsl [`aid`,`b`,`sz`] >> simp[] >>
     rpt strip_tac >>
     `local_region ce mid.scopes s n lb lsz` by
       (irule local_region_frame >> metis_tac[]) >> metis_tac[]) >>
  `read_result cx (Value v) mid = (INL v,mid) /\
   read_result cx (Value v) fin = (INL v,fin)` by simp[read_result_def, return_def] >>
  drule_all_then assume_tac captured_ptr_vv_footprint_frame >>
  conj_tac
  >- (qpat_assum `vv_own _ _ _ _ _ fin _ _ _`
        (mp_tac o REWRITE_RULE [vv_own_def]) >> simp[]) >>
  simp[]
QED

Theorem vv_detached_local_preserved_bytes[local]:
  vv_detached_local ce cx ty es v (LocatedValue ann p) s /\
  locals_kept ce es es' s u /\
  eval_operand p.ptr_operand s = SOME w /\
  evaluate_type (get_tenv cx) ty = SOME tv ==>
  mem_bytes_at (w2n w) (type_memory_size tv) u.vs_memory =
  mem_bytes_at (w2n w) (type_memory_size tv) s.vs_memory
Proof
  rw[vv_detached_local_def, snapshot_in_def] >> gvs[] >>
  fs[locals_kept_def] >> first_x_assum drule_all >> simp[]
QED

Theorem subscript_detached_value_transport:
  vv_detached_local ce cx ty mid v (LocatedValue ann p) s /\
  ptr_vv_ok cx ty (Value v) (LocatedValue ann p) mid G tn s /\
  expr_post H ctx fn ce cx idx (mid with gas_obs := gs) sm sn s fin key op u /\
  ghost_kept_at lo ce (mid with gas_obs := gs) sm G tn s G' tn' /\
  local_ptrs_reserved ce sm /\
  (!x. p.ptr_operand = Var x ==> not_fresh_at sm x) /\
  (!l. p.ptr_operand <> Label l) ==>
  vv_detached_local ce cx ty fin v (LocatedValue ann p) u /\
  ptr_vv_ok cx ty (Value v) (LocatedValue ann p) fin G' tn' u /\
  ?w. eval_operand p.ptr_operand s = SOME w /\ eval_operand p.ptr_operand u = SOME w
Proof
  strip_tac >>
  `p.ptr_location = LocMemory` by fs[vv_detached_local_def] >>
  drule vv_detached_local_read_buffer >> strip_tac >>
  `locals_kept ce mid fin s u /\
   (!x a. not_fresh_at sm x /\ lookup_var x s = SOME a ==> lookup_var x u = SOME a)` by
    (qpat_assum `expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [expr_post_def, locals_kept_def]) >>
     simp[locals_kept_def] >> strip_tac >> asm_rewrite_tac[]) >>
  `MAP FDOM mid.scopes = MAP FDOM fin.scopes` by metis_tac[locals_kept_def] >>
  `eval_operand p.ptr_operand u = SOME w` by
    (irule eval_operand_frame >> conj_tac >- simp[] >>
     qexistsl_tac [`sm`,`s`] >> simp[]) >>
  conj_asm1_tac
  >- (irule vv_detached_local_frame >>
      qpat_assum `vv_detached_local _ _ _ mid _ _ s` (irule_at Any) >>
      simp[] >> rpt strip_tac >>
      irule local_region_frame_fwd >>
      qpat_assum `local_region ce mid.scopes s _ _ _` (irule_at Any) >>
      simp[] >> qexists_tac `sm` >> simp[]) >>
  reverse conj_tac >- simp[] >>
  `val_footprint rt v <= type_memory_size rt` by metis_tac[val_footprint_le] >>
  `mem_bytes_at (w2n w) (val_footprint rt v) u.vs_memory =
   mem_bytes_at (w2n w) (val_footprint rt v) s.vs_memory` by
    (drule_all vv_detached_local_preserved_bytes >>
     disch_then (mp_tac o SYM) >>
     disch_then (mp_tac o cj 1 o MATCH_MP valueEncodingProofsTheory.mem_bytes_at_agree_window) >>
     simp[]) >>
  `!i. w2n w <= i /\ i < w2n w + val_footprint rt v /\ i IN tn'.t_mem ==>
       i IN tn.t_mem` by
    (rpt strip_tac >>
     `b <= i /\ i < b + sz` by decide_tac >>
     fs[ghost_kept_at_def] >> metis_tac[]) >>
  irule captured_ptr_vv_footprint_frame >>
  qpat_assum `ptr_vv_ok cx ty (Value v) (LocatedValue ann p) mid G tn s` (irule_at Any) >>
  qpat_assum `ghost_kept_at _ _ _ _ _ _ _ _ _` (irule_at Any) >>
  simp[read_result_def, return_def] >> metis_tac[]
QED

Theorem subscript_widened_value_transport:
  vv_widened_local ce cx obj ty mid v (LocatedValue ann p) s /\
  ptr_vv_ok cx ty (Value v) (LocatedValue ann p) mid G tn s /\
  is_ArrayT (expr_type obj) /\
  ~copies_subscript_base ce obj idx /\
  ~widened_ifexp_subscript_overlap ce obj idx /\
  evaluate_type (get_tenv cx) ty = SOME tv /\ val_wf tv v /\
  bind (eval_expr cx idx) (read_result cx) (mid with gas_obs := gs) = (INL key,fin) /\
  expr_post H ctx fn ce cx idx (mid with gas_obs := gs) sm sn s fin key op u /\
  ghost_kept_at lo ce (mid with gas_obs := gs) sm G tn s G' tn' /\
  local_ptrs_reserved ce sm /\
  (!x. p.ptr_operand = Var x ==> not_fresh_at sm x) /\
  (!l. p.ptr_operand <> Label l) ==>
  vv_widened_local ce cx obj ty fin v (LocatedValue ann p) u /\
  ptr_vv_ok cx ty (Value v) (LocatedValue ann p) fin G' tn' u /\
  ?w. eval_operand p.ptr_operand s = SOME w /\ eval_operand p.ptr_operand u = SOME w
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `base_from_widened_ifexp ce obj /\ p.ptr_location = LocMemory` by
    fs[vv_widened_local_def] >>
  `!id. MEM (ReadAcc (LocalRef id)) (widened_ifexp_base_accesses accesses_expr obj) ==>
        lookup_scopes id fin.scopes = lookup_scopes id mid.scopes` by
    (gen_tac >> strip_tac >>
     `MEM (LocalRef id)
        (nonconstant_reads ce.ce_modules
          (widened_ifexp_base_accesses (expr_accesses ce.ce_modules) obj))` by
       (irule local_read_survives_filter >>
        Cases_on `obj` >> fs[widened_ifexp_base_accesses_def, expr_accesses_def]) >>
     `~MEM (WriteAcc (LocalRef id)) (accesses_expr idx)` by
       (strip_tac >>
        `nonconstant_reads ce.ce_modules
           (widened_ifexp_base_accesses (expr_accesses ce.ce_modules) obj) <> []` by
          (strip_tac >> gvs[]) >>
        `MEM (WriteAcc (LocalRef id)) (expr_accesses ce.ce_modules idx)` by
          simp[expr_accesses_def] >>
        qpat_x_assum `~widened_ifexp_subscript_overlap _ _ _` mp_tac >>
        simp[widened_ifexp_subscript_overlap_def, any_written_MEM, LET_THM] >>
        disj1_tac >> qexists_tac `LocalRef id` >> simp[]) >>
     qpat_assum `bind (eval_expr cx idx) _ _ = _`
       (strip_assume_tac o MATCH_MP (REWRITE_RULE [ETA_AX] eval_expr_read_INL)) >>
     drule_then SUBST_ALL_TAC read_result_state >>
     drule_all eval_expr_unwritten_local >> simp[]) >>
  `locals_kept ce mid fin s u /\
    (!x a. not_fresh_at sm x /\ lookup_var x s = SOME a ==> lookup_var x u = SOME a)` by
    (qpat_assum `expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [expr_post_def, locals_kept_def]) >>
     simp[locals_kept_def] >> strip_tac >> asm_rewrite_tac[]) >>
  `MAP FDOM mid.scopes = MAP FDOM fin.scopes` by metis_tac[locals_kept_def] >>
  `?id b sz w.
     local_region ce mid.scopes s id b sz /\ eval_operand p.ptr_operand s = SOME w /\
     b <= w2n w /\ w2n w + type_memory_size tv <= b + sz /\
     mem_bytes_at (w2n w) (type_memory_size tv) u.vs_memory =
     mem_bytes_at (w2n w) (type_memory_size tv) s.vs_memory` by
    (qpat_assum `vv_widened_local _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [vv_widened_local_def]) >>
     `type_memory_size src = type_memory_size tv` by
       metis_tac[evaluated_memory_layout_size, optionTheory.SOME_11] >>
     qexistsl_tac [`id`,`b`,`sz`,`w`] >> gvs[] >>
     qpat_x_assum `locals_kept _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [locals_kept_def])
     >- (qpat_assum `!id. MEM (ReadAcc (LocalRef id)) _ ==> _`
           (drule_then assume_tac) >>
         qpat_assum `!n b sz. local_region _ _ _ _ _ _ /\ _ ==> mem_bytes_at b sz _ = _`
           (qspecl_then [`id`,`b`,`sz`] mp_tac) >>
         (impl_tac >- simp[]) >>
         disch_then (mp_tac o cj 1 o MATCH_MP valueEncodingProofsTheory.mem_bytes_at_agree_window) >>
         simp[] >> disch_then irule >> simp[] >> decide_tac) >>
     qpat_assum `!id b sz entry path err k rt. local_region _ _ _ _ _ _ /\ _ ==> _`
       (qspecl_then [`id`, `b`, `sz`, `entry`, `path`, `err`, `k`, `src`] mp_tac) >>
     simp[]) >>
  `eval_operand p.ptr_operand u = SOME w` by
    (irule eval_operand_frame >> conj_tac >- simp[] >>
     qexistsl_tac [`sm`,`s`] >> simp[]) >>
  conj_tac
  >- (irule vv_widened_local_unwritten_frame >>
      qpat_assum `vv_widened_local _ _ _ _ _ _ _ s` (irule_at Any) >>
      simp[] >> rpt strip_tac >>
      irule local_region_frame_fwd >> goal_assum (drule_at Any) >>
      qexists_tac `sm` >> simp[]) >>
  reverse conj_tac >- simp[] >>
  irule captured_ptr_vv_footprint_frame >>
  qpat_assum `ptr_vv_ok cx ty (Value v) (LocatedValue ann p) mid G tn s` (irule_at Any) >>
  qpat_assum `ghost_kept_at _ _ _ _ _ _ _ _ _` (irule_at Any) >>
  qexistsl_tac [`w`,`v`,`tv`] >> simp[read_result_def, return_def] >>
  `val_footprint tv v <= type_memory_size tv` by metis_tac[val_footprint_le] >>
  conj_tac
  >- (rpt strip_tac >>
      `b <= i /\ i < b + sz` by decide_tac >>
      fs[ghost_kept_at_def] >> metis_tac[]) >>
  qpat_assum `mem_bytes_at (w2n w) (type_memory_size tv) _ = _`
    (mp_tac o cj 1 o MATCH_MP valueEncodingProofsTheory.mem_bytes_at_agree_window o SYM) >>
  disch_then irule >> simp[]
QED
