Theory exprSimPopNestedLocalMemory
Ancestors
  valueInfMemory[qualified]
  exprSimPop exprSimProps exprSimAggregateEncoding placeMemoryStepFrame placeMemoryPathRebuild
  valueEncoding valueEncodingDefs valueEncodingProps valueEncodingTyping
  loweringPosts vyperState vyperTyping vyperPlaceWriteSoundness
  vyperPlaceStatePreservation vyperTypeInvariants vyperAssignPreservesType
  venomState arithmetic context exprSimPopNestedLocalPath
  exprSimLayoutTransport memoryLayoutRel vyperSubscriptOverlap vyperTypeSystem
  vyperValueOperation vyperPlaceResultTyping allocLimits allocLimitsProps[qualified]

Theorem val_in_memory_mutable_path:
  !path tv a locbase k ct child s.
    mutable_place_path tv path /\ value_has_type tv a /\
    well_formed_type_value tv /\ val_wf tv a /\
    val_in_memory tv a locbase s.vs_memory /\
    mem_path_offset tv path = SOME (k,ct) /\
    evaluate_subscripts tv a path = INL child ==>
    val_wf ct child /\ val_in_memory ct child (locbase + k) s.vs_memory
Proof
  Induct_on `path`
  >- simp[mem_path_offset_def, evaluate_subscripts_def] >>
  rpt gen_tac >> strip_tac >>
  gvs[mem_path_offset_def, AllCaseEqs()] >> PairCases_on `z` >> gvs[] >>
  rename1 `mem_step_offset tv h = SOME (d,etv)` >>
  `mem_path_offset tv [h] = SOME (d,etv)` by simp[mem_path_offset_def] >>
  drule mem_path_offset_sound >> strip_tac >>
  `subscript_type tv h = SOME etv` by gvs[subscripts_type_def, AllCaseEqs()] >>
  drule evaluate_subscripts_cons_typed >>
  disch_then (qspecl_then [`path`, `a`] (fn th =>
    qpat_x_assum `evaluate_subscripts tv a (h::path) = _`
      (mp_tac o ONCE_REWRITE_RULE [th]))) >>
  Cases_on `evaluate_subscripts tv a [h]` >> simp[] >> strip_tac >>
  rename1 `evaluate_subscripts tv a [h] = INL v` >>
  drule_all typed_memory_step_read >> strip_tac >>
  `val_wf etv v` by metis_tac[cj 1 valueInfMemoryTheory.typed_value_in_memory_wf] >>
  `mutable_place_path etv path` by
    (drule mem_step_offset_shape >> strip_tac >>
     gvs[mutable_place_path_def, subscript_type_def, AllCaseEqs()]) >>
  rename1 `mem_path_offset etv path = SOME (r,ct)` >>
  first_x_assum drule_all >>
  `r + (locbase + d) = d + (locbase + r)` by decide_tac >>
  pop_assum (fn th => pure_rewrite_tac[th]) >> DISCH_THEN ACCEPT_TAC
QED

Theorem val_in_memory_pop_path:
  !path tv a base k etv n vs updated s.
    mutable_place_path tv path /\ value_has_type tv a /\
    well_formed_type_value tv /\ val_wf tv a /\
    val_in_memory tv a base s.vs_memory /\
    mem_path_offset tv path = SOME (k,ArrayTV etv (Dynamic n)) /\
    evaluate_subscripts tv a path = INL (ArrayV (DynArrayV vs)) /\ vs <> [] /\
    assign_subscripts tv a path (Replace (ArrayV (DynArrayV (FRONT vs)))) = INL updated ==>
    val_in_memory tv updated base
      (mstore (base + k) (n2w (LENGTH vs - 1)) s).vs_memory
Proof
  rpt strip_tac >>
  drule_all val_in_memory_mutable_path >> strip_tac >>
  drule mem_path_offset_sound >> strip_tac >>
  drule_all evaluate_subscripts_type >> strip_tac >>
  `value_has_type (ArrayTV etv (Dynamic n)) (ArrayV (DynArrayV (FRONT vs)))` by
    (gvs[value_has_type_def, rich_listTheory.LENGTH_FRONT] >>
     drule_all FRONT_all_have_type >> simp[]) >>
  irule typed_memory_replace_path_frame >> simp[] >>
  qexistsl_tac [`a`, `k`, `s.vs_memory`, `path`,
                `ArrayTV etv (Dynamic n)`, `ArrayV (DynArrayV (FRONT vs))`] >>
  simp[] >> reverse conj_tac
  >- (gvs[val_in_memory_def, val_wf_def] >>
      simp[mstore_mem_word_at_same, rich_listTheory.LENGTH_FRONT] >>
      irule elems_in_memory_FRONT >> simp[] >>
      irule elems_in_memory_mstore_before >> simp[]) >>
  rpt strip_tac >> irule mstore_mem_bytes_at_disjoint >>
  fs[type_memory_size_def] >> decide_tac
QED

Theorem pop_path_elem_in_memory:
  !path tv a locbase k etv n vs s.
    mutable_place_path tv path /\ value_has_type tv a /\
    well_formed_type_value tv /\ val_wf tv a /\
    val_in_memory tv a locbase s.vs_memory /\
    mem_path_offset tv path = SOME (k,ArrayTV etv (Dynamic n)) /\
    evaluate_subscripts tv a path = INL (ArrayV (DynArrayV vs)) /\ vs <> [] ==>
    val_in_memory etv (LAST vs)
      (locbase + k + 32 + (LENGTH vs - 1) * type_memory_size etv)
      (mstore (locbase + k) (n2w (LENGTH vs - 1)) s).vs_memory
Proof
  rpt gen_tac >> strip_tac >> drule_all val_in_memory_mutable_path >>
  simp[val_wf_def, val_in_memory_def] >> strip_tac >>
  `elems_in_memory vs (locbase + k + 32) etv
     (mstore (locbase + k) (n2w (LENGTH vs - 1)) s).vs_memory` by
    (irule elems_in_memory_mstore_before >> simp[]) >>
  drule elems_in_memory_EL >>
  disch_then (qspec_then `LENGTH vs - 1` mp_tac) >>
  `0 < LENGTH vs` by (Cases_on `vs` >> gvs[]) >>
  simp[listTheory.LAST_EL, PRE_SUB1]
QED

Theorem vv_detached_local_project:
  vv_detached_local ce cx t es v (LocatedValue ann (mk_ptr op LocMemory)) s /\
  evaluate_type (get_tenv cx) t = SOME rt /\
  evaluate_type (get_tenv cx) child_t = SOME ct /\
  evaluate_subscripts rt v [sb] = INL child /\ mutable_place_path rt [sb] /\
  well_formed_type_value rt /\ value_has_type rt v /\
  mem_step_offset rt sb = SOME (d,ct) /\
  eval_operand op s = SOME w /\ eval_operand child_op s = SOME cw /\
  w2n cw = w2n w + d ==>
  vv_detached_local ce cx child_t es child
    (LocatedValue child_t (mk_ptr child_op LocMemory with ptr_refs := refs)) s
Proof
  simp[vv_detached_local_def, mk_ptr_def, snapshot_in_def] >>
  strip_tac >> gvs[] >>
  rename1 `mem_step_offset rt sb = SOME (d,ct)` >>
  `mem_path_offset rt [sb] = SOME (d,ct)` by simp[mem_path_offset_def] >>
  drule_all val_in_memory_mutable_path >> strip_tac >>
  `mem_path_offset entry.type (path ++ [sb]) = SOME (k + d,ct)` by
    (irule mem_path_offset_snoc >> simp[]) >>
  `evaluate_subscripts entry.type entry.value (path ++ [sb]) = INR err` by
    (irule evaluate_subscripts_append_err >> simp[]) >>
  qpat_assum `mem_path_offset rt [sb] = SOME (d,ct)`
    (strip_assume_tac o MATCH_MP mem_path_offset_sound) >>
  `k + d + type_memory_size ct <= sz` by decide_tac >>
  `b + k + d = b + (d + k)` by decide_tac >>
  qexistsl_tac [`id`, `entry`, `path ++ [sb]`, `err`, `k + d`, `b`, `sz`] >>
  simp[] >>
  qpat_assum `b + k + d = b + (d + k)` (SUBST1_TAC o SYM) >>
  first_assum ACCEPT_TAC
QED

Theorem same_layout_index_read[local]:
  evaluated_memory_layout src = evaluated_memory_layout dst ==>
  evaluate_subscripts src v [ValueSubscript (IntV i)] =
    evaluate_subscripts dst v [ValueSubscript (IntV i)]
Proof
  strip_tac >>
  `!av. array_index src av i = array_index dst av i` by
    (gen_tac >> Cases_on `av` >> simp[array_index_def] >>
     Cases_on `src` >> Cases_on `dst` >> gvs[evaluated_memory_layout_def]
     >- (qspec_then `b` strip_assume_tac evaluated_memory_layout_base_shape >> gvs[])
     >- (qspec_then `b'` strip_assume_tac evaluated_memory_layout_base_shape >> gvs[]) >>
     drule_then (assume_tac o cj 2 o REWRITE_RULE [memory_layout_rel_def])
       equal_evaluated_memory_layout_rel >> simp[]) >>
  Cases_on `v` >> simp[evaluate_subscripts_def]
QED

Theorem widened_snapshot_child_memory[local]:
  val_wf src v /\ val_in_memory src v b mem /\
  evaluated_type_fits src rt /\
  value_has_type rt v /\ well_formed_type_value rt /\
  evaluate_subscripts src v [sb] = INL child /\
  mem_step_offset src sb = SOME (d,st) /\
  mem_step_offset rt sb = SOME (d,ct) ==>
  val_wf st child /\ val_in_memory st child (b + d) mem
Proof
  Cases_on `sb` >> strip_tac
  >- (qpat_assum `mem_step_offset src _ = _`
        (strip_assume_tac o MATCH_MP mem_step_offset_shape) >>
      gvs[] >> drule_all snapshot_index_memory >> simp[]) >>
  qpat_assum `mem_step_offset src _ = _`
    (strip_assume_tac o MATCH_MP mem_step_offset_shape) >>
  qpat_assum `mem_step_offset rt _ = _`
    (strip_assume_tac o MATCH_MP mem_step_offset_shape) >>
  gvs[evaluated_type_fits_def] >>
  drule_all typed_memory_step_read >>
  metis_tac[cj 1 valueInfMemoryTheory.typed_value_in_memory_wf]
QED

Theorem vv_widened_local_project:
  vv_widened_local ce cx e t es v (LocatedValue ann p) s /\
  evaluate_type (get_tenv cx) t = SOME rt /\
  evaluate_type (get_tenv cx) child_t = SOME ct /\
  value_has_type rt v /\ well_formed_type_value rt /\
  ((?idx i. out = Subscript child_t e idx /\ sb = ValueSubscript (IntV i)) \/
   (?fld. out = Attribute child_t e fld /\ sb = AttrSubscript fld)) /\
  evaluate_subscripts rt v [sb] = INL child /\
  mem_step_offset rt sb = SOME (d,ct) /\
  eval_operand p.ptr_operand s = SOME w /\
  eval_operand child_op s = SOME cw /\ w2n cw = w2n w + d ==>
  vv_widened_local ce cx out child_t es child
    (LocatedValue child_t (mk_ptr child_op LocMemory with ptr_refs := refs)) s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `vv_widened_local _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [vv_widened_local_def]) >>
  qpat_x_assum `(?idx i. out = _ /\ _) \/ _`
    (fn shape => gvs[] >> assume_tac shape) >>
  qmatch_asmsub_rename_tac `evaluate_type (get_tenv cx) t = SOME rt` >>
  `?child_src. mem_step_offset src sb = SOME (d,child_src) /\
      evaluated_memory_layout child_src = evaluated_memory_layout ct` by
    (irule evaluated_memory_layout_step >> qexists_tac `rt` >> simp[]) >>
  `evaluated_type_fits child_src ct` by
    (irule evaluated_type_fits_step >>
     qpat_assum `mem_step_offset src sb = SOME (d,child_src)` (irule_at Any) >>
     qpat_assum `mem_step_offset rt sb = SOME (d,ct)` (irule_at Any) >> simp[]) >>
  `mem_path_offset entry.type (path ++ [sb]) = SOME (k + d,child_src)` by
    (irule mem_path_offset_snoc >> qexists_tac `src` >> simp[]) >>
  `k + d + type_memory_size child_src <= sz` by
    (`mem_path_offset src [sb] = SOME (d,child_src)` by simp[mem_path_offset_def] >>
     drule mem_path_offset_sound >> simp[] >> decide_tac) >>
  `evaluate_subscripts src v [sb] = INL child` by
    (qpat_assum `(?idx i. out = _ /\ _) \/ _` strip_assume_tac
     >- (gvs[] >>
         `evaluate_subscripts src v [ValueSubscript (IntV i)] =
           evaluate_subscripts rt v [ValueSubscript (IntV i)]` by
           (irule same_layout_index_read >> simp[]) >> gvs[]) >>
     gvs[] >>
     qpat_assum `mem_step_offset src _ = _`
       (strip_assume_tac o MATCH_MP mem_step_offset_shape) >>
     qpat_assum `mem_step_offset rt _ = _`
       (strip_assume_tac o MATCH_MP mem_step_offset_shape) >>
     gvs[evaluated_type_fits_def]) >>
  `base_from_widened_ifexp ce out` by
    (qpat_assum `(?idx i. out = _ /\ _) \/ _` strip_assume_tac >>
     gvs[base_from_widened_ifexp_def]) >>
  simp[vv_widened_local_def, mk_ptr_def] >>
  qexistsl_tac [`id`, `entry`, `path ++ [sb]`, `k + d`, `child_src`, `b`, `sz`] >>
  simp[AC ADD_ASSOC ADD_COMM]
  >~ [`evaluate_subscripts entry.type entry.value path = INL v`] >-
    (disj1_tac >>
     `subscripts_type entry.type path = SOME src`
       by metis_tac[mem_path_offset_sound] >>
     `evaluate_subscripts entry.type entry.value (path ++ [sb]) = INL child` by
       (drule_all_then (fn th => ONCE_REWRITE_TAC [th]) evaluate_subscripts_append >> simp[]) >>
     `MEM (ReadAcc (LocalRef id)) (accesses_expr e)` by
       drule_then ACCEPT_TAC allocLimitsPropsTheory.widened_ifexp_base_accesses_mem >>
     qpat_assum `(?idx i. out = _ /\ _) \/ _` strip_assume_tac >>
     gvs[widened_ifexp_base_accesses_def, accesses_expr_def, expr_writes_ok_def] >>
     rpt strip_tac
     >- (qpat_assum `expr_writes_ok _ e ==> !pending. ?target attrs tail. _`
           (drule_then (qspec_then `[]` (strip_assume_tac o SIMP_RULE (srw_ss()) []))) >>
         qexistsl_tac [`SubscriptTarget target idx`,`attrs`,`tail ++ [ValueSubscript (IntV i)] ++ MAP AttrSubscript pending`] >>
         simp[expr_places_def, listTheory.MEM_MAP, place_access_def] >>
         metis_tac[])
     >> qpat_assum `expr_writes_ok _ e ==> !pending. ?target attrs tail. _`
          (drule_then (qspec_then `fld::pending` strip_assume_tac)) >>
        qexistsl_tac [`AttributeTarget target fld`,`attrs`,`tail`] >>
        simp[expr_places_def, listTheory.MEM_MAP, place_access_def] >>
        ONCE_REWRITE_TAC [GSYM listTheory.APPEND_ASSOC] >> fs[]) >>
  disj2_tac >> conj_tac
  >- (qpat_assum `(?idx i. out = _ /\ _) \/ _` strip_assume_tac >>
      gvs[expr_writes_ok_def]) >>
  qexists_tac `err` >>
  conj_tac >- metis_tac[evaluate_subscripts_append_err] >>
  fs[snapshot_in_def] >>
  drule_all widened_snapshot_child_memory >>
  simp[snapshot_in_def, AC ADD_ASSOC ADD_COMM]
QED
