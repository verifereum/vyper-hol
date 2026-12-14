Theory exprSimPopNestedLocalMemory
Ancestors
  exprSimPop exprSimProps exprSimAggregateEncoding placeMemoryStepFrame placeMemoryPathRebuild
  valueEncoding valueEncodingDefs valueEncodingProps valueEncodingTyping
  loweringPosts vyperState vyperTyping vyperPlaceWriteSoundness
  vyperPlaceStatePreservation vyperTypeInvariants vyperAssignPreservesType
  venomState arithmetic context exprSimPopNestedLocalPath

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
  `val_wf etv v` by metis_tac[cj 1 value_has_type_val_wf] >>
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
