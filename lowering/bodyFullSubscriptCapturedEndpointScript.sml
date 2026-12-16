(* The dynamic length load observes the captured array at the index endpoint.
   The provenance row covers the allocation layout even when the length is zero. *)
Theory bodyFullSubscriptCapturedEndpoint
Ancestors
  bodyFullSubscriptCapturedPlace bodyPtrBopInMemoryContents
  bodyPtrBopHashFootprint exprSimSubscriptArraySuffix exprSimSubscriptArraySource
  exprSimSource typedCopyLayoutPtr valueEncodingProps ptrDiscipline bodyPtrDefs
  loweringPosts exprSimProps venomState valueEncoding words finite_map list
  exprSimHypsDefs[qualified] bodyFullSubscriptSlotSource bodyFullSubscriptCutTyping
  exprBodyPreTypingProps vyperTypeEvalProofs vyperTypeExprSoundness
  vyperTypeEvalCaseProofs[qualified] exprSimVVFrame exprSimPopNestedLocalMemory
  vyperPlaceWriteSoundness vyperTyping valueEncodingTyping exprSimCopy
  exprSimSubscriptArrayFramed stateRelProj context vyperTypeValues vyperState
  instMemFrontier bodyMemoryDefs

Theorem captured_dynamic_memory_input:
  ptr_vv_ok cx ty raw (LocatedValue t p) fin G tn u /\
  p.ptr_location = LocMemory /\
  read_result cx raw fin = (INL (ArrayV (DynArrayV vs)),fin) /\
  evaluate_type (get_tenv cx) ty = SOME (ArrayTV etv (Dynamic cap)) /\
  eval_operand p.ptr_operand u = SOME a ==>
  (!mem. mem_agree_outside tn.t_mem u.vs_memory mem ==>
     val_in_memory (ArrayTV etv (Dynamic cap)) (ArrayV (DynArrayV vs)) (w2n a) mem) /\
  mload (w2n a) u = n2w (LENGTH vs) /\
  mem_word_taint tn.t_mem (w2n a) = {} /\
  ?x b sz. p.ptr_operand = Var x /\ FLOOKUP G x = SOME (b,sz) /\
    b <= w2n a /\ w2n a + 32 + cap * type_memory_size etv <= b + sz /\
    ptr_covers G tn x u 32
Proof
  strip_tac >>
  `op_taint tn p.ptr_operand = {} /\
   ptr_mem_ok cx ty (ArrayV (DynArrayV vs)) p.ptr_operand G tn u` by
    fs[ptr_vv_ok_def] >>
  conj_asm1_tac >- metis_tac[ptr_mem_ok_robust] >>
  conj_tac
  >- (`mem_agree_outside tn.t_mem u.vs_memory u.vs_memory` by
        simp[mem_agree_outside_def] >>
      metis_tac[dynarray_in_memory_robust_length, mem_word_at_eq_mload]) >>
  conj_tac >- metis_tac[dynarray_memory_header_clean] >>
  `val_footprint (ArrayTV etv (Dynamic cap)) (ArrayV (DynArrayV vs)) <> 0` by
    simp[val_footprint_def, type_memory_size_def] >>
  drule_all_then strip_assume_tac ptr_mem_ok_bounds >>
  gvs[exprSimPropsTheory.val_store_size_def, type_memory_size_def,
      ptr_covers_def, eval_operand_def] >>
  goal_assum (drule_at Any) >> qexistsl [`a`,`b`,`sz`] >> simp[] >> decide_tac
QED

Theorem subscript_detached_array_element:
  vv_detached_local ce cx (ArrayT et bd) es (ArrayV av)
    (LocatedValue ann (mk_ptr bop LocMemory)) u /\
  evaluate_type (get_tenv cx) (ArrayT et bd) = SOME (ArrayTV tv bd) /\
  evaluate_type (get_tenv cx) et = SOME tv /\
  value_has_type (ArrayTV tv bd) (ArrayV av) /\
  evaluate_subscripts (ArrayTV tv bd) (ArrayV av) [ValueSubscript (IntV i)] = INL v /\
  mem_step_offset (ArrayTV tv bd) (ValueSubscript (IntV i)) = SOME (j,tv) /\
  eval_operand bop u = SOME a /\ eval_operand bop q = SOME a /\
  eval_operand dst q = SOME w /\ w2n w = w2n a + j /\
  q.vs_memory = u.vs_memory /\
  (!nm b sz. local_region ce es.scopes u nm b sz ==> local_region ce es.scopes q nm b sz) ==>
  vv_detached_local ce cx et es v
    (LocatedValue et (mk_ptr dst LocMemory with ptr_refs := refs)) q
Proof
  strip_tac >>
  `vv_detached_local ce cx (ArrayT et bd) es (ArrayV av)
      (LocatedValue ann (mk_ptr bop LocMemory)) q` by
    (irule vv_detached_local_frame >>
     qpat_assum `vv_detached_local _ _ _ _ _ _ u` (irule_at Any) >>
     simp[mk_ptr_def, locals_kept_mem]) >>
  irule vv_detached_local_project >>
  qpat_assum `vv_detached_local _ _ _ _ _ _ q` (irule_at Any) >>
  qpat_assum `mem_step_offset _ _ = SOME (j,tv)` (irule_at Any) >>
  simp[mutable_place_path_def] >>
  metis_tac[evaluate_type_well_formed_type_value]
QED

Theorem subscript_widened_array_element:
  vv_widened_local ce cx obj (ArrayT et bd) es (ArrayV av)
    (LocatedValue ann (mk_ptr old_op LocMemory)) u /\
  evaluate_type (get_tenv cx) (ArrayT et bd) = SOME (ArrayTV etv bd) /\
  evaluate_type (get_tenv cx) et = SOME etv /\
  value_has_type (ArrayTV etv bd) (ArrayV av) /\
  evaluate_subscripts (ArrayTV etv bd) (ArrayV av) [ValueSubscript (IntV i)] = INL v /\
  mem_step_offset (ArrayTV etv bd) (ValueSubscript (IntV i)) = SOME (j,etv) /\
  q.vs_memory = u.vs_memory /\
  (!id b sz. local_region ce es.scopes u id b sz ==> local_region ce es.scopes q id b sz) /\
  eval_operand old_op u = SOME w /\ eval_operand old_op q = SOME w /\
  eval_operand dst q = SOME dw /\ w2n dw = w2n w + j ==>
  vv_widened_local ce cx (Subscript et obj idx) et es v
    (LocatedValue et (mk_ptr dst LocMemory with ptr_refs := refs)) q
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `vv_widened_local ce cx obj (ArrayT et bd) es (ArrayV av)
    (LocatedValue ann (mk_ptr old_op LocMemory)) q` by
    (irule vv_widened_local_frame >>
     qpat_assum `vv_widened_local _ _ _ _ _ _ _ u` (irule_at Any) >>
     simp[mk_ptr_def, locals_kept_def]) >>
  irule vv_widened_local_project >>
  qpat_assum `vv_widened_local _ _ _ _ _ _ _ q` (irule_at Any) >>
  qpat_assum `mem_step_offset _ _ = _` (irule_at Any) >>
  qexistsl_tac [`w`,`dw`] >>
  simp[mk_ptr_def] >> metis_tac[evaluate_type_well_formed_type_value]
QED

Theorem subscript_value_at_index:
  vv_post H ctx fn ce cx obj es sa sm s0 mid (Value v)
    (LocatedValue ann (mk_ptr bop LocMemory)) s /\
  expr_post H ctx fn ce cx idx (mid with gas_obs := gs) sm sn s fin key iop u /\
  local_ptrs_reserved ce sm /\ eval_operand bop s = eval_operand bop u ==>
  vv_at ce cx (post_value_type ce obj) sa sm fin (Value v)
    (LocatedValue ann (mk_ptr bop LocMemory)) u
Proof
  strip_tac >> fs[vv_post_def, expr_post_def] >>
  `MAP FDOM mid.scopes = MAP FDOM fin.scopes` by fs[locals_kept_def] >>
  `local_ptrs_rel fn ce mid.scopes s` by metis_tac[stmt_state_rel_local_ptrs_alloca] >>
  `!nm b sz. local_region ce fin.scopes u nm b sz <=> local_region ce mid.scopes s nm b sz` by
    (rpt gen_tac >> eq_tac >> strip_tac
     >- (irule local_region_frame >> conj_tac >- metis_tac[] >>
         qexistsl [`sm`,`fin.scopes`,`u`] >> simp[]) >>
     irule local_region_frame_fwd >> qexistsl [`s`,`sm`,`mid.scopes`] >> simp[]) >>
  qpat_assum `vv_at _ _ _ _ _ mid _ _ s` mp_tac >>
  simp[NoAsms, vv_at_def, mk_ptr_def, read_result_def, return_def] >>
  disch_then (fn th => gen_tac >> disch_then (strip_assume_tac o MATCH_MP (SPEC_ALL th))) >>
  `eval_operand bop u = SOME w` by metis_tac[] >>
  qexists_tac `w` >> simp[]
  >~ [`FLOOKUP s.vs_allocas aid = SOME (b,sz)`]
  >- (disj1_tac >> qexistsl [`aid`,`b`,`sz`] >> simp[] >> first_assum ACCEPT_TAC)
  >~ [`local_region ce mid.scopes s n b sz`]
  >- (disj2_tac >> disj1_tac >> qexistsl [`n`,`b`,`sz`] >> simp[]) >>
  simp[]
QED

Theorem subscript_array_value_at_element:
  vv_at ce cx (ArrayT et bd) sa sb es (Value (ArrayV av))
    (LocatedValue ann (mk_ptr bop LocMemory)) q /\
  evaluate_type (get_tenv cx) (ArrayT et bd) = SOME (ArrayTV tv bd) /\
  evaluate_type (get_tenv cx) et = SOME tv /\ val_wf tv v /\
  mem_step_offset (ArrayTV tv bd) (ValueSubscript (IntV i)) = SOME (j,tv) /\
  eval_operand bop q = SOME a /\ eval_operand dst q = SOME w /\ w2n w = w2n a + j /\
  j + val_footprint tv v <= val_footprint (ArrayTV tv bd) (ArrayV av) ==>
  vv_at ce cx et sa sb es (Value v) (LocatedValue et (mk_ptr dst LocMemory)) q
Proof
  strip_tac >>
  qpat_x_assum `vv_at _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[vv_at_def, mk_ptr_def, read_result_def, return_def] >>
  strip_tac >> gvs[]
  >- (disj1_tac >> qexistsl [`aid`,`b`,`sz`] >>
      simp[] >> first_assum ACCEPT_TAC)
  >- (disj2_tac >> disj1_tac >> qexistsl [`n`,`b`,`sz`] >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- decide_tac >>
      conj_tac >- decide_tac >>
      `j + w2n a - b = (w2n a - b) + j` by decide_tac >>
      pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
      irule local_val_at_array_element >>
      qpat_assum `mem_step_offset _ _ = SOME (j,tv)` (irule_at Any) >>
      qexists_tac `av` >> first_assum ACCEPT_TAC) >>
  disj2_tac >> disj2_tac >> decide_tac
QED

Theorem subscript_array_value_frontier:
  vv_at ce cx (ArrayT et bd) sa sb es (Value (ArrayV av))
    (LocatedValue ann (mk_ptr bop LocMemory)) u /\
  stmt_state_rel H ctx fn ce cx es u /\
  evaluate_type (get_tenv cx) (ArrayT et bd) = SOME (ArrayTV tv bd) /\
  eval_operand bop u = SOME w /\ type_memory_size (ArrayTV tv bd) <> 0 ==>
  w2n w + type_memory_size (ArrayTV tv bd) <= u.vs_alloca_next
Proof
  strip_tac >>
  qpat_x_assum `vv_at _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[vv_at_def, mk_ptr_def, read_result_def, return_def, val_footprint_def] >>
  strip_tac
  >- (`alloca_next_valid u` by
        metis_tac[stmt_state_rel_local_ptrs_alloca, venomMemDefsTheory.alloca_inv_def] >>
      drule_all instMemFrontierTheory.alloca_region_below_frontier >> simp[] >> decide_tac) >>
  drule_all bodyMemoryDefsTheory.body_local_region_frontier >> decide_tac
QED
