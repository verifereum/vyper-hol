(* The no-copy subscript takes vv_operand directly. A non-word stack
   result is a memory address here, just like a located memory result. *)
Theory bodyFullSubscriptOwnedIndexView
Ancestors
  valueInfMemory[qualified]
  bodyFullSubscriptCapturedEndpoint bodyFullSubscriptCapturedPlace loweringPosts exprSimMemDefs exprSimProps
  bodyPtrDefs bodyPtrBopHashFootprint logValueFramePtr
  context exprLoweringProps compileEnv vyperState vyperValue words
  exprSimHypsDefs[qualified] bodyFullSubscriptSlotSource bodyFullSubscriptCutTyping
  exprBodyPreTypingProps vyperTypeExprSoundness vyperTypeInvariants allocLimits
  vyperTypeEvalCaseProofs[qualified]

Theorem owned_stack_memory_post[local]:
  vv_post H ctx fn ce cx obj es sa sm s0 mid (Value av) (StackValue t op) s /\
  vv_own ce cx (post_value_type ce obj) sa sm mid (Value av) (StackValue t op) s /\
  ~is_word_type (post_value_type ce obj) ==>
  vv_post H ctx fn ce cx obj es sa sm s0 mid (Value av)
    (LocatedValue (post_value_type ce obj) (mk_ptr op LocMemory)) s
Proof
  simp[vv_post_def, vv_holds_def, expr_val_rel_def, vv_at_def, vv_own_def,
       expr_val_at_def, expr_val_own_def, mk_ptr_def, read_result_def, return_def] >>
  metis_tac[]
QED

Theorem owned_value_memory_post[local]:
  vv_post H ctx fn ce cx obj es sa sm s0 mid (Value av) vv s /\
  (vv_own ce cx (post_value_type ce obj) sa sm mid (Value av) vv s \/
   vv_detached_local ce cx (post_value_type ce obj) mid av vv s \/
   vv_widened_local ce cx obj (post_value_type ce obj) mid av vv s) /\
  ~is_word_type (post_value_type ce obj) /\
  (case vv_location vv of NONE => LocMemory | SOME l => l) = LocMemory ==>
  vv_post H ctx fn ce cx obj es sa sm s0 mid (Value av)
    (LocatedValue (post_value_type ce obj) (mk_ptr (vv_operand vv) LocMemory)) s
Proof
  Cases_on `vv` >> simp[vv_operand_def, vv_location_def]
  >- (simp[vv_detached_local_def, vv_widened_local_def] >> metis_tac[owned_stack_memory_post]) >>
  strip_tac >>
  gvs[vv_post_def, vv_holds_def, vv_at_def, vv_own_def, vv_storage_live_def, mk_ptr_def,
      read_result_def, return_def] >> metis_tac[]
QED

Theorem owned_value_memory_guarantees[local]:
  ~is_word_type ty /\
  (case vv_location vv of NONE => LocMemory | SOME l => l) = LocMemory ==>
  (vv_own ce cx ty sa sm ee (Value av) vv s <=>
   vv_own ce cx ty sa sm ee (Value av)
     (LocatedValue ty (mk_ptr (vv_operand vv) LocMemory)) s) /\
  ((?t p. vv = LocatedValue t p) ==>
   (vv_detached_local ce cx ty ee av vv s <=>
    vv_detached_local ce cx ty ee av
      (LocatedValue ty (mk_ptr (vv_operand vv) LocMemory)) s)) /\
  (ptr_vv_ok cx ty (Value av) vv ee G tn s <=>
   ptr_vv_ok cx ty (Value av)
     (LocatedValue ty (mk_ptr (vv_operand vv) LocMemory)) ee G tn s)
Proof
  Cases_on `vv` >>
  simp[vv_detached_local_def, vv_own_def, ptr_vv_ok_def, ptr_val_ok_def, expr_val_own_def,
       vv_operand_def, vv_location_def, mk_ptr_def, read_result_def, return_def]
QED

Theorem subscript_value_array_index_view:
  expr_body_pre_mods mods ce cx env (Subscript ann obj idx) es /\
  eval_expr cx obj es = (INL (Value av),mid) /\
  expr_type obj = ArrayT et bd /\
  ~copies_subscript_base ce obj idx /\ ~widened_ifexp_subscript_overlap ce obj idx /\
  post_value_type ce obj = expr_type obj /\
  evaluate_type (get_tenv cx) (expr_type obj) = SOME (ArrayTV etv bd) /\
  vv_post H ctx fn ce cx obj es sa sm s0 mid (Value av) vv s /\
  (vv_own ce cx (post_value_type ce obj) sa sm mid (Value av) vv s \/
   (~vyperTypeSystem$expr_writes_ok (\_. F) obj /\
    vv_detached_local ce cx (post_value_type ce obj) mid av vv s) \/
    vv_widened_local ce cx obj (post_value_type ce obj) mid av vv s) /\
  ptr_vv_ok cx (post_value_type ce obj) (Value av) vv mid G tn s /\
  (!t' p. vv = LocatedValue t' p ==> p.ptr_location = LocMemory) /\
  ptr_buf_ok ce obj (vv_operand vv) G s /\
  bind (eval_expr cx idx) (read_result cx) (mid with gas_obs := gs) = (INL key,fin) /\
  expr_post H ctx fn ce cx idx (mid with gas_obs := gs) sm sn s fin key op u /\
  ghost_kept_at lo ce (mid with gas_obs := gs) sm G tn s G' tn' /\
  local_ptrs_reserved ce sm /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sm x) /\
  (!l. vv_operand vv <> Label l) ==>
  (case vv_location vv of NONE => LocMemory | SOME l => l) = LocMemory /\
  (vv_own ce cx (expr_type obj) sa sm fin (Value av)
      (LocatedValue (expr_type obj) (mk_ptr (vv_operand vv) LocMemory)) u \/
   (~vyperTypeSystem$expr_writes_ok (\_. F) obj /\
    vv_detached_local ce cx (expr_type obj) fin av
      (LocatedValue (expr_type obj) (mk_ptr (vv_operand vv) LocMemory)) u) \/
    vv_widened_local ce cx obj (expr_type obj) fin av
      (LocatedValue (expr_type obj) (mk_ptr (vv_operand vv) LocMemory)) u) /\
  vv_at ce cx (expr_type obj) sa sm fin (Value av)
    (LocatedValue (expr_type obj) (mk_ptr (vv_operand vv) LocMemory)) u /\
  ptr_vv_ok cx (expr_type obj) (Value av) vv fin G' tn' u /\
  ptr_buf_ok ce obj (vv_operand vv) G' u /\
  value_has_type (ArrayTV etv bd) av /\
  val_wf (ArrayTV etv bd) av /\
  ?addr. eval_operand (vv_operand vv) s = SOME addr /\
         eval_operand (vv_operand vv) u = SOME addr /\
         w2n addr + type_memory_size (ArrayTV etv bd) < dimword (:256) /\
         (!mem. mem_agree_outside tn'.t_mem u.vs_memory mem ==>
                val_in_memory (ArrayTV etv bd) av (w2n addr) mem) /\
         (!cap. bd = Dynamic cap ==>
          ?vs x b sz. av = ArrayV (DynArrayV vs) /\
                      LENGTH vs <= cap /\
                      mload (w2n addr) u = n2w (LENGTH vs) /\
                      mem_word_taint tn'.t_mem (w2n addr) = {} /\
                      vv_operand vv = Var x /\
                      FLOOKUP G' x = SOME (b,sz) /\
                      b <= w2n addr /\
                      w2n addr + (cap * type_memory_size etv + 32) <= b + sz /\
                      ptr_covers G' tn' x u 32)
Proof
  DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
  `(case vv_location vv of NONE => LocMemory | SOME l => l) = LocMemory` by
    (Cases_on `vv` >> fs[vv_location_def]) >>
  `~is_word_type (post_value_type ce obj)` by simp[is_word_type_def] >>
  Q.SUBGOAL_THEN
    `vv_own ce cx (post_value_type ce obj) sa sm mid (Value av) vv s \/
     vv_detached_local ce cx (post_value_type ce obj) mid av vv s \/
     vv_widened_local ce cx obj (post_value_type ce obj) mid av vv s` ASSUME_TAC
  >- metis_tac[] >>
  drule_all_then assume_tac owned_value_memory_post >>
  drule_all_then strip_assume_tac owned_value_memory_guarantees >>
  `evaluate_type (get_tenv cx) (post_value_type ce obj) = SOME (ArrayTV etv bd)` by gvs[] >>
  (* Type the owned value at the base evaluation, without a singleton module pin. *)
  `value_has_type (ArrayTV etv bd) av` by
    (drule_all_then strip_assume_tac linked_array_subscript_base_typed >>
     drule_then strip_assume_tac expr_body_pre_mods_runtime_typing >>
     `eval_expr cx obj (es with gas_obs := es.gas_obs) = (INL (Value av),mid)` by simp[] >>
     drule_all_then strip_assume_tac marked_eval_source_typing >>
     `env.type_defs = get_tenv cx` by
       metis_tac[runtime_consistent_def,vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv] >>
     gvs[eval_result_typed_def]) >>
  `val_wf (ArrayTV etv bd) av` by
    (qpat_assum `vv_post _ _ _ _ _ _ _ _ _ _ _ _ (LocatedValue _ _) s`
       (mp_tac o cj 4 o PURE_REWRITE_RULE [vv_post_def]) >>
     simp[vv_at_def, mk_ptr_def, read_result_def, return_def] >>
     strip_tac >>
     qpat_assum `!v tvt. _ ==> val_wf _ _ /\ _`
       (qspecl_then [`av`,`ArrayTV etv bd`] mp_tac) >> simp[]) >>
  qabbrev_tac `p = mk_ptr (vv_operand vv) LocMemory` >>
  `p.ptr_location = LocMemory /\ p.ptr_operand = vv_operand vv` by
    simp[Abbr `p`, mk_ptr_def] >>
  `ptr_vv_ok cx (post_value_type ce obj) (Value av)
     (LocatedValue (post_value_type ce obj) p) mid G tn s` by metis_tac[] >>
  `(!x. p.ptr_operand = Var x ==> not_fresh_at sm x) /\
   (!l. p.ptr_operand <> Label l)` by simp[] >>
  `(vv_own ce cx (post_value_type ce obj) sa sm fin (Value av)
       (LocatedValue (post_value_type ce obj) p) u \/
     (~vyperTypeSystem$expr_writes_ok (\_. F) obj /\
      vv_detached_local ce cx (post_value_type ce obj) fin av
       (LocatedValue (post_value_type ce obj) p) u) \/
       vv_widened_local ce cx obj (post_value_type ce obj) fin av
         (LocatedValue (post_value_type ce obj) p) u) /\
    ptr_vv_ok cx (post_value_type ce obj) (Value av)
     (LocatedValue (post_value_type ce obj) p) fin G' tn' u /\
    ?w. eval_operand p.ptr_operand s = SOME w /\ eval_operand p.ptr_operand u = SOME w` by
    (qpat_assum `vv_own _ _ _ _ _ mid _ vv s \/ ((_ /\ _) \/ _)`
       (REPEAT_TCL DISJ_CASES_THEN strip_assume_tac)
     >- (`vv_own ce cx (post_value_type ce obj) sa sm mid (Value av)
           (LocatedValue (post_value_type ce obj) p) s` by metis_tac[] >>
         drule_all_then strip_assume_tac subscript_owned_value_transport >> metis_tac[])
     >- (`?t p'. vv = LocatedValue t p'` by fs[vv_detached_local_def] >>
         `vv_detached_local ce cx (post_value_type ce obj) mid av
            (LocatedValue (post_value_type ce obj) p) s` by metis_tac[] >>
         drule_all_then strip_assume_tac subscript_detached_value_transport >> metis_tac[]) >>
     `vv_widened_local ce cx obj (post_value_type ce obj) mid av
        (LocatedValue (post_value_type ce obj) p) s` by
       (Cases_on `vv` >- fs[vv_widened_local_def] >>
        qpat_x_assum `vv_widened_local _ _ _ _ _ _ (LocatedValue _ _) s` mp_tac >>
        simp[NoAsms, Abbr `p`, vv_widened_local_def, mk_ptr_def, vv_operand_def] >>
        strip_tac >> qexistsl_tac [`id`,`entry`,`path`,`k`,`src`,`dst`,`b`,`sz`,`w`] >> simp[]) >>
     `is_ArrayT (expr_type obj)` by simp[vyperASTTheory.is_ArrayT_def] >>
     drule_all_then strip_assume_tac subscript_widened_value_transport >> metis_tac[]) >>
  `!x. vv_operand vv = Var x ==> FLOOKUP G' x = FLOOKUP G x` by
    (fs[ghost_kept_at_def] >> metis_tac[]) >>
  `ptr_buf_ok ce obj (vv_operand vv) G' u` by
    (irule ptr_buf_ok_frame >> qexistsl [`G`,`s`] >> gvs[]) >>
  `ptr_vv_ok cx (expr_type obj) (Value av) vv fin G' tn' u` by metis_tac[] >>
  `read_result cx (Value av) mid = (INL av,mid)` by simp[read_result_def,return_def] >>
  drule_all_then assume_tac exprSimSubscriptArraySuffixTheory.vv_post_memory_footprint_bound >>
  `val_footprint (ArrayTV etv bd) av = type_memory_size (ArrayTV etv bd)` by
    (Cases_on `av` >> simp[val_footprint_def]) >>
  `ptr_mem_ok cx (expr_type obj) av (vv_operand vv) G' tn' u` by
    gvs[ptr_vv_ok_def, read_result_def, return_def] >>
  `eval_operand (vv_operand vv) s = SOME w /\ eval_operand (vv_operand vv) u = SOME w` by gvs[] >>
  `vv_at ce cx (post_value_type ce obj) sa sm fin (Value av)
      (LocatedValue (post_value_type ce obj) (mk_ptr (vv_operand vv) LocMemory)) u` by
    (qunabbrev_tac `p` >>
     irule subscript_value_at_index >>
     qpat_assum `expr_post H _ _ _ _ idx _ _ _ _ _ _ _ _` (irule_at Any) >>
     qpat_assum `vv_post H _ _ _ _ obj _ _ _ _ _ _ (LocatedValue _ _) _` (irule_at Any) >>
     simp[]) >>
  `!mem. mem_agree_outside tn'.t_mem u.vs_memory mem ==>
     val_in_memory (ArrayTV etv bd) av (w2n w) mem` by
    (qpat_assum `ptr_mem_ok cx (expr_type obj) av _ _ _ _`
       (mp_tac o REWRITE_RULE [ptr_mem_ok_def]) >>
     disch_then (qspecl_then [`ArrayTV etv bd`,`w`] mp_tac) >> simp[]) >>
  `!cap. bd = Dynamic cap ==>
      ?vs x b sz. av = ArrayV (DynArrayV vs) /\ LENGTH vs <= cap /\
        mload (w2n w) u = n2w (LENGTH vs) /\ mem_word_taint tn'.t_mem (w2n w) = {} /\
        vv_operand vv = Var x /\ FLOOKUP G' x = SOME (b,sz) /\ b <= w2n w /\
        w2n w + (cap * type_memory_size etv + 32) <= b + sz /\ ptr_covers G' tn' x u 32` by
    (qx_gen_tac `cap` >> disch_then SUBST_ALL_TAC >>
     qpat_assum `value_has_type (ArrayTV etv (Dynamic cap)) av`
       (mp_then Any strip_assume_tac typedMemoryCopyTheory.typed_copy_dynarray_typed_value) >>
     gvs[] >>
     `read_result cx (Value (ArrayV (DynArrayV vs))) fin =
       (INL (ArrayV (DynArrayV vs)),fin)` by simp[read_result_def,return_def] >>
     `eval_operand p.ptr_operand u = SOME w` by simp[] >>
     drule_all_then strip_assume_tac captured_dynamic_memory_input >>
     `vv_operand vv = Var x` by metis_tac[] >>
     `w2n w + (cap * type_memory_size etv + 32) <= b + sz` by
       (qpat_assum `w2n w + 32 + cap * type_memory_size etv <= b + sz` mp_tac >>
        PURE_REWRITE_TAC [GSYM arithmeticTheory.ADD_ASSOC,
          Q.SPECL [`32`,`cap * type_memory_size etv`] arithmeticTheory.ADD_COMM] >>
        REWRITE_TAC[]) >>
     qexistsl [`x`,`b`,`sz`] >> asm_rewrite_tac[]) >>
  gvs[Abbr `p`]
QED
