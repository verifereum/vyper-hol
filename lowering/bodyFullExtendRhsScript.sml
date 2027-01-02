Theory bodyFullExtendRhs
Ancestors
  annassignRelayoutSource[qualified]
  placeRelayoutSemantic[qualified] memoryValueFrame[qualified] valueEncodingDefs[qualified]
  bodyCopyReadPhysicalTypeMods bodyFullAssignImmutableFrontier bodyFullBopRestWordSource
  bodyFullUnwrap bodyFullIfExpReach fragGasSeqPtr vyperStorageFootprint
  typedCopyOriginPtr
  typedCopyCompatibility exprBodyPreProps exprSimHypsDefs
  exprSimAbiDecodeEntryTyping compileEnv exprLowering valueEncodingTyping
  vyperInterpreter vyperState vyperAST vyperTypeArgFits vyperTypeSystem
  vyperTypeValues vyperTyping list exprOperandVar
  bodyPtrDefs exprSimProps loweringPosts valueEncoding valueEncodingDefs
  venomState context words arithmetic
  allocLimits bodySim stmtSimReturn bodyFullExtendStage vyperValue
  fragExec fragGasOriginPtr fragGasOriginPtrDead gasOriginPtrLabels contextRawReachable exprLoweringProps
  exprSimIfExpWidenedAdapter exprSimMemDefs exprSimVVFrame loweringStateRelDefs
  logValueFramePtr freshWrites
  venomMemDefs typedCopyOriginPtrBase typedMemoryCopy venomLayout ptrDiscipline

Theorem extend_rhs_array_layout:
  expr_body_pre_mods mods ce cx env e es /\
  expr_type e = ArrayT ann_elem (Dynamic ann_cap) /\
  type_widens_to env.type_defs ann_elem dst_ty /\ assignable_type env.type_defs dst_ty /\
  evaluate_type (get_tenv cx) dst_ty = SOME dtv /\
  bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (INL v,ee) /\
  acyclic_struct_metadata ce.ce_struct_fields ==>
  ?src_ty cap stv vs.
    lowered_value_type ce e = ArrayT src_ty (Dynamic cap) /\
    post_value_type ce e = ArrayT src_ty (Dynamic cap) /\
    evaluate_type (get_tenv cx) (ArrayT src_ty (Dynamic cap)) =
      SOME (ArrayTV stv (Dynamic cap)) /\
    evaluate_type (get_tenv cx) src_ty = SOME stv /\
    v = ArrayV (DynArrayV vs) /\
    value_has_type (ArrayTV stv (Dynamic cap)) v /\
    val_wf (ArrayTV stv (Dynamic cap)) v /\
    type_memory_size (ArrayTV stv (Dynamic cap)) < 2 ** 64 /\
    type_memory_bytes ce src_ty = type_memory_size stv /\
    type_memory_bytes ce dst_ty = type_memory_size dtv /\
    !i. i < LENGTH vs ==>
      typed_copy_origin_ptr_entry F ce ctx dst_ty src_ty dtv stv (EL i vs) /\
      value_has_type dtv (EL i vs) /\
      val_wf dtv (EL i vs)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  drule_all_then assume_tac copy_lowered_fits_mods >>
  `?src_ty cap. lowered_value_type ce e = ArrayT src_ty (Dynamic cap)` by
    (Cases_on `lowered_value_type ce e` >> gvs[arg_type_fits_def] >>
     rename1 `arg_type_fits (ArrayT _ bd) _` >> Cases_on `bd` >>
     gvs[arg_type_fits_def]) >>
  rename1 `lowered_value_type ce e = ArrayT src_ty (Dynamic cap)` >>
  `~is_word_type (expr_type e)` by simp[is_word_type_def] >>
  drule_all copy_read_physical_type_gas_obs_mods >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (qx_choosel_then [`pt`,`rt`] (map_every assume_tac o CONJUNCTS)))) >>
  `post_value_type ce e = ArrayT src_ty (Dynamic cap)` by
    (qpat_x_assum `post_value_type ce e = lowered_value_type ce e \/ _` mp_tac >>
     qpat_assum `lowered_value_type ce e = ArrayT _ _` (PURE_REWRITE_TAC o single) >>
     simp[is_bytestring_type_def]) >>
  `?stv. rt = ArrayTV stv (Dynamic cap) /\ evaluate_type (get_tenv cx) src_ty = SOME stv` by
    (irule evaluate_type_ArrayT_cases >> metis_tac[]) >>
  rename1 `rt = ArrayTV stv (Dynamic cap)` >>
  `?vs. v = ArrayV (DynArrayV vs) /\ LENGTH vs <= cap /\ all_have_type stv vs` by
    metis_tac[typed_copy_dynarray_typed_value] >>
  rename1 `v = ArrayV (DynArrayV vs)` >>
  `pt = ArrayTV stv (Dynamic cap)` by metis_tac[optionTheory.SOME_11] >>
  `type_memory_size (ArrayTV stv (Dynamic cap)) < 2 ** 64` by
    (drule_then (qspec_then `ArrayTV stv (Dynamic cap)` mp_tac)
       body_post_type_allocation_bound_mods >> simp[]) >>
  `type_memory_bytes ce src_ty = type_memory_size stv /\
   type_memory_bytes ce dst_ty = type_memory_size dtv` by
    (conj_tac >> irule copy_read_type_memory >> metis_tac[]) >>
  `type_widens_to (get_tenv cx) src_ty dst_ty` by
    (`env.type_defs = get_tenv cx` by drule_then ACCEPT_TAC abi_decode_inv_type_env >>
     `arg_type_fits src_ty ann_elem` by
       (qpat_x_assum `arg_type_fits (lowered_value_type ce e) (expr_type e)` mp_tac >>
        qpat_assum `lowered_value_type ce e = ArrayT _ _` (PURE_REWRITE_TAC o single) >>
        qpat_assum `expr_type e = ArrayT _ _` (PURE_REWRITE_TAC o single) >>
        simp[arg_type_fits_def]) >>
     `well_formed_type (get_tenv cx) ann_elem` by
       (drule expr_body_pre_mods_type_evaluates >>
        simp[optionTheory.IS_SOME_EXISTS, well_formed_type_def] >>
        metis_tac[evaluate_type_ArrayT_cases]) >>
     `type_widens_to (get_tenv cx) src_ty ann_elem` by simp[type_widens_to_def] >>
     `type_widens_to (get_tenv cx) ann_elem dst_ty` by metis_tac[] >>
     irule typedCopyCompatibilityTheory.type_widens_to_trans >>
     qexists_tac `ann_elem` >> asm_rewrite_tac[]) >>
  `evaluate_type (get_tenv cx) (ArrayT src_ty (Dynamic cap)) =
      SOME (ArrayTV stv (Dynamic cap)) /\
    value_has_type (ArrayTV stv (Dynamic cap)) (ArrayV (DynArrayV vs))` by metis_tac[] >>
  `env.type_defs = get_tenv cx` by drule_then ACCEPT_TAC abi_decode_inv_type_env >>
  `assignable_type (get_tenv cx) src_ty /\ assignable_type (get_tenv cx) dst_ty` by
    (qpat_assum `assignable_type env.type_defs dst_ty` mp_tac >>
     qpat_assum `type_widens_to (get_tenv cx) src_ty dst_ty` mp_tac >>
     qpat_assum `evaluate_type _ src_ty = SOME stv` mp_tac >>
     qpat_assum `env.type_defs = _` mp_tac >> POP_ASSUM_LIST (K all_tac) >>
     rpt strip_tac >> gvs[type_widens_to_def] >>
     metis_tac[cj 1 annassignRelayoutSourceTheory.arg_type_fits_source_assignable,
               well_formed_type_def, optionTheory.IS_SOME_EXISTS]) >>
  `!v. value_no_inf stv v` by
    (qpat_assum `assignable_type (get_tenv cx) src_ty`
       (fn th => qpat_assum `evaluate_type _ src_ty = SOME stv`
          (ACCEPT_TAC o cj 2 o MATCH_MP assignable_type_evaluate_no_inf o CONJ th))) >>
  `!v. value_no_inf dtv v` by
    (qpat_assum `assignable_type (get_tenv cx) dst_ty`
       (fn th => qpat_assum `evaluate_type _ dst_ty = SOME _`
          (ACCEPT_TAC o cj 2 o MATCH_MP assignable_type_evaluate_no_inf o CONJ th))) >>
  `val_wf (ArrayTV stv (Dynamic cap)) (ArrayV (DynArrayV vs))` by
    (irule (cj 1 valueEncodingTypingTheory.value_has_type_val_wf) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     simp[inf_leaves_ok_def] >>
     qpat_assum `!v. value_no_inf stv v` mp_tac >> POP_ASSUM_LIST (K all_tac) >>
     Induct_on `vs` >> simp[inf_leaves_ok_def]) >>
  qexistsl_tac [`src_ty`,`cap`,`stv`,`vs`] >>
  asm_rewrite_tac[] >> gen_tac >> disch_tac >>
  `value_has_type stv (EL i vs)` by fs[all_have_type_EVERY, EVERY_EL] >>
  `value_has_type dtv (EL i vs)` by
    metis_tac[type_widens_to_value_has_type, optionTheory.SOME_11] >>
  `val_wf stv (EL i vs) /\ val_wf dtv (EL i vs)` by
    (conj_tac >> irule (cj 1 valueEncodingTypingTheory.value_has_type_val_wf) >> simp[]) >>
  simp[] >> irule (Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_rank_entry) >>
  simp[] >> qexists_tac `get_tenv cx` >>
  qpat_assum `expr_sim_inv_mods _ _ _ _ _` mp_tac >>
  PURE_REWRITE_TAC[expr_sim_inv_mods_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC
QED

Theorem extend_rhs_unwrapped_pointer:
  unwrap_value ce vv sb = (op,sc) /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sb x) /\
  evaluate_type (get_tenv cx) (post_value_type ce e) = SOME (ArrayTV stv (Dynamic cap)) /\
  ~is_word_type (post_value_type ce e) /\
  eval_operand op s = SOME sw /\
  ptr_val_ok cx (post_value_type ce e) (ArrayV (DynArrayV vs)) op G tn s /\
  val_wf (ArrayTV stv (Dynamic cap)) (ArrayV (DynArrayV vs)) /\
  w2n sw + type_memory_size (ArrayTV stv (Dynamic cap)) <= s.vs_alloca_next ==>
  ?source. op = Var source /\ not_fresh_at sc source /\ lookup_var source s = SOME sw /\
    ptr_covers G tn source s (32 + LENGTH vs * type_memory_size stv) /\
    w2n sw + (32 + LENGTH vs * type_memory_size stv) <= s.vs_alloca_next /\
    !m. mem_agree_outside tn.t_mem s.vs_memory m ==>
      val_in_memory (ArrayTV stv (Dynamic cap)) (ArrayV (DynArrayV vs)) (w2n sw) m
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `ptr_val_ok _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [ptr_val_ok_def]) >>
  `ptr_mem_ok cx (post_value_type ce e) (ArrayV (DynArrayV vs)) op G tn s` by metis_tac[] >>
  qpat_x_assum `ptr_mem_ok _ _ _ _ _ _ _`
    (mp_tac o PURE_REWRITE_RULE [ptr_mem_ok_def]) >>
  disch_then (qspecl_then [`ArrayTV stv (Dynamic cap)`,`sw`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  PURE_REWRITE_TAC[val_footprint_def, val_store_size_def] >>
  simp[Once type_memory_size_def] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`source`,`b`,`sz`] (map_every assume_tac o CONJUNCTS))) >>
  `LENGTH vs <= cap` by fs[typed_copy_dynarray_wf] >>
  `LENGTH vs * type_memory_size stv <= cap * type_memory_size stv` by
    (irule LESS_MONO_MULT2 >> simp[]) >>
  `w2n sw + (32 + LENGTH vs * type_memory_size stv) <= s.vs_alloca_next` by
    (qpat_assum `w2n sw + type_memory_size (ArrayTV stv (Dynamic cap)) <= _`
       (assume_tac o PURE_REWRITE_RULE [Once type_memory_size_def]) >> decide_tac) >>
  `lookup_var source s = SOME sw` by fs[eval_operand_def] >>
  `not_fresh_at sc source` by
    (drule compiler_unwrap_value_var >>
     disch_then (qspec_then `source` match_mp_tac) >>
     Cases_on `vv` >> fs[vv_operand_def]) >>
  `ptr_covers G tn source s (LENGTH vs * type_memory_size stv + 32)` by
    (PURE_REWRITE_TAC[ptr_covers_def] >> conj_tac >- metis_tac[] >>
     qexistsl_tac [`sw`,`b`,`sz`] >> asm_rewrite_tac[] >>
     qpat_assum `type_memory_size (ArrayTV stv (Dynamic cap)) + w2n sw <= _`
       (assume_tac o PURE_REWRITE_RULE [Once type_memory_size_def]) >>
     decide_tac) >>
  qexists_tac `source` >> simp[]
QED

Theorem extend_target_element_size:
  stmt_exprs_ok ce (Extend target e) /\
  target_place_type ce target = SOME (ValPT (ArrayT elem (Dynamic cap))) /\
  expr_sim_inv_mods mods ce cx env es /\
  evaluate_type (get_tenv cx) elem = SOME dtv ==>
  type_memory_bytes ce elem = type_memory_size dtv /\ type_memory_size dtv < 2 ** 64
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac copy_read_type_memory >> asm_rewrite_tac[] >>
  Cases_on `is_word_type elem`
  >- (drule_all_then strip_assume_tac word_type_sizes >> simp[]) >>
  fs[stmt_exprs_ok_def, alloc_limits_stmt_def]
QED

Theorem extend_capacity_bounds:
  stmt_exprs_ok cenv (Extend target e) /\
  target_place_type cenv target = SOME (ValPT (ArrayT elem (Dynamic cap))) /\
  expr_type e = ArrayT ann_elem (Dynamic ann_cap) /\
  evaluate_type tenv elem = SOME dtv /\
  evaluate_type tenv (ArrayT elem (Dynamic cap)) = SOME (ArrayTV dtv (Dynamic cap)) /\
  old_len <= cap /\ new_len <= ann_cap ==>
  old_len + new_len < dimword (:256) /\ SUC cap < dimword (:256)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `cap + ann_cap < dimword (:256)` by
    fs[stmt_exprs_ok_def, alloc_limits_stmt_def, dimword_def] >>
  conj_tac >- decide_tac >>
  qpat_assum `evaluate_type tenv (ArrayT elem (Dynamic cap)) = SOME _`
    (mp_tac o PURE_ONCE_REWRITE_RULE [evaluate_type_def]) >>
  simp[LET_THM, type_slot_size_def] >> strip_tac >>
  `cap <= cap * type_slot_size dtv` by
    (`1 * cap <= type_slot_size dtv * cap` by simp[LE_MULT_RCANCEL] >>
     pop_assum mp_tac >> once_rewrite_tac[MULT_COMM] >> simp[]) >>
  decide_tac
QED

Theorem extend_stage_unwrapped_rhs:
  unwrap_value cenv vv sb = (op,sc) /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sb x) /\
  stage_extend_source cenv op src_ty elem sc = (scratch,sf) /\
  fn_has_code sc sf func /\ fn_inst_ids_distinct func /\ MEM func ctx.ctx_functions /\
  ~s.vs_halted /\ s.vs_current_bb = sc.cs_current_bb /\ s.vs_inst_idx = LENGTH sc.cs_current_insts /\
  (!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0) /\
  (!fn i u. frag_reachable ctx func s fn i u ==> dalloca_fmp_headroom i u) /\
  post_value_type cenv e = ArrayT src_ty (Dynamic cap) /\
  evaluate_type (get_tenv cx) (ArrayT src_ty (Dynamic cap)) = SOME (ArrayTV stv (Dynamic cap)) /\
  evaluate_type (get_tenv cx) src_ty = SOME stv /\ evaluate_type (get_tenv cx) elem = SOME dtv /\
  type_memory_size (ArrayTV stv (Dynamic cap)) < 2 ** 64 /\ type_memory_size dtv < 2 ** 64 /\
  type_memory_bytes cenv src_ty = type_memory_size stv /\
  type_memory_bytes cenv elem = type_memory_size dtv /\
  val_wf (ArrayTV stv (Dynamic cap)) (ArrayV (DynArrayV vs)) /\
  (!i. i < LENGTH vs ==>
    typed_copy_origin_ptr_entry F cenv ctx elem src_ty dtv stv (EL i vs) /\
    val_wf dtv (EL i vs)) /\
  expr_post H ctx func cenv cx e es sa sc s0 ee (ArrayV (DynArrayV vs)) op s /\
  ghost_inv_at D lo d cenv cx ee G tn s /\
  ptr_val_ok cx (post_value_type cenv e) (ArrayV (DynArrayV vs)) op G tn s /\
  (!rt w. evaluate_type (get_tenv cx) (ArrayT src_ty (Dynamic cap)) = SOME rt /\
          eval_operand op s = SOME w ==>
          type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= s.vs_alloca_next) ==>
  ?scratch_name t Gf tf.
    scratch = Var scratch_name /\ lookup_var scratch_name t = SOME s.vs_fmp /\
    ctx_has_dalloca ctx /\ not_fresh_at sf scratch_name /\
    ptr_covers Gf tf scratch_name t (32 + LENGTH vs * type_memory_size dtv) /\
    ~t.vs_halted /\ t.vs_current_bb = sf.cs_current_bb /\
    t.vs_inst_idx = LENGTH sf.cs_current_insts /\
    (!dead. gas_origin_ptr_path F (dead,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf)) /\
    w2n t.vs_fmp = w2n s.vs_fmp + venomLayout$ceil32 (32 + LENGTH vs * type_memory_size dtv) /\
    t.vs_initial_fmp = s.vs_initial_fmp /\ t.vs_alloca_next = s.vs_alloca_next /\
    allocas_below_fmp t /\ allocas_from lo t /\
    typed_copy_state_frame sc (w2n s.vs_fmp) (32 + LENGTH vs * type_memory_size dtv)
      (s with vs_fmp := t.vs_fmp) t /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!i. ~(w2n s.vs_fmp <= i /\ i < w2n t.vs_fmp) ==> (i IN tf.t_mem <=> i IN tn.t_mem)) /\
    (!p. not_fresh_at sc p ==>
      FLOOKUP Gf p = FLOOKUP G p /\ op_taint tf (Var p) = op_taint tn (Var p)) /\
    (!dst_cap m. mem_agree_outside tf.t_mem t.vs_memory m ==>
       val_in_memory (ArrayTV dtv (Dynamic dst_cap))
         (ArrayV (DynArrayV vs)) (w2n s.vs_fmp) m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [expr_post_def]) >>
  `?sw. eval_operand op s = SOME sw` by
    (qpat_assum `expr_val_rel _ _ _ _ _`
       (qx_choose_then `w` assume_tac o REWRITE_RULE [expr_val_rel_def]) >>
     qexists_tac `w` >> first_assum (ACCEPT_TAC o CONJUNCT1)) >>
  `type_memory_size (ArrayTV stv (Dynamic cap)) <> 0` by simp[Once type_memory_size_def] >>
  `w2n sw + type_memory_size (ArrayTV stv (Dynamic cap)) <= s.vs_alloca_next` by
    (qpat_assum `!rt w. evaluate_type (get_tenv cx) (ArrayT src_ty (Dynamic cap)) = SOME rt /\
        eval_operand op s = SOME w ==> _`
       (qspecl_then [`ArrayTV stv (Dynamic cap)`,`sw:bytes32`] mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >> asm_rewrite_tac[]) >>
  `~is_word_type (post_value_type cenv e)` by simp[is_word_type_def] >>
  mp_tac (Q.INST [`ce` |-> `cenv`] extend_rhs_unwrapped_pointer) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `source` (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `op = Var source` SUBST_ALL_TAC >>
  `fmp_room ctx func s /\ alloca_next_valid s` by fs[stmt_state_rel_def, alloca_inv_def] >>
  `allocas_from lo s /\ lo <= s.vs_alloca_next` by fs[ghost_inv_at_def] >>
  mp_tac (Q.INST [`sa` |-> `sc`, `tenv` |-> `get_tenv cx`, `src_ref` |-> `sw`,
      `D` |-> `<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>`]
    stage_extend_source_run) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`scratch_name`,`t`,`Gf`,`tf`]
    (map_every assume_tac o CONJUNCTS)) >>
  drule_all_then strip_assume_tac extend_stage_allocation_site >>
  `not_fresh_at sf scratch_name` by
    (qpat_assum `!x. scratch = Var x ==> _`
       (irule o Q.SPEC `scratch_name`) >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`scratch_name`,`t`,`Gf`,`tf`] >> asm_rewrite_tac[] >>
  gen_tac >> irule gas_origin_ptr_path_from_no_dead >> first_assum ACCEPT_TAC
QED

Theorem extend_rhs_recheck_frame:
  ci_mono sa sm /\ ci_mono sm sr /\ local_ptrs_reserved cenv sm /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sm x) /\
  EVERY (\op. !x. op = Var x ==> not_fresh_at sm x) (vv_refs vv) /\
  typed_copy_state_frame sm 0 0 s t /\ t.vs_memory = s.vs_memory /\
  tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\
  (!x. not_fresh_at sm x ==> FLOOKUP J x = FLOOKUP G x /\
    op_taint tf (Var x) = op_taint tn (Var x)) /\
  stmt_state_rel H ctx func cenv cx ee t /\
  vv_post H ctx func cenv cx e es sa sm s0 ee raw vv s /\
  vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) ee raw vv s /\
  ptr_vv_ok cx (post_value_type cenv e) raw vv ee G tn s /\
  (vv_location vv = SOME LocMemory \/
    vv_location vv = NONE /\ ~is_word_type (post_value_type cenv e) ==>
    ptr_buf_ok cenv e (vv_operand vv) G s) ==>
  vv_post H ctx func cenv cx e es sa sm s0 ee raw vv t /\
  vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) ee raw vv t /\
  ptr_vv_ok cx (post_value_type cenv e) raw vv ee J tf t /\
  (vv_location vv = SOME LocMemory \/
    vv_location vv = NONE /\ ~is_word_type (post_value_type cenv e) ==>
    ptr_buf_ok cenv e (vv_operand vv) J t) /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sr x)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `typed_copy_state_frame _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [typed_copy_state_frame_def]) >>
  `t.vs_labels = s.vs_labels /\ t.vs_allocas = s.vs_allocas /\
   t.vs_alloca_next = s.vs_alloca_next /\ t.vs_accounts = s.vs_accounts /\
   t.vs_transient = s.vs_transient /\ t.vs_call_ctx = s.vs_call_ctx` by
    (qpat_assum `t with <|vs_vars := _; vs_memory := _; vs_prev_bb := _;
                           vs_current_bb := _; vs_inst_idx := _|> = s`
       (mp_tac o REWRITE_RULE [venom_state_component_equality]) >> simp[]) >>
  `eval_operand (vv_operand vv) t = eval_operand (vv_operand vv) s /\
   op_taint tf (vv_operand vv) = op_taint tn (vv_operand vv) /\
   op_prov J (vv_operand vv) = op_prov G (vv_operand vv)` by
    (Cases_on `vv_operand vv` >> simp[eval_operand_def,op_taint_def,op_prov_def] >>
     rename1 `vv_operand vv = Var x` >>
     `not_fresh_at sm x` by simp[] >> fs[op_taint_def]) >>
  `!id p sz. FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz) ==>
      lookup_var p t = lookup_var p s` by
    (fs[local_ptrs_reserved_def] >> metis_tac[]) >>
  `!id b sz. local_region cenv ee.scopes t id b sz <=>
              local_region cenv ee.scopes s id b sz` by
    (irule local_region_lookup_cong >> metis_tac[]) >>
  `EVERY (\op. eval_operand op t = eval_operand op s) (vv_refs vv)` by
    (qpat_assum `EVERY _ (vv_refs vv)` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[EVERY_MEM] >> strip_tac >> Cases >> simp[eval_operand_def] >>
     strip_tac >> rename1 `lookup_var x t = lookup_var x s` >>
     qpat_assum `!x. not_fresh_at sm x ==> lookup_var x t = lookup_var x s`
       (irule o Q.SPEC `x`) >>
     qpat_assum `!op. MEM op (vv_refs vv) ==> _` (qspec_then `Var x` mp_tac) >>
     simp[]) >>
  rpt conj_tac
  >- (irule vv_post_alloc_mono_frame >>
      qpat_assum `vv_post H ctx func cenv cx e es sa sm s0 ee raw vv s` (irule_at Any) >>
      simp[venomStateTheory.contract_storage_def,venomStateTheory.contract_transient_def] >>
      conj_tac >-
        (rpt strip_tac >>
         qpat_assum `!id p sz. FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz) ==> _`
           (drule_then SUBST1_TAC) >> asm_rewrite_tac[]) >>
      rpt strip_tac >> drule_all_then assume_tac compiler_ci_mono_not_fresh >> simp[])
  >- (irule vv_store_bound_frame_mem_src >> qexists_tac `s` >> simp[])
  >- (qpat_x_assum `ptr_vv_ok cx _ raw vv ee G tn s` mp_tac >>
      Cases_on `vv` >>
      fs[vv_operand_def,ptr_vv_ok_def,ptr_val_ok_def,ptr_mem_ok_def] >>
      rpt strip_tac >>
      metis_tac[])
  >- (disch_tac >> irule ptr_buf_ok_frame >>
      map_every qexists_tac [`G`,`s`] >> simp[] >> metis_tac[]) >>
  metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh]
QED

Theorem extend_unwrap_and_stage_rhs:
  expr_body_pre_mods mods cenv cx env e es /\
  eval_expr cx e (es with gas_obs := gs) = (INL raw,ee) /\
  read_result cx raw ee = (INL (ArrayV (DynArrayV vs)),ee) /\
  compile_expr cenv (expr_type e) e sa = (vv,sm) /\
  unwrap_value cenv vv sb = (op,sc) /\
  stage_extend_source cenv op src_ty elem sc = (scratch,sf) /\
  ci_mono sa sm /\ ci_mono sm sb /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM ee.scopes /\
  fn_has_code sb sc func /\ fn_has_code sc sf func /\ fn_inst_ids_distinct func /\
  MEM func ctx.ctx_functions /\
  (!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0) /\
  (!fn i u. frag_reachable ctx func s fn i u ==> dalloca_fmp_headroom i u) /\
  ~s.vs_halted /\ s.vs_current_bb = sb.cs_current_bb /\ s.vs_inst_idx = LENGTH sb.cs_current_insts /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sm x) /\
  post_value_type cenv e = ArrayT src_ty (Dynamic cap) /\
  lowered_value_type cenv e = ArrayT src_ty (Dynamic cap) /\
  evaluate_type (get_tenv cx) (ArrayT src_ty (Dynamic cap)) =
    SOME (ArrayTV stv (Dynamic cap)) /\
  evaluate_type (get_tenv cx) src_ty = SOME stv /\ evaluate_type (get_tenv cx) elem = SOME dtv /\
  type_memory_size (ArrayTV stv (Dynamic cap)) < 2 ** 64 /\ type_memory_size dtv < 2 ** 64 /\
  type_memory_bytes cenv src_ty = type_memory_size stv /\
  type_memory_bytes cenv elem = type_memory_size dtv /\
  val_wf (ArrayTV stv (Dynamic cap)) (ArrayV (DynArrayV vs)) /\
  (!i. i < LENGTH vs ==>
    typed_copy_origin_ptr_entry F cenv ctx elem src_ty dtv stv (EL i vs) /\
    val_wf dtv (EL i vs)) /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    vv_post H ctx func cenv cx e es sa sm s0 ee raw vv s /\
    ghost_inv_at (DF H) lo d cenv cx ee G tn s) /\
  vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) ee raw vv s /\
  alloca_history func s /\ s0.vs_alloca_next <= s.vs_alloca_next /\
  ptr_vv_ok cx (post_value_type cenv e) raw vv ee G tn s /\
  (vv_location vv = SOME LocMemory \/ vv_location vv = NONE ==>
    ptr_buf_ok cenv e (vv_operand vv) G s) /\
  (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
    !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
      eval_operand (vv_operand vv) s = SOME w ==>
      w2n w + type_memory_size rt <= lo /\
      (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
        val_in_memory rt (ArrayV (DynArrayV vs)) (w2n w) m)) /\
  ghost_kept_at lo cenv es sa Gi ti s0 G tn /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) ==>
  ?z Gu tu scratch_name t Gf tf.
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf) /\
      expr_post H ctx func cenv cx e es sa sc s0 ee (ArrayV (DynArrayV vs)) op z /\
      ghost_inv_at (DF H) lo d cenv cx ee Gu tu z) /\
    wb_frame cenv ee ee sb s z /\ ghost_kept_at lo cenv ee sb G tn s Gu tu /\
    ghost_kept_at lo cenv es sa Gi ti s0 Gu tu /\
    alloca_history func z /\ s.vs_alloca_next <= z.vs_alloca_next /\
    z.vs_labels = s.vs_labels /\
    scratch = Var scratch_name /\ lookup_var scratch_name t = SOME z.vs_fmp /\
    ctx_has_dalloca ctx /\ not_fresh_at sf scratch_name /\
    ptr_covers Gf tf scratch_name t (32 + LENGTH vs * type_memory_size dtv) /\
    ~t.vs_halted /\ t.vs_current_bb = sf.cs_current_bb /\
    t.vs_inst_idx = LENGTH sf.cs_current_insts /\
    w2n t.vs_fmp = w2n z.vs_fmp + venomLayout$ceil32 (32 + LENGTH vs * type_memory_size dtv) /\
    t.vs_initial_fmp = z.vs_initial_fmp /\ t.vs_alloca_next = z.vs_alloca_next /\
    allocas_below_fmp t /\ allocas_from lo t /\
    typed_copy_state_frame sc (w2n z.vs_fmp) (32 + LENGTH vs * type_memory_size dtv)
      (z with vs_fmp := t.vs_fmp) t /\
    tf.t_stor = tu.t_stor /\ tf.t_trans = tu.t_trans /\ tf.t_imm = tu.t_imm /\
    (!i. ~(w2n z.vs_fmp <= i /\ i < w2n t.vs_fmp) ==> (i IN tf.t_mem <=> i IN tu.t_mem)) /\
    (!p. not_fresh_at sc p ==>
      FLOOKUP Gf p = FLOOKUP Gu p /\ op_taint tf (Var p) = op_taint tu (Var p)) /\
    (!dst_cap m. mem_agree_outside tf.t_mem t.vs_memory m ==>
       val_in_memory (ArrayTV dtv (Dynamic dst_cap))
         (ArrayV (DynArrayV vs)) (w2n z.vs_fmp) m) /\
    (!off len. off + len <= lo ==>
      mem_bytes_at off len z.vs_memory = mem_bytes_at off len s.vs_memory) /\
    (!i. i < lo /\ i IN tu.t_mem ==> i IN tn.t_mem)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then assume_tac body_post_type_allocation_bound_mods >>
  drule body_post_value_read_typed_mods >>
  disch_then (qx_choose_then `rty` strip_assume_tac) >>
  `rty = ArrayTV stv (Dynamic cap)` by
    (qpat_assum `evaluate_type _ (post_value_type cenv e) = SOME rty` mp_tac >>
     qpat_assum `post_value_type cenv e = ArrayT _ _` (PURE_REWRITE_TAC o single) >>
     qpat_assum `evaluate_type _ (ArrayT src_ty (Dynamic cap)) = SOME _`
       (PURE_REWRITE_TAC o single) >> simp[]) >>
  qpat_x_assum `rty = _` SUBST_ALL_TAC >>
  `!v. read_result cx raw ee = (INL v,ee) ==> value_has_type (ArrayTV stv (Dynamic cap)) v` by
    (rpt strip_tac >>
     first_x_assum (qspecl_then [`gs`,`raw`,`ee`,`v`] mp_tac) >> asm_rewrite_tac[]) >>
  `~is_word_type (post_value_type cenv e)` by simp[is_word_type_def] >>
  `sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id /\
   sm.cs_next_var <= sb.cs_next_var /\ sm.cs_next_id <= sb.cs_next_id` by
    fs[ci_mono_def] >>
  mp_tac (Q.INST [`ty` |-> `expr_type e`,`tv` |-> `raw`,
    `rty` |-> `ArrayTV stv (Dynamic cap)`] unwrap_value_origin_ptr_lo_frame) >>
  impl_tac >-
    (asm_rewrite_tac[] >> rpt conj_tac
     >- (rpt strip_tac >> fs[vv_location_def,vv_operand_def])
     >- (rpt strip_tac >> fs[vv_location_def,vv_operand_def])
     >> strip_tac >> qexists_tac `ArrayV (DynArrayV vs)` >> simp[]) >>
  disch_then (qx_choosel_then [`v`,`z`,`Gu`,`tu`]
    (map_every assume_tac o CONJUNCTS)) >>
  `v = ArrayV (DynArrayV vs)` by fs[] >>
  qpat_x_assum `v = _` SUBST_ALL_TAC >>
  qabbrev_tac `h : (bool # bytes32 # type_value) list # num list =
    storage_trace_horizon ee.storage_trace` >>
  `valid_horizon cx st0 h ee.storage_trace` by fs[Abbr `h`,storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
    (drule_then (map_every assume_tac o CONJUNCTS)) >>
  `z.vs_labels = s.vs_labels` by
    (qpat_assum `gas_origin_ptr_path F _ (s,G,tn) [] (OK z,Gu,tu)`
       (ACCEPT_TAC o MATCH_MP gas_origin_ptr_path_preserves_labels)) >>
  `~z.vs_halted` by
    (drule_then (ACCEPT_TAC o MATCH_MP gas_path_ptr_ok_not_halted o CONJUNCT2)
       gas_origin_ptr_path_projections) >>
  `!fn i u. frag_reachable ctx func z fn i u ==> dalloca_fmp_headroom i u` by
    (qpat_assum `gas_origin_ptr_path F _ (s,G,tn) [] (OK z,Gu,tu)` (fn path =>
       qpat_assum `!bb. MEM bb func.fn_blocks ==> _` (fn no_phi =>
       qpat_assum `!fn i u. frag_reachable ctx func s fn i u ==> _` (fn safe =>
         ACCEPT_TAC (MATCH_MP gas_origin_ptr_path_dalloca_fmp_headroom
           (LIST_CONJ [path,no_phi,safe])))))) >>
  `!x. vv_operand vv = Var x ==> not_fresh_at sb x` by
    metis_tac[compiler_ci_mono_not_fresh] >>
  mp_tac (Q.INST [`s` |-> `z`,`G` |-> `Gu`,`tn` |-> `tu`,
    `D` |-> `DF (h : (bool # bytes32 # type_value) list # num list)`,
    `H` |-> `(h : (bool # bytes32 # type_value) list # num list)`]
    (INST_TYPE [alpha |-> ``:256``] extend_stage_unwrapped_rhs)) >>
  impl_tac >-
    (asm_rewrite_tac[] >>
     qpat_assum `~is_word_type (post_value_type cenv e) ==> !rt w. _`
       (drule_then mp_tac) >> simp[]) >>
  disch_then (qx_choosel_then [`scratch_name`,`t`,`Gf`,`tf`]
    (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`z`,`Gu`,`tu`,`scratch_name`,`t`,`Gf`,`tf`] >> asm_rewrite_tac[] >>
  rpt strip_tac
  >- (qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
        (drule_then (mp_tac o CONJUNCT1)) >>
      disch_then (mp_tac o MATCH_MP gas_origin_ptr_path_append) >>
      disch_then (qspecl_then [`z`,`Gu`,`tu`,`[]`,`OK t`,`Gf`,`tf`] mp_tac) >>
      asm_rewrite_tac[listTheory.APPEND]) >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
    (drule_then (strip_assume_tac o CONJUNCT2)) >> first_assum ACCEPT_TAC
QED
