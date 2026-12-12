Theory bodyFullExtendCodeCuts
Ancestors
  stmtLoweringMono bodyFullShared gasShadowCompileStmtHelpers gasShadowCompilePure
  gasShadowState gasShadow gasShadowCompileStmtCases gasShadowCompileStmtOps
  loweringPosts stmtLowering exprLowering
  exprLoweringProps fragExec compileEnv emitHelper codegenRel
  context venomInst venomState words

Triviality extend_stmt_env:
  stmt_env cenv lctx ret_ty (Extend target e) sa = (ce,sb) <=>
  ce = cenv /\ compile_stmt cenv lctx ret_ty (Extend target e) sa = ((),sb)
Proof
  Cases_on `compile_stmt cenv lctx ret_ty (Extend target e) sa` >>
  rename1 `compile_stmt _ _ _ _ _ = (u,sf)` >> Cases_on `u` >>
  simp[stmt_env_def, declare_stmt_local_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, EQ_SYM_EQ]
QED

Theorem extend_array_code_cuts:
  compile_extend_array cenv dst loc elem cap src_ty vv sa = ((),sb) /\
  fn_has_code sa sb func ==>
  ?src staged dst_len src_len sum_op fits src_data dst_data off dst_start
     after_unwrap after_stage after_dst_len after_src_len after_add after_lt
     after_assert after_src_data after_dst_data after_mul after_dst_start
     after_copy after_store.
    unwrap_value cenv vv sa = (src,after_unwrap) /\
    stage_extend_source cenv src src_ty elem after_unwrap = (staged,after_stage) /\
    compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc dst after_stage =
      (dst_len,after_dst_len) /\
    emit_op MLOAD [staged] after_dst_len = (src_len,after_src_len) /\
    emit_op ADD [dst_len;src_len] after_src_len = (sum_op,after_add) /\
    emit_op LT [sum_op;Lit (n2w (SUC cap))] after_add = (fits,after_lt) /\
    emit_void ASSERT [fits] after_lt = ((),after_assert) /\
    emit_op ADD [staged;Lit 32w] after_assert = (src_data,after_src_data) /\
    emit_op ADD [dst;Lit (n2w (word_scale loc))] after_src_data =
      (dst_data,after_dst_data) /\
    emit_op MUL [dst_len;Lit (n2w (elem_size_in_location cenv loc elem))] after_dst_data =
      (off,after_mul) /\
    emit_op ADD [dst_data;off] after_mul = (dst_start,after_dst_start) /\
    (case loc of
       LocStorage => compile_copy_elements_to_slots cenv src_data dst_start elem src_len F
     | LocTransient => compile_copy_elements_to_slots cenv src_data dst_start elem src_len T
     | LocMemory => do bytes <- emit_op MUL
                [src_len;Lit (n2w (elem_size_in_location cenv loc elem))];
              compile_copy_memory_dynamic dst_start src_data bytes od
     | LocCode => do words <- emit_op MUL
                [src_len;Lit (n2w (elem_size_in_location cenv loc elem DIV 32))];
              compile_word_copy_loop_base src_data dst_start words
                LocMemory LocCode cenv.ce_is_ctor cenv.ce_imm_alloca;
              comp_return () od
     | LocCalldata => emit_void INVALID []) after_dst_start = ((),after_copy) /\
    compile_ptr_store cenv.ce_is_ctor cenv.ce_imm_alloca loc dst sum_op after_copy =
      ((),after_store) /\
    emit_void SETFMP [staged] after_store = ((),sb) /\
    fn_has_code sa after_unwrap func /\ fn_has_code after_unwrap after_stage func /\
    fn_has_code after_stage after_dst_len func /\ fn_has_code after_dst_len after_src_len func /\
    fn_has_code after_src_len after_add func /\ fn_has_code after_add after_lt func /\
    fn_has_code after_lt after_assert func /\ fn_has_code after_assert after_src_data func /\
    fn_has_code after_src_data after_dst_data func /\ fn_has_code after_dst_data after_mul func /\
    fn_has_code after_mul after_dst_start func /\
    fn_has_code after_dst_start after_copy func /\ fn_has_code after_copy after_store func /\
    fn_has_code after_store sb func
Proof
  simp[compile_extend_array_def, LET_THM, comp_bind_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >>
  rename1 `unwrap_value cenv vv sa = (src,after_unwrap)` >>
  rename1 `stage_extend_source cenv src src_ty elem after_unwrap = (staged,after_stage)` >>
  rename1 `compile_ptr_load _ _ loc dst after_stage = (dst_len,after_dst_len)` >>
  rename1 `emit_op MLOAD [staged] after_dst_len = (src_len,after_src_len)` >>
  rename1 `emit_op ADD [dst_len;src_len] after_src_len = (sum_op,after_add)` >>
  rename1 `emit_op LT [sum_op;_] after_add = (fits,after_lt)` >>
  rename1 `emit_void ASSERT [fits] after_lt = ((),after_assert)` >>
  rename1 `emit_op ADD [staged;Lit 32w] after_assert = (src_data,after_src_data)` >>
  rename1 `emit_op ADD [dst;_] after_src_data = (dst_data,after_dst_data)` >>
  rename1 `emit_op MUL [dst_len;_] after_dst_data = (off,after_mul)` >>
  rename1 `emit_op ADD [dst_data;off] after_mul = (dst_start,after_dst_start)` >>
  rename1 `compile_ptr_store _ _ loc dst sum_op after_copy = ((),after_store)` >>
  `ci_mono sa after_unwrap` by metis_tac[ci_mono_unwrap_value, pairTheory.SND] >>
  `ci_mono after_unwrap after_stage` by metis_tac[ci_mono_stage_extend_source, pairTheory.SND] >>
  `ci_mono after_stage after_dst_len` by metis_tac[ci_mono_compile_ptr_load, pairTheory.SND] >>
  `ci_mono after_dst_len after_src_len /\ ci_mono after_src_len after_add /\
   ci_mono after_add after_lt /\ ci_mono after_assert after_src_data /\
   ci_mono after_src_data after_dst_data /\ ci_mono after_dst_data after_mul /\
   ci_mono after_mul after_dst_start` by
    (rpt conj_tac >> metis_tac[ci_mono_emit_op, pairTheory.SND]) >>
  `ci_mono after_lt after_assert /\ ci_mono after_store sb` by
    (rpt conj_tac >> metis_tac[ci_mono_emit_void, pairTheory.SND]) >>
  `ci_mono after_copy after_store` by metis_tac[ci_mono_compile_ptr_store, pairTheory.SND] >>
  `ci_mono after_dst_start after_copy` by
    (Cases_on `loc` >> fs[] >>
     rpt (qpat_x_assum `comp_bind _ _ _ = _` mp_tac >>
          simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
          rpt (pairarg_tac >> fs[]) >> strip_tac) >>
     metis_tac[cj 3 ci_mono_compile_store_slots, ci_mono_emit_op,
       ci_mono_emit_void, ci_mono_compile_copy_memory_dynamic, ci_mono_word_copy,
       ci_mono_trans, pairTheory.SND]) >>
  fs[ci_mono_def] >>
  (let
     val cuts = [(`sa`,`after_unwrap`),(`after_unwrap`,`after_stage`),
       (`after_stage`,`after_dst_len`),(`after_dst_len`,`after_src_len`),
       (`after_src_len`,`after_add`),(`after_add`,`after_lt`),(`after_lt`,`after_assert`),
       (`after_assert`,`after_src_data`),(`after_src_data`,`after_dst_data`),
       (`after_dst_data`,`after_mul`),(`after_mul`,`after_dst_start`),
       (`after_dst_start`,`after_copy`),(`after_copy`,`after_store`)]
     fun tail (a,b) =
       qspecl_then [a,b,`sb`] mp_tac cs_extends_trans >> asm_rewrite_tac[] >> strip_tac
     fun split (a,b) =
       qspecl_then [a,b,`sb`,`func`] mp_tac fn_has_code_split >>
       asm_rewrite_tac[] >> strip_tac
   in
     map_every tail (rev cuts) >> map_every split cuts
   end) >>
  asm_rewrite_tac[]
QED

Theorem extend_paired_code_recheck_cuts:
  stmt_env cenv lctx ret_ty (Extend target e) sa = (ce,sb) /\
  stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Extend target e))
    shadow_sa = (gas_shadow_env T ce,shadow_sb) /\
  gas_shadow_state sa shadow_sa /\
  fn_has_code sa sb func /\ fn_has_code shadow_sa shadow_sb shadow_func ==>
  ce = cenv /\
  ?r ancestors sp shadow_sp.
    compile_target_reference compile_expr cenv target sa = ((r,ancestors),sp) /\
    compile_target_reference compile_expr (gas_shadow_env T cenv)
      (gas_shadow_target target) shadow_sa = ((r,ancestors),shadow_sp) /\
    compile_get_target_ptr compile_expr cenv target sa = (r,sp) /\
    compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
      (gas_shadow_target target) shadow_sa = (r,shadow_sp) /\
    gas_shadow_state sp shadow_sp /\
    ci_mono sa sp /\ ci_mono shadow_sa shadow_sp /\
    ci_mono sp sb /\ ci_mono shadow_sp shadow_sb /\
    fn_has_code sa sp func /\ fn_has_code shadow_sa shadow_sp shadow_func /\
    fn_has_code sp sb func /\ fn_has_code shadow_sp shadow_sb shadow_func /\
    (!dst loc elem cap src_ty src_bound.
      r = (dst,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap)))) /\
      lowered_value_type cenv e = ArrayT src_ty src_bound ==>
      ?vv sm shadow_sm sr shadow_sr.
        compile_expr cenv (expr_type e) e sp = (vv,sm) /\
        compile_expr (gas_shadow_env T cenv) (expr_type e) (gas_shadow_expr e)
          shadow_sp = (vv,shadow_sm) /\
        gas_shadow_state sm shadow_sm /\
        (if target_argument_overlap cenv.ce_modules target e then
           compile_recheck_target cenv ancestors else comp_return ()) sm = ((),sr) /\
        compile_extend_array cenv dst loc elem cap src_ty vv sr = ((),sb) /\
        (if target_argument_overlap cenv.ce_modules target e then
           compile_recheck_target (gas_shadow_env T cenv) ancestors else comp_return ()) shadow_sm =
          ((),shadow_sr) /\
        gas_shadow_state sr shadow_sr /\
        ci_mono sp sm /\ ci_mono sm sr /\ ci_mono sr sb /\
        fn_has_code sp sm func /\ fn_has_code shadow_sp shadow_sm shadow_func /\
        fn_has_code sm sr func /\ fn_has_code sr sb func /\
        fn_has_code shadow_sm shadow_sr shadow_func)
Proof
  simp[gas_shadow_stmt_def, extend_stmt_env] >> strip_tac >>
  qpat_x_assum `compile_stmt cenv _ _ (Extend target e) sa = _`
    (mp_then Any (qx_choosel_then [`r`,`ancestors`,`sp`] strip_assume_tac) compile_extend_cuts) >>
  qpat_x_assum `compile_stmt _ _ _ _ shadow_sa = _`
    (mp_then Any (qx_choosel_then [`shadow_r`,`shadow_ancestors`,`shadow_sp`] strip_assume_tac)
      compile_extend_cuts) >>
  `(shadow_r,shadow_ancestors) = (r,ancestors) /\ gas_shadow_state sp shadow_sp` by
    (irule gas_shadow_step >>
     qpat_assum `compile_target_reference _ cenv _ sa = _` (irule_at Any) >>
     qpat_assum `compile_target_reference _ _ _ shadow_sa = _` (irule_at Any) >>
     simp[gas_shadow_stmt_target_reference]) >>
  fs[] >>
  `fn_has_code sa sp func /\ fn_has_code sp sb func` by
    (irule fn_has_code_split >> fs[ci_mono_def]) >>
  `fn_has_code shadow_sa shadow_sp shadow_func /\ fn_has_code shadow_sp shadow_sb shadow_func` by
    (irule fn_has_code_split >> fs[ci_mono_def]) >>
  simp[compile_get_target_ptr_def, comp_bind_def, comp_return_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!dst loc elem cap src_ty src_bound.
    _ ==> ?vv sm sr. compile_expr cenv _ _ sp = _ /\ _`
    (qspecl_then [`dst`,`loc`,`elem`,`cap`,`src_ty`,`src_bound`] mp_tac) >>
  simp[] >> disch_then (qx_choosel_then [`vv`,`sm`,`sr`] strip_assume_tac) >>
  qpat_x_assum `!dst loc elem cap src_ty src_bound.
    _ ==> ?vv sm sr. compile_expr _ _ (gas_shadow_expr e) shadow_sp = _ /\ _`
    (qspecl_then [`dst`,`loc`,`elem`,`cap`,`src_ty`,`src_bound`] mp_tac) >>
  simp[] >> disch_then (qx_choosel_then [`shadow_vv`,`shadow_sm`,`shadow_sr`] strip_assume_tac) >>
  `shadow_vv = vv /\ gas_shadow_state sm shadow_sm` by
    (irule gas_shadow_step >>
     qpat_assum `compile_expr cenv _ _ sp = _` (irule_at Any) >>
     qpat_assum `compile_expr _ _ _ shadow_sp = _` (irule_at Any) >>
     simp[gas_shadow_stmt_compile_expr_env]) >>
  qpat_x_assum `shadow_vv = vv` SUBST_ALL_TAC >>
  `(if target_argument_overlap cenv.ce_modules target e then
        compile_recheck_target (gas_shadow_env T cenv) ancestors else comp_return ()) shadow_sm =
       ((),shadow_sr)` by
    (qpat_assum `(if target_argument_overlap _ (gas_shadow_target target) _ then _ else _) _ = _`
       (ACCEPT_TAC o PURE_REWRITE_RULE [gas_shadow_target_argument_overlap])) >>
  `gas_shadow_state sr shadow_sr` by
    (Cases_on `target_argument_overlap cenv.ce_modules target e`
     >- (fs[] >>
         mp_tac (Q.INST [`sd` |-> `T`] (Q.SPEC `ancestors` gas_shadow_compiles_recheck_target)) >>
         PURE_REWRITE_TAC[gas_shadow_compiles_def] >>
         disch_then (qspecl_then [`sm`,`shadow_sm`] mp_tac) >> asm_rewrite_tac[])
     >> fs[comp_return_def] >> metis_tac[]) >>
  qexistsl_tac [`shadow_sm`,`shadow_sr`] >> simp[] >>
  metis_tac[fn_has_code_split, cs_extends_trans, ci_mono_def]
QED

Theorem extend_paired_code_cuts:
  stmt_env cenv lctx ret_ty (Extend target e) sa = (ce,sb) /\
  stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Extend target e))
    shadow_sa = (gas_shadow_env T ce,shadow_sb) /\
  gas_shadow_state sa shadow_sa /\
  fn_has_code sa sb func /\ fn_has_code shadow_sa shadow_sb shadow_func ==>
  ce = cenv /\
  ?r ancestors sp shadow_sp.
    compile_target_reference compile_expr cenv target sa = ((r,ancestors),sp) /\
    compile_target_reference compile_expr (gas_shadow_env T cenv)
      (gas_shadow_target target) shadow_sa = ((r,ancestors),shadow_sp) /\
    compile_get_target_ptr compile_expr cenv target sa = (r,sp) /\
    compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
      (gas_shadow_target target) shadow_sa = (r,shadow_sp) /\
    gas_shadow_state sp shadow_sp /\
    ci_mono sa sp /\ ci_mono shadow_sa shadow_sp /\
    ci_mono sp sb /\ ci_mono shadow_sp shadow_sb /\
    fn_has_code sa sp func /\ fn_has_code shadow_sa shadow_sp shadow_func /\
    fn_has_code sp sb func /\ fn_has_code shadow_sp shadow_sb shadow_func /\
    (!dst loc elem cap src_ty src_bound.
      r = (dst,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap)))) /\
      lowered_value_type cenv e = ArrayT src_ty src_bound ==>
      ?vv sm shadow_sm sr.
        compile_expr cenv (expr_type e) e sp = (vv,sm) /\
        compile_expr (gas_shadow_env T cenv) (expr_type e) (gas_shadow_expr e)
          shadow_sp = (vv,shadow_sm) /\
        gas_shadow_state sm shadow_sm /\
        (if target_argument_overlap cenv.ce_modules target e then
           compile_recheck_target cenv ancestors else comp_return ()) sm = ((),sr) /\
        compile_extend_array cenv dst loc elem cap src_ty vv sr = ((),sb) /\
        ci_mono sp sm /\ ci_mono sm sr /\ ci_mono sr sb /\
        fn_has_code sp sm func /\ fn_has_code shadow_sp shadow_sm shadow_func /\
        fn_has_code sm sr func /\ fn_has_code sr sb func)
Proof
  strip_tac >> drule_all_then strip_assume_tac extend_paired_code_recheck_cuts >>
  simp[] >> rpt strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >> metis_tac[]
QED

Theorem extend_memory_copy_code_cuts:
  (do bytes <- emit_op MUL [src_len;Lit (n2w stride)];
      compile_copy_memory_dynamic dst_start src_data bytes od) sa = ((),sb) /\
  fn_has_code sa sb func ==>
  ?bytes sm.
    emit_op MUL [src_len;Lit (n2w stride)] sa = (bytes,sm) /\
    compile_copy_memory_dynamic dst_start src_data bytes sm = ((),sb) /\
    fn_has_code sa sm func /\ fn_has_code sm sb func
Proof
  simp[comp_bind_def] >> pairarg_tac >> fs[] >> strip_tac >>
  irule fn_has_code_split >> simp[] >>
  metis_tac[ci_mono_def, ci_mono_emit_op, ci_mono_compile_copy_memory_dynamic, pairTheory.SND]
QED

Theorem extend_stage_widened_cuts:
  src_ty <> elem /\ stage_extend_source cenv src src_ty elem sa = (scratch,sf) /\
  fn_has_code sa sf func ==>
  ?len payload allocation_bytes loop_count src_data dst_data loop src_off dst_off src_elem dst_elem
    after_load after_mul before_alloc after_alloc after_read after_store
    after_src_base before_loop loop_body after_src_off after_dst_off
    after_src_elem before_copy after_copy.
    emit_op MLOAD [src] sa = (len,after_load) /\
    emit_op MUL [len;Lit (n2w (type_memory_bytes cenv elem))] after_load =
      (payload,after_mul) /\
    emit_op ADD [Lit 32w;payload] after_mul = (allocation_bytes,before_alloc) /\
    compile_alloc_dynamic allocation_bytes before_alloc = (scratch,after_alloc) /\
    emit_op MLOAD [src] after_alloc = (loop_count,after_read) /\
    emit_void MSTORE [scratch;loop_count] after_read = ((),after_store) /\
    emit_op ADD [src;Lit 32w] after_store = (src_data,after_src_base) /\
    emit_op ADD [scratch;Lit 32w] after_src_base = (dst_data,before_loop) /\
    begin_slot_loop "typed_elem_copy" loop_count before_loop = (loop,loop_body) /\
    emit_op MUL [Var (FST loop);Lit (n2w (type_memory_bytes cenv src_ty))]
      loop_body = (src_off,after_src_off) /\
    emit_op MUL [Var (FST loop);Lit (n2w (type_memory_bytes cenv elem))]
      after_src_off = (dst_off,after_dst_off) /\
    emit_op ADD [src_data;src_off] after_dst_off = (src_elem,after_src_elem) /\
    emit_op ADD [dst_data;dst_off] after_src_elem = (dst_elem,before_copy) /\
    compile_store_memory_typed cenv dst_elem elem src_elem src_ty before_copy =
      ((),after_copy) /\
    end_slot_loop loop after_copy = ((),sf) /\
    fn_has_code sa after_load func /\
    fn_has_code after_load before_alloc func /\
    fn_has_code before_alloc after_alloc func /\
    fn_has_code after_alloc after_read func /\
    fn_has_code after_read before_loop func /\
    fn_has_code before_loop sf func /\
    ci_mono sa after_load /\ ci_mono after_load after_mul /\
    ci_mono after_mul before_alloc /\ ci_mono before_alloc after_alloc /\
    ci_mono after_alloc after_read /\ ci_mono after_read after_store /\
    ci_mono after_store after_src_base /\ ci_mono after_src_base before_loop
Proof
  strip_tac >>
  qpat_x_assum `stage_extend_source _ _ _ _ _ = _` mp_tac >>
  simp[stage_extend_source_def, LET_THM, comp_bind_def,
       comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  rename1 `fn_has_code sa sf func` >>
  rename1 `emit_op MLOAD [src] sa = (len,after_load)` >>
  rename1 `emit_op MUL [len;_] after_load = (payload,after_mul)` >>
  rename1 `emit_op ADD [Lit 32w;payload] after_mul = (allocation_bytes,before_alloc)` >>
  rename1 `compile_alloc_dynamic allocation_bytes before_alloc = (scratch,after_alloc)` >>
  rename1 `emit_op MLOAD [src] after_alloc = (loop_count,after_read)` >>
  rename1 `emit_void MSTORE [scratch;loop_count] after_read = ((),after_store)` >>
  rename1 `emit_op ADD [src;Lit 32w] after_store = (_,after_src_base)` >>
  rename1 `emit_op ADD [scratch;Lit 32w] after_src_base = (_,before_loop)` >>
  rename1 `begin_slot_loop "typed_elem_copy" loop_count before_loop = (slot_loop,loop_body)` >>
  rename1 `emit_op MUL _ loop_body = (src_off,after_src_off)` >>
  rename1 `emit_op MUL _ after_src_off = (dst_off,after_dst_off)` >>
  rename1 `emit_op ADD [src_data;src_off] after_dst_off = (src_elem,after_src_elem)` >>
  rename1 `emit_op ADD [dst_data;dst_off] after_src_elem = (dst_elem,before_copy)` >>
  rename1 `compile_store_memory_typed _ _ _ _ _ before_copy = ((),after_copy)` >>
  `ci_mono sa after_load /\ ci_mono after_load after_mul /\
   ci_mono after_mul before_alloc /\ ci_mono after_alloc after_read /\
   ci_mono after_store after_src_base /\ ci_mono after_src_base before_loop /\
   ci_mono loop_body after_src_off /\ ci_mono after_src_off after_dst_off /\
   ci_mono after_dst_off after_src_elem /\ ci_mono after_src_elem before_copy` by
    (rpt conj_tac >> metis_tac[ci_mono_emit_op, pairTheory.SND]) >>
  `ci_mono before_alloc after_alloc /\ ci_mono after_read after_store` by
    (rpt conj_tac >> metis_tac[ci_mono_emit_op, ci_mono_emit_void,
      compile_alloc_dynamic_def, pairTheory.SND]) >>
  `ci_mono before_loop loop_body /\ ci_mono after_copy sf` by
    (rpt conj_tac >> metis_tac[ci_mono_slot_loops, pairTheory.SND]) >>
  `ci_mono before_copy after_copy` by
    metis_tac[cj 1 ci_mono_typed_memory_family, pairTheory.SND] >>
  fs[ci_mono_def] >>
  `cs_extends after_load before_alloc` by
    (irule cs_extends_trans >> qexists_tac `after_mul` >> asm_rewrite_tac[]) >>
  (let
     val cuts = [(`sa`,`after_load`),(`after_load`,`before_alloc`),
       (`before_alloc`,`after_alloc`),(`after_alloc`,`after_read`),
       (`after_read`,`after_store`),(`after_store`,`after_src_base`),
       (`after_src_base`,`before_loop`),(`before_loop`,`loop_body`),
       (`loop_body`,`after_src_off`),(`after_src_off`,`after_dst_off`),
       (`after_dst_off`,`after_src_elem`),(`after_src_elem`,`before_copy`),
       (`before_copy`,`after_copy`)]
     fun tail (a,b) =
       qspecl_then [a,b,`sf`] mp_tac cs_extends_trans >> asm_rewrite_tac[] >> strip_tac
     fun split (a,b) =
       qspecl_then [a,b,`sf`,`func`] mp_tac fn_has_code_split >>
       asm_rewrite_tac[] >> strip_tac
   in
     map_every tail (rev cuts) >> map_every split (List.take (cuts,7))
   end) >>
  `fn_has_code after_read before_loop func` by
    (qspecl_then [`after_read`,`before_loop`,`sf`,`func`] mp_tac fn_has_code_split >>
     simp[] >>
     `cs_extends after_read before_loop` by metis_tac[cs_extends_trans] >>
     simp[]) >>
  rpt (goal_assum (drule_at Any)) >> asm_rewrite_tac[]
QED
