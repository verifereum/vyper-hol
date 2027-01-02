(* Store the value of an omitted keyword in its entry allocation. *)
Theory groupedKeywordOmitted
Ancestors
  memoryValueTyping[qualified]
  valueInfMemory[qualified]
  groupedKeywordStore groupedKeywordOwners runtimeDefaultExpression exprSimFullBundleProps
  exprOperandVar exprLoweringProps emitHelperProps typedMemoryCopy
  loweringPosts bodyPtrDefs loweringStateRelDefs typedCopyOriginPtrBase
  bodyPtrMakeArrayCopyStateFrame bodyFullEmptyFrame bodySimFull robustCopyTransportPtr
  gasOutcomeFullCompose bodyFullPathHistory vyperStorageFootprint vyperTypeExprResult vyperTypeExprSoundness
  bodyGhostSiteFragment[qualified,ignore_grammar] externalEntryShape[qualified,ignore_grammar]
  ctorCallFreeRules[qualified] ctorCallFreeValues[qualified] rich_list[qualified]
  exprSimSource valueEncodingTyping valueEncodingProps vyperContext vyperAST vyperTypeContract
  vyperTypeInvariants loweringShapeDefs ptrDiscipline
  venomState venomMemDefs compileEnv context vyperValue finite_map list arithmetic
  vyperTypeArgFits vyperTypeSystem valueCopyBytes exprSimMemDefs eventTopicValueProps
  exprSimLayoutTransport bodyDeclMemoryCore runtimeDefaultCompile
  typedCopyOriginPtr exprPtrUnwrapFacts exprSimAggregateChildren
  internalReturnMemoryMem bodyInvCodeProps exprSimHypsDefs bodySim[qualified]

Triviality empty_locals_value_disjoint:
  expr_val_at (ce with ce_vars := FEMPTY) cx sty sa mid ee v src t /\
  evaluate_type (get_tenv cx) sty = SOME av /\ ~is_word_type sty /\
  eval_operand src t = SOME a /\ 0 < val_footprint av v /\
  allocas_non_overlapping t /\ oid < sa.cs_next_id /\
  FLOOKUP t.vs_allocas oid = SOME (w2n b,n) ==>
  w2n a + val_footprint av v <= w2n b \/ w2n b + n <= w2n a
Proof
  strip_tac >>
  qpat_x_assum `expr_val_at _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[expr_val_at_def, local_region_def, FLOOKUP_EMPTY] >>
  strip_tac >> gvs[] >>
  `aid <> oid` by decide_tac >>
  fs[allocas_non_overlapping_def] >>
  first_x_assum drule_all >> decide_tac
QED

Theorem grouped_default_result_type[local]:
  type_widens_to (get_tenv cx) actual ty /\
  (is_word_type ty \/ is_bytestring_type ty \/ same_memory_layout ce actual ty) /\
  (!t etv. evaluate_type (get_tenv cx) t = SOME etv ==>
     type_memory_bytes ce t = type_memory_size etv) /\
  evaluate_type (get_tenv cx) actual = SOME av /\
  evaluate_type (get_tenv cx) ty = SOME tv /\ value_has_type av v /\
  expr_val_rel cx actual v src t /\ ptr_val_ok cx actual v src G tn t /\
  expr_store_bound cx actual v src t ==>
  value_has_type tv v /\ expr_val_rel cx ty v src t /\
  ptr_val_ok cx ty v src G tn t /\ expr_store_bound cx ty v src t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `actual = ty` >- gvs[] >>
  `~is_word_type ty` by metis_tac[typed_copy_word_widening] >>
  gvs[type_widens_to_def] >>
  `~is_word_type actual` by metis_tac[compatible_word_type] >>
  `value_has_type tv v` by
    (match_mp_tac (Q.INST [`tenv` |-> `get_tenv cx`]
        (Q.SPECL [`actual`,`ty`,`av`,`tv`,`v`]
          (cj 1 arg_type_fits_value_has_type))) >> simp[]) >>
  `val_footprint av v = val_footprint tv v /\
   val_store_size av v = val_store_size tv v /\
   (!b mem. val_in_memory av v b mem ==> val_in_memory tv v b mem)` by
    (Cases_on `is_bytestring_type ty`
     >- (`is_bytestring_type actual` by metis_tac[arg_type_fits_bytestring_source] >>
         metis_tac[bytestring_val_footprint_eq, bytestring_val_store_size_eq,
                   bytestring_val_in_memory_transfer]) >>
     `~is_bytestring_type actual` by metis_tac[arg_type_fits_bytestring_target] >>
     fs[same_memory_layout_def] >>
     `type_memory_size av = type_memory_size tv` by metis_tac[evaluated_layout_size] >>
     `val_footprint av v = val_footprint tv v` by metis_tac[compatible_footprint] >>
     `val_store_size av v = val_store_size tv v` by
       metis_tac[val_store_size_non_bytestring] >>
     simp[] >> metis_tac[compatible_layout_memory]) >>
  `expr_val_rel cx ty v src t` by
    (qpat_x_assum `expr_val_rel _ _ _ _ _` mp_tac >>
     simp[expr_val_rel_def] >> metis_tac[]) >>
  `ptr_val_ok cx ty v src G tn t` by
    (qpat_x_assum `ptr_val_ok _ _ _ _ _ _ _` mp_tac >>
     simp[ptr_val_ok_def, ptr_mem_ok_def] >> metis_tac[]) >>
  `expr_store_bound cx ty v src t` by
    (qpat_x_assum `expr_store_bound _ _ _ _ _` mp_tac >>
     simp[expr_store_bound_def]) >>
  simp[]
QED

Theorem grouped_keyword_omitted_store:
  runtime_constant_expr mods e /\ type_widens_to (get_tenv cx) (expr_type e) ty /\
  lower_value compile_expr (ce with ce_vars := FEMPTY) ty e sa = (src,mid) /\
  (if is_word_type ty then emit_void MSTORE [Var dst;src]
   else if is_bytestring_type ty then compile_store_bytestring src (Var dst)
   else if same_memory_layout ce (lowered_value_type ce e) ty then
     emit_void MCOPY [Var dst;src;Lit (n2w (type_memory_bytes ce ty))]
   else compile_store_memory_typed ce (Var dst) ty src (lowered_value_type ce e))
    mid = ((),last) /\
  acyclic_struct_metadata ce.ce_struct_fields /\
  sfields_tenv_consistent ce.ce_struct_fields (get_tenv cx) /\
  (!name fields. FLOOKUP ce.ce_struct_fields name = SOME fields ==>
     ALL_DISTINCT (MAP FST fields) /\
     EVERY (\(fname,fty,sz). !etv. evaluate_type (get_tenv cx) fty = SOME etv ==>
       sz = type_memory_size etv) fields) /\
  (!t etv. evaluate_type (get_tenv cx) t = SOME etv ==>
     type_memory_bytes ce t = type_memory_size etv) /\
  evaluate_type (get_tenv cx) ty = SOME tv /\ env.type_defs = get_tenv cx /\
  type_memory_bytes ce ty = type_memory_size tv /\
  type_memory_size tv + 64 < dimword (:256) /\
  contract_inv contract_mods exps ctx (ce with ce_vars := FEMPTY) cx /\ MEM fn ctx.ctx_functions /\
  fn_has_code mid last fn /\ fn_inst_ids_distinct fn /\
  local_ptrs_reserved (ce with ce_vars := FEMPTY) sa /\
  not_fresh_at sa dst /\ lookup_var dst s = SOME b /\
  oid < sa.cs_next_id /\ FLOOKUP s.vs_allocas oid = SOME (w2n b,type_memory_size tv) /\
  ptr_covers G tn dst s (type_memory_size tv) /\
  expr_sim_full_post (DF,0,NONE,ctx,fn) (ce with ce_vars := FEMPTY) cx e
    (es,sa,mid,s,src,G,tn) H (INL v) ee G1 tn1 t /\
  expr_result_typed env e (Value v) /\ ~t.vs_halted ==>
  ?u G2 tn2.
    (!D. gas_origin_ptr_path F (D,0,explicit,ctx,fn,PG)
      (t,G1,tn1) [] (OK u,G2,tn2)) /\
    ghost_sites_placed ctx G2 u /\
    (!mem. mem_agree_outside tn2.t_mem u.vs_memory mem ==>
      val_in_memory tv v (w2n b) mem) /\
    value_has_type tv v /\ val_wf tv v /\
    ptr_covers G2 tn2 dst u (type_memory_size tv) /\
    typed_copy_state_frame mid (w2n b) (type_memory_size tv) t u /\
    (!x. not_fresh_at mid x ==> FLOOKUP G2 x = FLOOKUP G1 x /\
      op_taint tn2 (Var x) = op_taint tn1 (Var x)) /\
    (!i. i < w2n b \/ w2n b+type_memory_size tv <= i ==>
       (i IN tn2.t_mem <=> i IN tn1.t_mem)) /\
    tn2.t_stor = tn1.t_stor /\ tn2.t_trans = tn1.t_trans /\ tn2.t_imm = tn1.t_imm /\
    u.vs_current_bb = last.cs_current_bb /\
    u.vs_inst_idx = LENGTH last.cs_current_insts /\ ~u.vs_halted
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `post_value_type (ce with ce_vars := FEMPTY) e = expr_type e` by
    (irule post_value_type_not_int_call >>
     rpt strip_tac >> gvs[runtime_constant_expr_def]) >>
  qpat_assum `expr_sim_full_post _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [expr_sim_full_post_def]) >>
  qpat_assum `expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [expr_post_def]) >>
  `?av. evaluate_type (get_tenv cx) (expr_type e) = SOME av /\ value_has_type av v` by
    (qpat_assum `expr_result_typed env e (Value v)` mp_tac >>
     qpat_assum `env.type_defs = get_tenv cx` (fn env_eq =>
       pure_rewrite_tac [expr_result_typed_def, expr_runtime_typed_def,
         value_result_typed_def, env_eq]) >>
     simp[]) >>
  qpat_x_assum `post_value_type (ce with ce_vars := FEMPTY) e = expr_type e`
    (fn ty_eq => RULE_ASSUM_TAC (PURE_REWRITE_RULE [ty_eq])) >>
  `value_has_type tv v` by
    metis_tac[type_widens_to_value_has_type, optionTheory.SOME_11] >>
  `val_wf tv v` by
    (Cases_on `is_word_type ty` >- drule_all_then ACCEPT_TAC word_type_value_wf >>
     `~is_word_type (expr_type e)` by metis_tac[type_widens_to_def, compatible_word_type] >>
     `?w:bytes32. val_in_memory av v (w2n w) t.vs_memory` by
       (qpat_assum `expr_val_rel _ _ _ _ _` (qx_choose_then `addr` strip_assume_tac o
          REWRITE_RULE [expr_val_rel_def]) >>
        qexists_tac `addr` >> first_x_assum drule >> simp[]) >>
     drule_all memoryValueTypingTheory.widened_memory_value_wf >> simp[]) >>
  `ci_mono sa mid` by
    metis_tac[ci_mono_lower_value_compile_expr, pairTheory.SND] >>
  `not_fresh_at mid dst` by
    (irule not_fresh_at_mono >> qexists_tac `sa` >> fs[ci_mono_def]) >>
  `!x. src = Var x ==> not_fresh_at mid x` by
    (gen_tac >> strip_tac >>
     `!vv sm. compile_expr (ce with ce_vars := FEMPTY) ty e sa = (vv,sm) ==>
       !x. vv_operand vv = Var x ==> not_fresh_at sm x` by
       (rpt gen_tac >> strip_tac >>
        mp_tac (Q.SPECL [`ce with ce_vars := FEMPTY`,`ty`,`e`,`sa`,`vv`,`sm`]
          (cj 1 compiler_compile_var)) >> asm_rewrite_tac[]) >>
     qpat_assum `lower_value compile_expr _ ty e sa = (src,mid)`
       (mp_then Any (qspec_then `x` mp_tac) compiler_lower_value_var) >>
     asm_rewrite_tac[]) >>
  `FLOOKUP t.vs_allocas oid = SOME (w2n b,type_memory_size tv) /\
    lookup_var dst t = SOME b` by
    (conj_tac
     >- (qpat_assum `!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==> _`
           (qspecl_then [`oid`,`(w2n b,type_memory_size tv)`] mp_tac) >> simp[]) >>
     qpat_assum `!x w. not_fresh_at sa x /\ _ ==> _`
       (qspecl_then [`dst`,`b`] mp_tac) >> simp[]) >>
  `ptr_covers G1 tn1 dst t (type_memory_size tv)` by
    (qpat_assum `ghost_kept_at _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [ghost_kept_at_def]) >>
     qpat_assum `!p. not_fresh_at sa p ==> _`
       (qspec_then `dst` (drule_then strip_assume_tac)) >>
     pure_rewrite_tac[ptr_covers_def] >>
     MAP_EVERY (fn pat => qpat_assum pat (pure_rewrite_tac o single))
       [`FLOOKUP G1 dst = FLOOKUP G dst`,`op_taint tn1 (Var dst) = op_taint tn (Var dst)`,
        `lookup_var dst t = SOME b`] >>
     qpat_assum `ptr_covers G tn dst s _` mp_tac >>
     pure_rewrite_tac[ptr_covers_def] >>
     qpat_assum `lookup_var dst s = SOME b` (pure_rewrite_tac o single) >>
     simp_tac bool_ss []) >>
  `w2n b + type_memory_size tv <= t.vs_alloca_next` by
    (qpat_assum `stmt_state_rel H ctx fn _ cx ee t`
       (strip_assume_tac o REWRITE_RULE [stmt_state_rel_def, alloca_inv_def,
         alloca_next_valid_def]) >>
     qpat_assum `!id a n. FLOOKUP t.vs_allocas id = SOME (a,n) ==> _`
       (qspecl_then [`oid`,`w2n b`,`type_memory_size tv`] mp_tac) >> simp[]) >>
  drule expr_sim_full_endpoint_fields >> strip_tac >>
  `allocas_from 0 t` by simp[allocas_from_def] >>
  `?u G2 tn2.
    (!D. gas_origin_ptr_path F (D,0,explicit,ctx,fn,PG)
      (t,G1,tn1) [] (OK u,G2,tn2)) /\
    (!mem. mem_agree_outside tn2.t_mem u.vs_memory mem ==>
      val_in_memory tv v (w2n b) mem) /\
    typed_copy_state_frame mid (w2n b) (type_memory_size tv) t u /\
    (!x. not_fresh_at mid x ==> FLOOKUP G2 x = FLOOKUP G1 x /\
      op_taint tn2 (Var x) = op_taint tn1 (Var x)) /\
    (!i. i < w2n b \/ w2n b+type_memory_size tv <= i ==>
       (i IN tn2.t_mem <=> i IN tn1.t_mem)) /\
    tn2.t_stor = tn1.t_stor /\ tn2.t_trans = tn1.t_trans /\ tn2.t_imm = tn1.t_imm /\
    u.vs_current_bb = last.cs_current_bb /\
    u.vs_inst_idx = LENGTH last.cs_current_insts /\ ~u.vs_halted` by
    (`~is_bytestring_type ty ==> ~is_bytestring_type (expr_type e)` by
       metis_tac[type_widens_to_def, arg_type_fits_bytestring_target] >>
     `~is_bytestring_type ty ==> lowered_value_type ce e = expr_type e` by
       metis_tac[runtime_constant_nonbytes_lowered_type] >>
     Cases_on `is_word_type ty \/ is_bytestring_type ty \/ same_memory_layout ce (expr_type e) ty`
     >- (`expr_val_rel cx ty v src t /\ ptr_val_ok cx ty v src G1 tn1 t /\
          expr_store_bound cx ty v src t` by
           (mp_tac (Q.INST [`actual` |-> `expr_type e`, `G` |-> `G1`, `tn` |-> `tn1`]
              grouped_default_result_type) >> simp[]) >>
         mp_tac (Q.INST [`sa` |-> `mid`,`sb` |-> `last`,`s` |-> `t`,
           `G` |-> `G1`,`tn` |-> `tn1`,`lo` |-> `0`]
           (SPEC_ALL grouped_keyword_store_value)) >>
         impl_tac >- (Cases_on `is_word_type ty` >> fs[] >>
                      Cases_on `is_bytestring_type ty` >> fs[]) >>
         disch_then (qx_choosel_then [`copy`,`Gf`,`tnf`] strip_assume_tac) >>
         qexistsl_tac [`copy`,`Gf`,`tnf`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `~(is_word_type ty \/ _)`
       (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >>
     `expr_type e <> ty /\ ~is_word_type (expr_type e)` by
       (fs[type_widens_to_def, same_memory_layout_def] >>
        metis_tac[cj 1 punnable_reflexive, compatible_word_type]) >>
     `0 < type_memory_size av` by
       metis_tac[annassignRelayoutPostTheory.strict_widening_source_positive] >>
     `val_footprint av v = type_memory_size av /\
      0 < val_footprint av v /\ val_store_size av v = type_memory_size av` by
       metis_tac[evaluated_nonbytes_footprint, val_store_size_non_bytestring] >>
     `?a. eval_operand src t = SOME a` by fs[expr_val_rel_def] >>
     `op_taint tn1 src = {} /\ ptr_mem_ok cx (expr_type e) v src G1 tn1 t` by
       fs[ptr_val_ok_def] >>
     `?x. src = Var x /\ ptr_covers G1 tn1 x t (type_memory_size av)` by
       (qpat_assum `ptr_mem_ok cx (expr_type e) v src G1 tn1 t`
          (mp_then Any mp_tac ptr_mem_ok_read_covers) >>
        disch_then (qspecl_then [`a`, `av`, `type_memory_size av`] mp_tac) >>
        `val_footprint av v <> 0` by decide_tac >> simp[]) >>
     `w2n a + type_memory_size av <= t.vs_alloca_next` by
       (qpat_assum `expr_store_bound cx (expr_type e) v src t`
          (qspecl_then [`av`,`a`] mp_tac o REWRITE_RULE [expr_store_bound_def]) >> simp[]) >>
     `t.vs_alloca_next < dimword (:256)` by
       (irule alloca_room_next_lt >> fs[stmt_state_rel_def] >> metis_tac[]) >>
     `w2n a + type_memory_size av <= w2n b \/
      w2n b + type_memory_size tv <= w2n a` by
       (`allocas_non_overlapping t` by fs[stmt_state_rel_def, alloca_inv_def] >>
        drule_all empty_locals_value_disjoint >> simp[]) >>
     `lowered_value_type ce e = expr_type e` by metis_tac[] >>
     `compile_store_memory_typed ce (Var dst) ty (Var x) (expr_type e) mid =
       ((),last)` by
       (qpat_assum `(if is_word_type ty then _ else _) mid = _` mp_tac >>
        MAP_EVERY (fn pat => qpat_assum pat (pure_rewrite_tac o single))
          [`~is_word_type ty`, `~is_bytestring_type ty`, `lowered_value_type ce e = expr_type e`,
           `~same_memory_layout ce (expr_type e) ty`, `src = Var x`] >>
        simp[]) >>
     `!mem. mem_agree_outside tn1.t_mem t.vs_memory mem ==>
        val_in_memory av v (w2n a) mem` by fs[ptr_mem_ok_def] >>
     `val_wf av v /\ lookup_var x t = SOME a /\
      w2n a + type_memory_size av < dimword (:256) /\
      w2n b + type_memory_size tv < dimword (:256)` by
       (fs[eval_operand_def,bodyPtrDefsTheory.mem_agree_outside_def] >>
        metis_tac[cj 1 valueInfMemoryTheory.typed_value_in_memory_wf,
                                      arithmeticTheory.LESS_EQ_LESS_TRANS]) >>
     mp_tac (Q.INST [`cenv` |-> `ce`, `tenv` |-> `get_tenv cx`,
       `dty` |-> `ty`, `sty` |-> `expr_type e`, `stv` |-> `av`, `dtv` |-> `tv`,
       `xd` |-> `dst`, `xs` |-> `x`, `sw` |-> `a`, `dw` |-> `b`,
       `sa` |-> `mid`, `sb` |-> `last`, `s` |-> `t`, `G` |-> `G1`,
       `tn` |-> `tn1`, `lo` |-> `0`, `func` |-> `fn`]
       (Q.INST [`retaint` |-> `F`] compile_store_memory_typed_origin_ptr_path)) >>
     (impl_tac >- (simp[] >> metis_tac[])) >>
     disch_then (qx_choosel_then [`copy`,`Gf`,`tnf`] strip_assume_tac) >>
     qexistsl_tac [`copy`,`Gf`,`tnf`] >> simp[] >> metis_tac[]) >>
  `ptr_covers G2 tn2 dst u (type_memory_size tv)` by
    (qpat_assum `!p. not_fresh_at mid p ==> _`
       (qspec_then `dst` (drule_then strip_assume_tac)) >>
     `lookup_var dst u = SOME b` by
       (qpat_assum `typed_copy_state_frame mid _ _ t u`
          (mp_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
        strip_tac >>
        qpat_assum `!x. not_fresh_at mid x ==> lookup_var x u = lookup_var x t`
          (qspec_then `dst` (drule_then SUBST1_TAC)) >>
        first_assum ACCEPT_TAC) >>
     pure_rewrite_tac[ptr_covers_def] >>
     MAP_EVERY (fn pat => qpat_assum pat (pure_rewrite_tac o single))
       [`FLOOKUP G2 dst = FLOOKUP G1 dst`,`op_taint tn2 (Var dst) = op_taint tn1 (Var dst)`,
        `lookup_var dst u = SOME b`] >>
     qpat_assum `ptr_covers G1 tn1 dst t _` mp_tac >>
     pure_rewrite_tac[ptr_covers_def] >>
     qpat_assum `lookup_var dst t = SOME b` (pure_rewrite_tac o single) >>
     simp_tac bool_ss []) >>
  `ghost_sites_placed ctx G2 u` by
    (`alloca_inv t` by fs[stmt_state_rel_def] >>
     `cs_extends mid last /\ EVERY (\i. i.inst_opcode <> PARAM) (added_insts mid last)` by
       (qpat_x_assum `(if is_word_type ty then _ else _) mid = ((),last)`
          (SUBST1_TAC o SYM o REWRITE_RULE [pairTheory.SND] o Q.AP_TERM `SND`) >>
        rewrite_tac[added_insts_def, GSYM ctorCallFreeRulesTheory.state_inst_suffix_def] >>
        Cases_on `is_word_type ty` >> Cases_on `is_bytestring_type ty` >>
        Cases_on `same_memory_layout ce (lowered_value_type ce e) ty` >>
        simp[externalEntryShapeTheory.emit_void_labels,
             externalEntryShapeTheory.compile_store_bytestring_labels,
             externalEntryShapeTheory.typed_memory_family_labels] >>
        rpt (FIRST (map (irule o BETA_RULE o
          Q.INST [`P` |-> `\opc. opc <> PARAM`,`allow_params` |-> `F`])
          [ctorCallFreeRulesTheory.opcode_every_emit_void_suffix,
           ctorCallFreeValuesTheory.opcode_every_store_bytestring,
           cj 1 ctorCallFreeValuesTheory.outcomes_free_typed_copy]) >>
          simp[ctorCallFreeRulesTheory.state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL])) >>
     pop_assum strip_assume_tac >>
     qpat_assum `!D. gas_origin_ptr_path _ _ (t,G1,tn1) [] (OK u,G2,tn2)`
       (qspec_then `DF H`
          (mp_then Any (drule_all_then ACCEPT_TAC)
             bodyGhostSiteFragmentTheory.ghost_sites_placed_compiled_fragment))) >>
  qexistsl_tac [`u`,`G2`,`tn2`] >>
  asm_rewrite_tac[] >>
  metis_tac[]
QED

Theorem grouped_keyword_store_runtime_state:
  typed_copy_state_frame mid off len t u /\
  ~ce.ce_is_ctor /\ ce.ce_imm_alloca = NONE /\
  stmt_state_rel H ctx fn (ce with ce_vars := FEMPTY) cx es t ==>
  stmt_state_rel H ctx fn (ce with ce_vars := FEMPTY) cx es u
Proof
  strip_tac >>
  fs[typed_copy_state_frame_def, typed_copy_frame_def,
     venom_state_component_equality] >>
  `state_rel H fn (ce with ce_vars := FEMPTY) cx es u` by
    (gvs[stmt_state_rel_def, state_rel_def, local_ptrs_rel_def,
       local_region_def, FLOOKUP_EMPTY, immutables_rel_def,
       storage_rel_def, transient_rel_def, accounts_rel_def,
       contract_storage_def, contract_transient_def, logs_rel_def,
       LET_THM] >> conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.SPECL [`H`,`fn`,`ce with ce_vars := FEMPTY`,`cx`,
    `es`,`t`,`es`,`u`,`ctx`] stmt_state_rel_allocas_frame) >>
  simp[immutable_alloca_sep_def, immutable_decl_sep_def,
       immutable_base_zero_alt] >> metis_tac[]
QED

Theorem grouped_keyword_store_runtime_ghost:
  typed_copy_state_frame mid off len t u /\
  ce.ce_return_pc = NONE /\
  tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
  ghost_inv_at D 0 NONE (ce with ce_vars := FEMPTY) cx es G tn t ==>
  ghost_inv_at D 0 NONE (ce with ce_vars := FEMPTY) cx es G' tn' u
Proof
  rw[typed_copy_state_frame_def, venom_state_component_equality, ghost_inv_at_def,
     return_buf_ptr_def, allocas_from_def, stor_taint_ok_at_def, FLOOKUP_EMPTY] >>
  fs[contract_storage_def, contract_transient_def]
QED

Theorem grouped_keyword_store_owner_frame:
  typed_copy_state_frame mid dst len t u /\
  alloca_inv t /\ FLOOKUP t.vs_allocas did = SOME (dst,len) /\
  FLOOKUP t.vs_allocas oid = SOME (b,n) /\ oid <> did /\
  not_fresh_at mid p /\ lookup_var p t = SOME (n2w b) /\ ptr_covers G tn p t n /\
  FLOOKUP G' p = FLOOKUP G p /\ op_taint tn' (Var p) = op_taint tn (Var p) /\
  (!i. i < dst \/ dst + len <= i ==> (i IN tn'.t_mem <=> i IN tn.t_mem)) /\
  val_wf tv v /\ val_footprint tv v <= n /\
  (!mem. mem_agree_outside tn.t_mem t.vs_memory mem ==> val_in_memory tv v b mem) ==>
  FLOOKUP u.vs_allocas oid = SOME (b,n) /\
  lookup_var p u = SOME (n2w b) /\ ptr_covers G' tn' p u n /\
  (!mem. mem_agree_outside tn'.t_mem u.vs_memory mem ==> val_in_memory tv v b mem)
Proof
  strip_tac >>
  qpat_assum `alloca_inv t`
    (strip_assume_tac o REWRITE_RULE [alloca_inv_def, allocas_non_overlapping_def]) >>
  `b + n <= dst \/ dst + len <= b` by metis_tac[ADD_COMM] >>
  fs[typed_copy_state_frame_def, venom_state_component_equality, typed_copy_frame_def] >>
  `lookup_var p u = lookup_var p t` by metis_tac[] >>
  `ptr_covers G' tn' p u n` by fs[ptr_covers_def] >>
  asm_rewrite_tac[] >>
  mp_tac (Q.SPECL [`tv`,`v`,`b`,`b`,`n`,`tn.t_mem`,`tn'.t_mem`,
    `t.vs_memory`,`u.vs_memory`] robust_val_in_memory_decreasing_taint_transport) >>
  impl_tac >-
    (asm_rewrite_tac[] >> conj_tac >- metis_tac[] >>
     rpt strip_tac >>
     `b+i < dst \/ dst+len <= b+i` by decide_tac >>
     metis_tac[]) >>
  simp[]
QED

Theorem grouped_keyword_omitted_expression:
  runtime_constant_expr mods e /\ type_widens_to (get_tenv cx) (expr_type e) ty /\
  body_inv tops ctx (ce with ce_vars := FEMPTY) cx /\ shadow_body_inv tops ctx shadow_ctx /\
  body_const_cells_agree [(NONE,tops)] cx env es /\
  expr_body_pre (ce with ce_vars := FEMPTY) cx env e es /\
  expr_sim_full_hypotheses (DF,0,NONE,ctx,shadow_ctx,PG,fn,shadow_fn)
    (ce with ce_vars := FEMPTY) cx ty e es (st0,sa,mid,sha,shmid,src,s,G,tn) /\
  (if is_word_type ty then emit_void MSTORE [Var dst;src]
   else if is_bytestring_type ty then compile_store_bytestring src (Var dst)
   else if same_memory_layout ce (lowered_value_type ce e) ty then
     emit_void MCOPY [Var dst;src;Lit (n2w (type_memory_bytes ce ty))]
   else compile_store_memory_typed ce (Var dst) ty src (lowered_value_type ce e))
    mid = ((),last) /\
  evaluate_type (get_tenv cx) ty = SOME tv /\ env.type_defs = get_tenv cx /\
  type_memory_bytes ce ty = type_memory_size tv /\
  type_memory_size tv + 64 < dimword (:256) /\
  fn_has_code mid last fn /\
  ~ce.ce_is_ctor /\ ce.ce_imm_alloca = NONE /\ ce.ce_return_pc = NONE /\
  not_fresh_at sa dst /\ lookup_var dst s = SOME b /\
  oid < sa.cs_next_id /\ FLOOKUP s.vs_allocas oid = SOME (w2n b,type_memory_size tv) /\
  ptr_covers G tn dst s (type_memory_size tv) ==>
  gas_outcome_full F (DF,0,gas_explicit_sites ctx shadow_ctx,ctx,fn,PG)
    (cx_tops cx) cx st0 (bind (eval_expr cx e) (read_result cx)) (es,s,G,tn)
    (\H res ee J tz u.
      ?v. res = INL v /\ value_has_type tv v /\ val_wf tv v /\
          (!mem. mem_agree_outside tz.t_mem u.vs_memory mem ==>
            val_in_memory tv v (w2n b) mem) /\
          lookup_var dst u = SOME b /\ FLOOKUP u.vs_allocas oid =
            SOME (w2n b,type_memory_size tv) /\
          ptr_covers J tz dst u (type_memory_size tv) /\
          (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
            FLOOKUP u.vs_allocas aid = SOME entry) /\
          (!p w. not_fresh_at sa p /\ lookup_var p s = SOME w ==>
            lookup_var p u = SOME w /\ FLOOKUP J p = FLOOKUP G p /\
            op_taint tz (Var p) = op_taint tn (Var p)) /\
          (!aid p old_base n otv x. aid <> oid /\ aid < sa.cs_next_id /\
            FLOOKUP s.vs_allocas aid = SOME (old_base,n) /\
            not_fresh_at sa p /\ lookup_var p s = SOME (n2w old_base) /\
            ptr_covers G tn p s n /\ val_wf otv x /\ val_footprint otv x <= n /\
            (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
              val_in_memory otv x old_base mem) ==>
            !mem. mem_agree_outside tz.t_mem u.vs_memory mem ==>
              val_in_memory otv x old_base mem) /\
          stmt_state_rel H ctx fn (ce with ce_vars := FEMPTY) cx ee u /\
          storage_well_formed_on cx ee (FST H) /\
          ghost_inv_at (DF H) 0 NONE (ce with ce_vars := FEMPTY) cx ee J tz u /\
          ee.scopes = es.scopes /\ expr_sim_inv (ce with ce_vars := FEMPTY) cx env ee /\
          alloca_history fn u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
          ghost_sites_placed ctx J u /\
          u.vs_current_bb = last.cs_current_bb /\
          u.vs_inst_idx = LENGTH last.cs_current_insts /\ ~u.vs_halted)
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `acyclic_struct_metadata ce.ce_struct_fields` by
    (drule bodySimTheory.body_inv_contract >>
     disch_then (mp_tac o MATCH_MP contract_inv_acyclic_struct_metadata) >> simp[]) >>
  qpat_assum `expr_body_pre _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_body_pre_split_def, expr_body_pre_mods_def]) >>
  `type_memory_bytes (ce with ce_vars := FEMPTY) = type_memory_bytes ce` by
    (irule type_memory_bytes_frame >> simp[]) >>
  drule expr_sim_inv_mods_memory_layout >>
  asm_rewrite_tac[compile_env_accfupds] >> strip_tac >>
  drule_all runtime_default_expr_full >> strip_tac >>
  irule gas_outcome_full_zero_suffix >> goal_assum (drule_at Any) >> simp[] >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `H0 = storage_trace_horizon ee.storage_trace` >>
  `valid_horizon cx st0 H0 ee.storage_trace` by
    fs[Abbr `H0`, storage_trace_domain_def] >>
  first_assum (drule_then strip_assume_tac) >>
  qpat_assum `expr_sim_full_hypotheses _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o
     SIMP_RULE (srw_ss()) [expr_sim_full_hypotheses_def]) >>
  `fn_inst_ids_distinct fn /\ MEM fn ctx.ctx_functions` by
    drule_then (fn th => simp[NoAsms,th]) expr_sim_full_code_fields >>
  qpat_assum `expr_sim_full_post _ _ _ _ _ H0 _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [expr_sim_full_post_def]) >>
  `expr_result_typed env e (Value v)` by
    (qpat_assum `!vv. res = INL vv ==> _` (qspec_then `v` match_mp_tac) >>
     first_assum ACCEPT_TAC) >>
  qpat_assum `res = INL v` SUBST_ALL_TAC >>
  drule_then assume_tac bodySimTheory.body_inv_contract >>
  mp_tac (Q.INST [`contract_mods` |-> `[(NONE,tops)]`, `exps` |-> `[]:(string # num) list`,
    `H` |-> `H0`, `v` |-> `v`, `G1` |-> `G1`, `tn1` |-> `tn1`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    (INST_TYPE [alpha |-> ``:256``] (SPEC_ALL grouped_keyword_omitted_store))) >>
  impl_tac >-
    (asm_rewrite_tac[] >> simp[expr_sim_full_post_def]) >>
  disch_then (qx_choosel_then [`u`,`J`,`tz`] strip_assume_tac) >>
  qexistsl_tac [`u`,`J`,`tz`] >> gen_tac >> strip_tac >>
  conj_tac
  >- (qpat_assum `!D. gas_origin_ptr_path F _ _ [] _`
        (qspec_then `DF H` ACCEPT_TAC)) >>
  qexists_tac `v` >>
  qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> _`
    (qspec_then `H` (drule_then strip_assume_tac)) >>
  qpat_assum `expr_sim_full_post _ _ _ _ _ H _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [expr_sim_full_post_def]) >>
  qpat_assum `expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_post_def]) >>
  qpat_assum `ghost_kept_at 0 _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ghost_kept_at_def]) >>
  `ci_mono sa mid` by metis_tac[ci_mono_lower_value_compile_expr, pairTheory.SND] >>
  `not_fresh_at mid dst` by
    (irule not_fresh_at_mono >> qexists_tac `sa` >> fs[ci_mono_def]) >>
  `FLOOKUP t.vs_allocas oid = SOME (w2n b,type_memory_size tv) /\
   lookup_var dst t = SOME b` by metis_tac[] >>
  `alloca_history fn t` by metis_tac[expr_sim_full_endpoint_fields] >>
  `alloca_inv t` by fs[stmt_state_rel_def] >>
  `alloca_history fn u` by metis_tac[body_full_path_alloca_history] >>
  `stmt_state_rel H ctx fn (ce with ce_vars := FEMPTY) cx ee u` by
    metis_tac[grouped_keyword_store_runtime_state] >>
  `ghost_inv_at (DF H) 0 NONE (ce with ce_vars := FEMPTY) cx ee J tz u` by
    metis_tac[grouped_keyword_store_runtime_ghost] >>
  qpat_assum `typed_copy_state_frame mid _ _ t u`
    (assume_tac o MATCH_MP typed_copy_state_frame_allocas_below_fmp) >>
  `!p. not_fresh_at sa p ==> not_fresh_at mid p` by
    (rpt strip_tac >> irule not_fresh_at_mono >> qexists_tac `sa` >>
     fs[ci_mono_def]) >>
  `!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
    FLOOKUP u.vs_allocas aid = SOME entry` by
    (fs[typed_copy_state_frame_def, venom_state_component_equality]) >>
  `!p w. not_fresh_at sa p /\ lookup_var p s = SOME w ==>
    lookup_var p u = SOME w /\ FLOOKUP J p = FLOOKUP G p /\
    op_taint tz (Var p) = op_taint tn (Var p)` by
    (qpat_assum `typed_copy_state_frame mid _ _ t u`
       (strip_assume_tac o REWRITE_RULE[typed_copy_state_frame_def]) >>
     rpt gen_tac >> strip_tac >>
     `not_fresh_at mid p` by (first_assum irule >> simp[]) >>
     rpt conj_tac
     >- (qpat_assum `!x. not_fresh_at mid x ==> lookup_var x u = _`
           (qspec_then `p` (drule_then SUBST1_TAC)) >>
         first_assum irule >> simp[])
     >- (qpat_assum `!x. not_fresh_at mid x ==> FLOOKUP J x = _ /\ _`
           (qspec_then `p` (drule_then strip_assume_tac)) >> simp[])
     >- (qpat_assum `!x. not_fresh_at mid x ==> FLOOKUP J x = _ /\ _`
           (qspec_then `p` (drule_then strip_assume_tac)) >> simp[])) >>
  `lookup_var dst u = SOME b` by
    (qpat_assum `!p w. not_fresh_at sa p /\ lookup_var p s = SOME w ==> _`
       (qspecl_then [`dst`,`b`] mp_tac) >> simp[]) >>
  `FLOOKUP u.vs_allocas oid = SOME (w2n b,type_memory_size tv)` by
    (qpat_assum `!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==> _`
       (qspecl_then [`oid`,`(w2n b,type_memory_size tv)`] mp_tac) >> simp[]) >>
  asm_rewrite_tac[] >> qx_genl_tac [`aid`,`p`,`old_base`,`n`,`otv`,`x`] >> strip_tac >>
      `FLOOKUP t.vs_allocas aid = SOME (old_base,n) /\
       lookup_var p t = SOME (n2w old_base) /\ ptr_covers G1 tn1 p t n /\
       (!mem. mem_agree_outside tn1.t_mem t.vs_memory mem ==>
         val_in_memory otv x old_base mem)` by
        (mp_tac (Q.INST [`oid` |-> `aid`, `b` |-> `old_base:num`, `tv` |-> `otv`,
            `sb` |-> `mid`, `op` |-> `src`, `lo` |-> `0:num`]
          (INST_TYPE [alpha |-> ``:256``] (SPEC_ALL grouped_keyword_expr_owner_frame))) >>
         asm_rewrite_tac[] >> simp[]) >>
      `not_fresh_at mid p` by (first_assum irule >> simp[]) >>
      qpat_assum `!p. not_fresh_at mid p ==> FLOOKUP J p = _ /\ _`
        (qspec_then `p` (drule_then strip_assume_tac)) >>
      mp_tac (INST [``dst:num`` |-> ``w2n (b:256 word)``]
        (Q.INST [`oid` |-> `aid`, `did` |-> `oid`, `b` |-> `old_base:num`,
        `len` |-> `type_memory_size tv`, `G` |-> `G1`,
        `tn` |-> `tn1`, `G'` |-> `J`, `tn'` |-> `tz`, `tv` |-> `otv`,
        `v` |-> `x`] (SPEC_ALL grouped_keyword_store_owner_frame))) >>
      asm_rewrite_tac[] >> simp[]
QED
