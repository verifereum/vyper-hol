Theory bodyFullLiteralNonword
Ancestors
  bodyFullLiteralGhost bodyFullLiteralEndpoint bodyFullLiteralBuffer gasOutcomeFull
  vyperStorageTrace vyperStorageFootprint bodySimFull gasOutcomeFullCompose
  exprSimSource exprSimHypsDefs exprSimHyps exprSimUnwrapProps exprSimProps
  exprLoweringProps exprLowering loweringPosts bodyPtrDefs gasShadow
  vyperTyping vyperTypeSystem valueEncodingProofs valueEncodingDefs
  vyperInterpreter vyperState vyperValue venomState context compileEnv
  list finite_map pred_set words vyperTypeCallGraph exprSimPtrLiteralOps allocLimits vyperAST
  vyperValueOperation valueEncoding gasShadowCompileStmtHelpers gasShadowState gasContext exprSimDefs
  exprSimPtrLiteralBuffer exprSimLiteralBuffer bodyPtrMakeArrayAllocBuffer
  exprSimPtrLiteralPayload venomInst venomExecSemantics exprSimMemDefs ptrDiscipline
  gasOutcomeInitialDomainMods[qualified] exprBodyPreProps
  gasOutcomeFullBindMods gasOutcomeFullMapMods
  gasOriginGhostSitePlacement ghostSitePlacement literalBufferOpcodeShape
  ctorCallFreeRules ctorCallFreeValues loweringShapeDefs

Theorem literal_bytelike_full_static_frame:
  compile_bytelike_literal bs (LENGTH bs) sa = (buf,sb) /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  32+32*word_size (LENGTH bs) < dimword (:256) /\
  stmt_state_rel H ctx func cenv cx es s /\
  run_inst_seq (emitted_insts sa sb) s = OK t ==>
  t.vs_call_ctx = s.vs_call_ctx /\ t.vs_accounts = s.vs_accounts /\
  t.vs_transient = s.vs_transient /\ t.vs_immutables = s.vs_immutables
Proof
  strip_tac >> drule_all literal_bytelike_ptr_static_frame >> simp[]
QED

Theorem literal_buffer_full_vv:
  post_value_type cenv (Literal ann l) = ann /\ ~is_word_type ann /\
  (!sa vv sb. compile_expr cenv ty (Literal ann l) sa = (vv,sb) ==>
    ?buf. vv = LocatedValue ann (base_ptr buf) /\
      compile_bytelike_literal bs (LENGTH bs) sa = (buf,sb)) /\
  (!st. eval_expr cx (Literal ann l) st = (INL (Value v),st)) /\
  evaluate_type (get_tenv cx) ann = SOME tv /\ val_wf tv v /\
  val_footprint tv v <= 32+32*word_size (LENGTH bs) /\
  val_store_size tv v <= 32+32*word_size (LENGTH bs) /\
  type_memory_bytes cenv (lowered_value_type cenv (Literal ann l)) <=
    32+32*word_size (LENGTH bs) /\
  (!rt. evaluate_type (get_tenv cx) (lowered_value_type cenv (Literal ann l)) =
    SOME rt ==> type_memory_size rt <= 32+32*word_size (LENGTH bs)) /\
  (!a mem. mem_word_at a mem = n2w (LENGTH bs) /\
    mem_bytes_at (a+32) (LENGTH bs) mem = bs ==> val_in_memory tv v a mem) /\
  32+32*word_size (LENGTH bs) < dimword (:256) ==>
  expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty (Literal ann l) es
Proof
  strip_tac >> rw[expr_vv_sim_full_def] >>
  qpat_x_assum `!sa vv sb. _` drule >> strip_tac >> gvs[] >>
  irule gasOutcomeInitialDomainModsTheory.gas_outcome_full_mods_initial_domain >>
  simp[storage_trace_frame_def] >> strip_tac >>
  `!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s0 /\
    ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0` by metis_tac[] >>
  drule_all (SPEC_ALL (SRULE [Once arithmeticTheory.ADD_COMM] literal_bytelike_full_run)) >>
  disch_then (qspec_then `PG` strip_assume_tac) >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qexistsl_tac [`G'`, `es`, `INL (Value v)`,
    `t with vs_inst_idx := LENGTH sb.cs_current_insts`, `tn'`] >>
  simp[] >> gen_tac >> strip_tac >> suspend "posts"
QED
Resume literal_buffer_full_vv[posts]:
  qpat_assum `!H. valid_horizon _ _ H _ ==> _ /\ _ /\ _`
    (qspec_then `H` (fn th => mp_tac th >> impl_tac >- simp[] >> strip_tac)) >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> inst_seq_ptr F _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `H` (fn th => mp_tac th >> impl_tac >- simp[] >> strip_tac)) >>
  `!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s0 /\
    storage_well_formed_on cx es (FST H) /\
    inst_seq_ptr F (DF H) lo ctx func PG G0 tn0 (emitted_insts sa sb) s0 G' tn'`
    by metis_tac[] >>
  drule_all (SPEC_ALL (SIMP_RULE (srw_ss() ++ ARITH_ss) []
    literal_bytelike_full_endpoint)) >>
  disch_then (qspec_then `gas_explicit_sites ctx shadow_ctx` mp_tac) >>
  simp[] >> strip_tac >>
  `allocas_from lo s0 /\ lo <= s0.vs_alloca_next` by
    gvs[ghost_inv_at_def] >>
  drule_all (SIMP_RULE (srw_ss() ++ ARITH_ss) []
    literal_bytelike_full_run_allocas_from) >> strip_tac >>
  `!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s0 /\
    lookup_var x t = lookup_var x u /\ FLOOKUP G' x = FLOOKUP G0 x /\
    FLOOKUP tn'.t_var x = FLOOKUP tn0.t_var x` by metis_tac[] >>
  drule_all (SIMP_RULE (srw_ss() ++ ARITH_ss) []
    literal_bytelike_full_static_frame) >> strip_tac >>
  drule_all literal_bytelike_full_ghost_post >> strip_tac >>
  `ghost_sites_placed ctx G' t` by
    (drule_then strip_assume_tac literal_bytelike_counted_shape >>
     drule_then assume_tac literal_bytelike_emitted_non_dalloca >>
     `alloca_inv s0` by
       (qpat_assum `stmt_state_rel H ctx func cenv cx es s0`
          (ACCEPT_TAC o CONJUNCT2 o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca)) >>
     `EVERY (\i. i.inst_opcode <> PARAM) (emitted_insts sa sb)` by
       (`emitted_insts sa sb = state_inst_suffix (LENGTH (state_insts sa)) sb` by
          fs[same_blocks_def, state_insts_def, all_blocks_def, emitted_insts_def,
             state_inst_suffix_def, FLAT_APPEND, rich_listTheory.DROP_APPEND,
             rich_listTheory.DROP_APPEND1] >>
        pop_assum SUBST1_TAC >>
        mp_tac (Q.INST [`allow_params` |-> `F`, `P` |-> `\opc. opc <> PARAM`,
          `prefix_len` |-> `LENGTH (state_insts sa)`, `st` |-> `sa`,
          `bs` |-> `bs`, `max_len` |-> `LENGTH bs`] opcode_every_bytelike_literal) >>
        simp[state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL]) >>
     irule inst_seq_ptr_ghost_sites_placed >>
     qpat_assum `inst_seq_ptr F (DF H) lo ctx func PG G0 tn0 (emitted_insts sa sb) s0 G' tn'`
       (irule_at Any) >>
     asm_rewrite_tac[listTheory.EVERY_MEM] >>
     fs[listTheory.EVERY_MEM] >> rpt strip_tac >> res_tac) >>
  `storage_well_formed_on cx (es with gas_obs := []) (FST H)` by
    (qpat_assum `storage_well_formed_on cx es (FST H)` mp_tac >>
     simp_tac (srw_ss()) [vyperStorageFootprintTheory.storage_well_formed_on_def] >>
     strip_tac >> qx_gen_tac `tr` >>
     qpat_x_assum `!b slot tv. _` (qspec_then `tr` mp_tac) >>
     Cases_on `tr` >> simp[vyperStorageBackendTheory.get_storage_def]) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Literal ann l)) cenv
     cx s0 tn0 (t with vs_inst_idx := LENGTH sb.cs_current_insts) tn'` by
    (simp[NoAsms, ctor_immutable_kept_def] >> rpt gen_tac >> strip_tac >>
     conj_tac
     >- (qpat_assum `!a len. _ ==> mem_bytes_at a len t.vs_memory = _`
           (qspecl_then [`off`, `type_memory_size itv`] mp_tac) >>
         impl_tac >- decide_tac >> simp[]) >>
     simp[pred_setTheory.IN_DIFF]) >>
  simp[base_ptr_def, contextTheory.vv_location_def] >>
  conj_tac
  >- (`locals_kept cenv es (es with gas_obs := []) s0 t <=>
       locals_kept cenv es es s0 t` by
        simp[NoAsms, locals_kept_def] >>
      qpat_x_assum `vv_post H _ _ _ _ _ _ _ _ _ es _ _ _` mp_tac >>
      simp[vv_post_def, vv_holds_def, vv_at_def, vv_own_def,
           base_ptr_def, read_result_def, return_def,
           stmt_state_rel_start_gas_obs] >> strip_tac >> simp[]) >>
  conj_tac
  >- (qpat_x_assum `vv_store_bound _ _ _ es _ _ _` mp_tac >>
      simp[vv_store_bound_def, read_result_def, return_def, base_ptr_def]) >>
  conj_tac
  >- (qpat_x_assum `ghost_inv_at _ _ _ _ _ es _ _ _` mp_tac >>
      simp[ghost_inv_at_def] >> metis_tac[]) >>
  simp[ptr_vv_ok_def, ptr_mem_ok_def, ptr_buf_ok_def,
       read_result_def, return_def, eval_operand_def, lookup_var_def,
       op_prov_def] >>
  reverse conj_tac
  >- (strip_tac >>
      drule_all (SIMP_RULE (srw_ss() ++ ARITH_ss) []
        literal_bytelike_alloca_mem) >> strip_tac >>
      mp_tac (SIMP_RULE (srw_ss() ++ ARITH_ss) []
        (Q.SPECL [`func`, `cenv`, `cx`, `es`, `bs`, `sa`, `sb`,
                  `buf`, `s0`, `ctx`]
          (INST_TYPE [alpha |-> ``:256``] literal_bytelike_run))) >>
      (impl_tac >- simp[]) >> strip_tac >> gvs[] >>
      simp[expr_writes_ok_def, vv_own_def, vv_widened_local_def,
           allocLimitsTheory.base_from_widened_ifexp_def, base_ptr_def,
           read_result_def, return_def, eval_operand_def, lookup_var_def] >>
      disj1_tac >> qexists_tac `sa.cs_next_id` >>
      simp[] >> qx_genl_tac [`name`, `lb`, `lsz`] >> strip_tac >>
      qpat_x_assum `!name a len. local_region _ _ t name a len ==> _`
        (qspecl_then [`name`, `lb`, `lsz`]
          (mp_tac o REWRITE_RULE [loweringStateRelDefsTheory.regions_disjoint_def])) >>
      gvs[loweringStateRelDefsTheory.local_region_def, lookup_var_def]) >>
  rpt strip_tac >> irule val_in_memory_footprint_agree >>
  simp[] >> qexists_tac `t.vs_memory` >>
  reverse conj_tac >- metis_tac[] >>
  irule exprPtrCleanBufferPostTheory.clean_window_memory_agree >>
  goal_assum (drule_at Any) >> simp[] >> decide_tac
QED

Finalise literal_buffer_full_vv

Theorem literal_nonword_vv_full:
  expr_body_pre_mods mods cenv cx env (Literal ann l) es /\ ~is_word_type ann ==>
  expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty (Literal ann l) es
Proof
  strip_tac >>
  drule expr_body_pre_mods_well_typed >> simp[well_typed_expr_def] >> strip_tac >>
  `alloc_limits_expr cenv (Literal ann l)` by fs[expr_body_pre_mods_def] >>
  qpat_x_assum `expr_body_pre_mods _ _ _ _ _ _` kall_tac >>
  SUBGOAL_THEN
    ``(?bs n. (l = BytesL bs \/ l = HexBytesL bs) /\
              ann = BaseT (BytesT (Dynamic n))) \/
      (?str n. l = StringL str /\ ann = BaseT (StringT n))`` assume_tac
  >- (Cases_on `l` >> gvs[well_typed_literal_def, is_word_type_def] >>
      Cases_on `ann` >> gvs[well_typed_literal_def, is_word_type_def] >>
      rename1 `BaseT bt` >> Cases_on `bt` >>
      gvs[well_typed_literal_def, is_word_type_def] >>
      rename1 `BytesT bd` >> Cases_on `bd` >>
      gvs[well_typed_literal_def, is_word_type_def, well_formed_type_def,
          vyperValueTheory.evaluate_type_def]) >>
  pop_assum (DISJ_CASES_THEN2
    (qx_choosel_then [`bs`, `n`] (CONJUNCTS_THEN2 assume_tac SUBST_ALL_TAC))
    strip_assume_tac)
  >- suspend "bytes" >>
  gvs[] >> suspend "string"
QED

Resume literal_nonword_vv_full[bytes]:
  qpat_x_assum `l = BytesL bs \/ l = HexBytesL bs` STRIP_ASSUME_TAC >> (
    gvs[well_typed_literal_def, alloc_limits_expr_def, literal_alloc_ok_def,
        compatible_bound_def, type_alloc_ok_def, is_word_type_def,
        type_memory_bytes_def, GSYM vfmConstantsTheory.word_size_def] >>
    irule literal_buffer_full_vv >>
    simp[is_word_type_def, post_value_type_def, expr_type_def] >>
    qexistsl_tac [`bs`, `BaseTV (BytesT (Dynamic n))`, `BytesV bs`] >>
    simp[post_value_type_def, expr_type_def, is_word_type_def,
         vyperValueTheory.evaluate_type_def, val_wf_def, val_footprint_def,
         val_store_size_def, literal_bytes_buffer_size,
         lowered_value_type_def, type_memory_size_def, type_memory_bytes_def] >>
    rpt conj_tac
    >- (rpt gen_tac >>
        simp[compile_expr_def, compile_literal_vv_def, expr_type_def, is_word_type_def,
             comp_bind_def, comp_return_def] >>
        Cases_on `compile_bytelike_literal bs (LENGTH bs) sa` >> simp[])
    >- simp[Once evaluate_def, return_def, evaluate_literal_def]
    >- (simp[val_in_memory_def] >> metis_tac[])
    >> gvs[type_slot_size_def, vfmConstantsTheory.word_size_def] >>
    simp[wordsTheory.dimword_def] >>
    mp_tac (Q.SPEC `n` le_word_size_mul) >>
    mp_tac (Q.SPEC `LENGTH (bs:word8 list)` le_word_size_mul) >>
    simp[vfmConstantsTheory.word_size_def] >> decide_tac)
QED

Resume literal_nonword_vv_full[string]:
  gvs[well_typed_literal_def, alloc_limits_expr_def, literal_alloc_ok_def,
      compatible_bound_def, type_alloc_ok_def, is_word_type_def,
      type_memory_bytes_def, GSYM vfmConstantsTheory.word_size_def] >>
  irule literal_buffer_full_vv >>
  simp[is_word_type_def, post_value_type_def, expr_type_def] >>
  qexistsl_tac [`MAP (n2w o ORD) str`, `BaseTV (StringT n)`, `StringV str`] >>
  simp[post_value_type_def, expr_type_def, is_word_type_def,
       vyperValueTheory.evaluate_type_def, val_wf_def, val_footprint_def,
       val_store_size_def, literal_string_buffer_size, LET_THM,
       lowered_value_type_def, type_memory_size_def] >>
  rpt conj_tac
  >- (rpt gen_tac >>
      simp[compile_expr_def, compile_literal_vv_def, expr_type_def, is_word_type_def,
           comp_bind_def, comp_return_def] >>
      Cases_on `compile_bytelike_literal (MAP (n2w o ORD) str) (LENGTH str) sa` >> simp[])
  >- simp[Once evaluate_def, return_def, evaluate_literal_def]
  >- (simp[val_in_memory_def] >> metis_tac[])
  >> gvs[type_slot_size_def, vfmConstantsTheory.word_size_def] >>
  simp[wordsTheory.dimword_def] >>
  mp_tac (Q.SPEC `n` le_word_size_mul) >>
  mp_tac (Q.SPEC `LENGTH (str:string)` le_word_size_mul) >>
  simp[vfmConstantsTheory.word_size_def] >> decide_tac
QED

Finalise literal_nonword_vv_full

Theorem literal_nonword_memory_compile[local]:
  expr_body_pre_mods mods cenv cx env (Literal ann l) es /\ ~is_word_type ann ==>
  ?p sb. compile_expr cenv ty (Literal ann l) sa = (LocatedValue ann p,sb) /\
    p.ptr_location = LocMemory
Proof
  strip_tac >> dxrule expr_body_pre_mods_well_typed >>
  simp[well_typed_expr_def] >> strip_tac >>
  Cases_on `l` >> gvs[well_typed_literal_def, is_word_type_def] >>
  Cases_on `ann` >> gvs[well_typed_literal_def, is_word_type_def] >>
  rename1 `BaseT bt` >> Cases_on `bt` >>
  gvs[well_typed_literal_def, is_word_type_def]
  >~ [`StringL _`] >-
    (simp[compile_expr_def, compile_literal_vv_def, comp_bind_def,
          comp_return_def, expr_type_def] >>
     pairarg_tac >> simp[base_ptr_def]) >>
  rename1 `BytesT bd` >> Cases_on `bd` >>
  gvs[well_typed_literal_def, is_word_type_def, well_formed_type_def,
      vyperValueTheory.evaluate_type_def] >>
  simp[compile_expr_def, compile_literal_vv_def, comp_bind_def,
       comp_return_def, expr_type_def] >>
  pairarg_tac >> simp[base_ptr_def]
QED

Theorem literal_nonword_value_full:
  expr_body_pre_mods mods cenv cx env (Literal ann l) es /\ ~is_word_type ann ==>
  expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty (Literal ann l) es
Proof
  strip_tac >>
  drule_all literal_nonword_vv_full >>
  simp[expr_vv_sim_full_def] >> disch_tac >>
  rw[expr_sim_full_def] >>
  `?p sm. compile_expr cenv ty (Literal ann l) sa = (LocatedValue ann p,sm) /\
    p.ptr_location = LocMemory` by metis_tac[literal_nonword_memory_compile] >>
  `op = p.ptr_operand /\ sb = sm` by
    (drule_all lower_value_nonword_memory >> simp[]) >>
  gvs[] >>
  `?sc. compile_expr (gas_shadow_env T cenv) ty
          (gas_shadow_expr (Literal ann l)) shadow_sa = (LocatedValue ann p,sc)` by
    (qpat_x_assum `gas_shadow_state sb shadow_sb` kall_tac >>
     mp_tac (Q.INST [`sd` |-> `T`, `e` |-> `Literal ann l`]
       gas_shadow_stmt_compile_expr_env) >>
     pure_rewrite_tac [gas_shadow_compiles_def] >> disch_then drule >>
     Cases_on `compile_expr (gas_shadow_env T cenv) ty
                 (gas_shadow_expr (Literal ann l)) shadow_sa` >> simp[]) >>
  `sc = shadow_sb` by
    (qpat_x_assum `lower_value _ _ _ _ shadow_sa = _` mp_tac >>
     simp[lower_value_def, comp_bind_def, unwrap_value_def, comp_return_def]) >>
  gvs[] >>
  `!st. eval_expr cx (Literal ann l) st = (INL (Value (evaluate_literal l)),st)` by
    simp[Once evaluate_def, return_def] >>
  `gas_admissible (eval_expr cx (Literal ann l)) expr_vv_res_ok es` by
    simp[gas_admissible_def, expr_vv_res_ok_def] >>
  first_x_assum drule_all >> disch_then (qspec_then `PG` assume_tac) >>
  suspend "value"
QED

Resume literal_nonword_value_full[value]:
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ Q R` >>
  `gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     cenv.ce_modules cx st0 (eval_expr cx (Literal ann l)) (es,s0,G0,tn0)
     (\H res ee G tn t. Q H res ee G tn t /\ res = INL (Value (evaluate_literal l))) R` by
    (irule gas_outcome_full_mods_post_source >> goal_assum (drule_at Any) >> simp[] >>
     rpt strip_tac >> first_x_assum (qspec_then `[]` mp_tac) >> simp[]) >>
  `gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     cenv.ce_modules cx st0 (bind (eval_expr cx (Literal ann l)) (read_result cx))
     (es,s0,G0,tn0)
     (\H raw ee G tn t. ?res.
       raw = (case res of INL raw => INL (evaluate_literal l) | INR ex => INR ex) /\
       (Q H res ee G tn t /\ res = INL (Value (evaluate_literal l))))
     (\H raw ee gt r. ?res.
       raw = (case res of INL raw => INL (evaluate_literal l) | INR ex => INR ex) /\
       R H res ee gt r)` by
    (ho_match_mp_tac (GEN_ALL gas_outcome_full_mods_source_map) >>
     qexists `eval_expr cx (Literal ann l)` >>
     simp[bind_def, read_result_def, return_def]) >>
  irule gas_outcome_full_mods_post_mono >> goal_assum (drule_at Any) >>
  conj_tac >- suspend "post" >>
  simp[Abbr `R`] >> rpt strip_tac >> gvs[] >>
  simp[expr_exit_success_map] >>
  Cases_on `res'` >> gvs[halt_exit_def]
QED

Resume literal_nonword_value_full[post]:
  simp[Abbr `Q`] >> rpt strip_tac >> gvs[]
  >~ [`expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`] >-
    (drule_all expr_post_of_vv_post_memory >> simp[])
  >~ [`expr_store_bound _ _ _ _ _`] >-
    (gvs[vv_store_bound_def, expr_store_bound_def, read_result_def, return_def] >>
     metis_tac[]) >>
  gvs[ptr_vv_ok_def, ptr_val_ok_def, read_result_def, return_def, expr_type_def]
QED

Finalise literal_nonword_value_full
