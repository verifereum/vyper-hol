(* Literal MethodId composition, conditional on the fixed endpoint data post. *)
Theory bodyFullBuiltinEnvMethodIdCompose
Ancestors
  bodyFullLiteralBuffer bodyFullExprGeneric bodyFullPreds bodyFullGhostFrame
  bodyFullUnwrapRun bodyFullHashKeccakFixed gasOriginGhostSitePlacement
  ghostSitePlacement ctorCallFreeValues ctorCallFreeRules loweringShapeDefs
  bodySimFull exprSimMemDefs fragGasOriginPtr fragGasSeqPtr ptrDiscipline venomState vyperStorageFootprint
  exprSimPrecompiles exprSimVVFrame loweringStateRelDefs exprSimWordArgs
  gasOutcomeFullCompose gasOutcomeInitialDomainMods exprSimHash exprSimSource exprSimProps exprLoweringProps
  exprSimLiteralBuffer exprSimMemoryStack loweringPosts bodyPtrDefs
  bodyLiteralBufferMemory exprPtrUnwrapRetained stmtReasonLitFragMemory
  exprLowering compileEnv context vyperAST vyperInterpreter vyperState vyperValue
  vyperContext valueEncoding vyperTypeBytesCrypto words list finite_map

Theorem method_id_literal_dynamic_sim_full_from_endpoint:
  (!DF lo d ctx PG func cenv cx st0 es s0 G0 tn0 la l bs sa sb buf
    u t b p sh G' tn'.
    method_id_literal (Literal la l) = SOME bs /\
    compile_bytelike_literal (TAKE 4 (Keccak_256_w64 bs))
      (LENGTH (TAKE 4 (Keccak_256_w64 bs))) sa = (buf,sb) /\
    fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
    local_ptrs_reserved cenv sa /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
       stmt_state_rel H ctx func cenv cx es s0 /\
       storage_well_formed_on cx es (FST H) /\
       ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
    buf.buf_operand = Var p /\ not_fresh_at sh p /\
    (!x. not_fresh_at sa x ==> not_fresh_at sh x) /\
    run_inst_seq (emitted_insts sa sb) s0 = OK t /\
    u.vs_memory = s0.vs_memory /\
    FLOOKUP u.vs_allocas sa.cs_next_id = SOME (b,64) /\ lo <= b /\
    (!aid entry. FLOOKUP s0.vs_allocas aid = SOME entry ==>
       FLOOKUP u.vs_allocas aid = SOME entry) /\
    (!aid a len. aid < sa.cs_next_id /\ FLOOKUP s0.vs_allocas aid = SOME (a,len) ==>
       regions_disjoint b 64 a len) /\
    (!name a len. local_region cenv es.scopes u name a len ==>
       regions_disjoint b 64 a len) /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s0) /\
    u.vs_labels = s0.vs_labels /\ wb_frame cenv es es sa s0 u /\
    (t with <|vs_vars := u.vs_vars; vs_memory := u.vs_memory|>) = u /\
    LENGTH u.vs_memory <= LENGTH t.vs_memory /\
    (!x. not_fresh_at sh x ==> lookup_var x t = lookup_var x u) /\
    (!a len. a + len <= b \/ b + 64 <= a ==>
       mem_bytes_at a len t.vs_memory = mem_bytes_at a len u.vs_memory) /\
    FLOOKUP G' p = SOME (b,64) /\ lookup_var p t = SOME (n2w b) /\
    op_taint tn' (Var p) = {} /\ b + 64 < dimword (:256) /\
    mem_word_at b t.vs_memory = 4w /\
    mem_bytes_at (b + 32) 4 t.vs_memory = TAKE 4 (Keccak_256_w64 bs) /\
    tn'.t_mem = tn0.t_mem DIFF {i | b <= i /\ i < b + 64} /\
    tn'.t_stor = tn0.t_stor /\ tn'.t_trans = tn0.t_trans /\ tn'.t_imm = tn0.t_imm /\
    (!x. not_fresh_at sa x ==> FLOOKUP G' x = FLOOKUP G0 x /\
       FLOOKUP tn'.t_var x = FLOOKUP tn0.t_var x) /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
       inst_seq_ptr F (DF H) lo ctx func PG G0 tn0 (emitted_insts sa sb) s0 G' tn' /\
       stmt_state_rel H ctx func cenv cx es u) ==>
    !H. valid_horizon cx st0 H es.storage_trace ==>
      vv_post H ctx func cenv cx
        (Builtin (BaseT (BytesT (Dynamic 4))) MethodId [Literal la l]) es sa sb s0
        es (Value (BytesV (TAKE 4 (Keccak_256_w64 bs))))
        (LocatedValue (BaseT (BytesT (Dynamic 4))) (base_ptr buf)) t /\
      vv_store_bound cx (BaseT (BytesT (Dynamic 4))) (BaseT (BytesT (Dynamic 4)))
        es (Value (BytesV (TAKE 4 (Keccak_256_w64 bs))))
        (LocatedValue (BaseT (BytesT (Dynamic 4))) (base_ptr buf)) t /\
      ghost_inv_at (DF H) lo d cenv cx es G' tn' t /\
      ptr_vv_ok cx (BaseT (BytesT (Dynamic 4)))
        (Value (BytesV (TAKE 4 (Keccak_256_w64 bs))))
        (LocatedValue (BaseT (BytesT (Dynamic 4))) (base_ptr buf)) es G' tn' t /\
      ptr_buf_ok cenv (Builtin (BaseT (BytesT (Dynamic 4))) MethodId [Literal la l])
        buf.buf_operand G' t /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G' tn') ==>
  !DF lo d ctx shadow_ctx PG func shadow_func cenv cx ty la l bs es.
    method_id_literal (Literal la l) = SOME bs ==>
    expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty
      (Builtin (BaseT (BytesT (Dynamic 4))) MethodId [Literal la l]) es /\
    expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty
      (Builtin (BaseT (BytesT (Dynamic 4))) MethodId [Literal la l]) es
Proof
  disch_then (mk_asm "endpoint" o SIMP_RULE (srw_ss())
    [LENGTH_TAKE, LENGTH_Keccak_256_w64, vfmConstantsTheory.word_size_def]) >>
  rpt gen_tac >> strip_tac >> conj_tac >>
  rw[expr_sim_full_def, expr_vv_sim_full_def] >>
  drule compile_expr_method_id_literal >>
  disch_then (qspecl_then [`cenv`, `ty`, `BaseT (BytesT (Dynamic 4))`, `sa`] assume_tac) >>
  gvs[lower_value_def, compile_literal_vv_def, comp_bind_def,
      unwrap_value_def, base_ptr_def, is_word_type_def, comp_return_def] >>
  pairarg_tac >>
  gvs[unwrap_value_def, is_word_type_def, comp_return_def] >>
  irule gas_outcome_full_mods_initial_domain >>
  simp[cj 5 vyperStorageTraceTheory.evaluate_storage_trace_frame,
       vyperStorageTraceTheory.storage_trace_frame_bind,
       vyperStorageTraceTheory.storage_trace_frame_read_result] >> strip_tac >>
  `32 + 32 * word_size (LENGTH (TAKE 4 (Keccak_256_w64 bs))) < dimword (:256)` by
    simp[LENGTH_TAKE, LENGTH_Keccak_256_w64, dimword_def,
         vfmConstantsTheory.word_size_def] >>
  drule literal_bytelike_full_run >>
  disch_then (qspecl_then [`DF`, `lo`, `d`, `PG`, `ctx`, `func`, `cenv`, `cx`, `st0`, `es`, `s0`, `G0`, `tn0`] mp_tac) >>
  (impl_tac >- (asm_x "endpoint" kall_tac >> simp[] >>
    gen_tac >> strip_tac >> first_x_assum drule >> simp[])) >> strip_tac >>
  fs[LENGTH_TAKE, LENGTH_Keccak_256_w64, vfmConstantsTheory.word_size_def] >>
  `!H. valid_horizon cx st0 H es.storage_trace ==>
      vv_post H ctx func cenv cx
        (Builtin (BaseT (BytesT (Dynamic 4))) MethodId [Literal la l]) es sa cs' s0
        es (Value (BytesV (TAKE 4 (Keccak_256_w64 bs))))
        (LocatedValue (BaseT (BytesT (Dynamic 4))) (base_ptr buf)) t /\
      vv_store_bound cx (BaseT (BytesT (Dynamic 4))) (BaseT (BytesT (Dynamic 4)))
        es (Value (BytesV (TAKE 4 (Keccak_256_w64 bs))))
        (LocatedValue (BaseT (BytesT (Dynamic 4))) (base_ptr buf)) t /\
      ghost_inv_at (DF H) lo d cenv cx es G' tn' t /\
      ptr_vv_ok cx (BaseT (BytesT (Dynamic 4)))
        (Value (BytesV (TAKE 4 (Keccak_256_w64 bs))))
        (LocatedValue (BaseT (BytesT (Dynamic 4))) (base_ptr buf)) es G' tn' t /\
      ptr_buf_ok cenv (Builtin (BaseT (BytesT (Dynamic 4))) MethodId [Literal la l])
        buf.buf_operand G' t /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G' tn'` by
    (simp[] >> asm "endpoint" MATCH_MP_TAC >> qexistsl_tac [`PG`, `u`, `b`, `sh`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  asm_x "endpoint" kall_tac >>
  `!st. eval_expr cx
    (Builtin (BaseT (BytesT (Dynamic 4))) MethodId [Literal la l]) st =
    (INL (Value (BytesV (TAKE 4 (Keccak_256_w64 bs)))),st)` by
    (gen_tac >> Cases_on `eval_expr cx
      (Builtin (BaseT (BytesT (Dynamic 4))) MethodId [Literal la l]) st` >>
     drule_all eval_expr_method_id_literal >> simp[]) >>
  irule gas_outcome_full_mods_pure >> (reverse conj_tac >- simp[]) >>
  qrefinel [`G'`, `es`, `_`,
    `t with vs_inst_idx := LENGTH cs'.cs_current_insts`, `tn'`] >>
  simp[bind_def, read_result_def, return_def] >>
  qx_gen_tac `H` >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> DALLOCA) (emitted_insts sa cs')` by
    (`compile_bytelike_literal (TAKE 4 (Keccak_256_w64 bs))
        (LENGTH (TAKE 4 (Keccak_256_w64 bs))) sa = (buf,cs')` by
       simp[LENGTH_TAKE, LENGTH_Keccak_256_w64] >>
     drule_then ACCEPT_TAC literalBufferOpcodeShapeTheory.literal_bytelike_emitted_non_dalloca) >>
  `(ctx_has_dalloca ctx ==>
    !pre i post u. emitted_insts sa cs' = pre ++ i::post /\
      run_inst_seq pre s0 = OK u ==> unitTransformDefs$dalloca_no_wrap i u /\
      (LENGTH u.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i u))` by
    (rpt strip_tac >> gvs[EVERY_APPEND, memSafeRunTheory.dalloca_no_wrap_non_dalloca]) >>
  drule_all literal_bytelike_counted_shape >> strip_tac >>
  drule_all bytelike_literal_shape >> strip_tac >>
  `emitted_insts sa cs' = mk_inst sa.cs_next_id ALLOCA [Lit 64w]
     [STRING #"%" (toString sa.cs_next_var)] :: rest` by
    (qpat_x_assum `cs'.cs_current_insts = _ ++ _ :: _`
       (fn th => simp[NoAsms, emitted_insts_def, th, DROP_PREFIX])) >>
  qpat_x_assum `cs'.cs_current_insts = _ ++ _ :: _` kall_tac >>
  drule_all fn_has_code_code >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel _ _ _ _ _ _ _ /\ _`
    (drule_then strip_assume_tac) >>
  `MEM (mk_inst sa.cs_next_id ALLOCA [Lit 64w]
     [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func)` by
    (qpat_assum `!i. MEM i (emitted_insts _ _) ==> _` irule >> simp[]) >>
  qpat_x_assum `emitted_insts _ _ = _ :: _` kall_tac >>
  `run_inst_seq_mem_ok (emitted_insts sa cs') s0 /\
   s0.vs_alloca_next <= t.vs_alloca_next` by
    (drule_at (Pat `stmt_state_rel _ _ _ _ _ _ _`) literal_bytelike_seq_mem >>
     disch_then (qspec_then `TAKE 4 (Keccak_256_w64 bs)` mp_tac) >>
     simp[LENGTH_TAKE, LENGTH_Keccak_256_w64,
          vfmConstantsTheory.word_size_def, dimword_def] >>
     disch_then drule_all >> simp[]) >>
  (conj_tac
   >- (`inst_seq_ptr F (DF H) lo ctx func PG G0 tn0
         (emitted_insts sa cs') s0 G' tn'` by
        (qpat_assum `!H. valid_horizon _ _ H _ ==> inst_seq_ptr F _ _ _ _ _ _ _ _ _ _ _ /\ _`
           (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
      drule_at (Pat `inst_seq_ptr F _ _ _ _ _ _ _ _ _ _ _`)
        (Q.INST [`retaint` |-> `F`] run_inst_seq_gas_origin_ptr_path) >>
      disch_then (qspec_then `gas_explicit_sites ctx shadow_ctx` mp_tac) >>
      simp[] >> disch_then irule >> simp[] >>
      qpat_assum `ctx_has_dalloca ctx ==> !pre i post u. _` mp_tac >> simp[])) >>
  `ghost_sites_placed ctx G' t` by
    (`inst_seq_ptr F (DF H) lo ctx func PG G0 tn0 (emitted_insts sa cs') s0 G' tn'` by
       (qpat_assum `!H. valid_horizon _ _ H _ ==> inst_seq_ptr F _ _ _ _ _ _ _ _ _ _ _ /\ _`
          (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
     `alloca_inv s0` by metis_tac[stateRelProjTheory.stmt_state_rel_local_ptrs_alloca] >>
     `EVERY (\i. i.inst_opcode <> PARAM) (emitted_insts sa cs')` by
       (`emitted_insts sa cs' = state_inst_suffix (LENGTH (state_insts sa)) cs'` by
          (fs[same_blocks_def, state_insts_def, all_blocks_def, emitted_insts_def,
              state_inst_suffix_def, FLAT_APPEND, rich_listTheory.DROP_APPEND, rich_listTheory.DROP_APPEND1]) >>
        pop_assum SUBST1_TAC >>
        mp_tac (Q.INST [`allow_params` |-> `F`, `P` |-> `\opc. opc <> PARAM`,
          `prefix_len` |-> `LENGTH (state_insts sa)`, `st` |-> `sa`,
          `bs` |-> `TAKE 4 (Keccak_256_w64 bs)`, `max_len` |-> `4`]
          ctorCallFreeValuesTheory.opcode_every_bytelike_literal) >>
        simp[state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL]) >>
     irule inst_seq_ptr_ghost_sites_placed >>
     qpat_assum `inst_seq_ptr F (DF H) lo ctx func PG G0 tn0 (emitted_insts sa cs') s0 G' tn'`
       (irule_at Any) >>
     simp[] >> fs[EVERY_MEM] >> rpt strip_tac >>
     first_x_assum drule >> simp[]) >>
  qpat_x_assum `!H. valid_horizon _ _ H _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (drule_then strip_assume_tac) >>
  `t.vs_current_bb = cs'.cs_current_bb` by
    (drule_at (Pat `EVERY _ _`) fragExecTheory.exec_block_run_inst_seq >>
     disch_then (qspecl_then [`s0`, `0`, `ctx`, `bb`] mp_tac) >>
     simp[]) >>
  `alloca_history func (t with vs_inst_idx := LENGTH cs'.cs_current_insts)` by
    (irule emitted_alloca_history >> simp[] >> qexistsl_tac [`emitted_insts sa cs'`, `s0`, `sa`] >>
     simp[] >> conj_tac
     >- metis_tac[stateRelProjTheory.stmt_state_rel_local_ptrs_alloca] >>
     fs[EVERY_MEM]) >>
  `ghost_inv_at (DF H) lo d cenv cx (es with gas_obs := []) G' tn'
      (t with vs_inst_idx := LENGTH cs'.cs_current_insts)` by
    (irule ghost_inv_at_exterior_frame >>
     qexistsl_tac [`G'`, `es`, `t`, `sa`, `tn'`] >>
     simp[NoAsms, lookup_var_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[expr_type_def, vv_location_def, is_bytestring_type_def, is_word_type_def,
       lowered_value_type_def, base_ptr_def] >>
  rpt conj_tac
  >>~- ([`expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ (* g *)`],
    `expr_post H ctx func cenv cx
       (Builtin (BaseT (BytesT (Dynamic 4))) MethodId [Literal la l]) es sa cs' s0 es
       (BytesV (TAKE 4 (Keccak_256_w64 bs))) (Var p) t` by
      (drule exprSimUnwrapPropsTheory.expr_post_of_vv_post_memory >>
       simp[base_ptr_def, is_word_type_def]) >>
    qpat_x_assum `expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
    POP_ASSUM_LIST (K ALL_TAC) >>
    simp[expr_post_def, stmt_state_rel_inst_idx,
         expr_val_rel_def, expr_val_at_def, expr_val_own_def, lookup_var_def,
         eval_operand_def, local_region_def, locals_kept_def,
         storage_well_formed_on_def, oneline vyperStorageBackendTheory.get_storage_def,
         get_storage_backend_def] >> strip_tac >> simp[] >>
    rpt conj_tac >> first_assum ACCEPT_TAC)
  >>~- ([`expr_store_bound _ _ _ _ _ (* g *)`],
    qpat_x_assum `vv_store_bound _ _ _ _ _ _ _` mp_tac >>
    simp[expr_store_bound_def, vv_store_bound_def, base_ptr_def,
         read_result_def, return_def, is_word_type_def])
  >>~- ([`ptr_val_ok _ _ _ _ _ _ _ (* g *)`],
    qpat_x_assum `ptr_vv_ok _ _ _ _ _ _ _ _` mp_tac >>
    simp[ptr_vv_ok_def, ptr_val_ok_def, ptr_mem_ok_def, base_ptr_def,
         is_word_type_def, read_result_def, return_def])
  >>~- ([`vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ (* g *)`],
    qpat_x_assum `vv_post H _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
    qpat_x_assum `buf.buf_operand = _` mp_tac >>
    POP_ASSUM_LIST (K ALL_TAC) >>
    simp[base_ptr_def, read_result_def, return_def, vv_post_def,
         vv_holds_def, vv_at_def, vv_own_def, vv_place_ptr_def, vv_storage_live_def,
         stmt_state_rel_inst_idx, expr_val_rel_def, expr_val_at_def,
         expr_val_own_def, local_region_def, locals_kept_def,
         storage_well_formed_on_def, oneline vyperStorageBackendTheory.get_storage_def,
         get_storage_backend_def] >> disch_then SUBST1_TAC >> strip_tac >> simp[] >>
    rpt conj_tac >> first_assum ACCEPT_TAC)
  >>~- ([`vv_store_bound _ _ _ _ _ _ _ (* g *)`],
    qpat_x_assum `vv_store_bound _ _ _ _ _ _ t` mp_tac >>
    simp[vv_store_bound_def, base_ptr_def, read_result_def, return_def])
  >>~- ([`ptr_vv_ok _ _ _ _ _ _ _ _ (* g *)`],
    qpat_x_assum `ptr_vv_ok _ _ _ _ _ _ _ t` mp_tac >>
    simp[ptr_vv_ok_def, ptr_mem_ok_def, base_ptr_def, read_result_def, return_def])
  >>~- ([`ctor_immutable_kept _ _ _ _ _ _ _ _ (* g *)`],
    simp_tac (srw_ss()) [ctor_immutable_kept_def] >>
    rpt gen_tac >> strip_tac >> conj_tac
    >- (qpat_assum `u.vs_memory = s0.vs_memory` (once_rewrite_tac o single o SYM) >>
        qpat_assum `!a len. _ ==> mem_bytes_at a len t.vs_memory = _` irule >>
        decide_tac) >>
    fs[]) >>
  qpat_assum `ptr_buf_ok _ _ _ _ t` mp_tac >>
  qpat_assum `buf.buf_operand = _` SUBST1_TAC >>
  simp[NoAsms, ptr_buf_ok_def]
QED
