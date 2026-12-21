(* The element suffix of a subscript into a mapping target on the joint
   line: the key's hash (for a bytestring key) and the slot computation
   after the index (subscript_tail_full, bodyFullTargetSubscript).

   TOP-LEVEL:
     target_mapping_tail_full -- subscript_tail_full when the base is a
       mapping *)
Theory bodyFullTargetMapping
Ancestors
  bodyInvSplit[qualified]
  bodyFullTargetSubscript bodyFullTargetDefs bodySimFull targetPlaceSim
  bodyFullTargetMappingFacts bodyFullTargetMappingKey bodyFullTargetMappingScratch
  bodyFullTargetMappingRep bodyFullTargetMappingRun bodyFullTargetMappingOutcome
  targetSubscriptMapping targetSubscriptSplit vyperStorageTrace
  gasOutcomeFull fragGasOriginPtr vyperStorageFootprint loweringPosts
  vyperTypeSystem vyperInterpreter vyperState
  bodyPtrDefs exprOperandVar exprLoweringProps compileEnv ptrDiscipline loweringStateRelDefs
  stmtLoweringMono vyperEvalExprPreservesScopesDom exprSimWordArgs
  bodyFullTargetMappingInput bodyInvCodeProps freshWrites
  bodyFullIfExpSourceTyping[qualified]

Theorem target_mapping_tail_full:
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  target_pre_mods mods cenv cx env (SubscriptTarget bt e) es /\
  type_place_target env bt = SOME (HashMapT kt vt) ==>
  subscript_tail_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cenv cx env bt e es
Proof
  strip_tac >> drule_then assume_tac contract_inv_cenv_modules >>
  simp[subscript_tail_full_def, GSYM IMP_DISJ_THM] >> rpt gen_tac >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid2.storage_trace)
     mid2.storage_trace` by fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon mid2.storage_trace` mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  drule_all target_mapping_linked_source_cut >> strip_tac >> gvs[] >>
  drule_all (REWRITE_RULE [GSYM IMP_DISJ_THM] target_mapping_compile_cut) >> strip_tac >>
  suspend "execution"
QED

Resume target_mapping_tail_full[execution]:
  qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon mid2.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `expr_body_pre_mods cenv.ce_modules cenv cx env e (mid1 with gas_obs := index_gas)` by
    (qpat_assum `target_pre_mods _ _ _ _ (SubscriptTarget bt e) es`
       (mp_tac o PURE_REWRITE_RULE [target_pre_mods_def, target_indices_pre_mods_def]) >>
     strip_tac >>
     qpat_assum `!st. expr_sim_inv_mods _ _ _ _ st ==> expr_body_pre_mods _ _ _ _ _ st`
       (qspec_then `mid1 with gas_obs := index_gas` mp_tac) >> simp[]) >>
  drule_all bodyFullIfExpSourceTypingTheory.ifexp_linked_read_typed >> strip_tac >>
  drule_all mapping_fitted_index_key_input >> strip_tac >>
  `local_ptrs_reserved cenv sm /\ local_ptrs_reserved cenv sn` by
    metis_tac[local_ptrs_reserved_next_var] >>
  `!x. bop = Var x ==> not_fresh_at sm x` by fs[target_post_def] >>
  `!x. iop = Var x \/ bop = Var x ==> not_fresh_at sn x` by
    metis_tac[compile_lower_value_var, not_fresh_at_mono] >>
  `op_taint tn2 bop = {}` by
    (Cases_on `bop` >> fs[op_taint_def, target_ptr_ok_def, ghost_kept_at_def] >>
     metis_tac[]) >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sn x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sn x)` by
    metis_tac[not_fresh_at_mono] >>
  `allocas_from lo t2 /\ lo <= t2.vs_alloca_next` by fs[ghost_inv_at_def] >>
  `!H. valid_horizon cx st0 H mid2.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid2 t2 /\
    ghost_inv_at (DF H) lo d cenv cx mid2 G2 tn2 t2` by
    (rpt strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- simp[]) >> strip_tac >> metis_tac[expr_post_state]) >>
  `?t HG tm.
    eval_operand slot t = SOME (hashmap_slot base_slot (encode_hashmap_key kt v)) /\
    op_taint tm slot = {} /\ op_prov HG slot = NONE /\
    (!x. slot = Var x ==> not_fresh_at sb x) /\
    (!x. not_fresh_at sn x ==> lookup_var x t = lookup_var x t2 /\
      FLOOKUP HG x = FLOOKUP G2 x /\ op_taint tm (Var x) = op_taint tn2 (Var x)) /\
    wb_frame cenv mid2 mid2 sn t2 t /\ pure_frame cenv func mid2 sn t2 t /\
    ghost_kept_at lo cenv mid2 sn G2 tn2 t2 HG tm /\
    t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    alloca_history func t /\ allocas_from lo t /\
    t2.vs_alloca_next <= t.vs_alloca_next /\
    ctor_immutable_kept lo [] cenv cx t2 tn2 t tm /\
    (ghost_sites_placed ctx G2 t2 ==> ghost_sites_placed ctx HG t) /\
    (!H. valid_horizon cx st0 H mid2.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (t2,G2,tn2) [] (OK t,HG,tm) /\
      stmt_state_rel H ctx func cenv cx mid2 t /\
      ghost_inv_at (DF H) lo d cenv cx mid2 HG tm t)` by
    (qspecl_then [`iop`, `storage_trace_horizon mid2.storage_trace`]
       ho_match_mp_tac (Q.GENL [`key`, `H0`] mapping_suffix_full_run_kept) >>
     simp[] >> first_assum ACCEPT_TAC) >>
  suspend "frames"
QED

Resume target_mapping_tail_full[frames]:
  `sa.cs_next_id <= sm.cs_next_id /\ sm.cs_next_id <= sn.cs_next_id` by
    (mp_tac (Q.SPECL [`bt`, `cenv`, `sa`] ci_mono_compile_get_target_ptr) >>
     mp_tac (Q.SPECL [`cenv`, `expr_type e`, `e`, `sm`] ci_mono_lower_value_compile_expr) >>
     simp[ci_mono_def]) >>
  `MAP FDOM es.scopes = MAP FDOM mid1.scopes /\
   MAP FDOM mid1.scopes = MAP FDOM mid2.scopes` by
    (conj_tac
     >- (drule eval_base_place_preserves_scopes_dom >> simp[]) >>
     metis_tac[exprSimIfExpTheory.ifexp_root_condition_scopes]) >>
  `valid_horizon cx st0 (storage_trace_horizon mid2.storage_trace) mid1.storage_trace` by
    (qsuff_tac `valid_horizon cx st0 (storage_trace_horizon mid2.storage_trace)
       (mid1 with gas_obs := index_gas).storage_trace` >- simp[] >>
     irule (INST_TYPE [Type.alpha |-> ``:value``] valid_horizon_frame) >>
     qexistsl_tac [`vyperState$bind (eval_expr cx e) (read_result cx)`, `INL v`, `mid2`] >>
     simp[] >> irule storage_trace_frame_bind >>
     simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
  `valid_horizon cx st0 (storage_trace_horizon mid2.storage_trace) es.storage_trace` by
    (qsuff_tac `valid_horizon cx st0 (storage_trace_horizon mid2.storage_trace)
       (es with gas_obs := base_gas).storage_trace` >- simp[] >>
     irule (INST_TYPE [Type.alpha |-> ``:eval_result``] valid_horizon_frame) >>
     qexistsl_tac [`eval_base_place cx bt`, `INL (HashMapRef tr base_slot kt vt)`, `mid1`] >>
     simp[evaluate_storage_trace_frame]) >>
  `wb_frame cenv es mid1 sa s0 t1 /\
   wb_frame cenv mid1 mid2 sm t1 t2 /\
   stmt_state_rel (storage_trace_horizon mid2.storage_trace) ctx func cenv cx es s0` by
    (conj_tac >-
       (qpat_assum `target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
          (strip_assume_tac o PURE_REWRITE_RULE [target_post_def]) >>
        PURE_REWRITE_TAC [wb_frame_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     conj_tac >- (drule expr_post_frame >> simp[]) >>
     qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       (qspec_then `storage_trace_horizon mid2.storage_trace` mp_tac) >>
     simp[]) >>
  `wb_frame cenv es mid2 sa s0 t2 /\
   ghost_kept_at lo cenv es sa G0 tn0 s0 G2 tn2` by
    (irule (INST_TYPE [Type.beta |-> ``:256``] mapping_suffix_frames_join) >> simp[] >>
     conj_tac >- (qexistsl_tac [`storage_trace_horizon mid2.storage_trace`, `ctx`, `cx`, `func`] >> simp[]) >>
     qexistsl_tac [`G1`, `mid1`, `t1`, `sm`, `tn1`] >> simp[]) >>
  `wb_frame cenv es mid2 sa s0 t /\
   ghost_kept_at lo cenv es sa G0 tn0 s0 HG tm` by
    (irule (INST_TYPE [Type.beta |-> ``:256``] mapping_suffix_frames_join) >> simp[] >>
     conj_tac >- (qexistsl_tac [`storage_trace_horizon mid2.storage_trace`, `ctx`, `cx`, `func`] >> simp[]) >>
     qexistsl_tac [`G2`, `mid2`, `t2`, `sn`, `tn2`] >> simp[] >>
     metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  suspend "outcome"
QED

Resume target_mapping_tail_full[outcome]:
  Cases_on `extend_place cx (HashMapRef tr base_slot kt vt)
    (ValueSubscript v) mid2` >> rename1 `extend_place _ _ _ _ = (res,ee)` >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
     valid_horizon cx st0 H mid2.storage_trace` by
    metis_tac[valid_horizon_frame, storage_trace_frame_extend_place] >>
  `s0.vs_alloca_next <= t.vs_alloca_next` by decide_tac >>
  qpat_x_assum `r = _` SUBST_ALL_TAC >>
  `ctor_immutable_kept lo
      (vyperSubscriptOverlap$expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
      cenv cx s0 tn0 t tm` by
    (drule_all_then (ACCEPT_TAC o REWRITE_RULE [listTheory.APPEND_NIL]) ctor_immutable_kept_append) >>
  `ghost_sites_placed ctx HG t` by res_tac >>
  irule mapping_extension_full_outcome >>
  simp[] >> qexistsl_tac [`HG`, `t`, `tm`] >>
  simp[] >> rpt strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> _` drule >>
  strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _` drule >>
  qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _` drule >>
  rpt strip_tac >> fs[expr_post_def]
QED

Finalise target_mapping_tail_full
