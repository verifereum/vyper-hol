(* Body-aware MakeArray integration over the counted widened-child loops. *)
Theory exprSimAggregateBodyCase
Ancestors
  valueInfMemory[qualified] vyperTyping[qualified]
  exprSimAggregateBodyLoops exprSimAggregatesAllocCounted exprSimAggregateLoops exprSimAlloc
  exprSimAggregateBodySource exprSimAggregateBodyAlloc stmtSimDeclCompose
  exprSimAggregateLayout exprSimAggregateSource exprSimAggregateChildren
  exprSimHyps exprSimHypsDefs exprSimDefs exprSimSource exprSimProps
  loweringPosts exprLoweringProps exprLowering compileEnv
  aggregateCountedOutcome gasOutcome gasSummary gasContext fragGasMode fragGasPath fragGasSeq fragExec
  vyperInterpreter vyperState vyperTypeSystem valueEncoding valueEncodingDefs
  loweringStateRelDefs gasStorage vyperStorageTrace vyperStorageFootprint

Theorem compile_make_array_body_value_owned_full_exit[local]:
  !ctx func cenv cx ann et bd args env ty es sa vv sb s0 st0.
    exprs_case F ctx func cenv cx args /\
    acyclic_struct_metadata cenv.ce_struct_fields /\
    expr_body_pre cenv cx env (Builtin ann (MakeArray (SOME et) bd) args) es /\ compile_expr cenv ty (Builtin ann (MakeArray (SOME et) bd) args) sa = (vv,sb) /\
    fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
    local_ptrs_reserved cenv sa /\
    gas_admissible (eval_expr cx (Builtin ann (MakeArray (SOME et) bd) args)) expr_vv_res_ok es /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
       stmt_state_rel H ctx func cenv cx es s0 /\
       storage_well_formed_on cx es (FST H)) /\ ~s0.vs_halted /\
    s0.vs_current_bb = sa.cs_current_bb /\
    s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_expr cx (Builtin ann (MakeArray (SOME et) bd) args)) (es,s0)
      (\H res ee s. ?rv. res = INL rv /\
        vv_post H ctx func cenv cx (Builtin ann (MakeArray (SOME et) bd) args) es sa sb s0 ee rv vv s /\
        (!v. rv = Value v ==> vv_own cenv cx (expr_type (Builtin ann (MakeArray (SOME et) bd) args)) sa sb ee rv vv s) /\
        s.vs_current_bb = sb.cs_current_bb /\
        s.vs_inst_idx = LENGTH sb.cs_current_insts)
      (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)
Proof
  rpt gen_tac >> simp[LET_THM] >> strip_tac >>
  reverse (Cases_on `storage_trace_domain cx st0 es.storage_trace`)
  >- (rewrite_tac[gas_outcome_def] >> qexists_tac `[]` >> disj1_tac >>
      irule gas_bad_storage_at_initial >> simp[evaluate_storage_trace_frame]) >>
  `?H0. valid_horizon cx st0 H0 es.storage_trace` by
    (qexists_tac `storage_trace_horizon es.storage_trace` >>
     fs[storage_trace_domain_def]) >>
  rename1 `MakeArray (SOME et) bnd` >>
  drule compile_array_literal_inv >> strip_tac >>
  drule make_array_evaluated_layout >> strip_tac >> gvs[] >>
  `ci_mono sa sm /\ ci_mono sm sb` by
    metis_tac[ci_mono_compile_alloc_buffer, ci_mono_compile_make_array_cfn,
              compile_expr_ci_mono, pairTheory.SND] >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func` by
    metis_tac[fn_has_code_split, ci_mono_def] >>
  `expr_sim_inv cenv cx env es` by fs[expr_body_pre_def] >>
  `type_memory_bytes cenv (ArrayT et bnd) < dimword (:256)` by
    (drule expr_body_pre_copy_ok >>
     simp[vyperASTTheory.expr_type_def, is_word_type_def] >>
     gvs[wordsTheory.dimword_def]) >>
  `!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func cenv cx es s0` by
    (gen_tac >> strip_tac >>
     qpat_x_assum `!H. valid_horizon _ _ H _ ==> _ /\ _`
       (drule_then (ACCEPT_TAC o cj 1))) >>
  drule buffer_alloc_counted_horizons >>
  disch_then (drule_at (Pat `fn_has_code sa sm func`)) >>
  disch_then (drule_at (Pat `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `valid_horizon _ _ H0 _`)) >>
  simp[] >> strip_tac >>
  `!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func cenv cx es t /\ storage_well_formed_on cx es (FST H)` by
    (gen_tac >> strip_tac >> conj_tac
     >- (qpat_x_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ t`
           (drule_then ACCEPT_TAC)) >>
     qpat_x_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ s0 /\ storage_well_formed_on _ _ (FST H)`
       (drule_then (ACCEPT_TAC o cj 2))) >>
  `!e st. MEM e args /\ expr_sim_inv cenv cx env st ==>
     expr_body_pre cenv cx env e st` by
    (rpt strip_tac >> irule expr_body_pre_builtin_arg >>
     conj_tac >- simp[] >>
     qexistsl_tac [`ArrayT et bnd`, `args`, `MakeArray (SOME et) bnd`, `es`] >> simp[]) >>
  `cenv.ce_is_ctor ==> !src name itv iv io.
    (src = cenv.ce_module \/ IS_SOME (ALOOKUP cenv.ce_modules src)) /\
    FLOOKUP cenv.ce_module_vars (src,name) = SOME (ImmutableLoc io) /\
    FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
      | SOME imms => get_source_immutables src imms) name = SOME (itv,iv) ==>
    regions_disjoint io (type_memory_size itv) b
      ((if (case bnd of Fixed _ => F | Dynamic _ => T) then 32 else 0) +
       LENGTH args * type_memory_size tv)` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ t /\ storage_well_formed_on _ _ (FST H)`
       (qspec_then `H0` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     drule (INST_TYPE [alpha |-> ``:256``, beta |-> ``:256``]
       aggregate_body_alloc_immutable_prefix_source) >>
     disch_then (drule_at (Pat `fn_has_code sa sm func`)) >>
     disch_then (drule_at (Pat `stmt_state_rel H0 _ _ _ _ _ t`)) >>
     disch_then (qspec_then
       `((if (case bnd of Fixed _ => F | Dynamic _ => T) then 32 else 0) +
         LENGTH args * type_memory_size tv)` mp_tac) >>
     gvs[] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
  qpat_x_assum `compile_make_array _ _ _ _ _ _ _ _ = _` mp_tac >>
  asm_rewrite_tac[] >> strip_tac >>
  drule aggregate_body_make_array_full_exit_sim >>
  disch_then (drule_at (Pat `evaluate_type _ et = _`)) >>
  disch_then (drule_at (Pat `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ t /\ storage_well_formed_on _ _ (FST H)`)) >>
  disch_then (qspec_then `env` mp_tac) >> simp[] >>
  disch_then (drule_at (Pat `compile_make_array _ _ _ _ _ _ _ _ = _`)) >>
  disch_then (qspecl_then [`inst`, `b`, `type_memory_bytes cenv (ArrayT et bnd)`] mp_tac) >>
  simp[] >> (impl_tac >- metis_tac[arithmeticTheory.ADD_COMM]) >> strip_tac >>
  `compatible_bound bnd (LENGTH args)` by
    fs[expr_body_pre_def, well_typed_expr_def, well_typed_builtin_app_def] >>
  `eval_expr cx (Builtin (ArrayT et bnd) (MakeArray (SOME et) bnd) args) =
    bind (eval_exprs cx args) (return o (\vs. Value (ArrayV (make_array_value tv bnd vs))))` by
    (simp[FUN_EQ_THM] >> gen_tac >> Cases_on `eval_exprs cx args x'` >>
     qpat_x_assum `evaluate_type _ (ArrayT _ _) = _` kall_tac >>
     drule_at (Pat `eval_exprs _ _ _ = _`) aggregate_eval_make_array >>
     disch_then (drule_at (Pat `evaluate_type _ et = _`)) >>
     simp[bind_def, return_def] >> Cases_on `q` >> simp[]) >>
  irule gas_outcome_zero_prefix >> goal_assum (drule_at Any) >> gvs[] >>
  irule gas_outcome_map_source_run >> goal_assum (drule_at Any) >>
  conj_tac >- (simp[] >> rpt strip_tac >> gvs[halt_exit_def]) >>
  simp[] >> rpt strip_tac >> gvs[] >>
  conj_tac >- suspend "array_post" >> suspend "array_owned"
QED

Resume compile_make_array_body_value_owned_full_exit[array_post]:
  qmatch_goalsub_abbrev_tac `vv_post H _ _ _ _ e` >>
  `ArrayT et bnd = expr_type e` by
    simp[Abbr `e`, vyperASTTheory.expr_type_def] >>
  pop_assum SUBST1_TAC >> irule buffer_loop_memory_vv_post >>
  simp[Abbr `e`, vyperASTTheory.expr_type_def, post_value_type_def, is_word_type_def,
       contextTheory.mk_ptr_def] >>
  conj_tac
  >- (strip_tac >>
      qpat_x_assum `EVERY _ args ==> _` drule >> strip_tac >>
      drule_all buffer_alloc_code >> strip_tac >>
      `FLOOKUP t'.vs_allocas sa.cs_next_id = SOME (b,type_memory_bytes cenv (ArrayT et bnd))` by metis_tac[] >>
      irule aggregate_pure_frame_buffer >>
      qpat_assum `MEM (mk_inst sa.cs_next_id ALLOCA _ _) _` (irule_at Any) >>
      qpat_assum `FLOOKUP t'.vs_allocas _ = SOME (b,_)` (irule_at Any) >>
      qexistsl_tac [`t`, `sm`] >>
      simp[] >> conj_tac
      >- (rpt strip_tac >>
          qpat_x_assum `!name lo sz. local_region _ _ s0 _ _ _ ==> _` irule >>
          qexists_tac `n` >> simp[]) >>
      gvs[]) >>
  qexistsl_tac [`b`, `sm`, `type_memory_bytes cenv (ArrayT et bnd)`, `t`] >>
  simp[venomStateTheory.eval_operand_def] >>
  conj_tac >- (rpt strip_tac >>
    `FLOOKUP t'.vs_allocas inst.inst_id = SOME (b,type_memory_bytes cenv (ArrayT et bnd))` by metis_tac[] >>
    drule_at (Pat `local_region _ _ _ _ _ _`)
      (INST_TYPE [alpha |-> ``:256``, beta |-> ``:256``] aggregate_alloca_slice_excludes_local) >>
    disch_then (qspecl_then [`x`, `0`, `type_memory_bytes cenv (ArrayT et bnd)`] mp_tac) >>
    disch_then (drule_at (Pat `MEM _ _`)) >> simp[] >>
    disch_then (drule_at (Pat `stmt_state_rel H _ _ _ _ _ _`)) >> simp[]) >>
  conj_tac >- metis_tac[] >>
  conj_tac >- (rpt strip_tac >> first_x_assum irule >> simp[] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
  `val_in_memory (ArrayTV tv bnd) (ArrayV (make_array_value tv bnd vs)) b t'.vs_memory` by
    (`LENGTH vs = LENGTH args` by (drule eval_exprs_length >> simp[]) >>
     Cases_on `bnd` >> gvs[vyperValueTheory.compatible_bound_def]
     >- (irule exprSimAggregateEncodingTheory.fixed_array_from_dense >> simp[]) >>
     simp[vyperValueTheory.make_array_value_def, valueEncodingDefsTheory.val_in_memory_def]) >>
  `val_wf (ArrayTV tv bnd) (ArrayV (make_array_value tv bnd vs))` by
    (`eval_expr cx (Builtin (ArrayT et bnd) (MakeArray (SOME et) bnd) args)
      (es with gas_obs := gs) = (INL (Value (ArrayV (make_array_value tv bnd vs))),ee)` by
       simp[bind_def, return_def] >>
     irule aggregate_materialised_child_wf >>
     conj_tac >-
       (irule valueInfMemoryTheory.evaluated_typed_memory_no_inf >>
        rpt conj_tac >- metis_tac[]
        >- (irule aggregate_materialised_child_typed >>
            goal_assum (drule_at Any) >>
            simp[expr_body_pre_gas_obs, vyperASTTheory.expr_type_def, read_result_def, return_def] >>
            goal_assum (drule_at Any)) >>
        metis_tac[]) >>
     goal_assum (drule_at Any) >>
     simp[expr_body_pre_gas_obs, vyperASTTheory.expr_type_def, read_result_def, return_def] >>
     goal_assum (drule_at Any)) >>
  conj_tac >- (drule val_footprint_le >>
    `type_memory_bytes cenv (ArrayT et bnd) = type_memory_size (ArrayTV tv bnd)` by
       metis_tac[expr_sim_inv_memory_size] >> simp[]) >>
  simp[]
QED

Resume compile_make_array_body_value_owned_full_exit[array_owned]:
  `val_in_memory (ArrayTV tv bnd) (ArrayV (make_array_value tv bnd vs)) b t'.vs_memory` by
    (`LENGTH vs = LENGTH args` by (drule eval_exprs_length >> simp[]) >>
     Cases_on `bnd` >> gvs[vyperValueTheory.compatible_bound_def]
     >- (irule exprSimAggregateEncodingTheory.fixed_array_from_dense >> simp[]) >>
     simp[vyperValueTheory.make_array_value_def, valueEncodingDefsTheory.val_in_memory_def]) >>
  `val_wf (ArrayTV tv bnd) (ArrayV (make_array_value tv bnd vs))` by
    (`eval_expr cx (Builtin (ArrayT et bnd) (MakeArray (SOME et) bnd) args)
      (es with gas_obs := gs) = (INL (Value (ArrayV (make_array_value tv bnd vs))),ee)` by
       simp[bind_def, return_def] >>
     irule aggregate_materialised_child_wf >>
     conj_tac >-
       (irule valueInfMemoryTheory.evaluated_typed_memory_no_inf >>
        rpt conj_tac >- metis_tac[]
        >- (irule aggregate_materialised_child_typed >>
            goal_assum (drule_at Any) >>
            simp[expr_body_pre_gas_obs, vyperASTTheory.expr_type_def, read_result_def, return_def] >>
            goal_assum (drule_at Any)) >>
        metis_tac[]) >>
     goal_assum (drule_at Any) >>
     simp[expr_body_pre_gas_obs, vyperASTTheory.expr_type_def, read_result_def, return_def] >>
     goal_assum (drule_at Any)) >>
  `val_footprint (ArrayTV tv bnd) (ArrayV (make_array_value tv bnd vs)) <=
     type_memory_bytes cenv (ArrayT et bnd)` by
    (drule val_footprint_le >>
     `type_memory_bytes cenv (ArrayT et bnd) = type_memory_size (ArrayTV tv bnd)` by
       metis_tac[expr_sim_inv_memory_size] >> simp[]) >>
  `FLOOKUP t'.vs_allocas inst.inst_id =
     SOME (b,type_memory_bytes cenv (ArrayT et bnd))` by metis_tac[] >>
  `!n lb lsz. local_region cenv ee.scopes t' n lb lsz ==>
     b + type_memory_bytes cenv (ArrayT et bnd) <= lb \/ lb + lsz <= b` by
    (rpt strip_tac >>
     drule_at (Pat `local_region _ _ _ _ _ _`) (INST_TYPE [alpha |-> ``:256``, beta |-> ``:256``] aggregate_alloca_slice_excludes_local) >>
     disch_then (qspecl_then [`x`, `0`, `type_memory_bytes cenv (ArrayT et bnd)`] mp_tac) >>
     disch_then (drule_at (Pat `MEM _ _`)) >> simp[] >>
     disch_then (drule_at (Pat `stmt_state_rel H _ _ _ _ _ _`)) >> simp[]) >>
  simp[vv_own_def, read_result_def, return_def,
       contextTheory.mk_ptr_def, venomStateTheory.eval_operand_def] >>
  rpt strip_tac >> gvs[vyperASTTheory.expr_type_def] >>
  qexists_tac `n2w b` >> conj_tac >- metis_tac[] >>
  disj1_tac >>
  qexistsl_tac [`inst.inst_id`, `b`, `type_memory_bytes cenv (ArrayT et bnd)`] >>
  gvs[ci_mono_def, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
  first_assum MATCH_ACCEPT_TAC
QED

Finalise compile_make_array_body_value_owned_full_exit[local]

Theorem compile_make_array_body_value_owned:
  !ctx func cenv cx ann et bd args env ty es sa vv sb s0 st0.
    exprs_case F ctx func cenv cx args /\
    acyclic_struct_metadata cenv.ce_struct_fields /\
    expr_body_pre cenv cx env (Builtin ann (MakeArray (SOME et) bd) args) es /\ compile_expr cenv ty (Builtin ann (MakeArray (SOME et) bd) args) sa = (vv,sb) /\
    fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
    local_ptrs_reserved cenv sa /\
    gas_admissible (eval_expr cx (Builtin ann (MakeArray (SOME et) bd) args)) expr_vv_res_ok es /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
       stmt_state_rel H ctx func cenv cx es s0 /\
       storage_well_formed_on cx es (FST H)) /\ ~s0.vs_halted /\
    s0.vs_current_bb = sa.cs_current_bb /\
    s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_expr cx (Builtin ann (MakeArray (SOME et) bd) args)) (es,s0)
      (\H res ee s. ?rv. res = INL rv /\
        vv_post H ctx func cenv cx (Builtin ann (MakeArray (SOME et) bd) args) es sa sb s0 ee rv vv s /\
        (!v. rv = Value v ==> vv_own cenv cx (expr_type (Builtin ann (MakeArray (SOME et) bd) args)) sa sb ee rv vv s) /\
        s.vs_current_bb = sb.cs_current_bb /\
        s.vs_inst_idx = LENGTH sb.cs_current_insts)
      (\H res ee r. expr_exit res r)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all compile_make_array_body_value_owned_full_exit >> strip_tac >>
  irule aggregate_tuple_gas_outcome_mono >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem compile_make_array_body_vv_case:
  !ctx func cenv cx ann topt bnd args.
    exprs_case F ctx func cenv cx args /\
    acyclic_struct_metadata cenv.ce_struct_fields ==>
    expr_vv_case F ctx func cenv cx (Builtin ann (MakeArray topt bnd) args)
Proof
  rpt gen_tac >> strip_tac >>
  simp[expr_vv_case_def, expr_vv_sim_def] >> rpt gen_tac >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  reverse (Cases_on `storage_trace_domain cx st0 es.storage_trace`)
  >- (rewrite_tac[gas_outcome_def] >> qexists_tac `[]` >> disj1_tac >>
      irule gas_bad_storage_at_initial >> simp[evaluate_storage_trace_frame]) >>
  `?H0. valid_horizon cx st0 H0 es.storage_trace` by
    (qexists_tac `storage_trace_horizon es.storage_trace` >>
     fs[storage_trace_domain_def]) >>
  Cases_on `topt`
  >- (drule compile_tuple_literal_inv >> strip_tac >>
      drule make_tuple_evaluated_layout >> strip_tac >>
      qpat_assum `ann = _` (fn th =>
        qpat_x_assum `compile_alloc_buffer _ _ = _`
          (assume_tac o SIMP_RULE (srw_ss()) [th, tuple_literal_types_def]) >>
        qpat_x_assum `compile_make_tuple _ _ _ _ _ _ _ = _`
          (assume_tac o SIMP_RULE (srw_ss()) [th, tuple_literal_types_def])) >>
      `ci_mono sa sm /\ ci_mono sm sb` by
        metis_tac[ci_mono_compile_alloc_buffer, ci_mono_compile_make_tuple_cfn,
                  compile_expr_ci_mono, pairTheory.SND] >>
      `fn_has_code sa sm func /\ fn_has_code sm sb func` by
        metis_tac[fn_has_code_split, ci_mono_def] >>
      `expr_sim_inv cenv cx env es` by fs[expr_body_pre_def] >>
      `type_memory_size_list tvs < dimword (:256)` by
        (drule expr_body_pre_copy_ok >>
         simp[vyperASTTheory.expr_type_def, is_word_type_def] >>
         disch_then (qspec_then `TupleTV tvs` mp_tac) >>
         gvs[valueEncodingTheory.type_memory_size_def,
             wordsTheory.dimword_def]) >>
      `!H. valid_horizon cx st0 H es.storage_trace ==>
         stmt_state_rel H ctx func cenv cx es s0` by
        (gen_tac >> strip_tac >>
         qpat_x_assum `!H. valid_horizon _ _ H _ ==> _ /\ _`
           (drule_then (ACCEPT_TAC o cj 1))) >>
      drule buffer_alloc_counted_horizons >>
      disch_then (drule_at (Pat `fn_has_code sa sm func`)) >>
      disch_then (drule_at (Pat `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ _`)) >>
      disch_then (drule_at (Pat `valid_horizon _ _ H0 _`)) >>
      simp[] >> strip_tac >>
      `!H. valid_horizon cx st0 H es.storage_trace ==>
         stmt_state_rel H ctx func cenv cx es t /\ storage_well_formed_on cx es (FST H)` by
        (gen_tac >> strip_tac >> conj_tac
         >- (qpat_x_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ t`
               (drule_then ACCEPT_TAC)) >>
         qpat_x_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ s0 /\ storage_well_formed_on _ _ (FST H)`
           (drule_then (ACCEPT_TAC o cj 2))) >>
      `!e st. MEM e args /\ expr_sim_inv cenv cx env st ==>
         expr_body_pre cenv cx env e st /\ (F ==> int_calls_expr e = [])` by
        (rpt strip_tac >> irule expr_body_pre_builtin_arg >>
         conj_tac >- simp[] >> qexistsl_tac [`ann`, `args`, `MakeArray NONE bnd`, `es`] >> simp[]) >>
      `cenv.ce_is_ctor ==> !src name itv iv io.
        (src = cenv.ce_module \/ IS_SOME (ALOOKUP cenv.ce_modules src)) /\
        FLOOKUP cenv.ce_module_vars (src,name) = SOME (ImmutableLoc io) /\
        FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
          | SOME imms => get_source_immutables src imms) name = SOME (itv,iv) ==>
        regions_disjoint io (type_memory_size itv) b (type_memory_size_list tvs)` by
        (qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ t /\ storage_well_formed_on _ _ (FST H)`
           (qspec_then `H0` mp_tac) >>
         (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
         drule (INST_TYPE [alpha |-> ``:256``, beta |-> ``:256``]
           aggregate_body_alloc_immutable_prefix_source) >>
         disch_then (drule_at (Pat `fn_has_code sa sm func`)) >>
         disch_then (drule_at (Pat `stmt_state_rel H0 _ _ _ _ _ t`)) >>
         disch_then (qspec_then `type_memory_size_list tvs` mp_tac) >>
         gvs[] >> metis_tac[]) >>
      qpat_x_assum `compile_make_tuple _ _ _ _ _ _ _ = _` mp_tac >>
      asm_rewrite_tac[] >> strip_tac >>
      drule aggregate_body_make_tuple_fits_full_exit_sim >>
      disch_then (drule_at (Pat `LIST_REL _ _ _`)) >>
      disch_then (drule_at (Pat `OPT_MMAP _ _ = _`)) >>
      disch_then (drule_at (Pat `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ t /\ storage_well_formed_on _ _ (FST H)`)) >>
      disch_then (qspec_then `env` mp_tac) >> simp[] >>
      disch_then (qspecl_then [`inst`, `b`, `type_memory_size_list tvs`] mp_tac) >>
      simp[] >> (impl_tac >- metis_tac[]) >> strip_tac >>
      `compatible_bound bnd (LENGTH args)` by
        fs[expr_body_pre_def, well_typed_expr_def, well_typed_builtin_app_def,
           vyperValueTheory.compatible_bound_def] >>
      `eval_expr cx (Builtin ann (MakeArray NONE bnd) args) =
       bind (eval_exprs cx args) (return o (\vs. Value (ArrayV (TupleV vs))))` by
        (simp[FUN_EQ_THM] >> gen_tac >>
         Cases_on `eval_exprs cx args x'` >>
         drule aggregate_eval_make_tuple >> simp[bind_def, return_def] >>
         disch_then drule >> Cases_on `q` >> simp[]) >>
      irule gas_outcome_zero_prefix >> goal_assum (drule_at Any) >>
      gvs[] >>
      irule gas_outcome_map_source_run >> goal_assum (drule_at Any) >>
      conj_tac >- (simp[] >> rpt strip_tac >> gvs[halt_exit_def]) >>
      simp[] >> rpt strip_tac >> gvs[] >> suspend "tuple_post")
  >> suspend "array_case"
QED

Resume compile_make_array_body_vv_case[tuple_post]:
  qmatch_goalsub_abbrev_tac `vv_post H _ _ _ _ e` >>
  `TupleT tys = expr_type e` by
    simp[Abbr `e`, vyperASTTheory.expr_type_def] >>
  pop_assum SUBST1_TAC >> irule buffer_loop_memory_vv_post >>
  simp[Abbr `e`, vyperASTTheory.expr_type_def, post_value_type_def, is_word_type_def,
       contextTheory.mk_ptr_def] >>
  conj_tac
  >- (strip_tac >>
      qpat_x_assum `EVERY _ args ==> _` drule >> strip_tac >>
      drule_all buffer_alloc_code >> strip_tac >>
      `FLOOKUP t'.vs_allocas sa.cs_next_id = SOME (b,type_memory_size_list tvs)` by metis_tac[] >>
      irule aggregate_pure_frame_buffer >>
      qpat_assum `MEM (mk_inst sa.cs_next_id ALLOCA _ _) _` (irule_at Any) >>
      qpat_assum `FLOOKUP t'.vs_allocas _ = SOME (b,_)` (irule_at Any) >>
      qexistsl_tac [`t`, `sm`] >>
      simp[] >> conj_tac
      >- (rpt strip_tac >>
          qpat_x_assum `!name lo sz. local_region _ _ s0 _ _ _ ==> _` irule >>
          qexists_tac `n` >> simp[]) >>
      gvs[]) >>
  qexistsl_tac [`b`, `sm`, `type_memory_size_list tvs`, `t`] >>
  simp[venomStateTheory.eval_operand_def, valueEncodingDefsTheory.val_in_memory_def] >>
  conj_tac >- (rpt strip_tac >>
    `FLOOKUP t'.vs_allocas inst.inst_id = SOME (b,type_memory_size_list tvs)` by metis_tac[] >>
    drule_at (Pat `local_region _ _ _ _ _ _`)
      (INST_TYPE [alpha |-> ``:256``, beta |-> ``:256``] aggregate_alloca_slice_excludes_local) >>
    disch_then (qspecl_then [`x`, `0`, `type_memory_size_list tvs`] mp_tac) >>
    disch_then (drule_at (Pat `MEM _ _`)) >> simp[] >>
    disch_then (drule_at (Pat `stmt_state_rel H _ _ _ _ _ _`)) >> simp[]) >>
  conj_tac >- metis_tac[] >>
  conj_tac >- (rpt strip_tac >> first_x_assum irule >> simp[] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
  `val_in_memory (TupleTV tvs) (ArrayV (TupleV vs)) b t'.vs_memory` by
    simp[valueEncodingDefsTheory.val_in_memory_def] >>
  `val_wf (TupleTV tvs) (ArrayV (TupleV vs))` suffices_by
    (strip_tac >> simp[] >> drule val_footprint_le >>
     simp[valueEncodingTheory.type_memory_size_def]) >>
  `eval_expr cx (Builtin (TupleT tys) (MakeArray NONE bnd) args)
    (es with gas_obs := gs) = (INL (Value (ArrayV (TupleV vs))),ee)` by
    simp[bind_def, return_def] >>
  irule aggregate_materialised_child_wf >>
     conj_tac >-
       (irule valueInfMemoryTheory.evaluated_typed_memory_no_inf >>
        rpt conj_tac >- metis_tac[]
        >- (irule aggregate_materialised_child_typed >>
            goal_assum (drule_at Any) >>
  simp[expr_body_pre_gas_obs, vyperASTTheory.expr_type_def, read_result_def, return_def] >>
  goal_assum (drule_at Any)) >>
        metis_tac[]) >>
     goal_assum (drule_at Any) >>
  simp[expr_body_pre_gas_obs, vyperASTTheory.expr_type_def, read_result_def, return_def] >>
  goal_assum (drule_at Any)
QED

Resume compile_make_array_body_vv_case[array_case]:
  drule_all compile_make_array_body_value_owned_full_exit >>
  strip_tac >> irule counted_outcome_conseq >>
  goal_assum (drule_at Any) >> simp[] >> rpt strip_tac >> metis_tac[]
QED

Finalise compile_make_array_body_vv_case
