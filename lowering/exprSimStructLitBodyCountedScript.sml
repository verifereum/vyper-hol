Theory exprSimStructLitBodyCounted
Ancestors
  valueInfMemory[qualified]
  exprSimAggregateBodyAlloc exprSimAggregateBodyCountedLoops exprSimAggregatesAllocCounted
  exprSimAggregateLayout exprSimAggregateSource exprSimAggregateChildren
  exprSimHyps exprSimHypsDefs exprSimDefs loweringPosts
  aggregateCountedOutcome aggregateCountedOutcomeFacts stmtReasonVvMemory
  exprLoweringProps exprLowering compileEnv loweringStateRelDefs valueEncoding valueEncodingDefs valueEncodingProps
  gasOutcome gasSummary gasContext fragGasMode fragGasPath fragGasSeq fragExec
  vyperInterpreter vyperState vyperAST
  gasStorage vyperStorageTrace vyperStorageFootprint

(* Keep the constructor allocation available to enclosing projections. *)
Theorem compile_struct_lit_body_value_owned:
  !ctx func cenv cx ann nsid fields env ty es sa vv sb s0 st0.
    exprs_case F ctx func cenv cx (MAP SND fields) /\
    acyclic_struct_metadata cenv.ce_struct_fields /\
    expr_body_pre cenv cx env (StructLit ann nsid fields) es /\ compile_expr cenv ty (StructLit ann nsid fields) sa = (vv,sb) /\
    fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
    local_ptrs_reserved cenv sa /\
    gas_admissible (eval_expr cx (StructLit ann nsid fields)) expr_vv_res_ok es /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
       stmt_state_rel H ctx func cenv cx es s0 /\
       storage_well_formed_on cx es (FST H)) /\ ~s0.vs_halted /\
    s0.vs_current_bb = sa.cs_current_bb /\
    s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_expr cx (StructLit ann nsid fields)) (es,s0)
      (\H res ee s. ?rv. res = INL rv /\
        vv_post H ctx func cenv cx (StructLit ann nsid fields) es sa sb s0 ee rv vv s /\
        (!v. rv = Value v ==> vv_own cenv cx (expr_type (StructLit ann nsid fields)) sa sb ee rv vv s) /\
        s.vs_current_bb = sb.cs_current_bb /\
        s.vs_inst_idx = LENGTH sb.cs_current_insts)
      (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)
Proof
  rpt gen_tac >> simp[LET_THM] >> strip_tac >>
  rename1 `compile_expr ce ty (StructLit ann nsid fields) sa = (vv,sb)` >>
  reverse (Cases_on `storage_trace_domain cx st0 es.storage_trace`)
  >- (rewrite_tac[gas_outcome_def] >> qexists_tac `[]` >> disj1_tac >>
      irule gas_bad_storage_at_initial >> simp[evaluate_storage_trace_frame]) >>
  `?H0. valid_horizon cx st0 H0 es.storage_trace` by
    (qexists_tac `storage_trace_horizon es.storage_trace` >>
     fs[storage_trace_domain_def]) >>
  drule compile_struct_literal_inv >> strip_tac >>
  drule_all struct_literal_evaluated_layout >> strip_tac >>
  drule_all struct_literal_lookup_types >> strip_tac >>
  `ci_mono sa sm` by metis_tac[ci_mono_compile_alloc_buffer, pairTheory.SND] >>
  `ci_mono sm sb` by
    (qspec_then `compile_expr` mp_tac ci_mono_compile_struct_lit_cfn >>
     simp[cj 1 compile_expr_ci_mono] >>
     disch_then (qspecl_then [`ce`, `StructT nsid`, `fields`, `ba.buf_operand`, `0`, `sm`] mp_tac) >>
     simp[]) >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func` by
    (fs[ci_mono_def] >> metis_tac[fn_has_code_split]) >>
  `expr_sim_inv ce cx env es` by fs[expr_body_pre_def] >>
  `type_memory_size_list tvs < dimword (:256)` by
    (qpat_x_assum `expr_body_pre _ _ _ _ _` mp_tac >>
     simp[expr_body_pre_def, allocLimitsTheory.alloc_limits_expr_def,
          type_memory_bytes_def, wordsTheory.dimword_def] >> decide_tac) >>
  qpat_x_assum `type_memory_size_list tvs < _` mp_tac >>
  asm_rewrite_tac[] >> strip_tac >>
  drule buffer_alloc_counted_horizons >>
  disch_then (drule_at (Pat `valid_horizon _ _ _ _`)) >>
  disch_then (qspecl_then [`s0`, `func`, `ctx`, `ce`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  `stmt_state_rel H0 ctx func ce cx es t` by simp[] >>
  `local_ptrs_rel func ce es.scopes t` by
    metis_tac[stmt_state_rel_def, state_rel_def] >>
  `!e st. MEM e (MAP SND fields) /\ expr_sim_inv ce cx env st ==>
      expr_body_pre ce cx env e st` by metis_tac[expr_body_pre_struct_field] >>
  `ce.ce_is_ctor ==> !src name itv iv io.
    (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
    FLOOKUP ce.ce_module_vars (src,name) = SOME (ImmutableLoc io) /\
    FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
      | SOME imms => get_source_immutables src imms) name = SOME (itv,iv) ==>
    regions_disjoint io (type_memory_size itv) b (type_memory_size_list tvs)` by
    suspend "immutable" >>
  qpat_x_assum `compile_struct_lit _ _ _ _ _ _ _ = _` mp_tac >>
  asm_rewrite_tac[] >> strip_tac >>
  drule_at (Pat `compile_struct_lit _ _ _ _ _ _ _ = _`) aggregate_struct_fields_body_sim >>
  disch_then (drule_at (Pat `OPT_MMAP _ _ = _`)) >>
  disch_then (drule_at (Pat `lookup_var _ _ = _`)) >>
  disch_then (drule_at (Pat `FLOOKUP _.vs_allocas _ = _`)) >>
  disch_then (qspecl_then [`env`, `es`, `func`, `ctx`, `st0`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  suspend "outcome"
QED

Resume compile_struct_lit_body_value_owned[immutable]:
  drule (INST_TYPE [alpha |-> ``:256``, beta |-> ``:256``]
    aggregate_body_alloc_immutable_prefix_source) >>
  disch_then (drule_at (Pat `fn_has_code sa sm func`)) >>
  disch_then (drule_at (Pat `stmt_state_rel H0 _ _ _ _ _ t`)) >>
  disch_then (qspec_then `type_memory_size_list tvs` mp_tac) >>
  gvs[] >> metis_tac[]
QED

Resume compile_struct_lit_body_value_owned[outcome]:
  `eval_expr cx (StructLit ann nsid fields) =
    bind (eval_exprs cx (MAP SND fields))
      (\vs. return (Value (StructV (ZIP (MAP FST fields,vs)))))` by
    (simp[FUN_EQ_THM] >> gen_tac >>
     Cases_on `eval_exprs cx (MAP SND fields) x'` >>
     drule aggregate_eval_struct >>
     Cases_on `q` >> simp[bind_def, return_def]) >>
  asm_rewrite_tac[] >>
  irule gas_outcome_zero_prefix_any >>
  goal_assum (drule_at Any) >>
  dxrule counted_outcome_normal_facts >>
  disch_then (mp_tac o SIMP_RULE (std_ss ++ boolSimps.CONJ_ss) [GSYM LEFT_EXISTS_AND_THM, GSYM CONJ_ASSOC]) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome _ _ _ _ _ _ _ Q _` >>
  `(\H res ee r. ?vs. res = INL vs /\ Q H (INL vs) ee r) = Q` by
    simp[FUN_EQ_THM, Abbr `Q`] >>
  qpat_assum `(\H res ee r. ?vs. res = INL vs /\ Q H (INL vs) ee r) = Q`
    (fn eqth => qspecl_then
      [`\H vs ee r. Q H (INL vs) ee r`,
       `\H res ee r. expr_exit res r /\ halt_exit H cx ee res r`,
       `\vs. Value (StructV (ZIP (MAP FST fields,vs)))`]
      (drule o REWRITE_RULE [GSYM AND_IMP_INTRO, eqth] o BETA_RULE)
      (Q.GENL [`P`, `R`, `f`] counted_outcome_map_values)) >>
  impl_tac >- simp[Abbr `Q`] >>
  disch_then (qspec_then `fields` assume_tac) >>
  qpat_x_assum `gas_outcome _ _ _ _ _ (eval_exprs _ _) _ _ _` kall_tac >>
  drule_at (Pat `gas_outcome _ _ _ _ _ _ _ _ _`) counted_outcome_conseq >>
  disch_then irule >>
  simp[Abbr `Q`] >> rpt gen_tac >> strip_tac >>
  qexists_tac `Value (StructV (ZIP (MAP FST fields,vs)))` >>
  simp[] >>
  drule aggregate_eval_struct >>
  disch_then (qspecl_then [`nsid`, `ann`] assume_tac) >>
  `expr_body_pre ce cx env (StructLit ann nsid fields) (es with gas_obs := gs)` by simp[] >>
  drule_all exprSimSourceTheory.expr_body_pre_eval_result >>
  simp[] >> strip_tac >>
  `vv_own ce cx (expr_type (StructLit ann nsid fields)) sa sb ee
     (Value (StructV (ZIP (MAP FST fields,vs)))) vv t'` by suspend "owned" >>
  qpat_x_assum `vv = _` SUBST_ALL_TAC >>
  conj_tac >- suspend "post" >>
  simp[expr_type_def, contextTheory.base_ptr_def] >> metis_tac[]

QED

Resume compile_struct_lit_body_value_owned[post]:
  simp[vv_post_def, post_value_type_def] >>
  simp[contextTheory.base_ptr_def, expr_type_def] >>
  conj_tac >- suspend "holds" >>
  conj_tac >- suspend "at" >>
  conj_tac >-
    (rpt strip_tac >> irule_at Any EQ_TRANS >>
     goal_assum (drule_at Any) >>
     metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh]) >>
  conj_tac >- suspend "frame" >>
  reverse conj_tac >- suspend "pure_frame" >>
  irule exprBopSimPropsTheory.locals_kept_trans >>
  qexistsl_tac [`es`, `sa`, `t`] >> simp[] >>
  irule exprSimPropsTheory.locals_kept_mem >> simp[]
QED

Resume compile_struct_lit_body_value_owned[holds]:
  `ann = StructT nsid` by
    (`well_typed_expr env (StructLit ann nsid fields)` by fs[expr_body_pre_def] >>
     drule structFieldsPropsTheory.struct_literal_decl_types >> simp[]) >>
  simp[vv_holds_def, read_result_def, return_def, venomStateTheory.eval_operand_def] >>
  `lookup_var x t' = SOME (n2w b)` by metis_tac[] >>
  simp[] >> rpt strip_tac >>
  gvs[] >>
  fs[val_in_memory_def, compileEnvTheory.is_word_type_def]
QED

Resume compile_struct_lit_body_value_owned[at]:
  `!ce0 cx0 a st0 st1 ee0 v p0 s.
     vv_own ce0 cx0 a st0 st1 ee0 (Value v) (LocatedValue a p0) s /\
     (!tv0. evaluate_type (get_tenv cx0) a = SOME tv0 ==> val_wf tv0 v) /\
     p0.ptr_refs = [] ==>
     vv_at ce0 cx0 a st0 st1 ee0 (Value v) (LocatedValue a p0) s` by
    (POP_ASSUM_LIST (K ALL_TAC) >>
     simp[vv_own_def, vv_at_def, read_result_def, return_def] >> metis_tac[]) >>
  `env.type_defs = get_tenv cx` by
    fs[expr_sim_inv_def, vyperTypeInvariantsTheory.env_consistent_def,
       vyperTypeInvariantsTheory.env_context_consistent_def] >>
  `ann = StructT nsid` by
    (`well_typed_expr env (StructLit ann nsid fields)` by fs[expr_body_pre_def] >>
     drule structFieldsPropsTheory.struct_literal_decl_types >> simp[]) >>
  `!tv0. evaluate_type (get_tenv cx) ann = SOME tv0 ==>
     val_wf tv0 (StructV (ZIP (MAP FST fields,vs)))` by
    (rpt strip_tac >> gvs[expr_type_def, vyperTypeInvariantsTheory.eval_result_typed_def] >>
     irule (cj 1 valueInfMemoryTheory.typed_value_in_memory_wf) >> simp[] >>
     qexistsl_tac [`t'.vs_memory`, `b`] >> simp[val_in_memory_def]) >>
  qpat_x_assum `!ce0 cx0 a st0 st1 ee0 v p0 s. _`
    (qspecl_then [`ce`, `cx`, `ann`, `sa`, `sb`, `ee`,
       `StructV (ZIP (MAP FST fields,vs))`, `base_ptr ba`, `t'`] mp_tac) >>
  impl_tac
  >- (qpat_x_assum `vv_own _ _ _ _ _ _ _ _ _` mp_tac >>
      simp[expr_type_def, contextTheory.base_ptr_def]) >>
  simp[contextTheory.base_ptr_def]
QED

Resume compile_struct_lit_body_value_owned[owned]:
  `ann = StructT nsid` by
    (`well_typed_expr env (StructLit ann nsid fields)` by fs[expr_body_pre_def] >>
     drule structFieldsPropsTheory.struct_literal_decl_types >> simp[]) >>
  `env.type_defs = get_tenv cx` by
    (qpat_assum `expr_sim_inv _ _ env _` (strip_assume_tac o
       SIMP_RULE std_ss [expr_sim_inv_def,
         vyperTypeInvariantsTheory.env_consistent_def,
         vyperTypeInvariantsTheory.env_context_consistent_def]) >>
     asm_simp_tac std_ss []) >>
  `lookup_var x t' = SOME (n2w b)` by metis_tac[] >>
  simp[vv_own_def, read_result_def, return_def,
       contextTheory.base_ptr_def, venomStateTheory.eval_operand_def] >>
  gvs[expr_type_def] >>
  disj1_tac >>
  qexistsl_tac [`inst.inst_id`, `b`, `type_memory_size_list tvs`] >>
  simp[val_footprint_def, type_memory_size_def] >>
  conj_tac >- fs[ci_mono_def] >>
  conj_tac >-
    (`LENGTH (MAP FST fields) = LENGTH tvs` by
       (imp_res_tac listTheory.LIST_REL_LENGTH >>
        imp_res_tac vyperTypeABITheory.OPT_MMAP_LENGTH >> fs[]) >>
     simp[valueEncodingTypingTheory.type_memory_size_fields_zip]) >>
  `MAP FDOM es.scopes = MAP FDOM ee.scopes` by
    (drule vyperEvalExprPreservesScopesDomTheory.eval_exprs_preserves_scopes_dom >> simp[]) >>
  rpt strip_tac >>
  `local_region ce es.scopes t n lb lsz` by
    (drule exprSimPropsTheory.local_region_frame >>
     disch_then (qspec_then `sm` mp_tac) >>
     simp[] >> metis_tac[]) >>
  `local_region ce es.scopes s0 n lb lsz` by metis_tac[] >>
  qpat_x_assum `!name p n. local_region _ _ s0 _ _ _ ==> _`
    (drule_then mp_tac) >>
  simp[regions_disjoint_def]
QED

Resume compile_struct_lit_body_value_owned[frame]:
  rpt strip_tac >>
  qpat_x_assum `!aid p n. FLOOKUP t.vs_allocas aid = SOME (p,n) /\ _ ==> _` irule >>
  conj_tac >- (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  conj_tac >-
    (qexists_tac `aid` >> conj_tac >- fs[ci_mono_def] >> metis_tac[]) >>
  qpat_x_assum `!aid p n. aid < sa.cs_next_id /\ _ ==> _` drule_all >>
  simp[regions_disjoint_def]
QED

Resume compile_struct_lit_body_value_owned[pure_frame]:
  rewrite_tac[expr_has_effect_thm] >> strip_tac >>
  `EVERY ($~ o expr_has_effect) (MAP SND fields)` by
    gvs[listTheory.EVERY_MAP, listTheory.EXISTS_MAP, combinTheory.o_DEF] >>
  qpat_x_assum `EVERY ($~ o expr_has_effect) _ ==> _` drule >>
  strip_tac >>
  drule_all exprSimAllocTheory.buffer_alloc_code >> strip_tac >>
  irule aggregate_pure_frame_buffer >>
  qpat_assum `MEM (venomInst$mk_inst _ ALLOCA _ _) _` (irule_at Any) >>
  `FLOOKUP t'.vs_allocas inst.inst_id =
     SOME (b,type_memory_size_list tvs)` by metis_tac[] >>
  qexistsl_tac [`t`, `sm`, `b`, `type_memory_size_list tvs`] >>
  gvs[] >> rpt conj_tac >> first_assum MATCH_ACCEPT_TAC
QED

Finalise compile_struct_lit_body_value_owned

Theorem compile_struct_lit_body_case:
  !ctx func ce cx ann nsid fields.
    exprs_case F ctx func ce cx (MAP SND fields) /\
    acyclic_struct_metadata ce.ce_struct_fields ==>
    expr_sim_case F ctx func ce cx (StructLit ann nsid fields) /\
    expr_vv_case F ctx func ce cx (StructLit ann nsid fields)
Proof
  rpt gen_tac >> strip_tac >>
  `expr_vv_case F ctx func ce cx (StructLit ann nsid fields)` by
    suspend "vv" >>
  conj_tac >- (irule expr_sim_case_of_vv >> simp[post_value_type_def]) >>
  first_assum ACCEPT_TAC
QED

Resume compile_struct_lit_body_case[vv]:
  simp[expr_vv_case_def, expr_vv_sim_def] >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  drule_all compile_struct_lit_body_value_owned >>
  strip_tac >> irule counted_outcome_conseq >>
  goal_assum (drule_at Any) >> simp[] >> rpt strip_tac >> metis_tac[]
QED

Finalise compile_struct_lit_body_case
