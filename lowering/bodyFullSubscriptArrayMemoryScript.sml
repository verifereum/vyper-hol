(* Finite-horizon composition for a framed fixed memory array. *)
Theory bodyFullSubscriptArrayMemory
Ancestors exprBopSimProps[qualified,ignore_grammar] integer[qualified,ignore_grammar] arithmetic[qualified,ignore_grammar] bodyPtrBopHashFootprint[qualified,ignore_grammar] exprSimBopRestWordLoads[qualified,ignore_grammar] exprSimHypsDefs[qualified,ignore_grammar] vyperTypeInvariants[qualified,ignore_grammar] exprSimIfExpCompat[qualified,ignore_grammar]
  bodyFullShadowBodyInv bodyFullSimProjection
  bodyFullSubscriptArrayMemoryFrame bodyFullSubscriptArrayCodeBounds
  bodyFullSubscriptArrayCodeOps bodyFullIfExpReach bodyFullHashKeccakFixed stateRelProj
  exprSimVVFrame exprSimIfExpWidenedAdapter assignBasePtrBoundary
  gasShadowCompileStmtHelpers compilerInstructionSuffix fragGasOriginPtrLoop
  exprSimArrayIndex ptrDiscipline venomState
  fragGasOriginPtr words finite_map list
  bodyFullOfVV bodyFullPreds bodySimFull gasOutcomeFullCompose
  bodyFullGhostFrame bodyFullPathHistory
  exprSimSubscriptArrayCompose exprSimSubscriptArraySource
  exprSimSubscriptArrayFramed exprSimSubscriptArrayOrigin exprSimSubscriptArraySuffix
  exprSimSubscriptArrayEndpoint exprSimHyps exprSimSource
  exprOperandVar exprLoweringProps exprSimUnwrap fragExec
  gasShadowCompile gasShadowState gasShadow gasExemptCert
  vyperStorageTrace vyperStorageFootprint vyperEvalExprPreservesScopesDom
  bodyPtrDefs loweringPosts compileEnv vyperInterpreter vyperState vyperAST
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  bodyFullSubscriptFramedMemorySource bodyFullExprModsProjection
  exprVvLinkedProjection bodyFullPostsMods[qualified]
  bodyFullAssignAttrStorageSource[qualified] bodyCreateOperandReplay[qualified]
  gasOutcomeFullBindMods gasExemptCertMods
  bodyFullSubscriptUnframedTyping[qualified] bodyFullSubscriptSlotSource[qualified]
  exprSimSubscriptMap[qualified] exprBodyPreProps[qualified]
  bodyFullSubscriptFixedSelect[qualified] bodyFullTargetDefs[qualified,ignore_grammar]
  typedCopyCompleteArray[qualified,ignore_grammar]

(* One uniform endpoint for fixed-literal bounds checking followed by address
   arithmetic. The final ADD retains the captured base's provenance. *)
Theorem fixed_memory_selector_joint_ok[local]:
  array_bounds_check idx (Lit (n2w n)) sgn sa = ((),sc) /\
  emit_op MUL [idx;Lit (n2w elem_size)] sc = (Var offset,sm) /\
  emit_op ADD [base_op;Var offset] sm = (Var out,sb) /\ fn_has_code sa sb func /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (!q. base_op = Var q ==> not_fresh_at sa q) /\ (!l. base_op <> Label l) /\
  eval_operand base_op s = SOME a /\ op_taint tn base_op = {} /\
  eval_operand idx s = SOME (n2w i) /\ op_taint tn idx = {} /\ op_prov G idx = NONE /\
  (!q. idx = Var q ==> not_fresh_at sa q) /\ (!l. idx <> Label l) /\
  idx_in_range sgn (n2w i:bytes32) (n2w n) ==>
  ?Gf tnf sf.
    (!D lo explicit. allocas_from lo s ==>
      gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK sf,Gf,tnf)) /\
    sf.vs_current_bb = sb.cs_current_bb /\
    sf.vs_inst_idx = LENGTH sb.cs_current_insts /\ ~sf.vs_halted /\
    lookup_var out sf = SOME (a + n2w (i * elem_size)) /\
    op_taint tnf (Var out) = {} /\ op_prov Gf (Var out) = op_prov G base_op /\
    sf.vs_immutables = s.vs_immutables /\
    sf.vs_memory = s.vs_memory /\ sf.vs_allocas = s.vs_allocas /\
    sf.vs_alloca_next = s.vs_alloca_next /\ sf.vs_data_section = s.vs_data_section /\
    sf.vs_fmp = s.vs_fmp /\ sf.vs_accounts = s.vs_accounts /\
    sf.vs_transient = s.vs_transient /\ sf.vs_call_ctx = s.vs_call_ctx /\
    sf.vs_requests = s.vs_requests /\
    tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
    tnf.t_trans = tn.t_trans /\ tnf.t_imm = tn.t_imm /\
    (!q. not_fresh_at sa q ==>
      lookup_var q sf = lookup_var q s /\ FLOOKUP Gf q = FLOOKUP G q /\
      op_taint tnf (Var q) = op_taint tn (Var q)) /\
    (!H cenv cx es. stmt_state_rel H ctx func cenv cx es s /\
      local_ptrs_reserved cenv sa ==> stmt_state_rel H ctx func cenv cx es sf)
Proof
  strip_tac >>
  `ci_mono sa sc` by
    (qpat_x_assum `array_bounds_check _ _ _ _ = _` mp_tac >>
     simp[array_bounds_check_def, comp_bind_def] >>
     pairarg_tac >> gvs[] >> strip_tac >>
     rename1 `array_bounds_valid _ _ _ sa = (valid,sv)` >>
     `ci_mono sa sv` by
       (qpat_x_assum `array_bounds_valid _ _ _ _ = _` mp_tac >>
        Cases_on `sgn` >> simp[array_bounds_valid_def, comp_bind_def, comp_return_def] >>
        rpt (pairarg_tac >> gvs[]) >> strip_tac >>
        metis_tac[ci_mono_emit_op, pairTheory.SND, ci_mono_trans]) >>
     metis_tac[ci_mono_emit_void, pairTheory.SND, ci_mono_trans]) >>
  `ci_mono sc sm /\ ci_mono sm sb` by metis_tac[ci_mono_emit_op, pairTheory.SND] >>
  `fn_has_code sa sc func /\ fn_has_code sc sb func` by
    metis_tac[fn_has_code_split, ci_mono_def, cs_extends_trans] >>
  `eval_operand (Lit (n2w n)) s = SOME (n2w n) /\
   op_taint tn (Lit (n2w n)) = {} /\ op_prov G (Lit (n2w n)) = NONE /\
   (!q. idx = Var q \/ Lit (n2w n) = Var q ==> not_fresh_at sa q) /\
   (!l. idx <> Label l /\ Lit (n2w n) <> Label l)` by
    simp[eval_operand_def, op_taint_def, op_prov_def] >>
  drule_all array_bounds_check_read_only_joint_ok_frame >>
  disch_then (qspec_then `PG` mp_tac) >>
  disch_then (qx_choosel_then [`G1`,`tn1`,`s1`] strip_assume_tac) >>
  `eval_operand base_op s1 = SOME a /\ op_taint tn1 base_op = {} /\
   op_prov G1 base_op = op_prov G base_op` by
    (Cases_on `base_op` >> gvs[eval_operand_def, op_taint_def, op_prov_def]) >>
  `eval_operand idx s1 = SOME (n2w i) /\ op_taint tn1 idx = {} /\
   op_prov G1 idx = NONE` by
    (Cases_on `idx` >> gvs[eval_operand_def, op_taint_def, op_prov_def]) >>
  `!q. base_op = Var q ==> not_fresh_at sc q` by
    metis_tac[ci_mono_def, loweringShapeDefsTheory.not_fresh_at_mono] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s1` by
    (`allocas_below_fmp s1 <=> allocas_below_fmp s` by simp[allocas_below_fmp_def] >>
     asm_rewrite_tac[]) >>
  drule_all scalar_mul_add_joint_frame >>
  disch_then (qspec_then `PG` mp_tac) >>
  disch_then (qx_choosel_then [`G2`,`tn2`,`s2`] strip_assume_tac) >>
  qexistsl [`G2`,`tn2`,`s2`] >> simp[arithmeticTheory.MULT_COMM] >>
  conj_tac
  >- (rpt gen_tac >> disch_tac >>
      irule gas_origin_ptr_path_trans >> qexistsl [`G1`,`s1`,`tn1`] >>
      gvs[allocas_from_def] >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >>
      `not_fresh_at sc q` by metis_tac[ci_mono_def, loweringShapeDefsTheory.not_fresh_at_mono] >>
      metis_tac[]) >>
  rpt strip_tac >>
  `local_ptrs_reserved cenv sc` by metis_tac[ci_mono_def, local_ptrs_reserved_next_var] >>
  metis_tac[]
QED

(* The base and index are simulated over the linked modules.  Once the
   memory operands have been framed across the index, the selector itself
   needs only the active module's gas outcome. *)
Theorem subscript_array_framed_memory_full:
  !cx ann e1 e2 DF lo d PG tops ctx shadow_ctx func shadow_func cenv env ty es et n.
    (!s res t. eval_expr cx e1 s = (INL res,t) ==> body_expr_full_ok_mods mods exps cx e2) /\
    body_expr_full_ok_mods mods exps cx e1 /\ (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ shadow_body_inv_mods mods exps ctx shadow_ctx /\
    ~subscript_reads_base cx e1 e2 /\ ~copies_subscript_base cenv e1 e2 /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Subscript ann e1 e2) es /\
    expr_type e1 = ArrayT et (Fixed n) /\
    place_type cenv e1 = ValPT (ArrayT et (Fixed n)) /\
    post_value_type cenv e1 = expr_type e1 /\
    (!t r t'. eval_expr cx e2 t = (INL r,t') ==>
      t'.scopes = t.scopes /\ t'.immutables = t.immutables) /\
    (!s tr slot vt t.
      eval_expr cx e1 s <> (INL (PlaceR (StoragePlace tr slot vt)),t)) /\
    (!tv. evaluate_type (get_tenv cx) et = SOME tv ==> dynarray_free tv) /\
    (!ty st. vv_location (FST (compile_expr cenv ty e1 st)) = SOME LocMemory) ==>
    expr_vv_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Subscript ann e1 e2) es
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `~array_slot_base cenv e1` by
    metis_tac[exprSimTopLevelPropsTheory.array_slot_base_compile_location] >>
  drule_all_then assume_tac framed_memory_base_pre_mods >>
  `expr_vv_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty e1 es` by
    (irule expr_vv_sim_full_mods_imp >>
     irule (cj 2 body_expr_full_ok_mods_simulations) >>
     qpat_assum `contract_inv _ _ _ _ _` (irule_at Any) >>
     qpat_assum `module_body_inv _ _ _ _ _` (irule_at Any) >>
     qpat_assum `expr_body_pre_mods mods cenv cx env e1 es` (irule_at Any) >>
     simp[]) >>
  simp[expr_vv_sim_full_def] >> rpt gen_tac >> strip_tac >>
  drule_all compile_expr_array_subscript >> strip_tac >>
  rename1 `compile_expr cenv ty e1 sa = (bvv,sm)` >>
  `vv_location bvv = SOME LocMemory` by metis_tac[pairTheory.FST] >>
  `loc = LocMemory` by simp[] >> gvs[] >>
  drule compile_expr_extends >> strip_tac >>
  drule (cj 2 compile_expr_grows) >> strip_tac >>
  `cs_extends st2 sb` by
    (`ci_mono st2 sb` suffices_by simp[ci_mono_def] >>
     qpat_assum `compile_array_subscript _ _ _ _ _ _ _ _ st2 = _`
       (SUBST1_TAC o SYM o PURE_REWRITE_RULE [pairTheory.SND] o Q.AP_TERM `SND`) >>
     irule ci_mono_compile_array_subscript >> simp[ci_mono_compile_ptr_load]) >>
  `cs_extends sm sb` by
    (irule cs_extends_trans >> qexists_tac `st2` >> simp[]) >>
  drule_all fn_has_code_split >> strip_tac >>
  `?shadow_sm. compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e1) shadow_sa =
      (bvv,shadow_sm) /\ gas_shadow_state sm shadow_sm` by
    (`gas_shadow_compiles (compile_expr cenv ty e1)
         (compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e1))` by
       irule gas_shadow_stmt_compile_expr_env >>
     pop_assum (qspecl_then [`sa`, `shadow_sa`] mp_tac o
       REWRITE_RULE [gas_shadow_compiles_def]) >>
     Cases_on `compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e1) shadow_sa` >>
     simp[]) >>
  `cs_extends shadow_sa shadow_sm /\ cs_extends shadow_sm shadow_sb` by
    (reverse conj_tac
     >- (qpat_assum `compile_expr _ _ (gas_shadow_expr (Subscript _ _ _)) _ = _` mp_tac >>
         simp[gas_shadow_expr_def, NoAsms] >> strip_tac >>
         qpat_x_assum `compile_expr _ _ (Subscript _ (gas_shadow_expr e1) _) _ = _`
           (mp_then Any mp_tac compile_expr_array_subscript) >>
         fs[exprLoweringTheory.copies_subscript_base_def] >> strip_tac >> gvs[] >>
         rename1 `lower_value _ _ _ (gas_shadow_expr e2) shadow_sm = (_,shadow_st2)` >>
         qpat_assum `lower_value _ _ _ (gas_shadow_expr e2) _ = _`
           (mp_then Any strip_assume_tac (cj 2 compile_expr_grows)) >>
         `cs_extends shadow_st2 shadow_sb` by
           (`ci_mono shadow_st2 shadow_sb` suffices_by simp[ci_mono_def] >>
            qpat_x_assum `compile_array_subscript _ _ _ _ _ _ _ _ shadow_st2 = _`
              (SUBST1_TAC o SYM o PURE_REWRITE_RULE [pairTheory.SND] o Q.AP_TERM `SND`) >>
            irule ci_mono_compile_array_subscript >> simp[ci_mono_compile_ptr_load]) >>
         irule cs_extends_trans >> goal_assum (drule_at Any) >> simp[]) >>
     drule compile_expr_extends >> simp[]) >>
  `fn_has_code shadow_sa shadow_sm shadow_func` by
    (drule_all fn_has_code_split >> simp[]) >>
  `gas_admissible (eval_expr cx e1) expr_vv_res_ok es` by
    (irule bodyFullAssignAttrStorageSourceTheory.assign_attr_rhs_admissible_mods >>
     goal_assum (drule_at Any)) >>
  qpat_x_assum `expr_vv_sim_full _ _ _ _ e1 _`
    (mp_tac o REWRITE_RULE [expr_vv_sim_full_def]) >>
  disch_then (qspecl_then [`st0`, `sa`, `sm`, `shadow_sa`, `shadow_sm`,
                          `bvv`, `s0`, `G0`, `tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> gvs[])) >> strip_tac >>
  qmatch_assum_abbrev_tac `gas_outcome_full_mods _ _ _ _ _ _ baseQ baseR` >>
  qpat_assum `~subscript_reads_base _ _ _` (fn th =>
    pure_once_rewrite_tac[MATCH_MP eval_expr_subscript_bind th]) >>
  irule gas_outcome_full_mods_bind_all_path >>
  `!res : eval_result + exception. !r.
    (?exc. res = INR exc /\ expr_exit (INR exc : eval_result + exception) r) <=> expr_exit res r` by
    (Cases >> simp[]) >> simp[] >>
  rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_result >>
      qexistsl_tac [`mid`, `t`, `v`] >> fs[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_result >> simp[])
  >~ [`storage_trace_frame (eval_expr _ _)`]
  >- simp[evaluate_storage_trace_frame]
  >- (gen_tac >> irule storage_trace_frame_bind_all >>
      simp[storage_trace_frame_select] >> irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
  qexists_tac `\H res ee G tn t. baseQ H res ee G tn t /\ ~t.vs_halted /\ ee.gas_obs = []` >>
  conj_tac >~ [`storage_trace_domain _ _ _`] >- suspend "after_linked_base" >>
  irule gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods _ _ _ _ _ _ _ _` (irule_at Any) >>
  conj_tac >- simp[Abbr `baseR`] >>
  simp[Abbr `baseQ`, Abbr `baseR`] >> metis_tac[]
QED

Resume subscript_array_framed_memory_full[after_linked_base]:
  qx_genl_tac [`marks`, `res`, `mid`, `G1`, `tn1`, `s`] >>
  strip_tac >> fs[] >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    gvs[storage_trace_domain_def] >>
  qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path _ _ _ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then assume_tac)) >>
  `baseQ (storage_trace_horizon mid.storage_trace) res mid G1 tn1 s` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> baseQ H _ _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >> simp[]) >>
  qpat_x_assum `baseQ _ _ _ _ _ _` mp_tac >>
  simp[Abbr `baseQ`, NoAsms] >> strip_tac >> gvs[] >>
  `~s.vs_halted /\ mid.gas_obs = []` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> _` drule >> simp[]) >>
  `eval_expr cx e1 (es with gas_obs := gas_explicit marks s0.vs_gas_readings) = (INL tv,mid)` by
    (qpat_x_assum `!tail. eval_expr _ _ _ = _` (qspec_then `[]` mp_tac) >>
     simp[] >>
     `mid with gas_obs := [] = mid` by
       (qpat_assum `mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >> simp[]) >>
  drule_all_then strip_assume_tac
    bodyFullSubscriptUnframedTypingTheory.unframed_array_marked_base_typed >>
  `body_const_cells_agree mods cx env mid` by
    (`well_typed_expr env e1` by metis_tac[exprBodyPrePropsTheory.expr_body_pre_mods_well_typed] >>
     irule body_const_cells_agree_expr >>
     goal_assum (drule_at (Pat `eval_expr _ _ _ = _`)) >> simp[]) >>
  `expr_body_pre_mods mods cenv cx env e2 mid` by
    (irule exprSimSubscriptMapTheory.expr_subscript_pre_index_mods >>
     simp[] >> qexistsl [`ann`,`es`,`e1`] >> simp[]) >>
  `body_expr_full_ok_mods mods exps cx e2` by metis_tac[] >>
  `expr_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e2 mid` by
    (rewrite_tac[GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
     irule (cj 1 body_expr_full_ok_mods_simulations) >>
     qpat_assum `contract_inv _ _ _ _ _` (irule_at Any) >>
     qpat_assum `module_body_inv _ _ _ _ _` (irule_at Any) >>
     qpat_assum `expr_body_pre_mods mods cenv cx env e2 mid` (irule_at Any) >> simp[]) >>
  `?shadow_st2. lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e2)
      shadow_sm = (iop,shadow_st2) /\ gas_shadow_state st2 shadow_st2` by
    (`gas_shadow_compiles (lower_value compile_expr cenv ty e2)
       (lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e2))` by
       irule gas_shadow_stmt_lower_value_env >>
     pop_assum (qspecl_then [`sm`, `shadow_sm`] mp_tac o
       REWRITE_RULE [gas_shadow_compiles_def]) >>
     Cases_on `lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e2) shadow_sm` >>
     simp[]) >>
  `cs_extends shadow_sm shadow_st2 /\ cs_extends shadow_st2 shadow_sb` by
    (`cs_extends shadow_sm shadow_st2` by
       (qpat_assum `lower_value _ _ _ _ shadow_sm = _`
          (mp_then Any mp_tac (cj 2 compile_expr_grows)) >> simp[]) >>
     qpat_assum `compile_expr _ _ (gas_shadow_expr (Subscript _ _ _)) _ = _` mp_tac >>
     simp[gas_shadow_expr_def, NoAsms] >> strip_tac >>
     drule compile_expr_array_subscript >>
     fs[exprLoweringTheory.copies_subscript_base_def] >> strip_tac >> gvs[] >>
     `ci_mono shadow_st2 shadow_sb` suffices_by simp[ci_mono_def] >>
     qpat_x_assum `compile_array_subscript _ _ _ _ _ _ _ _ shadow_st2 = _`
       (SUBST1_TAC o SYM o PURE_REWRITE_RULE [pairTheory.SND] o Q.AP_TERM `SND`) >>
     irule ci_mono_compile_array_subscript >> simp[ci_mono_compile_ptr_load]) >>
  `fn_has_code sm st2 func /\ fn_has_code shadow_sm shadow_st2 shadow_func` by
    metis_tac[fn_has_code_split] >>
  `vv_post (storage_trace_horizon mid.storage_trace) ctx func cenv cx e1
      es sa sm s0 mid tv bvv s` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> _`
       (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >> simp[]) >>
  `return_buf_frame d cenv sm s` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`, `s0`, `sa`] >> fs[vv_post_def]) >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x)` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  qpat_x_assum `expr_sim_full _ _ _ _ e2 _`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`, `sm`, `st2`, `shadow_sm`, `shadow_st2`,
                          `iop`, `s`, `G1`, `tn1`] mp_tac) >>
  (impl_tac >-
    (simp[] >> rpt conj_tac
     >- metis_tac[local_ptrs_reserved_next_var]
     >- (irule bodyCreateOperandReplayTheory.expr_body_pre_mods_gas_admissible >>
         goal_assum (drule_at Any))
     >- (`!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
           metis_tac[bodyFullIfExpReachTheory.body_inv_no_phi_mods] >>
         qpat_assum `gas_origin_ptr_path _ (s0,G0,tn0) marks (OK s,G1,tn1)`
           (mp_then (Pos hd) mp_tac bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom) >>
         simp[] >> metis_tac[])
     >- (gen_tac >> disch_tac >>
         qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _` drule >>
         strip_tac >> fs[vv_post_def]))) >>
  strip_tac >>
  qmatch_assum_abbrev_tac `gas_outcome_full_mods _ _ _ _ _ _ indexQ indexR` >>
  irule gas_outcome_full_mods_bind_all >> simp[] >> rpt conj_tac
  >~ [`storage_trace_frame (bind _ _)`]
  >- simp[storage_trace_frame_bind_all, evaluate_storage_trace_frame, storage_trace_frame_read_result]
  >~ [`storage_trace_frame (select_result _ _ _ _)`]
  >- simp[storage_trace_frame_select]
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >>
      qexistsl_tac [`mid'`, `t`, `v`] >> fs[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[]) >>
  qexists_tac `\H res ee G tn t. indexQ H res ee G tn t /\ ~t.vs_halted /\ ee.gas_obs = []` >>
  conj_tac >- suspend "linked_selection" >>
  irule gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods _ _ _ _ _ _ indexQ indexR` (irule_at Any) >>
  conj_tac >- simp[Abbr `indexR`, Abbr `baseR`] >>
  simp[Abbr `indexQ`, Abbr `indexR`, Abbr `baseR`] >>
  qx_genl_tac [`H`, `res`, `ee`, `r`] >>
  Cases_on `res` >> simp[] >> strip_tac >> conj_tac
  >- (qpat_x_assum `expr_exit (INR _ : value + exception) _` mp_tac >>
      rename1 `expr_exit (INR exc : eval_result + exception) r` >>
      Cases_on `r` >> Cases_on `exc` >>
      simp[exprSimDefsTheory.expr_exit_def] >>
      rename1 `Error err` >> Cases_on `err` >> simp[exprSimDefsTheory.expr_exit_def]) >>
  fs[exprSimDefsTheory.halt_exit_def]
QED

Resume subscript_array_framed_memory_full[linked_selection]:
  qx_genl_tac [`imarks`, `ires`, `fin`, `Gi`, `tni`, `it`] >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon fin.storage_trace) fin.storage_trace` by
    gvs[storage_trace_domain_def] >>
  `indexQ (storage_trace_horizon fin.storage_trace) ires fin Gi tni it /\
   ~it.vs_halted /\ fin.gas_obs = []` by metis_tac[] >>
  qpat_x_assum `indexQ _ _ _ _ _ _` mp_tac >>
  simp[Abbr `indexQ`, NoAsms] >> strip_tac >> gvs[] >>
  `bind (eval_expr cx e2) (read_result cx)
      (mid with gas_obs := gas_explicit imarks s.vs_gas_readings) = (INL v,fin)` by
    (qpat_x_assum `!tail. bind _ _ _ = _` (qspec_then `[]` mp_tac) >> simp[] >>
     `fin with gas_obs := [] = fin` by
       (qpat_assum `fin.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >> simp[]) >>
  `?ir. eval_expr cx e2 (mid with gas_obs := gas_explicit imarks s.vs_gas_readings) =
      (INL ir,fin) /\ read_result cx ir fin = (INL v,fin)` by
    (qpat_assum `bind _ _ _ = _` mp_tac >>
     simp[bind_def, AllCaseEqs(), NoAsms] >> disch_then strip_assume_tac >>
     drule_then strip_assume_tac read_result_state >> gvs[] >>
     goal_assum (drule_at Any) >> simp[]) >>
  `fin.scopes = mid.scopes /\ fin.immutables = mid.immutables` by
    (qpat_x_assum `!t r t'. eval_expr cx e2 t = _ ==> _` drule >> simp[]) >>
  `?p. bvv = LocatedValue (ArrayT et (Fixed n)) p /\ p.ptr_location = LocMemory` by
    (`vv_post (storage_trace_horizon mid.storage_trace) ctx func cenv cx e1
       es sa sm s0 mid tv bvv s` by metis_tac[] >>
     Cases_on `bvv` >> gvs[contextTheory.vv_location_def] >>
     metis_tac[vv_post_def, vv_holds_def, is_bytestring_type_def]) >>
  gvs[contextTheory.vv_location_def, contextTheory.vv_operand_def] >>
  `!x. p.ptr_operand = Var x ==> not_fresh_at sm x` by
    (qpat_assum `compile_expr cenv ty e1 sa = _`
       (mp_then Any mp_tac (cj 1 exprOperandVarTheory.compiler_compile_var)) >>
     simp[contextTheory.vv_operand_def]) >>
  `local_ptrs_reserved cenv sm /\ local_ptrs_reserved cenv st2` by
    metis_tac[local_ptrs_reserved_next_var] >>
  `!x. iop = Var x ==> not_fresh_at st2 x` by
    (qpat_assum `lower_value compile_expr cenv ty e2 sm = _`
       (mp_then Any mp_tac exprOperandVarTheory.compile_lower_value_var) >> simp[]) >>
  `!l. p.ptr_operand <> Label l` by
    (qpat_assum `compile_expr cenv ty e1 sa = _`
       (mp_then Any mp_tac compile_array_pointer_not_label) >>
     disch_then (qspecl_then [`et`,`env`,`Fixed n`] mp_tac) >>
     `well_typed_expr env e1` by
       (qpat_assum `expr_body_pre_mods mods cenv cx env e1 es`
          (ACCEPT_TAC o MATCH_MP exprBodyPrePropsTheory.expr_body_pre_mods_well_typed)) >>
     `!id t. FLOOKUP env.var_types id = SOME t ==>
          ?q sz. FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var q) sz)` by
       (qpat_assum `expr_sim_inv_mods mods cenv cx env mid` mp_tac >>
        simp[NoAsms,exprSimHypsDefsTheory.expr_sim_inv_mods_def]) >>
     simp[]) >>
  drule_all_then strip_assume_tac bodyFullSubscriptUnframedTypingTheory.unframed_array_marked_index_typed >>
  `expr_post (storage_trace_horizon fin.storage_trace) ctx func cenv cx e2
     mid sm st2 s fin v iop it` by metis_tac[] >>
  drule_all_then strip_assume_tac bodyFullSubscriptSlotSourceTheory.int_index_post_view >>
  `ann = et` by
    (`well_typed_expr env (Subscript ann e1 e2)` by
       metis_tac[exprBodyPrePropsTheory.expr_body_pre_mods_well_typed] >>
     `well_typed_expr env e1` by
       (qpat_assum `expr_body_pre_mods mods cenv cx env e1 es`
         (ACCEPT_TAC o MATCH_MP exprBodyPrePropsTheory.expr_body_pre_mods_well_typed)) >>
     drule_all vyperTypeConstantFoldTheory.constant_subscript_type_ok >>
     simp[vyperTypeSystemTheory.subscript_type_ok_def]) >>
  qpat_x_assum `ann = et` SUBST_ALL_TAC >>
  qpat_x_assum `v = IntV i` SUBST_ALL_TAC >>
  suspend "linked_memory_frame"
QED

Resume subscript_array_framed_memory_full[linked_memory_frame]:
  `!H. valid_horizon cx st0 H fin.storage_trace ==> valid_horizon cx st0 H mid.storage_trace` by
    (rpt strip_tac >>
     qpat_assum `bind _ _ _ = _` (mp_then (Pat `f st = _`) mp_tac valid_horizon_frame) >>
     simp[storage_trace_frame_bind_all,evaluate_storage_trace_frame,storage_trace_frame_read_result]) >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon fin.storage_trace` mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `?av w. read_result cx tv mid = (INL av,mid) /\ eval_operand p.ptr_operand s = SOME w` by
    (qpat_assum `vv_post _ _ _ _ _ e1 _ _ _ _ mid _ _ s`
       (mp_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [vv_post_def]) >>
     simp[vv_holds_def] >> disch_then strip_assume_tac >>
     goal_assum (drule_at (Pat `read_result _ _ _ = _`)) >>
     goal_assum (drule_at Any)) >>
  `?etv kvs. evaluate_type (get_tenv cx) (ArrayT et (Fixed n)) = SOME (ArrayTV etv (Fixed n)) /\
     evaluate_type (get_tenv cx) et = SOME etv /\ av = ArrayV (SArrayV kvs) /\
     value_has_type (ArrayTV etv (Fixed n)) av` by
    (irule framed_memory_marked_read_type >>
     goal_assum (drule_at (Pat `read_result _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `eval_expr _ _ _ = _`)) >> simp[] >>
     goal_assum (drule_at (Pat `expr_body_pre_mods _ _ _ _ _ _`))) >>
  qpat_x_assum `av = ArrayV _` SUBST_ALL_TAC >>
  `dynarray_free etv` by metis_tac[] >>
  `!tr slot vt. tv <> PlaceR (StoragePlace tr slot vt)` by
    (qpat_assum `!s tr slot vt t. eval_expr cx e1 s <> _` mp_tac >>
     qpat_assum `eval_expr cx e1 _ = (INL tv,mid)` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[]) >>
  `read_result cx tv fin = (INL (ArrayV (SArrayV kvs)),fin)` by
    (`FST (read_result cx tv fin) = FST (read_result cx tv mid)` by
       (irule exprSimSubscriptArraySourceTheory.read_result_nonstorage_frame >> simp[]) >>
     Cases_on `read_result cx tv fin` >> drule_then strip_assume_tac read_result_state >> gvs[]) >>
  `wb_frame cenv mid fin sm s it` by
    (qpat_assum `expr_post _ _ _ _ _ e2 mid sm _ s fin _ _ it`
       (ACCEPT_TAC o MATCH_MP exprSimWordArgsTheory.expr_post_frame)) >>
  `eval_operand p.ptr_operand it = SOME w` by
    (irule exprBopSimPropsTheory.eval_operand_frame >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`sm`,`s`] >>
     qpat_x_assum `wb_frame cenv mid fin sm s it` mp_tac >> simp[wb_frame_def]) >>
  suspend "linked_transport"
QED

Resume subscript_array_framed_memory_full[linked_transport]:
  `vv_holds cenv cx (ArrayT et (Fixed n)) tv
      (LocatedValue (ArrayT et (Fixed n)) p) fin it /\
   vv_at cenv cx (ArrayT et (Fixed n)) sa st2 fin tv
      (LocatedValue (ArrayT et (Fixed n)) p) it /\
   ptr_vv_ok cx (ArrayT et (Fixed n)) tv
      (LocatedValue (ArrayT et (Fixed n)) p) fin Gi tni it /\
   ptr_buf_ok cenv e1 p.ptr_operand Gi it` by
    (qpat_assum `vv_post _ _ _ _ _ e1 _ _ _ _ mid _ _ s`
       (mp_then Any mp_tac (INST_TYPE [alpha |-> ``:256``] captured_memory_base_transport)) >>
     disch_then (drule_at (Pat `expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `ghost_kept_at _ _ _ _ _ _ _ _ _`)) >>
     simp[] >> metis_tac[]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==> valid_horizon cx st0 H es.storage_trace` by
    (rpt strip_tac >> qpat_assum `eval_expr cx e1 _ = _`
       (mp_then (Pat `f st = _`) mp_tac valid_horizon_frame) >> simp[evaluate_storage_trace_frame]) >>
  `MAP FDOM es.scopes = MAP FDOM mid.scopes` by
    (qpat_assum `eval_expr cx e1 _ = _` (mp_then Any mp_tac eval_expr_preserves_scopes_dom) >> simp[]) >>
  `wb_frame cenv es mid sa s0 s` by
    (qpat_assum `vv_post _ _ _ _ _ e1 _ _ _ _ mid _ _ s` mp_tac >>
     simp[NoAsms,vv_post_def,wb_frame_def] >> disch_then strip_assume_tac >> simp[]) >>
  `stmt_state_rel (storage_trace_horizon mid.storage_trace) ctx func cenv cx es s0` by
    (qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
     metis_tac[]) >>
  `wb_frame cenv es fin sa s0 it` by
    (irule (INST_TYPE [alpha |-> ``:256``] exprSimWordArgsTheory.wb_frame_trans) >>
     simp[] >> conj_tac
     >- (qexistsl [`mid`,`sm`,`s`] >> simp[]) >>
     qexistsl [`storage_trace_horizon mid.storage_trace`,`ctx`,`cx`,`func`] >> simp[]) >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 Gi tni` by
    (irule (INST_TYPE [``:'b`` |-> ``:256``] wordArgsPtrTheory.ghost_kept_at_wb_trans) >>
     simp[] >> conj_tac
     >- (qexistsl [`storage_trace_horizon mid.storage_trace`,`ctx`,`cx`,`func`] >> simp[]) >>
     qexistsl [`G1`,`mid`,`mid`,`s`,`sm`,`tn1`] >> simp[]) >>
  suspend "linked_memory_resources"
QED

Resume subscript_array_framed_memory_full[linked_memory_resources]:
  `op_taint tni p.ptr_operand = {} /\
   ptr_mem_ok cx (ArrayT et (Fixed n)) (ArrayV (SArrayV kvs)) p.ptr_operand Gi tni it` by
    (qpat_x_assum `ptr_vv_ok _ _ tv _ fin Gi tni it` mp_tac >> simp[ptr_vv_ok_def]) >>
  `w2n w + n * type_memory_size etv < dimword (:256)` by
    (qpat_assum `vv_post _ _ _ _ _ e1 _ _ _ _ mid _ _ s`
       (mp_then Any mp_tac exprSimSubscriptArraySuffixTheory.vv_post_memory_footprint_bound) >>
     simp[val_footprint_def,valueEncodingTheory.type_memory_size_def]) >>
  `n <> 0` by
    (Cases_on `n` >> simp[] >>
     qpat_x_assum `evaluate_type _ (ArrayT et (Fixed 0)) = SOME _` mp_tac >>
     simp[Once vyperValueTheory.evaluate_type_def]) >>
  `type_memory_size etv <> 0 ==> w2n w + n * type_memory_size etv <= it.vs_alloca_next` by
    (strip_tac >>
     qpat_assum `vv_store_bound _ _ _ _ _ _ _` (mp_tac o cj 1 o REWRITE_RULE [exprSimMemDefsTheory.vv_store_bound_def]) >>
     disch_then (qspecl_then [`ArrayT et (Fixed n)`,`p.ptr_operand`,`ArrayV (SArrayV kvs)`,`ArrayTV etv (Fixed n)`,`w`] mp_tac) >>
     simp[exprSimPropsTheory.val_store_size_def,valueEncodingTheory.type_memory_size_def, arithmeticTheory.MULT_COMM] >>
     simp[] >> decide_tac) >>
  `(!mem. mem_agree_outside tni.t_mem it.vs_memory mem ==>
     val_in_memory (ArrayTV etv (Fixed n)) (ArrayV (SArrayV kvs)) (w2n w) mem) /\
   (type_memory_size etv <> 0 ==>
      ?b sz. op_prov Gi p.ptr_operand = SOME (b,sz) /\ b <= w2n w /\
             w2n w + n * type_memory_size etv <= b + sz)` by
    (qpat_assum `ptr_mem_ok _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE [ptr_mem_ok_def]) >>
     disch_then (qspecl_then [`ArrayTV etv (Fixed n)`,`w`] mp_tac) >>
     simp[val_footprint_def,exprSimPropsTheory.val_store_size_def,valueEncodingTheory.type_memory_size_def, arithmeticTheory.MULT_COMM] >>
     simp[] >> strip_tac >> strip_tac >> first_x_assum drule >>
     disch_then strip_assume_tac >> gvs[ptrDisciplineTheory.op_prov_def]) >>
  suspend "linked_memory_place"
QED

Resume subscript_array_framed_memory_full[linked_memory_place]:
  `vv_place_ptr cenv cx mid s tv (LocatedValue (ArrayT et (Fixed n)) p)` by
    (qpat_assum `vv_post _ _ _ _ _ e1 _ _ _ _ mid _ _ s`
       (fn th => FIRST (map ACCEPT_TAC (CONJUNCTS (REWRITE_RULE [vv_post_def] th))))) >>
  drule_all_then (CONJUNCTS_THEN2 assume_tac assume_tac) framed_memory_raw_layout >>
  `(!id path. tv = PlaceR (MemoryPlace id path) ==>
     place_ptr_rel cenv cx it tv w (SOME LocMemory) (Type (ArrayT et (Fixed n))))` by
    (rpt gen_tac >> strip_tac >> simp[] >> irule framed_memory_place_vars >>
     qexistsl [`fin`,`mid`,`sm`,`s`] >> simp[] >>
     qpat_x_assum `!a b. tv = PlaceR (MemoryPlace a b) ==> _`
       (qspecl_then [`id`,`path`] mp_tac) >>
     qpat_x_assum `tv = PlaceR (MemoryPlace id path)` (SUBST1_TAC o SYM) >> simp[]) >>
  `local_ptrs_rel func cenv mid.scopes s` by
    (qpat_assum `vv_post _ _ _ _ _ e1 _ _ _ _ mid _ _ s`
       (mp_tac o MATCH_MP stmt_state_rel_local_ptrs_alloca o cj 1 o REWRITE_RULE [vv_post_def]) >> simp[]) >>
  `!name b sz. local_region cenv mid.scopes it name b sz <=> local_region cenv mid.scopes s name b sz` by
    (rpt gen_tac >> drule_all exprSimSubscriptArrayFrameTheory.local_region_wb_frame >> simp[]) >>
  `!v. tv = Value v ==>
     vv_own cenv cx (ArrayT et (Fixed n)) sa st2 fin tv
        (LocatedValue (ArrayT et (Fixed n)) (mk_ptr p.ptr_operand LocMemory)) it` by
    (rpt gen_tac >> disch_then SUBST_ALL_TAC >>
     `vv_own cenv cx (ArrayT et (Fixed n)) sa st2 mid (Value v)
        (LocatedValue (ArrayT et (Fixed n)) p) it` by
       (irule exprSimIfExpWidenedAdapterTheory.vv_own_alloc_mono_frame >>
        qexistsl [`s`,`sm`] >> simp[contextTheory.vv_operand_def] >>
        qpat_x_assum `wb_frame cenv mid fin sm s it` mp_tac >>
        simp[wb_frame_def,compileEnvTheory.is_word_type_def,compileEnvTheory.is_bytestring_type_def]) >>
     qpat_x_assum `vv_own _ _ _ _ st2 mid _ _ _` mp_tac >>
     simp[vv_own_def,contextTheory.mk_ptr_def,read_result_def,return_def]) >>
  `vv_at cenv cx (ArrayT et (Fixed n)) sa st2 fin tv
     (LocatedValue (ArrayT et (Fixed n)) (mk_ptr p.ptr_operand LocMemory)) it` by
    (qpat_x_assum `vv_at _ _ _ _ st2 fin _ _ _` mp_tac >> simp[vv_at_def,contextTheory.mk_ptr_def]) >>
  suspend "linked_final_selector"
QED

Resume subscript_array_framed_memory_full[linked_final_selector]:
  `is_word_type (expr_type e2)` by
    (qpat_assum `is_int_type (expr_type e2)` mp_tac >>
     rpt (pop_assum kall_tac) >>
     Cases_on `expr_type e2` >> simp[vyperTypeSystemTheory.is_int_type_def] >>
     rename1 `BaseT bt` >> Cases_on `bt` >>
     simp[vyperTypeSystemTheory.is_int_type_def,is_word_type_def]) >>
  `op_taint tni iop = {} /\ op_prov Gi iop = NONE` by
    (qpat_x_assum `ptr_val_ok _ _ _ iop Gi tni it` mp_tac >> simp[ptr_val_ok_def]) >>
  `allocas_from lo it` by
    (qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon fin.storage_trace` mp_tac) >>
     qpat_assum `valid_horizon _ _ (storage_trace_horizon fin.storage_trace) fin.storage_trace` mp_tac >>
     simp[NoAsms,ghost_inv_at_def]) >>
  `n < dimword (:256)` by
    (qpat_assum `evaluate_type _ (ArrayT et (Fixed n)) = _`
       (ACCEPT_TAC o MATCH_MP typedCopyCompleteArrayTheory.evaluate_type_fixed_count_bound)) >>
  `type_memory_bytes cenv et = type_memory_size etv` by
    (irule bodyFullSubscriptUnframedTypingTheory.unframed_array_linked_element_size >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any)) >>
  `fn_has_code st2 sb func` by
    (qpat_assum `fn_has_code sm sb func` (mp_then Any mp_tac fn_has_code_split) >>
     disch_then (qspec_then `st2` mp_tac) >> simp[]) >>
  `st2.cs_next_id <= sb.cs_next_id` by
    (qpat_assum `compile_array_subscript _ _ _ _ _ _ _ _ st2 = _`
       (mp_tac o Q.AP_TERM `SND : operand # compile_state -> compile_state`) >>
     pure_rewrite_tac[pairTheory.SND] >> disch_then (SUBST1_TAC o SYM) >>
     irule (cj 3 (iffLR ci_mono_def)) >>
     irule ci_mono_compile_array_subscript >> simp[ci_mono_compile_ptr_load]) >>
  `sa.cs_next_var <= st2.cs_next_var` by fs[cs_extends_def] >>
  `s0.vs_alloca_next <= it.vs_alloca_next` by
    (qpat_assum `s0.vs_alloca_next <= s.vs_alloca_next` mp_tac >>
     qpat_assum `s.vs_alloca_next <= it.vs_alloca_next` mp_tac >>
     rpt (pop_assum kall_tac) >> decide_tac) >>
  `!x. p.ptr_operand = Var x ==> not_fresh_at st2 x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >> qexists `sm` >> simp[]) >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at st2 x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >> qexists `sm` >> simp[]) >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at st2 x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >> qexists `sm` >> simp[]) >>
  `~expr_has_effect (Subscript et e1 e2) ==> pure_frame cenv func es sa s0 it` by
    (simp[] >> strip_tac >> irule exprSimPropsTheory.pure_frame_trans >>
     simp[] >> qexistsl [`mid`,`sm`,`s`] >> simp[] >>
     qpat_assum `expr_post _ _ _ _ _ e2 mid _ _ _ fin _ _ _`
       (mp_then Any mp_tac exprSimWordArgsTheory.expr_post_pure_frame) >> simp[] >>
     qpat_assum `vv_post _ _ _ _ _ e1 _ _ _ _ mid _ _ s`
       (map_every assume_tac o CONJUNCTS o REWRITE_RULE [vv_post_def]) >>
     qpat_x_assum `wb_frame cenv mid fin sm s it` mp_tac >> simp[wb_frame_def]) >>
  suspend "linked_selector_apply"
QED

Resume subscript_array_framed_memory_full[linked_selector_apply]:
  `compile_array_subscript p.ptr_operand iop F n (word_scale LocMemory)
     (type_memory_bytes cenv et) (is_signed_type (expr_type e2))
     (compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca LocMemory) st2 = (dst,sb)` by
    (qpat_assum `compile_array_subscript _ _ _ _ _ (elem_size_in_location _ _ _) _ _ _ = _` mp_tac >>
     simp[NoAsms,elem_size_in_location_def,is_slot_addressed_def]) >>
  SUBGOAL_THEN
    ``tv = Value (ArrayV (SArrayV kvs)) \/
      ?id path. tv = PlaceR (MemoryPlace id path) /\
        runtime_place_typed cx fin (MemoryPlace id path) (ArrayTV etv (Fixed n)) /\
        popped_keys_indexed fin.scopes`` assume_tac
  >- (qpat_assum `tv = Value _ \/ _` mp_tac >>
      qpat_assum `fin.scopes = mid.scopes` mp_tac >>
      rpt (pop_assum kall_tac) >> strip_tac >>
      simp[vyperPlaceTypingTheory.runtime_place_typed_memory]) >>
  irule bodyFullTargetDefsTheory.gas_outcome_full_mods_change_modules >>
  qexists `[(NONE,cx_tops cx)]` >>
  once_rewrite_tac[GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def] >>
  simp[Abbr `baseR`, contextTheory.mk_ptr_def, contextTheory.vv_location_def, contextTheory.vv_operand_def, post_value_type_def] >>
  irule (SIMP_RULE (srw_ss()) [contextTheory.mk_ptr_def, contextTheory.vv_location_def, contextTheory.vv_operand_def, post_value_type_def]
    bodyFullSubscriptFixedSelectTheory.subscript_fixed_memory_select_full) >>
  simp[] >> conj_tac
  >- (gen_tac >> strip_tac >>
      qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
        (qspec_then `H` (drule_then (mp_tac o CONJUNCT1))) >>
      simp[NoAsms,expr_post_def]) >>
  qexistsl [`p.ptr_operand`,`iop`,
            `compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca LocMemory`,
            `st2`,`ArrayT et (Fixed n)`,`w`,`word_scale LocMemory`] >>
  simp[GSYM contextTheory.mk_ptr_def] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      qpat_assum `!v. tv = Value v ==> vv_own _ _ _ _ _ _ _ _ _`
        (qspec_then `v` (drule_then mp_tac)) >>
      qpat_assum `tv = Value v` (SUBST1_TAC) >> simp[NoAsms])
  >- (rpt strip_tac >>
      qpat_assum `!id path. tv = PlaceR (MemoryPlace id path) ==> place_ptr_rel _ _ it _ _ _ _`
        (qspecl_then [`id`,`path`] (drule_then mp_tac)) >>
      qpat_assum `tv = PlaceR (MemoryPlace id path)` (SUBST1_TAC) >> simp[NoAsms])
  >- (qpat_assum `type_memory_bytes cenv et = type_memory_size etv` (SUBST1_TAC o SYM) >>
      first_assum ACCEPT_TAC)
  >- (qpat_assum `tv = Value _ \/ ?id path. _ /\ runtime_place_typed _ fin _ _ /\ _` mp_tac >>
      qpat_assum `fin.scopes = mid.scopes` (simp o cons NoAsms o single))
QED

Finalise subscript_array_framed_memory_full
