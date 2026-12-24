(* The value judgment from the vv judgment on the full (finite-horizon)
   family: lower_value is compile_expr then unwrap_value, whose code reads
   no GAS (unwrap_value_origin_ptr).
 *
 * TOP-LEVEL:
 *   expr_sim_full_of_vv -- expr_sim_full from expr_vv_sim_full
 *)
Theory bodyFullOfVV
Ancestors
  bodyFullUnwrap bodyFullHashKeccakFixed bodySimFull gasOutcomeFullCompose gasOutcomeFull
  gasShadowCompile exprSimMemorySource exprSimDefs exprSimProps exprLowering
  exprSimSubscriptArrayFrame[qualified] stateRelProj[qualified]
  fragGasOriginPtr[qualified] fragGasOrigin[qualified] fragGasMode[qualified] fragGasPath[qualified]
  exprLoweringProps loweringPosts compileEnv context vyperTypeSystem
  vyperAST vyperInterpreter vyperState venomState bodyPtrDefs
  exprSimVVFrame[qualified] exprOperandRefs[qualified]
  gasOutcomeFullBindMods gasExemptCertMods[qualified] gasOriginPtrLabels[qualified]

val _ = Parse.hide "body";

(* Keep the buffer bound and the dynamic allocation frame from the same read. *)
Theorem expr_sim_full_of_vv_with_refs_and_owner:
  (!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
        ~is_word_type (post_value_type cenv e) ==>
        type_memory_bytes cenv (post_value_type cenv e) = type_memory_size rt /\
        type_memory_size rt < 2**64) /\
  evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rty /\
  (!gs tv ee v. eval_expr cx e (es with gas_obs := gs) = (INL tv,ee) /\
     read_result cx tv ee = (INL v,ee) ==> value_has_type rty v) /\
  expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func) cenv cx ty e es ==>
  !st0 sa sb shadow_sa shadow_sb op s0 G0 tn0 vv sm.
    compile_expr cenv ty e sa = (vv,sm) /\
    lower_value compile_expr cenv ty e sa = (op,sb) /\
    lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e) shadow_sa = (op,shadow_sb) /\
    gas_shadow_state sa shadow_sa /\ gas_shadow_state sb shadow_sb /\
    gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
    gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
    MEM shadow_func shadow_ctx.ctx_functions /\ fn_has_code sa sb func /\
    fn_has_code shadow_sa shadow_sb shadow_func /\ fn_inst_ids_distinct func /\
    local_ptrs_reserved cenv sa /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es /\
    return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
    ghost_sites_placed ctx G0 s0 /\
    (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func cenv cx es s0 /\ storage_well_formed_on cx es (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\ ~s0.vs_halted /\
    s0.vs_current_bb = sa.cs_current_bb /\
    s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cenv.ce_modules cx st0 (bind (eval_expr cx e) (read_result cx)) (es,s0,G0,tn0)
      (\H res ee G tn t. ?v. res = INL v /\
        expr_post H ctx func cenv cx e es sa sb s0 ee v op t /\
        expr_store_bound cx (post_value_type cenv e) v op t /\
        t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
        alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
        ghost_sites_placed ctx G t /\
        s0.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
        ptr_val_ok cx (post_value_type cenv e) v op G tn t /\
        (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e op G t) /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
        ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx s0 tn0 t tn /\
        (~is_word_type (post_value_type cenv e) ==>
         !rt w. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME rt /\
                eval_operand op t = SOME w ==>
                type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= t.vs_alloca_next) /\
        EVERY (\r. IS_SOME (eval_operand r t)) (memory_refs vv) /\
        (vv_location vv <> SOME LocMemory /\
         ~is_word_type (post_value_type cenv e) /\
         ~is_bytestring_type (post_value_type cenv e) ==>
         expr_val_own cenv cx (post_value_type cenv e) sa sb ee v op t) /\
        (~is_word_type (post_value_type cenv e) ==>
         ?tv. read_result cx tv ee = (INL v,ee) /\
         vv_post H ctx func cenv cx e es sa sm s0 ee tv vv t /\
         vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) ee tv vv t /\
         ptr_vv_ok cx (post_value_type cenv e) tv vv ee G tn t /\
         (vv_location vv = NONE \/ vv_location vv = SOME LocMemory ==>
          ptr_buf_ok cenv e (vv_operand vv) G t) /\
         (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
          !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
                 eval_operand (vv_operand vv) t = SOME w ==>
                 w2n w + type_memory_size rt <= lo /\
                 (!mem. mem_agree_outside tn.t_mem t.vs_memory mem ==>
                        val_in_memory rt v (w2n w) mem))))
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
        (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >> rpt strip_tac >>
  qpat_x_assum `lower_value compile_expr cenv ty e sa = _` mp_tac >>
  simp[lower_value_def, comp_bind_def] >> strip_tac >>
  qpat_x_assum `lower_value compile_expr _ _ (gas_shadow_expr _) _ = _` mp_tac >>
  simp[lower_value_def, comp_bind_def] >>
  Cases_on `compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e) shadow_sa` >>
  rename1 `_ = (vv', shadow_sm)` >>
  simp[gasShadowCompileBaseTheory.unwrap_value_gas_shadow_env] >> strip_tac >>
  `vv' = vv /\ gas_shadow_state sm shadow_sm` by
    (`gas_shadow_compiles (compile_expr cenv ty e)
       (compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e))` by
       irule (cj 1 gas_shadow_compile_expr_env |> SPEC_ALL |>
              Q.INST [`shadow` |-> `T`] |> REWRITE_RULE [COND_CLAUSES]) >>
     qpat_x_assum `gas_shadow_compiles _ _`
       (qspecl_then [`sa`,`shadow_sa`] mp_tac o
        REWRITE_RULE [gasShadowStateTheory.gas_shadow_compiles_def]) >>
     simp[]) >>
  gvs[] >>
  qpat_assum `compile_expr cenv ty e sa = _`
    (strip_assume_tac o MATCH_MP exprSimUnwrapTheory.compile_expr_extends) >>
  qpat_assum `unwrap_value cenv vv sm = _`
    (strip_assume_tac o MATCH_MP exprSimUnwrapTheory.unwrap_value_extends) >>
  qpat_assum `compile_expr _ _ (gas_shadow_expr _) _ = _`
    (strip_assume_tac o MATCH_MP exprSimUnwrapTheory.compile_expr_extends) >>
  qpat_assum `unwrap_value _ _ shadow_sm = _`
    (strip_assume_tac o MATCH_MP exprSimUnwrapTheory.unwrap_value_extends) >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func` by
    (qspecl_then [`sa`,`sm`,`sb`,`func`] mp_tac fragExecTheory.fn_has_code_split >> simp[]) >>
  `fn_has_code shadow_sa shadow_sm shadow_func` by
    (qspecl_then [`shadow_sa`,`shadow_sm`,`shadow_sb`,`shadow_func`] mp_tac
       fragExecTheory.fn_has_code_split >> simp[]) >>
  `local_ptrs_reserved cenv sm` by metis_tac[local_ptrs_reserved_next_var] >>
  `!x. vv_operand vv = Var x ==> not_fresh_at sm x` by
    metis_tac[cj 1 exprOperandVarTheory.compiler_compile_var] >>
  `gas_admissible (eval_expr cx e) expr_vv_res_ok es` by
    metis_tac[forced_expr_admissible_raw] >>
  qpat_x_assum `expr_vv_sim_full F _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [expr_vv_sim_full_def]) >>
  disch_then (qspecl_then
    [`st0`,`sa`,`sm`,`shadow_sa`,`shadow_sm`,`vv`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ childQ childR` >>
  irule gas_outcome_full_mods_bind_all >>
  rpt conj_tac
  >~ [`storage_trace_frame (eval_expr _ _)`]
  >- simp[vyperStorageTraceTheory.evaluate_storage_trace_frame]
  >~ [`!v. storage_trace_frame (read_result cx v)`]
  >- simp[vyperStorageTraceTheory.storage_trace_frame_read_result]
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_result >>
      goal_assum (drule_at Any) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_result >> simp[]) >>
  qexists `\H res ee G tn t. childQ H res ee G tn t /\ ee.gas_obs = [] /\ ~t.vs_halted` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >>
      first_assum (irule_at Any) >> simp[Abbr `childR`] >>
      rpt gen_tac >> Cases_on `res` >>
      simp[exprSimDefsTheory.expr_exit_def, exprSimDefsTheory.halt_exit_def] >>
      ONCE_REWRITE_TAC [INST_TYPE [beta |-> ``:value``] stmtSimPropsTheory.expr_exit_INR_type] >>
      simp[]) >>
  suspend "read"
QED

Resume expr_sim_full_of_vv_with_refs_and_owner[read]:
  qx_genl_tac [`marks`,`res`,`ee`,`G1`,`tn1`,`s`] >> BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ _ childQ childR` kall_tac >>
  qunabbrev_tac `childQ` >>
  qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> _ /\ _`
    (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (strip_assume_tac o BETA_RULE) >>
  gvs[] >>
  qpat_assum `!tail. eval_expr _ _ _ = _`
    (qspec_then `[]` (assume_tac o SIMP_RULE (srw_ss()) [listTheory.APPEND_NIL])) >>
  `ee with gas_obs := [] = ee` by
    simp[vyperStateTheory.evaluation_state_component_equality] >>
  gvs[] >>
  `MAP FDOM es.scopes = MAP FDOM ee.scopes` by
    (drule vyperEvalExprPreservesScopesDomTheory.eval_expr_preserves_scopes_dom >> simp[]) >>
  `!v. read_result cx tv ee = (INL v,ee) ==> value_has_type rty v` by metis_tac[] >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
      vv_post H ctx func cenv cx e es sa sm s0 ee tv vv s /\
      ghost_inv_at (DF H) lo d cenv cx ee G1 tn1 s` by
    (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  `EVERY (\r. IS_SOME (eval_operand r s)) (memory_refs vv)` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon ee.storage_trace` drule) >>
     strip_tac >> drule exprSimVVFrameTheory.vv_post_memory_refs_defined >> simp[]) >>
  qpat_assum `compile_expr cenv ty e sa = (vv,sm)`
    (mp_then Any mp_tac unwrap_value_origin_ptr_lo_frame) >>
  disch_then (fn th => qpat_assum `unwrap_value cenv vv sm = (op,sb)`
    (mp_then (Pat `unwrap_value _ _ _ = _`) mp_tac th)) >>
  disch_then (fn th => qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==>
    vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ ghost_inv_at _ _ _ _ _ _ _ _ _`
    (mp_then Any mp_tac th)) >>
  disch_then (drule_at (Pat `ghost_kept_at _ _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `evaluate_type _ (post_value_type cenv e) = SOME _`)) >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`] mp_tac) >>
  impl_tac >-
    (simp[] >>
     qpat_assum `cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==> ?val. _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  suspend "unwrap"
QED

Resume expr_sim_full_of_vv_with_refs_and_owner[unwrap]:
  strip_tac >>
  qpat_x_assum `ghost_sites_placed ctx G1 s ==> ghost_sites_placed ctx G' z`
    (drule_then assume_tac) >>
  `ctor_immutable_kept lo [] cenv cx s tn1 z tn'` by
    (irule bodyPtrDefsTheory.ctor_immutable_kept_from_frame >> simp[]) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx s0 tn0 z tn'` by
    (qpat_assum `ctor_immutable_kept _ [] _ _ s tn1 z tn'` (fn unwrap =>
       qpat_assum `ctor_immutable_kept _ _ _ _ s0 tn0 s tn1` (fn child =>
         mp_tac (MATCH_MP ctor_immutable_kept_append (CONJ child unwrap)))) >>
     simp[]) >>
  `EVERY (\r. IS_SOME (eval_operand r z)) (memory_refs vv)` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon ee.storage_trace` drule) >>
     strip_tac >> drule_all gasOriginPtrLabelsTheory.gas_origin_ptr_path_defined_operands >> simp[]) >>
  irule gas_outcome_full_mods_pure >> simp[] >>
  qexistsl_tac [`G'`,`ee`,`INL v`,`z`,`tn'`] >>
  conj_tac >- metis_tac[read_result_gas_obs] >>
  rpt strip_tac >> first_x_assum drule >> simp[] >> strip_tac >>
  `stmt_state_rel H ctx func cenv cx ee z` by fs[expr_post_def] >>
  drule_then assume_tac stmt_state_rel_allocas_below_fmp >> gvs[] >>
  strip_tac >>
  qpat_assum `!H. valid_horizon cx st0 H ee.storage_trace ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `H` (drule_then strip_assume_tac)) >>
  `z.vs_labels = s.vs_labels` by
    (qpat_assum `gas_origin_ptr_path F (DF H,lo,_,ctx,func,PG) (s,G1,tn1) [] (OK z,G',tn')`
       (ACCEPT_TAC o MATCH_MP gasOriginPtrLabelsTheory.gas_origin_ptr_path_preserves_labels)) >>
  `~is_word_type (post_value_type cenv e) ==>
    vv_post H ctx func cenv cx e es sa sm s0 ee tv vv z /\
    vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) ee tv vv z /\
    ptr_vv_ok cx (post_value_type cenv e) tv vv ee G' tn' z /\
    (vv_location vv = NONE \/ vv_location vv = SOME LocMemory ==>
     ptr_buf_ok cenv e (vv_operand vv) G' z) /\
    (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
     !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
            eval_operand (vv_operand vv) z = SOME w ==>
            w2n w + type_memory_size rt <= lo /\
            (!mem. mem_agree_outside tn'.t_mem z.vs_memory mem ==>
                   val_in_memory rt v (w2n w) mem))` by
    (strip_tac >> drule_all exprOperandRefsTheory.compiler_compile_refs_not_fresh >>
     strip_tac >>
     match_mp_tac (Q.INST [`G` |-> `G1`, `op` |-> `op`, `s` |-> `s`,
       `sc` |-> `sb`, `tn` |-> `tn1`] (SPEC_ALL vv_after_nonword_read)) >>
     simp[] >> conj_tac
     >- (Cases_on `vv`
         >- (rename1 `vv_operand (StackValue vt raw)` >>
             qpat_assum `!t raw. _ ==> ptr_buf_ok cenv e raw G1 s`
               (qspecl_then [`vt`,`raw`] mp_tac) >>
             simp[vv_operand_def,vv_location_def]) >>
         rename1 `vv_operand (LocatedValue vt src_ptr)` >>
         qpat_assum `!t p. _ ==> ptr_buf_ok cenv e p.ptr_operand G1 s`
           (qspecl_then [`vt`,`src_ptr`] mp_tac) >>
         simp[vv_operand_def,vv_location_def]) >>
     qpat_assum `~is_word_type (post_value_type cenv e) ==>
         z.vs_accounts = s.vs_accounts /\ _`
       (drule_then strip_assume_tac) >>
     first_assum ACCEPT_TAC)
  >- (strip_tac >> Cases_on `vv`
  >- (rename1 `unwrap_value cenv (StackValue ann raw_op) sm = _` >>
      `op = raw_op /\ sb = sm` by fs[unwrap_value_def,comp_return_def] >>
      qpat_x_assum `op = raw_op` SUBST_ALL_TAC >>
      qpat_x_assum `sb = sm` SUBST_ALL_TAC >>
      `tv = Value v` by
        (qpat_assum `vv_post H ctx func cenv cx e es sa sm s0 ee tv _ s`
           (mp_tac o cj 4 o REWRITE_RULE [vv_post_def]) >>
         Cases_on `tv` >> fs[vv_at_def,vyperStateTheory.read_result_def,
                              vyperStateTheory.return_def,vyperStateTheory.raise_def]) >>
      `expr_val_own cenv cx (post_value_type cenv e) sa sm ee v raw_op s` by
        (qpat_assum `!v. tv = Value v /\ _ ==> (vv_own _ _ _ _ _ _ _ _ _ \/ _) /\ _`
           (qspec_then `v` mp_tac) >>
         (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
         disch_then (ACCEPT_TAC o SRULE [vv_detached_local_def, vv_widened_local_def, vv_own_def,
           vyperStateTheory.read_result_def, vyperStateTheory.return_def] o CONJUNCT1)) >>
      `local_ptrs_rel func cenv ee.scopes s` by
        (qpat_assum `vv_post H ctx func cenv cx e es sa sm s0 ee tv _ s`
           (ACCEPT_TAC o CONJUNCT1 o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca o
            cj 1 o REWRITE_RULE [vv_post_def])) >>
      `!n b cap. local_region cenv ee.scopes z n b cap <=>
                  local_region cenv ee.scopes s n b cap` by
        (rpt gen_tac >> irule exprSimSubscriptArrayFrameTheory.local_region_wb_frame >>
         conj_tac >- (qexists_tac `func` >> first_assum ACCEPT_TAC) >>
         qexistsl_tac [`ee`,`sm`] >> simp[]) >>
      simp[expr_val_own_def,NoAsms] >> rpt strip_tac >>
      qpat_assum `expr_val_own _ _ _ _ _ _ _ _ s`
        (drule_all_then (qx_choose_then `w` strip_assume_tac) o REWRITE_RULE [expr_val_own_def]) >>
      `eval_operand raw_op z = SOME w` by
        (Cases_on `raw_op` >> fs[eval_operand_def,vv_operand_def] >>
         qpat_assum `gas_origin_ptr_path F (DF H,lo,_,ctx,func,PG) (s,G1,tn1) [] (OK z,G',tn')`
           (mp_tac o MATCH_MP fragGasPathTheory.gas_path_labels o
            MATCH_MP fragGasModeTheory.gas_marked_path_exec o
            MATCH_MP fragGasOriginTheory.gas_origin_path_erase o
            CONJUNCT1 o MATCH_MP fragGasOriginPtrTheory.gas_origin_ptr_path_projections) >>
         simp[]) >>
      qexists_tac `w` >> simp[] >>
      disj1_tac >> qexistsl_tac [`aid`,`b`,`sz`] >> fs[wb_frame_def] >> metis_tac[]) >>
  rename1 `unwrap_value cenv (LocatedValue ann p) sm = _` >>
  `p.ptr_location <> LocMemory` by fs[vv_location_def] >>
  `p.ptr_location <> LocCalldata` by metis_tac[exprSimUnwrapTheory.vv_post_calldata] >>
  `p.ptr_location = LocStorage \/ p.ptr_location = LocTransient \/
     p.ptr_location = LocCode` by
    (qpat_assum `p.ptr_location <> LocMemory` mp_tac >>
     qpat_assum `p.ptr_location <> LocCalldata` mp_tac >>
     Cases_on `p.ptr_location` >> simp[NoAsms]) >>
  `~is_word_type ann` by
    (qpat_assum `vv_post H ctx func cenv cx e es sa sm s0 ee tv _ s`
      (mp_tac o cj 3 o REWRITE_RULE [vv_post_def]) >>
     simp[vv_holds_def] >> metis_tac[valueCopyBytesTheory.is_bytestring_word_type]) >>
  irule exprSimPropsTheory.expr_val_own_start_mono >> qexists_tac `sm` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `vv_own cenv cx (post_value_type cenv e) sm sb ee (Value v)
     (LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)) z` by
    (qpat_assum `!ann p. _ ==> vv_own _ _ _ _ _ _ _ _ _`
       (qspecl_then [`ann`,`p`] irule) >> simp[]) >>
  fs[vv_own_def,mk_ptr_def,vyperStateTheory.read_result_def,
     vyperStateTheory.return_def,expr_val_own_def] >>
  rpt strip_tac >> first_assum drule >> simp[]) >>
  strip_tac >> qexists_tac `tv` >>
  qpat_x_assum `~is_word_type (post_value_type cenv e) ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (drule_then mp_tac) >>
  simp[arithmeticTheory.ADD_COMM] >> disch_then (ACCEPT_TAC o cj 4)
QED

Finalise expr_sim_full_of_vv_with_refs_and_owner

Theorem expr_sim_full_of_vv_with_buffer_refs:
  (!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
        ~is_word_type (post_value_type cenv e) ==>
        type_memory_bytes cenv (post_value_type cenv e) = type_memory_size rt /\
        type_memory_size rt < 2**64) /\
  evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rty /\
  (!gs tv ee v. eval_expr cx e (es with gas_obs := gs) = (INL tv,ee) /\
     read_result cx tv ee = (INL v,ee) ==> value_has_type rty v) /\
  expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func) cenv cx ty e es ==>
  !st0 sa sb shadow_sa shadow_sb op s0 G0 tn0 vv sm.
    compile_expr cenv ty e sa = (vv,sm) /\
    lower_value compile_expr cenv ty e sa = (op,sb) /\
    lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e) shadow_sa = (op,shadow_sb) /\
    gas_shadow_state sa shadow_sa /\ gas_shadow_state sb shadow_sb /\
    gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
    gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
    MEM shadow_func shadow_ctx.ctx_functions /\ fn_has_code sa sb func /\
    fn_has_code shadow_sa shadow_sb shadow_func /\ fn_inst_ids_distinct func /\
    local_ptrs_reserved cenv sa /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es /\
    return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
    ghost_sites_placed ctx G0 s0 /\
    (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func cenv cx es s0 /\ storage_well_formed_on cx es (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\ ~s0.vs_halted /\
    s0.vs_current_bb = sa.cs_current_bb /\
    s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cenv.ce_modules cx st0 (bind (eval_expr cx e) (read_result cx)) (es,s0,G0,tn0)
      (\H res ee G tn t. ?v. res = INL v /\
        expr_post H ctx func cenv cx e es sa sb s0 ee v op t /\
        expr_store_bound cx (post_value_type cenv e) v op t /\
        t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
        alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
        ghost_sites_placed ctx G t /\
        s0.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
        ptr_val_ok cx (post_value_type cenv e) v op G tn t /\
        (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e op G t) /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
        (~is_word_type (post_value_type cenv e) ==>
         !rt w. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME rt /\
                eval_operand op t = SOME w ==>
                type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= t.vs_alloca_next) /\
        EVERY (\r. IS_SOME (eval_operand r t)) (memory_refs vv))
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
        (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  mp_tac (SPEC_ALL expr_sim_full_of_vv_with_refs_and_owner) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qspecl_then
    [`st0`,`sa`,`sb`,`shadow_sa`,`shadow_sb`,`op`,`s0`,`G0`,`tn0`,`vv`,`sm`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  irule gas_outcome_full_mods_post_mono >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >> qexists_tac `v` >> simp[]
QED

Theorem expr_sim_full_of_vv_with_unwrap_owner:
  (!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
        ~is_word_type (post_value_type cenv e) ==>
        type_memory_bytes cenv (post_value_type cenv e) = type_memory_size rt /\
        type_memory_size rt < 2**64) /\
  evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rty /\
  (!gs tv ee v. eval_expr cx e (es with gas_obs := gs) = (INL tv,ee) /\
     read_result cx tv ee = (INL v,ee) ==> value_has_type rty v) /\
  expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func) cenv cx ty e es ==>
  !st0 sa sb shadow_sa shadow_sb op s0 G0 tn0.
    lower_value compile_expr cenv ty e sa = (op,sb) /\
    lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e) shadow_sa = (op,shadow_sb) /\
    gas_shadow_state sa shadow_sa /\ gas_shadow_state sb shadow_sb /\
    gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
    gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
    MEM shadow_func shadow_ctx.ctx_functions /\ fn_has_code sa sb func /\
    fn_has_code shadow_sa shadow_sb shadow_func /\ fn_inst_ids_distinct func /\
    local_ptrs_reserved cenv sa /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es /\
    return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
    ghost_sites_placed ctx G0 s0 /\
    (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func cenv cx es s0 /\ storage_well_formed_on cx es (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\ ~s0.vs_halted /\
    s0.vs_current_bb = sa.cs_current_bb /\
    s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cenv.ce_modules cx st0 (bind (eval_expr cx e) (read_result cx)) (es,s0,G0,tn0)
      (\H res ee G tn t. ?v. res = INL v /\
        expr_post H ctx func cenv cx e es sa sb s0 ee v op t /\
        expr_store_bound cx (post_value_type cenv e) v op t /\
        t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
        alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
        ghost_sites_placed ctx G t /\
        s0.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
        ptr_val_ok cx (post_value_type cenv e) v op G tn t /\
        (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e op G t) /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
        ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx s0 tn0 t tn /\
        (~is_word_type (post_value_type cenv e) ==>
         !rt w. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME rt /\
                eval_operand op t = SOME w ==>
                type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= t.vs_alloca_next) /\
        (!raw sc. compile_expr cenv ty e sa = (raw,sc) /\
          vv_location raw <> SOME LocMemory /\
          ~is_word_type (post_value_type cenv e) /\
          ~is_bytestring_type (post_value_type cenv e) ==>
          expr_val_own cenv cx (post_value_type cenv e) sa sb ee v op t))
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
        (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `compile_expr cenv ty e sa` >> rename1 `_ = (vv,sm)` >>
  mp_tac (SPEC_ALL expr_sim_full_of_vv_with_refs_and_owner) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qspecl_then
    [`st0`,`sa`,`sb`,`shadow_sa`,`shadow_sb`,`op`,`s0`,`G0`,`tn0`,`vv`,`sm`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  irule gas_outcome_full_mods_post_mono >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >> qexists_tac `v` >> simp[]
QED

Theorem expr_sim_full_of_vv_with_buffer:
  (!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
        ~is_word_type (post_value_type cenv e) ==>
        type_memory_bytes cenv (post_value_type cenv e) = type_memory_size rt /\
        type_memory_size rt < 2**64) /\
  evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rty /\
  (!gs tv ee v. eval_expr cx e (es with gas_obs := gs) = (INL tv,ee) /\
     read_result cx tv ee = (INL v,ee) ==> value_has_type rty v) /\
  expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func) cenv cx ty e es ==>
  !st0 sa sb shadow_sa shadow_sb op s0 G0 tn0.
    lower_value compile_expr cenv ty e sa = (op,sb) /\
    lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e) shadow_sa = (op,shadow_sb) /\
    gas_shadow_state sa shadow_sa /\ gas_shadow_state sb shadow_sb /\
    gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
    gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
    MEM shadow_func shadow_ctx.ctx_functions /\ fn_has_code sa sb func /\
    fn_has_code shadow_sa shadow_sb shadow_func /\ fn_inst_ids_distinct func /\
    local_ptrs_reserved cenv sa /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es /\
    return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
    ghost_sites_placed ctx G0 s0 /\
    (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func cenv cx es s0 /\ storage_well_formed_on cx es (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\ ~s0.vs_halted /\
    s0.vs_current_bb = sa.cs_current_bb /\
    s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cenv.ce_modules cx st0 (bind (eval_expr cx e) (read_result cx)) (es,s0,G0,tn0)
      (\H res ee G tn t. ?v. res = INL v /\
        expr_post H ctx func cenv cx e es sa sb s0 ee v op t /\
        expr_store_bound cx (post_value_type cenv e) v op t /\
        t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
        alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
        ghost_sites_placed ctx G t /\
        s0.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
        ptr_val_ok cx (post_value_type cenv e) v op G tn t /\
        (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e op G t) /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
        (~is_word_type (post_value_type cenv e) ==>
         !rt w. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME rt /\
                eval_operand op t = SOME w ==>
                type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= t.vs_alloca_next))
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
        (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >> rpt strip_tac >>
  Cases_on `compile_expr cenv ty e sa` >> rename1 `_ = (vv,sm)` >>
  mp_tac (SPEC_ALL expr_sim_full_of_vv_with_buffer_refs) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qspecl_then
    [`st0`,`sa`,`sb`,`shadow_sa`,`shadow_sb`,`op`,`s0`,`G0`,`tn0`,`vv`,`sm`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  irule gas_outcome_full_mods_post_mono >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >> qexists_tac `v` >> simp[]
QED

Theorem expr_sim_full_of_vv:
  (!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
        ~is_word_type (post_value_type cenv e) ==>
        type_memory_bytes cenv (post_value_type cenv e) = type_memory_size rt /\
        type_memory_size rt < 2**64) /\
  evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rty /\
  (!gs tv ee v. eval_expr cx e (es with gas_obs := gs) = (INL tv,ee) /\
     read_result cx tv ee = (INL v,ee) ==> value_has_type rty v) /\
  expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func) cenv cx ty e es ==>
  expr_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func) cenv cx ty e es
Proof
  strip_tac >> rewrite_tac[expr_sim_full_def] >> rpt strip_tac >>
  Cases_on `compile_expr cenv ty e sa` >> rename1 `_ = (vv,sm)` >>
  mp_tac (SPEC_ALL expr_sim_full_of_vv_with_refs_and_owner) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qspecl_then
    [`st0`,`sa`,`sb`,`shadow_sa`,`shadow_sb`,`op`,`s0`,`G0`,`tn0`,`vv`,`sm`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  strip_tac >>
  irule gas_outcome_full_mods_post_mono >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >> qexists_tac `v` >> simp[]
QED
