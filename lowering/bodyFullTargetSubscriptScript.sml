(* An element of a target on the joint line: the base target's run, then
   the index's value run, then the element's own suffix (subscript_tail_full,
   proved per base kind in bodyFullTargetArray / bodyFullTargetMapping).

   TOP-LEVEL:
     subscript_tail_full -- the element suffix from the post-index endpoint
     target_subscript_sim_full -- base and index compose with a tail *)
Theory bodyFullTargetSubscript
Ancestors
  bodySimStmtFacts exprBodyPreProps typedMemoryCopy
  gasOutcomeFullBindMods gasExemptCertMods
  bodyFullPostsMods
  gasOutcomeFullMods[qualified]
  bodyFullShadowBodyInv bodySim bodyInvMetadataProps targetSubscriptContinuation
  bodyFullTargetDefs bodyFullTargetRoots bodyFullTargetImmutableArray bodyFullTargetImmutableWrite
  bodyFullTargetAttribute exprSimFieldLayout vyperTypeEvalProofs
  bodyFullSubscriptLiveImmSelect bodySimAugPlaceLoad immutableDeployAssignFacts
  exprWordOperand exprSimSource targetSubscriptSplit gasShadowCompileStmtHelpers
  exprSimSubscriptArrayLiveImmutableView exprSimCopy vyperTypeValues vyperValue
  vyperPlaceResultTyping vyperTypeExprResult vyperTyping exprSimHyps
  vyperTypeInvariants targetSubscriptMemory tuplePlaceSourceHead loweringStateRelDefs
  gasOutcomeFullCompose gasOutcomeFull bodyFullPreds bodyFullSimProjection
  bodySimFull bodyFullIfExpReach bodyFullHashKeccakFixed
  contextRawReachable ptrDiscipline unitMemInv
  targetPlaceSimCasesBase targetPlaceSimCases targetPlaceSim targetPlaceSimDefs
  gasShadowCompile gasShadowCompileHelpers gasShadow gasShadowState
  ghostSitePlacement gasOriginGhostSitePlacement
  gasExemptCert stmtLoweringMono exprLoweringProps fragExec freshWrites
  bodyMemoryDefs bodyPtrDefs loweringPosts exprSimHypsDefs exprSimDefs
  compileEnv exprLowering loweringStateRelDefs gasContext bodyFullShared
  vyperStorageTrace vyperStorageFootprint vyperTypeEnv vyperTypeSystem
  vyperInterpreter vyperState vyperAST vyperValue evalNoHalt list pair
  bodyFullPredsMods[qualified] bodyInvSplit[qualified] gasOutcomeFullSourceExitMods targetLocalLive

(* New definition (proof-internal): what the element suffix must give, from
   the endpoint after the base and the index ran, for target_sim_full of
   the subscript.  The facts are the base's and the index's own posts. *)
Definition subscript_tail_full_def:
  subscript_tail_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cenv cx env bt e es <=>
    !st0 vt bvt sa sm sn sb rb iop r s0 G0 tn0 pv v base_gas index_gas
     mid1 t1 G1 tn1 mid2 t2 G2 tn2.
      type_place_target env bt = SOME bvt /\
      type_place_target env (SubscriptTarget bt e) = SOME vt /\
      compile_get_target_ptr compile_expr cenv bt sa = (rb, sm) /\
      lower_value compile_expr cenv (expr_type e) e sm = (iop, sn) /\
      (case SND (SND rb) of
         SOME (MapPT kt _) => ~is_bytestring_type kt \/ bytestring_literal_hash e = NONE
       | _ => T) /\
      compile_get_target_ptr compile_expr cenv (SubscriptTarget bt e) sa =
        (r, sb) /\
      fn_has_code sn sb func /\ fn_inst_ids_distinct func /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp t2) /\
      local_ptrs_reserved cenv sa /\
      sa.cs_next_var <= sm.cs_next_var /\ sm.cs_next_var <= sn.cs_next_var /\
      (!H. dead_lo_ok H (DF H) lo cenv cx) /\
      (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
              not_fresh_at sa x) /\
      (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
              not_fresh_at sa x) /\
      expr_sim_inv_mods cenv.ce_modules cenv cx env mid1 /\ mid1.gas_obs = [] /\
      eval_base_place cx bt (es with gas_obs := base_gas) =
        (INL pv, mid1) /\
      bind (eval_expr cx e) (read_result cx)
        (mid1 with gas_obs := index_gas) = (INL v, mid2) /\
      (!H. valid_horizon cx st0 H es.storage_trace ==>
        stmt_state_rel H ctx func cenv cx es s0 /\
        storage_well_formed_on cx es (FST H) /\
        ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
      gas_admissible (extend_place cx pv (ValueSubscript v))
        target_res_ok mid2 /\
      storage_trace_domain cx st0 mid2.storage_trace /\ mid2.gas_obs = [] /\
      ~t1.vs_halted /\ ~t2.vs_halted /\
      t1.vs_current_bb = sm.cs_current_bb /\
      t1.vs_inst_idx = LENGTH sm.cs_current_insts /\
      t2.vs_current_bb = sn.cs_current_bb /\
      t2.vs_inst_idx = LENGTH sn.cs_current_insts /\
      alloca_history func t1 /\ alloca_history func t2 /\
      ghost_sites_placed ctx G2 t2 /\
      s0.vs_alloca_next <= t1.vs_alloca_next /\
      t1.vs_alloca_next <= t2.vs_alloca_next /\
      (!H. valid_horizon cx st0 H mid2.storage_trace ==>
        target_post H ctx func cenv cx es sa sm s0 mid1 pv bvt rb t1 /\
        ghost_inv_at (DF H) lo d cenv cx mid1 G1 tn1 t1 /\
        target_ptr_ok cenv pv rb G1 tn1 t1 /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
        expr_post H ctx func cenv cx e mid1 sm sn t1 mid2 v iop t2 /\
        expr_store_bound cx (expr_type e) v iop t2 /\
        ghost_inv_at (DF H) lo d cenv cx mid2 G2 tn2 t2 /\
        ptr_val_ok cx (post_value_type cenv e) v iop G2 tn2 t2 /\
        (~is_word_type (post_value_type cenv e) ==>
         ptr_buf_ok cenv e iop G2 t2) /\
        ghost_kept_at lo cenv mid1 sm G1 tn1 t1 G2 tn2 /\
        ctor_immutable_kept lo
          (expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
          cenv cx s0 tn0 t2 tn2) ==>
      gas_outcome_full_mods F
        (DF, lo, gas_explicit_sites ctx shadow_ctx, ctx, func, PG)
        cenv.ce_modules cx st0 (extend_place cx pv (ValueSubscript v))
        (mid2, t2, G2, tn2)
        (\H res ee G tn t. ?pv'. res = INL pv' /\
          target_post H ctx func cenv cx es sa sb s0 ee pv' vt r t /\
          t.vs_current_bb = sb.cs_current_bb /\
          t.vs_inst_idx = LENGTH sb.cs_current_insts /\
          alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
          ghost_sites_placed ctx G t /\
          ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
          target_ptr_ok cenv pv' r G tn t /\
          ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
          ctor_immutable_kept lo
            (expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
            cenv cx s0 tn0 t tn)
        (\H res ee gt q. expr_exit res q)
End

(* The index is compiled right after the base, in both kinds of subscript. *)
Theorem ci_mono_from_eq[local]:
  f s = (x, s') ==> (!s. ci_mono s (SND (f s))) ==> ci_mono s s'
Proof
  rpt strip_tac >> first_x_assum (qspec_then `s` mp_tac) >> simp[]
QED

Theorem target_subscript_compile_cut:
  !cfn ce bt e st rb sm iop sn r sb.
    (!ce ty e st. ci_mono st (SND (cfn ce ty e st))) /\
    compile_get_target_ptr cfn ce bt st = (rb, sm) /\
    lower_value cfn ce (expr_type e) e sm = (iop, sn) /\
    compile_get_target_ptr cfn ce (SubscriptTarget bt e) st = (r, sb) ==>
    ci_mono st sm /\ ci_mono sm sn /\ ci_mono sm sb /\
    ((case SND (SND rb) of
       SOME (MapPT kt _) => ~is_bytestring_type kt \/ bytestring_literal_hash e = NONE
     | SOME (ValPT (TupleT _)) => F
     | _ => T) ==> ci_mono sn sb)
Proof
  rpt gen_tac >> strip_tac >>
  `ci_mono st sm` by
    (qpat_assum `compile_get_target_ptr _ _ bt st = _`
       (mp_tac o MATCH_MP ci_mono_from_eq) >> simp[ci_mono_compile_get_target_ptr_cfn]) >>
  `ci_mono sm sn` by
    (qpat_assum `lower_value _ _ _ _ sm = _`
       (mp_tac o MATCH_MP ci_mono_from_eq) >> simp[ci_mono_lower_value_cfn]) >>
  qpat_x_assum `compile_get_target_ptr _ _ bt st = _` mp_tac >>
  Cases_on `compile_target_reference cfn ce bt st` >>
  PairCases_on `q` >> simp[compile_get_target_ptr_def, comp_bind_def, comp_return_def] >>
  strip_tac >> gvs[] >>
  qpat_x_assum `compile_get_target_ptr _ _ (SubscriptTarget _ _) _ = _`
    (mp_tac o AP_TERM ``SND : (operand # data_location option # place_ty option) # compile_state -> compile_state``) >>
  simp[compile_get_target_ptr_def, compile_target_reference_def,
       comp_bind_def, comp_return_def, pairTheory.ELIM_UNCURRY, LET_THM] >>
  Cases_on `q2` >> simp[comp_bind_def, comp_return_def, pairTheory.ELIM_UNCURRY]
  >- (strip_tac >> gvs[] >>
      simp[ci_mono_compile_array_subscript, ci_mono_compile_ptr_load] >>
      irule ci_mono_trans >> qexists_tac `sn` >>
      simp[ci_mono_compile_array_subscript, ci_mono_compile_ptr_load]) >>
  rename1 `compile_target_reference _ _ _ _ = (((_,_,SOME pt),_),_)` >> Cases_on `pt` >> simp[comp_bind_def, comp_return_def, pairTheory.ELIM_UNCURRY]
  >- (rename1 `compile_target_reference _ _ _ _ = (((_,_,SOME (MapPT kt vt)),_),_)` >>
      Cases_on `is_bytestring_type kt` >>
      simp[lower_mapping_key_def, comp_bind_def, comp_return_def, pairTheory.ELIM_UNCURRY]
      >- (Cases_on `bytestring_literal_hash e` >>
          simp[comp_bind_def, comp_return_def, pairTheory.ELIM_UNCURRY] >>
          strip_tac >> gvs[ci_mono_compile_mapping_subscript] >>
          `ci_mono sn (SND (compile_mapping_subscript q0 (FST (compile_bytestring_hash iop sn))
             (SND (compile_bytestring_hash iop sn))))` by
            (irule ci_mono_trans >> qexists_tac `SND (compile_bytestring_hash iop sn)` >>
             simp[ci_mono_compile_bytestring_hash,ci_mono_compile_mapping_subscript]) >>
          simp[] >> irule ci_mono_trans >> qexists_tac `sn` >> simp[]) >>
      strip_tac >> gvs[ci_mono_compile_mapping_subscript] >>
      irule ci_mono_trans >> qexists_tac `sn` >> simp[ci_mono_compile_mapping_subscript]) >>
  rename1 `compile_target_reference _ _ _ _ = (((_,_,SOME (ValPT ty)),_),_)` >> Cases_on `ty` >>
  simp[comp_bind_def, comp_return_def, pairTheory.ELIM_UNCURRY] >>
  strip_tac >> gvs[compile_tuple_subscript_def,ci_mono_emit_op] >>
  simp[ci_mono_compile_array_subscript,ci_mono_compile_ptr_load] >>
  irule ci_mono_trans >> qexists_tac `sn` >>
  simp[ci_mono_compile_array_subscript,ci_mono_compile_ptr_load]
QED

(* The same exception exits whatever the success type of the source result. *)
Theorem expr_exit_INR_retype:
  expr_exit (INR y : 'a + exception) r ==> expr_exit (INR y : 'b + exception) r
Proof
  Cases_on `y` >> Cases_on `r` >> simp[expr_exit_def] >>
  TRY (rename1 `Error er` >> Cases_on `er` >> simp[expr_exit_def])
QED

Theorem gas_shadow_compile_result:
  gas_shadow_compiles f g ==>
  f s = (x,s') /\ gas_shadow_state s t ==>
  ?t'. g t = (x,t') /\ gas_shadow_state s' t'
Proof
  strip_tac >> strip_tac >>
  Cases_on `g t` >> drule_all gas_shadow_step >> simp[]
QED

Theorem target_subscript_index_post_type:
  well_typed_expr env e /\ subscript_vtype bvt e = SOME vt ==>
  post_value_type cenv e = expr_type e
Proof
  strip_tac >>
  Cases_on `?ty abstract fid args drv. e = Call ty (IntCall abstract fid) args drv`
  >- (gvs[] >> rename1 `Call ity (IntCall abstract fid) args drv` >>
      PairCases_on `fid` >> fs[well_typed_expr_def, expr_type_def] >>
      qpat_assum `well_formed_type env.type_defs ity` mp_tac >>
      qpat_assum `subscript_vtype bvt (Call ity (IntCall _ _) _ _) = SOME vt` mp_tac >>
      rpt (pop_assum kall_tac) >> rpt strip_tac >>
      `is_int_type ity \/ hashmap_key_type ity` by
        (Cases_on `bvt`
         >- (rename1 `Type bty` >> Cases_on `bty` >>
             gvs[subscript_vtype_def, expr_type_def, AllCaseEqs()]) >>
         gvs[subscript_vtype_def, expr_type_def, AllCaseEqs()] >>
         metis_tac[exprSimMapKeyTheory.arg_type_fits_hashmap_key]) >>
      Cases_on `ity` >>
      gvs[is_int_type_def, hashmap_key_type_def, post_value_type_def,
          is_word_type_def, is_bytestring_type_def] >>
      rename1 `BaseT key` >> Cases_on `key` >>
      gvs[is_int_type_def, hashmap_key_type_def, post_value_type_def,
          is_word_type_def, is_bytestring_type_def] >>
      rename1 `BytesT bd` >> Cases_on `bd` >>
      gvs[is_word_type_def, is_bytestring_type_def, well_formed_type_def,
          evaluate_type_def, AllCaseEqs()]) >>
  irule post_value_type_not_int_call >> metis_tac[]
QED

(* The base prefix is emitted in all branches, but the index prefix is
   emitted only in the non-tuple, non-prehashed branch. *)
Theorem target_subscript_prefix_code_full[local]:
  compile_get_target_ptr compile_expr cenv (SubscriptTarget bt e) sa = (r,sb) /\
  compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
    (gas_shadow_target (SubscriptTarget bt e)) shadow_sa = (r,shadow_sb) /\
  gas_shadow_state sa shadow_sa /\
  fn_has_code sa sb func /\ fn_has_code shadow_sa shadow_sb shadow_func ==>
  ?rb sm shadow_sm.
    compile_get_target_ptr compile_expr cenv bt sa = (rb,sm) /\
    compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
      (gas_shadow_target bt) shadow_sa = (rb,shadow_sm) /\
    gas_shadow_state sm shadow_sm /\
    fn_has_code sa sm func /\ fn_has_code sm sb func /\
    fn_has_code shadow_sa shadow_sm shadow_func /\
    sa.cs_next_var <= sm.cs_next_var /\
    ((case SND (SND rb) of
       SOME (MapPT kt _) => ~is_bytestring_type kt \/ bytestring_literal_hash e = NONE
     | SOME (ValPT (TupleT _)) => F
     | _ => T) ==>
     ?iop sn shadow_sn.
       lower_value compile_expr cenv (expr_type e) e sm = (iop,sn) /\
       lower_value compile_expr (gas_shadow_env T cenv) (expr_type e)
         (gas_shadow_expr e) shadow_sm = (iop,shadow_sn) /\
       gas_shadow_state sn shadow_sn /\
       sm.cs_next_var <= sn.cs_next_var /\
       fn_has_code sm sn func /\ fn_has_code sn sb func /\
       fn_has_code shadow_sm shadow_sn shadow_func)
Proof
  strip_tac >>
  Cases_on `compile_get_target_ptr compile_expr cenv bt sa` >>
  rename1 `compile_get_target_ptr _ _ bt sa = (rb,sm)` >>
  Cases_on `lower_value compile_expr cenv (expr_type e) e sm` >>
  rename1 `lower_value _ _ _ e sm = (iop,sn)` >>
  `?shadow_sm.
     compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
       (gas_shadow_target bt) shadow_sa = (rb,shadow_sm) /\
     gas_shadow_state sm shadow_sm` by
    (irule (MATCH_MP gas_shadow_compile_result gas_shadow_stmt_get_target_ptr_env) >>
     qexists_tac `sa` >> simp[]) >>
  `?shadow_sn.
     lower_value compile_expr (gas_shadow_env T cenv) (expr_type e)
       (gas_shadow_expr e) shadow_sm = (iop,shadow_sn) /\
     gas_shadow_state sn shadow_sn` by
    (irule (MATCH_MP gas_shadow_compile_result gas_shadow_stmt_lower_value_env) >>
     qexists_tac `sm` >> simp[]) >>
  qpat_assum `compile_get_target_ptr _ _ (SubscriptTarget _ _) sa = _`
    (mp_then (Pos last) mp_tac target_subscript_compile_cut) >>
  simp[compile_expr_ci_mono] >> strip_tac >>
  qpat_x_assum `compile_get_target_ptr _ _ (gas_shadow_target (SubscriptTarget _ _)) shadow_sa = _`
    (assume_tac o SIMP_RULE std_ss [gas_shadow_expr_def]) >>
  qpat_assum `compile_get_target_ptr _ _ (SubscriptTarget _ _) shadow_sa = _`
    (mp_then (Pos last) mp_tac target_subscript_compile_cut) >>
  simp[compile_expr_ci_mono, gas_shadow_expr_type,
       gasShadowCompilePureTheory.gas_shadow_bytestring_literal_hash] >> strip_tac >>
  fs[ci_mono_def] >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func /\
   fn_has_code shadow_sa shadow_sm shadow_func /\
   fn_has_code shadow_sm shadow_sb shadow_func` by metis_tac[fn_has_code_split] >>
  simp[] >> strip_tac >> fs[] >> metis_tac[fn_has_code_split]
QED

(* The ordinary branch actually emits both index intervals.  Start from
   the successful base boundary, retaining replay for arbitrary gas tails. *)
Theorem target_subscript_ctor_immutable_kept:
  ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr bt))
    cenv cx s tn t tt /\
  ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx t tt u tu ==>
  ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
    cenv cx s tn u tu
Proof
  strip_tac >>
  irule ctor_immutable_kept_accesses_mono >>
  qexists_tac `expr_accesses cenv.ce_modules (target_to_expr bt) ++
               expr_accesses cenv.ce_modules e` >>
  reverse conj_tac >- (irule ctor_immutable_kept_append >> qexistsl_tac [`t`,`tt`] >> simp[]) >>
  simp[vyperSubscriptOverlapTheory.expr_accesses_def,
       vyperSubscriptOverlapTheory.target_to_expr_def,
       vyperSubscriptOverlapTheory.accesses_expr_def,
       vyperSubscriptOverlapTheory.reached_functions_def,
       vyperTypeCallGraphTheory.int_calls_expr_def,
       listTheory.MAP_APPEND, listTheory.FLAT_APPEND,
       listTheory.MEM_APPEND, listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
  metis_tac[]
QED

Theorem target_subscript_ordinary_cont_full[local]:
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  body_base_target_full_ok_mods mods exps cx (SubscriptTarget bt e) /\
  body_const_cells_agree mods cx env es /\
  target_pre_mods mods cenv cx env (SubscriptTarget bt e) es /\
  subscript_tail_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cenv cx env bt e es /\
  well_typed_expr env e /\ subscript_vtype bvt e = SOME vt /\
  type_place_target env bt = SOME bvt /\
  type_place_target env (SubscriptTarget bt e) = SOME vt /\
  compile_get_target_ptr compile_expr cenv bt sa = (rb,sm) /\
  compile_get_target_ptr compile_expr cenv (SubscriptTarget bt e) sa = (r,sb) /\
  lower_value compile_expr cenv (expr_type e) e sm = (iop,sn) /\
  (case SND (SND rb) of
     SOME (MapPT kt _) => ~is_bytestring_type kt \/ bytestring_literal_hash e = NONE
   | _ => T) /\
  lower_value compile_expr (gas_shadow_env T cenv) (expr_type e)
    (gas_shadow_expr e) shadow_sm = (iop,shadow_sn) /\
  gas_shadow_state sm shadow_sm /\ gas_shadow_state sn shadow_sn /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\
  MEM func ctx.ctx_functions /\ MEM shadow_func shadow_ctx.ctx_functions /\
  fn_has_code sm sn func /\ fn_has_code sn sb func /\
  fn_has_code shadow_sm shadow_sn shadow_func /\ fn_inst_ids_distinct func /\
  sa.cs_next_var <= sm.cs_next_var /\ sm.cs_next_var <= sn.cs_next_var /\
  local_ptrs_reserved cenv sa /\ (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
          not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
          not_fresh_at sa x) /\
  gas_admissible (bind (eval_base_place cx bt)
    (\p. bind (bind (eval_expr cx e) (read_result cx))
              (\v. extend_place cx p (ValueSubscript v)))) target_res_ok es /\
  return_buf_frame d cenv sa s0 /\
  (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s0 /\
    storage_well_formed_on cx es (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
  (!tail. eval_base_place cx bt
    (es with gas_obs := gas_explicit marks s0.vs_gas_readings ++ tail) =
    (INL pv, mid1 with gas_obs := tail)) /\
  storage_trace_domain cx st0 mid1.storage_trace /\
  ~t1.vs_halted /\ mid1.gas_obs = [] /\
  (!H. valid_horizon cx st0 H mid1.storage_trace ==>
    target_post H ctx func cenv cx es sa sm s0 mid1 pv bvt rb t1 /\
    t1.vs_current_bb = sm.cs_current_bb /\
    t1.vs_inst_idx = LENGTH sm.cs_current_insts /\
    alloca_history func t1 /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp t1) /\
    ghost_sites_placed ctx G1 t1 /\
    s0.vs_alloca_next <= t1.vs_alloca_next /\
    ghost_inv_at (DF H) lo d cenv cx mid1 G1 tn1 t1 /\
    target_ptr_ok cenv pv rb G1 tn1 t1 /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
    ctor_immutable_kept lo (vyperSubscriptOverlap$expr_accesses cenv.ce_modules (target_to_expr bt))
      cenv cx s0 tn0 t1 tn1) /\
  (!H. valid_horizon cx st0 H mid1.storage_trace ==>
    gas_origin_ptr_path F (DF H, lo, gas_explicit_sites ctx shadow_ctx, ctx, func, PG)
      (s0,G0,tn0) marks (OK t1,G1,tn1)) ==>
  gas_outcome_full_mods F
    (DF, lo, gas_explicit_sites ctx shadow_ctx, ctx, func, PG)
    cenv.ce_modules cx st0
    (bind (bind (eval_expr cx e) (read_result cx))
          (\v. extend_place cx pv (ValueSubscript v))) (mid1,t1,G1,tn1)
    (\H res ee G tn t. ?p. res = INL p /\
      target_post H ctx func cenv cx es sa sb s0 ee p vt r t /\
      t.vs_current_bb = sb.cs_current_bb /\
      t.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func t /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
      ghost_sites_placed ctx G t /\
      s0.vs_alloca_next <= t.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
      target_ptr_ok cenv p r G tn t /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      ctor_immutable_kept lo (vyperSubscriptOverlap$expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
        cenv cx s0 tn0 t tn)
    (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
      (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >>
  `mid1 with gas_obs := [] = mid1` by simp[evaluation_state_component_equality] >>
  `eval_base_place cx bt
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
     (INL pv, mid1)` by
    (qpat_assum `!tail. eval_base_place _ _ _ = _`
       (qspec_then `[]` mp_tac) >> REWRITE_TAC [APPEND_NIL] >>
     qpat_assum `mid1 with gas_obs := [] = mid1` (fn th => REWRITE_TAC [th])) >>
  `expr_sim_inv_mods mods cenv cx env mid1` by
    (irule eval_base_place_mods_inv >>
     qpat_assum `eval_base_place cx bt _ = (INL pv,mid1)` (irule_at Any) >>
     fs[target_pre_mods_def,target_indices_pre_mods_def]) >>
  `expr_body_pre_mods mods cenv cx env e mid1` by
    fs[target_pre_mods_def,target_indices_pre_mods_def] >>
  `body_const_cells_agree mods cx env mid1` by
    (irule body_const_cells_agree_base >>
     qpat_assum `eval_base_place cx bt _ = (INL pv,mid1)` (irule_at Any) >> simp[]) >>
  `body_expr_full_ok_mods mods exps cx e` by
    (fs[bodyFullPredsModsTheory.body_base_target_full_ok_mods_def] >>
     first_x_assum irule >> metis_tac[]) >>
  `expr_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
     cenv cx (expr_type e) e mid1` by
    (irule (iffLR expr_sim_full_mods_widened) >>
     qpat_assum `body_expr_full_ok_mods _ _ _ _`
       (strip_assume_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
     metis_tac[]) >>
  suspend "index_run"
QED

Resume target_subscript_ordinary_cont_full[index_run]:
  `valid_horizon cx st0 (storage_trace_horizon mid1.storage_trace)
     mid1.storage_trace` by fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==>
    target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon mid1.storage_trace` (drule_then strip_assume_tac)) >>
  `!fn inst s. frag_reachable ctx func t1 fn inst s ==>
    dalloca_fmp_headroom inst s` by
    (`!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
       metis_tac[bodyFullIfExpReachTheory.body_inv_no_phi_mods] >>
     qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==>
       gas_origin_ptr_path F _ (s0,G0,tn0) marks (OK t1,G1,tn1)`
       (qspec_then `storage_trace_horizon mid1.storage_trace` (drule_then assume_tac)) >>
     qpat_assum `gas_origin_ptr_path F _ (s0,G0,tn0) marks (OK t1,G1,tn1)`
       (mp_then (Pos hd) mp_tac bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom) >>
     asm_rewrite_tac[]) >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok mid1` by
    (simp[gas_admissible_def] >> rpt strip_tac >>
     Cases_on `res` >- simp[expr_res_ok_def] >> rename1 `INR ex` >>
     `target_res_ok (INR ex : eval_result + exception)` suffices_by
       simp[target_res_ok_def, expr_res_ok_def] >>
     qpat_x_assum `gas_admissible (bind (eval_base_place _ _) _) _ _`
       (mp_tac o REWRITE_RULE [gas_admissible_def]) >>
     disch_then (qspec_then `gas_explicit marks s0.vs_gas_readings ++ gs` mp_tac) >>
     qpat_assum `!tail. eval_base_place _ _ _ = _`
       (qspec_then `gs` assume_tac) >>
     simp[Once bind_def] >> simp[Once bind_def] >> gvs[]) >>
  `local_ptrs_reserved cenv sm` by metis_tac[local_ptrs_reserved_next_var] >>
  `return_buf_frame d cenv sm t1` by
    (irule return_buf_frame_frame >>
     qexistsl_tac [`cenv`, `s0`, `sa`] >> fs[target_post_def]) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`, `sm`, `sn`, `shadow_sm`, `shadow_sn`, `iop`,
                           `t1`, `G1`, `tn1`] mp_tac) >>
  impl_tac
  >- (asm_rewrite_tac[] >> rpt conj_tac
      >- metis_tac[not_fresh_at_mono]
      >- metis_tac[not_fresh_at_mono] >>
      gen_tac >> strip_tac >>
      qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> _`
        (qspec_then `H` (drule_then strip_assume_tac)) >>
      fs[target_post_def]) >>
  strip_tac >>
  suspend "compose_index"
QED

Resume target_subscript_ordinary_cont_full[compose_index]:
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full_mods F _ _ _ _ (bind (eval_expr cx e) _) _ idxQ idxR` >>
  irule gas_outcome_full_mods_bind_all >>
  rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >>
      qexistsl_tac [`mid`, `t`, `v`] >> fs[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[])
  >~ [`storage_trace_frame (bind _ _)`]
  >- (irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_read_result])
  >~ [`storage_trace_frame _`]
  >- simp[storage_trace_frame_extend_place] >>
  qexists_tac `\H res ee G tn t. idxQ H res ee G tn t /\ ~t.vs_halted /\
                                 ee.gas_obs = []` >>
  conj_tac
  >~ [`storage_trace_domain _ _ _`]
  >- suspend "tail" >>
  irule gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ (bind (eval_expr _ _) _) _ _ _`
    (irule_at Any) >>
  conj_tac >- simp[] >>
  simp[Abbr `idxR`] >> rpt strip_tac >>
  Cases_on `res`
  >- fs[expr_exit_INL] >>
  simp[] >> conj_tac
  >- (qpat_x_assum `expr_exit (INR _) _`
        (MATCH_ACCEPT_TAC o MATCH_MP expr_exit_INR_retype)) >>
  fs[halt_exit_def]
QED

Resume target_subscript_ordinary_cont_full[tail]:
  `post_value_type cenv e = expr_type e` by
    metis_tac[target_subscript_index_post_type] >>
  qx_genl_tac [`marks2`, `res2`, `mid2`, `G2`, `tn2`, `t2`] >>
  BETA_TAC >> strip_tac >> disj1_tac >>
  qunabbrev_tac `idxQ` >> RULE_ASSUM_TAC BETA_RULE >>
  `valid_horizon cx st0 (storage_trace_horizon mid2.storage_trace)
     mid2.storage_trace` by fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> _`
    (qspec_then `storage_trace_horizon mid2.storage_trace` (drule_then strip_assume_tac)) >>
  qpat_x_assum `res2 = INL _` SUBST_ALL_TAC >>
  qexists_tac `v` >> simp[] >>
  `mid2 with gas_obs := [] = mid2` by simp[evaluation_state_component_equality] >>
  `bind (eval_expr cx e) (read_result cx)
     (mid1 with gas_obs := gas_explicit marks2 t1.vs_gas_readings) =
     (INL v, mid2)` by
    (qpat_assum `!tail. bind _ _ _ = _`
       (qspec_then `[]` mp_tac) >> REWRITE_TAC [APPEND_NIL] >>
     qpat_assum `mid2 with gas_obs := [] = mid2` (fn th => REWRITE_TAC [th])) >>
  `!H. valid_horizon cx st0 H mid2.storage_trace ==>
       valid_horizon cx st0 H mid1.storage_trace` by
    (rpt strip_tac >>
     qspecl_then [`bind (eval_expr cx e) (read_result cx)`,
                  `mid1 with gas_obs := gas_explicit marks2 t1.vs_gas_readings`,
                  `INL v`, `mid2`]
       mp_tac (Q.GENL [`f`, `st`, `res`, `st'`] valid_horizon_frame) >>
     simp[storage_trace_frame_bind_all, evaluate_storage_trace_frame,
          storage_trace_frame_read_result]) >>
  qpat_assum `post_value_type cenv e = expr_type e`
    (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> assume_tac th) >>
  qpat_x_assum `subscript_tail_full _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [subscript_tail_full_def]) >>
  disch_then (qspecl_then [`st0`, `vt`, `bvt`, `sa`, `sm`, `sn`, `sb`, `rb`,
                           `iop`, `r`, `s0`, `G0`, `tn0`, `pv`, `v`,
                           `gas_explicit marks s0.vs_gas_readings`,
                           `gas_explicit marks2 t1.vs_gas_readings`,
                           `mid1`, `t1`, `G1`, `tn1`, `mid2`, `t2`, `G2`,
                           `tn2`] assume_tac) >>
  suspend "pack_tail"
QED

Resume target_subscript_ordinary_cont_full[pack_tail]:
  irule gas_outcome_full_mods_post_source_exit >>
  qpat_x_assum `_ ==> gas_outcome_full_mods F _ _ _ _ (extend_place _ _ _) _ _ _`
    (irule_at Any) >>
  BETA_TAC >> asm_rewrite_tac[] >> simp[] >> rpt conj_tac
  >~ [`gas_admissible (extend_place _ _ _) _ _`]
  >- (simp[gas_admissible_def] >> rpt strip_tac >>
      qpat_x_assum `gas_admissible (bind (eval_base_place _ _) _) _ _`
        (mp_tac o REWRITE_RULE [gas_admissible_def]) >>
      disch_then (qspecl_then
        [`gas_explicit marks s0.vs_gas_readings ++
          (gas_explicit marks2 t1.vs_gas_readings ++ gs)`, `res`, `ee`]
        mp_tac) >>
      disch_then match_mp_tac >>
      qpat_assum `!tail. bind _ _ _ = _`
        (qspec_then `gs` (fn th =>
           `bind (bind (eval_expr cx e) (read_result cx))
              (\v. extend_place cx pv (ValueSubscript v))
              (mid1 with gas_obs := gas_explicit marks2 t1.vs_gas_readings ++ gs) =
            (res, ee)` by asm_simp_tac (srw_ss()) [Once bind_def, th])) >>
      qpat_assum `!tail. eval_base_place _ _ _ = _`
        (qspec_then `gas_explicit marks2 t1.vs_gas_readings ++ gs`
           (fn th => asm_simp_tac (srw_ss()) [Once bind_def, th])))
  >~ [`expr_sim_inv_mods _ _ _ _ mid1`]
  >- metis_tac[bodyInvCodePropsTheory.contract_inv_cenv_modules]
  >- (gen_tac >> strip_tac >>
      `valid_horizon cx st0 H mid1.storage_trace` by metis_tac[] >>
      qpat_x_assum `!H. valid_horizon _ _ H mid2.storage_trace ==>
                        valid_horizon _ _ H mid1.storage_trace` kall_tac >>
      qpat_x_assum `!H. valid_horizon _ _ H mid1.storage_trace ==>
    target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
        drule >>
      qpat_x_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> _`
        drule >> strip_tac >> strip_tac >>
      qpat_x_assum `INL v = INL _` (SUBST_ALL_TAC o SIMP_RULE (srw_ss()) []) >>
      simp[] >> irule target_subscript_ctor_immutable_kept >>
      qexistsl_tac [`t1`,`tn1`] >> simp[])
  >- (rpt gen_tac >> disch_then (qx_choose_then `p` strip_assume_tac) >>
      qexists_tac `p` >> simp[] >>
      fs[target_post_def] >>
      drule_then ACCEPT_TAC bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp) >>
  rpt gen_tac >> strip_tac >>
  `res <> INR HaltException` by
    (disch_then (fn eq =>
       qpat_assum `extend_place cx pv (ValueSubscript v) _ = _`
         (mp_tac o REWRITE_RULE [eq])) >> simp[extend_place_nh]) >>
  `!u. expr_exit res (Halt u) ==> res = INR HaltException` by
    (POP_ASSUM_LIST (K all_tac) >>
     gen_tac >> Cases_on `res` >> simp[expr_exit_def] >>
     Cases_on `y` >> simp[expr_exit_def]) >>
  simp[halt_exit_def] >> metis_tac[]
QED


Finalise target_subscript_ordinary_cont_full[local]

(* Read the base operand at the actual successful source endpoint. *)
Theorem target_subscript_prehash_base[local]:
  target_post H ctx func cenv cx es sa sm s0 mid1 pv bvt rb t1 /\
  SND (SND rb) = SOME (MapPT kt mvt) ==>
  bvt = HashMapT kt mvt /\
  ?tr base_slot. pv = HashMapRef tr base_slot kt mvt /\
    FST (SND rb) = SOME (slot_loc tr) /\ eval_operand (FST rb) t1 = SOME base_slot
Proof
  Cases_on `bvt` >> simp[target_post_def, value_type_place_def] >> strip_tac >>
  Cases_on `pv` >> gvs[place_ptr_rel_def] >>
  rename1 `place_ptr_rel _ _ _ (PlaceR p) _ _ _` >>
  Cases_on `p` >> gvs[place_ptr_rel_def]
QED

(* Typing identifies the source encoding; the literal evaluation itself
   is independent of the observation list. *)
Theorem target_subscript_prehash_literal[local]:
  expr_body_pre_mods mods cenv cx env e m /\ is_bytestring_type (expr_type e) /\
  bytestring_literal_hash e = SOME h ==>
  ?v. (!s. bind (eval_expr cx e) (read_result cx) s = (INL v,s)) /\
      h = encode_hashmap_key (expr_type e) v
Proof
  strip_tac >> drule exprSimBopBytestringTheory.comparison_hash_literal >>
  disch_then (qspec_then `cx` (qx_choose_then `v` strip_assume_tac)) >>
  qexists_tac `v` >> simp[] >>
  qpat_assum `!s. bind _ _ s = _` (qspec_then `m` assume_tac) >>
  drule_all (REWRITE_RULE [ETA_AX] expr_body_pre_eval_mods) >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    gvs[expr_body_pre_mods_def, expr_sim_inv_mods_def, env_consistent_def,
        env_context_consistent_def] >>
  qpat_x_assum `is_bytestring_type _`
    (strip_assume_tac o REWRITE_RULE [exprSimConvertBytesTheory.bytestring_type_cases]) >>
  gvs[vyperTypeExprSoundnessTheory.value_runtime_typed_def, evaluate_type_def,
      vyperTypingTheory.value_has_type_def, vyperStorageTheory.encode_hashmap_key_def,
      vyperMiscTheory.n2w_o_ORD_eq, byteTheory.word_of_bytes_be_def]
QED

Theorem target_subscript_prehash_dst[local]:
  compile_mapping_subscript bop key sm = (slot,sb) /\ slot = Var x ==>
  not_fresh_at sb x
Proof
  strip_tac >> drule exprSimMapKeyTheory.compile_mapping_subscript_parts >> strip_tac >>
  qpat_x_assum `emit_op SHA3 _ _ = _` mp_tac >>
  simp[emitHelperTheory.emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       fresh_id_def, fresh_var_def, emit_def, not_fresh_at_def,
       ASCIInumbersTheory.toString_inj] >> strip_tac >> gvs[]
QED

(* The mapping scratch prefix runs one ALLOCA. The linked site may already
   have an allocation, so use its resulting table entry, not the old frontier. *)
Theorem target_subscript_prehash_alloc64[local]:
  compile_alloc_buffer 64 a = (buf,b) /\ fn_has_code a b func /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv a /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at a x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at a x) /\
  alloca_history func s /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts /\ P H0 /\
  (!H : (bool # 256 word # type_value) list # num list.
    P H ==> stmt_state_rel H ctx func cenv cx es s /\
    ghost_inv_at (DF H) lo d cenv cx es G tn s) ==>
  ?p w u Gu tu.
    buf.buf_operand = Var p /\ not_fresh_at b p /\
    MEM (mk_inst a.cs_next_id ALLOCA [Lit 64w] [p]) (fn_insts func) /\
    lookup_var p u = SOME w /\ ptr_covers Gu tu p u 64 /\
    FLOOKUP Gu p = SOME (w2n w,64) /\
    FLOOKUP u.vs_allocas a.cs_next_id = SOME (w2n w,64) /\
    lo <= w2n w /\ w2n w + 64 < dimword (:256) /\
    w2n w + 64 <= u.vs_alloca_next /\
    (!aid e. FLOOKUP s.vs_allocas aid = SOME e ==>
             FLOOKUP u.vs_allocas aid = SOME e) /\
    (!aid off sz. aid < a.cs_next_id /\ FLOOKUP s.vs_allocas aid = SOME (off,sz) ==>
          regions_disjoint (w2n w) 64 off sz) /\
    (!name off sz. local_region cenv es.scopes u name off sz ==>
          regions_disjoint (w2n w) 64 off sz) /\
    u.vs_memory = s.vs_memory /\ u.vs_labels = s.vs_labels /\ ~u.vs_halted /\
    (!x. not_fresh_at a x ==> lookup_var x u = lookup_var x s /\
       FLOOKUP Gu x = FLOOKUP G x /\ op_taint tu (Var x) = op_taint tn (Var x)) /\
    (!i. i IN tu.t_mem /\ i < s.vs_alloca_next ==> i IN tn.t_mem) /\
    u.vs_current_bb = b.cs_current_bb /\ u.vs_inst_idx = LENGTH b.cs_current_insts /\
    alloca_history func u /\ allocas_from lo u /\ s.vs_alloca_next <= u.vs_alloca_next /\
    (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx Gu u) /\
    (!H. P H ==> gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK u,Gu,tu) /\ stmt_state_rel H ctx func cenv cx es u /\
      ghost_inv_at (DF H) lo d cenv cx es Gu tu u)
Proof
  strip_tac >>
  `stmt_state_rel H0 ctx func cenv cx es s` by metis_tac[] >>
  `64 < dimword (:256)` by simp[wordsTheory.dimword_def] >>
  drule_all exprSimAllocTheory.buffer_alloc_code >> strip_tac >>
  drule_all exprSimAllocTheory.literal_alloc_buffer_run >> strip_tac >>
  rename1 `buf.buf_operand = Var p` >>
  `!x. not_fresh_at a x ==> x <> p` by
    (drule loweringHaltTheory.compile_alloc_buffer_parts >> strip_tac >>
     rpt strip_tac >> gvs[]) >>
  `b.cs_current_bb = a.cs_current_bb /\
   b.cs_current_insts = a.cs_current_insts ++ [mk_inst a.cs_next_id ALLOCA [Lit 64w] [p]]` by
    (drule loweringHaltTheory.compile_alloc_buffer_emission >> strip_tac >>
     drule emitHelperPropsTheory.emit_inst_extends >> strip_tac >> gvs[]) >>
  `emitted_insts a b = [mk_inst a.cs_next_id ALLOCA [Lit 64w] [p]] /\
   MEM (mk_inst a.cs_next_id ALLOCA [Lit 64w] [p]) (fn_insts func)` by
    (simp[emitted_insts_def, rich_listTheory.DROP_LENGTH_APPEND] >>
     drule loweringHaltTheory.compile_alloc_buffer_parts >> strip_tac >> gvs[]) >>
  suspend "endpoint"
QED

Resume target_subscript_prehash_alloc64[endpoint]:
  rename1 `run_inst_seq (emitted_insts a b) s = OK raw` >>
  `step_inst_base (mk_inst a.cs_next_id ALLOCA [Lit 64w] [p]) s = OK raw` by
    (Cases_on `step_inst_base (mk_inst a.cs_next_id ALLOCA [Lit 64w] [p]) s` >>
     gvs[run_inst_seq_def]) >>
  `raw.vs_current_bb = s.vs_current_bb /\ raw.vs_labels = s.vs_labels /\
   raw.vs_halted = s.vs_halted /\ s.vs_alloca_next <= raw.vs_alloca_next` by
    (qpat_x_assum `step_inst_base _ s = OK raw` mp_tac >>
     Cases_on `FLOOKUP s.vs_allocas a.cs_next_id`
     >- (simp[venomExecSemanticsTheory.step_inst_base_opcode_eqs, venomInstTheory.mk_inst_def,
              venomExecSemanticsTheory.exec_alloca_def] >>
         disch_then (SUBST1_TAC o SYM) >> simp[venomStateTheory.update_var_def]) >>
     rename1 `FLOOKUP s.vs_allocas a.cs_next_id = SOME site` >> PairCases_on `site` >>
     simp[venomExecSemanticsTheory.step_inst_base_opcode_eqs, venomInstTheory.mk_inst_def,
          venomExecSemanticsTheory.exec_alloca_def] >>
     disch_then (SUBST1_TAC o SYM) >> simp[venomStateTheory.update_var_def]) >>
  `allocas_from lo raw` by
    (irule (cj 1 ptrSafetyTransportTheory.step_inst_allocas_from) >>
     qexistsl_tac [`ctx`, `0`, `mk_inst a.cs_next_id ALLOCA [Lit 64w] [p]`, `s`] >>
     simp[venomExecSemanticsTheory.step_inst_non_invoke, venomInstTheory.mk_inst_def]) >>
  `w2n w + 64 <= raw.vs_alloca_next` by
    (qpat_assum `stmt_state_rel H0 _ _ _ _ _ raw` mp_tac >>
     simp_tac (srw_ss()) [stmt_state_rel_def, venomMemDefsTheory.alloca_inv_def,
          venomMemDefsTheory.alloca_next_valid_def] >> strip_tac >>
     qpat_assum `!id base sz. FLOOKUP raw.vs_allocas id = SOME (base,sz) ==> _`
       (drule_then ACCEPT_TAC)) >>
  `lo <= w2n w` by
    (qpat_assum `allocas_from lo raw` (mp_tac o REWRITE_RULE [ptrDisciplineTheory.allocas_from_def]) >>
     disch_then (drule_then ACCEPT_TAC)) >>
  qabbrev_tac `ins = mk_inst a.cs_next_id ALLOCA [Lit 64w] [p]` >>
  qabbrev_tac `Gu = step_prov PG G ins raw` >>
  qabbrev_tac `tu = step_taint ins s raw tn` >>
  qabbrev_tac `u = raw with vs_inst_idx := LENGTH b.cs_current_insts` >>
  suspend "pack"
QED

Resume target_subscript_prehash_alloc64[pack]:
  `ptr_covers Gu tu p raw 64` by
    (simp[Abbr `Gu`, Abbr `tu`, Abbr `ins`] >>
     drule_all allocationPtrTheory.alloca_step_ptr_covers >> simp[]) >>
  `FLOOKUP Gu p = SOME (w2n w,64)` by
    simp[Abbr `Gu`, Abbr `ins`, step_prov_def, out_prov_def, set_prov_def,
         venomInstTheory.mk_inst_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  `ins.inst_opcode = ALLOCA` by simp[Abbr `ins`, venomInstTheory.mk_inst_def] >>
  `alloca_history func u` by
    (qspecl_then [`[ins]`, `a`, `b`, `s`, `raw`] mp_tac
       bodyFullUnwrapRunTheory.emitted_alloca_history >>
     simp[Abbr `u`, venomInstTheory.is_terminator_def] >> fs[stmt_state_rel_def]) >>
  `!x. not_fresh_at a x ==> FLOOKUP Gu x = FLOOKUP G x /\
     op_taint tu (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >> `x <> p` by res_tac >>
     simp[Abbr `Gu`, Abbr `tu`, Abbr `ins`,
       bodyPtrPrecompileBuiltinsAllocationFrameTheory.alloca_ghost_frames]) >>
  `!i. i IN tu.t_mem /\ i < s.vs_alloca_next ==> i IN tn.t_mem` by
    (rpt strip_tac >>
     qpat_assum `i IN tu.t_mem` mp_tac >>
     simp[Abbr `tu`, Abbr `ins`] >>
     drule_all bodyPtrIfExpAllocKeptTheory.alloca_step_taint_below_frontier >>
     disch_then (qspec_then `tn` mp_tac) >> simp[]) >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME ins` by
    (drule_all fn_has_code_same_block >> strip_tac >>
     qexists_tac `bb` >> simp[] >>
     qpat_x_assum `!i. i < LENGTH [ins] ==> _` (qspec_then `0` mp_tac) >>
     simp[listTheory.EL]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by
    drule_then ACCEPT_TAC bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp >>
  `!H. gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,Gu,tu)`
    by suspend "path" >>
  `!H. P H ==> stmt_state_rel H ctx func cenv cx es u /\
       ghost_inv_at (DF H) lo d cenv cx es Gu tu u` by suspend "horizons" >>
  `lookup_var p raw = SOME w` by fs[venomStateTheory.eval_operand_def] >>
  `!name off sz. local_region cenv es.scopes u name off sz <=>
                 local_region cenv es.scopes raw name off sz` by
    simp[Abbr `u`, local_region_def, venomStateTheory.lookup_var_def] >>
  `!x. lookup_var x u = lookup_var x raw` by simp[Abbr `u`, venomStateTheory.lookup_var_def] >>
  `ptr_covers Gu tu p u 64 /\ allocas_from lo u` by
    (fs[Abbr `u`, ptr_covers_def, venomStateTheory.lookup_var_def,
        ptrDisciplineTheory.allocas_from_def] >> first_assum ACCEPT_TAC) >>
  `ghost_sites_placed ctx G s ==> ghost_sites_placed ctx Gu u` by
    (strip_tac >> qunabbrev_tac `Gu` >> qunabbrev_tac `u` >>
     qunabbrev_tac `ins` >> irule ghost_sites_placed_alloca >>
     qexists_tac `s` >> simp[] >> fs[stmt_state_rel_def]) >>
  qexistsl_tac [`p`, `w`, `u`, `Gu`, `tu`] >>
  fs[Abbr `u`] >> rpt conj_tac >> rpt strip_tac >> res_tac
QED

Resume target_subscript_prehash_alloc64[path]:
  gen_tac >>
  `gas_origin_ptr_edge F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,Gu,tu)` by
    (`LENGTH b.cs_current_insts = SUC s.vs_inst_idx` by simp[] >>
     map_every qunabbrev_tac [`u`, `Gu`, `tu`, `ins`] >>
     qpat_assum `LENGTH b.cs_current_insts = SUC s.vs_inst_idx`
       (fn th => pure_rewrite_tac[th]) >>
     irule bodyFullAllocGenericTheory.ifexp_alloca_origin_ptr_edge >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qexists_tac `bb` >> asm_rewrite_tac[]) >>
  irule (SIMP_RULE (srw_ss()) []
    (Q.INST [`left` |-> `[]`, `right` |-> `[]`]
      (SPEC_ALL (cj 2 fragGasOriginPtrTheory.gas_origin_ptr_path_rules)))) >>
  goal_assum (drule_at Any) >>
  irule (cj 1 fragGasOriginPtrTheory.gas_origin_ptr_path_rules) >> simp[Abbr `u`]
QED

Resume target_subscript_prehash_alloc64[horizons]:
  gen_tac >> strip_tac >>
  qpat_assum `!H. P H ==> _` (drule_then strip_assume_tac) >>
  simp[Abbr `u`, stmt_state_rel_inst_idx, ghostPcTransportPtrTheory.ghost_inv_at_inst_idx] >>
  conj_tac
  >- (qspec_then `H` drule_all exprSimAllocTheory.literal_alloc_buffer_run >>
      strip_tac >> gvs[]) >>
  simp[Abbr `Gu`, Abbr `tu`, Abbr `ins`] >>
  irule bodyFullAllocGenericTheory.compile_alloc_buffer_ghost_frame_at >> simp[] >>
  conj_tac >- (qexists_tac `a` >> simp[]) >>
  qexistsl_tac [`H`, `ctx`, `func`] >> simp[]
QED

Finalise target_subscript_prehash_alloc64[local]

(* The two stores may change the scratch allocation, but preserve every
   separated local payload and the immutable prefix. *)
Theorem target_subscript_prehash_ghost_frame[local]:
  ghost_inv_at D lo d cenv cx es G tn s /\
  local_ptrs_rel func cenv es.scopes s /\ local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!name a n. local_region cenv es.scopes s name a n ==> a+n <= b \/ b+64 <= a) /\
  (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
     FLOOKUP HG x = FLOOKUP G x /\ op_taint tm (Var x) = op_taint tn (Var x)) /\
  (!a n. a+n <= b \/ b+64 <= a ==>
     mem_bytes_at a n t.vs_memory = mem_bytes_at a n s.vs_memory) /\
  (!j. j < b \/ b+64 <= j ==> (j IN tm.t_mem <=> j IN tn.t_mem)) /\
  lo <= b /\ stor_taint_ok_at D tm t /\ allocas_from lo t /\ lo <= t.vs_alloca_next ==>
  ghost_inv_at D lo d cenv cx es HG tm t
Proof
  strip_tac >>
  `!name entry p sz w.
    lookup_scopes name es.scopes = SOME entry /\
    FLOOKUP cenv.ce_vars name = SOME (PtrVar (Var p) sz) /\ lookup_var p s = SOME w ==>
    !mem. mem_agree_outside tm.t_mem t.vs_memory mem ==>
      val_in_memory entry.type entry.value (w2n w) mem` by
    (rpt strip_tac >>
     `val_wf entry.type entry.value /\ type_memory_size entry.type <= sz` by
       (fs[local_ptrs_rel_def] >> metis_tac[]) >>
     `val_footprint entry.type entry.value <= sz` by
       metis_tac[exprSimPropsTheory.val_footprint_le, arithmeticTheory.LESS_EQ_TRANS] >>
     `local_region cenv es.scopes s name (w2n w) sz` by
       (simp[local_region_def] >> metis_tac[]) >>
     `w2n w + sz <= b \/ b+64 <= w2n w` by metis_tac[] >>
     `!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
       val_in_memory entry.type entry.value (w2n w) m` by
       (fs[ghost_inv_at_def] >> metis_tac[]) >>
     irule robustCopyTransportPtrTheory.robust_val_in_memory_copy_transport >>
     simp[] >> qexistsl_tac [`s.vs_memory`,`t.vs_memory`,`sz`,`w2n w`,`tn.t_mem`,`tm.t_mem`] >>
     simp[] >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  `mem_bytes_at 0 lo t.vs_memory = mem_bytes_at 0 lo s.vs_memory` by simp[] >>
  fs[ghost_inv_at_def] >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `not_fresh_at sa p` by (fs[local_ptrs_reserved_def] >> metis_tac[]) >>
      conj_tac >- (fs[ptr_covers_def] >> metis_tac[]) >> metis_tac[])
  >- (Cases_on `d` >- simp[return_buf_ptr_def] >>
      rename1 `return_buf_ptr (SOME r) cenv HG tm t` >> PairCases_on `r` >>
      gvs[return_buf_ptr_def, ptr_covers_def] >> metis_tac[])
  >- (rpt strip_tac >> `i < b` by decide_tac >> metis_tac[]) >>
  rpt strip_tac >> fs[local_ptrs_reserved_def] >> metis_tac[]
QED

Theorem target_subscript_prehash_store_ghost[local]:
  lookup_var p s = SOME (n2w b) /\ b < dimword (:256) /\
  eval_operand value s = SOME w /\ op_taint tn value = {} ==>
  step_prov PG G (mk_inst id MSTORE [Var p;value] []) (mstore b w s) = G /\
  step_taint (mk_inst id MSTORE [Var p;value] []) s (mstore b w s) tn =
    (tn with t_mem := tn.t_mem DIFF {i | b <= i /\ i < b+32})
Proof
  strip_tac >> drule_all wordLoadStorePtrTheory.mstore_ghost_frame >>
  disch_then (qspecl_then [`PG`,`G`,`id`] strip_assume_tac) >>
  gvs[] >>
  simp[ptrDisciplineTheory.taint_component_equality,
       exprPtrUnwrapCopyEdgesTheory.copy_mk_immutable_taint]
QED

Theorem target_subscript_prehash_store_fields[local]:
  (mstore b w s).vs_allocas = s.vs_allocas /\
  (mstore b w s).vs_alloca_next = s.vs_alloca_next /\
  (mstore b w s).vs_current_bb = s.vs_current_bb /\
  (mstore b w s).vs_labels = s.vs_labels /\
  (mstore b w s).vs_halted = s.vs_halted /\
  (mstore b w s).vs_vars = s.vs_vars /\
  (mstore b w s).vs_fmp = s.vs_fmp /\
  (mstore b w s).vs_initial_fmp = s.vs_initial_fmp
Proof
  simp[venomStateTheory.mstore_def, LET_THM]
QED

(* This interval starts after ALLOCA. Only q and dst are fresh here. *)
Theorem target_subscript_prehash_lit_tail[local]:
  code = [mk_inst is MSTORE [Var p;bop] [];
          mk_inst ip ADD [Var p;Lit 32w] [q];
          mk_inst ik MSTORE [Var q;Lit h] [];
          mk_inst ih SHA3 [Var p;Lit 64w] [dst]] /\
  ALL_DISTINCT [p;q;dst] /\
  eval_operand bop s = SOME w0 /\ op_taint tn bop = {} /\
  lookup_var p s = SOME (n2w b) /\ FLOOKUP G p = SOME (root,cap) /\
  root <= b /\ b+64 <= root+cap /\ lo <= b /\
  b+64 < dimword (:256) /\ b+64 <= s.vs_alloca_next /\
  op_taint tn (Var p) = {} /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  (!x. not_fresh_at sa x ==> x <> q /\ x <> dst) /\ local_ptrs_reserved cenv sa /\
  MEM ai (fn_insts func) /\ ai.inst_opcode = ALLOCA /\
  FLOOKUP s.vs_allocas ai.inst_id = SOME (b,64) /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!name a n. local_region cenv es.scopes s name a n ==> a+n <= b \/ b+64 <= a) /\
  fn_has_code sa sb func /\ sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_current_insts = sa.cs_current_insts ++ code /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (!H. P H ==> stmt_state_rel H ctx func cenv cx es s /\
                 ghost_inv_at (DF H) lo d cenv cx es G tn s) ==>
  ?t HG tm.
    run_inst_seq code s = OK t /\
    eval_operand (Var dst) t = SOME (hashmap_slot w0 h) /\
    HG = DRESTRICT (G |+ (q,(root,cap))) (COMPL {dst}) /\
    tm = (tn with <|t_var := tn.t_var |+ (q,{}) |+ (dst,{});
       t_mem := (tn.t_mem DIFF {i | b <= i /\ i < b+32})
                      DIFF {i | b+32 <= i /\ i < b+64}|>) /\
    op_taint tm (Var dst) = {} /\ op_prov HG (Var dst) = NONE /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
       FLOOKUP HG x = FLOOKUP G x /\ op_taint tm (Var x) = op_taint tn (Var x)) /\
    (!a n. a+n <= b \/ b+64 <= a ==>
       mem_bytes_at a n t.vs_memory = mem_bytes_at a n s.vs_memory) /\
    t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next /\
    t.vs_current_bb = s.vs_current_bb /\ t.vs_labels = s.vs_labels /\ ~t.vs_halted /\
    tm.t_mem SUBSET tn.t_mem /\
    (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx HG t) /\
    (!H. P H ==>
       gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,tm) /\
       stmt_state_rel H ctx func cenv cx es
          (t with vs_inst_idx := LENGTH sb.cs_current_insts) /\
       ghost_inv_at (DF H) lo d cenv cx es HG tm
          (t with vs_inst_idx := LENGTH sb.cs_current_insts))
Proof
  strip_tac >>
  `b < dimword (:256) /\ b+32 < dimword (:256)` by decide_tac >>
  `p <> q /\ p <> dst /\ q <> dst` by fs[ALL_DISTINCT] >>
  qabbrev_tac `s1 = venomState$mstore b w0 s` >>
  qabbrev_tac `s2 = venomState$update_var q (n2w (b+32)) s1` >>
  qabbrev_tac `z = venomState$mstore (b+32) h s2` >>
  qabbrev_tac `t = venomState$update_var dst (hashmap_slot w0 h) z` >>
  qabbrev_tac `HG = DRESTRICT (G |+ (q,(root,cap))) (COMPL {dst})` >>
  qabbrev_tac `tm = tn with <|t_var := tn.t_var |+ (q,{}) |+ (dst,{});
       t_mem := (tn.t_mem DIFF {i | b <= i /\ i < b+32})
                      DIFF {i | b+32 <= i /\ i < b+64}|>` >>
  suspend "steps"
QED

Resume target_subscript_prehash_lit_tail[steps]:
  qpat_assum `lookup_var p s = _`
    (assume_tac o REWRITE_RULE [venomStateTheory.lookup_var_def]) >>
  `lookup_var p s1 = SOME (n2w b) /\ lookup_var q s2 = SOME (n2w (b+32)) /\
   lookup_var p z = SOME (n2w b)` by
    simp[Abbr `z`, Abbr `s2`, Abbr `s1`, venomStateTheory.lookup_var_def,
      venomStateTheory.update_var_def, venomStateTheory.mstore_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  `mem_bytes_at b 64 z.vs_memory = word_to_bytes w0 T ++ word_to_bytes h T` by
    (`mem_bytes_at b 32 s2.vs_memory = word_to_bytes w0 T` by
       simp[Abbr `s2`, Abbr `s1`, venomStateTheory.update_var_def,
            valueEncodingPropsTheory.mem_bytes_at_mstore_same] >>
     drule exprSimPrecompilesTheory.mem_bytes_at_store_append >>
     disch_then (qspec_then `h` mp_tac) >> simp[Abbr `z`]) >>
  `step_inst_base (mk_inst ih SHA3 [Var p;Lit 64w] [dst]) z = OK t` by
    (simp[Abbr `t`, vyperStorageTheory.hashmap_slot_def, byteTheory.word_of_bytes_be_def] >>
     irule exprSimHashTheory.step_SHA3_bytes >> qexistsl_tac [`64w`, `n2w b`] >>
     simp[byteTheory.word_to_bytes_be_def, venomStateTheory.eval_operand_def]) >>
  `step_inst_base (mk_inst is MSTORE [Var p;bop] []) s = OK s1` by
    simp[Abbr `s1`, venomExecSemanticsTheory.step_inst_base_opcode_eqs, venomInstTheory.mk_inst_def,
         venomExecSemanticsTheory.exec_write2_def, venomStateTheory.eval_operand_def] >>
  `step_inst_base (mk_inst ip ADD [Var p;Lit 32w] [q]) s1 = OK s2` by
    simp[Abbr `s2`, venomExecSemanticsTheory.step_inst_base_opcode_eqs, venomInstTheory.mk_inst_def,
         venomExecSemanticsTheory.exec_pure2_def, venomStateTheory.eval_operand_def, wordsTheory.word_add_n2w] >>
  `step_inst_base (mk_inst ik MSTORE [Var q;Lit h] []) s2 = OK z` by
    simp[Abbr `z`, venomExecSemanticsTheory.step_inst_base_opcode_eqs, venomInstTheory.mk_inst_def,
         venomExecSemanticsTheory.exec_write2_def, venomStateTheory.eval_operand_def] >>
  `run_inst_seq code s = OK t` by simp[run_inst_seq_def] >>
  suspend "pack"
QED

Resume target_subscript_prehash_lit_tail[pack]:
  `t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next /\
   t.vs_current_bb = s.vs_current_bb /\ t.vs_labels = s.vs_labels /\ ~t.vs_halted` by
    simp[Abbr `t`, Abbr `z`, Abbr `s2`, Abbr `s1`, venomStateTheory.update_var_def,
         target_subscript_prehash_store_fields] >>
  qexistsl_tac [`t`,`HG`,`tm`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[Abbr `t`, venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def,
    venomStateTheory.update_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  conj_tac >- simp[Abbr `HG`] >> conj_tac >- simp[Abbr `tm`] >>
  conj_tac >- simp[Abbr `tm`, op_taint_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  conj_tac >- simp[Abbr `HG`, op_prov_def, finite_mapTheory.FLOOKUP_DRESTRICT] >>
  conj_asm1_tac >-
    (rpt strip_tac >> `x <> q /\ x <> dst` by metis_tac[] >>
     simp[Abbr `t`, Abbr `z`, Abbr `s2`, Abbr `s1`, Abbr `HG`, Abbr `tm`,
       venomStateTheory.lookup_var_def, venomStateTheory.update_var_def, venomStateTheory.mstore_def,
       finite_mapTheory.FLOOKUP_UPDATE, finite_mapTheory.FLOOKUP_DRESTRICT, op_taint_def]) >>
  conj_asm1_tac >-
    (rpt strip_tac >> simp[Abbr `t`, Abbr `z`, Abbr `s2`, venomStateTheory.update_var_def] >>
     irule EQ_TRANS >> irule_at Any valueEncodingPropsTheory.mstore_mem_bytes_at_disjoint >>
     simp[Abbr `s1`, valueEncodingPropsTheory.mstore_mem_bytes_at_disjoint] >> decide_tac) >>
  ntac 5 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- simp[Abbr `tm`, pred_setTheory.SUBSET_DEF] >>
  conj_tac >-
    (strip_tac >>
     `t.vs_initial_fmp = s.vs_initial_fmp` by
       simp[Abbr `t`, Abbr `z`, Abbr `s2`, Abbr `s1`,
            venomStateTheory.update_var_def, target_subscript_prehash_store_fields] >>
     `ghost_sites_placed ctx G t` by
       (irule ghost_sites_placed_mono >> qexists_tac `s` >> simp[]) >>
     qunabbrev_tac `HG` >> irule ghost_sites_placed_restrict >>
     qsuff_tac `ghost_sites_placed ctx (set_prov G [q] (SOME (root,cap))) t`
     >- simp[set_prov_def] >>
     irule ghost_sites_placed_set_prov >> simp[] >>
     qpat_assum `ghost_sites_placed ctx G t` (mp_tac o REWRITE_RULE [ghost_sites_placed_def]) >>
     disch_then (qspecl_then [`p`,`root`,`cap`] mp_tac) >> simp[]) >>
  qx_gen_tac `H` >> strip_tac >> first_x_assum drule >> strip_tac >>
  conj_tac >- suspend "path" >> conj_tac >- suspend "state" >> suspend "ghost"
QED

Resume target_subscript_prehash_lit_tail[path]:
  `!pre i post u. code = pre ++ i::post ==> unitTransformDefs$dalloca_no_wrap i u /\
     (LENGTH u.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i u)` by
    (rpt gen_tac >> strip_tac >>
     `MEM i code` by simp[listTheory.MEM_APPEND] >> gvs[venomInstTheory.mk_inst_def]) >>
  `run_inst_seq_mem_ok code s` by suspend "memchecks" >>
  `inst_seq_ptr F (DF H) lo ctx func PG G tn code s HG tm` by suspend "pointer" >>
  irule bodyFullUnwrapRunTheory.emitted_origin_ptr_path >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`code`,`sa`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >~ [`ctx_has_dalloca ctx ==> _`] >-
    (strip_tac >> rpt gen_tac >> strip_tac >>
     qpat_assum `!pre i post u. code = pre ++ i::post ==> _`
       (qspecl_then [`pre`,`i`,`post`,`u`] mp_tac) >> simp[]) >>
  simp[venomInstTheory.mk_inst_def, venomInstTheory.is_terminator_def]
QED

Resume target_subscript_prehash_lit_tail[pointer]:
  irule fragGasCopySeqLiftPropsTheory.inst_seq_ptr_lower_bound_transport >>
  conj_tac >- simp[venomInstTheory.mk_inst_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `0` >> conj_tac >- simp[] >> suspend "checks"
QED

Resume target_subscript_prehash_lit_tail[memchecks]:
  simp[fragExecMemTheory.run_inst_seq_mem_ok_cons, fragExecMemTheory.run_inst_seq_mem_ok_last] >>
  `s2.vs_alloca_next = s.vs_alloca_next /\ z.vs_alloca_next = s.vs_alloca_next` by
    simp[Abbr `z`, Abbr `s2`, Abbr `s1`, target_subscript_prehash_store_fields,
         venomStateTheory.update_var_def] >>
  conj_tac >- (simp[instMemFrontierTheory.below_frontier_MSTORE,
                    venomStateTheory.eval_operand_def] >> decide_tac) >>
  conj_tac >- simp[unitTransformDefsTheory.inst_mem_below_frontier_def,
    contextCodegenRelTheory.source_memory_read_ranges_def,
    codegenRelTheory.source_memory_write_ranges_def, venomInstTheory.mk_inst_def] >>
  simp[instMemFrontierTheory.below_frontier_MSTORE, instMemFrontierTheory.below_frontier_SHA3,
       venomStateTheory.eval_operand_def] >> decide_tac
QED

Resume target_subscript_prehash_lit_tail[checks]:
  qabbrev_tac `tn1 = tn with t_mem := tn.t_mem DIFF {i | b <= i /\ i < b+32}` >>
  qabbrev_tac `G2 = G |+ (q,(root,cap))` >>
  qabbrev_tac `tn2 = tn1 with t_var := tn1.t_var |+ (q,{})` >>
  qabbrev_tac `tn3 = tn2 with t_mem := tn2.t_mem DIFF {i | b+32 <= i /\ i < (b+32)+32}` >>
  `step_prov PG G (mk_inst is MSTORE [Var p;bop] []) s1 = G /\
   step_taint (mk_inst is MSTORE [Var p;bop] []) s s1 tn = tn1` by
    (simp[Abbr `s1`, Abbr `tn1`] >> irule target_subscript_prehash_store_ghost >> simp[]) >>
  `step_prov PG G (mk_inst ip ADD [Var p;Lit 32w] [q]) s2 = G2 /\
   step_taint (mk_inst ip ADD [Var p;Lit 32w] [q]) s1 s2 tn1 = tn2` by
    simp[Abbr `s2`, Abbr `G2`, Abbr `tn2`, bodyPtrHashBuiltinsKeccakBytesRunTheory.hash_add_ghost] >>
  `step_prov PG G2 (mk_inst ik MSTORE [Var q;Lit h] []) z = G2 /\
   step_taint (mk_inst ik MSTORE [Var q;Lit h] []) s2 z tn2 = tn3` by
    (map_every qunabbrev_tac [`z`,`tn3`] >>
     irule target_subscript_prehash_store_ghost >> simp[venomStateTheory.eval_operand_def, op_taint_def]) >>
  `!k. (ctx_has_dalloca ctx ==> allocas_below_fmp (s1 with vs_inst_idx := k)) /\
       (ctx_has_dalloca ctx ==> allocas_below_fmp (s2 with vs_inst_idx := k)) /\
       (ctx_has_dalloca ctx ==> allocas_below_fmp (z with vs_inst_idx := k))` by
    (qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s` mp_tac >>
     simp[Abbr `z`, Abbr `s2`, Abbr `s1`, allocas_below_fmp_def,
          venomStateTheory.update_var_def, target_subscript_prehash_store_fields, NoAsms] >>
     metis_tac[]) >>
  `~is_terminator (mk_inst ip ADD [Var p;Lit 32w] [q]).inst_opcode /\
   ~is_terminator (mk_inst ik MSTORE [Var q;Lit h] []).inst_opcode /\
   ~is_terminator (mk_inst ih SHA3 [Var p;Lit 64w] [dst]).inst_opcode` by
    simp[venomInstTheory.mk_inst_def, venomInstTheory.is_terminator_def] >>
  simp[Once fragGasSeqPtrTheory.inst_seq_ptr_def] >>
  conj_tac >- (irule fragExecPtrTheory.ptr_inst_ok_mstore >> simp[] >>
     simp[ptr_covers_def] >> qexists_tac `n2w b` >> simp[] >> decide_tac) >>
  simp[Once fragGasSeqPtrTheory.inst_seq_ptr_def, instIdxIndepTheory.step_inst_inst_idx_indep,
       instIdxIndepTheory.exec_result_map_def] >>
  conj_tac >- (irule typedCopyPtrTheory.ptr_inst_ok_copy_len_binop >>
     gvs[Abbr `tn1`, op_taint_def]) >>
  suspend "check_rest"
QED

Resume target_subscript_prehash_lit_tail[check_rest]:
  `!k. lookup_var q (s2 with vs_inst_idx := k) = SOME (n2w (b+32)) /\
       lookup_var p (z with vs_inst_idx := k) = SOME (n2w b)` by
    (qpat_x_assum `lookup_var q s2 = _` mp_tac >>
     qpat_x_assum `lookup_var p z = _` mp_tac >> simp[venomStateTheory.lookup_var_def]) >>
  `FLOOKUP G2 q = SOME (root,cap) /\ op_taint tn2 (Var q) = {}` by
    simp[Abbr `G2`, Abbr `tn2`, op_taint_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  simp[Once fragGasSeqPtrTheory.inst_seq_ptr_def, instIdxIndepTheory.step_inst_inst_idx_indep,
       instIdxIndepTheory.exec_result_map_def] >>
  conj_tac >- (irule fragExecPtrTheory.ptr_inst_ok_mstore >> simp[op_taint_def] >>
     simp[ptr_covers_def] >> qexists_tac `n2w (b+32)` >> simp[] >> decide_tac) >>
  `FLOOKUP G2 p = SOME (root,cap) /\ op_taint tn3 (Var p) = {}` by
    (qpat_x_assum `op_taint tn (Var p) = _` mp_tac >>
     simp[Abbr `G2`, Abbr `tn3`, Abbr `tn2`, Abbr `tn1`,
          op_taint_def, finite_mapTheory.FLOOKUP_UPDATE]) >>
  `!i. b <= i /\ i < b+64 ==> i NOTIN tn3.t_mem` by
    (simp[Abbr `tn3`, Abbr `tn2`, Abbr `tn1`] >> rpt strip_tac >> decide_tac) >>
  simp[Once fragGasSeqPtrTheory.inst_seq_ptr_def, instIdxIndepTheory.step_inst_inst_idx_indep,
       instIdxIndepTheory.exec_result_map_def] >>
  conj_tac >- (irule bodyPtrHashBuiltinsKeccakTheory.hash_sha3_inst_ok >>
     simp[instIdxIndepTheory.eval_op_inst_idx, venomStateTheory.eval_operand_def, op_taint_def] >>
     qexists_tac `n2w b` >> simp[]) >>
  simp[fragGasSeqPtrTheory.inst_seq_ptr_def, Abbr `t`, Abbr `HG`, Abbr `tm`,
       Abbr `tn3`, Abbr `tn2`, Abbr `tn1`, bodyPtrHashBuiltinsKeccakTheory.hash_sha3_ghost]
QED

Resume target_subscript_prehash_lit_tail[state]:
  `not_local_ptr cenv es.scopes q /\ not_local_ptr cenv es.scopes dst` by
    (gvs[local_ptrs_reserved_def, not_local_ptr_def] >> metis_tac[]) >>
  simp[stmt_state_rel_inst_idx, Abbr `t`] >> irule stmt_state_rel_update_var >> simp[] >>
  simp[Abbr `z`] >> irule exprSimAllocTheory.literal_mstore_state_rel >>
  conj_tac >- (qexistsl_tac [`b`,`ai`,`64`] >>
    simp[Abbr `s2`, Abbr `s1`, venomStateTheory.update_var_def, venomStateTheory.mstore_def] >>
    suspend "localframe") >>
  simp[Abbr `s2`] >> irule stmt_state_rel_update_var >> simp[] >>
  simp[Abbr `s1`] >> irule exprSimAllocTheory.literal_mstore_state_rel >>
  simp[] >> qexistsl_tac [`b`,`ai`,`64`] >> simp[] >> metis_tac[]
QED

Resume target_subscript_prehash_lit_tail[localframe]:
  rpt strip_tac >>
  `local_region cenv es.scopes s name lb lsz` by
    (qpat_x_assum `local_region _ _ _ _ _ _` mp_tac >>
     simp[local_region_def, venomStateTheory.lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
     gvs[not_local_ptr_def] >> metis_tac[]) >>
  metis_tac[]
QED

Resume target_subscript_prehash_lit_tail[ghost]:
  simp[ghostPcTransportPtrTheory.ghost_inv_at_inst_idx] >>
  irule target_subscript_prehash_ghost_frame >>
  conj_tac >- simp[] >>
  conj_tac >- (qpat_x_assum `allocas_from lo s` mp_tac >> simp[allocas_from_def]) >>
  conj_tac >-
    (qpat_assum `ghost_inv_at _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [ghost_inv_at_def]) >>
     qpat_assum `stor_taint_ok_at _ _ _` mp_tac >>
     map_every qunabbrev_tac [`tm`,`t`,`z`,`s2`,`s1`] >>
     simp_tac (srw_ss()) [stor_taint_ok_at_def, venomStateTheory.update_var_def,
       venomStateTheory.mstore_def, LET_THM]) >>
  qexistsl_tac [`G`,`b`,`func`,`s`,`sa`,`tn`] >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC)
  >~ [`local_ptrs_rel _ _ _ _`] >- fs[stmt_state_rel_def, loweringStateRelDefsTheory.state_rel_def] >>
  rpt strip_tac >> simp[Abbr `tm`] >> decide_tac
QED

Finalise target_subscript_prehash_lit_tail[local]

(* The scratch interval preserves the original locals and old allocations.
   Taint on the scratch allocation itself is irrelevant to this frame. *)
Theorem target_subscript_prehash_slot_frame[local]:
  stmt_state_rel H ctx func cenv cx es s /\
  (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
       FLOOKUP HG x = FLOOKUP G x /\ op_taint tm (Var x) = op_taint tn (Var x)) /\
  (!aid e. FLOOKUP s.vs_allocas aid = SOME e ==>
           FLOOKUP t.vs_allocas aid = SOME e) /\
  (!aid off sz. aid < sa.cs_next_id /\ FLOOKUP s.vs_allocas aid = SOME (off,sz) ==>
           off+sz <= b \/ b+64 <= off) /\
  (!name off sz. local_region cenv es.scopes s name off sz ==>
           off+sz <= b \/ b+64 <= off) /\
  (!a n. a+n <= b \/ b+64 <= a ==>
           mem_bytes_at a n t.vs_memory = mem_bytes_at a n s.vs_memory) /\
  (!i. i IN tm.t_mem /\ i < s.vs_alloca_next ==> i IN tn.t_mem) ==>
  wb_frame cenv es es sa s t /\ ghost_kept_at lo cenv es sa G tn s HG tm
Proof
  strip_tac >> conj_tac
  >- (rewrite_tac[wb_frame_def] >> rpt conj_tac
      >- metis_tac[]
      >- first_assum ACCEPT_TAC
      >- metis_tac[] >>
      irule exprSimPropsTheory.locals_kept_regions >> metis_tac[]) >>
  `!aid off sz. FLOOKUP s.vs_allocas aid = SOME (off,sz) ==>
       off+sz <= s.vs_alloca_next` by
    fs[stmt_state_rel_def, venomMemDefsTheory.alloca_inv_def,
       venomMemDefsTheory.alloca_next_valid_def] >>
  `!name b sz. local_region cenv es.scopes s name b sz ==>
       b+sz <= s.vs_alloca_next` by
    (rpt strip_tac >> drule_all bodyMemoryDefsTheory.body_local_region_frontier >> simp[]) >>
  rewrite_tac[ghost_kept_at_def] >> conj_tac >- metis_tac[] >>
  conj_tac >> rpt strip_tac >>
  `i < s.vs_alloca_next` by (res_tac >> decide_tac) >> metis_tac[]
QED

Theorem target_subscript_prehash_slot_run[local]:
  compile_mapping_subscript bop (Lit h) sa = (slot,sb) /\
  (!x. bop = Var x ==> not_fresh_at sa x) /\
  eval_operand bop s = SOME w0 /\ op_taint tn bop = {} /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  alloca_history func s /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ P H0 /\
  (!H : (bool # 256 word # type_value) list # num list.
    P H ==> stmt_state_rel H ctx func cenv cx es s /\
           ghost_inv_at (DF H) lo d cenv cx es G tn s) ==>
  ?t HG tm.
    eval_operand slot t = SOME (hashmap_slot w0 h) /\
    op_taint tm slot = {} /\ op_prov HG slot = NONE /\
    wb_frame cenv es es sa s t /\ ghost_kept_at lo cenv es sa G tn s HG tm /\
    t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    alloca_history func t /\ allocas_from lo t /\ s.vs_alloca_next <= t.vs_alloca_next /\
    ctor_immutable_kept lo [] cenv cx s tn t tm /\
    (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx HG t) /\
    (!H. P H ==> gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,HG,tm) /\ stmt_state_rel H ctx func cenv cx es t /\
      ghost_inv_at (DF H) lo d cenv cx es HG tm t)
Proof
  strip_tac >> drule exprSimMapKeyTheory.compile_mapping_subscript_parts >> strip_tac >>
  `ci_mono sa sm /\ ci_mono sm sb` by
    (conj_tac >- metis_tac[ci_mono_compile_alloc_buffer, SND] >>
     `ci_mono sm sn /\ ci_mono sn sp /\ ci_mono sp sq /\ ci_mono sq sb` by
       metis_tac[ci_mono_emit_void, ci_mono_emit_op, SND] >>
     metis_tac[ci_mono_trans]) >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func` by
    metis_tac[fn_has_code_split, ci_mono_def] >>
  drule_all target_subscript_prehash_alloc64 >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  drule loweringHaltTheory.compile_alloc_buffer_parts >> strip_tac >>
  suspend "emission"
QED

Resume target_subscript_prehash_slot_run[emission]:
  qabbrev_tac `q = STRING #"%" (toString sm.cs_next_var)` >>
  qabbrev_tac `dst = STRING #"%" (toString (sm.cs_next_var+1))` >>
  qabbrev_tac `code =
    [mk_inst sm.cs_next_id MSTORE [Var p;bop] [];
     mk_inst (sm.cs_next_id+1) ADD [Var p;Lit 32w] [q];
     mk_inst (sm.cs_next_id+2) MSTORE [Var q;Lit h] [];
     mk_inst (sm.cs_next_id+3) SHA3 [Var p;Lit 64w] [dst]]` >>
  `slot = Var dst /\ sb.cs_current_bb = sm.cs_current_bb /\
   sb.cs_current_insts = sm.cs_current_insts ++ code` by
    (qpat_assum `emit_void MSTORE _ sm = _` mp_tac >>
     qpat_assum `emit_op ADD _ sn = _` mp_tac >>
     qpat_assum `emit_void MSTORE _ sp = _` mp_tac >>
     qpat_assum `emit_op SHA3 _ sq = _` mp_tac >>
     simp_tac (srw_ss()) [emitHelperTheory.emit_void_def, emitHelperTheory.emit_op_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def, fresh_id_def, fresh_var_def, emit_def] >>
     rpt strip_tac >> gvs[Abbr `q`, Abbr `dst`, Abbr `code`, APPEND_ASSOC]) >>
  `ALL_DISTINCT [p;q;dst] /\ (!x. not_fresh_at sm x ==> x <> q /\ x <> dst)` by
    (gvs[ALL_DISTINCT, Abbr `q`, Abbr `dst`, not_fresh_at_def, ASCIInumbersTheory.toString_inj] >>
     metis_tac[]) >>
  suspend "allocated"
QED

Resume target_subscript_prehash_slot_run[allocated]:
  `local_ptrs_reserved cenv sm /\
   (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x)` by
    metis_tac[local_ptrs_reserved_next_var,not_fresh_at_mono,ci_mono_def] >>
  `eval_operand bop u = SOME w0 /\ op_taint tu bop = {}` by
    (Cases_on `bop` >> gvs[venomStateTheory.eval_operand_def,op_taint_def] >> metis_tac[]) >>
  `op_taint tu (Var p) = {}` by fs[ptr_covers_def] >>
  `!name a n. local_region cenv es.scopes u name a n ==>
      a+n <= w2n w \/ w2n w+64 <= a` by
    metis_tac[loweringStateRelDefsTheory.regions_disjoint_def] >>
  `lookup_var p u = SOME (n2w (w2n w))` by simp[] >>
  `lo <= u.vs_alloca_next` by decide_tac >>
  `stmt_state_rel H0 ctx func cenv cx es u` by metis_tac[] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by
    drule_then ACCEPT_TAC bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp >>
  `code = [mk_inst sm.cs_next_id MSTORE [Var p;bop] [];
     mk_inst (sm.cs_next_id+1) ADD [Var p;Lit 32w] [q];
     mk_inst (sm.cs_next_id+2) MSTORE [Var q;Lit h] [];
     mk_inst (sm.cs_next_id+3) SHA3 [Var p;Lit 64w] [dst]]` by simp[Abbr `code`] >>
  ` (mk_inst sa.cs_next_id ALLOCA [Lit 64w] [p]).inst_opcode = ALLOCA /\
    FLOOKUP u.vs_allocas (mk_inst sa.cs_next_id ALLOCA [Lit 64w] [p]).inst_id = SOME (w2n w,64)` by
    simp[venomInstTheory.mk_inst_def] >>
  `!H. P H ==> stmt_state_rel H ctx func cenv cx es u /\
              ghost_inv_at (DF H) lo d cenv cx es Gu tu u` by
    (gen_tac >> strip_tac >> first_x_assum (drule_then strip_assume_tac) >> simp[]) >>
  `w2n w <= w2n w /\ w2n w + 64 <= w2n w + 64` by simp[] >>
  drule_all target_subscript_prehash_lit_tail >>
  disch_then (qspecl_then [`explicit`, `PG`] strip_assume_tac) >>
  suspend "compose"
QED

Resume target_subscript_prehash_slot_run[compose]:
  rename1 `run_inst_seq code u = OK raw` >>
  qabbrev_tac `t = raw with vs_inst_idx := LENGTH sb.cs_current_insts` >>
  `!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
       FLOOKUP HG x = FLOOKUP G x /\ op_taint tm (Var x) = op_taint tn (Var x)` by
    (simp[Abbr `t`,venomStateTheory.lookup_var_def] >>
     metis_tac[venomStateTheory.lookup_var_def]) >>
  `!name off sz. local_region cenv es.scopes s name off sz <=>
                 local_region cenv es.scopes u name off sz` by
    (rpt gen_tac >> irule local_region_lookup_cong >>
     rpt strip_tac >> rename1 `FLOOKUP cenv.ce_vars name = SOME (PtrVar (Var x) sz')` >>
     `not_fresh_at sa x` by metis_tac[local_ptrs_reserved_def] >> metis_tac[]) >>
  `!H. P H ==> gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,HG,tm) /\ stmt_state_rel H ctx func cenv cx es t /\
      ghost_inv_at (DF H) lo d cenv cx es HG tm t` by suspend "paths" >>
  `wb_frame cenv es es sa s t /\ ghost_kept_at lo cenv es sa G tn s HG tm` by suspend "frame" >>
  `alloca_history func t` by
    (qunabbrev_tac `t` >> irule bodyFullUnwrapRunTheory.emitted_alloca_history >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`code`,`u`,`sm`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
     >~ [`alloca_inv _`] >- fs[stmt_state_rel_def] >>
     simp[Abbr `code`,venomInstTheory.mk_inst_def,venomInstTheory.is_terminator_def]) >>
  `t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
   s.vs_alloca_next <= t.vs_alloca_next` by
    (simp[Abbr `t`,NoAsms] >> metis_tac[]) >>
  `allocas_from lo t` by
    (qpat_assum `allocas_from lo u` mp_tac >> qpat_assum `raw.vs_allocas = _` mp_tac >>
     simp[Abbr `t`,allocas_from_def,NoAsms]) >>
  `ctor_immutable_kept lo [] cenv cx s tn t tm` by
    (rewrite_tac[ctor_immutable_kept_def, listTheory.MEM] >>
     rpt gen_tac >> strip_tac >>
     conj_tac >-
       (`off + type_memory_size itv <= w2n w` by decide_tac >>
        qpat_assum `!a n. _ ==> mem_bytes_at _ _ raw.vs_memory = _`
          (qspecl_then [`off`,`type_memory_size itv`] mp_tac) >>
        simp[Abbr `t`]) >>
     rpt strip_tac >>
     `i < s.vs_alloca_next` by decide_tac >>
     qpat_assum `tm.t_mem SUBSET tu.t_mem`
       (assume_tac o REWRITE_RULE [pred_setTheory.SUBSET_DEF]) >>
     metis_tac[]) >>
  `ghost_sites_placed ctx G s ==> ghost_sites_placed ctx HG t` by
    (simp[Abbr `t`] >> metis_tac[]) >>
  qexistsl_tac [`t`,`HG`,`tm`] >>
  conj_tac >-
    (qpat_assum `slot = _` SUBST1_TAC >> qpat_assum `eval_operand (Var dst) raw = _` mp_tac >>
     simp[Abbr `t`,instIdxIndepTheory.eval_op_inst_idx,NoAsms]) >>
  conj_tac >- (qpat_assum `slot = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  conj_tac >- (qpat_assum `slot = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume target_subscript_prehash_slot_run[paths]:
  gen_tac >> strip_tac >>
  qpat_assum `!H. P H ==> gas_origin_ptr_path F _ (s,G,tn) _ _ /\ _`
    (drule_then strip_assume_tac) >>
  qpat_assum `!H. P H ==> gas_origin_ptr_path F _ (u,Gu,tu) _ _ /\ _`
    (drule_then strip_assume_tac) >>
  reverse conj_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
  qexistsl_tac [`Gu`,`u`,`tu`] >> conj_tac >> first_assum ACCEPT_TAC
QED

Resume target_subscript_prehash_slot_run[frame]:
  irule (INST_TYPE [Type.alpha |-> ``:256``] target_subscript_prehash_slot_frame) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qexists_tac `w2n w` >> conj_tac >- metis_tac[] >>
     conj_tac >- metis_tac[loweringStateRelDefsTheory.regions_disjoint_def] >>
     simp[Abbr `t`,NoAsms] >>
     qpat_assum `u.vs_memory = _`
       (fn th => qpat_assum `!a n. _ ==> mem_bytes_at _ _ raw.vs_memory = _`
          (ACCEPT_TAC o REWRITE_RULE [th]))) >>
  conj_tac >-
    (qpat_assum `raw.vs_allocas = _` mp_tac >> simp[Abbr `t`,NoAsms] >> metis_tac[]) >>
  conj_tac >-
    (qpat_assum `tm.t_mem SUBSET tu.t_mem` (assume_tac o REWRITE_RULE [pred_setTheory.SUBSET_DEF]) >>
     metis_tac[]) >>
  qexistsl_tac [`H0`,`ctx`,`cx`,`func`] >> metis_tac[]
QED

Finalise target_subscript_prehash_slot_run[local]

(* Package the mapping extension, using the zero-mark slot path only in
   the good-storage branch. Bad storage is witnessed at the base endpoint. *)
Theorem target_subscript_prehash_extension_outcome[local]:
  extend_place cx (HashMapRef tr base_slot kt vt) (ValueSubscript v) mid1 = (res,ee) /\
  gas_admissible (extend_place cx (HashMapRef tr base_slot kt vt) (ValueSubscript v))
    target_res_ok mid1 /\
  storage_trace_domain cx st0 mid1.storage_trace /\ mid1.gas_obs = [] /\
  ~t1.vs_halted /\
  eval_operand slot t = SOME (hashmap_slot base_slot (encode_hashmap_key kt v)) /\
  op_taint tn slot = {} /\ op_prov G slot = NONE /\
  (!x. slot = Var x ==> not_fresh_at sb x) /\
  t.vs_current_bb = sb.cs_current_bb /\
  t.vs_inst_idx = LENGTH sb.cs_current_insts /\
  alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
  wb_frame cenv es mid1 sa s0 t /\
  ghost_sites_placed ctx G t /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
  ctor_immutable_kept lo accesses cenv cx s0 tn0 t tn /\
  (!H. valid_horizon cx st0 H mid1.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid1 t /\
    storage_well_formed_on cx mid1 (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx mid1 G tn t /\
    gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (t1,G1,tn1) [] (OK t,G,tn)) ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    cenv.ce_modules cx st0
    (extend_place cx (HashMapRef tr base_slot kt vt) (ValueSubscript v))
    (mid1,t1,G1,tn1)
    (\H res ee G tn t. ?pv'. res = INL pv' /\
      target_post H ctx func cenv cx es sa sb s0 ee pv' vt
        (slot,SOME (slot_loc tr),SOME (value_type_place vt)) t /\
      t.vs_current_bb = sb.cs_current_bb /\
      t.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func t /\ ghost_sites_placed ctx G t /\
      s0.vs_alloca_next <= t.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
      target_ptr_ok cenv pv'
        (slot,SOME (slot_loc tr),SOME (value_type_place vt)) G tn t /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      ctor_immutable_kept lo accesses cenv cx s0 tn0 t tn)
    (\H res ee gt q. expr_exit res q)
Proof
  strip_tac >>
  `!tail. extend_place cx (HashMapRef tr base_slot kt vt) (ValueSubscript v)
      (mid1 with gas_obs := tail) = (res,ee with gas_obs := tail)` by
    simp[target_subscript_extend_gas_obs] >>
  Cases_on `storage_trace_domain cx st0 ee.storage_trace`
  >- suspend "good_storage" >>
  simp[gasOutcomeFullModsTheory.gas_outcome_full_mods_def] >> qexists_tac `[]` >> disj1_tac >>
  conj_tac
  >- (irule gas_bad_storage_at_endpoint >> qexistsl_tac [`ee`, `res`] >> simp[gasSummaryTheory.gas_explicit_def]) >>
  qexistsl_tac [`storage_trace_horizon mid1.storage_trace`, `func`, `PG`, `G1`, `tn1`, `t1`] >>
  simp[gas_origin_ptr_focus_nil] >> gvs[storage_trace_domain_def]
QED

Resume target_subscript_prehash_extension_outcome[good_storage]:
  `?pv'. res = INL pv'` by
    (Cases_on `vt`
     >- (rename1 `Type typ` >> Cases_on `evaluate_type (get_tenv cx) typ` >>
         gvs[extend_place_def, lift_option_type_def, bind_def, ignore_bind_def,
             return_def, raise_def, record_storage_event_def, gas_admissible_def, target_res_ok_def]) >>
     gvs[extend_place_nested_mapping]) >>
  gvs[] >>
  `ee = mid1 with storage_trace := ee.storage_trace` by
    metis_tac[targetSubscriptMappingTheory.target_mapping_extend_place] >>
  `ee.gas_obs = []` by
    (qpat_assum `ee = _` (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `ee with gas_obs := [] = ee` by
    (qpat_assum `ee.gas_obs = []` (fn th => rewrite_tac[GSYM th]) >> simp[]) >>
  simp[gasOutcomeFullModsTheory.gas_outcome_full_mods_def] >> qexists_tac `[]` >>
  disj2_tac >> disj1_tac >>
  qexistsl_tac [`INL pv'`, `ee`, `OK t`, `G`, `tn`] >>
  simp[gasSummaryTheory.gas_explicit_def] >> gen_tac >> disch_tac >>
  `valid_horizon cx st0 H mid1.storage_trace` by
    metis_tac[valid_horizon_frame, storage_trace_frame_extend_place] >>
  qpat_x_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> _` drule >>
  strip_tac >> simp[] >>
  conj_tac
  >- (irule targetSubscriptMappingTheory.target_mapping_post >> simp[] >>
      qexistsl_tac [`mid1`, `v`, `kt`, `base_slot`] >> simp[]) >>
  conj_tac >- metis_tac[ghost_inv_at_storage_trace] >>
  `place_ptr_rel cenv cx t pv'
     (hashmap_slot base_slot (encode_hashmap_key kt v))
     (SOME (slot_loc tr)) vt` by metis_tac[targetSubscriptMappingTheory.target_mapping_extend_place] >>
  Cases_on `pv'` >> gvs[target_ptr_ok_def] >>
  rename1 `PlaceR p` >> Cases_on `p` >>
  gvs[target_ptr_ok_def, place_ptr_rel_def, slot_loc_def] >>
  Cases_on `tr` >> gvs[]
QED

Finalise target_subscript_prehash_extension_outcome[local]

(* There is no compiled index interval on this branch: the literal
   is evaluated on the source side only, and the slot run starts at sm. *)
Theorem target_subscript_prehash_cont_full[local]:
  target_pre_mods mods cenv cx env (SubscriptTarget bt e) es /\
  subscript_vtype bvt e = SOME vt /\
  compile_get_target_ptr compile_expr cenv bt sa = (rb,sm) /\
  SND (SND rb) = SOME (MapPT kt mvt) /\ is_bytestring_type kt /\
  bytestring_literal_hash e = SOME h /\
  compile_mapping_subscript (FST rb) (Lit h) sm = (slot,sb) /\
  r = (slot,FST (SND rb),SOME (value_type_place mvt)) /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
          not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
          not_fresh_at sa x) /\
  gas_admissible (bind (eval_base_place cx bt)
    (\p. bind (bind (eval_expr cx e) (read_result cx))
              (\v. extend_place cx p (ValueSubscript v)))) target_res_ok es /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s0) /\
  (!tail. eval_base_place cx bt
    (es with gas_obs := gas_explicit marks s0.vs_gas_readings ++ tail) =
    (INL pv, mid1 with gas_obs := tail)) /\
  storage_trace_domain cx st0 mid1.storage_trace /\
  ~t1.vs_halted /\ mid1.gas_obs = [] /\ ghost_sites_placed ctx G1 t1 /\
  (!H. valid_horizon cx st0 H mid1.storage_trace ==>
    target_post H ctx func cenv cx es sa sm s0 mid1 pv bvt rb t1 /\
    t1.vs_current_bb = sm.cs_current_bb /\
    t1.vs_inst_idx = LENGTH sm.cs_current_insts /\
    alloca_history func t1 /\ s0.vs_alloca_next <= t1.vs_alloca_next /\
    ghost_inv_at (DF H) lo d cenv cx mid1 G1 tn1 t1 /\
    target_ptr_ok cenv pv rb G1 tn1 t1 /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
    ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr bt))
      cenv cx s0 tn0 t1 tn1) ==>
  gas_outcome_full_mods F
    (DF, lo, gas_explicit_sites ctx shadow_ctx, ctx, func, PG)
    cenv.ce_modules cx st0
    (bind (bind (eval_expr cx e) (read_result cx))
          (\v. extend_place cx pv (ValueSubscript v))) (mid1,t1,G1,tn1)
    (\H res ee G tn t. ?p. res = INL p /\
      target_post H ctx func cenv cx es sa sb s0 ee p vt r t /\
      t.vs_current_bb = sb.cs_current_bb /\
      t.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func t /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
      ghost_sites_placed ctx G t /\
      s0.vs_alloca_next <= t.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
      target_ptr_ok cenv p r G tn t /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
        cenv cx s0 tn0 t tn)
    (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
      (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >>
  qabbrev_tac `H0 = storage_trace_horizon mid1.storage_trace` >>
  `valid_horizon cx st0 H0 mid1.storage_trace` by
    fs[Abbr `H0`, storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `H0` (drule_then strip_assume_tac)) >>
  drule_all target_subscript_prehash_base >> strip_tac >>
  qpat_x_assum `subscript_vtype _ _ = SOME vt` mp_tac >>
  simp[subscript_vtype_def] >> strip_tac >>
  qpat_x_assum `mvt = vt` SUBST_ALL_TAC >>
  MAP_EVERY (fn q => qpat_x_assum q SUBST_ALL_TAC) [`bvt = _`, `pv = _`, `r = _`] >>
  drule_all exprSimMapKeyTheory.arg_type_fits_hashmap_key >> strip_tac >>
  `is_bytestring_type (expr_type e)` by simp[] >>
  `mid1 with gas_obs := [] = mid1` by simp[evaluation_state_component_equality] >>
  `eval_base_place cx bt (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
     (INL (HashMapRef tr base_slot kt vt),mid1)` by
    (qpat_assum `!tail. eval_base_place _ _ _ = _` (qspec_then `[]` mp_tac) >>
     REWRITE_TAC[APPEND_NIL] >>
     qpat_assum `mid1 with gas_obs := [] = mid1` (fn th => REWRITE_TAC[th])) >>
  `expr_sim_inv_mods mods cenv cx env mid1` by
    (irule eval_base_place_mods_inv >>
     qpat_assum `eval_base_place cx bt _ = (INL _,mid1)` (irule_at Any) >>
     fs[target_pre_mods_def,target_indices_pre_mods_def]) >>
  `expr_body_pre_mods mods cenv cx env e mid1` by
    fs[target_pre_mods_def, target_indices_pre_mods_def] >>
  drule_all target_subscript_prehash_literal >> strip_tac >>
  `h = encode_hashmap_key kt v` by metis_tac[] >>
  irule gas_outcome_full_mods_source_cong >>
  qexists_tac `extend_place cx (HashMapRef tr base_slot kt vt) (ValueSubscript v)` >>
  conj_tac >- simp[Once bind_def] >>
  `gas_admissible (extend_place cx (HashMapRef tr base_slot kt vt)
     (ValueSubscript v)) target_res_ok mid1` by
    (simp[gas_admissible_def] >> rpt strip_tac >>
     qpat_assum `gas_admissible (bind (eval_base_place _ _) _) _ _`
       (mp_tac o REWRITE_RULE [gas_admissible_def]) >>
     disch_then (qspec_then `gas_explicit marks s0.vs_gas_readings ++ gs` mp_tac) >>
     qpat_assum `!tail. eval_base_place _ _ _ = _` (qspec_then `gs` assume_tac) >>
     simp[Once bind_def] >> simp[Once bind_def]) >>
  suspend "slot"
QED

Resume target_subscript_prehash_cont_full[slot]:
  `sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id` by
    (mp_tac (Q.SPECL [`bt`,`cenv`,`sa`] ci_mono_compile_get_target_ptr) >>
     simp[ci_mono_def]) >>
  `local_ptrs_reserved cenv sm /\
   (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x)` by
    metis_tac[local_ptrs_reserved_next_var, not_fresh_at_mono] >>
  `(!x. FST rb = Var x ==> not_fresh_at sm x) /\
   stmt_state_rel H0 ctx func cenv cx mid1 t1 /\
   op_taint tn1 (FST rb) = {} /\ allocas_from lo t1 /\ lo <= t1.vs_alloca_next` by
    (qpat_assum `target_post H0 _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [target_post_def]) >>
     qpat_assum `target_ptr_ok _ _ rb G1 tn1 t1`
       (strip_assume_tac o PURE_REWRITE_RULE [target_ptr_ok_def]) >>
     qpat_assum `ghost_inv_at (DF H0) lo d cenv cx mid1 G1 tn1 t1`
       (strip_assume_tac o PURE_REWRITE_RULE [ghost_inv_at_def]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!H. valid_horizon cx st0 H mid1.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid1 t1 /\
    ghost_inv_at (DF H) lo d cenv cx mid1 G1 tn1 t1` by
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (drule_then strip_assume_tac) >>
     conj_tac >- (qpat_assum `target_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
       (ACCEPT_TAC o cj 1 o PURE_REWRITE_RULE [target_post_def])) >>
     first_assum ACCEPT_TAC) >>
  `?t HG tm.
    eval_operand slot t = SOME (hashmap_slot base_slot (encode_hashmap_key kt v)) /\
    op_taint tm slot = {} /\ op_prov HG slot = NONE /\
    wb_frame cenv mid1 mid1 sm t1 t /\
    ghost_kept_at lo cenv mid1 sm G1 tn1 t1 HG tm /\
    t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    alloca_history func t /\ allocas_from lo t /\ t1.vs_alloca_next <= t.vs_alloca_next /\
    ctor_immutable_kept lo [] cenv cx t1 tn1 t tm /\
    (ghost_sites_placed ctx G1 t1 ==> ghost_sites_placed ctx HG t) /\
    (!H. valid_horizon cx st0 H mid1.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (t1,G1,tn1) [] (OK t,HG,tm) /\
      stmt_state_rel H ctx func cenv cx mid1 t /\
      ghost_inv_at (DF H) lo d cenv cx mid1 HG tm t)` by
    (qpat_assum `h = encode_hashmap_key kt v` (SUBST1_TAC o SYM) >>
     qspecl_then [`FST rb`, `H0`,
       `\H : (bool # 256 word # type_value) list # num list.
          valid_horizon cx st0 H mid1.storage_trace`]
       (ho_match_mp_tac o BETA_RULE)
       (Q.GENL [`bop`,`H0`,`P`] target_subscript_prehash_slot_run) >> simp[]) >>
  suspend "frames"
QED

Resume target_subscript_prehash_cont_full[frames]:
  `MAP FDOM es.scopes = MAP FDOM mid1.scopes` by
    (drule vyperEvalExprPreservesScopesDomTheory.eval_base_place_preserves_scopes_dom >> simp[]) >>
  `valid_horizon cx st0 H0 es.storage_trace` by
    (qsuff_tac `valid_horizon cx st0 H0
       (es with gas_obs := gas_explicit marks s0.vs_gas_readings).storage_trace`
     >- simp[] >>
     irule (INST_TYPE [Type.alpha |-> ``:eval_result``] valid_horizon_frame) >>
     qexistsl_tac [`eval_base_place cx bt`,
       `INL (HashMapRef tr base_slot kt vt)`, `mid1`] >>
     simp[evaluate_storage_trace_frame]) >>
  `wb_frame cenv es mid1 sa s0 t1` by
    (qpat_assum `target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [target_post_def]) >>
     PURE_REWRITE_TAC[wb_frame_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `stmt_state_rel H0 ctx func cenv cx es s0` by res_tac >>
  `wb_frame cenv es mid1 sa s0 t` by
    (drule_all exprSimWordArgsTheory.wb_frame_trans >> simp[]) >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 HG tm` by
    (drule_all bodyFullHashCleanFrameTheory.hash_ghost_kept_wb_trans >> simp[]) >>
  `s0.vs_alloca_next <= t.vs_alloca_next` by decide_tac >>
  suspend "outcome"
QED

Resume target_subscript_prehash_cont_full[outcome]:
  Cases_on `extend_place cx (HashMapRef tr base_slot kt vt)
    (ValueSubscript v) mid1` >> rename1 `extend_place _ _ _ _ = (res,ee)` >>
  `!x. slot = Var x ==> not_fresh_at sb x` by
    metis_tac[target_subscript_prehash_dst] >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
     cenv cx s0 tn0 t tm` by
    (irule target_subscript_ctor_immutable_kept >> qexistsl_tac [`t1`,`tn1`] >>
     simp[] >> irule ctor_immutable_kept_accesses_mono >> qexists_tac `[]` >> simp[]) >>
  irule gas_outcome_full_mods_post_source_exit >>
  irule_at Any (Q.INST [`accesses` |->
    `expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e))`]
    target_subscript_prehash_extension_outcome) >>
  simp[] >>
  qexistsl_tac [`tn0`,`tm`,`t`,`slot`,`sb`,`sa`,`s0`,`es`,`e`,`d`,`bt`,`G0`,`HG`] >>
  simp[] >> rpt conj_tac
  >~ [`stmt_state_rel _ _ _ _ _ _ _`] >- suspend "extension_input"
  >~ [`target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`] >- suspend "success_post" >>
  suspend "exit_post"
QED

Resume target_subscript_prehash_cont_full[extension_input]:
  gen_tac >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
    (drule_then strip_assume_tac) >>
  qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (drule_then strip_assume_tac) >>
  qpat_assum `target_post _ _ _ _ _ _ _ _ _ mid1 _ _ _ _`
    (assume_tac o cj 2 o PURE_REWRITE_RULE [target_post_def]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume target_subscript_prehash_cont_full[success_post]:
  rpt gen_tac >> disch_then (qx_choose_then `p` strip_assume_tac) >>
  qexists_tac `p` >> simp[] >>
  qpat_assum `target_post _ _ _ _ _ _ _ _ _ _ p _ _ _`
    (assume_tac o cj 1 o PURE_REWRITE_RULE [target_post_def]) >>
  drule_then ACCEPT_TAC bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp
QED

Resume target_subscript_prehash_cont_full[exit_post]:
  rpt gen_tac >> strip_tac >> rename1 `expr_exit out q` >>
  `out <> INR HaltException` by metis_tac[extend_place_nh] >>
  `!u. expr_exit out (Halt u) ==> out = INR HaltException` by
    (POP_ASSUM_LIST (K all_tac) >> gen_tac >>
     Cases_on `out` >> simp[expr_exit_def] >>
     rename1 `expr_exit (INR ex) _ ==> _` >> Cases_on `ex` >> simp[expr_exit_def]) >>
  simp[halt_exit_def] >> metis_tac[]
QED

Finalise target_subscript_prehash_cont_full[local]

Theorem expr_sim_inv_mods_memory_bytes[local]:
  expr_sim_inv_mods mods cenv cx env es /\
  evaluate_type (get_tenv cx) ty = SOME rt ==>
  type_memory_bytes cenv ty = type_memory_size rt
Proof
  strip_tac >> irule typed_copy_memory_size >>
  qexists_tac `get_tenv cx` >>
  fs[expr_sim_inv_mods_def] >> metis_tac[]
QED

Theorem tuple_target_member_sizes[local]:
  !tys tvs.
    expr_sim_inv_mods mods cenv cx env es /\
    LIST_REL (\ty tv. evaluate_type (get_tenv cx) ty = SOME tv) tys tvs ==>
    MAP (elem_size_in_location cenv loc) tys =
      MAP (if is_slot_addressed loc then type_slot_size else type_memory_size) tvs
Proof
  Induct >> Cases_on `tvs` >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  drule_all expr_sim_inv_mods_memory_bytes >> strip_tac >>
  Cases_on `is_slot_addressed loc` >>
  simp[elem_size_in_location_def, slot_count_of_memory_size]
QED

Theorem typed_tuple_subscript[local]:
  value_has_type (TupleTV tvs) v /\ 0 <= n /\ Num n < LENGTH tvs ==>
  ?fv. evaluate_subscripts (TupleTV tvs) v [ValueSubscript (IntV n)] = INL fv
Proof
  strip_tac >>
  `?vs. v = ArrayV (TupleV vs) /\ LENGTH vs = LENGTH tvs` by
    (Cases_on `v` >> gvs[vyperTypingTheory.value_has_type_def] >>
     rename1 `ArrayV a` >> Cases_on `a` >>
     gvs[vyperTypingTheory.value_has_type_def, vyperTypingTheory.values_have_types_length]) >>
  simp[evaluate_subscripts_def, vyperValueOperationTheory.array_index_def, oEL_THM]
QED

Theorem tuple_target_place_step:
  expr_sim_inv_mods mods cenv cx env es /\ stmt_state_rel H ctx func cenv cx es t /\
  place_ptr_rel cenv cx t pv w (FST (SND rb)) (Type (TupleT tys)) /\
  well_formed_vtype (get_tenv cx) (Type (TupleT tys)) /\
  (!id path. pv = PlaceR (MemoryPlace id path) ==>
     ?entry v. lookup_scopes id es.scopes = SOME entry /\
               evaluate_subscripts entry.type entry.value path = INL v) /\
  0 <= n /\ Num n < LENGTH tys ==>
  ?pv'. extend_place cx pv (ValueSubscript (IntV n)) es = (INL pv',es) /\
        place_readable cx es pv' /\
        place_ptr_rel cenv cx t pv'
          (w + n2w (SUM (TAKE (Num n)
            (MAP (elem_size_in_location cenv
              (case FST (SND rb) of SOME l => l | NONE => LocMemory)) tys))))
          (FST (SND rb)) (Type (EL (Num n) tys)) /\
        (!G tn. target_ptr_ok cenv pv rb G tn t ==> target_ptr_ok cenv pv' rb G tn t)
Proof
  strip_tac >> drule_all target_subscript_tuple_place_step_mods >> strip_tac >>
  qexists_tac `pv'` >> simp[] >>
  Cases_on `pv` >> fs[place_ptr_rel_def] >>
  rename1 `PlaceR pl` >> Cases_on `pl` >> fs[place_ptr_rel_def]
  >- (Cases_on `pv'` >> fs[place_ptr_rel_def] >>
      rename1 `extend_place _ _ _ _ = (INL (PlaceR child),_)` >>
      Cases_on `child` >> gvs[place_ptr_rel_def, slot_loc_def, AllCaseEqs(), target_ptr_ok_def]) >>
  rename1 `extend_place cx (PlaceR (MemoryPlace id path)) _ _ = _` >>
  `?entry v. lookup_scopes id es.scopes = SOME entry /\
             evaluate_subscripts entry.type entry.value path = INL v` by metis_tac[] >>
  drule_all extend_place_memory_live >> simp[target_ptr_ok_def]
QED

Theorem target_subscript_sim_full:
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  body_base_target_full_ok_mods mods exps cx (SubscriptTarget bt e) /\
  body_const_cells_agree mods cx env es /\
  target_pre_mods mods cenv cx env (SubscriptTarget bt e) es /\
  target_sim_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cenv cx env bt es /\
  subscript_tail_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cenv cx env bt e es ==>
  target_sim_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cenv cx env (SubscriptTarget bt e) es
Proof
  strip_tac >> simp[target_sim_full_def] >> rpt gen_tac >> strip_tac >>
  qpat_assum `type_place_target _ (SubscriptTarget _ _) = _`
    (strip_assume_tac o REWRITE_RULE [type_place_target_SubscriptTarget]) >>
  rename1 `type_place_target env bt = SOME bvt` >>
  drule_all target_subscript_prefix_code_full >> strip_tac >>
  suspend "base"
QED

Resume target_subscript_sim_full[base]:
  `eval_base_place cx (SubscriptTarget bt e) =
     bind (eval_base_place cx bt)
       (\pv. bind (bind (eval_expr cx e) (read_result cx))
                  (\v. extend_place cx pv (ValueSubscript v)))`
    by simp[FUN_EQ_THM, Once eval_base_place_eqs, Once evaluate_def, bind_assoc] >>
  pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> REWRITE_TAC [th]) >>
  `gas_admissible (eval_base_place cx bt) target_res_ok es` by
    (qpat_x_assum `gas_admissible _ _ _` mp_tac >>
     simp[gas_admissible_def, bind_def] >> rpt strip_tac >>
     Cases_on `res` >> simp[target_res_ok_def] >>
     first_x_assum (qspec_then `gs` mp_tac) >> simp[target_res_ok_def]) >>
  qpat_x_assum `target_sim_full _ _ _ _ bt _`
    (mp_tac o REWRITE_RULE [target_sim_full_def]) >>
  disch_then (qspecl_then [`st0`, `bvt`, `sa`, `sm`, `shadow_sa`,
                           `shadow_sm`, `rb`, `s0`, `G0`, `tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full_mods F _ _ _ _ (eval_base_place cx bt) _ childQ childR` >>
  irule gas_outcome_full_mods_bind_all_path >>
  rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_result >>
      qexistsl_tac [`mid`, `t`, `v`] >> fs[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_result >> simp[])
  >~ [`storage_trace_frame (eval_base_place _ _)`]
  >- simp[evaluate_storage_trace_frame]
  >~ [`storage_trace_frame _`]
  >- (gen_tac >> BETA_TAC >> irule storage_trace_frame_bind_all >>
      simp[storage_trace_frame_extend_place] >>
      irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
  qexists_tac `\H res ee G tn t. childQ H res ee G tn t /\ ~t.vs_halted /\
                                 ee.gas_obs = []` >>
  conj_tac
  >~ [`storage_trace_domain _ _ _`]
  >- suspend "continuation" >>
  irule gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
  conj_tac >- simp[] >>
  simp[Abbr `childR`] >> rpt strip_tac >>
  Cases_on `res` >> fs[expr_exit_def]
QED

Resume target_subscript_sim_full[continuation]:
  qx_genl_tac [`marks`, `res`, `mid1`, `G1`, `tn1`, `t1`] >>
  BETA_TAC >> strip_tac >> disj1_tac >>
  qunabbrev_tac `childQ` >> RULE_ASSUM_TAC BETA_RULE >>
  `valid_horizon cx st0 (storage_trace_horizon mid1.storage_trace)
     mid1.storage_trace` by fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==>
    (?pv. res = INL pv /\ _) /\ _`
    (qspec_then `storage_trace_horizon mid1.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_x_assum `res = INL _` SUBST_ALL_TAC >>
  qpat_x_assum `!H. valid_horizon _ _ H mid1.storage_trace ==>
    (?p. INL pv = INL p /\ _) /\ _`
    (assume_tac o SIMP_RULE (srw_ss()) []) >>
  qexists_tac `pv` >> simp[] >>
  qpat_assum `compile_get_target_ptr _ _ (SubscriptTarget _ _) sa = _`
    (mp_tac o MATCH_MP target_subscript_compile_decompose) >>
  simp[] >> disch_then strip_assume_tac >>
  qunabbrev_tac `childR` >> RULE_ASSUM_TAC BETA_RULE
  >- (qpat_assum `_ ==> ?iop sn shadow_sn.
          lower_value _ _ _ _ _ = (iop,sn) /\
          lower_value _ _ _ _ _ = (iop,shadow_sn) /\ _`
        (drule_then strip_assume_tac) >>
      rename1 `lower_value _ (gas_shadow_env T cenv) _ _ shadow_sm = (iop,shadow_sn)` >>
      rename1 `gas_shadow_state index_sn shadow_sn` >>
      `(case SND (SND rb) of
          SOME (MapPT kt _) => ~is_bytestring_type kt \/ bytestring_literal_hash e = NONE
        | _ => T)` by
        (Cases_on `SND (SND rb)` >> gvs[] >>
         rename1 `SND (SND rb) = SOME pt` >> Cases_on `pt` >> gvs[]) >>
      irule target_subscript_ordinary_cont_full >>
      rpt conj_tac >> ASSUM_LIST (PURE_REWRITE_TAC o map EQT_INTRO)
      >- (qexists_tac `marks` >> simp[]) >>
      qexistsl_tac [`bvt`,`env`,`exps`,`iop`,`mods`,`rb`,
                    `shadow_func`,`shadow_sm`,`shadow_sn`,`sm`,`index_sn`,`tops`] >>
      simp[])
  >- suspend "prehash" >>
  suspend "tuple"
QED

Resume target_subscript_sim_full[tuple]:
  rename1 `SND (SND rb) = SOME (ValPT (TupleT tys))` >>
  `SND (SND rb) = SOME (value_type_place bvt)` by fs[target_post_def] >>
  `bvt = Type (TupleT tys)` by (Cases_on `bvt` >> fs[value_type_place_def]) >> gvs[] >>
  drule target_subscript_tuple_literal >>
  disch_then (qspec_then `cx` strip_assume_tac) >>
  `mid1 with gas_obs := [] = mid1` by simp[evaluation_state_component_equality] >>
  `eval_base_place cx bt (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
     (INL pv,mid1)` by
    (qpat_assum `!tail. eval_base_place _ _ _ = _`
       (qspec_then `[]` (mp_tac o REWRITE_RULE [APPEND_NIL])) >>
     qpat_assum `mid1 with gas_obs := [] = mid1` (fn th => rewrite_tac[th])) >>
  qabbrev_tac `start = es with gas_obs := gas_explicit marks s0.vs_gas_readings` >>
  `target_pre_mods mods cenv cx env bt start` by
    (`target_pre_mods mods cenv cx env bt es` by metis_tac[target_pre_mods_sub] >>
     fs[Abbr `start`,target_pre_mods_def]) >>
  `expr_sim_inv_mods mods cenv cx env mid1` by
    (qpat_assum `target_pre_mods _ _ _ _ bt start`
       (strip_assume_tac o REWRITE_RULE [target_pre_mods_def]) >>
     drule_all eval_base_place_mods_inv >> simp[]) >>
  `well_formed_vtype (get_tenv cx) (Type (TupleT tys))` by
    (drule_then assume_tac expr_sim_inv_mods_env >>
     drule_then assume_tac vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv >>
     drule_all type_place_target_well_formed_vtype_stmt >> simp[]) >>
  `!id path. pv = PlaceR (MemoryPlace id path) ==>
     ?entry v. lookup_scopes id mid1.scopes = SOME entry /\
               evaluate_subscripts entry.type entry.value path = INL v` by
    (rpt strip_tac >> gvs[] >>
     drule stmtSimForArrayFrameTheory.eval_base_place_memory_root >>
     rewrite_tac[exprSimPopNestedLocalHandoffTheory.place_access_target_root] >> strip_tac >>
     drule_all local_base_place_live_mods >> simp[]) >>
  qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==>
      target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (drule_then (strip_assume_tac o REWRITE_RULE [target_post_def])) >>
  drule_all tuple_target_place_step >> strip_tac >>
  gvs[compile_tuple_subscript_def,oEL_THM] >>
  suspend "tuple_add"
QED

Resume target_subscript_sim_full[tuple_add]:
  qmatch_asmsub_abbrev_tac `emit_op ADD [FST rb; Lit (n2w off)] sm` >>
  `!H. valid_horizon cx st0 H mid1.storage_trace ==>
     target_post H ctx func cenv cx es sa sm s0 mid1 pv (Type (TupleT tys)) rb t1 /\
     ghost_inv_at (DF H) lo d cenv cx mid1 G1 tn1 t1 /\
     target_ptr_ok cenv pv' rb G1 tn1 t1 /\
     ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1` by
    (rpt strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (drule_then strip_assume_tac) >> simp[]) >>
  drule_all target_add_suffix_full >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`] strip_assume_tac) >>
  rename1 `emit_op ADD _ sm = (dst,sb)` >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qexistsl_tac [`G'`,`mid1`,`INL pv'`,`u`,`tn'`] >>
  conj_tac >- simp[Once bind_def,target_subscript_extend_gas_obs] >>
  rpt strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
    (drule_then strip_assume_tac) >> simp[value_type_place_def] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by
    (qpat_assum `target_post _ _ _ _ _ _ _ _ _ _ _ _ _ u`
       (ACCEPT_TAC o MATCH_MP stmt_state_rel_allocas_below_fmp o CONJUNCT1 o
        REWRITE_RULE [target_post_def])) >>
  fs[value_type_place_def] >>
  irule target_subscript_ctor_immutable_kept >>
  qexistsl [`t1`,`tn1`] >> simp[ctor_immutable_kept_def]
QED


Resume target_subscript_sim_full[prehash]:
  rename1 `SND (SND rb) = SOME (MapPT kt mvt)` >>
  irule target_subscript_prehash_cont_full >>
  simp[] >>
  conj_tac >- (qexists_tac `marks` >> simp[]) >>
  conj_tac >- (qexists_tac `bvt` >> simp[]) >>
  qexistsl_tac [`env`,`mods`] >> simp[]
QED

Finalise target_subscript_sim_full


Theorem immutable_target_operand_frame[local]:
  (!x. arg = Var x ==> not_fresh_at sm x) /\
  (!label. arg <> Label label) /\
  eval_operand arg t1 = SOME w /\ op_taint tn1 arg = {} /\ op_prov G1 arg = NONE /\
  sm.cs_next_var <= sn.cs_next_var /\
  (!x w. not_fresh_at sm x /\ lookup_var x t1 = SOME w ==>
    lookup_var x t2 = SOME w) /\
  ghost_kept_at lo cenv es sm G1 tn1 t1 G2 tn2 ==>
  copy_old_operand sn arg /\ eval_operand arg t2 = SOME w /\
  op_taint tn2 arg = {} /\ op_prov G2 arg = NONE
Proof
  strip_tac >>
  conj_tac >- (rw[copy_old_operand_def] >> metis_tac[freshWritesTheory.not_fresh_at_mono]) >>
  conj_tac >-
    (match_mp_tac (Q.SPECL [`arg`,`sm`,`t1`,`t2`,`w`] exprBopSimPropsTheory.eval_operand_frame) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `arg` >> fs[ghost_kept_at_def,op_taint_def,op_prov_def] >>
  metis_tac[]
QED

Theorem immutable_target_extend_state[local]:
  SND (bind (extend_place cx (PlaceR p) sub) get_place es) = es
Proof
  Cases_on `extend_place cx (PlaceR p) sub es` >>
  drule_then SUBST_ALL_TAC vyperPlaceFramesTheory.extend_place_PlaceR_state >>
  Cases_on `q` >> simp[bind_def] >>
  Cases_on `x` >> simp[get_place_def,return_def,raise_def]
QED

Theorem body_expr_full_ok_linked_simulation[local]:
  body_expr_full_ok_mods mods exps cx e /\
  contract_inv mods exps ctx cenv cx /\ module_body_inv mods src tops cenv cx /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  body_const_cells_agree mods cx env es /\ expr_body_pre_mods mods cenv cx env e es ==>
  expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e es
Proof
  strip_tac >>
  qpat_x_assum `body_expr_full_ok_mods _ _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
  fs[expr_sim_full_mods_widened] >> metis_tac[]
QED

Theorem expr_body_pre_mods_value_type[local]:
  expr_body_pre_mods mods cenv cx env e es /\
  bind (eval_expr cx e) (read_result cx) es = (res,es') ==>
  expr_sim_inv_mods mods cenv cx env es' /\
  !v. res = INL v ==>
    ?tyv. evaluate_type (get_tenv cx) (expr_type e) = SOME tyv /\
          value_has_type tyv v
Proof
  strip_tac >> drule_all (REWRITE_RULE [ETA_AX] expr_body_pre_eval_mods) >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    gvs[expr_body_pre_mods_def,expr_sim_inv_mods_def,env_consistent_def,
        env_context_consistent_def] >>
  gvs[vyperTypeExprSoundnessTheory.value_runtime_typed_def]
QED

Theorem expr_body_pre_mods_lower_value_word_shape[local]:
  lower_value compile_expr cenv ty e sa = (op, sb) /\
  expr_body_pre_mods mods cenv cx env e es /\ is_word_type (expr_type e) ==>
  (!z. op = Var z ==> not_fresh_at sb z) /\ (!l. op <> Label l)
Proof
  strip_tac >>
  `well_typed_expr env e` by fs[expr_body_pre_mods_def] >>
  `!id t. FLOOKUP env.var_types id = SOME t ==>
          well_formed_type env.type_defs t` by
    (fs[expr_body_pre_mods_def,expr_sim_inv_mods_def] >>
     `env.type_defs = get_tenv cx` by fs[env_consistent_def,env_context_consistent_def] >>
     simp[well_formed_type_def] >> metis_tac[env_consistent_var_type_evaluates]) >>
  drule lower_value_word_shape >> disch_then (qspec_then `env` mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem immutable_target_offset_bound[local]:
  expr_sim_inv_mods mods cenv cx env es /\
  FLOOKUP env.bare_globals (src,id) = SOME ty /\
  FLOOKUP env.bare_global_assignable (src,id) = SOME ty /\
  FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
  evaluate_type (get_tenv cx) ty = SOME tv ==>
  off + type_memory_size tv < dimword (:256)
Proof
  strip_tac >>
  qpat_x_assum `expr_sim_inv_mods _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
  qpat_x_assum `!src id ty. FLOOKUP env.bare_globals (src,id) = SOME ty /\ _ ==> _`
    (qspecl_then [`src`,`id`,`ty`] mp_tac) >>
  simp[SF CONJ_ss]
QED

Theorem immutable_target_array_compile_suffix[local]:
  compile_get_target_ptr compile_expr cenv (SubscriptTarget bt e) sa = (r,sb) /\
  compile_get_target_ptr compile_expr cenv bt sa = (rb,sm) /\
  SND (SND rb) = SOME (ValPT (ArrayT et bd)) /\
  lower_value compile_expr cenv (expr_type e) e sm = (iop,sn) ==>
  target_subscript_suffix cenv e rb iop sn = (r,sb)
Proof
  strip_tac >> drule target_subscript_compile_decompose >> simp[]
QED

Theorem immutable_tuple_target_source:
  expr_sim_inv_mods mods cenv cx env ee /\
  FLOOKUP (case ALOOKUP ee.immutables cx.txn.target of NONE => FEMPTY
    | SOME imms => get_source_immutables src imms) id = SOME (itv,iv) /\
  mem_path_offset itv path = SOME (k,ptv) /\
  evaluate_type (get_tenv cx) (TupleT tys) = SOME ptv /\
  evaluate_subscripts itv iv path = INL v /\
  0 <= n /\ Num n < LENGTH tys ==>
  ?tvs fv.
    ptv = TupleTV tvs /\
    evaluate_type (get_tenv cx) (EL (Num n) tys) = SOME (EL (Num n) tvs) /\
    mem_path_offset itv (path ++ [ValueSubscript (IntV n)]) =
      SOME (k + SUM (TAKE (Num n) (MAP (elem_size_in_location cenv LocCode) tys)),
            EL (Num n) tvs) /\
    evaluate_subscripts itv iv (path ++ [ValueSubscript (IntV n)]) = INL fv /\
    !gs. bind (extend_place cx (PlaceR (ImmutablePlace src id path))
                 (ValueSubscript (IntV n))) get_place (ee with gas_obs := gs) =
           (INL (ImmutablePlace src id (path ++ [ValueSubscript (IntV n)])),
            ee with gas_obs := gs)
Proof
  strip_tac >>
  drule_all immutable_path_value_type >> strip_tac >>
  drule_all evaluate_type_tuple_member >> strip_tac >> gvs[] >>
  drule_all typed_tuple_subscript >> strip_tac >>
  drule evaluate_type_TupleT_cases >> strip_tac >> gvs[] >>
  drule_all tuple_target_member_sizes >>
  disch_then (qspec_then `LocCode` (assume_tac o SIMP_RULE (srw_ss()) [is_slot_addressed_def])) >>
  `mem_step_offset (TupleTV tvs) (ValueSubscript (IntV n)) =
     SOME (SUM (TAKE (Num n) (MAP type_memory_size tvs)),EL (Num n) tvs)` by
    simp[mem_step_offset_def, valueEncodingProofsTheory.type_memory_size_list_sum, MAP_TAKE] >>
  drule_all_then assume_tac exprSimPropsTheory.mem_path_offset_snoc >>
  qpat_assum `mem_path_offset itv path = _`
    (strip_assume_tac o MATCH_MP exprSimPropsTheory.mem_path_offset_sound) >>
  drule_all evaluate_subscripts_append >> disch_then (qspec_then `[ValueSubscript (IntV n)]` assume_tac) >>
  qexists_tac `fv` >> simp[] >> gen_tac >>
  Cases_on `ALOOKUP ee.immutables cx.txn.target` >> gvs[] >>
  irule EQ_TRANS >> qexists_tac
    `((case evaluate_subscripts (TupleTV tvs) v [ValueSubscript (IntV n)] of
         INL _ => INL (ImmutablePlace src id (path ++ [ValueSubscript (IntV n)]))
       | INR err => INR (Error err)), ee with gas_obs := gs)` >>
  reverse conj_tac >- simp[] >>
  irule immutable_target_extend >> simp[] >> goal_assum (drule_at Any) >> simp[]
QED

Theorem immutable_target_subscript_sim_full:
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  body_base_target_full_ok_mods mods exps cx (SubscriptTarget bt e) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\
  target_indices_pre_mods mods cenv cx env bt /\
  ~target_subscript_overlap cenv bt e /\
  (!ix. expr_sim_inv_mods mods cenv cx env ix ==>
        expr_body_pre_mods mods cenv cx env e ix) /\
  cx.in_deploy /\ immutable_root cx bt /\ ~cx_const_name_mods mods (src,id) /\
  target_root bt = TopLevelNameTarget (src,id) /\
  imm_target_place_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx env bt es ==>
  imm_target_place_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx env (SubscriptTarget bt e) es
Proof
  strip_tac >> simp[imm_target_place_sim_full_def] >> rpt gen_tac >> strip_tac >>
  qpat_assum `type_place_target _ (SubscriptTarget _ _) = _`
    (strip_assume_tac o REWRITE_RULE [type_place_target_SubscriptTarget]) >>
  rename1 `type_place_target _ bt = SOME child_vt` >>
  qspecl_then [`bt`,`tops`,`ctx`,`cenv`,`cx`,`env`,`es`,`child_vt`] mp_tac
    immutable_target_place_type >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `bty` strip_assume_tac) >> gvs[] >>
  drule_all target_subscript_prefix_code_full >> strip_tac >>
  suspend "base"
QED

Resume immutable_target_subscript_sim_full[base]:
  drule_then (fn th => RULE_ASSUM_TAC (REWRITE_RULE[th, GSYM bind_assoc]) >>
                       REWRITE_TAC[th, GSYM bind_assoc])
    immutable_target_subscript_source >>
  `gas_admissible (eval_target_place cx bt) target_place_res_ok es` by
    (qpat_x_assum `gas_admissible _ _ _` mp_tac >>
     simp[gas_admissible_def, bind_def] >> rpt strip_tac >>
     Cases_on `res` >> simp[target_place_res_ok_def] >>
     first_x_assum (qspec_then `gs` mp_tac) >> simp[target_place_res_ok_def]) >>
  qpat_x_assum `imm_target_place_sim_full _ _ _ _ bt _`
    (mp_tac o REWRITE_RULE [imm_target_place_sim_full_def]) >>
  disch_then (qspecl_then [`st0`, `bty`, `sa`, `sm`, `shadow_sa`,
                           `shadow_sm`, `rb`, `s0`, `G0`, `tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full_mods F _ _ _ _ (eval_target_place cx bt) _ childQ childR` >>
  irule gas_outcome_full_mods_bind_all_path >>
  rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_place >>
      qexistsl_tac [`mid`, `t`, `v`] >> fs[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_place >> simp[])
  >~ [`storage_trace_frame (eval_target_place _ _)`]
  >- simp[evaluate_storage_trace_frame]
  >~ [`storage_trace_frame _`]
  >- (gen_tac >> BETA_TAC >> irule storage_trace_frame_bind_all >>
      simp[storage_trace_frame_bind,storage_trace_frame_get_place,
           storage_trace_frame_extend_place] >>
      irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
  qexists_tac `\H res ee G tn t. childQ H res ee G tn t /\ ~t.vs_halted /\
                                 ee.gas_obs = []` >>
  conj_tac
  >~ [`storage_trace_domain _ _ _`]
  >- suspend "index" >>
  irule gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
  conj_tac >- simp[] >>
  simp[Abbr `childR`] >> rpt strip_tac >>
  Cases_on `res` >> fs[expr_exit_def]
QED

Resume immutable_target_subscript_sim_full[index]:
  qx_genl_tac [`marks`, `res`, `mid1`, `G1`, `tn1`, `t1`] >>
  BETA_TAC >> strip_tac >> disj1_tac >>
  qunabbrev_tac `childQ` >> RULE_ASSUM_TAC BETA_RULE >>
  `valid_horizon cx st0 (storage_trace_horizon mid1.storage_trace)
     mid1.storage_trace` by fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==>
    (?src id path. res = INL (ImmutablePlace src id path) /\ _) /\ _`
    (qspec_then `storage_trace_horizon mid1.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >> gvs[] >>
  `SND (SND rb) = SOME (ValPT bty) /\ FST (SND rb) = SOME LocCode` by
    (qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==>
       imm_target_post H ctx func cenv cx es sa sm s0 mid1 src id path _ rb t1 /\ _`
       (qspec_then `storage_trace_horizon mid1.storage_trace` (drule_then strip_assume_tac)) >>
     fs[imm_target_post_def]) >>
  `(?et bd. bty = ArrayT et bd) \/ (?tys. bty = TupleT tys)` by
    (Cases_on `bty` >> fs[subscript_vtype_def]) >>
  gvs[]
  >- suspend "array" >>
  suspend "tuple"
QED

Resume immutable_target_subscript_sim_full[array]:
  qpat_assum `compile_get_target_ptr _ _ (gas_shadow_target (SubscriptTarget _ _)) _ = _`
    (assume_tac o REWRITE_RULE [gas_shadow_expr_def]) >>
  `target_subscript_suffix cenv e rb iop sn = (r,sb)` by
    (irule immutable_target_array_compile_suffix >> simp[] >>
     qexistsl_tac [`bt`,`sa`,`sm`] >> simp[]) >>
  `target_subscript_suffix (gas_shadow_env T cenv) (gas_shadow_expr e)
     rb iop shadow_sn = (r,shadow_sb)` by
    (irule immutable_target_array_compile_suffix >> simp[gas_shadow_expr_type] >>
     qexistsl_tac [`gas_shadow_target bt`,`shadow_sa`,`shadow_sm`] >>
     simp[gas_shadow_expr_type]) >>
  `ci_mono sa sm /\ ci_mono sm sn /\ ci_mono sn sb` by
    (irule target_subscript_compile_intervals >>
     qexistsl_tac [`bt`,`cenv`,`e`,`iop`,`r`,`rb`] >> simp[]) >>
  `ci_mono shadow_sa shadow_sm /\ ci_mono shadow_sm shadow_sn /\
   ci_mono shadow_sn shadow_sb` by
    (irule target_subscript_compile_intervals >>
     qexistsl_tac [`gas_shadow_target bt`,`gas_shadow_env T cenv`,`gas_shadow_expr e`,`iop`,`r`,`rb`] >>
     simp[gas_shadow_expr_type]) >>
  `fn_has_code sa sm func /\ fn_has_code sm sn func /\ fn_has_code sn sb func` by
    (irule target_subscript_interval_code >> simp[]) >>
  `fn_has_code shadow_sa shadow_sm shadow_func /\
   fn_has_code shadow_sm shadow_sn shadow_func /\
   fn_has_code shadow_sn shadow_sb shadow_func` by
    (irule target_subscript_interval_code >> simp[]) >>
  qabbrev_tac `p = ImmutablePlace src id path` >>
  `mid1 with gas_obs := [] = mid1` by
    simp[evaluation_state_component_equality] >>
  `eval_target_place cx bt
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
     (INL p, mid1)`
    by (qpat_assum `!tail. eval_target_place _ _ _ = _`
          (qspec_then `[]` (mp_tac o REWRITE_RULE [listTheory.APPEND_NIL])) >>
        qpat_assum `mid1 with gas_obs := [] = mid1` (fn th => rewrite_tac[th]) >>
        simp[Abbr `p`]) >>
  `eval_base_place cx bt (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
      (INL (PlaceR p),mid1)` by
    (irule tuplePlaceSourceHeadTheory.tuple_place_target_base_inversion >> simp[]) >>
  `body_const_cells_agree mods cx env mid1` by
    (irule body_const_cells_agree_base >>
     qpat_assum `eval_base_place cx bt _ = (INL (PlaceR p),mid1)` (irule_at Any) >>
     simp[]) >>
  `expr_sim_inv_mods mods cenv cx env mid1` by
    (mp_tac (Q.INST [`s` |-> `es with gas_obs := gas_explicit marks s0.vs_gas_readings`,
       `s'` |-> `mid1`,`t` |-> `bt`,`r` |-> `INL p`] aug_place_target_inv_mods) >>
     simp[]) >>
  `expr_body_pre_mods mods cenv cx env e mid1` by
    metis_tac[] >>
  `body_expr_full_ok_mods mods exps cx e` by
    (fs[bodyFullPredsModsTheory.body_base_target_full_ok_mods_def] >> first_x_assum irule >> metis_tac[]) >>
  `expr_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
     cenv cx (expr_type e) e mid1` by
    (drule_all body_expr_full_ok_linked_simulation >> simp[]) >>
  suspend "index_run"
QED

Resume immutable_target_subscript_sim_full[index_run]:
  `!fn inst s. frag_reachable ctx func t1 fn inst s ==>
    dalloca_fmp_headroom inst s` by
    (`!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
       metis_tac[bodyFullIfExpReachTheory.body_inv_no_phi_mods] >>
     qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==>
       gas_origin_ptr_path F _ (s0,G0,tn0) marks (OK t1,G1,tn1)`
       (qspec_then `storage_trace_horizon mid1.storage_trace` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     strip_tac >>
     metis_tac[bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom]) >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok mid1` by
    (simp[gas_admissible_def] >> rpt strip_tac >>
     Cases_on `res` >- simp[expr_res_ok_def] >> rename1 `INR ex` >>
     `target_place_res_ok (INR ex : place + exception)` suffices_by
       simp[target_place_res_ok_def, expr_res_ok_def] >>
     qpat_x_assum `gas_admissible (bind (eval_target_place _ _) _) _ _`
       (mp_tac o REWRITE_RULE [gas_admissible_def]) >>
     disch_then (qspec_then `gas_explicit marks s0.vs_gas_readings ++ gs`
                   mp_tac) >>
     qpat_assum `!tail. eval_target_place _ _ _ = _`
       (qspec_then `gs` assume_tac) >>
     simp[Once bind_def] >>
     `mid1 with gas_obs := gs = mid1 with gas_obs := gs` by simp[] >>
     simp[Once bind_def] >> gvs[]) >>
  `sa.cs_next_var <= sm.cs_next_var /\ sm.cs_next_var <= sn.cs_next_var /\
   sa.cs_next_id <= sm.cs_next_id` by fs[ci_mono_def] >>
  `local_ptrs_reserved cenv sm` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sa` >> simp[]) >>
  `return_buf_frame d cenv sm t1` by
    (qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==>
       imm_target_post H ctx func cenv cx es sa sm s0 mid1 src id path _ rb t1 /\ _`
       (qspec_then `storage_trace_horizon mid1.storage_trace` (drule_then strip_assume_tac)) >>
     qpat_x_assum `imm_target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE[imm_target_post_def]) >>
     irule return_buf_frame_frame >>
     qexistsl_tac [`cenv`, `s0`, `sa`] >> simp[]) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`, `sm`, `sn`, `shadow_sm`, `shadow_sn`, `iop`,
                           `t1`, `G1`, `tn1`] mp_tac) >>
  impl_tac
  >- (asm_rewrite_tac[] >> rpt conj_tac
      >- metis_tac[not_fresh_at_mono]
      >- metis_tac[not_fresh_at_mono] >>
      gen_tac >> strip_tac >>
      qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==>
        imm_target_post H ctx func cenv cx es sa sm s0 mid1 src id path _ rb t1 /\ _`
        (qspec_then `H` (drule_then strip_assume_tac)) >>
      fs[imm_target_post_def]) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full_mods F _ _ _ _ (bind (eval_expr cx e) _) _ idxQ idxR` >>
  irule gas_outcome_full_mods_bind_all >>
  rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >>
      qexistsl_tac [`mid`, `t`, `v`] >> fs[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[])
  >~ [`storage_trace_frame (bind _ _)`]
  >- (irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_read_result])
  >~ [`storage_trace_frame _`]
  >- simp[storage_trace_frame_bind,storage_trace_frame_get_place,
           storage_trace_frame_extend_place] >>
  qexists_tac `\H res ee G tn t. idxQ H res ee G tn t /\ ~t.vs_halted /\
                                 ee.gas_obs = []` >>
  conj_tac
  >~ [`storage_trace_domain _ _ _`]
  >- suspend "tail" >>
  irule gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ (bind (eval_expr _ _) _) _ _ _`
    (irule_at Any) >>
  conj_tac >- simp[] >>
  simp[Abbr `idxR`, Abbr `childR`] >> rpt strip_tac >>
  Cases_on `res` >> fs[expr_exit_def] >>
  conj_tac
  >- (qpat_x_assum `expr_exit (INR _) _`
        (MATCH_ACCEPT_TAC o MATCH_MP expr_exit_INR_retype)) >>
  fs[halt_exit_def]
QED

Resume immutable_target_subscript_sim_full[tail]:
  qx_genl_tac [`marks2`,`res2`,`mid2`,`G2`,`tn2`,`t2`] >>
  BETA_TAC >> strip_tac >> disj1_tac >>
  qunabbrev_tac `idxQ` >> RULE_ASSUM_TAC BETA_RULE >>
  `valid_horizon cx st0 (storage_trace_horizon mid2.storage_trace)
      mid2.storage_trace` by fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> (?v. res2 = INL v /\ _) /\ _`
    (qspec_then `storage_trace_horizon mid2.storage_trace` (drule_then strip_assume_tac)) >>
  qpat_x_assum `res2 = INL _` SUBST_ALL_TAC >>
  qexists_tac `v` >> simp[] >>
  `mid2 with gas_obs := [] = mid2` by
    simp[evaluation_state_component_equality] >>
  `bind (eval_expr cx e) (read_result cx)
     (mid1 with gas_obs := gas_explicit marks2 t1.vs_gas_readings) =
     (INL v,mid2)` by
    (qpat_assum `!tail. bind _ _ _ = _`
      (qspec_then `[]` (mp_tac o REWRITE_RULE [listTheory.APPEND_NIL])) >>
     qpat_assum `mid2 with gas_obs := [] = mid2` (fn th => rewrite_tac[th]) >>
     simp[]) >>
  qabbrev_tac `ix = mid1 with gas_obs := gas_explicit marks2 t1.vs_gas_readings` >>
  `expr_body_pre_mods mods cenv cx env e ix` by
    (simp[Abbr `ix`] >> metis_tac[]) >>
  `is_int_type (expr_type e) /\ ty = et` by
    (qpat_assum `subscript_vtype (Type (ArrayT et bd)) e = SOME (Type ty)` mp_tac >>
     simp_tac (srw_ss()) [subscript_vtype_def,AllCaseEqs()]) >>
  `is_word_type (expr_type e)` by
    (Cases_on `expr_type e` >> gvs[is_int_type_def] >>
     rename1 `is_word_type (BaseT bt')` >> Cases_on `bt'` >>
     gvs[is_int_type_def,is_word_type_def]) >>
  drule_all_then strip_assume_tac
    (SIMP_RULE (srw_ss() ++ ETA_ss) [] expr_body_pre_mods_value_type) >>
  qpat_assum `!w. INL v = INL w ==> _`
    (qspec_then `v` (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  gvs[] >>
  qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==>
    expr_post H ctx func cenv cx e mid1 sm sn t1 mid2 v iop t2 /\ _`
    (qspec_then `storage_trace_horizon mid2.storage_trace` (drule_then strip_assume_tac)) >>
  `?i iw. v = IntV i /\ eval_operand iop t2 = SOME iw /\
     i = (if is_signed_type (expr_type e) then w2i iw else &(w2n iw))` by
    (irule (INST_TYPE [alpha |-> ``:256``] bodyFullSubscriptSlotSourceTheory.int_index_post_view) >> simp[] >>
     qexistsl [`storage_trace_horizon mid2.storage_trace`,`cenv`,`ctx`,`cx`,
       `mid2`,`func`,`sn`,`sm`,`mid1`,`tyv`,`t1`] >> simp[]) >>
  gvs[] >>
  `!H. valid_horizon cx st0 H mid2.storage_trace ==>
     valid_horizon cx st0 H mid1.storage_trace` by
    (rpt strip_tac >>
     qspecl_then [`bind (eval_expr cx e) (read_result cx)`,
       `mid1 with gas_obs := gas_explicit marks2 t1.vs_gas_readings`,
       `INL (IntV (if is_signed_type (expr_type e) then w2i iw else &(w2n iw)))`,`mid2`]
       mp_tac (Q.GENL [`f`,`st`,`res`,`st'`] valid_horizon_frame) >>
     asm_rewrite_tac[] >>
     simp[storage_trace_frame_bind_all,evaluate_storage_trace_frame,
          storage_trace_frame_read_result]) >>
  `!H. valid_horizon cx st0 H mid1.storage_trace ==>
     valid_horizon cx st0 H es.storage_trace` by
    (rpt strip_tac >>
     qspecl_then [`eval_target_place cx bt`,
       `es with gas_obs := gas_explicit marks s0.vs_gas_readings`,`INL p`,`mid1`]
       mp_tac (Q.GENL [`f`,`st`,`res`,`st'`] valid_horizon_frame) >>
     asm_rewrite_tac[] >> simp[evaluate_storage_trace_frame]) >>
  qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==>
    imm_target_post H ctx func cenv cx es sa sm s0 mid1 src id path _ rb t1 /\ _`
    (qspec_then `storage_trace_horizon mid1.storage_trace` (drule_then
      (CONJUNCTS_THEN2 (strip_assume_tac o REWRITE_RULE[imm_target_post_def])
        assume_tac))) >>
  `IS_SOME (type_place_target env bt)` by simp[] >>
  drule_all_then (qx_choosel_then [`root_src`,`root`,`root_ty`] strip_assume_tac)
    typed_immutable_target_root >>
  `root_src = src /\ root = id` by
    (qpat_assum `target_root bt = TopLevelNameTarget (root_src,root)` mp_tac >>
     qpat_assum `target_root bt = TopLevelNameTarget (src,id)` (fn th => simp[NoAsms,th])) >>
  qpat_x_assum `root_src = src` SUBST_ALL_TAC >> gvs[] >>
  `evaluate_type (get_tenv cx) root_ty = SOME itv` by
    (qunabbrev_tac `p` >>
     drule_all_then strip_assume_tac immutable_target_write_root >>
     first_assum ACCEPT_TAC) >>
  `off + type_memory_size itv < dimword (:256)` by
    (mp_tac (Q.INST [`es` |-> `mid1`,
                   `ty` |-> `root_ty`, `tv` |-> `itv`] immutable_target_offset_bound) >>
     simp[]) >>
  `?raw. eval_expr cx e ix = (INL raw,mid2)` by
    (qpat_assum `bind (eval_expr cx e) (read_result cx) ix = (INL _,mid2)`
       (mp_tac o MATCH_MP (SIMP_RULE (srw_ss() ++ ETA_ss) [] eval_expr_read_INL)) >>
     disch_then (qx_choosel_then [`raw`,`mid`] strip_assume_tac) >>
     drule_then (SUBST_ALL_TAC o GSYM) read_result_state >>
     qexists_tac `raw` >> first_assum ACCEPT_TAC) >>
  rename1 `evaluate_subscripts itv iv path = INL base_v` >>

  `expr_sim_inv_mods mods cenv cx env mid2 /\
    ?current a. FLOOKUP (case ALOOKUP mid2.immutables cx.txn.target of
      NONE => FEMPTY | SOME imms => get_source_immutables src imms) id =
      SOME (itv,current) /\ evaluate_subscripts itv current path = INL a` by
    (match_mp_tac (Q.INST [`es` |-> `ix`,`idx` |-> `e`,`ee` |-> `mid2`,
       `res` |-> `INL raw`,`v` |-> `base_v`,`old` |-> `iv`,
       `root_ty` |-> `root_ty`,`path` |-> `path`] immutable_target_path_after_index) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qpat_assum `Abbrev (ix = _)` (fn th =>
       simp[NoAsms,REWRITE_RULE[markerTheory.Abbrev_def] th]) >>
     TRY (first_assum ACCEPT_TAC) >>
     rpt strip_tac >> first_assum (drule_all_then ACCEPT_TAC)) >>
  `?etv. evaluate_type (get_tenv cx) et = SOME etv /\ ptv = ArrayTV etv bd` by
    (qpat_assum `evaluate_type _ (ArrayT _ _) = _` mp_tac >>
     simp[NoAsms,evaluate_type_def] >>
     Cases_on `evaluate_type (get_tenv cx) et` >> simp[NoAsms] >>
     IF_CASES_TAC >> simp[NoAsms]) >>
  qpat_x_assum `ptv = ArrayTV etv bd` SUBST_ALL_TAC >>
  `value_has_type (ArrayTV etv bd) a` by
    (drule_all_then mp_tac immutable_path_value_type >> simp[]) >>
  qpat_x_assum `value_has_type (ArrayTV etv bd) a` mp_tac >>
  Cases_on `a` >> simp[NoAsms, value_has_type_def] >> strip_tac >>
  rename1 `evaluate_subscripts itv current path = INL (ArrayV av)` >>
  `type_memory_bytes cenv et = type_memory_size etv` by
    (mp_tac (Q.INST [`es` |-> `mid2`, `ty` |-> `et`, `rt` |-> `etv`]
       expr_sim_inv_mods_memory_bytes) >> simp[]) >>
  `rb = (FST rb,SOME LocCode,SOME (ValPT (ArrayT et bd)))` by
    (PairCases_on `rb` >> gvs[]) >>
  qpat_assum `rb = _` (fn th =>
    qpat_x_assum `target_subscript_suffix cenv e rb iop sn = (r,sb)`
      (mp_tac o ONCE_REWRITE_RULE[th])) >>
  rewrite_tac[target_subscript_suffix_array,elem_size_in_location_def,word_scale_def] >>
  disch_then (qx_choose_then `dst` strip_assume_tac) >>
  qpat_x_assum `r = (_,_,_)` SUBST_ALL_TAC >>
  suspend "run_tail"
QED

Resume immutable_target_subscript_sim_full[run_tail]:
  `!l. FST rb <> Label l` by
    drule_all_then ACCEPT_TAC target_subscript_typed_base_not_label_mods >>
  `sa.cs_next_id <= sm.cs_next_id` by fs[ci_mono_def] >>
  `local_ptrs_reserved cenv sn` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sa` >> simp[]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at sn x` by metis_tac[not_fresh_at_mono] >>
  `copy_old_operand sn (FST rb) /\ eval_operand (FST rb) t2 = SOME (n2w (off+k)) /\
    op_taint tn2 (FST rb) = {} /\ op_prov G2 (FST rb) = NONE` by
    (qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==>
       expr_post H ctx func cenv cx e mid1 sm sn t1 mid2 _ iop t2 /\ _`
       (qspec_then `storage_trace_horizon mid2.storage_trace`
         (drule_then (CONJUNCTS_THEN2
           (strip_assume_tac o REWRITE_RULE[expr_post_def]) assume_tac))) >>
     qpat_assum `target_ptr_ok cenv (PlaceR p) rb G1 tn1 t1`
       (strip_assume_tac o REWRITE_RULE[target_ptr_ok_def]) >>
     match_mp_tac (Q.INST [`arg` |-> `FST rb`,`sm` |-> `sm`,
       `t1` |-> `t1`,`tn1` |-> `tn1`,`G1` |-> `G1`,`lo` |-> `lo`,
       `cenv` |-> `cenv`,`es` |-> `mid1`] immutable_target_operand_frame) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[arithmeticTheory.ADD_COMM]) >>
  `post_value_type cenv e = expr_type e` by simp[] >>
  `copy_old_operand sn iop /\ (!l. iop <> Label l)` by
    (drule_all_then strip_assume_tac expr_body_pre_mods_lower_value_word_shape >>
     rewrite_tac[copy_old_operand_def] >> conj_tac >> first_assum ACCEPT_TAC) >>
  `op_taint tn2 iop = {} /\ op_prov G2 iop = NONE` by
    (qpat_assum `is_word_type (expr_type e)` (fn word =>
      qpat_assum `ptr_val_ok cx (expr_type e) _ iop G2 tn2 t2`
        (ACCEPT_TAC o SIMP_RULE std_ss [ptr_val_ok_def,word]))) >>
  `MAP FDOM es.scopes = MAP FDOM mid1.scopes` by
    (drule_then mp_tac vyperEvalExprPreservesScopesDomTheory.eval_target_place_preserves_scopes_dom >>
     simp[]) >>
  `!H. valid_horizon cx st0 H mid2.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid2 t2 /\ storage_well_formed_on cx mid2 (FST H) /\
    wb_frame cenv es mid2 sa s0 t2 /\ ghost_inv_at (DF H) lo d cenv cx mid2 G2 tn2 t2 /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G2 tn2` by suspend "frames" >>
  `sa.cs_next_var <= sn.cs_next_var /\ s0.vs_alloca_next <= t2.vs_alloca_next` by
    decide_tac >>
  `compile_array_subscript (FST rb) iop
      (case bd of Fixed _ => F | Dynamic _ => T)
      (case bd of Fixed n => n | Dynamic _ => 0) 32 (type_memory_size etv)
      (is_signed_type (expr_type e))
      (compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca LocCode) sn = (dst,sb)` by
    (qpat_assum `type_memory_bytes cenv et = type_memory_size etv` (fn bytes =>
       qpat_assum `compile_array_subscript _ _ _ _ _ _ _ _ _ = (dst,sb)`
         (ACCEPT_TAC o SIMP_RULE std_ss [is_slot_addressed_def,bytes]))) >>
  qunabbrev_tac `p` >>
  irule gas_outcome_full_mods_post_source >>
  irule_at Any immutable_target_array_tail >>
  simp[Abbr `childR`] >>
  qexistsl [`tops`,`tn0`,`sn`,`is_signed_type (expr_type e)`,`sb`,`sa`,`s0`,
    `mods`,`iw`,`iop`,`exps`,`et`,`es`,`env`,`dst`,`d`,`FST rb`,`G0`] >>
  simp[arithmeticTheory.ADD_COMM] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  suspend "tail_post"
QED

Resume immutable_target_subscript_sim_full[tail_post]:
  conj_tac >-
    (qpat_assum `cenv.ce_is_ctor` (fn ctor =>
       qpat_assum `compile_array_subscript _ _ _ _ 32 (type_memory_size etv) _ _ _ = _`
         (ACCEPT_TAC o REWRITE_RULE [EQT_INTRO ctor]))) >>
  conj_tac >-
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon cx st0 H mid2.storage_trace ==>
       stmt_state_rel H ctx func cenv cx mid2 t2 /\ _`
       (qspec_then `H` (drule_then strip_assume_tac)) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  simp[target_root_def] >>
  reverse conj_tac >- (
    `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
       cenv cx s0 tn0 t2 tn2` by
      (irule target_subscript_ctor_immutable_kept >>
       qexistsl_tac [`t1`,`tn1`] >> simp[]) >>
    qmatch_goalsub_rename_tac `ctor_immutable_kept lo _ cenv cx s0 tn0 st tn` >>
    qpat_assum `st.vs_memory = t2.vs_memory` (fn memory =>
      qpat_assum `tn.t_mem = tn2.t_mem` (fn taint =>
        PURE_REWRITE_TAC [ctor_immutable_kept_def, memory, taint])) >>
    qpat_assum `ctor_immutable_kept lo _ cenv cx s0 tn0 t2 tn2`
      (ACCEPT_TAC o PURE_REWRITE_RULE [ctor_immutable_kept_def])) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `?xs. !tail. _ = (_, ee with gas_obs := tail)`
    (qx_choose_then `xs` assume_tac) >>
  `ee.immutables = mid2.immutables` by
    (qpat_assum `!tail. _ = (_, ee with gas_obs := tail)`
       (qspec_then `[]` (mp_tac o AP_TERM ``SND : (place + exception) # evaluation_state -> evaluation_state``)) >>
     simp[immutable_target_extend_state] >>
     disch_then (mp_tac o AP_TERM ``(\s:evaluation_state. s.immutables)``) >> simp[]) >>
  Cases_on `bd`
  >- (fs[allocLimitsTheory.target_through_dynarray_def,imm_target_post_def] >>
      qpat_x_assum `itv' = itv` SUBST_ALL_TAC >>
      match_mp_tac (Q.INST [`k` |-> `k`,`k'` |-> `k'`,
        `tv` |-> `ArrayTV etv (Fixed n)`,`tv'` |-> `ptv`]
        immutable_target_fixed_snoc) >> simp[]) >>
  qpat_x_assum `~target_through_dynarray cenv (SubscriptTarget bt e)` mp_tac >>
  qpat_assum `target_place_type cenv bt = SOME (ValPT (ArrayT et (Dynamic n)))`
    (fn ty => simp[NoAsms,Once allocLimitsTheory.target_through_dynarray_def,ty])
QED


Resume immutable_target_subscript_sim_full[frames]:
  gen_tac >> strip_tac >>
  `valid_horizon cx st0 H mid1.storage_trace` by
    (first_assum (drule_then ACCEPT_TAC)) >>
  `valid_horizon cx st0 H es.storage_trace` by
    (first_assum (drule_then ACCEPT_TAC)) >>
  qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
    (qspec_then `H` (drule_then strip_assume_tac)) >>
  qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==>
    expr_post H ctx func cenv cx e mid1 sm sn t1 mid2 _ iop t2 /\ _`
    (qspec_then `H` (drule_then strip_assume_tac)) >>
  `wb_frame cenv es mid1 sa s0 t1` by
    (rewrite_tac[wb_frame_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `wb_frame cenv mid1 mid2 sm t1 t2` by
    drule_then ACCEPT_TAC exprSimWordArgsTheory.expr_post_frame >>
  `stmt_state_rel H ctx func cenv cx mid2 t2 /\
    storage_well_formed_on cx mid2 (FST H)` by
    (qpat_assum `expr_post H ctx func cenv cx e mid1 sm sn t1 mid2 _ iop t2`
       (strip_assume_tac o REWRITE_RULE [expr_post_def]) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `wb_frame cenv es mid2 sa s0 t2` by
    (match_mp_tac (Q.INST [`H` |-> `H`]
       (Q.SPECL [`func`,`cenv`,`cx`,`es`,`s0`,`sa`,`mid1`,`mid2`,
          `sm`,`t1`,`t2`,`ctx`]
          (INST_TYPE [alpha |-> ``:256``] exprSimWordArgsTheory.wb_frame_trans))) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  match_mp_tac (Q.SPECL [`lo`,`cenv`,`es`,`sa`,`G0`,`tn0`,`s0`,
      `G1`,`tn1`,`mid1`,`sm`,`G2`,`tn2`,`t1`,`H`,`ctx`,`func`,`cx`,`mid1`]
    (INST_TYPE [beta |-> ``:256``] wordArgsPtrTheory.ghost_kept_at_wb_trans)) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume immutable_target_subscript_sim_full[tuple]:
  rename1 `type_place_target env bt = SOME (Type (TupleT tys))` >>
  drule target_subscript_tuple_literal >>
  disch_then (qspec_then `cx` strip_assume_tac) >> gvs[] >>
  `mid1 with gas_obs := [] = mid1` by simp[evaluation_state_component_equality] >>
  `eval_target_place cx bt (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
     (INL (ImmutablePlace src id path),mid1)` by
    (qpat_assum `!tail. eval_target_place _ _ _ = _`
       (qspec_then `[]` (mp_tac o REWRITE_RULE [APPEND_NIL])) >>
     qpat_assum `mid1 with gas_obs := [] = mid1` (fn th => rewrite_tac[th])) >>
  `expr_sim_inv_mods mods cenv cx env mid1` by
    (irule aug_place_target_inv_mods >>
     qexistsl [`INL (ImmutablePlace src id path)`,
       `es with gas_obs := gas_explicit marks s0.vs_gas_readings`, `bt`] >> simp[]) >>
  qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==>
       imm_target_post H ctx func cenv cx es sa sm s0 mid1 src id path _ rb t1 /\ _`
    (qspec_then `storage_trace_horizon mid1.storage_trace`
      (drule_then (strip_assume_tac o REWRITE_RULE [imm_target_post_def]))) >>
  drule_all immutable_tuple_target_source >> strip_tac >>
  `!gs. bind (bind (eval_expr cx e) (read_result cx))
     (\v. bind (extend_place cx (PlaceR (ImmutablePlace src id path))
             (ValueSubscript v)) get_place) (mid1 with gas_obs := gs) =
     (INL (ImmutablePlace src id (path ++ [ValueSubscript (IntV n)])),
       mid1 with gas_obs := gs)` by simp[Once bind_def] >>
  qpat_assum `compile_get_target_ptr _ _ (SubscriptTarget _ _) sa = _`
    (mp_tac o MATCH_MP target_subscript_compile_decompose) >>
  simp[] >> strip_tac >> gvs[compile_tuple_subscript_def,oEL_THM] >>
  suspend "tuple_add"
QED

Resume immutable_target_subscript_sim_full[tuple_add]:
  qmatch_asmsub_abbrev_tac `emit_op ADD [FST rb; Lit (n2w field_off)] sm` >>
  `op_taint tn1 (FST rb) = {}` by fs[target_ptr_ok_def] >>
  rename1 `emit_op ADD _ sm = (dst,sb)` >>
  mp_tac (Q.INST [`ee` |-> `mid1`, `t` |-> `t1`, `G` |-> `G1`, `tn` |-> `tn1`,
     `bty` |-> `TupleT tys`, `fty` |-> `EL (Num n) tys`, `ftv` |-> `EL (Num n) tvs`,
     `path'` |-> `path ++ [ValueSubscript (IntV n)]`,
     `explicit` |-> `gas_explicit_sites ctx shadow_ctx`] immutable_target_field_add_frame) >>
  (impl_tac >- (simp[Abbr `field_off`] >> gen_tac >> strip_tac >>
    qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> imm_target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
      (drule_then strip_assume_tac) >> simp[])) >> strip_tac >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qexistsl_tac [`G'`,`mid1`,`INL (ImmutablePlace src id (path ++ [ValueSubscript (IntV n)]))`,
    `u`,`tn'`] >> simp[target_root_def] >> rpt strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==>
      gas_origin_ptr_path F _ _ _ _ /\ _` (drule_then strip_assume_tac) >>
  simp[allocLimitsTheory.target_through_dynarray_def] >> rpt strip_tac >> gvs[]
  >~ [`fixed_shape_path itv _`]
  >- (match_mp_tac (Q.INST [`k` |-> `k`,`k'` |-> `field_off+k`,
        `tv` |-> `TupleTV tvs`,`tv'` |-> `EL (Num n) tvs`]
        immutable_target_fixed_snoc) >>
      qpat_assum `~target_through_dynarray cenv (SubscriptTarget bt e)`
        (mp_tac o ONCE_REWRITE_RULE [allocLimitsTheory.target_through_dynarray_def]) >>
      simp[] >> strip_tac >> first_assum (drule_then ACCEPT_TAC)) >>
  irule target_subscript_ctor_immutable_kept >>
  qexistsl [`t1`,`tn1`] >> simp[ctor_immutable_kept_def]
QED

Finalise immutable_target_subscript_sim_full
