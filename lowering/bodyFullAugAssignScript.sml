(*
 * Augmented assignment over the finite-horizon joint judgment.
 * Stated over the finite-horizon full family (bodySimFull), one sub-shape
 * per S1 dispatch arm of bodySimStmtCases/bodySimDeclCases, so the case in
 * bodyFullCases closes by the same case split.
 *
 * TOP-LEVEL: the body_*_full sub-shape theorems below.
 *)
Theory bodyFullAugAssign
Ancestors stateFrame[qualified,ignore_grammar] bodyPtrDefs[qualified,ignore_grammar]
  stateRelProj exprBodyPreProps[qualified,ignore_grammar]
  bodyTypedTargetScope augAssignFullTargetRoutes augAssignFullToplevelRoute augAssignFullEntryPre augAssignFullCodeStages
  augAssignFullBindStages augAssignFullSourceReplay augAssignFullRhsSaved
  augAssignFullLoad augAssignFullImmutableValidLoad augAssignFullImmutableCertificate
  augAssignFullStageFrames augAssignFullImmutableStageFrames augAssignFullWriteback
  augAssignFullOperandReady augAssignFullOperatorSource
  augAssignFullCurrentSource augAssignFullOperator bodyFullBuiltinWordPowCompose
  exprSimSource targetPlaceSim
  bodyFullTarget bodyFullTargetDefs bodyFullTargetRoots bodyPtrPopTargetFragTransport
  stmtSimAugAssignPlace stmtSimAugAssignPlaceMemory stmtSimProps loweringPosts allocLimits
  gasContext targetPlaceSimCases stmtSimDefs vyperExprNoControl
  tuplePlaceHeadGas gasOutcomeFullGuarded
  bodyFullPreds bodySimFull gasShadow bodySim exprSimHypsDefs supportedStmts
  compileEnv exprLowering stmtLowering vyperTypeSystem vyperContext
  vyperInterpreter vyperState vyperValue vyperAST list finite_map
  bodyFullShared vyperEvalExprPreservesScopesDom vyperScopePreservation
  vyperStatePreservation vyperStorageFootprint vyperStorageTrace
  bodyFullIfExpReach
  augAssignFullLoadImmutableResources augAssignFullLoadFrame
  context exprSimCopy bodyFullAssign immutableAssignStore
  bodyImmutableAugAssignStore bodyImmutableAugAssignExec vyperPlaceFrames
  augAssignFullImmutableDeadMask exprSafeOperand words
  bodyAugPlaceTarget bodyInvCodeProps constSubstCorrect vyperTypeConstantCells
  immutableWordStorePath immutableRegionFrameProps immutableRegionTypingProps immutableDeployAssignRestore
  immutableDeployAssignMemoryFrame immutableCtorWordStoreGhost
  targetOverlapAccess vyperImmutableAccessFrame bodyFullSubscriptLiveImmSelect
  vyperImmutableMetadataFrame vyperTypeInvariants augAssignFullEntryFrame
  stmtSimDeclStore exprSimProps[qualified,ignore_grammar]
  placeMemoryPathRebuild[qualified,ignore_grammar] fragExec[qualified,ignore_grammar]
  bodyFullShadowBodyInv[qualified,ignore_grammar] bodyInvSplit[qualified,ignore_grammar]
  vyperTypeEnv[qualified,ignore_grammar] exprLoweringProps[qualified,ignore_grammar]
  valueEncodingProps[qualified,ignore_grammar] loweringStateRelDefs[qualified,ignore_grammar]
  bodyFullPostsMods[qualified] bodyFullPredsMods[qualified]
  bodyAugOrdinaryPre augAssignFullLinkedEntry augAssignFullOutcomeBridge augAssignLinkedLoad bodyAugMemoryStoreMods bodyCalldataSliceSource bodyFullWordNotSource augAssignStoreHorizon augAssignMemorySourceMods augAssignFullLinkedSource augAssignRootAccess augAssignFullImmutableBind gasOutcomeFullPostPathMods[qualified] gasOutcomeFullBindMods[qualified] targetLocalLive[qualified] bodyFullBopOperandEntry[qualified] augAssignLinkedLoadResources augAssignLinkedRhsBind bodyAugGuardedPrefixMods bodyFullImmutablePathStore[qualified] augAssignFullLinkedPathSource augAssignLinkedImmutableEntry augAssignLinkedRhsPre bodyAugImmRouteJoinMods gasOutcomeInitialDomainMods bodyActiveStmtCallsMods bodyInvMetadataProps bodyExprPreFacts allocLimitsProps popTargetPre bodySimAugPlaceLoad bodyCallSupport vyperTypeCallStackSoundness vyperTypeCallGraph supportedStmtTraverse supportedExprTraverse targetPlaceLive supportedExprs targetPlaceSimCasesBase augAssignFullLinkedPathLoad bodyCreateOperandReplay bodySimStmtFacts[qualified] augAssignLinkedWriteEntry

val _ = Parse.hide "body";

Theorem augassign_scopes_dom[local]:
  eval_stmt cx (AugAssign aty target bop e) es = (res,ee) ==>
  MAP FDOM ee.scopes = MAP FDOM es.scopes
Proof
  simp[augassign_source_bind, bind_def, AllCaseEqs()] >> strip_tac >>
  imp_res_tac eval_target_place_preserves_scopes_dom >>
  imp_res_tac read_place_state >> imp_res_tac place_type_value_state >>
  imp_res_tac eval_expr_preserves_scopes_dom >> imp_res_tac read_result_scopes >>
  imp_res_tac lift_sum_state >> imp_res_tac write_place_scopes_dom >>
  gvs[] >> metis_tac[]
QED

Theorem augassign_sep_outcome[local]:
  return_buf_frame d cenv sa s0 /\ return_buf_sep d cenv es s0 /\
  local_ptrs_reserved cenv sa /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
       stmt_state_rel H ctx func cenv cx es s0) /\
  gas_outcome_full (DF,lo,explicit,ctx,func,PG) tops cx st0
    (eval_stmt cx (AugAssign aty target bop e)) (es,s0,G0,tn0)
    (\H res ee G tn t.
      (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==>
             lookup_var x t = SOME w) /\
      (return_buf_sep d cenv ee t ==> Q H res ee G tn t)) R ==>
  gas_outcome_full (DF,lo,explicit,ctx,func,PG) tops cx st0
    (eval_stmt cx (AugAssign aty target bop e)) (es,s0,G0,tn0) Q R
Proof
  strip_tac >>
  qpat_assum `gas_outcome_full _ _ _ _ _ _ _ _` (fn outcome =>
    qpat_assum `return_buf_frame d cenv sa s0` (fn frame =>
      qpat_assum `return_buf_sep d cenv es s0` (fn sep =>
        assume_tac (MATCH_MP gas_outcome_full_return_buf_allocas
          (LIST_CONJ [outcome,frame,sep]))))) >>
  irule gasOutcomeFullComposeTheory.gas_outcome_full_post_source >>
  qpat_assum `gas_outcome_full _ _ _ _ _ _ (\H res ee G tn t. _ /\
       (!bw cap. d = SOME (bw,cap) ==> allocas_from _ t)) R` (irule_at Any) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  `ee with gas_obs := [] = ee` by
    (qpat_x_assum `ee.gas_obs = []` (fn th => simp[GSYM th])) >>
  `eval_stmt cx (AugAssign aty target bop e) (es with gas_obs := xs) = (res,ee)` by
    (qpat_assum `ee with gas_obs := [] = ee` (fn eq =>
       qpat_assum `!tail. eval_stmt _ _ _ = _`
         (qspec_then `[]` (ACCEPT_TAC o PURE_REWRITE_RULE [listTheory.APPEND_NIL,eq])))) >>
  `valid_horizon cx st0 H es.storage_trace` by
    (mp_tac (Q.INST [`st` |-> `es with gas_obs := xs`,
       `f` |-> `eval_stmt cx (AugAssign aty target bop e)`,
       `res` |-> `res`, `st'` |-> `ee`, `H` |-> `H`,
       `st0` |-> `st0`, `cx` |-> `cx`]
       (INST_TYPE [alpha |-> oneSyntax.one_ty] valid_horizon_frame)) >>
     simp[evaluate_storage_trace_frame]) >>
  `MAP FDOM ee.scopes = MAP FDOM es.scopes` by
    (drule augassign_scopes_dom >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx es s0` by metis_tac[] >>
  first_x_assum irule >>
  irule (INST_TYPE [alpha |-> ``:256``] return_buf_sep_locals_kept) >>
  conj_tac >- metis_tac[arithmeticTheory.ADD_COMM] >>
  qexistsl_tac [`H`,`ctx`,`cx`,`es`,`func`,`s0`,`sa`] >> simp[]
QED

(* A local. *)
Theorem body_augassign_local_full:
  !cx aty bop id e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
    (!s'' p t' s'3' cur t'' s'4' ptv t'3'.
       eval_target_place cx (NameTarget id) s'' = (INL p,t') /\
       read_place cx p s'3' = (INL cur,t'') /\
       place_type_value cx p s'4' = (INL ptv,t'3') ==>
       body_expr_full_ok_mods mods exps cx e) /\
    body_base_target_full_ok_mods mods exps cx (NameTarget id) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    supported_stmt tops bindings (AugAssign aty (NameTarget id) bop e) /\
    (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (AugAssign aty (NameTarget id) bop e) ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\
    ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (AugAssign aty (NameTarget id) bop e) = SOME env' /\
    stmt_exprs_ok cenv (AugAssign aty (NameTarget id) bop e) /\
    ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (AugAssign aty (NameTarget id) bop e) /\
    call_evaluation_safe cx (int_calls_stmt (AugAssign aty (NameTarget id) bop e)) /\
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (AugAssign aty (NameTarget id) bop e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (AugAssign aty (NameTarget id) bop e)))
      (eval_stmt cx (AugAssign aty (NameTarget id) bop e)) es
Proof
  suspend "use_ordinary"
QED

(* A scalar top-level variable. *)
Theorem body_augassign_toplevel_word_full:
  !cx aty bop nsid e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
    (!s'' p t' s'3' cur t'' s'4' ptv t'3'.
       eval_target_place cx (TopLevelNameTarget nsid) s'' = (INL p,t') /\
       read_place cx p s'3' = (INL cur,t'') /\
       place_type_value cx p s'4' = (INL ptv,t'3') ==>
       body_expr_full_ok_mods mods exps cx e) /\
    body_base_target_full_ok_mods mods exps cx (TopLevelNameTarget nsid) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    supported_stmt tops bindings (AugAssign aty (TopLevelNameTarget nsid) bop e) /\
    (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (AugAssign aty (TopLevelNameTarget nsid) bop e) ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\
    ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (AugAssign aty (TopLevelNameTarget nsid) bop e) = SOME env' /\
    stmt_exprs_ok cenv (AugAssign aty (TopLevelNameTarget nsid) bop e) /\
    ~supported_stmt_expr_exists
      (unallocated_bare_global_root cenv env) (AugAssign aty (TopLevelNameTarget nsid) bop e) /\
    (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
                (vyperSubscriptOverlap$accesses_stmt (AugAssign aty (TopLevelNameTarget nsid) bop e)) /\
           IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
           IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
    call_evaluation_safe cx (int_calls_stmt (AugAssign aty (TopLevelNameTarget nsid) bop e)) /\
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
    FLOOKUP env.bare_global_assignable nsid = NONE /\
    (?src id ts tr slot. nsid = (src,id) /\
      get_module_code cx src = SOME ts /\
      find_var_decl_by_name id ts = SOME (StorageVarDecl tr aty,id) /\
      lookup_var_slot_from_layout cx tr src id = SOME slot) ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (AugAssign aty (TopLevelNameTarget nsid) bop e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (AugAssign aty (TopLevelNameTarget nsid) bop e)))
      (eval_stmt cx (AugAssign aty (TopLevelNameTarget nsid) bop e)) es
Proof
  suspend "use_ordinary"
QED

(* A field of a struct local. *)
Theorem body_augassign_attr_local_full:
  !cx aty bop id fld e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
    (!s'' p t' s'3' cur t'' s'4' ptv t'3'.
       eval_target_place cx (AttributeTarget (NameTarget id) fld) s'' = (INL p,t') /\
       read_place cx p s'3' = (INL cur,t'') /\
       place_type_value cx p s'4' = (INL ptv,t'3') ==>
       body_expr_full_ok_mods mods exps cx e) /\
    body_base_target_full_ok_mods mods exps cx (AttributeTarget (NameTarget id) fld) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    supported_stmt tops bindings (AugAssign aty (AttributeTarget (NameTarget id) fld) bop e) /\
    (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (AugAssign aty (AttributeTarget (NameTarget id) fld) bop e) ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\
    ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (AugAssign aty (AttributeTarget (NameTarget id) fld) bop e) = SOME env' /\
    stmt_exprs_ok cenv (AugAssign aty (AttributeTarget (NameTarget id) fld) bop e) /\
    ~supported_stmt_expr_exists
      (unallocated_bare_global_root cenv env) (AugAssign aty (AttributeTarget (NameTarget id) fld) bop e) /\
    (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
                (vyperSubscriptOverlap$accesses_stmt (AugAssign aty (AttributeTarget (NameTarget id) fld) bop e)) /\
           IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
           IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
    call_evaluation_safe cx (int_calls_stmt (AugAssign aty (AttributeTarget (NameTarget id) fld) bop e)) /\
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (AugAssign aty (AttributeTarget (NameTarget id) fld) bop e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (AugAssign aty (AttributeTarget (NameTarget id) fld) bop e)))
      (eval_stmt cx (AugAssign aty (AttributeTarget (NameTarget id) fld) bop e)) es
Proof
  suspend "use_ordinary"
QED

(* A field of a storage struct. *)
Theorem body_augassign_attr_storage_full:
  !cx aty bop nsid fld e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
    (!s'' p t' s'3' cur t'' s'4' ptv t'3'.
       eval_target_place cx (AttributeTarget (TopLevelNameTarget nsid) fld) s'' = (INL p,t') /\
       read_place cx p s'3' = (INL cur,t'') /\
       place_type_value cx p s'4' = (INL ptv,t'3') ==>
       body_expr_full_ok_mods mods exps cx e) /\
    body_base_target_full_ok_mods mods exps cx (AttributeTarget (TopLevelNameTarget nsid) fld) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    supported_stmt tops bindings (AugAssign aty (AttributeTarget (TopLevelNameTarget nsid) fld) bop e) /\
    (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (AugAssign aty (AttributeTarget (TopLevelNameTarget nsid) fld) bop e) ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\
    ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (AugAssign aty (AttributeTarget (TopLevelNameTarget nsid) fld) bop e) = SOME env' /\
    stmt_exprs_ok cenv (AugAssign aty (AttributeTarget (TopLevelNameTarget nsid) fld) bop e) /\
    ~supported_stmt_expr_exists
      (unallocated_bare_global_root cenv env) (AugAssign aty (AttributeTarget (TopLevelNameTarget nsid) fld) bop e) /\
    (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
                (vyperSubscriptOverlap$accesses_stmt (AugAssign aty (AttributeTarget (TopLevelNameTarget nsid) fld) bop e)) /\
           IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
           IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
    call_evaluation_safe cx (int_calls_stmt (AugAssign aty (AttributeTarget (TopLevelNameTarget nsid) fld) bop e)) /\
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
    FLOOKUP env.bare_global_assignable nsid = NONE /\
    (?src id ts tr slot sid. nsid = (src,id) /\
      get_module_code cx src = SOME ts /\
      find_var_decl_by_name id ts = SOME (StorageVarDecl tr (StructT sid),id) /\
      lookup_var_slot_from_layout cx tr src id = SOME slot) ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (AugAssign aty (AttributeTarget (TopLevelNameTarget nsid) fld) bop e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (AugAssign aty (AttributeTarget (TopLevelNameTarget nsid) fld) bop e)))
      (eval_stmt cx (AugAssign aty (AttributeTarget (TopLevelNameTarget nsid) fld) bop e)) es
Proof
  suspend "use_ordinary"
QED

Theorem augassign_linked_sep_outcome[local]:
  return_buf_frame d cenv sa s0 /\ return_buf_sep d cenv es s0 /\
  local_ptrs_reserved cenv sa /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
       stmt_state_rel H ctx func cenv cx es s0) /\
  gas_outcome_full_mods (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_stmt cx (AugAssign aty target bop e)) (es,s0,G0,tn0)
    (\H res ee G tn t.
      (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==>
             lookup_var x t = SOME w) /\
      (return_buf_sep d cenv ee t ==> Q H res ee G tn t)) R ==>
  gas_outcome_full_mods (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_stmt cx (AugAssign aty target bop e)) (es,s0,G0,tn0) Q R
Proof
  strip_tac >> drule_all gas_outcome_full_mods_return_buf_allocas >> strip_tac >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods _ _ _ _ _ _ (\H res ee G tn t. _ /\
       (!bw cap. d = SOME (bw,cap) ==> allocas_from _ t)) R` (irule_at Any) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  `ee with gas_obs := [] = ee` by
    (qpat_x_assum `ee.gas_obs = []` (fn th => simp[GSYM th])) >>
  `eval_stmt cx (AugAssign aty target bop e) (es with gas_obs := xs) = (res,ee)` by
    (qpat_assum `ee with gas_obs := [] = ee` (fn eq =>
       qpat_assum `!tail. eval_stmt _ _ _ = _`
         (qspec_then `[]` (ACCEPT_TAC o PURE_REWRITE_RULE [listTheory.APPEND_NIL,eq])))) >>
  `valid_horizon cx st0 H es.storage_trace` by
    (mp_tac (Q.INST [`st` |-> `es with gas_obs := xs`,
       `f` |-> `eval_stmt cx (AugAssign aty target bop e)`,
       `res` |-> `res`, `st'` |-> `ee`, `H` |-> `H`,
       `st0` |-> `st0`, `cx` |-> `cx`]
       (INST_TYPE [alpha |-> oneSyntax.one_ty] valid_horizon_frame)) >>
     simp[evaluate_storage_trace_frame]) >>
  `MAP FDOM ee.scopes = MAP FDOM es.scopes` by
    (drule augassign_scopes_dom >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx es s0` by metis_tac[] >>
  first_x_assum irule >>
  irule (INST_TYPE [alpha |-> ``:256``] return_buf_sep_locals_kept) >>
  conj_tac >- metis_tac[arithmeticTheory.ADD_COMM] >>
  qexistsl_tac [`H`,`ctx`,`cx`,`es`,`func`,`s0`,`sa`] >> simp[]
QED

Theorem augassign_nested_immutable_pre_full[local]:
  !cx aty bop t e DF lo d PG tops ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
    (!s'' p t' s'3' cur t'' s'4' ptv t'3'.
       eval_target_place cx t s'' = (INL p,t') /\
       read_place cx p s'3' = (INL cur,t'') /\
       place_type_value cx p s'4' = (INL ptv,t'3') ==>
       body_expr_full_ok_mods mods exps cx e) /\
    body_base_target_full_ok_mods mods exps cx t /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    target_indices_pre_mods mods cenv cx env t /\
    (!ix s. MEM ix (target_indices t) /\ expr_sim_inv_mods mods cenv cx env s ==>
            expr_body_pre_mods mods cenv cx env ix s) /\
    (!s. expr_sim_inv_mods mods cenv cx env s ==>
         expr_body_pre_mods mods cenv cx env e s) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\
    ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (AugAssign aty t bop e) = SOME env' /\
    stmt_exprs_ok cenv (AugAssign aty t bop e) /\
    ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (AugAssign aty t bop e) /\
    (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
                (vyperSubscriptOverlap$accesses_stmt (AugAssign aty t bop e)) /\
           IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
           IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
    call_evaluation_safe cx (int_calls_stmt (AugAssign aty t bop e)) /\
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
    ~(?id. t = NameTarget id) /\
    ~(?id fld. t = AttributeTarget (NameTarget id) fld) /\
    immutable_root cx t /\ ~(?nsid. t = TopLevelNameTarget nsid) /\
    ~supported_stmt_expr_exists (const_name_root_mods mods) (AugAssign aty t bop e) ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (AugAssign aty t bop e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (AugAssign aty t bop e)))
      (eval_stmt cx (AugAssign aty t bop e)) es
Proof
  rpt gen_tac >> strip_tac >>
  drule (cj 1 aug_place_typing) >> strip_tac >>
  drule_all aug_place_typing_word_mods >> strip_tac >>
  `IS_SOME (type_place_target env t)` by simp[] >>
  drule_all typed_immutable_target_root >>
  disch_then (qx_choosel_then [`src`,`id`,`root_ty`] STRIP_ASSUME_TAC) >>
  `IS_SOME (FLOOKUP cenv.ce_module_vars (src,id))` by
    (first_x_assum irule >> simp[augassign_root_write_access]) >>
  `imm_target_place_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx env t es` by
    (irule body_imm_target_place_sim_full >> simp[] >>
     qexistsl_tac [`exps`,`mods`,`tops`] >> simp[]) >>
  simp[stmt_frag_full_def] >> rpt gen_tac >> strip_tac >>
  `(!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x)` by
    fs[ret_pc_ok_def] >>
  `gas_admissible (eval_target_place cx t) target_place_res_ok es` by
    (simp[gas_admissible_def] >> rpt gen_tac >> strip_tac >>
     Cases_on `res` >> simp[target_place_res_ok_def] >>
     rename1 `eval_target_place cx t _ = (INR ex,ee)` >>
     `no_control_exc ex` by
       metis_tac[vyperExprNoControlTheory.eval_target_place_no_control] >>
     qpat_assum `gas_admissible _ _ _` (mp_tac o REWRITE_RULE [gas_admissible_def]) >>
     disch_then (qspec_then `gs` mp_tac) >>
     simp[augassign_source_bind,bind_def,stmt_res_ok_def,no_control_exc_def] >>
     gvs[gas_admissible_def,target_place_res_ok_def,augassign_source_bind,
         bind_def,stmt_res_ok_def,no_control_exc_def]) >>
  drule_all augassign_full_code_stages >>
  disch_then (CONJUNCTS_THEN2 SUBST_ALL_TAC
    (qx_choose_then `r` (qx_choose_then `ca` (qx_choose_then `shadow_ca`
      (fn th =>
        case rev (CONJUNCTS th) of
          cases::slices => map_every assume_tac (rev slices) >> assume_tac cases
        | [] => NO_TAC))))) >>
  qpat_x_assum `imm_target_place_sim_full _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [imm_target_place_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`aty`,`sa`,`ca`,`shadow_sa`,`shadow_ca`,
                           `r`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> disch_tac >>
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full_mods _ _ _ _ (eval_target_place cx t) _ targetQ targetR` >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (mp_tac (Q.INST [`fn` |-> `func`,`ctx` |-> `ctx`,`cenv` |-> `cenv`,
                     `cx` |-> `cx`,`mods` |-> `mods`,`exps` |-> `exps`]
       bodyFullIfExpReachTheory.body_inv_no_phi_mods) >> simp[]) >>
  `gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     cenv.ce_modules cx st0 (eval_target_place cx t) (es,s0,G0,tn0)
     (\H res ee G tn v. targetQ H res ee G tn v /\
       (!fn i z. frag_reachable ctx func v fn i z ==> dalloca_fmp_headroom i z))
     targetR` by
    (irule gasOutcomeFullPostPathModsTheory.gas_outcome_full_mods_post_path >>
     qpat_assum `gas_outcome_full_mods _ _ _ _ _ _ targetQ targetR` (irule_at Any) >>
     simp[] >> rpt strip_tac >>
     drule_all bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom >>
     disch_then ACCEPT_TAC) >>
  qpat_x_assum `gas_outcome_full_mods _ _ _ _ _ _ targetQ targetR` kall_tac >>
  suspend "nested_compose"
QED

Resume augassign_nested_immutable_pre_full[nested_compose]:
  irule (Q.INST [`sa` |-> `sa`,`d` |-> `d`,`cenv` |-> `cenv`]
     augassign_linked_sep_outcome) >>
  qexistsl_tac [`cenv`,`d`,`sa`] >>
  simp[] >>
  qmatch_goalsub_abbrev_tac
    `gas_outcome_full_mods _ _ _ _ _ _ stmtQ stmtR` >>
  rewrite_tac[augassign_source_bind] >>
  irule augassign_immutable_target_bind_mods >>
  qexists_tac `\H res ee G tn u. targetQ H res ee G tn u /\
    ~u.vs_halted /\ ee.gas_obs = [] /\
    (!fn i z. frag_reachable ctx func u fn i z ==> dalloca_fmp_headroom i z)` >>
  reverse conj_tac
  >- (irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods _ _ _ _ _ _ _ targetR` (irule_at Any) >>
      conj_tac >- (simp[] >> rpt strip_tac >> first_assum (drule_then ACCEPT_TAC)) >>
      simp[Abbr `targetR`,Abbr `stmtR`] >>
      rpt gen_tac >> strip_tac >> Cases_on `res`
      >- fs[exprSimDefsTheory.expr_exit_def] >>
      simp[] >> drule_all augassign_expr_exit_to_stmt_exit >>
      disch_then (qspecl_then [`gt`,`RetQ`] strip_assume_tac) >> simp[] >> gvs[]) >>
  suspend "nested_target_endpoint"
QED

Resume augassign_nested_immutable_pre_full[nested_target_endpoint]:
  qx_genl_tac [`marks`,`res`,`st`,`Gtarget`,`tnt`,`v`] >> BETA_TAC >> strip_tac >>
  qabbrev_tac `H0 = storage_trace_horizon st.storage_trace` >>
  `valid_horizon cx st0 H0 st.storage_trace` by
    fs[Abbr `H0`,vyperStorageFootprintTheory.storage_trace_domain_def] >>
  `!fn i z. frag_reachable ctx func v fn i z ==> dalloca_fmp_headroom i z` by
    (qpat_assum `!H. valid_horizon _ _ H st.storage_trace ==> targetQ _ _ _ _ _ _ /\ _`
       (qspec_then `H0` (drule_then strip_assume_tac)) >>
     first_assum ACCEPT_TAC) >>
  qpat_assum `!H. valid_horizon _ _ H st.storage_trace ==> _`
    (qspec_then `H0` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  qpat_assum `Abbrev (targetQ = _)` (fn th =>
    CONV_TAC (LAND_CONV (REWRITE_CONV [REWRITE_RULE [markerTheory.Abbrev_def] th]))) >>
  BETA_TAC >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`place_src`,`root`,`path`]
      (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) >>
  `place_src = src /\ root = id` by fs[] >>
  qpat_x_assum `place_src = src` SUBST_ALL_TAC >>
  qpat_x_assum `root = id` SUBST_ALL_TAC >>
  disj1_tac >> qexists_tac `ImmutablePlace src id path` >> simp[] >>
  qabbrev_tac `p = ImmutablePlace src id path` >>
  qpat_assum `imm_target_post H0 _ _ _ _ _ _ _ _ _ src id path aty r v`
    (strip_assume_tac o REWRITE_RULE [imm_target_post_def]) >>
  qpat_x_assum `_ \/ ?loc cur rhs result s1 s2 s3 ss1 ss2 ss3. _`
    (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
      (qx_choosel_then [`loc`,`old`,`rhsop`,`dst`,`cb`,`cc`,`cd`,
        `shadow_cb`,`shadow_cc`,`shadow_cd`] STRIP_ASSUME_TAC))
  >- fs[] >>
  `loc = LocCode` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `loc = LocCode` SUBST_ALL_TAC >> gvs[] >>
  `sa.cs_next_var <= ca.cs_next_var` by fs[exprLoweringPropsTheory.ci_mono_def] >>
  `local_ptrs_reserved cenv ca` by metis_tac[exprLoweringPropsTheory.local_ptrs_reserved_next_var] >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at ca x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at ca x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `return_buf_frame d cenv ca v` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`s0`,`sa`] >> simp[]) >>
  `st with gas_obs := [] = st` by simp[vyperStateTheory.evaluation_state_component_equality] >>
  qabbrev_tac `reads = gas_explicit marks s0.vs_gas_readings` >>
  `eval_target_place cx t (es with gas_obs := reads) = (INL p,st)` by
    (qpat_assum `st with gas_obs := [] = st` (fn upd =>
       qpat_assum `!tail. eval_target_place cx t _ = _`
         (qspec_then `[]` (mp_tac o PURE_REWRITE_RULE [APPEND_NIL,upd]))) >>
     simp[Abbr `p`,Abbr `reads`]) >>
  `body_const_cells_agree mods cx env st` by
    (irule body_const_cells_agree_target >>
     qpat_assum `eval_target_place cx t (es with gas_obs := reads) = (INL p,st)`
       (irule_at Any) >> simp[]) >>
  `expr_sim_inv_mods mods cenv cx env st` by
    (qpat_assum `eval_target_place cx t (es with gas_obs := reads) = _`
       (mp_tac o MATCH_MP bind_split o REWRITE_RULE [eval_target_place_as_bind]) >>
     simp[] >> disch_then (qx_choosel_then [`pr`,`mid`] strip_assume_tac) >>
     Cases_on `pr` >> gvs[get_place_def,return_def,raise_def] >>
     irule targetLocalLiveTheory.eval_base_place_mods_inv >>
     qexistsl_tac [`INL (PlaceR p)`,`es with gas_obs := reads`,`t`] >> simp[]) >>
  `expr_body_pre_mods mods cenv cx env e st` by simp[] >>
  suspend "nested_load"
QED

Resume augassign_nested_immutable_pre_full[nested_load]:
  rename1 `evaluate_subscripts itv iv path = INL cur` >>
  rename1 `mem_path_offset itv path = SOME (k,ptv)` >>
  rename1 `FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off)` >>
  Cases_on `ALOOKUP st.immutables cx.txn.target`
  >- fs[finite_mapTheory.FLOOKUP_EMPTY] >>
  fs[] >>
  `dead_lo_ok H0 (DF H0) lo cenv cx` by
    (qpat_assum `!H. dead_lo_ok H _ _ _ _` (qspec_then `H0` ACCEPT_TAC)) >>
  drule_all_then strip_assume_tac augassign_immutable_path_load_resources_mods >>
  drule_then strip_assume_tac exprSimPropsTheory.mem_path_offset_sound >>
  `read_place cx p st = (INL cur,st) /\ place_type_value cx p st = (INL ptv,st)` by
    simp[Abbr `p`,read_place_def,place_type_value_def,get_immutables_def,
         get_address_immutables_def,bind_def,return_def,lift_sum_def,lift_option_type_def] >>
  `compile_imm_load_word T cenv.ce_imm_alloca (FST r) ca = (old,cb)` by
    fs[compile_ptr_load_def] >>
  `allocas_from lo v /\ lo <= v.vs_alloca_next` by fs[bodyPtrDefsTheory.ghost_inv_at_def] >>
  `op_taint tnt (FST r) = {}` by fs[target_ptr_ok_def,Abbr `p`] >>
  `copy_old_operand ca (FST r)` by simp[exprSimCopyTheory.copy_old_operand_def] >>
  `!region. cenv.ce_imm_alloca = SOME region ==>
     eval_operand region v = SOME 0w /\ copy_old_operand ca region /\
     op_taint tnt region = {} /\ op_prov Gtarget region = NONE` by suspend "nested_load_base" >>
  `w2n (n2w (off+k) : bytes32) + 32 <= lo /\
   mem_word_taint tnt.t_mem (w2n (n2w (off+k) : bytes32)) = {}` by
    (qpat_assum `w2n (n2w (off+k) : bytes32) = _` (fn th => PURE_REWRITE_TAC [th]) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `eval_operand (FST r) v = SOME (n2w (off+k))` by
    (once_rewrite_tac [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
  drule_all augassign_ctor_word_load_at >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`]
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
      (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
        (qx_choosel_then [`u`,`Gload`,`tnload`] strip_assume_tac)))))) >>
  `!H. valid_horizon cx st0 H st.storage_trace ==>
    stmt_state_rel H ctx func cenv cx st u /\ storage_well_formed_on cx st (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx st Gload tnload u /\
    target_ptr_ok cenv (PlaceR p) r Gload tnload u /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 Gload tnload /\
    return_buf_frame d cenv cb u /\ alloca_history func u /\
    u.vs_alloca_next = v.vs_alloca_next /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
    eval_operand (FST r) u = SOME (n2w (off+k))` by suspend "nested_load_frame" >>
  pop_assum (mk_asm "loadPost") >>
  `eval_operand old u = SOME (typed_val_to_w256 ptv cur)` by asm_rewrite_tac[] >>
  `op_prov Gload (FST r) = NONE` by
    (Cases_on `FST r` >> fs[ptrDisciplineTheory.op_prov_def] >> metis_tac[]) >>
  suspend "nested_rhs_compose"
QED

Resume augassign_nested_immutable_pre_full[nested_load_base]:
  `lo <> 0` by decide_tac >>
  `immutable_base_zero cenv v` by metis_tac[stmt_state_rel_immutable_base_zero] >>
  qpat_assum `ghost_inv_at (DF H0) lo d cenv cx st Gtarget tnt v`
    (strip_assume_tac o REWRITE_RULE [bodyPtrDefsTheory.ghost_inv_at_def]) >>
  qpat_assum `immutable_base_zero cenv v`
    (strip_assume_tac o REWRITE_RULE [loweringStateRelDefsTheory.immutable_base_zero_def]) >>
  qpat_assum `local_ptrs_reserved cenv ca`
    (strip_assume_tac o REWRITE_RULE [loweringStateRelDefsTheory.local_ptrs_reserved_def]) >>
  qpat_assum `!x. lo <> 0 /\ cenv.ce_imm_alloca = SOME (Var x) ==> _`
    (assume_tac o REWRITE_RULE [ptrDisciplineTheory.op_taint_def]) >>
  Cases >> simp[copy_old_operand_def,ptrDisciplineTheory.op_taint_def,
                ptrDisciplineTheory.op_prov_def] >> metis_tac[]
QED

Resume augassign_nested_immutable_pre_full[nested_load_frame]:
  qx_gen_tac `H` >> disch_tac >>
  `stmt_state_rel H ctx func cenv cx st v /\ storage_well_formed_on cx st (FST H) /\
     ghost_inv_at (DF H) lo d cenv cx st Gtarget tnt v` by
    (qpat_assum `Abbrev (targetQ = _)` (fn abbreviation =>
       qpat_assum `!K. valid_horizon _ _ K st.storage_trace ==> targetQ K _ _ _ _ _ /\ _`
         (qspec_then `H` (drule_then
           (strip_assume_tac o BETA_RULE o
            REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] abbreviation])))) >>
     fs[imm_target_post_def,Abbr `p`]) >>
  drule_all (Q.INST [`entry` |-> `sa`,`sa` |-> `ca`,`sb` |-> `cb`,
    `es` |-> `es`,`st` |-> `st`,`s0` |-> `s0`,`s` |-> `v`,
    `G` |-> `Gtarget`,`G1` |-> `Gload`,`tn` |-> `tnt`,`tn1` |-> `tnload`,
    `D` |-> `DF H`,`addr` |-> `n2w (off+k)`] augassign_load_endpoint_frame) >>
  simp[]
QED

Resume augassign_nested_immutable_pre_full[nested_rhs_compose]:
  drule_then assume_tac bodyFullBopOperandEntryTheory.expr_body_pre_mods_value_admissible >>
  `!fn inst q. frag_reachable ctx func u fn inst q ==> dalloca_fmp_headroom inst q` by
    (qpat_assum `!D. gas_origin_ptr_path _ (v,Gtarget,tnt) [] (OK u,Gload,tnload)`
       (qspec_then `DF H0` (fn path =>
       qpat_assum `!bb. MEM bb func.fn_blocks ==> phi_prefix_length _ = _` (fn no_phi =>
         qpat_assum `!fn i z. frag_reachable ctx func v fn i z ==> _`
           (ACCEPT_TAC o MATCH_MP bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom o
            CONJ path o CONJ no_phi))))) >>
  `!H. valid_horizon cx st0 H st.storage_trace ==>
    stmt_state_rel H ctx func cenv cx st u /\
    storage_well_formed_on cx st (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx st Gload tnload u` by
    (qx_gen_tac `H` >> disch_tac >>
     asm "loadPost" (qspec_then `H` mp_tac) >> simp[]) >>
  asm "loadPost" (qspec_then `H0` (drule_then strip_assume_tac)) >>
  `local_ptrs_reserved cenv cb` by metis_tac[exprLoweringPropsTheory.local_ptrs_reserved_next_var] >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at cb x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at cb x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!x. FST r = Var x ==> not_fresh_at cb x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  mp_tac (Q.INST
    [`target` |-> `t`, `es0` |-> `es with gas_obs := reads`,
     `sr` |-> `st`, `tr` |-> `st`, `sty` |-> `st`, `tty` |-> `st`,
     `es` |-> `st`, `ty` |-> `aty`, `op` |-> `rhsop`,
     `sa` |-> `cb`, `sb` |-> `cc`,
     `shadow_sa` |-> `shadow_cb`, `shadow_sb` |-> `shadow_cc`,
     `s0` |-> `u`, `G0` |-> `Gload`, `tn0` |-> `tnload`,
     `old` |-> `old`, `place` |-> `r`, `addr` |-> `n2w (off + k)`,
     `word` |-> `typed_val_to_w256 ptv cur`,
     `RetQ` |-> `RetQ`, `PG` |-> `PG`] augassign_rhs_saved_outcome) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then assume_tac >>
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full_mods _ _ _ _ (bind (eval_expr cx e) (read_result cx)) _ rhsQ rhsR` >>
  `!gs. read_place cx p (st with gas_obs := gs) = (INL cur,st with gas_obs := gs)` by
    (`read_result cx (PlaceR p) st = (INL cur,st)` by simp[read_result_def] >>
     drule exprSimMemorySourceTheory.read_result_gas_obs >> simp[read_result_def]) >>
  drule_then assume_tac exprSimIfExpWidenedAdapterTheory.place_type_value_gas_obs >>
  qabbrev_tac `goRhs = bind (bind (eval_expr cx e) (read_result cx)) (\rhs.
      bind (lift_sum (evaluate_binop
        (case type_to_int_bound aty of SOME n => n | NONE => Unsigned 0)
        ptv bop cur rhs)) (write_place cx p))` >>
  `gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cenv.ce_modules cx st0 goRhs (st,v,Gtarget,tnt) stmtQ stmtR` suffices_by
    (disch_tac >> irule gasOutcomeFullTheory.gas_outcome_full_mods_source_cong >>
     qexists_tac `goRhs` >> simp[bind_def,Abbr `goRhs`]) >>
  suspend "nested_rhs_prefix"
QED

Resume augassign_nested_immutable_pre_full[nested_rhs_prefix]:
  irule (Q.INST [`s1` |-> `u`,`G1` |-> `Gload`,`tn1` |-> `tnload`]
    augassign_zero_prefix_guarded_mods) >>
  conj_tac
  >- (simp[Abbr `goRhs`] >> irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
      simp[stmtSimAugAssignTheory.augassign_rhs_trace_frame, aug_place_store_trace_frame]) >>
  simp[] >> qexistsl_tac [`Gload`,`tnload`,`u`] >> conj_tac
  >- (qx_gen_tac `H` >> strip_tac >>
      qpat_assum `!D. gas_origin_ptr_path _ (v,Gtarget,tnt) [] (OK u,Gload,tnload)`
        (qspec_then `DF H` ACCEPT_TAC)) >>
  simp[Abbr `goRhs`] >> irule augassign_rhs_bind_full_mods >>
  qexists_tac `\H res ee G tn q. rhsQ H res ee G tn q /\ ~q.vs_halted /\ ee.gas_obs = []` >>
  reverse conj_tac
  >- (irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods _ _ _ _ _ _ rhsQ rhsR` (irule_at Any) >>
      simp[Abbr `rhsR`,Abbr `stmtR`] >> metis_tac[]) >>
  suspend "nested_rhs"
QED

Resume augassign_nested_immutable_pre_full[nested_rhs]:
  qx_genl_tac [`ms`,`res`,`ee`,`Gq`,`tnq`,`q`] >> BETA_TAC >> strip_tac >>
  qabbrev_tac `Hr = storage_trace_horizon ee.storage_trace` >>
  `valid_horizon cx st0 Hr ee.storage_trace` by
    fs[Abbr `Hr`,vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> _`
    (qspec_then `Hr` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  qpat_assum `Abbrev (rhsQ = _)` (fn th =>
    CONV_TAC (LAND_CONV (REWRITE_CONV [REWRITE_RULE [markerTheory.Abbrev_def] th]))) >>
  BETA_TAC >>
  disch_then (CONJUNCTS_THEN2
    (qx_choose_then `rhs` (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))
    STRIP_ASSUME_TAC) >>
  disj1_tac >> qexists_tac `rhs` >> simp[] >>
  qabbrev_tac `rhsReads = gas_explicit ms u.vs_gas_readings` >>
  `ee with gas_obs := [] = ee` by simp[vyperStateTheory.evaluation_state_component_equality] >>
  `bind (eval_expr cx e) (read_result cx) (st with gas_obs := rhsReads) = (INL rhs,ee)` by
    (pop_assum (fn upd =>
       qpat_assum `!tail. bind (eval_expr cx e) (read_result cx) _ = _`
         (qspec_then `[]` (ACCEPT_TAC o REWRITE_RULE [APPEND_NIL,upd])))) >>
  `expr_body_pre_mods mods cenv cx env e (st with gas_obs := rhsReads)` by simp[] >>
  `expr_sim_inv_mods mods cenv cx env ee` by
    (drule_all (REWRITE_RULE [ETA_AX] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >> simp[]) >>
  drule_all_then strip_assume_tac bodyFullWordNotSourceTheory.expr_body_pre_mods_word_value >>
  rename1 `evaluate_type (get_tenv cx) (expr_type e) = SOME tvR` >>
  drule_all_then strip_assume_tac (REWRITE_RULE [ETA_AX] augassign_joint_operand_ready) >>
  drule_all augassign_source_prefix_replay >>
  disch_then (mk_asm "sourceReplay") >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
       expr_post H ctx func cenv cx e st cb cc u ee rhs rhsop q /\
       ghost_inv_at (DF H) lo d cenv cx ee Gq tnq q /\
       ghost_kept_at lo cenv st cb Gload tnload u Gq tnq /\
       u.vs_alloca_next <= q.vs_alloca_next` by
    (qx_gen_tac `H` >> disch_tac >>
     qpat_assum `!K. valid_horizon _ _ K ee.storage_trace ==> rhsQ K _ _ _ _ _ /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     qpat_assum `Abbrev (rhsQ = _)` (fn th =>
       CONV_TAC (LAND_CONV (REWRITE_CONV [REWRITE_RULE [markerTheory.Abbrev_def] th]))) >>
     BETA_TAC >>
     disch_then (CONJUNCTS_THEN2
       (qx_choose_then `rhs'` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) >>
     `rhs' = rhs` by fs[] >>
     qpat_x_assum `rhs' = rhs` SUBST_ALL_TAC >> simp[]) >>
  suspend "nested_rhs_ready"
QED

Resume augassign_nested_immutable_pre_full[nested_rhs_ready]:
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
       stmt_state_rel H ctx func cenv cx ee q /\
       storage_well_formed_on cx ee (FST H) /\
       ghost_inv_at (DF H) lo d cenv cx ee Gq tnq q` by
    (qx_gen_tac `H` >> disch_tac >>
     qpat_assum `!K. valid_horizon _ _ K ee.storage_trace ==> expr_post K ctx func cenv cx e st cb cc u ee rhs rhsop q /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (CONJUNCTS_THEN2
       (STRIP_ASSUME_TAC o REWRITE_RULE [expr_post_def]) STRIP_ASSUME_TAC) >>
     simp[]) >>
  qpat_assum `expr_post _ ctx func cenv cx e st cb cc u ee rhs rhsop q`
    (STRIP_ASSUME_TAC o REWRITE_RULE [expr_post_def]) >>
  `type_bits aty MOD 8 = 0` by
    (drule (cj 3 aug_place_typing) >>
     metis_tac[assignable_type_well_formed,stmtSimAugAssignTheory.well_formed_type_bits]) >>
  `post_value_type cenv e = expr_type e` by
    (irule post_value_type_word >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `post_value_type cenv e = expr_type e` SUBST_ALL_TAC >>
  `eval_operand rhsop q = SOME (typed_val_to_w256 tvR rhs)` by
    (irule exprBopSimPropsTheory.expr_val_rel_typed >>
     qexistsl_tac [`cx`,`expr_type e`] >> simp[]) >>
  `op_prov Gq rhsop = NONE /\ op_taint tnq rhsop = {}` by
    fs[bodyPtrDefsTheory.ptr_val_ok_def] >>
  drule_all_then strip_assume_tac bodyFullWordNotSourceTheory.expr_body_pre_mods_lower_value_word_shape >>
  `!l. old <> Label l /\ rhsop <> Label l` by
    (qpat_assum `compile_imm_load_word T cenv.ce_imm_alloca _ _ = _`
       (mp_tac o MATCH_MP fragFuelExprHelpersTheory.compile_ptr_load_not_label o
        ONCE_REWRITE_RULE [GSYM (cj 5 compile_ptr_load_def)]) >> simp[]) >>
  `local_ptrs_reserved cenv cc` by metis_tac[exprLoweringPropsTheory.local_ptrs_reserved_next_var] >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at cc x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at cc x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!x. old = Var x ==> not_fresh_at cc x` by metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!x. FST r = Var x ==> not_fresh_at cc x` by metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `return_buf_frame d cenv cc q` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`u`,`cb`] >> simp[]) >>
  `(bop = Exp ==>
     (IS_SOME (NONE:int option) \/
        ?n. (if bop = Exp then expr_int_literal e else NONE) = SOME n /\ 0 <= n) /\
     (!n. (NONE:int option) = SOME n ==> cur = IntV n) /\
     (!n. (if bop = Exp then expr_int_literal e else NONE) = SOME n ==> rhs = IntV n))` by
    (disch_tac >> qpat_assum `bop = Exp ==> _` drule >> simp[]) >>
  reverse (Cases_on `evaluate_binop
    (case type_to_int_bound aty of SOME n => n | NONE => Unsigned 0)
    ptv bop cur rhs`)
  >- suspend "nested_operator_error" >>
  suspend "nested_operator_success"
QED

Resume augassign_nested_immutable_pre_full[nested_operator_error]:
  drule_all augassign_operator_source_runtime_error >>
  disch_then (qspec_then `ee` (qx_choose_then `msg` STRIP_ASSUME_TAC)) >>
  drule_all (Q.INST [`explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    augassign_operator_joint_error) >>
  disch_then (qspec_then `shadow_ctx` (mp_tac o
    SRULE [bodyPtrDefsTheory.stmt_exit_ptr_def])) >>
  disch_then (qspecl_then [`ee`,`PG`]
    (qx_choosel_then [`abortState`,`Gabort`,`tnabort`] (mk_asm "opAbort"))) >>
  irule (Q.INST [`ee` |-> `ee`,`res` |-> `INR (Error (RuntimeError msg))`,
                 `r` |-> `Abort Revert_abort abortState`,
                 `G'` |-> `Gabort`,`tn'` |-> `tnabort`]
    gasOutcomeFullComposeTheory.gas_outcome_full_mods_exit) >>
  simp[bind_def,lift_sum_def,raise_def,fragExecTheory.exit_result_def,Abbr `stmtR`] >>
  qexistsl_tac [`Gabort`,`abortState`,`ee`,`msg`,`tnabort`] >>
  simp[bodyPtrDefsTheory.stmt_exit_ptr_def] >>
  qx_gen_tac `H` >> disch_tac >>
  asm "opAbort" (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  strip_tac >> simp[haltExitProjTheory.halt_exit_not_halt]
QED

Resume augassign_nested_immutable_pre_full[nested_operator_success]:
  rename1 `evaluate_binop _ ptv bop cur rhs = INL value` >>
  `bop_result cx aty bop [aty;expr_type e] cur rhs ee = INL value` by
    (drule_all augassign_operator_source_representation >> simp[]) >>
  `value_has_type ptv value` by (drule_all augassign_operator_source_value_type >> simp[]) >>
  drule_all (Q.INST [`explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    augassign_operator_joint_success) >>
  disch_then (qspecl_then [`shadow_ctx`,`PG`]
    (qx_choosel_then [`w`,`Gw`,`tnw`] (mk_asm "opSuccess"))) >>
  `!gs. eval_stmt cx (AugAssign aty t bop e)
       (es with gas_obs := (reads ++ rhsReads) ++ gs) =
       write_place cx p value (ee with gas_obs := gs)` by
    (asm "sourceReplay" (qspecl_then [`aty`,`bop`] (fn th =>
       simp[APPEND_ASSOC,th,bind_def,lift_sum_def,return_def]))) >>
  `gas_admissible (write_place cx p value) (stmt_res_ok lctx) ee` by
    (qpat_assum `!gs. eval_stmt cx _ _ = write_place cx _ _ _` mp_tac >>
     qpat_assum `gas_admissible (eval_stmt cx _) _ es` mp_tac >>
     qpat_assum `ee with gas_obs := [] = ee` mp_tac >>
     POP_ASSUM_LIST kall_tac >>
     metis_tac[stmtSimAugAssignPlaceMemoryTheory.aug_place_replay_admissible]) >>
  simp[lift_sum_def,vyperStateTheory.bind_return] >>
  irule (Q.INST [`s1` |-> `w`,`G1` |-> `Gw`,`tn1` |-> `tnw`]
    augassign_zero_prefix_guarded_mods) >>
  simp[vyperStorageTraceTheory.storage_trace_frame_write_place] >>
  Cases_on `write_place cx p value ee` >>
  rename1 `write_place cx p value ee = (wr,ff)` >>
  suspend "nested_store"
QED

Resume augassign_nested_immutable_pre_full[nested_store]:
  `stmt_res_ok lctx wr` by
    (qpat_assum `gas_admissible (write_place cx p value) _ ee`
       (mp_tac o REWRITE_RULE [gas_admissible_def]) >>
     disch_then (qspec_then `[]` mp_tac) >> simp[]) >>
  drule_then assume_tac contract_inv_cenv_modules >>
  `dead_lo_ok_mods H0 (DF H0) lo cenv cx` by
    fs[bodyFullShadowBodyInvTheory.dead_lo_ok_mods_def,bodyPtrDefsTheory.dead_lo_ok_def] >>
  drule_all (Q.INST [`es` |-> `st`,`rt` |-> `itv`,`v` |-> `iv`,`H` |-> `H0`]
    immutable_region_value_layout_mods) >> strip_tac >>
  drule_all_then strip_assume_tac immutable_region_mods_type >>
  `cenv.ce_module_var_type (src,id) = SOME root_ty /\
   evaluate_type (get_tenv cx) root_ty = SOME itv` by metis_tac[optionTheory.SOME_11] >>
  `~aug_assign_overlap cenv t e` by
    (qpat_assum `stmt_exprs_ok cenv (AugAssign aty t bop e)` mp_tac >>
     simp[NoAsms,stmt_exprs_ok_def,alloc_limits_stmt_def]) >>
  `~MEM (WriteAcc (StateRef (src,id))) (expr_accesses mods e)` by
    (irule augassign_linked_path_rhs_no_write >>
     rpt (CHANGED_TAC (first_assum (irule_at Any))) >> simp[]) >>
  `?currentImms. ALOOKUP ee.immutables cx.txn.target = SOME currentImms /\
       FLOOKUP (get_source_immutables src currentImms) id = SOME (itv,iv)` by
    suspend "nested_rhs_immutable" >>
  `write_place cx (ImmutablePlace src id path) value ee = (wr,ff)` by fs[Abbr `p`] >>
  drule_all immutable_augassign_path_write_source >>
  disch_then (CONJUNCTS_THEN2 SUBST_ALL_TAC (qx_choose_then `new` STRIP_ASSUME_TAC)) >>
  asm "opSuccess" (qspec_then `Hr` (drule_then strip_assume_tac)) >>
  suspend "nested_store_exec"
QED

Resume augassign_nested_immutable_pre_full[nested_rhs_immutable]:
  drule (REWRITE_RULE [ETA_AX] exprSimSourceTheory.eval_expr_read_INL) >>
  disch_then (qx_choosel_then [`raw`,`readState`] strip_assume_tac) >>
  qpat_assum `read_result cx raw readState = (INL rhs,ee)`
    (assume_tac o MATCH_MP vyperStateTheory.read_result_state) >>
  `FLOOKUP (case ALOOKUP ee.immutables cx.txn.target of
      NONE => FEMPTY | SOME observedImms => get_source_immutables src observedImms)
      id = SOME (itv,iv)` by
    (mp_tac (BETA_RULE (Q.SPECL [`cx`,`e`,`st with gas_obs := rhsReads`,
       `INL raw`,`readState`,`mods`,`src`,`id`]
       eval_expr_immutable_access_frame)) >>
     (impl_tac >- (simp[IgnAsm `cx.in_deploy`] >> rpt gen_tac >> strip_tac >>
       drule_all immutable_index_callable_closed_mods >> simp[])) >>
     simp[]) >>
  pop_assum mp_tac >> Cases_on `ALOOKUP ee.immutables cx.txn.target` >>
  simp[NoAsms,finite_mapTheory.FLOOKUP_EMPTY]
QED

Resume augassign_nested_immutable_pre_full[nested_store_exec]:
  `compile_imm_store_word cenv.ce_imm_alloca (FST r) dst cd = ((),sb)` by
    fs[compile_ptr_store_def] >>
  `w2n (n2w (off+k):bytes32) + 32 <= lo` by simp[] >>
  `!x. FST r = Var x ==> not_fresh_at cd x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono,exprLoweringPropsTheory.ci_mono_def] >>
  `!x. dst = Var x ==> not_fresh_at cd x` by
    (qpat_assum `compile_binop _ _ _ _ _ _ cc = (dst,cd)`
       (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [safe_operand_def] o
        MATCH_MP compile_binop_safe_operand)) >>
  `op_prov Gw (FST r) = NONE` by suspend "nested_store_provenance" >>
  `op_taint tnw (FST r) = {}` by fs[target_ptr_ok_def,Abbr `p`] >>
  qpat_assum `ghost_inv_at (DF Hr) lo d cenv cx ee Gw tnw w`
    (strip_assume_tac o REWRITE_RULE [bodyPtrDefsTheory.ghost_inv_at_def]) >>
  `!region. cenv.ce_imm_alloca = SOME region ==> eval_operand region w = SOME 0w /\
     op_taint tnw region = {} /\ op_prov Gw region = NONE` by
    suspend "nested_store_base" >>
  drule_all immutable_word_store_path_clean >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`]
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
      (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
        (qx_choosel_then [`Gf`,`tf`,`rawStore`] strip_assume_tac)))))) >>
  qabbrev_tac `endState = rawStore with vs_inst_idx := LENGTH sb.cs_current_insts` >>
  qexistsl_tac [`Gw`,`tnw`,`w`] >>
  conj_tac >- (asm "opSuccess" (ACCEPT_TAC o cj 1)) >>
  suspend "nested_store_result"
QED

Resume augassign_nested_immutable_pre_full[nested_store_provenance]:
  Cases_on `FST r` >> simp[ptrDisciplineTheory.op_prov_def] >>
  rename1 `FLOOKUP Gw addrVar = NONE` >>
  `not_fresh_at cb addrVar /\ not_fresh_at cc addrVar` by simp[] >>
  qpat_assum `ghost_kept_at lo cenv ee cc Gq tnq q Gw tnw`
    (drule_then (SUBST1_TAC o cj 1) o Q.SPEC `addrVar` o cj 1 o
     REWRITE_RULE [bodyPtrDefsTheory.ghost_kept_at_def]) >>
  qpat_assum `ghost_kept_at lo cenv st cb Gload tnload u Gq tnq`
    (drule_then (SUBST1_TAC o cj 1) o Q.SPEC `addrVar` o cj 1 o
     REWRITE_RULE [bodyPtrDefsTheory.ghost_kept_at_def]) >>
  qpat_assum `op_prov Gload (Var addrVar) = NONE` mp_tac >>
  simp[NoAsms,ptrDisciplineTheory.op_prov_def]
QED

Resume augassign_nested_immutable_pre_full[nested_store_base]:
  `lo <> 0` by decide_tac >>
  `immutable_base_zero cenv w` by metis_tac[stmt_state_rel_immutable_base_zero] >>
  qpat_assum `immutable_base_zero cenv w`
    (strip_assume_tac o REWRITE_RULE [loweringStateRelDefsTheory.immutable_base_zero_def]) >>
  qpat_assum `!x. lo <> 0 /\ cenv.ce_imm_alloca = SOME (Var x) ==> _`
    (assume_tac o REWRITE_RULE [ptrDisciplineTheory.op_taint_def]) >>
  Cases >> simp[ptrDisciplineTheory.op_taint_def,ptrDisciplineTheory.op_prov_def] >>
  metis_tac[]
QED

Resume augassign_nested_immutable_pre_full[nested_store_result]:
  `valid_horizon cx st0 H0 es.storage_trace` by
    (mp_tac (Q.INST [`st` |-> `es with gas_obs := reads`,
       `f` |-> `eval_target_place cx t`,`res` |-> `INL p`,
       `st'` |-> `st`,`H` |-> `H0`]
       (INST_TYPE [alpha |-> ``:place``] valid_horizon_frame)) >>
     simp[cj 8 vyperStorageTraceTheory.evaluate_storage_trace_frame]) >>
  `stmt_state_rel H0 ctx func cenv cx es s0` by
    (qpat_assum `!K. valid_horizon cx st0 K es.storage_trace ==> _`
       (qspec_then `H0` (drule_then (ACCEPT_TAC o CONJUNCT1)))) >>
  `MAP FDOM st.scopes = MAP FDOM es.scopes` by
    (qpat_assum `eval_target_place cx t (es with gas_obs := reads) = _`
       (mp_tac o SYM o MATCH_MP vyperEvalExprPreservesScopesDomTheory.eval_target_place_preserves_scopes_dom) >>
     simp[NoAsms]) >>
  `alloca_frame cenv es sa s0 cenv st v` by
    (irule (INST_TYPE [alpha |-> ``:256``] alloca_frame_of_mem_frame) >>
     rpt conj_tac
     >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`H0`,`ctx`,`cx`,`func`] >> simp[]) >>
  `u.vs_memory = v.vs_memory /\ u.vs_allocas = v.vs_allocas` by
    (conj_tac
     >- (qpat_assum `state_frame u = _` (mp_tac o AP_TERM ``venom_state_vs_memory``) >>
         simp[NoAsms,stateFrameTheory.state_frame_def]) >>
     qpat_assum `state_frame u = _` (mp_tac o AP_TERM ``venom_state_vs_allocas``) >>
     simp[NoAsms,stateFrameTheory.state_frame_def]) >>
  `alloca_frame cenv st ca v cenv st u` by
    (irule (INST_TYPE [alpha |-> ``:256``] alloca_frame_of_mem_frame) >> simp[] >>
     qexistsl_tac [`H0`,`ctx`,`cx`,`func`] >> simp[]) >>
  `sa.cs_next_var <= ca.cs_next_var /\ ca.cs_next_var <= cb.cs_next_var /\
   cc.cs_next_var <= cd.cs_next_var /\ cd.cs_next_var <= sb.cs_next_var /\
   sa.cs_next_id <= ca.cs_next_id /\ ca.cs_next_id <= cb.cs_next_id` by
    fs[exprLoweringPropsTheory.ci_mono_def] >>
  `alloca_frame cenv es sa s0 cenv st u` by
    (irule alloca_frame_trans >> qexistsl_tac [`cenv`,`st`,`v`,`ca`] >> simp[]) >>
  `MAP FDOM ee.scopes = MAP FDOM st.scopes` by
    (drule stmtSimDefsTheory.eval_read_preserves_scopes_dom >> simp[]) >>
  `(!x y. not_fresh_at sa x /\ lookup_var x s0 = SOME y ==>
      lookup_var x u = SOME y) /\
   (!aid block. FLOOKUP s0.vs_allocas aid = SOME block ==>
      FLOOKUP u.vs_allocas aid = SOME block) /\
   s0.vs_alloca_next <= u.vs_alloca_next` by
    (simp[] >> metis_tac[freshWritesTheory.not_fresh_at_mono,arithmeticTheory.LESS_EQ_TRANS]) >>
  `valid_horizon cx st0 Hr st.storage_trace` by
    (mp_tac (Q.INST [`st` |-> `st with gas_obs := rhsReads`,
       `f` |-> `bind (eval_expr cx e) (read_result cx)`,`res` |-> `INL rhs`,
       `st'` |-> `ee`,`H` |-> `Hr`]
       (INST_TYPE [alpha |-> ``:value``] valid_horizon_frame)) >>
     simp[stmtSimAugAssignTheory.augassign_rhs_trace_frame]) >>
  asm "loadPost" (qspec_then `Hr` (drule_then strip_assume_tac)) >>
  `sa.cs_next_id <= cb.cs_next_id /\ sa.cs_next_var <= cb.cs_next_var` by decide_tac >>
  suspend "nested_store_frame"
QED

Resume augassign_nested_immutable_pre_full[nested_store_frame]:
  drule_all_then strip_assume_tac
    (Q.INST [`sa0` |-> `sa`,`sc` |-> `cb`,`sd` |-> `cc`,`se` |-> `cd`,
            `w` |-> `w`,`H` |-> `Hr`] augassign_prefix_operator_frame) >>
  `endState.vs_memory = (mstore (off+k) (typed_val_to_w256 ptv value) w).vs_memory`
    by simp[Abbr `endState`] >>
  `(endState with <|vs_vars := w.vs_vars; vs_memory := w.vs_memory;
     vs_immutables := w.vs_immutables; vs_prev_bb := w.vs_prev_bb;
     vs_current_bb := w.vs_current_bb; vs_inst_idx := w.vs_inst_idx|>) = w` by
    (qpat_assum `rawStore with <|vs_vars := _; vs_memory := _; vs_immutables := _|> = w`
       mp_tac >>
     simp[Abbr `endState`,venomStateTheory.venom_state_component_equality]) >>
  `~endState.vs_halted /\ endState.vs_current_bb = sb.cs_current_bb /\
   endState.vs_inst_idx = LENGTH sb.cs_current_insts` by
    (qpat_assum `rawStore with <|vs_vars := _; vs_memory := _; vs_immutables := _|> = w`
       mp_tac >>
     simp[Abbr `endState`,venomStateTheory.venom_state_component_equality]) >>
  `!x. not_fresh_at cd x ==>
     lookup_var x endState = lookup_var x w /\ FLOOKUP Gf x = FLOOKUP Gw x /\
     op_taint tf (Var x) = op_taint tnw (Var x)` by
    (qpat_assum `!x. not_fresh_at cd x ==> lookup_var x rawStore = lookup_var x w`
       (mp_tac o REWRITE_RULE [venomStateTheory.lookup_var_def]) >>
     simp[Abbr `endState`,venomStateTheory.lookup_var_def]) >>
  `type_memory_size ptv = 32` by metis_tac[exprSimPropsTheory.word_tv_memory_size] >>
  `!m. mem_agree_outside tf.t_mem endState.vs_memory m ==>
       val_in_memory ptv value (off+k) m` by
    (mp_tac (Q.INST [`off` |-> `off+k`,`ty` |-> `aty`,`tv` |-> `ptv`,
      `v` |-> `value`,`tenv` |-> `get_tenv cx`,`s` |-> `w`,
      `dirty` |-> `tnw.t_mem`] assignTuplePtrStoreWordTheory.typed_word_store_robust_ptr) >>
     simp[]) >>
  `LENGTH w.vs_memory <= LENGTH endState.vs_memory` by
    simp[IgnAsm `w.vs_memory = q.vs_memory`,
         exprSimAbiEncodeMemoryLengthTheory.abi_encode_mstore_memory_length] >>
  `!a n. regions_disjoint a n (off+k) (type_memory_size ptv) ==>
      mem_bytes_at a n endState.vs_memory = mem_bytes_at a n w.vs_memory` by
    (simp[IgnAsm `w.vs_memory = q.vs_memory`,loweringStateRelDefsTheory.regions_disjoint_def] >>
     rpt strip_tac >> irule valueEncodingPropsTheory.mstore_mem_bytes_at_disjoint >> decide_tac) >>
  `!i. ~(off+k <= i /\ i < off+k+type_memory_size ptv) /\ i IN tf.t_mem ==>
       i IN tnw.t_mem` by simp[] >>
  `local_ptrs_reserved cenv cd /\
   (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at cd x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at cd x)` by
    metis_tac[exprLoweringPropsTheory.local_ptrs_reserved_next_var,freshWritesTheory.not_fresh_at_mono] >>
  `sa.cs_next_var <= cd.cs_next_var /\ sa.cs_next_id <= cd.cs_next_id` by
    (fs[exprLoweringPropsTheory.ci_mono_def] >> decide_tac) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
     stmt_state_rel H ctx func cenv cx ee w /\ storage_well_formed_on cx ee (FST H) /\
     ghost_inv_at (DF H) lo d cenv cx ee Gw tnw w /\ dead_lo_ok H (DF H) lo cenv cx /\
     gas_origin_ptr_path (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
       (w,Gw,tnw) [] (OK endState,Gf,tf)` by
    (qx_gen_tac `H` >> disch_tac >> asm "opSuccess" (qspec_then `H` (drule_then strip_assume_tac)) >>
     simp[Abbr `endState`]) >>
  suspend "nested_store_finish"
QED

Resume augassign_nested_immutable_pre_full[nested_store_finish]:
  `write_place cx (ImmutablePlace src id path) value ee = (INL (),ff)` by
    (qpat_assum `write_place cx p value ee = _` mp_tac >> simp[Abbr `p`]) >>
  qpat_assum `write_place cx (ImmutablePlace src id path) value ee = (INL (),ff)`
    (mp_then Any assume_tac bodyImmutableAugAssignExecTheory.immutable_write_place_gas_obs) >>
  `allocas_from lo s0` by
    (qpat_assum `!H. valid_horizon cx st0 H es.storage_trace ==> _ /\ _ /\
         ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0`
       (qspec_then `H0` (drule_then strip_assume_tac)) >>
     qpat_assum `ghost_inv_at (DF H0) lo d cenv cx es G0 tn0 s0`
       (strip_assume_tac o REWRITE_RULE [bodyPtrDefsTheory.ghost_inv_at_def]) >>
     first_assum ACCEPT_TAC) >>
  qpat_assum `Abbrev (p = _)`
    (fn th => pure_rewrite_tac [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
  irule_at (Pat `gas_outcome_full_mods _ _ _ _ _ _ _ _`)
    (Q.INST [`q` |-> `endState`,`Gf` |-> `Gf`,`tf` |-> `tf`,
       `su` |-> `cd`,`sa` |-> `sa`,`sb` |-> `sb`,`s0` |-> `s0`,`es` |-> `es`,
       `lctx` |-> `lctx`,`d` |-> `d`,`mods` |-> `mods`,`exps` |-> `exps`,
       `G0` |-> `G0`,`tn0` |-> `tn0`,`env` |-> `env`,`tops` |-> `tops`,
       `ity` |-> `root_ty`,`itv` |-> `itv`,`off` |-> `off`,`k` |-> `k`,
       `ptv` |-> `ptv`,`fin` |-> `ff`]
       bodyFullImmutablePathStoreTheory.immutable_path_write_outcome) >>
  qexistsl_tac [`tops`,`tn0`,`tf`,`sb`,`sa`,`s0`,`root_ty`,`ptv`,`off`,`mods`,
    `lctx`,`k`,`itv`,`ff`,`exps`,`es`,`env`,`endState`,`d`,`cd`,`stmtR`,`Gf`,`G0`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  `res = INL ()` by
    (qpat_assum `!tail. res = INL () /\ _` (qspec_then `[]` strip_assume_tac) >>
     first_assum ACCEPT_TAC) >>
  `ce' = cenv` by (first_assum irule >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `ce' = cenv` SUBST_ALL_TAC >>
  qpat_x_assum `res = INL ()` SUBST_ALL_TAC >>
  simp[Abbr `stmtQ`] >> strip_tac >> first_assum ACCEPT_TAC
QED

Finalise augassign_nested_immutable_pre_full[local]

(* Dispatch by the actual target root. Local, storage-word, and
   local/storage-attribute targets all use the ordinary place proof.
   That proof obtains layout and writeback metadata at the reached place;
   none of it comes from the support table. *)
Theorem augassign_frag_full_pre:
  !cx aty bop t e DF lo d PG tops ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
    (!s'' p t' s'3' cur t'' s'4' ptv t'3'.
       eval_target_place cx t s'' = (INL p,t') /\
       read_place cx p s'3' = (INL cur,t'') /\
       place_type_value cx p s'4' = (INL ptv,t'3') ==>
       body_expr_full_ok_mods mods exps cx e) /\
    body_base_target_full_ok_mods mods exps cx t /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (AugAssign aty t bop e) ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\
    ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (AugAssign aty t bop e) = SOME env' /\
    stmt_exprs_ok cenv (AugAssign aty t bop e) /\
    ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (AugAssign aty t bop e) /\
    (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
                (vyperSubscriptOverlap$accesses_stmt (AugAssign aty t bop e)) /\
           IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
           IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
    call_evaluation_safe cx (int_calls_stmt (AugAssign aty t bop e)) /\
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
    target_indices_pre_mods mods cenv cx env t /\
    (!ix s. MEM ix (target_indices t) /\ expr_sim_inv_mods mods cenv cx env s ==>
            expr_body_pre_mods mods cenv cx env ix s) /\
    (!s. expr_sim_inv_mods mods cenv cx env s ==>
         expr_body_pre_mods mods cenv cx env e s) ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (AugAssign aty t bop e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (AugAssign aty t bop e)))
      (eval_stmt cx (AugAssign aty t bop e)) es
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `immutable_root cx t`
  >- (Cases_on `?src id. t = TopLevelNameTarget (src,id)`
      >- (gvs[] >> suspend "bare_immutable") >>
      `~(?nsid. t = TopLevelNameTarget nsid)` by metis_tac[pairTheory.PAIR] >>
      `~(?id. t = NameTarget id)` by (strip_tac >> fs[immutable_root_def,target_root_def]) >>
      `~(?id fld. t = AttributeTarget (NameTarget id) fld)` by
        (strip_tac >> fs[immutable_root_def,target_root_def]) >>
      `cenv.ce_modules = mods` by drule_then ACCEPT_TAC contract_inv_cenv_modules >>
      `~supported_stmt_expr_exists (const_name_root_mods mods) (AugAssign aty t bop e)` by
        (drule stmt_exprs_ok_module_const_name_free >> simp[]) >>
      irule augassign_nested_immutable_pre_full >>
      qpat_assum `target_indices_pre_mods _ _ _ _ _` (irule_at Any) >>
      qpat_assum `type_stmt _ _ _ = _` (irule_at Any) >>
      qexistsl_tac [`tops`,`exps`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  suspend "ordinary"
QED

(* Shared composition for the ordinary target-place route. *)
Theorem augassign_ordinary_full[local]:
  !cx aty bop t e DF lo d PG tops ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
    (!s'' p t' s'3' cur t'' s'4' ptv t'3'.
       eval_target_place cx t s'' = (INL p,t') /\
       read_place cx p s'3' = (INL cur,t'') /\
       place_type_value cx p s'4' = (INL ptv,t'3') ==>
       body_expr_full_ok_mods mods exps cx e) /\
    body_base_target_full_ok_mods mods exps cx t /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (AugAssign aty t bop e) ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\
    ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (AugAssign aty t bop e) = SOME env' /\
    stmt_exprs_ok cenv (AugAssign aty t bop e) /\
    ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (AugAssign aty t bop e) /\
    call_evaluation_safe cx (int_calls_stmt (AugAssign aty t bop e)) /\
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
    target_pre_mods mods cenv cx env t es /\
    (!st. expr_sim_inv_mods mods cenv cx env st ==>
          expr_body_pre_mods mods cenv cx env e st) ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (AugAssign aty t bop e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (AugAssign aty t bop e)))
      (eval_stmt cx (AugAssign aty t bop e)) es
Proof
  rpt gen_tac >> strip_tac >>
  `target_place_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx env t es` by
    (irule body_target_place_sim_full >> qexistsl_tac [`exps`,`mods`,`tops`] >> simp[]) >>
  simp[stmt_frag_full_def] >> rpt gen_tac >> strip_tac >>
  ONCE_REWRITE_TAC [Q.INST [`tops` |-> `cx_tops cx`] augassign_full_outcome_bridge] >>
  irule augassign_sep_outcome >>
  qexistsl_tac [`cenv`,`d`,`sa`] >> simp[] >>
  drule (cj 1 aug_place_typing) >> strip_tac >>
  drule_all aug_place_typing_word_mods >> strip_tac >>
  `(!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x)` by
    fs[ret_pc_ok_def] >>
  `gas_admissible (eval_target_place cx t) target_place_res_ok es` by
    (simp[gas_admissible_def] >> rpt gen_tac >> strip_tac >> Cases_on `res` >>
     simp[target_place_res_ok_def] >>
     `no_control_exc y` by metis_tac[vyperExprNoControlTheory.eval_target_place_no_control] >>
     qpat_assum `gas_admissible _ _ _` (mp_tac o REWRITE_RULE [gas_admissible_def]) >>
     disch_then (qspec_then `gs` mp_tac) >>
     Cases_on `y` >> gvs[augassign_source_bind, bind_def, stmt_res_ok_def,
                               no_control_exc_def]) >>
  drule_all augassign_full_code_stages >>
  disch_then (CONJUNCTS_THEN2 SUBST_ALL_TAC
    (qx_choose_then `r` (qx_choose_then `ca` (qx_choose_then `shadow_ca`
      (fn th =>
        case rev (CONJUNCTS th) of
          cases::slices => map_every assume_tac (rev slices) >> assume_tac cases
        | [] => NO_TAC))))) >>
  qpat_x_assum `target_place_sim_full _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [target_place_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`aty`,`sa`,`ca`,`shadow_sa`,`shadow_ca`,
                           `r`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (strip_assume_tac o REWRITE_RULE
    [Q.INST [`tops` |-> `cx_tops cx`] augassign_full_outcome_bridge]) >>
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full _ _ _ _ (eval_target_place cx t) _ targetQ targetR` >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    metis_tac[bodyFullIfExpReachTheory.body_inv_no_phi_mods] >>
  `gas_outcome_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     (cx_tops cx) cx st0 (eval_target_place cx t) (es,s0,G0,tn0)
     (\H res ee G tn v. targetQ H res ee G tn v /\
       (!fn i z. frag_reachable ctx func v fn i z ==> dalloca_fmp_headroom i z))
     targetR` by
    (irule bodyFullIfExpReachTheory.gas_outcome_full_post_path >>
     qpat_assum `gas_outcome_full _ _ _ _ _ _ targetQ targetR` (irule_at Any) >>
     simp[] >> rpt strip_tac >>
     drule_all bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom >>
     disch_then ACCEPT_TAC) >>
  qpat_x_assum `gas_outcome_full _ _ _ _ _ _ targetQ targetR` kall_tac >>
  qmatch_goalsub_abbrev_tac
    `gas_outcome_full _ _ _ _ _ _ stmtQ stmtR` >>
  rewrite_tac[augassign_source_bind] >>
  irule augassign_target_bind_full >>
  qexists_tac `\H res ee G tn u. targetQ H res ee G tn u /\
    ~u.vs_halted /\ ee.gas_obs = [] /\
    (!fn i z. frag_reachable ctx func u fn i z ==> dalloca_fmp_headroom i z)` >>
  reverse conj_tac
  >- (irule gasOutcomeFullComposeTheory.gas_outcome_full_post_source >>
      qpat_assum `gas_outcome_full _ _ _ _ _ _ _ targetR` (irule_at Any) >>
      conj_tac >- (simp[] >> rpt strip_tac >> first_assum (drule_then ACCEPT_TAC)) >>
      simp[Abbr `targetR`, Abbr `stmtR`] >>
      rpt gen_tac >> strip_tac >> Cases_on `res`
      >- fs[exprSimDefsTheory.expr_exit_def] >>
      simp[] >> drule_all augassign_expr_exit_to_stmt_exit >>
      disch_then (qspecl_then [`gt`,`RetQ`] mp_tac) >>
      simp[] >> disch_then (ACCEPT_TAC o cj 3)) >>
  qx_genl_tac [`marks`,`res`,`st`,`Gtarget`,`tnt`,`v`] >> BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon st.storage_trace) st.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H st.storage_trace ==> targetQ _ _ _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon st.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  qpat_assum `Abbrev (targetQ = _)` (fn th =>
    CONV_TAC (LAND_CONV (REWRITE_CONV [REWRITE_RULE [markerTheory.Abbrev_def] th]))) >>
  BETA_TAC >>
  disch_then (CONJUNCTS_THEN2
    (qx_choose_then `p` (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))
    STRIP_ASSUME_TAC) >>
  disj1_tac >> qexists_tac `p` >> simp[] >>
  qpat_x_assum `_ \/ ?loc cur rhs result s1 s2 s3 ss1 ss2 ss3. _`
    (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
      (qx_choosel_then [`loc`,`old`,`rhsop`,`dst`,`cb`,`cc`,`cd`,
                         `shadow_cb`,`shadow_cc`,`shadow_cd`] STRIP_ASSUME_TAC))
  >- (Cases_on `p` >> fs[target_post_def, place_ptr_rel_def]) >>
  `sa.cs_next_var <= ca.cs_next_var` by fs[exprLoweringPropsTheory.ci_mono_def] >>
  `local_ptrs_reserved cenv ca` by metis_tac[exprLoweringPropsTheory.local_ptrs_reserved_next_var] >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at ca x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at ca x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `return_buf_frame d cenv ca v` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`s0`,`sa`] >> fs[target_post_def]) >>
  `eval_target_place cx t (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
     (INL p,st)` by
    (`st with gas_obs := [] = st` by simp[vyperStateTheory.evaluation_state_component_equality] >>
     pop_assum (fn upd =>
       qpat_assum `!tail. eval_target_place _ _ _ = _`
         (qspec_then `[]` (ACCEPT_TAC o REWRITE_RULE [APPEND_NIL,upd])))) >>
  qmatch_asmsub_abbrev_tac `eval_target_place cx t (es with gas_obs := reads) = (INL p,st)` >>
  `body_const_cells_agree mods cx env st` by
    (irule body_const_cells_agree_target >>
     qpat_assum `eval_target_place cx t (es with gas_obs := reads) = (INL p,st)`
       (irule_at Any) >> simp[body_const_cells_agree_def]) >>
  `expr_sim_inv_mods mods cenv cx env st` by
    (irule bodySimAugPlaceLoadTheory.aug_place_target_inv_mods >>
     qpat_assum `eval_target_place cx t (es with gas_obs := reads) = (INL p,st)`
       (irule_at Any) >> fs[target_pre_mods_def]) >>
  `expr_body_pre_mods mods cenv cx env e st` by
    (first_x_assum irule >> first_assum ACCEPT_TAC) >>
  `!H. valid_horizon cx st0 H st.storage_trace ==>
     target_post H ctx func cenv cx es sa ca s0 st (PlaceR p) (Type aty) r v /\
     target_ptr_ok cenv (PlaceR p) r Gtarget tnt v /\
     ghost_inv_at (DF H) lo d cenv cx st Gtarget tnt v /\
     ghost_kept_at lo cenv (es with gas_obs := reads) sa G0 tn0 s0 Gtarget tnt /\
     dead_lo_ok H (DF H) lo cenv cx /\
     return_buf_frame d cenv ca v /\ alloca_history func v /\
     (ctx_has_dalloca ctx ==> allocas_below_fmp v) /\
     ~v.vs_halted /\ v.vs_current_bb = ca.cs_current_bb /\
     v.vs_inst_idx = LENGTH ca.cs_current_insts` by
    (qx_gen_tac `H` >> disch_tac >>
     qpat_assum `!K. valid_horizon cx st0 K st.storage_trace ==>
                     targetQ K (INL p) st Gtarget tnt v /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     simp[Abbr `targetQ`] >> strip_tac >>
     simp[] >> fs[bodyPtrDefsTheory.ghost_kept_at_def] >>
     conj_tac >- (rpt strip_tac >> gvs[] >> metis_tac[]) >> metis_tac[]) >>
  `loc <> LocCode` by
    (`!tr. slot_loc tr <> LocCode` by (Cases >> simp[slot_loc_def]) >>
     qpat_assum `!H. valid_horizon _ _ _ _ ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon st.storage_trace` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (mp_tac o cj 3 o REWRITE_RULE [target_post_def] o CONJUNCT1) >>
     Cases_on `p` >> simp[place_ptr_rel_def] >>
     rpt strip_tac >> gvs[]) >>
  qpat_assum `loc <> LocCode` (fn th => RULE_ASSUM_TAC (SIMP_RULE bool_ss [th])) >>
  drule_all (REWRITE_RULE [tuple_place_target_post_gas_obs]
    (Q.INST [`explicit` |-> `gas_explicit_sites ctx shadow_ctx`,
             `es` |-> `es with gas_obs := reads`,
             `H0` |-> `storage_trace_horizon st.storage_trace`] augassign_load_joint_mods)) >>
  disch_then (qspecl_then [`shadow_ctx`,`PG`]
    (qx_choosel_then [`addr`,`cur`,`ptv`,`u`,`Gload`,`tnload`] (mk_asm "loadPost"))) >>
  asm "loadPost" (qspec_then `storage_trace_horizon st.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  drule_then assume_tac linked_forced_expr_admissible >>
  `!fn inst q. frag_reachable ctx func u fn inst q ==> dalloca_fmp_headroom inst q` by
    (rpt gen_tac >> disch_tac >>
     irule bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom >>
     qpat_assum `gas_origin_ptr_path _ (v,Gtarget,tnt) [] (OK u,Gload,tnload)` (irule_at Any) >>
     qpat_assum `frag_reachable ctx func u _ _ _` (irule_at Any) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!H. valid_horizon cx st0 H st.storage_trace ==>
    stmt_state_rel H ctx func cenv cx st u /\
    storage_well_formed_on cx st (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx st Gload tnload u` by
    (qx_gen_tac `H` >> disch_tac >>
     asm "loadPost" (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     simp[] >>
     qpat_assum `!K. valid_horizon cx st0 K st.storage_trace ==> target_post K ctx func cenv cx es sa ca s0 st (PlaceR p) (Type aty) r v /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (ACCEPT_TAC o cj 2 o REWRITE_RULE [target_post_def] o CONJUNCT1)) >>
  mp_tac (Q.INST
    [`target` |-> `t`, `es0` |-> `es with gas_obs := reads`,
     `sr` |-> `st`, `tr` |-> `st`, `sty` |-> `st`, `tty` |-> `st`,
     `es` |-> `st`, `ty` |-> `aty`, `op` |-> `rhsop`,
     `sa` |-> `cb`, `sb` |-> `cc`,
     `shadow_sa` |-> `shadow_cb`, `shadow_sb` |-> `shadow_cc`,
     `s0` |-> `u`, `G0` |-> `Gload`, `tn0` |-> `tnload`,
     `old` |-> `old`, `place` |-> `r`, `word` |-> `typed_val_to_w256 ptv cur`,
     `RetQ` |-> `RetQ`, `PG` |-> `PG`] augassign_rhs_saved_outcome) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (assume_tac o REWRITE_RULE [Q.INST [`tops` |-> `cx_tops cx`] augassign_full_outcome_bridge]) >>
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full _ _ _ _ (bind (eval_expr cx e) (read_result cx)) _ rhsQ rhsR` >>
  `!gs. read_place cx p (st with gas_obs := gs) = (INL cur,st with gas_obs := gs)` by
    (`read_result cx (PlaceR p) st = (INL cur,st)` by simp[read_result_def] >>
     drule exprSimMemorySourceTheory.read_result_gas_obs >> simp[read_result_def]) >>
  drule_then assume_tac exprSimIfExpWidenedAdapterTheory.place_type_value_gas_obs >>
  qabbrev_tac `goRhs = bind (bind (eval_expr cx e) (read_result cx)) (\rhs.
      bind (lift_sum (evaluate_binop
        (case type_to_int_bound aty of SOME n => n | NONE => Unsigned 0)
        ptv bop cur rhs)) (write_place cx p))` >>
  reverse (qsuff_tac `gas_outcome_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (cx_tops cx) cx st0 goRhs (st,v,Gtarget,tnt) stmtQ stmtR`)
  >- (irule (Q.INST [`s1` |-> `u`,`G1` |-> `Gload`,`tn1` |-> `tnload`]
        gas_outcome_full_zero_prefix_guarded) >>
      simp[] >> conj_tac
      >- (simp[Abbr `goRhs`] >> irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
          simp[stmtSimAugAssignTheory.augassign_rhs_trace_frame, aug_place_store_trace_frame]) >>
      qexistsl_tac [`Gload`,`tnload`,`u`] >> conj_tac
      >- (qx_gen_tac `H` >> disch_tac >>
          asm "loadPost" (qspec_then `H` mp_tac) >> simp[]) >>
      simp[Abbr `goRhs`] >> irule augassign_rhs_bind_full >>
      qexists_tac `\H res ee G tn q. rhsQ H res ee G tn q /\ ~q.vs_halted /\ ee.gas_obs = []` >>
      reverse conj_tac
      >- (irule gasOutcomeFullComposeTheory.gas_outcome_full_post_source >>
          qpat_assum `gas_outcome_full _ _ _ _ _ _ rhsQ rhsR` (irule_at Any) >>
          simp[Abbr `rhsR`,Abbr `stmtR`] >> metis_tac[]) >>
      suspend "ordinary_rhs") >>
  disch_tac >>
  irule (Q.INST_TYPE [`:'a` |-> `:unit`]
    gasOutcomeFullStmtsTheory.gas_outcome_full_handler_transport) >>
  qexistsl_tac [`stmtQ`,`stmtR`,`st`,`goRhs`] >> simp[] >>
  `!gs. bind (read_place cx p) (\cur.
      bind (place_type_value cx p) (\ptv.
        bind (bind (eval_expr cx e) (read_result cx)) (\rhs.
          bind (lift_sum (evaluate_binop
            (case type_to_int_bound aty of SOME n => n | NONE => Unsigned 0)
            ptv bop cur rhs)) (write_place cx p)))) (st with gas_obs := gs) =
    goRhs (st with gas_obs := gs)` by simp[bind_def,Abbr `goRhs`] >>
  simp[gasStorageTheory.gas_bad_storage_at_def] >> conj_tac
  >- (qx_genl_tac [`ms`,`err`,`ee`,`leaf`,`fin`] >> disch_tac >>
      qexistsl_tac [`err`,`ee`] >>
      simp[Once ignore_bind_def,bind_assoc] >>
      irule gasExemptPurePrefixTheory.gas_exempt_cert_pure_prefix >>
      simp[vyperStateTheory.evaluation_state_component_equality] >>
      irule gasExemptPurePrefixTheory.gas_exempt_cert_pure_prefix >>
      simp[vyperStateTheory.evaluation_state_component_equality] >>
      `st with gas_obs := [] = st` by
        simp[vyperStateTheory.evaluation_state_component_equality] >>
      qpat_x_assum `gas_exempt_cert _ _ _ (ignore_bind goRhs _) _ _ _ _` mp_tac >>
      simp[Abbr `goRhs`,ignore_bind_def,bind_assoc]) >>
  qx_genl_tac [`ms`,`res`,`ee`,`result`,`G'`,`tn'`] >> strip_tac >>
  qexistsl_tac [`ms`,`res`,`ee`,`result`,`G'`,`tn'`] >> simp[]
QED

Resume augassign_ordinary_full[ordinary_rhs]:
  qx_genl_tac [`ms`,`res`,`ee`,`Gq`,`tnq`,`q`] >> BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> _`
    (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  qpat_assum `Abbrev (rhsQ = _)` (fn th =>
    CONV_TAC (LAND_CONV (REWRITE_CONV [REWRITE_RULE [markerTheory.Abbrev_def] th]))) >>
  BETA_TAC >>
  disch_then (CONJUNCTS_THEN2
    (qx_choose_then `rhs` (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))
    STRIP_ASSUME_TAC) >>
  disj1_tac >> qexists_tac `rhs` >> simp[] >>
  qabbrev_tac `rhsReads = gas_explicit ms u.vs_gas_readings` >>
  `ee with gas_obs := [] = ee` by simp[vyperStateTheory.evaluation_state_component_equality] >>
  `bind (eval_expr cx e) (read_result cx) (st with gas_obs := rhsReads) = (INL rhs,ee)` by
    (pop_assum (fn upd =>
       qpat_assum `!tail. bind (eval_expr cx e) (read_result cx) _ = _`
         (qspec_then `[]` (ACCEPT_TAC o REWRITE_RULE [APPEND_NIL,upd])))) >>
  drule_all (REWRITE_RULE [ETA_AX] expr_body_pre_mods_word_value) >>
  strip_tac >>
  rename1 `evaluate_type (get_tenv cx) (expr_type e) = SOME tvR` >>
  drule_all (REWRITE_RULE [ETA_AX] augassign_joint_operand_ready) >>
  strip_tac >>
  drule_all augassign_source_prefix_replay >>
  disch_then (mk_asm "sourceReplay") >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
       expr_post H ctx func cenv cx e st cb cc u ee rhs rhsop q /\
       ghost_inv_at (DF H) lo d cenv cx ee Gq tnq q /\
       ghost_kept_at lo cenv st cb Gload tnload u Gq tnq /\
       u.vs_alloca_next <= q.vs_alloca_next` by
    (qx_gen_tac `H` >> disch_tac >>
     qpat_assum `!K. valid_horizon _ _ K ee.storage_trace ==> rhsQ K _ _ _ _ _ /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     qpat_assum `Abbrev (rhsQ = _)` (fn th =>
       CONV_TAC (LAND_CONV (REWRITE_CONV [REWRITE_RULE [markerTheory.Abbrev_def] th]))) >>
     BETA_TAC >>
     disch_then (CONJUNCTS_THEN2
       (qx_choose_then `rhs'` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) >>
     `rhs' = rhs` by fs[] >>
     qpat_x_assum `rhs' = rhs` SUBST_ALL_TAC >> simp[]) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
       stmt_state_rel H ctx func cenv cx ee q /\
       storage_well_formed_on cx ee (FST H) /\
       ghost_inv_at (DF H) lo d cenv cx ee Gq tnq q` by
    (qx_gen_tac `H` >> disch_tac >>
     qpat_assum `!K. valid_horizon _ _ K ee.storage_trace ==> expr_post K ctx func cenv cx e st cb cc u ee rhs rhsop q /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (CONJUNCTS_THEN2
       (STRIP_ASSUME_TAC o REWRITE_RULE [expr_post_def]) STRIP_ASSUME_TAC) >>
     simp[]) >>
  qpat_assum `expr_post _ ctx func cenv cx e st cb cc u ee rhs rhsop q`
    (STRIP_ASSUME_TAC o REWRITE_RULE [expr_post_def]) >>
  `type_bits aty MOD 8 = 0` by
    (drule (cj 3 aug_place_typing) >>
     metis_tac[assignable_type_well_formed,stmtSimAugAssignTheory.well_formed_type_bits]) >>
  `post_value_type cenv e = expr_type e` by
    (irule post_value_type_word >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `post_value_type cenv e = expr_type e` SUBST_ALL_TAC >>
  `eval_operand rhsop q = SOME (typed_val_to_w256 tvR rhs)` by
    (irule exprBopSimPropsTheory.expr_val_rel_typed >>
     qexistsl_tac [`cx`,`expr_type e`] >> simp[]) >>
  `op_prov Gq rhsop = NONE /\ op_taint tnq rhsop = {}` by
    fs[bodyPtrDefsTheory.ptr_val_ok_def] >>
  drule_all expr_body_pre_mods_lower_value_word_shape >> strip_tac >>
  `?x. old = Var x` by metis_tac[compilerInstructionSuffixTheory.added_insts_emit_op] >>
  `!l. old <> Label l /\ rhsop <> Label l` by simp[] >>
  `cb.cs_next_var <= cc.cs_next_var` by fs[exprLoweringPropsTheory.ci_mono_def] >>
  `local_ptrs_reserved cenv cc` by metis_tac[exprLoweringPropsTheory.local_ptrs_reserved_next_var] >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at cc x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at cc x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!x. old = Var x ==> not_fresh_at cc x` by metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!x. FST r = Var x ==> not_fresh_at cc x` by metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `return_buf_frame d cenv cc q` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`u`,`cb`] >> fs[expr_post_def]) >>
  `(bop = Exp ==>
     (IS_SOME (NONE:int option) \/
        ?n. (if bop = Exp then expr_int_literal e else NONE) = SOME n /\ 0 <= n) /\
     (!n. (NONE:int option) = SOME n ==> cur = IntV n) /\
     (!n. (if bop = Exp then expr_int_literal e else NONE) = SOME n ==> rhs = IntV n))` by
    (disch_tac >> qpat_assum `bop = Exp ==> _` drule >> simp[]) >>
  reverse (Cases_on `evaluate_binop
    (case type_to_int_bound aty of SOME n => n | NONE => Unsigned 0)
    ptv bop cur rhs`)
  >- suspend "ordinary_operator_error" >>
  suspend "ordinary_operator_success"
QED

Resume augassign_ordinary_full[ordinary_operator_error]:
  drule_all augassign_operator_source_runtime_error >>
  disch_then (qspec_then `ee` (qx_choose_then `msg` STRIP_ASSUME_TAC)) >>
  drule_all (Q.INST [`explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    augassign_operator_joint_error) >>
  disch_then (qspec_then `shadow_ctx` (mp_tac o
    SRULE [bodyPtrDefsTheory.stmt_exit_ptr_def])) >>
  disch_then (qspecl_then [`ee`,`PG`]
    (qx_choosel_then [`abortState`,`Gabort`,`tnabort`] (mk_asm "opAbort"))) >>
  irule (Q.INST [`ee` |-> `ee`,`res` |-> `INR (Error (RuntimeError msg))`,
                 `r` |-> `Abort Revert_abort abortState`,
                 `G'` |-> `Gabort`,`tn'` |-> `tnabort`]
    gasOutcomeFullComposeTheory.gas_outcome_full_exit) >>
  simp[bind_def,lift_sum_def,raise_def,fragExecTheory.exit_result_def,Abbr `stmtR`] >>
  qexistsl_tac [`Gabort`,`abortState`,`ee`,`msg`,`tnabort`] >>
  simp[bodyPtrDefsTheory.stmt_exit_ptr_def] >>
  qx_gen_tac `H` >> disch_tac >>
  asm "opAbort" (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  strip_tac >> simp[haltExitProjTheory.halt_exit_not_halt]
QED

Resume augassign_ordinary_full[ordinary_operator_success]:
  rename1 `evaluate_binop _ ptv bop cur rhs = INL value` >>
  `bop_result cx aty bop [aty;expr_type e] cur rhs ee = INL value` by
    (drule_all augassign_operator_source_representation >> simp[]) >>
  `value_has_type ptv value` by (drule_all augassign_operator_source_value_type >> simp[]) >>
  drule_all (Q.INST [`explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    augassign_operator_joint_success) >>
  disch_then (qspecl_then [`shadow_ctx`,`PG`]
    (qx_choosel_then [`w`,`Gw`,`tnw`] (mk_asm "opSuccess"))) >>
  `!gs. eval_stmt cx (AugAssign aty t bop e)
       (es with gas_obs := (reads ++ rhsReads) ++ gs) =
       write_place cx p value (ee with gas_obs := gs)` by
    (asm "sourceReplay" (qspecl_then [`aty`,`bop`] (fn th =>
       simp[APPEND_ASSOC,th,bind_def,lift_sum_def,return_def]))) >>
  `gas_admissible (write_place cx p value) (stmt_res_ok lctx) ee` by
    (qpat_assum `!gs. eval_stmt cx _ _ = write_place cx _ _ _` mp_tac >>
     qpat_assum `gas_admissible (eval_stmt cx _) _ es` mp_tac >>
     qpat_assum `ee with gas_obs := [] = ee` mp_tac >>
     POP_ASSUM_LIST kall_tac >>
     metis_tac[stmtSimAugAssignPlaceMemoryTheory.aug_place_replay_admissible]) >>
  simp[lift_sum_def,vyperStateTheory.bind_return] >>
  irule (Q.INST [`s1` |-> `w`,`G1` |-> `Gw`,`tn1` |-> `tnw`]
    gas_outcome_full_zero_prefix_guarded) >>
  simp[vyperStorageTraceTheory.storage_trace_frame_write_place] >>
  Cases_on `write_place cx p value ee` >>
  rename1 `write_place cx p value ee = (wr,ff)` >>
  suspend "ordinary_stage_frame"
QED

Resume augassign_ordinary_full[ordinary_stage_frame]:
  asm "opSuccess" (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `u.vs_memory = v.vs_memory /\ u.vs_allocas = v.vs_allocas` by
    (conj_tac
     >- (qpat_assum `state_frame u = _` (mp_tac o AP_TERM ``venom_state_vs_memory``) >>
         simp[stateFrameTheory.state_frame_def] >> gvs[stateFrameTheory.state_frame_def]) >>
     qpat_assum `state_frame u = _` (mp_tac o AP_TERM ``venom_state_vs_allocas``) >>
     simp[stateFrameTheory.state_frame_def] >> gvs[stateFrameTheory.state_frame_def]) >>
  `!x z. not_fresh_at ca x /\ lookup_var x v = SOME z ==> lookup_var x u = SOME z` by
    (rpt strip_tac >> simp[]) >>
  `eval_target_place cx t (es with gas_obs := reads ++ rhsReads) =
      (INL p,st with gas_obs := rhsReads)` by
    (qpat_assum `!tail. eval_target_place cx t _ = _` (qspec_then `rhsReads` ACCEPT_TAC)) >>
  `!H. valid_horizon cx st0 H es.storage_trace ==>
       stmt_state_rel H ctx func cenv cx es s0` by
    (qx_gen_tac `H` >> disch_tac >>
     qpat_assum `!K. valid_horizon cx st0 K es.storage_trace ==> _` (qspec_then `H` mp_tac) >>
     simp[]) >>
  `!H. valid_horizon cx st0 H st.storage_trace ==>
       target_post H ctx func cenv cx es sa ca s0 st (PlaceR p) (Type aty) r v /\
       stmt_state_rel H ctx func cenv cx st u /\
       ghost_kept_at lo cenv es sa G0 tn0 s0 Gload tnload` by
    (qx_gen_tac `H` >> disch_tac >>
     asm "loadPost" (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     qpat_assum `!K. valid_horizon cx st0 K st.storage_trace ==>
       target_post K ctx func cenv cx es sa ca s0 st (PlaceR p) (Type aty) r v /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     `ghost_kept_at lo cenv es sa G0 tn0 s0 Gload tnload` by
       (simp[NoAsms,bodyPtrDefsTheory.ghost_kept_at_def] >>
        qpat_assum `ghost_kept_at lo cenv (es with gas_obs := reads) sa G0 tn0 s0 Gload tnload`
          (ACCEPT_TAC o SRULE [bodyPtrDefsTheory.ghost_kept_at_def])) >>
     simp[]) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
       expr_post H ctx func cenv cx e st cb cc u ee rhs rhsop q /\
       ghost_kept_at lo cenv st cb Gload tnload u Gq tnq /\
       ghost_kept_at lo cenv ee cc Gq tnq q Gw tnw /\
       stmt_state_rel H ctx func cenv cx ee w /\
       storage_well_formed_on cx ee (FST H) /\
       ghost_inv_at (DF H) lo d cenv cx ee Gw tnw w` by
    (qx_gen_tac `H` >> disch_tac >>
     asm "opSuccess" (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     qpat_assum `!K. valid_horizon cx st0 K ee.storage_trace ==>
       expr_post K ctx func cenv cx e st cb cc u ee rhs rhsop q /\ _`
       (qspec_then `H` mp_tac) >> simp[]) >>
  suspend "ordinary_join_frame"
QED

Resume augassign_ordinary_full[ordinary_join_frame]:
  `ca.cs_next_var <= cb.cs_next_var /\ cc.cs_next_var <= cd.cs_next_var /\
   sa.cs_next_id <= ca.cs_next_id /\ ca.cs_next_id <= cb.cs_next_id /\
   cb.cs_next_id <= cc.cs_next_id /\ cd.cs_next_var <= sb.cs_next_var`
    by fs[exprLoweringPropsTheory.ci_mono_def] >>
  qpat_assum `!H. valid_horizon cx st0 H st.storage_trace ==>
    target_post H ctx func cenv cx es sa ca s0 st (PlaceR p) (Type aty) r v /\
    stmt_state_rel H ctx func cenv cx st u /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 Gload tnload`
    (assume_tac o PURE_REWRITE_RULE [bodyPtrDefsTheory.ghost_kept_at_def]) >>
  qpat_assum `!H. valid_horizon cx st0 H ee.storage_trace ==>
    expr_post H ctx func cenv cx e st cb cc u ee rhs rhsop q /\
    ghost_kept_at lo cenv st cb Gload tnload u Gq tnq /\
    ghost_kept_at lo cenv ee cc Gq tnq q Gw tnw /\ _`
    (assume_tac o PURE_REWRITE_RULE [bodyPtrDefsTheory.ghost_kept_at_def]) >>
  Q_TAC (C SUBGOAL_THEN (mk_asm "writeFrame"))
    `!H. valid_horizon cx st0 H ff.storage_trace ==>
       stmt_state_rel H ctx func cenv cx ee w /\
       storage_well_formed_on cx ee (FST H) /\
       ghost_inv_at (DF H) lo d cenv cx ee Gw tnw w /\
       return_buf_frame d cenv cd w /\ alloca_history func w /\
       (ctx_has_dalloca ctx ==> allocas_below_fmp w) /\
       s0.vs_alloca_next <= w.vs_alloca_next /\
       (!x z. not_fresh_at sa x /\ lookup_var x s0 = SOME z ==>
         lookup_var x w = SOME z) /\
       (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
         FLOOKUP w.vs_allocas aid = SOME b) /\
       (!x. not_fresh_at sa x ==> FLOOKUP Gw x = FLOOKUP G0 x /\
         op_taint tnw (Var x) = op_taint tn0 (Var x)) /\
       alloca_frame cenv es sa s0 cenv ee w /\
       (!aid off sz i.
         FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ aid < sa.cs_next_id /\
         (!n b sz'. local_region cenv es.scopes s0 n b sz' ==>
           off + sz <= b \/ b + sz' <= off) /\
         off <= i /\ i < off + sz /\ i IN tnw.t_mem ==> i IN tn0.t_mem)`
  >- (qx_gen_tac `H` >> disch_tac >>
      `(es with gas_obs := reads ++ rhsReads).scopes = es.scopes /\
       (es with gas_obs := reads ++ rhsReads).storage_trace = es.storage_trace /\
       (st with gas_obs := rhsReads).scopes = st.scopes /\
       (st with gas_obs := rhsReads).storage_trace = st.storage_trace` by simp[] >>
      irule (PURE_REWRITE_RULE [tuple_place_target_post_gas_obs,
         exprSimExtract32PostTheory.extract32_expr_post_start_gas_obs,
         exprLoweringPropsTheory.stmt_state_rel_start_gas_obs,
         alloca_frame_gas_obs, vyperStateTheory.evaluation_state_accfupds,
         combinTheory.K_THM, bodyPtrDefsTheory.ghost_kept_at_def]
      (Q.INST [`es0` |-> `es with gas_obs := reads ++ rhsReads`,
               `st` |-> `st with gas_obs := rhsReads`]
        augassign_store_horizon_frame)) >>
      qpat_assum `eval_target_place cx t (es with gas_obs := reads ++ rhsReads) = _`
        (irule_at Any) >>
      qpat_assum `bind (eval_expr cx e) (read_result cx) (st with gas_obs := rhsReads) = _`
        (irule_at Any) >>
      qpat_assum `write_place cx p value ee = _` (irule_at Any) >>
      qexistsl_tac [`Type aty`,`u`,`tnload`,`tnq`,`v`,`st0`,`cc`,`cb`,
                    `ca`,`r`,`q`,`PlaceR p`,`rhsop`,`Gload`,`Gq`] >>
      simp[] >>
      conj_tac
      >- (qx_gen_tac `Hnext` >> disch_tac >>
          qpat_assum `!H. valid_horizon cx st0 H ee.storage_trace ==>
            expr_post H ctx func cenv cx e st cb cc u ee rhs rhsop q /\
            (( !x. not_fresh_at cb x ==> _) /\ _) /\ _`
            (qspec_then `Hnext` mp_tac) >>
          (impl_tac >- first_assum ACCEPT_TAC) >>
          disch_then (fn th => qpat_assum `u.vs_allocas = v.vs_allocas`
            (fn eq => STRIP_ASSUME_TAC (PURE_REWRITE_RULE [eq] th))) >>
          rpt conj_tac >> first_assum ACCEPT_TAC) >>
      qx_gen_tac `Hnext` >> disch_tac >>
      qpat_assum `!H. valid_horizon cx st0 H st.storage_trace ==>
        target_post H ctx func cenv cx es sa ca s0 st (PlaceR p) (Type aty) r v /\
        stmt_state_rel H ctx func cenv cx st u /\
        (( !x. not_fresh_at sa x ==> _) /\ _)`
        (qspec_then `Hnext` mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`Gw`,`tnw`,`w`] >>
  conj_tac >- (asm "opSuccess" (ACCEPT_TAC o cj 1)) >>
  Cases_on `p`
  >- suspend "ordinary_storage_write"
  >- suspend "ordinary_memory_write" >>
  fs[target_post_def, place_ptr_rel_def]
QED

Resume augassign_ordinary_full[ordinary_storage_write]:
  rename1 `write_place cx (StoragePlace tr slot tv) value ee = (wr,ff)` >>
  `addr = slot /\ loc = slot_loc tr /\ evaluate_type (get_tenv cx) aty = SOME tv` by
    (qpat_assum `target_post _ _ _ _ _ _ _ _ _ _ (PlaceR (StoragePlace tr slot tv)) _ _ _`
       (mp_tac o cj 3 o REWRITE_RULE [target_post_def]) >>
     simp[place_ptr_rel_def]) >>
  `ptv = tv` by fs[] >>
  qpat_x_assum `ptv = tv` SUBST_ALL_TAC >>
  asm "opSuccess" (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `op_taint tnw (FST r) = {}` by fs[target_ptr_ok_def] >>
  `emit_void (if tr then TSTORE else SSTORE) [FST r;dst] cd = ((),sb)` by
    (qpat_assum `loc = slot_loc tr` (fn eq =>
       qpat_assum `emit_void _ [FST r;dst] cd = ((),sb)`
         (mp_tac o PURE_REWRITE_RULE [eq])) >>
     Cases_on `tr` >> simp[slot_loc_def,NoAsms]) >>
  qpat_assum `eval_target_place cx t (es with gas_obs := reads ++ rhsReads) = _`
    (qx_choosel_then [`root`,`rtv`,`path`,`delta`] STRIP_ASSUME_TAC o
     MATCH_MP vyperFiniteStoragePreservationTheory.eval_target_place_observed_region) >>
  `MEM (StorageRoot tr root rtv) ee.storage_trace` by
    (irule (cj 1 augassign_storage_current_root) >>
     qpat_assum `eval_target_place cx t (es with gas_obs := reads ++ rhsReads) = _`
       (irule_at Any) >>
     qpat_assum `bind (eval_expr cx e) (read_result cx) (st with gas_obs := rhsReads) = _`
       (irule_at Any) >>
     qpat_assum `storage_subregion rtv path delta tv` (irule_at Any) >> simp[]) >>
  simp[Abbr `stmtR`] >>
  irule gasOutcomeFullTheory.gas_outcome_full_post_mono >>
  irule_at Any augassign_storage_writeback_full >>
  simp[] >>
  qexistsl_tac [`aty`,`rtv`,`tn0`,`sb`,`sa`,`cd`,`s0`,`wr`,`path`,`dst`,`root`,
                `lctx`,`es`,`ff`,`FST r`,`delta`,`d`,`cenv`,`cenv`,`RetQ`,`G0`] >>
  `write_place cx (StoragePlace tr (n2w root + n2w delta) tv) value ee = (wr,ff)` by
    (qpat_assum `slot = n2w root + n2w delta` (SUBST1_TAC o SYM) >>
     first_assum ACCEPT_TAC) >>
  simp[] >>
  conj_tac
  >- (qx_gen_tac `H` >> disch_tac >>
      asm "writeFrame" (qspec_then `H` mp_tac) >> simp[] >>
      disch_then (ACCEPT_TAC o cj 8)) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> simp[Abbr `stmtQ`] >>
      strip_tac >> qexists_tac `cenv` >> simp[] >>
      first_assum ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >> disch_tac >>
  qpat_assum `ctx_has_dalloca ctx ==> !u. _` mp_tac >> simp[]
QED

Resume augassign_ordinary_full[ordinary_memory_write]:
  rename1 `write_place cx (MemoryPlace id path) value ee = (wr,ff)` >>
  `~aug_assign_overlap cenv t e` by fs[stmt_exprs_ok_def, alloc_limits_stmt_def] >>
  `target_root t = NameTarget id` by
    (qpat_assum `eval_target_place cx t (es with gas_obs := reads) = _`
       (mp_tac o MATCH_MP stmtSimForArrayFrameTheory.eval_target_place_memory_root) >>
     simp[place_access_root]) >>
  `expr_body_pre_mods mods cenv cx env e (st with gas_obs := rhsReads)` by
    (qpat_assum `!x. expr_sim_inv_mods mods cenv cx env x ==> _` irule >> simp[]) >>
  qpat_assum `!i ps. MemoryPlace id path = MemoryPlace i ps ==> _`
    (qspecl_then [`id`,`path`] (strip_assume_tac o REWRITE_RULE [boolTheory.REFL_CLAUSE, boolTheory.TRUTH])) >>
  drule_all (REWRITE_RULE [ETA_AX] augassign_memory_current_source_mods) >>
  strip_tac >>
  `stmt_res_ok lctx wr` by
    (qpat_assum `gas_admissible (write_place cx _ value) _ ee`
       (qspec_then `[]` mp_tac o REWRITE_RULE [gas_admissible_def]) >> simp[]) >>
  `store_lays_out ptv ptv value` by
    (irule stmtSimDeclStoreTheory.store_lays_out_typed >>
     simp[] >> qexistsl_tac [`aty`,`get_tenv cx`] >> simp[]) >>
  qpat_assum `target_post _ _ _ _ _ _ _ _ _ _ (PlaceR (MemoryPlace id path)) _ _ _`
    (qx_choose_then `a` STRIP_ASSUME_TAC o cj 3 o REWRITE_RULE [target_post_def]) >>
  `a = addr` by fs[] >>
  qpat_x_assum `a = addr` SUBST_ALL_TAC >>
  `loc = LocMemory` by
    (qpat_assum `FST (SND r) = SOME loc` (fn eq =>
       qpat_assum `place_ptr_rel cenv cx v _ _ _ _`
         (mp_tac o PURE_REWRITE_RULE [eq])) >>
     simp[place_ptr_rel_def] >> rpt strip_tac >> first_assum ACCEPT_TAC) >>
  `place_ptr_rel cenv cx v (PlaceR (MemoryPlace id path)) addr (SOME LocMemory) (Type aty)` by
    (qpat_assum `FST (SND r) = SOME loc` (fn eq =>
       qpat_assum `place_ptr_rel cenv cx v _ _ _ _`
         (mp_tac o PURE_REWRITE_RULE [eq])) >> simp[]) >>
  `!x z. not_fresh_at ca x /\ lookup_var x v = SOME z ==> lookup_var x w = SOME z` by
    (qx_genl_tac [`rootVar`,`rootWord`] >> strip_tac >>
     `not_fresh_at cb rootVar /\ not_fresh_at cc rootVar` by
       metis_tac[freshWritesTheory.not_fresh_at_mono] >>
     `lookup_var rootVar u = SOME rootWord` by
       (qpat_assum `!x z. not_fresh_at ca x /\ lookup_var x v = SOME z ==> _`
         (qspecl_then [`rootVar`,`rootWord`] mp_tac) >> simp[]) >>
     `lookup_var rootVar q = SOME rootWord` by
       (qpat_assum `!x z. not_fresh_at cb x /\ lookup_var x u = SOME z ==> lookup_var x q = SOME z`
         (qspecl_then [`rootVar`,`rootWord`] mp_tac) >> simp[]) >>
     qpat_assum `!x z. not_fresh_at cc x /\ lookup_var x q = SOME z ==> lookup_var x w = SOME z`
       (qspecl_then [`rootVar`,`rootWord`] mp_tac) >> simp[]) >>
  `place_ptr_rel cenv cx w (PlaceR (MemoryPlace id path)) addr (SOME LocMemory) (Type aty)` by
    (irule aug_place_memory_ptr_frame >>
     qpat_assum `place_ptr_rel cenv cx v _ _ _ _`
       (irule_at Any o SRULE []) >>
     qexists_tac `ca` >> simp[] >> first_assum ACCEPT_TAC) >>
  `emit_void MSTORE [FST r;dst] cd = ((),sb)` by
    (qpat_assum `loc = LocMemory` (fn eq =>
       qpat_assum `emit_void _ [FST r;dst] cd = ((),sb)`
         (mp_tac o PURE_REWRITE_RULE [eq])) >> simp[NoAsms]) >>
  `target_ptr_ok cenv (PlaceR (MemoryPlace id path))
     (FST r,FST (SND r),SND (SND r)) Gw tnw w` by simp[] >>
  asm "writeFrame" assume_tac >>
  drule_all (REWRITE_RULE [pairTheory.PAIR, boolTheory.REFL_CLAUSE, boolTheory.AND_CLAUSES]
    (Q.INST [`u` |-> `(mstore (w2n a) (typed_val_to_w256 etv v) s
                         with vs_inst_idx := LENGTH sb.cs_current_insts)`,
             `un` |-> `tn with t_mem := tn.t_mem DIFF {q | w2n a <= q /\ q < w2n a + 32}`]
      augassign_memory_writeback_mods)) >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`stmtR`,`PG`]
    (assume_tac o REWRITE_RULE [Q.INST [`tops` |-> `cx_tops cx`] augassign_full_outcome_bridge])) >>
  irule gasOutcomeFullTheory.gas_outcome_full_post_mono >>
  goal_assum (drule_at (Pat `gas_outcome_full _ _ _ _ _ _ _ _`)) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  simp[Abbr `stmtQ`] >>
  strip_tac >> first_assum ACCEPT_TAC
QED

Finalise augassign_ordinary_full[local]

Resume augassign_frag_full_pre[ordinary]:
  `target_pre_mods mods cenv cx env t es` by simp[target_pre_mods_def] >>
  irule augassign_ordinary_full >>
  qpat_assum `target_pre_mods _ _ _ _ _ _` (irule_at Any) >>
  qpat_assum `type_stmt _ _ _ = _` (irule_at Any) >>
  qexistsl_tac [`tops`,`exps`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume body_augassign_local_full[use_ordinary]:
  rpt gen_tac >> strip_tac >>
  `~immutable_root cx (NameTarget id)` by
    simp[immutable_root_def,target_root_def] >>
  drule_all_then strip_assume_tac augassign_ordinary_pre_mods >>
  irule augassign_ordinary_full >>
  qpat_assum `target_pre_mods _ _ _ _ _ _` (irule_at Any) >>
  qpat_assum `type_stmt _ _ _ = _` (irule_at Any) >>
  qexistsl_tac [`tops`,`exps`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise body_augassign_local_full

Resume body_augassign_toplevel_word_full[use_ordinary]:
  rpt gen_tac >> strip_tac >>
  `~immutable_root cx (TopLevelNameTarget nsid)` by
    fs[immutable_root_def,target_root_def] >>
  drule_all_then strip_assume_tac augassign_ordinary_pre_mods >>
  irule augassign_ordinary_full >>
  qpat_assum `target_pre_mods _ _ _ _ _ _` (irule_at Any) >>
  qpat_assum `type_stmt _ _ _ = _` (irule_at Any) >>
  qexistsl_tac [`tops`,`exps`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise body_augassign_toplevel_word_full

Resume body_augassign_attr_local_full[use_ordinary]:
  rpt gen_tac >> strip_tac >>
  `~immutable_root cx (AttributeTarget (NameTarget id) fld)` by
    simp[immutable_root_def,target_root_def] >>
  drule_all_then strip_assume_tac augassign_ordinary_pre_mods >>
  irule augassign_ordinary_full >>
  qpat_assum `target_pre_mods _ _ _ _ _ _` (irule_at Any) >>
  qpat_assum `type_stmt _ _ _ = _` (irule_at Any) >>
  qexistsl_tac [`tops`,`exps`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise body_augassign_attr_local_full

Resume body_augassign_attr_storage_full[use_ordinary]:
  rpt gen_tac >> strip_tac >>
  `~immutable_root cx (AttributeTarget (TopLevelNameTarget nsid) fld)` by
    fs[immutable_root_def,target_root_def] >>
  drule_all_then strip_assume_tac augassign_ordinary_pre_mods >>
  irule augassign_ordinary_full >>
  qpat_assum `target_pre_mods _ _ _ _ _ _` (irule_at Any) >>
  qpat_assum `type_stmt _ _ _ = _` (irule_at Any) >>
  qexistsl_tac [`tops`,`exps`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise body_augassign_attr_storage_full

Resume augassign_frag_full_pre[bare_immutable]:
  `(IS_SOME (FLOOKUP env.bare_global_assignable (src,id)) ==>
    IS_SOME (FLOOKUP cenv.ce_module_vars (src,id)))` by
    (qpat_assum `!key. MEM (WriteAcc (StateRef key)) _ /\ _ ==> _`
       (qspec_then `(src,id)` mp_tac) >>
     simp[vyperSubscriptOverlapTheory.accesses_stmt_def,
          vyperSubscriptOverlapTheory.accesses_expr_def]) >>
  drule_all_then strip_assume_tac augassign_linked_immutable_root >>
  drule_all_then strip_assume_tac augassign_linked_immutable_value >>
  `expr_body_pre_mods mods cenv cx env e es` by
    (first_assum irule >> first_assum ACCEPT_TAC) >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_all_then strip_assume_tac aug_place_typing_word_mods >>
  `call_evaluation_safe cx []` by
    (irule vyperTypeCallStackSoundnessTheory.call_evaluation_safe_mono >>
     goal_assum (drule_at (Pat `call_evaluation_safe _ _`)) >> simp[]) >>
  drule_all_then (mk_asm "immPrefix")
    bodyImmutableAugAssignExecTheory.immutable_augassign_prefix_obs >>
  rewrite_tac[stmt_frag_full_def] >> rpt gen_tac >> strip_tac >>
  irule gas_outcome_full_mods_initial_domain >>
  simp[cj 1 vyperStorageTraceTheory.evaluate_storage_trace_frame] >> strip_tac >>
  drule_all augassign_full_code_stages >>
  disch_then (CONJUNCTS_THEN2 SUBST_ALL_TAC
    (qx_choosel_then [`r`,`ca`,`shadow_ca`] (map_every assume_tac o CONJUNCTS))) >>
  qpat_x_assum `compile_get_target_ptr _ _ (TopLevelNameTarget _) sa = _` mp_tac >>
  simp[Once compile_get_target_ptr_def, comp_return_def] >> strip_tac >>
  qpat_x_assum `compile_get_target_ptr _ _ (gas_shadow_target _) shadow_sa = _` mp_tac >>
  once_rewrite_tac [cj 14 gasShadowTheory.gas_shadow_expr_def] >>
  simp[Once compile_get_target_ptr_def, comp_return_def] >> strip_tac >>
  qpat_x_assum `(Lit _, SOME LocCode, SOME (ValPT _)) = r` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `sa = ca` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `shadow_sa = shadow_ca` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `_ \/ ?loc cur rhs result s1 s2 s3 ss1 ss2 ss3. _` mp_tac >> simp[] >>
  disch_then (qx_choosel_then [`old`,`rhsop`,`dst`,`cb`,`cc`,`cd`,
     `shadow_cb`,`shadow_cc`,`shadow_cd`] STRIP_ASSUME_TAC) >>
  `(!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x)` by
    fs[ret_pc_ok_def] >>
  qabbrev_tac `H0 = storage_trace_horizon es.storage_trace` >>
  `valid_horizon cx st0 H0 es.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def, Abbr `H0`] >>
  qpat_assum `!H. valid_horizon cx st0 H es.storage_trace ==> _`
    (qspec_then `H0` (drule_then strip_assume_tac)) >>
  `dead_lo_ok H0 (DF H0) lo cenv cx` by simp[] >>
  `mem_path_offset tv [] = SOME (0,tv)` by simp[mem_path_offset_def] >>
  `evaluate_subscripts tv v [] = INL v` by simp[evaluate_subscripts_def] >>
  drule_all augassign_immutable_path_load_resources_mods >> simp[] >> strip_tac >>
  asm "immPrefix" (qspec_then `es.gas_obs` mp_tac) >> simp[] >> strip_tac >>
  `compile_imm_load_word T cenv.ce_imm_alloca (Lit (n2w off)) sa = (old,cb)` by
    fs[compile_ptr_load_def] >>
  `lo <> 0` by
    (qpat_assum `off + 32 <= lo` mp_tac >> Cases_on `lo` >> simp[]) >>
  `!region. cenv.ce_imm_alloca = SOME region ==> eval_operand region s0 = SOME 0w /\
    copy_old_operand sa region /\ op_taint tn0 region = {} /\ op_prov G0 region = NONE` by
    (`immutable_base_zero cenv s0` by drule_then ACCEPT_TAC stmt_state_rel_immutable_base_zero >>
     qpat_assum `ghost_inv_at (DF H0) lo d cenv cx es G0 tn0 s0`
       (strip_assume_tac o REWRITE_RULE [bodyPtrDefsTheory.ghost_inv_at_def]) >>
     qpat_assum `immutable_base_zero cenv s0`
       (strip_assume_tac o REWRITE_RULE [loweringStateRelDefsTheory.immutable_base_zero_def]) >>
     qpat_assum `local_ptrs_reserved cenv sa`
       (strip_assume_tac o REWRITE_RULE [loweringStateRelDefsTheory.local_ptrs_reserved_def]) >>
     qpat_assum `!x. lo <> 0 /\ cenv.ce_imm_alloca = SOME (Var x) ==> _`
       (assume_tac o REWRITE_RULE [ptrDisciplineTheory.op_taint_def]) >>
     Cases >> simp[copy_old_operand_def, ptrDisciplineTheory.op_taint_def,
                   ptrDisciplineTheory.op_prov_def] >> metis_tac[]) >>
  `allocas_from lo s0 /\ lo <= s0.vs_alloca_next` by fs[bodyPtrDefsTheory.ghost_inv_at_def] >>
  `mem_word_taint tn0.t_mem (w2n (n2w off:bytes32)) = {} /\ w2n (n2w off:bytes32) + 32 <= lo`
    by simp[] >>
  drule_all augassign_ctor_word_load >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`]
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
      (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
        (qx_choosel_then [`u`,`Gload`,`tnload`] strip_assume_tac)))))) >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 G0 tn0` by simp[wordArgsPtrTheory.ghost_kept_at_refl] >>
  `target_ptr_ok cenv (PlaceR (ImmutablePlace src id []))
    (Lit (n2w off),SOME LocMemory,SOME (ValPT aty)) G0 tn0 s0` by
    simp[target_ptr_ok_def, ptrDisciplineTheory.op_taint_def] >>
  suspend "bare_load_post"
QED

Resume augassign_frag_full_pre[bare_load_post]:
  `!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func cenv cx es u /\
     storage_well_formed_on cx es (FST H) /\
     ghost_inv_at (DF H) lo d cenv cx es Gload tnload u /\
     target_ptr_ok cenv (PlaceR (ImmutablePlace src id []))
       (Lit (n2w off),SOME LocMemory,SOME (ValPT aty)) Gload tnload u /\
     ghost_kept_at lo cenv es sa G0 tn0 s0 Gload tnload /\
     return_buf_frame d cenv cb u /\ alloca_history func u /\
     u.vs_alloca_next = s0.vs_alloca_next /\
     (ctx_has_dalloca ctx ==> allocas_below_fmp u)` by
    (qx_gen_tac `H` >> disch_tac >>
     qpat_assum `!K. valid_horizon cx st0 K es.storage_trace ==> _`
       (qspec_then `H` (drule_then strip_assume_tac)) >>
     drule_all augassign_bare_load_frame >> simp[]) >>
  pop_assum (mk_asm "loadPost") >>
  asm "loadPost" (qspec_then `H0` (drule_then strip_assume_tac)) >>
  `local_ptrs_reserved cenv cb` by metis_tac[exprLoweringPropsTheory.local_ptrs_reserved_next_var] >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at cb x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at cb x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `eval_operand old u = SOME (typed_val_to_w256 tv v)` by simp[] >>
  `eval_operand (Lit (n2w off)) u = SOME (n2w off)` by simp[venomStateTheory.eval_operand_def] >>
  drule_then assume_tac expr_body_pre_mods_gas_admissible >>
  `!bb. MEM bb func.fn_blocks ==> venomExecSemantics$phi_prefix_length bb.bb_instructions = 0` by
    (mp_tac (Q.INST [`fn` |-> `func`] bodyFullIfExpReachTheory.body_inv_no_phi_mods) >> simp[]) >>
  `gas_origin_ptr_path (DF H0,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     (s0,G0,tn0) [] (OK u,Gload,tnload)` by simp[] >>
  `!fn inst q. frag_reachable ctx func u fn inst q ==> dalloca_fmp_headroom inst q` by
    (drule bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom >>
     simp[] >> strip_tac >> rpt strip_tac >> first_x_assum irule >>
     conj_tac >- first_assum ACCEPT_TAC >> goal_assum (drule_at Any)) >>
  `!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func cenv cx es u /\ storage_well_formed_on cx es (FST H) /\
     ghost_inv_at (DF H) lo d cenv cx es Gload tnload u` by
    (gen_tac >> disch_tac >> asm "loadPost" (drule_then strip_assume_tac) >> simp[]) >>
  qpat_assum `lower_value compile_expr _ _ _ cb = _`
    (mp_then (Pat `lower_value compile_expr _ _ _ _ = _`) mp_tac augassign_rhs_saved_outcome) >>
  disch_then (fn th => qpat_assum `lower_value _ (gas_shadow_env _ _) _ _ shadow_cb = _`
    (mp_then (Pat `lower_value _ (gas_shadow_env _ _) _ _ _ = _`) mp_tac th)) >>
  disch_then (fn th => qpat_assum `target_ptr_ok _ _ _ Gload tnload u`
    (mp_then (Pat `target_ptr_ok _ _ _ _ _ _`) mp_tac th)) >>
  disch_then (fn th => drule_all (SIMP_RULE (srw_ss()) [] th)) >>
  disch_then (qspecl_then [`RetQ`,`PG`] assume_tac) >>
  suspend "bare_rhs_bind"
QED

Resume augassign_frag_full_pre[bare_rhs_bind]:
  `u.vs_memory = s0.vs_memory /\ u.vs_allocas = s0.vs_allocas` by
    fs[stateFrameTheory.state_frame_def] >>
  `!bw cap. d = SOME (bw,cap) ==> allocas_from (w2n bw + cap) u` by
    (rpt strip_tac >> fs[return_buf_sep_def,ptrDisciplineTheory.allocas_from_def] >>
     first_assum ACCEPT_TAC) >>
  drule_all gas_outcome_full_mods_return_buf_allocas_from >> strip_tac >>
  qpat_x_assum `cenv.ce_modules = mods` (SUBST_ALL_TAC o SYM) >>
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full_mods _ _ _ _ (bind (eval_expr cx e) (read_result cx)) _ rhsQ rhsR` >>
  qmatch_goalsub_abbrev_tac `gas_outcome_full_mods _ _ _ _ _ _ stmtQ stmtR` >>
  qabbrev_tac `p = ImmutablePlace src id []` >>
  qabbrev_tac `bound = case type_to_int_bound aty of SOME n => n | NONE => Unsigned 0` >>
  qabbrev_tac `goRhs = bind (bind (eval_expr cx e) (read_result cx)) (\rhs.
      bind (lift_sum (evaluate_binop bound tv bop v rhs)) (write_place cx p))` >>
  irule gasOutcomeFullTheory.gas_outcome_full_mods_source_cong >> qexists_tac `goRhs` >>
  conj_tac
  >- (asm "immPrefix" (STRIP_ASSUME_TAC o REWRITE_RULE [FORALL_AND_THM]) >>
      simp[augassign_source_bind,bind_def,Abbr `goRhs`,Abbr `bound`,Abbr `p`]) >>
  irule augassign_zero_prefix_guarded_mods >>
  simp[] >> conj_tac
  >- (simp[Abbr `goRhs`] >> irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
      simp[stmtSimAugAssignTheory.augassign_rhs_trace_frame,aug_place_store_trace_frame]) >>
  qexistsl_tac [`Gload`,`u`,`tnload`] >> simp[Abbr `goRhs`] >>
  irule augassign_immutable_rhs_bind_mods >>
  qexists_tac `\H res ee G tn q. rhsQ H res ee G tn q /\ ~q.vs_halted /\ ee.gas_obs = []` >>
  reverse conj_tac
  >- (irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods _ _ _ _ _ _ rhsQ rhsR` (irule_at Any) >>
      simp[Abbr `rhsR`,Abbr `stmtR`] >> metis_tac[]) >>
  qx_genl_tac [`ms`,`res`,`ee`,`Gq`,`tnq`,`q`] >> BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_x_assum `Abbrev (rhsQ = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> _`
    (qspec_then `storage_trace_horizon ee.storage_trace`
      (drule_then (strip_assume_tac o SIMP_RULE bool_ss []))) >>
  rename1 `expr_post _ ctx func cenv cx e es cb cc u ee rhs rhsop q` >>
  qpat_x_assum `res = INL rhs` SUBST_ALL_TAC >>
  disj1_tac >> qexists_tac `rhs` >> simp[] >>
  qabbrev_tac `rhsReads = gas_explicit ms u.vs_gas_readings` >>
  `ee with gas_obs := [] = ee` by simp[vyperStateTheory.evaluation_state_component_equality] >>
  `bind (eval_expr cx e) (read_result cx) (es with gas_obs := rhsReads) = (INL rhs,ee)` by
    (pop_assum (fn upd =>
       qpat_assum `!tail. bind (eval_expr cx e) (read_result cx) _ = _`
         (qspec_then `[]` (ACCEPT_TAC o REWRITE_RULE [APPEND_NIL,upd])))) >>
  drule_all (REWRITE_RULE [ETA_AX] expr_body_pre_mods_word_value) >> strip_tac >>
  rename1 `evaluate_type (get_tenv cx) (expr_type e) = SOME tvR` >>
  drule_all (REWRITE_RULE [ETA_AX] augassign_joint_operand_ready) >> strip_tac >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
    expr_post H ctx func cenv cx e es cb cc u ee rhs rhsop q /\
    stmt_state_rel H ctx func cenv cx ee q /\ storage_well_formed_on cx ee (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx ee Gq tnq q` by
    (gen_tac >> disch_tac >>
     qpat_assum `!K. valid_horizon _ _ K ee.storage_trace ==> _`
       (qspec_then `H` (drule_then (strip_assume_tac o SIMP_RULE bool_ss []))) >>
     `rhs = v'` by fs[] >>
     qpat_x_assum `rhs = v'` SUBST_ALL_TAC >>
     qpat_assum `expr_post H ctx func cenv cx e es cb cc u ee _ rhsop q`
       (strip_assume_tac o REWRITE_RULE [expr_post_def]) >> simp[]) >>
  qpat_assum `expr_post _ ctx func cenv cx e es cb cc u ee rhs rhsop q`
    (strip_assume_tac o REWRITE_RULE [expr_post_def]) >>
  `type_bits aty MOD 8 = 0` by
    (drule (cj 3 aug_place_typing) >>
     metis_tac[assignable_type_well_formed,stmtSimAugAssignTheory.well_formed_type_bits]) >>
  `post_value_type cenv e = expr_type e` by
    (irule post_value_type_word >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `post_value_type cenv e = expr_type e` SUBST_ALL_TAC >>
  `eval_operand rhsop q = SOME (typed_val_to_w256 tvR rhs)` by
    (irule exprBopSimPropsTheory.expr_val_rel_typed >>
     qexistsl_tac [`cx`,`expr_type e`] >> simp[]) >>
  `op_prov Gq rhsop = NONE /\ op_taint tnq rhsop = {}` by
    (qpat_assum `ptr_val_ok _ _ _ rhsop Gq tnq q`
       (strip_assume_tac o REWRITE_RULE [bodyPtrDefsTheory.ptr_val_ok_def]) >> simp[]) >>
  drule_all expr_body_pre_mods_lower_value_word_shape >> strip_tac >>
  `!l. old <> Label l /\ rhsop <> Label l` by
    (qpat_assum `compile_ptr_load T _ LocCode _ sa = _`
       (mp_tac o MATCH_MP fragFuelExprHelpersTheory.compile_ptr_load_not_label) >> simp[]) >>
  `cb.cs_next_var <= cc.cs_next_var` by fs[exprLoweringPropsTheory.ci_mono_def] >>
  `local_ptrs_reserved cenv cc` by metis_tac[exprLoweringPropsTheory.local_ptrs_reserved_next_var] >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at cc x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at cc x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!x. old = Var x ==> not_fresh_at cc x` by metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `return_buf_frame d cenv cc q` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`u`,`cb`] >> fs[expr_post_def]) >>
  `(bop = Exp ==>
     (IS_SOME (NONE:int option) \/
        ?n. (if bop = Exp then expr_int_literal e else NONE) = SOME n /\ 0 <= n) /\
     (!n. (NONE:int option) = SOME n ==> v = IntV n) /\
     (!n. (if bop = Exp then expr_int_literal e else NONE) = SOME n ==> rhs = IntV n))` by
    (disch_tac >> qpat_assum `bop = Exp ==> _` drule >> simp[]) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
    stmt_state_rel H ctx func cenv cx ee q /\ storage_well_formed_on cx ee (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx ee Gq tnq q` by
    (gen_tac >> disch_tac >>
     qpat_assum `!K. valid_horizon _ _ K ee.storage_trace ==> expr_post K ctx func cenv cx e es cb cc u ee rhs rhsop q /\ _`
       (drule_then strip_assume_tac) >> simp[]) >>
  qunabbrev_tac `bound` >>
  reverse (Cases_on `evaluate_binop
    (case type_to_int_bound aty of SOME n => n | NONE => Unsigned 0)
    tv bop v rhs`)
  >- suspend "bare_operator_error" >>
  suspend "bare_operator_success"
QED

Resume augassign_frag_full_pre[bare_operator_error]:
  drule_all augassign_operator_source_runtime_error >>
  disch_then (qspec_then `ee` (qx_choose_then `msg` strip_assume_tac)) >>
  qpat_assum `compile_binop _ _ _ _ _ _ cc = _`
    (mp_then (Pat `compile_binop _ _ _ _ _ _ _ = _`) mp_tac
      (Q.INST [`explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
        augassign_operator_joint_error)) >>
  disch_then (fn th => qpat_assum `bop_result _ _ _ _ _ _ ee = INR _`
    (mp_then (Pat `bop_result _ _ _ _ _ _ _ = _`) mp_tac th)) >>
  disch_then (fn th => qpat_assum `eval_operand old q = _`
    (mp_then (Pat `eval_operand old _ = _`) mp_tac th)) >>
  disch_then (fn th => qpat_assum `eval_operand rhsop q = _`
    (mp_then (Pat `eval_operand rhsop _ = _`) mp_tac th)) >>
  disch_then (fn th => qpat_assum
    `!H. valid_horizon cx st0 H ee.storage_trace ==> stmt_state_rel _ _ _ _ _ _ _ /\ _`
    (mp_then Any mp_tac th)) >>
  disch_then (qspecl_then [`expr_type e`,`shadow_ctx`,`ee`,`PG`] mp_tac o
    SIMP_RULE (srw_ss()) [bodyPtrDefsTheory.stmt_exit_ptr_def]) >>
  (impl_tac >-
    (simp[] >> reverse conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `bop = Exp ==> _`
       (mp_tac o SIMP_RULE (srw_ss()) []) >> metis_tac[])) >>
  disch_then (qx_choosel_then [`abortState`,`Gabort`,`tnabort`] (mk_asm "opAbort")) >>
  irule (Q.INST [`ee` |-> `ee`,`res` |-> `INR (Error (RuntimeError msg))`,
                 `r` |-> `Abort Revert_abort abortState`,
                 `G'` |-> `Gabort`,`tn'` |-> `tnabort`]
    gasOutcomeFullComposeTheory.gas_outcome_full_mods_exit) >>
  simp[bind_def,lift_sum_def,raise_def,fragExecTheory.exit_result_def,Abbr `stmtR`] >>
  qexistsl_tac [`Gabort`,`abortState`,`ee`,`msg`,`tnabort`] >>
  simp[bodyPtrDefsTheory.stmt_exit_ptr_def] >>
  qx_gen_tac `H` >> disch_tac >>
  asm "opAbort" (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  strip_tac >> simp[haltExitProjTheory.halt_exit_not_halt]
QED

Resume augassign_frag_full_pre[bare_operator_success]:
  rename1 `evaluate_binop _ tv bop v rhs = INL value` >>
  `bop_result cx aty bop [aty;expr_type e] v rhs ee = INL value` by
    (drule_all augassign_operator_source_representation >> simp[]) >>
  `value_has_type tv value` by (drule_all augassign_operator_source_value_type >> simp[]) >>
  qpat_assum `compile_binop _ _ _ _ _ _ cc = _`
    (mp_then (Pat `compile_binop _ _ _ _ _ _ _ = _`) mp_tac
      (SIMP_RULE (srw_ss()) [pairTheory.FST] (Q.INST
        [`explicit` |-> `gas_explicit_sites ctx shadow_ctx`,
         `r` |-> `(Lit (n2w off),SOME LocMemory,SOME (ValPT aty))`]
         augassign_operator_joint_success))) >>
  disch_then (drule_all_then (qspecl_then [`shadow_ctx`,`PG`]
    (qx_choosel_then [`w`,`Gw`,`tnw`] (mk_asm "opSuccess")))) >>
  simp[lift_sum_def,vyperStateTheory.bind_return] >>
  irule augassign_zero_prefix_guarded_mods >>
  simp[vyperStorageTraceTheory.storage_trace_frame_write_place] >>
  qexistsl_tac [`Gw`,`w`,`tnw`] >>
  conj_tac >- (gen_tac >> disch_tac >> asm "opSuccess" (drule_then (ACCEPT_TAC o cj 1))) >>
  asm "opSuccess" (qspec_then `storage_trace_horizon ee.storage_trace`
    (drule_then strip_assume_tac)) >>
  `expr_sim_inv_mods cenv.ce_modules cenv cx env ee` by
    (`expr_body_pre_mods cenv.ce_modules cenv cx env e (es with gas_obs := rhsReads)` by
       simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
     qpat_assum `bind (eval_expr cx e) (read_result cx) (es with gas_obs := rhsReads) = _`
       (mp_then (Pat `vyperState$bind _ _ _ = _`) mp_tac
         (REWRITE_RULE [ETA_AX] bodySimStmtFactsTheory.expr_body_pre_eval_mods)) >> simp[]) >>
  qpat_assum `expr_sim_inv_mods _ _ _ _ ee`
    (mp_then Any mp_tac augassign_linked_immutable_value) >>
  disch_then (drule_then (qx_choosel_then [`currentTops`,`currentImms`,`currentTv`,`currentVal`]
    strip_assume_tac)) >>
  `currentTv = tv` by fs[] >> qpat_x_assum `currentTv = tv` SUBST_ALL_TAC >>
  qpat_x_assum `Abbrev (p = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `?ff. write_place cx (ImmutablePlace src id []) value ee = (INL (),ff)` by
    (qpat_assum `ALOOKUP ee.immutables _ = SOME currentImms`
       (mp_then Any mp_tac bodyImmutableAugAssignStoreTheory.immutable_augassign_write_source) >>
     disch_then (drule_then (qspec_then `value` mp_tac)) >> metis_tac[]) >>
  rename1 `write_place cx (ImmutablePlace src id []) value ee = (INL (),ff)` >>
  `compile_imm_store_word cenv.ce_imm_alloca (Lit (n2w off)) dst cd = ((),sb)` by
    fs[compile_ptr_store_def] >>
  `!x. dst = Var x ==> not_fresh_at cd x` by
    (qpat_assum `compile_binop _ _ _ _ _ _ cc = (dst,cd)`
      (ACCEPT_TAC o cj 1 o REWRITE_RULE [safe_operand_def] o
       MATCH_MP compile_binop_safe_operand)) >>
  suspend "bare_store_frame"
QED

Resume augassign_frag_full_pre[bare_store_frame]:
  `MAP FDOM ee.scopes = MAP FDOM es.scopes` by
    (qpat_assum `bind (eval_expr cx e) (read_result cx) (es with gas_obs := rhsReads) = _`
       (mp_tac o MATCH_MP stmtSimDefsTheory.eval_read_preserves_scopes_dom) >> simp[]) >>
  `sa.cs_next_var <= cb.cs_next_var /\ cc.cs_next_var <= cd.cs_next_var /\
   cd.cs_next_var <= sb.cs_next_var /\ sa.cs_next_id <= cb.cs_next_id /\
   cb.cs_next_id <= cc.cs_next_id` by fs[exprLoweringPropsTheory.ci_mono_def] >>
  `sa.cs_next_var <= cc.cs_next_var /\ sa.cs_next_var <= cd.cs_next_var /\
   sa.cs_next_id <= cc.cs_next_id` by decide_tac >>
  `wb_frame cenv es es sa s0 u` by
    (irule augassign_readonly_wb_frame >> simp[]) >>
  `wb_frame cenv es ee cb u q` by
    (pure_rewrite_tac[wb_frame_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `wb_frame cenv ee ee cc q w` by
    (irule augassign_readonly_wb_frame >> simp[]) >>
  `wb_frame cenv es ee sa s0 q /\ ghost_kept_at lo cenv es sa G0 tn0 s0 Gq tnq` by
    (match_mp_tac (GEN_ALL augassign_join_wb_ghost) >>
     qpat_assum `stmt_state_rel H0 ctx func cenv cx es s0` (irule_at Any) >>
     qpat_assum `ghost_kept_at _ _ _ sa _ _ _ Gload _` (irule_at Any) >>
     qpat_assum `ghost_kept_at _ _ _ cb Gload _ _ _ _` (irule_at Any) >> simp[]) >>
  `wb_frame cenv es ee sa s0 w /\ ghost_kept_at lo cenv es sa G0 tn0 s0 Gw tnw` by
    (match_mp_tac (GEN_ALL augassign_join_wb_ghost) >>
     qpat_assum `stmt_state_rel H0 ctx func cenv cx es s0` (irule_at Any) >>
     qpat_assum `ghost_kept_at _ _ _ sa _ _ _ Gq _` (irule_at Any) >>
     qpat_assum `ghost_kept_at _ _ _ cc Gq _ _ _ _` (irule_at Any) >> simp[]) >>
  `alloca_frame cenv es sa s0 cenv ee w` by
    (irule (INST_TYPE [alpha |-> ``:256``] stmtSimDefsTheory.alloca_frame_of_mem_frame) >>
     qpat_assum `wb_frame cenv es ee sa s0 w`
       (strip_assume_tac o REWRITE_RULE [wb_frame_def]) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`H0`,`ctx`,`cx`,`func`] >> first_assum ACCEPT_TAC) >>
  `!bw capacity. d = SOME (bw,capacity) ==> allocas_from (w2n bw + capacity) w` by
    (pure_rewrite_tac[ptrDisciplineTheory.allocas_from_def] >>
     qpat_assum `w.vs_allocas = q.vs_allocas` (pure_rewrite_tac o single) >>
     pure_rewrite_tac[GSYM ptrDisciplineTheory.allocas_from_def] >> first_assum ACCEPT_TAC) >>
  `return_buf_sep d cenv ee w` by
    (match_mp_tac (GEN_ALL (INST_TYPE [alpha |-> ``:256``] return_buf_sep_locals_kept)) >>
     qpat_assum `return_buf_sep d cenv es s0` (irule_at Any) >>
     qpat_assum `wb_frame cenv es ee sa s0 w`
       (strip_assume_tac o REWRITE_RULE [wb_frame_def]) >>
     qexistsl_tac [`sa`,`func`,`cx`,`ctx`,`H0`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  suspend "bare_store_join"
QED

Resume augassign_frag_full_pre[bare_store_join]:
  `local_ptrs_reserved cenv cd` by
    (irule exprLoweringPropsTheory.local_ptrs_reserved_next_var >> qexists_tac `cc` >> simp[]) >>
  `!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at cd x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `cc` >> simp[]) >>
  `!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at cd x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `cc` >> simp[]) >>
  `s0.vs_alloca_next <= w.vs_alloca_next` by simp[] >>
  qpat_assum `wb_frame cenv es ee sa s0 w`
    (strip_assume_tac o REWRITE_RULE [wb_frame_def]) >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
  irule_at (Pat `gas_outcome_full_mods _ _ _ _ _ _ _ _`)
    (SIMP_RULE bool_ss [pairTheory.FST]
      (Q.INST [`r` |-> `(Lit (n2w off),unused)`] augassign_immutable_route_join_mods)) >>
  qpat_assum `contract_inv cenv.ce_modules exps ctx cenv cx` (irule_at Any) >>
  qpat_assum `expr_sim_inv_mods cenv.ce_modules cenv cx env ee` (irule_at Any) >>
  qpat_assum `FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off)` (irule_at Any) >>
  qpat_assum `compile_imm_store_word _ _ dst cd = ((),sb)` (irule_at Any) >>
  qpat_assum `write_place cx (ImmutablePlace src id []) value ee = (INL (),ff)` (irule_at Any) >>
  qpat_assum `ALOOKUP cenv.ce_modules src = SOME ts` (irule_at Any) >>
  qpat_assum `FLOOKUP (get_source_immutables src currentImms) id = SOME (tv,currentVal)` (irule_at Any) >>
  qpat_assum `ALOOKUP ee.immutables cx.txn.target = SOME currentImms` (irule_at Any) >>
  qpat_assum `mem_path_offset tv [] = SOME (0,tv)` (irule_at Any) >>
  qpat_assum `evaluate_type (get_tenv cx) aty = SOME tv` (irule_at Any) >>
  `op_taint tnw (Lit (n2w off)) = {} /\ op_prov Gw (Lit (n2w off)) = NONE` by
    simp[ptrDisciplineTheory.op_taint_def,ptrDisciplineTheory.op_prov_def] >>
  simp[augassign_store_linked_ghost] >>
  qexistsl_tac [`tn0`,`sa`,`s0`,`lctx`,`es`,`d`,`stmtR`,`G0`] >>
  simp[] >> conj_tac
  >- (qx_gen_tac `H` >> disch_tac >>
      asm "opSuccess" (qspec_then `H` (drule_then strip_assume_tac)) >>
      `immutable_frame_mods func cenv cx ee w` by
        (irule (INST_TYPE [alpha |-> ``:256``] bodySimFullMainWidenedFactsTheory.stmt_state_rel_frame_wide) >>
         qexistsl_tac [`H`,`ctx`] >> first_assum ACCEPT_TAC) >>
      simp[]) >>
  rpt gen_tac >> strip_tac >> simp[Abbr `stmtQ`,augassign_store_linked_ghost] >>
  rename1 `cenv_top_ext cenv ce _.scopes` >> qexists_tac `ce` >> simp[] >>
  first_assum ACCEPT_TAC
QED

Finalise augassign_frag_full_pre

(* Once the calls have been resolved, source readiness is independent of
   which module provided statement support. *)
Theorem augassign_source_pre:
  contract_inv mods exps ctx cenv cx /\
  supported_stmt support_tops bindings (AugAssign ty t bop e) /\
  EVERY (source_body_call_supported cx) (int_calls_stmt (AugAssign ty t bop e)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (AugAssign ty t bop e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  type_stmt env ret_ty (AugAssign ty t bop e) = SOME env' /\
  stmt_exprs_ok cenv (AugAssign ty t bop e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (AugAssign ty t bop e) /\
  call_evaluation_safe cx (int_calls_stmt (AugAssign ty t bop e)) ==>
  target_indices_pre_mods mods cenv cx env t /\
  (!ix s. MEM ix (target_indices t) /\ expr_sim_inv_mods mods cenv cx env s ==>
          expr_body_pre_mods mods cenv cx env ix s) /\
  (!s. expr_sim_inv_mods mods cenv cx env s ==> expr_body_pre_mods mods cenv cx env e s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then assume_tac supported_stmt_body_safe >>
  `type_place_target env t = SOME (Type ty) /\ well_typed_expr env e` by
    (drule aug_place_typing >> simp[]) >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_then assume_tac contract_inv_type_env >>
  fs[body_stmt_safe_def,stmt_exprs_ok_flat,alloc_limits_stmt_def,
     supported_stmt_expr_exists_def,int_calls_stmt_def,EVERY_APPEND] >>
  `call_evaluation_safe cx (int_calls_target t) /\
   call_evaluation_safe cx (int_calls_expr e)` by
    metis_tac[call_evaluation_safe_append_left,call_evaluation_safe_append_right] >>
  `byte_widths_target t` by
    (qpat_assum `alloc_limits_target cenv t` mp_tac >>
     qpat_assum `~supported_target_exists (\e. ~is_extcode e /\ _) t` mp_tac >>
     POP_ASSUM_LIST kall_tac >>
     qid_spec_tac `t` >> recInduct targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
     simp[byte_widths_expr_def,alloc_limits_expr_def,supported_expr_exists_def] >>
     rpt strip_tac >> CCONTR_TAC >>
     qpat_x_assum `~supported_expr_exists _ _` mp_tac >> simp[] >>
     irule supported_expr_exists_root >>
     metis_tac[alloc_limits_expr_not_extcode]) >>
  `!ix s. MEM ix (target_indices t) /\ expr_sim_inv_mods mods cenv cx env s ==>
          expr_body_pre_mods mods cenv cx env ix s` by
    (rpt strip_tac >> irule target_indices_pre_of_body_mods >>
     simp[] >> qexistsl_tac [`t`,`Type ty`] >> simp[]) >>
  `target_indices_pre_mods mods cenv cx env t` by
    (qpat_assum `alloc_limits_target cenv t` mp_tac >>
     qpat_assum `!ix s. MEM ix (target_indices t) /\ _ ==> _` mp_tac >>
     POP_ASSUM_LIST kall_tac >> qid_spec_tac `t` >>
     recInduct targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
     simp[target_indices_pre_mods_def,target_indices_def,alloc_limits_expr_def] >>
     metis_tac[]) >>
  simp[] >> gen_tac >> strip_tac >>
  irule (Q.INST [`calls` |-> `[]`] (SPEC_ALL stmt_expr_body_pre_mods)) >>
  simp[expr_has_evm_run_def] >>
  metis_tac[alloc_limits_expr_not_extcode]
QED

(* The owner-indexed entry points remain available for legacy callers. *)
Theorem body_augassign_nested_immutable_full:
  !cx aty bop t e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
    (!s'' p t' s'3' cur t'' s'4' ptv t'3'.
       eval_target_place cx t s'' = (INL p,t') /\
       read_place cx p s'3' = (INL cur,t'') /\
       place_type_value cx p s'4' = (INL ptv,t'3') ==>
       body_expr_full_ok_mods mods exps cx e) /\
    body_base_target_full_ok_mods mods exps cx t /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    supported_stmt tops bindings (AugAssign aty t bop e) /\
    (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (AugAssign aty t bop e) ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\
    ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (AugAssign aty t bop e) = SOME env' /\
    stmt_exprs_ok cenv (AugAssign aty t bop e) /\
    ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (AugAssign aty t bop e) /\
    (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
                (vyperSubscriptOverlap$accesses_stmt (AugAssign aty t bop e)) /\
           IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
           IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
    call_evaluation_safe cx (int_calls_stmt (AugAssign aty t bop e)) /\
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
    ~(?id. t = NameTarget id) /\
    ~(?id fld. t = AttributeTarget (NameTarget id) fld) /\
    immutable_root cx t /\ ~(?nsid. t = TopLevelNameTarget nsid) /\
    ~supported_stmt_expr_exists (const_name_root_mods mods) (AugAssign aty t bop e) ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (AugAssign aty t bop e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (AugAssign aty t bop e)))
      (eval_stmt cx (AugAssign aty t bop e)) es
Proof
  rpt gen_tac >> strip_tac >>
  drule_all_then (assume_tac o cj 1) active_stmt_calls_resolve_mods >>
  `EVERY (source_body_call_supported cx) (int_calls_stmt (AugAssign aty t bop e))` by
    (first_assum irule >> first_assum (irule_at Any) >> qexists_tac `bindings` >> simp[]) >>
  drule_all_then strip_assume_tac augassign_source_pre >>
  irule augassign_nested_immutable_pre_full >>
  qpat_assum `target_indices_pre_mods _ _ _ _ _` (irule_at Any) >>
  qpat_assum `type_stmt _ _ _ = _` (irule_at Any) >>
  qexistsl_tac [`tops`,`exps`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem body_augassign_other_full:
  !cx aty bop t e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
    (!s'' p t' s'3' cur t'' s'4' ptv t'3'.
       eval_target_place cx t s'' = (INL p,t') /\
       read_place cx p s'3' = (INL cur,t'') /\
       place_type_value cx p s'4' = (INL ptv,t'3') ==>
       body_expr_full_ok_mods mods exps cx e) /\
    body_base_target_full_ok_mods mods exps cx t /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    supported_stmt tops bindings (AugAssign aty t bop e) /\
    (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (AugAssign aty t bop e) ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\
    ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (AugAssign aty t bop e) = SOME env' /\
    stmt_exprs_ok cenv (AugAssign aty t bop e) /\
    ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (AugAssign aty t bop e) /\
    (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
                (vyperSubscriptOverlap$accesses_stmt (AugAssign aty t bop e)) /\
           IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
           IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
    call_evaluation_safe cx (int_calls_stmt (AugAssign aty t bop e)) /\
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
    ~(?id. t = NameTarget id) /\
    ~(?nsid. t = TopLevelNameTarget nsid /\
             FLOOKUP env.bare_global_assignable nsid = NONE /\
             (?src id ts tr slot. nsid = (src,id) /\
               get_module_code cx src = SOME ts /\
               find_var_decl_by_name id ts = SOME (StorageVarDecl tr aty,id) /\
               lookup_var_slot_from_layout cx tr src id = SOME slot)) /\
    ~(?id fld. t = AttributeTarget (NameTarget id) fld) /\
    ~(?nsid fld. t = AttributeTarget (TopLevelNameTarget nsid) fld /\
                 FLOOKUP env.bare_global_assignable nsid = NONE /\
                 (?src id ts tr slot sid. nsid = (src,id) /\
                   get_module_code cx src = SOME ts /\
                   find_var_decl_by_name id ts = SOME (StorageVarDecl tr (StructT sid),id) /\
                   lookup_var_slot_from_layout cx tr src id = SOME slot)) ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (AugAssign aty t bop e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (AugAssign aty t bop e)))
      (eval_stmt cx (AugAssign aty t bop e)) es
Proof
  rpt gen_tac >> strip_tac >>
  drule_all_then (assume_tac o cj 1) active_stmt_calls_resolve_mods >>
  `EVERY (source_body_call_supported cx) (int_calls_stmt (AugAssign aty t bop e))` by
    (first_assum irule >> first_assum (irule_at Any) >> qexists_tac `bindings` >> simp[]) >>
  drule_all_then strip_assume_tac augassign_source_pre >>
  irule augassign_frag_full_pre >>
  qpat_assum `target_indices_pre_mods _ _ _ _ _` (irule_at Any) >>
  qpat_assum `type_stmt _ _ _ = _` (irule_at Any) >>
  qexistsl_tac [`tops`,`exps`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED
