(* Join the saved argument values and the custom-error exit at one horizon. *)
Theory bodyFullRaiseCustomError
Ancestors
  bodyActiveStmtCallsMods[qualified]
  bodyFullCustomErrorSource bodyFullCustomErrorLayout bodyFullCustomErrorExit
  bodyFullCustomErrorTailMods gasOutcomeFullBindMods gasExemptCertMods
  createCtorEncoderReadMods bodyFullBopRestWordSource
  bodyFullCustomErrorEncode bodyFullExtCallPosList bodyFullExtCallBufferSetup
  bodyFullExtCallRequestPostGasPacking bodyFullHashKeccakFixed[qualified,ignore_grammar]
  contractABI abiDecoderMembers vyperTypeSystem gasContext
  bodyFullShadowBodyInv bodyFullPreds bodySimFull bodySim bodyInvMetadataProps
  bodyCustomErrorWindowBounds exprSimHyps exprBodyPreProps augAssignFullRhsSaved
  exprSimHypsDefs exprSimSource exprSimDefs stmtSimDefs stmtSimProps reasonCopySourcePtr
  gasOutcomeFullCompose gasOutcomeFull gasExemptCert gasSummary gasShadow gasShadowState
  gasShadowCompilePure bodyMemoryDefs bodyPtrDefs bodyFullShared
  stmtLowering exprLowering exprLoweringProps compileEnv context
  allocLimits loweringPosts stateRelProj
  vyperInterpreter vyperState vyperStorageTrace vyperStorageFootprint
  vyperABIRoundtrip vyperABI vyperTypeArgFits vyperTypeExprSoundness vyperTypeInvariants
  vyperContext selectorDispatch selectorCompilerProps valueEncoding
  ptrDiscipline venomMemDefs fragGasOriginPtrLoop fragExec
  list pair words arithmetic
  bodyFullPostsMods[qualified] bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  bodyFullRaiseCustomErrorSupport[qualified]


Theorem compile_raise_custom_frag_full:
  !cx err DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env
    env' ret_ty lctx RetQ es.
    (!id pos kw error_tops params args.
       err = CustomError id pos kw /\
       get_module_code cx (FST id) = SOME error_tops /\
       lookup_custom_error_args_in (SND id) error_tops = SOME params /\
       order_custom_error_args params err = SOME args ==>
       body_exprs_full_ok_mods mods exps cx args) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    supported_stmt tops bindings (Raise (RaiseCustomError err)) /\
    (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (Raise (RaiseCustomError err)) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\ ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (Raise (RaiseCustomError err)) = SOME env' /\
    stmt_exprs_ok cenv (Raise (RaiseCustomError err)) /\
    ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (Raise (RaiseCustomError err)) /\
    call_evaluation_safe cx (int_calls_stmt (Raise (RaiseCustomError err))) /\
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (Raise (RaiseCustomError err)))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty
        (gas_shadow_stmt (Raise (RaiseCustomError err))))
      (eval_stmt cx (Raise (RaiseCustomError err))) es
Proof
  rpt gen_tac >> strip_tac >>
  `EVERY (source_body_call_supported cx) (int_calls_stmt (Raise (RaiseCustomError err)))` by
    (drule_all_then (mp_tac o CONJUNCT1)
       bodyActiveStmtCallsModsTheory.active_stmt_calls_resolve_mods >>
     metis_tac[]) >>
  drule_all_then MATCH_ACCEPT_TAC
    bodyFullRaiseCustomErrorSupportTheory.compile_raise_custom_frag_full_at_support
QED
