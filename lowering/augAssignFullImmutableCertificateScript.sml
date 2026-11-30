(* Entry certificates for the synthetic immutable AugAssign load. *)
Theory augAssignFullImmutableCertificate
Ancestors
  bodyImmutableAugAssignFacts bodyFullToplevelCtorSourceLayout
  bodyPtrDefs stateRelProj exprSimHypsDefs stmtSimAugAssignPlace
  exprLoweringProps exprSimProps supportedDecls supportedTypes
  supportedExprTraverse vyperTypeEnv vyperTypeSystem vyperTypeCallGraph
  allocLimits vyperStorageFootprint vyperState compileEnv finite_map words
  pred_set list arithmetic
  bodyInvSplit[qualified] bodyFullShadowBodyInv[qualified] compileUnit[qualified]

Theorem augassign_immutable_synthetic_pre:
  body_inv tops ctx cenv cx /\ cx.in_deploy /\
  expr_sim_inv cenv cx env es0 /\ call_evaluation_safe cx [] /\
  supported_immutable_type tops (src,id) = SOME ity /\
  type_stmt env ret_ty
    (AugAssign ty (TopLevelNameTarget (src,id)) bop e) = SOME env' /\
  stmt_exprs_ok cenv (AugAssign ty (TopLevelNameTarget (src,id)) bop e)
  ==> expr_body_pre cenv cx env (TopLevelName ty (cenv.ce_module,id)) es0
Proof
  strip_tac >>
  drule_all immutable_augassign_metadata >> strip_tac >>
  drule_all immutable_augassign_entry >> strip_tac >>
  `well_formed_type env.type_defs ty /\ ty <> NoneT` by
    (drule aug_place_typing >> strip_tac >>
     metis_tac[assignable_type_well_formed, assignable_type_not_NoneT]) >>
  `~cx_const_name cx (src,id)` by
    (strip_tac >> drule_all bodySimTheory.body_inv_const_name_not_root >>
     strip_tac >> gvs[]) >>
  simp[expr_body_pre_def, well_typed_expr_def, byte_widths_expr_def,
       alloc_limits_expr_def, int_calls_expr_def, expr_has_evm_run_thm,
       supported_expr_exists_def, call_operands_effect_root_def,
       const_name_root_def, supportedProgramTheory.expr_abi_decode_target_root_def] >>
  gvs[type_alloc_ok_def] >>
  reverse conj_tac
  >- (`cx_tops cx = tops` by
        (irule gasContextTheory.cx_tops_module >>
         gvs[bodySimTheory.body_inv_def]) >>
      gvs[bodySimTheory.body_inv_def]) >>
  metis_tac[stmtSimAugAssignTheory.well_formed_type_bits]
QED

