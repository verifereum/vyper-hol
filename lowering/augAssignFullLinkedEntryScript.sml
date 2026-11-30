(* Source-side readiness for ordinary AugAssign in a linked unit. *)
Theory augAssignFullLinkedEntry
Ancestors bodyActiveStmtCallsMods bodyAugPlaceTarget popTargetPre bodyInvCodeProps
  bodyExprPreFacts bodySimAugPlaceLoad supportedExprTraverse supportedStmtTraverse
  supportedExprs vyperTypeCallGraph vyperTypeCallStackSoundness allocLimitsProps
  exprBodyPreProps vyperTypeEnv vyperTypeSystem vyperAST targetPlaceSim allocLimits
  exprSimHypsDefs stmtSimAugAssignPlace bodySim list compileEnv
  targetPlaceSimCasesBase bodyInvMetadataProps vyperTypeInvariants stmtSimAugAssign

Theorem aug_place_typing_word_mods:
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (AugAssign ty t bop e) = SOME env' ==>
  is_word_type ty /\ is_word_type (expr_type e)
Proof
  strip_tac >> drule_then strip_assume_tac aug_place_typing >>
  `env.type_defs = get_tenv cx` by
    (drule_then mp_tac expr_sim_inv_mods_env >>
     simp[env_consistent_def,env_context_consistent_def]) >>
  `?tv. evaluate_type (get_tenv cx) ty = SOME tv` by
    metis_tac[assignable_type_well_formed,well_formed_type_def,optionTheory.IS_SOME_EXISTS] >>
  metis_tac[well_typed_binop_augassign_is_word]
QED
