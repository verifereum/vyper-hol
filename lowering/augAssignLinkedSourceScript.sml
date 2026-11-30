(* Source readiness at the entry of an ordinary AugAssign in a linked unit. *)
Theory augAssignLinkedSource
Ancestors bodyActiveStmtCallsMods bodyAugPlaceTarget bodyInvMetadataProps
  bodyInvCodeProps bodyExprPreFacts bodyFullPreds allocLimitsProps popTargetPre
  bodySimAugPlaceLoad stmtSimAugAssignPlaceMemory bodySimStmtFacts
  bodyCallSupport vyperTypeCallStackSoundness vyperTypeCallGraph
  supportedStmtTraverse supportedExprTraverse supportedStmts targetPlaceLive
  exprBodyPreProps vyperAST vyperTypeSystem targetPlaceSim exprSimHypsDefs
  supportedExprs allocLimits targetPlaceSimCasesBase stmtSimAugAssignPlace list

Theorem augassign_linked_word_types:
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (AugAssign ty t bop e) = SOME env' ==>
  is_word_type ty /\ is_word_type (expr_type e)
Proof
  strip_tac >>
  drule_then assume_tac (cj 3 aug_place_typing) >>
  drule_then assume_tac (cj 5 aug_place_typing) >>
  drule_then assume_tac (cj 6 aug_place_typing) >>
  drule_then assume_tac (cj 7 aug_place_typing) >>
  drule_then assume_tac expr_sim_inv_mods_env >>
  `env.type_defs = get_tenv cx` by
    fs[vyperTypeInvariantsTheory.env_consistent_def,
       vyperTypeInvariantsTheory.env_context_consistent_def] >>
  `?tv. evaluate_type (get_tenv cx) ty = SOME tv` by
    metis_tac[assignable_type_well_formed, well_formed_type_def, optionTheory.IS_SOME_EXISTS] >>
  metis_tac[stmtSimAugAssignTheory.well_typed_binop_augassign_is_word]
QED
