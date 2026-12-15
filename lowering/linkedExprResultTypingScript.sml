(* Type information for a successful linked expression evaluation. *)
Theory linkedExprResultTyping
Ancestors
  bodyFullIfExpSourceTyping bodyFullBopRestWordSource forArrayIteratorSource
  assignRelayoutLinkedTyping exprBodyPreProps exprSimAbiDecodeCompose
  vyperTypeEvalCaseProofs vyperTypeSystem vyperTypeInvariants vyperState
  exprSimHypsDefs exprLowering loweringPosts vyperAST finite_map option

Theorem linked_expr_post_type_evaluates:
  expr_body_pre_mods mods ce cx env e es ==>
  ?pt. evaluate_type (get_tenv cx) (post_value_type ce e) = SOME pt
Proof
  strip_tac >> drule expr_body_pre_mods_type_evaluates >>
  simp[IS_SOME_EXISTS] >> strip_tac >>
  Cases_on `?ty abstract fid args drv. e = Call ty (IntCall abstract fid) args drv`
  >- (gvs[] >> rename1 `IntCall abstract fid` >> PairCases_on `fid` >>
      drule_then assume_tac expr_body_pre_mods_inv >>
      drule_then assume_tac expr_body_pre_mods_well_typed >>
      fs[Once well_typed_expr_def, expr_type_def] >>
      drule_all linked_signature_return_evaluates >> strip_tac >>
      simp[post_value_type_def, lowered_value_type_def, expr_type_def] >>
      IF_CASES_TAC >> simp[]) >>
  `post_value_type ce e = expr_type e` by metis_tac[post_value_type_not_int_call] >>
  simp[]
QED

Theorem linked_expr_result_typing:
  expr_body_pre_mods mods ce cx env e es /\
  eval_expr cx e (es with gas_obs := gs) = (INL tv,ee) ==>
  env.type_defs = get_tenv cx /\
  type_widens_to (get_tenv cx) (post_value_type ce e) (expr_type e) /\
  eval_result_typed (env,cx,ee) tv (Type (expr_type e)) /\
  ?pt rt. evaluate_type (get_tenv cx) (post_value_type ce e) = SOME pt /\
          evaluate_type (get_tenv cx) (expr_type e) = SOME rt /\
          !v. read_result cx tv ee = (INL v,ee) ==> value_has_type rt v
Proof
  strip_tac >>
  `env.type_defs = get_tenv cx` by
    (drule_then assume_tac expr_body_pre_mods_inv >>
     drule_then assume_tac expr_sim_inv_mods_env >>
     drule_then ACCEPT_TAC env_consistent_type_defs_get_tenv) >>
  simp[] >> conj_tac
  >- (drule_then mp_tac linked_post_value_type_widens >> simp[]) >>
  drule_then strip_assume_tac linked_expr_post_type_evaluates >>
  drule expr_body_pre_mods_type_evaluates >> simp[IS_SOME_EXISTS] >> strip_tac >>
  `expr_body_pre_mods mods ce cx env e (es with gas_obs := gs)` by
    simp[abi_decode_pre_mods_gas_obs] >>
  drule_all_then assume_tac ifexp_linked_eval_typed >> simp[] >>
  rpt strip_tac >>
  `bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (INL v,ee)` by
    simp[bind_def] >>
  drule_all ifexp_linked_read_typed >> strip_tac >> gvs[]
QED
