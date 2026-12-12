Theory bodyFullBopRestWordEntry
Ancestors
  bodyFullPreds exprSimSource exprSimHypsDefs exprBopSimProps
  gasSummary vyperState vyperInterpreter exprSimHyps exprSimBopRestWordBasics
  exprSimBopRestWordCompose exprSimBopRestWordFacts vyperTypeSystem vyperValue vyperTyping
  allocLimits
  bodyFullPredsMods[qualified]
  bodySimStmtFacts bodyCopyReadPhysicalTypeMods exprBodyPreProps
  vyperTypeEvalCaseProofs vyperTypeExprSoundness loweringPosts
  exprSimAbiDecodeCompose bodyAnnAssignRhsTypingMods
  bodyLiteralWordOperandPre[qualified]

Theorem rest_word_full_second_entry:
  expr_body_pre_mods mods' cenv cx env (Builtin ann (Bop bop) [e1;e2]) es /\
  body_const_cells_agree mods cx env es /\
  body_exprs_full_ok_mods mods' exps cx [e1;e2] /\
  (!tail. bind (eval_expr cx e1) (read_result cx)
     (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
       (INL needle,mid with gas_obs := tail)) ==>
  body_const_cells_agree mods cx env mid /\
  body_expr_full_ok_mods mods' exps cx e2 /\
  expr_body_pre_mods mods' cenv cx env e2 (mid with gas_obs := []) /\
  MAP FDOM es.scopes = MAP FDOM mid.scopes
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!tail. bind _ _ _ = _`
    (qspec_then `[]` (assume_tac o SIMP_RULE (srw_ss()) [])) >>
  `expr_sim_inv_mods mods' cenv cx env es` by
    metis_tac[expr_body_pre_mods_inv] >>
  `expr_body_pre_mods mods' cenv cx env e1
     (es with gas_obs := gas_explicit marks s.vs_gas_readings)` by
    (simp[abi_decode_pre_mods_gas_obs] >>
     irule bodyLiteralWordOperandPreTheory.expr_body_pre_mods_builtin_arg >>
     qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ (Bop _) _) _`
       (irule_at Any) >> simp[]) >>
  drule (REWRITE_RULE [ETA_AX] eval_expr_read_INL) >>
  disch_then (qx_choose_then `tv` (qx_choose_then `st` strip_assume_tac)) >>
  `st = mid with gas_obs := []` by metis_tac[read_result_state] >>
  qpat_x_assum `st = _` SUBST_ALL_TAC >>
  conj_tac
  >- (`well_typed_expr env e1` by metis_tac[expr_body_pre_mods_well_typed] >>
      `body_const_cells_agree mods cx env (mid with gas_obs := [])`
        suffices_by simp[] >>
      irule body_const_cells_agree_expr >>
      qpat_assum `eval_expr cx e1 _ = _` (irule_at Any) >> simp[]) >>
  conj_tac
  >- (fs[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def] >>
      first_x_assum irule >> metis_tac[]) >>
  conj_tac
  >- (`expr_sim_inv_mods mods' cenv cx env (mid with gas_obs := [])` by
        (drule_all (REWRITE_RULE [ETA_AX] expr_body_pre_eval_mods) >> simp[]) >>
      irule bodyLiteralWordOperandPreTheory.expr_body_pre_mods_builtin_arg >>
      qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ (Bop _) _) _`
        (irule_at Any) >> simp[]) >>
  drule (REWRITE_RULE [ETA_AX] bop_value_scopes_dom) >> simp[]
QED

Theorem rest_word_full_array_read:
  expr_body_pre_mods mods cenv cx env (Builtin ann (Bop bop) [e1;e2]) es /\
  (bop = In \/ bop = NotIn) /\ is_word_type (expr_type e1) /\
  expr_type e2 = ArrayT (expr_type e1) bd /\
  expr_body_pre_mods mods cenv cx env e1 es /\
  expr_body_pre_mods mods cenv cx env e2 (mid with gas_obs := []) /\
  (!tail. bind (eval_expr cx e1) (read_result cx)
     (es with gas_obs := obs1 ++ tail) = (INL needle,mid with gas_obs := tail)) /\
  (!tail. eval_expr cx e2 (mid with gas_obs := obs2 ++ tail) =
     (INL tv,fin with gas_obs := tail)) /\
  vv_holds cenv cx (post_value_type cenv e2) tv vv (fin with gas_obs := []) u ==>
  ?et pbd av.
    post_value_type cenv e2 = ArrayT (expr_type e1) pbd /\
    (case bd of Fixed n => pbd = Fixed n | Dynamic n => ?m. pbd = Dynamic m) /\
    (case bd of Fixed n => n | Dynamic n => n) < dimword (:256) /\
    evaluate_type (get_tenv cx) (expr_type e1) = SOME et /\
    evaluate_type (get_tenv cx) (post_value_type cenv e2) = SOME (ArrayTV et pbd) /\
    value_has_type (ArrayTV et bd) (ArrayV av) /\ value_has_type et needle /\
    (!tail. read_result cx tv (fin with gas_obs := tail) =
       (INL (ArrayV av),fin with gas_obs := tail))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `expr_body_pre_mods mods cenv cx env e1 (es with gas_obs := obs1) /\
   expr_body_pre_mods mods cenv cx env e2 (mid with gas_obs := obs2)` by
    fs[abi_decode_pre_mods_gas_obs] >>
  `env.type_defs = get_tenv cx` by
    metis_tac[expr_body_pre_mods_inv,expr_sim_inv_mods_env,
              env_consistent_type_defs_get_tenv] >>
  drule rest_word_vv_read_suffix >>
  simp[] >> disch_then (qx_choose_then `v2` assume_tac) >>
  qpat_assum `!tail. bind _ _ _ = _`
    (qspec_then `[]` (assume_tac o SIMP_RULE (srw_ss()) [])) >>
  `?et. evaluate_type (get_tenv cx) (expr_type e1) = SOME et /\
        value_has_type et needle` by
    (`value_runtime_typed env (expr_type e1) needle` suffices_by
       simp[value_runtime_typed_def] >>
     drule_all (REWRITE_RULE [ETA_AX] expr_body_pre_eval_mods) >> simp[]) >>
  qpat_assum `!tail. eval_expr _ _ _ = _`
    (qspec_then `[]` (assume_tac o SIMP_RULE (srw_ss()) [])) >>
  qpat_assum `!tail. read_result _ _ _ = _` (qspec_then `[]` assume_tac) >>
  `bind (eval_expr cx e2) (read_result cx) (mid with gas_obs := obs2) =
   (INL v2,fin with gas_obs := [])` by fs[bind_def] >>
  `value_has_type (ArrayTV et bd) v2` by
    (`value_runtime_typed env (expr_type e2) v2` suffices_by
       simp[value_runtime_typed_def,evaluate_type_def] >>
     drule_all (REWRITE_RULE [ETA_AX] expr_body_pre_eval_mods) >> simp[]) >>
  `?av. v2 = ArrayV av` by (Cases_on `v2` >> fs[value_has_type_def]) >>
  `arg_type_fits (post_value_type cenv e2) (ArrayT (expr_type e1) bd)` by
    (`arg_type_fits (lowered_value_type cenv e2) (expr_type e2)` by
       metis_tac[copy_lowered_fits_mods,expr_body_pre_mods_inv,
                 expr_body_pre_mods_well_typed] >>
     Cases_on `?ty abstract fid args drv. e2 = Call ty (IntCall abstract fid) args drv`
     >- (gvs[vyperASTTheory.expr_type_def] >> IF_CASES_TAC >> simp[]) >>
     `post_value_type cenv e2 = expr_type e2` by metis_tac[post_value_type_not_int_call] >>
     simp[]) >>
  `?pbd. post_value_type cenv e2 = ArrayT (expr_type e1) pbd /\
         case bd of Fixed n => pbd = Fixed n | Dynamic n => ?m. pbd = Dynamic m` by
    (Cases_on `post_value_type cenv e2` >> gvs[arg_type_fits_def, AllCaseEqs()] >>
     `arg_type_fits t (expr_type e1)` by
       (Cases_on `b` >> Cases_on `bd` >> gvs[arg_type_fits_def]) >>
     `t = expr_type e1` by
       (Cases_on `t` >> Cases_on `expr_type e1` >>
        gvs[arg_type_fits_def, compileEnvTheory.is_word_type_def] >>
        rename1 `arg_type_fits (BaseT b1) (BaseT b2)` >>
        Cases_on `b1` >> Cases_on `b2` >>
        gvs[arg_type_fits_def, compileEnvTheory.is_word_type_def] >>
        rename1 `arg_type_fits (BaseT (BytesT d1)) (BaseT (BytesT d2))` >>
        Cases_on `d1` >> Cases_on `d2` >>
        gvs[arg_type_fits_def, compileEnvTheory.is_word_type_def]) >>
     gvs[] >> Cases_on `b` >> Cases_on `bd` >> gvs[arg_type_fits_def]) >>
  `type_alloc_ok cenv (ArrayT (expr_type e1) bd)` by
    (`alloc_limits_expr cenv e2` by fs[expr_body_pre_mods_def] >>
     drule alloc_limits_expr_type_alloc_ok >> simp[]) >>
  drule_all rest_word_array_alloc_bound >> strip_tac >>
  `evaluate_type (get_tenv cx) (post_value_type cenv e2) = SOME (ArrayTV et pbd)` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ e2 (mid with gas_obs := [])`
       (mp_tac o MATCH_MP annassign_rhs_post_type_mods) >>
     simp[evaluate_type_def,AllCaseEqs()]) >>
  qexistsl_tac [`et`,`pbd`,`av`] >> fs[]
QED
