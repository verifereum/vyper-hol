Theory bodySelectedImportedCallKeys
Ancestors
  vyperImportRefs vyperImportRefsProps vyperTypeCallGraph vyperAST list pair alist

(* Read the imported-call guard on the exact call keys retained by the
   selected environment, i.e. after substitution and excluding defaults. *)
Theorem checked_imported_selected_call_keys:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods (SOME src) = SOME tops /\
  MEM (FunctionDecl vis mut nr raw name args dflts ret ss) tops ==>
  EVERY (imported_call_refs_ok o IntCall)
    (int_calls_stmts (subst_consts_stmts_mods (consts_env_mods mods) ss))
Proof
  strip_tac >>
  `MEM (SOME src,tops) mods` by drule_then ACCEPT_TAC ALOOKUP_MEM >>
  drule_all check_contract_subst_imported_function_refs_ok >>
  disch_then (strip_assume_tac) >>
  qmatch_asmsub_abbrev_tac `imported_stmts_refs_ok b` >>
  qabbrev_tac `p = imported_call_refs_ok o IntCall` >>
  `(!e. imported_expr_refs_ok e ==> EVERY p (int_calls_expr e)) /\
   (!t. imported_base_target_refs_ok t ==> EVERY p (int_calls_target t)) /\
   (!es. imported_exprs_refs_ok es ==> EVERY p (int_calls_exprs es)) /\
   (!opt. imported_optional_expr_refs_ok opt ==> EVERY p (int_calls_opt opt)) /\
   (!fs. imported_field_refs_ok fs ==> EVERY p (int_calls_named_exprs fs))` by
    (ho_match_mp_tac int_calls_expr_ind >>
     simp[imported_expr_refs_ok_def, int_calls_expr_def, Abbr `p`] >>
     rpt strip_tac >> gvs[]) >>
  `(!t. imported_target_refs_ok t ==> EVERY p (int_calls_atarget t)) /\
   (!ts. imported_targets_refs_ok ts ==> EVERY p (int_calls_atargets ts))` by
    (ho_match_mp_tac int_calls_atarget_ind >>
     simp[imported_target_refs_ok_def, int_calls_atarget_def] >> metis_tac[]) >>
  `!xs ys. int_calls_exprs (xs ++ ys) = int_calls_exprs xs ++ int_calls_exprs ys` by
    (Induct >> simp[int_calls_expr_def]) >>
  `!fs. int_calls_exprs (MAP SND fs) = int_calls_named_exprs fs` by
    (Induct >> simp[FORALL_PROD, int_calls_expr_def]) >>
  `!err. imported_error_refs_ok err ==> EVERY p (int_calls_exprs (custom_error_exprs err))` by
    (Cases >> simp[imported_error_refs_ok_def, custom_error_exprs_def] >> metis_tac[]) >>
  `(!it. imported_iterator_refs_ok it ==> EVERY p (int_calls_iterator it)) /\
   (!r. imported_assert_refs_ok r ==> EVERY p (int_calls_assert_reason r)) /\
   (!r. imported_raise_refs_ok r ==> EVERY p (int_calls_raise_reason r))` by
    (conj_tac
     >- (Cases >> simp[imported_iterator_refs_ok_def, int_calls_iterator_def] >> metis_tac[]) >>
     conj_tac
     >- (Cases >> simp[imported_assert_refs_ok_def, int_calls_assert_reason_def] >> metis_tac[]) >>
     Cases >> simp[imported_raise_refs_ok_def, int_calls_raise_reason_def] >> metis_tac[]) >>
  `(!s. imported_stmt_refs_ok s ==> EVERY p (int_calls_stmt s)) /\
   (!body. imported_stmts_refs_ok body ==> EVERY p (int_calls_stmts body))` suffices_by
    (strip_tac >> `EVERY p (int_calls_stmts b)` by metis_tac[] >>
     fs[Abbr `p`, Abbr `b`]) >>
  ho_match_mp_tac int_calls_stmt_ind >>
  simp[imported_stmt_refs_ok_def, int_calls_stmt_def] >> metis_tac[]
QED
