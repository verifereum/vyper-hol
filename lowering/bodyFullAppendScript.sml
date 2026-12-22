(*
 * Dynamic-array append over the finite-horizon joint judgment.
 * Stated over the finite-horizon full family (bodySimFull), one sub-shape
 * per S1 dispatch arm of bodySimStmtCases/bodySimDeclCases, so the case in
 * bodyFullCases closes by the same case split.
 *
 * TOP-LEVEL: the body_*_full sub-shape theorems below.
 *)
Theory bodyFullAppend
Ancestors
  bodyFullAppendResolved bodyAppendStorageFacts[qualified]
  bodyFullPredsMods[qualified] bodyFullPostsMods[qualified]
  bodyInvSplit[qualified] bodyInvCodeProps[qualified,ignore_grammar]
  bodyAppendLocalReceiver[qualified] bodyAppendNestedReceiver[qualified]
  bodyAppendStorageReceiver[qualified]

val _ = Parse.hide "body";

Theorem body_append_local_full:
  !cx id e.
    (!s'' p t'.
       eval_target_place cx (NameTarget id) s'' = (INL p,t') ==>
       body_expr_full_ok_mods mods exps cx e) ==>
    body_stmt_full_ok_mods mods exps cx (Append (NameTarget id) e)
Proof
  rpt gen_tac >> strip_tac >> Cases_on `is_word_type (expr_type e)`
  >- (irule body_append_local_primitive_full >> simp[] >> first_assum ACCEPT_TAC) >>
  rw[bodyFullPredsModsTheory.body_stmt_full_ok_mods_def] >>
  drule_then strip_assume_tac bodyAppendStorageFactsTheory.append_typing_target >>
  rename1 `type_place_target env (NameTarget id) = SOME (Type (ArrayT elem (Dynamic cap)))` >>
  `~is_word_type elem` by metis_tac[bodyAppendStorageFactsTheory.type_widens_to_word] >>
  `src = cenv.ce_module` by fs[bodyInvSplitTheory.module_body_inv_def] >>
  qpat_x_assum `src = cenv.ce_module` SUBST_ALL_TAC >>
  rewrite_tac[bodyFullPostsModsTheory.stmt_frag_full_mods_widened] >>
  qpat_assum `contract_inv _ _ _ _ _`
    (rewrite_tac o single o SYM o MATCH_MP bodyInvCodePropsTheory.contract_inv_cenv_modules) >>
  irule bodyAppendLocalReceiverTheory.body_append_local_nonword_frag_full >> simp[] >>
  qexistsl_tac [`bindings`, `cap`, `elem`, `env`, `env'`, `exps`, `mods`, `tops`] >>
  simp[] >> first_assum ACCEPT_TAC
QED

Theorem body_append_nested_full:
  !cx t e.
    (!id. t <> NameTarget id) /\ (!nid. t <> TopLevelNameTarget nid) /\
    (!s'' p t'.
       eval_target_place cx t s'' = (INL p,t') ==> body_expr_full_ok_mods mods exps cx e) /\
    body_base_target_full_ok_mods mods exps cx t ==>
    body_stmt_full_ok_mods mods exps cx (Append t e)
Proof
  rpt gen_tac >> strip_tac >>
  rw[bodyFullPredsModsTheory.body_stmt_full_ok_mods_def,
     bodyFullPostsModsTheory.stmt_frag_full_mods_widened] >>
  qpat_assum `contract_inv _ _ _ _ _`
    (rewrite_tac o single o SYM o MATCH_MP bodyInvCodePropsTheory.contract_inv_cenv_modules) >>
  drule_then strip_assume_tac bodyAppendStorageFactsTheory.append_typing_target >>
  `module_body_inv mods cenv.ce_module tops cenv cx` by
    fs[bodyInvSplitTheory.module_body_inv_def] >>
  irule bodyAppendNestedReceiverTheory.body_append_nested_frag_full >>
  qpat_assum `type_stmt _ _ _ = SOME _` (irule_at Any) >>
  qpat_assum `type_place_target _ _ = SOME (Type (ArrayT _ (Dynamic _)))` (irule_at Any) >>
  qpat_assum `supported_stmt _ _ _` (irule_at Any) >>
  qpat_assum `module_body_inv _ cenv.ce_module _ _ _` (irule_at Any) >>
  qpat_assum `contract_inv _ _ _ _ _` (irule_at Any) >>
  simp[] >> Cases_on `t` >> gvs[] >> first_assum ACCEPT_TAC
QED

Theorem body_append_storage_full:
  !cx nid e.
    (!s'' p t'.
       eval_target_place cx (TopLevelNameTarget nid) s'' = (INL p,t') ==>
       body_expr_full_ok_mods mods exps cx e) ==>
    body_stmt_full_ok_mods mods exps cx (Append (TopLevelNameTarget nid) e)
Proof
  rpt gen_tac >> strip_tac >>
  rw[bodyFullPredsModsTheory.body_stmt_full_ok_mods_def] >>
  drule_then strip_assume_tac bodyAppendStorageFactsTheory.append_typing_target >>
  `module_body_inv mods cenv.ce_module tops cenv cx` by
    fs[bodyInvSplitTheory.module_body_inv_def] >>
  rewrite_tac[bodyFullPostsModsTheory.stmt_frag_full_mods_widened] >>
  qpat_assum `contract_inv _ _ _ _ _`
    (rewrite_tac o single o SYM o MATCH_MP bodyInvCodePropsTheory.contract_inv_cenv_modules) >>
  rename1 `type_place_target env (TopLevelNameTarget nid) =
           SOME (Type (ArrayT elem (Dynamic cap)))` >>
  Cases_on `is_word_type elem`
  >- (irule bodyAppendStorageReceiverTheory.body_append_storage_word_frag_full >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl_tac [`bindings`,`cap`,`elem`,`env`,`env'`,`exps`,`mods`,`tops`] >>
      simp[] >> first_assum ACCEPT_TAC) >>
  irule bodyAppendStorageReceiverTheory.body_append_storage_aggregate_frag_full >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`bindings`,`cap`,`elem`,`env`,`env'`,`exps`,`mods`,`tops`] >>
  simp[] >> first_assum ACCEPT_TAC
QED
