Theory bodyIntCallRestReadMods
Ancestors
  bodyFullIntCallReturnTyping bodyIntCallSeams exprBodyPreProps loweringPosts
  bodyFullBopRestWordSource vyperStorageTrace vyperTyping vyperTypeArgFits
  bodySimFullMainWidenedFacts

Theorem intcall_rest_at_storage_trace_frame:
  storage_trace_frame (intcall_rest_at cx src name mut nr ss prev rtv)
Proof
  pure_rewrite_tac[intcall_rest_at_def] >>
  irule storage_trace_frame_ignore_bind >>
  simp_tac pure_ss [storage_trace_frame_optional_locks, boolTheory.AND_CLAUSES] >>
  irule storage_trace_frame_bind_all >> reverse conj_tac
  >- (irule storage_trace_frame_finally_unless_halt >>
      simp_tac pure_ss [storage_trace_frame_optional_locks, boolTheory.AND_CLAUSES] >>
      irule storage_trace_frame_finally >>
      simp[storage_trace_frame_function_stack] >>
      irule storage_trace_frame_try >> simp[storage_trace_frame_function_handler] >>
      irule storage_trace_frame_ignore_bind >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_return]) >>
  gen_tac >> BETA_TAC >> irule storage_trace_frame_bind_all >>
  simp[storage_trace_frame_lifts, storage_trace_frame_return]
QED

Theorem intcall_rest_at_read_typed[local]:
  intcall_rest_at cx src name mut nr ss prev rtv start = (INL tv,ee) /\
  read_result cx tv ee = (INL v,ee) ==>
  value_has_type rtv v
Proof
  strip_tac >>
  qpat_x_assum `intcall_rest_at _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  pure_rewrite_tac[intcall_rest_at_def, vyperStateTheory.ignore_bind_def] >>
  simp_tac pure_ss [vyperStateTheory.bind_def, AllCaseEqs(),
    vyperStateTheory.lift_option_type_def, vyperStateTheory.return_def,
    pairTheory.pair_case_thm, sumTheory.sum_case_def] >>
  strip_tac >> gvs[vyperStateTheory.read_result_def, vyperStateTheory.return_def] >>
  Cases_on `safe_cast rtv rv` >>
  gvs[vyperStateTheory.raise_def, vyperStateTheory.return_def] >>
  metis_tac[safe_cast_result_well_typed]
QED

Theorem intcall_rest_at_read_post_typed:
  contract_inv mods exps ctx cenv cx /\ ALOOKUP mods src = SOME tops /\
  expr_body_pre_mods mods cenv cx tenv (Call ann (IntCall abstract (src,name)) es dflt) es0 /\
  lookup_callable_function cx.in_deploy name tops = SOME (mut,nr,args,dflts,ret,ss) /\
  evaluate_type (get_tenv cx) ret = SOME rtv ==>
  ?rt. evaluate_type (get_tenv cx)
         (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) = SOME rt /\
       !prev start tv ee v. intcall_rest_at cx src name mut nr ss prev rtv start = (INL tv,ee) /\
         read_result cx tv ee = (INL v,ee) ==> value_has_type rt v
Proof
  strip_tac >> drule_all intcall_declared_return_type_mods >> strip_tac >>
  Cases_on `is_word_type ann \/ is_bytestring_type ann`
  >- (drule expr_body_pre_mods_type_evaluates >>
      simp[vyperASTTheory.expr_type_def, optionTheory.IS_SOME_EXISTS] >>
      strip_tac >> simp[post_value_type_def] >>
      rpt strip_tac >> drule_all intcall_rest_at_read_typed >> strip_tac >>
      drule_all type_widens_to_value_has_type >> simp[]) >>
  simp[post_value_type_def, exprLoweringTheory.lowered_value_type_def] >>
  metis_tac[intcall_rest_at_read_typed]
QED

Theorem intcall_return_vv_post:
  contract_inv mods exps ctx cenv cx /\ module_body_inv mods src tops cenv cx /\
  vv_post_mods H ctx func cenv cx e es sa sb s0 es' tv vv s ==>
  vv_post H ctx func cenv cx e es sa sb s0 es' tv vv s
Proof
  strip_tac >>
  `cenv_module_pins_mods mods cenv` by fs[bodyInvSplitTheory.contract_inv_def] >>
  metis_tac[vv_post_mods_wide]
QED
