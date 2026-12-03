(* Linked source readiness for a computed range bound. *)
Theory bodyRangeEndpointPre
Ancestors
  bodyLinkedCallResolution bodyInvCodeProps bodyExprPreFacts allocLimitsProps
  supportedExprs supportedExprTraverse compileUnit bodyInvSplit exprSimHypsDefs
  list bodySim bodyInvMetadataProps bodyStorageCases vyperTypeCallStackSoundness
  vyperTypeSystem vyperTypeInvariants whitelistCheckerDecls

Theorem range_bound_body_pre_mods:
  contract_inv mods exps ctx cenv cx /\
  expr_sim_inv_mods mods cenv cx env es /\
  supported_pure_expr (main_module mods) e /\ well_typed_expr env e /\
  alloc_limits_expr cenv e /\
  ~supported_expr_exists (\x. ~is_extcode x /\ ~byte_widths_expr x) e /\
  ~supported_expr_exists (const_name_root_mods mods) e /\
  ~supported_expr_exists (unallocated_bare_global_root cenv env) e /\
  (!target. supported_expr_exists (expr_abi_decode_target_root target) e ==>
     EXISTS (occurs_abi_decode_target target o SND) mods) /\
  call_evaluation_safe cx (int_calls_expr e) ==>
  expr_body_pre_mods mods cenv cx env e es
Proof
  strip_tac >>
  `supported_expr (main_module mods) e` by simp[supported_expr_def] >>
  drule_then assume_tac supported_expr_no_evm_run >>
  drule_then assume_tac supported_expr_main_calls >>
  drule_then assume_tac (cj 1 well_typed_int_calls_fn_sigs) >>
  drule_all_then assume_tac supported_body_calls_resolve >>
  drule_then assume_tac contract_inv_type_env >>
  drule_then assume_tac (cj 1 alloc_limits_expr_exists) >>
  drule_then assume_tac alloc_limits_expr_not_extcode >>
  irule (Q.INST [`calls` |-> `[]`] (SPEC_ALL stmt_expr_body_pre_mods)) >>
  fs[DE_MORGAN_THM, LEFT_AND_OVER_OR, supported_expr_exists_disj]
QED
