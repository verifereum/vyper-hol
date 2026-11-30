(* Linked source readiness for a computed range bound. *)
Theory bodyRangeEndpointPre
Ancestors
  bodyLinkedUnqualifiedCallProps bodyLinkedCallResolution bodyInvCodeProps
  bodyExprPreFacts bodyFullPreds allocLimitsProps supportedExprs
  vyperTypeCallGraph exprBodyPreProps supportedExprTraverse whitelistCheckerDecls
  bodyInvSplit exprSimHypsDefs list bodySim bodyInvMetadataProps bodyStorageCases
  vyperTypeCallStackSoundness vyperTypeSystem vyperTypeInvariants finite_map

Theorem range_bound_body_pre_mods:
  contract_inv mods exps ctx cenv cx /\ module_body_inv mods src tops cenv cx /\
  body_const_cells_agree mods cx env initial /\
  expr_sim_inv_mods mods cenv cx env es /\
  supported_pure_expr tops e /\ well_typed_expr env e /\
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
  `supported_expr tops e` by simp[supported_expr_def] >>
  drule_then assume_tac supported_expr_no_evm_run >>
  drule_then assume_tac supported_expr_main_calls >>
  drule_then assume_tac (cj 1 well_typed_int_calls_fn_sigs) >>
  `EVERY (source_body_call_supported cx) (int_calls_expr e)` by
    (irule supported_body_calls_resolve >> simp[] >>
     qexistsl_tac [`cenv`, `ctx`, `env`, `es`, `exps`, `mods`] >> simp[] >>
     `?art. check_contract cx.in_deploy cx.layouts cx.txn.target mods = SOME art` by
       fs[body_const_cells_agree_def] >>
     `ALOOKUP mods src = SOME tops` by fs[module_body_inv_def] >>
     `linked_fn_sigs_declared mods cx env.fn_sigs` by fs[expr_sim_inv_mods_def] >>
     qpat_x_assum `EVERY (\c. FST c = NONE ==> _) _` mp_tac >>
     fs[EVERY_MEM, pairTheory.FORALL_PROD] >> strip_tac >> rpt strip_tac >>
     irule checked_linked_unqualified_call >> conj_tac
     >- (qexistsl [`src`,`tops`] >> simp[]) >>
     qexistsl [`art`,`cx`,`env.fn_sigs`] >> simp[]) >>
  drule_then assume_tac contract_inv_type_env >>
  drule_then assume_tac (cj 1 alloc_limits_expr_exists) >>
  drule_then assume_tac alloc_limits_expr_not_extcode >>
  irule (Q.INST [`calls` |-> `[]`] (SPEC_ALL stmt_expr_body_pre_mods)) >>
  fs[DE_MORGAN_THM, LEFT_AND_OVER_OR, supported_expr_exists_disj]
QED
