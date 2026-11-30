(* Strict relayout uses a call's memory result, also in a linked module. *)
Theory annassignRelayoutLinkedLocation
Ancestors
  annassignRelayoutFrag annassignRelayoutCode exprBodyPreProps
  exprSimIfExpCompat internalReturnMemoryMem
  vyperTypeEvalCaseProofs exprSimSource exprOpenTerminals
  vyperTypeSystem exprLowering

Theorem residual_call_compile_location_mods:
  expr_body_pre_mods mods cenv cx env e es /\
  ~(lowered_value_type cenv e = expr_type e \/
    is_bytestring_type (expr_type e) /\
    is_bytestring_type (lowered_value_type cenv e) /\
    arg_type_fits (lowered_value_type cenv e) (expr_type e)) /\
  compile_expr cenv ty e sa = (vv,sb) ==>
  (vv_location vv = NONE \/ vv_location vv = SOME LocMemory) /\
  ~block_is_terminated sb
Proof
  strip_tac >>
  drule expr_body_pre_mods_well_typed >> strip_tac >>
  drule expr_body_pre_mods_inv >> strip_tac >>
  drule expr_sim_inv_mods_env >> strip_tac >>
  drule expr_sim_inv_mods_memory_layout >> strip_tac >>
  drule env_consistent_type_defs_get_tenv >> strip_tac >>
  `!id t. FLOOKUP env.var_types id = SOME t ==>
          well_formed_type env.type_defs t` by
    (simp[well_formed_type_def] >> metis_tac[env_consistent_var_type_evaluates]) >>
  drule ifexp_lowered_type_classify >>
  disch_then (qspec_then `cenv` mp_tac) >>
  (impl_tac >- metis_tac[expr_sim_inv_mods_return_type]) >> strip_tac >> gvs[] >>
  qpat_x_assum `compile_expr _ _ _ _ = _` mp_tac >>
  simp[Once compile_expr_def] >> strip_tac >>
  metis_tac[internal_call_location_cases,compile_intcall_open]
QED
