(* Static layout of a widened internal-call result in a linked body. *)
Theory assignRelayoutLinkedTyping
Ancestors
  exprBodyPreProps exprSimIfExpCompat exprSimSource exprSimLayoutTransport
  typedMemoryCopy vyperTypeInitialState vyperTypeEvalCaseProofs
  vyperTypeSystem vyperTypeInvariants vyperAST loweringPosts compileEnv
  exprSimHypsDefs exprLowering

Theorem linked_signature_return_evaluates:
  expr_sim_inv_mods mods ce cx env es /\ FLOOKUP env.fn_sigs fid = SOME sig ==>
  ?tv. evaluate_type (get_tenv cx) (ce.ce_func_return_type (nsid_to_string fid)) = SOME tv
Proof
  strip_tac >> drule_all_then SUBST1_TAC expr_sim_inv_mods_return_type >>
  drule_then assume_tac expr_sim_inv_mods_env >>
  `env_context_consistent env cx` by fs[env_consistent_def] >>
  `functions_well_typed cx` by fs[expr_sim_inv_mods_def] >>
  PairCases_on `fid` >>
  `fn_sigs_consistent env.fn_sigs cx /\ fn_sigs_live env.fn_sigs cx` by
    fs[env_context_consistent_def] >>
  fs[fn_sigs_consistent_def, fn_sigs_live_def] >>
  qpat_assum `!src id sg. FLOOKUP env.fn_sigs (src,id) = SOME sg ==> _`
    (drule_then strip_assume_tac) >>
  qpat_x_assum `functions_well_typed cx` mp_tac >>
  pure_rewrite_tac[functions_well_typed_def] >>
  disch_then (qspecl_then [`env.fn_sigs`, `env.bare_globals`,
    `env.bare_global_assignable`, `env.toplevel_vtypes`, `env.flag_members`] mp_tac) >>
  impl_tac
  >- (drule env_context_consistent_static_maps_function_side_condition >>
      strip_tac >> fs[env_context_consistent_def] >> rpt strip_tac >>
      first_x_assum drule_all >> simp[]) >>
  rpt strip_tac >>
  `context_function_live cx (fid0,fid1)` by (first_x_assum drule >> simp[]) >>
  qpat_assum `!src fn ts fm nr args dflts ret body. _` (drule_all_then strip_assume_tac) >>
  goal_assum (drule_at Any)
QED

Theorem linked_relayout_source_classify:
  expr_sim_inv_mods mods ce cx env es /\ well_typed_expr env e /\
  ~is_word_type (expr_type e) /\
  ~(lowered_value_type ce e = expr_type e \/
    is_bytestring_type (expr_type e) /\
    is_bytestring_type (lowered_value_type ce e) /\
    arg_type_fits (lowered_value_type ce e) (expr_type e)) ==>
  post_value_type ce e = lowered_value_type ce e /\
  ~is_word_type (lowered_value_type ce e) /\
  ~is_bytestring_type (lowered_value_type ce e) /\
  type_widens_to (get_tenv cx) (lowered_value_type ce e) (expr_type e) /\
  ?tv. evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME tv
Proof
  strip_tac >> drule_then assume_tac expr_sim_inv_mods_env >>
  `env.type_defs = get_tenv cx` by
    metis_tac[env_consistent_type_defs_get_tenv] >>
  `!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t` by
    (simp[well_formed_type_def] >> metis_tac[env_consistent_var_type_evaluates]) >>
  `sfields_tenv_consistent ce.ce_struct_fields env.type_defs /\
   (!fid sg. FLOOKUP env.fn_sigs fid = SOME sg ==>
               ce.ce_func_return_type (nsid_to_string fid) = sg.ret_ty)` by
    fs[expr_sim_inv_mods_def] >>
  drule_all_then strip_assume_tac ifexp_lowered_type_classify >> gvs[] >>
  rename1 `IntCall _ fid` >> PairCases_on `fid` >>
  fs[Once well_typed_expr_def, expr_type_def] >>
  rename1 `FLOOKUP env.fn_sigs (src,id) = SOME sg` >>
  `ce.ce_func_return_type (nsid_to_string (src,id)) = sg.ret_ty` by simp[] >>
  `arg_type_fits sg.ret_ty ty` by
    metis_tac[type_widens_to_def, arg_type_fits_refl] >>
  `~is_bytestring_type ty` by
    (fs[lowered_value_type_def] >> metis_tac[arg_type_fits_bytestring_source]) >>
  `~is_bytestring_type sg.ret_ty` by metis_tac[type_widens_from_bytestring] >>
  `~is_word_type sg.ret_ty` by metis_tac[compatible_word_type] >>
  simp[lowered_value_type_def, expr_type_def] >>
  drule_all linked_signature_return_evaluates >> simp[]
QED
