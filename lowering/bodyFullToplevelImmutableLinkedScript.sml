(* Source and postcondition for an immutable root in any linked module. *)
Theory bodyFullToplevelImmutableLinked
Ancestors
  exprSimTopLevelProps exprSimProps exprBodyPreProps exprSimHypsDefs bodyInvCodeProps
  immutableRegionFrameProps bodyFullShadowBodyInv stateRelProj
  loweringStateRelDefs loweringPosts bodyPtrDefs supportedExprTraverse
  vyperTypeInvariants vyperTypeEnv exprLoweringProps exprSimDefs vyperInterpreter vyperState
  vyperStorageFootprint context venomState words finite_map

Theorem toplevel_immutable_lookup_mods:
  expr_body_pre_mods mods cenv cx env (TopLevelName ann (src,id)) es /\
  get_module_code cx src = SOME ts /\ find_var_decl_by_name id ts = NONE ==>
  ?off imms rt v.
    FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
    ALOOKUP es.immutables cx.txn.target = SOME imms /\
    FLOOKUP (get_source_immutables src imms) id = SOME (rt,v) /\
    evaluate_type (get_tenv cx) ann = SOME rt /\ value_has_type rt v /\
    off + type_memory_size rt < dimword (:256)
Proof
  strip_tac >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then assume_tac expr_sim_inv_mods_env >>
  drule_all_then assume_tac toplevel_find_NONE_bare_global >>
  `~cx_const_name_mods mods (src,id) /\
   IS_SOME (FLOOKUP cenv.ce_module_vars (src,id))` by
    fs[expr_body_pre_mods_def, supported_expr_exists_def,
       const_name_root_mods_def, unallocated_bare_global_root_def,
       optionTheory.IS_SOME_EQ_NOT_NONE] >>
  `?off. FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
        !rt. evaluate_type (get_tenv cx) ann = SOME rt ==>
             off + type_memory_size rt < dimword (:256)` by
    (qpat_assum `expr_sim_inv_mods _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [expr_sim_inv_mods_def]) >>
     qpat_assum `!src id ty. _ /\ (~cx_const_name_mods _ _ \/ _) ==> _`
       (qspecl_then [`src`,`id`,`ann`] mp_tac) >> simp[]) >>
  drule_all_then strip_assume_tac env_consistent_bare_global_ready_src >>
  Cases_on `ALOOKUP es.immutables cx.txn.target`
  >- fs[get_source_immutables_def] >>
  rename1 `ALOOKUP es.immutables cx.txn.target = SOME imms` >>
  `?rt v. FLOOKUP (get_source_immutables src imms) id = SOME (rt,v)` by
    (fs[optionTheory.IS_SOME_EXISTS] >> metis_tac[pairTheory.pair_CASES]) >>
  `evaluate_type (get_tenv cx) ann = SOME rt` by
    (fs[env_consistent_def, env_immutables_consistent_def] >>
     first_x_assum irule >> simp[] >> metis_tac[]) >>
  `value_has_type rt v` by
    (`state_well_typed es` by fs[expr_sim_inv_mods_def] >>
     drule_all_then assume_tac state_well_typed_immutables_ALOOKUP >>
     drule_all imms_well_typed_get_source_immutables >> simp[]) >>
  qexistsl [`off`,`imms`,`rt`,`v`] >> simp[]
QED

Theorem immutable_ctor_frame_qualified:
  contract_inv mods exps ctx cenv cx /\ expr_sim_inv_mods mods cenv cx env es /\
  ALOOKUP cenv.ce_modules src = SOME ts /\ cenv.ce_is_ctor /\
  dead_lo_ok H D lo cenv cx /\ stmt_state_rel H ctx func cenv cx es s /\
  ghost_inv_at D lo d cenv cx es G tn s /\
  FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
  ALOOKUP es.immutables cx.txn.target = SOME imms /\
  FLOOKUP (get_source_immutables src imms) id = SOME (rt,v) ==>
  off + type_memory_size rt <= lo /\
  !mem. mem_agree_outside tn.t_mem s.vs_memory mem ==> val_in_memory rt v off mem
Proof
  strip_tac >>
  `dead_lo_ok_mods H D lo cenv cx` by fs[dead_lo_ok_def, dead_lo_ok_mods_def] >>
  `ghost_inv_at_mods D lo d cenv cx es G tn s` by
    (qpat_assum `ghost_inv_at _ _ _ _ _ _ _ _ _` mp_tac >>
     rewrite_tac[ghost_inv_at_def, ghost_inv_at_mods_def]) >>
  drule_all_then strip_assume_tac immutable_region_value_layout_mods >>
  `immutables_rel cenv cx.txn.target src T es s` by
    (drule stmt_state_rel_state_rel >> simp[state_rel_def] >> metis_tac[]) >>
  `immutable_value_admissible rt v /\ val_in_memory rt v off s.vs_memory` by
    (qpat_assum `immutables_rel _ _ _ _ _ _`
       (mp_tac o SIMP_RULE (srw_ss()) [immutables_rel_def, LET_THM]) >>
     disch_then (qspecl_then [`id`,`rt`,`v`,`off`] mp_tac) >> simp[]) >>
  simp[] >> rpt strip_tac >>
  irule immutable_region_mem_frame_mods >> simp[] >>
  goal_assum (drule_at (Pat `ghost_inv_at_mods _ _ _ _ _ _ _ _ _`)) >>
  goal_assum (drule_at (Pat `expr_sim_inv_mods _ _ _ _ _`)) >>
  goal_assum (drule_at (Pat `immutable_region_mods _ _ _ _ _`)) >>
  simp[] >> metis_tac[]
QED

Theorem toplevel_immutable_post_qualified:
  IS_SOME (ALOOKUP cenv.ce_modules src) /\
  FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
  ALOOKUP es.immutables cx.txn.target = SOME imms /\
  FLOOKUP (get_source_immutables src imms) id = SOME (rt,v) /\
  evaluate_type (get_tenv cx) ann = SOME rt /\ value_has_type rt v /\
  off + type_memory_size rt < dimword (:256) /\
  stmt_state_rel H ctx func cenv cx es s0 /\
  storage_well_formed_on cx es (FST H) ==>
  vv_post H ctx func cenv cx (TopLevelName ann (src,id)) es sa sa s0
    (es with gas_obs := []) (PlaceR (ImmutablePlace src id []))
    (LocatedValue ann (mk_ptr (Lit (n2w off)) LocCode)) s0
Proof
  strip_tac >>
  `stmt_state_rel H ctx func cenv cx (es with gas_obs := []) s0` by
    (drule msg_gas_state_frame >>
     disch_then (qspecl_then [`s0.vs_gas_readings`, `s0.vs_inst_idx`, `[]`] mp_tac) >>
     simp[]) >>
  `storage_well_formed_on cx (es with gas_obs := []) (FST H)` by
    (`(es with gas_obs := []).accounts = es.accounts /\
      (es with gas_obs := []).tStorage = es.tStorage` by simp[] >>
     metis_tac[storage_well_formed_on_backends]) >>
  `vv_place_ptr cenv cx es s0 (PlaceR (ImmutablePlace src id []))
     (LocatedValue ann (mk_ptr (Lit (n2w off)) LocCode))` by
    simp[vv_place_ptr_def, mk_ptr_def, eval_operand_def, mem_path_offset_def] >>
  simp[vv_post_def, vv_holds_def, vv_at_def, immutable_holds_def,
       mk_ptr_def, eval_operand_def, locals_kept_mem, vyperASTTheory.expr_type_def] >>
  qexistsl [`src`, `id`, `off`, `rt`, `v`, `0`] >>
  simp[sub_layout_def, read_result_def, read_place_def, get_immutables_def,
       get_address_immutables_def, lift_option_type_def, bind_def,
       return_def, evaluate_subscripts_def, lift_sum_def] >>
  qexists `v` >> simp[return_def]
QED
