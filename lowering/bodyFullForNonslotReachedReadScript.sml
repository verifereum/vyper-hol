(* Source read and iterator representation at a reached non-slot array cut. *)
Theory bodyFullForNonslotReachedRead
Ancestors
  bodyFullForExprCut forArrayIteratorSource stmtReasonVvMemory
  bodyFullAssignAttrStorageSource bodyFullSubscriptCutTyping stmtSimForArrayFrame
  exprSimMemorySource exprSimHypsDefs loweringPosts context compileEnv
  bodyInvSplit supportedDecls vyperTypeExprSoundness vyperTypeInvariants
  vyperInterpreter vyperState vyperTypeSystem vyperTypeValues vyperAST
  vyperValue vyperValueOperation vyperTyping vyperStorageFootprint alist

Theorem nonslot_iterator_live_read[local]:
  read_result cx (PlaceR (MemoryPlace name path)) em = (INL v,em) ==>
  ?ent. lookup_scopes name em.scopes = SOME ent /\
        evaluate_subscripts ent.type ent.value path = INL v
Proof
  Cases_on `lookup_scopes name em.scopes` >>
  simp[read_result_def, read_place_def, get_scopes_def, bind_def,
       lift_option_type_def, lift_sum_def, return_def, raise_def] >>
  rename1 `lookup_scopes name em.scopes = SOME ent` >>
  Cases_on `evaluate_subscripts ent.type ent.value path` >> simp[return_def, raise_def]
QED

Theorem nonslot_reached_array_read:
  for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e (es,sa,s0,G0,tn0)
    (vv,se) (storage_trace_horizon em.storage_trace) rv em G tn u /\
  (!tail. eval_expr cx e (es with gas_obs := obs ++ tail) =
            (INL rv,em with gas_obs := tail)) /\
  expr_body_pre_mods mods c cx env e es /\
  expr_type e = ArrayT sty bd /\
  well_typed_iterator env typ (Array e) /\
  contract_inv mods exps ctx c cx /\
  (!src name. e = TopLevelName (expr_type e) (src,name) ==>
    ?ts. ALOOKUP mods src = SOME ts /\
      IS_SOME (supported_immutable_type ts (NONE,name))) /\
  (~(?ty nid. e = TopLevelName ty nid) ==>
    !tgt nid. loop_iterator_place e = SOME tgt ==>
      target_root tgt <> TopLevelNameTarget nid) /\
  loc = (case vv_location vv of NONE => LocMemory | SOME l => l) ==>
  ?stv av xs.
    evaluate_type (get_tenv cx) (expr_type e) = SOME (ArrayTV stv bd) /\
    read_result cx rv em = (INL (ArrayV av),em) /\
    value_has_type (ArrayTV stv bd) (ArrayV av) /\
    extract_elements (ArrayTV stv bd) (ArrayV av) = SOME xs /\
    (!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
              (INL (MAP Value xs),em with gas_obs := tail)) /\
    LENGTH xs <= bound_length bd /\
    (!tr slot tv b. rv <> PlaceR (StoragePlace tr slot (ArrayTV tv b))) /\
    (loc = LocMemory \/ loc = LocCode) /\
    (loc = LocMemory ==> rv = Value (ArrayV av) \/
      ?name path. rv = PlaceR (MemoryPlace name path)) /\
    (!name path. rv = PlaceR (MemoryPlace name path) ==>
      runtime_place_typed cx em (MemoryPlace name path) (ArrayTV stv bd)) /\
    (!name path. rv = PlaceR (MemoryPlace name path) ==>
      ?ent. lookup_scopes name em.scopes = SOME ent /\
            evaluate_subscripts ent.type ent.value path = INL (ArrayV av))
Proof
  strip_tac >> fs[for_array_expr_endpoint_def] >>
  drule_all_then assume_tac (cj 1 for_array_replay_empty) >>
  drule_all assign_attr_rhs_typed_mods >> simp[] >>
  disch_then (CONJUNCTS_THEN2 kall_tac (qx_choose_then `tv` strip_assume_tac)) >>
  `?stv. tv = ArrayTV stv bd` by
    (drule_then (qx_choose_then `stv` strip_assume_tac) evaluate_type_ArrayT_cases >>
     qexists_tac `stv` >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `tv = ArrayTV stv bd` SUBST_ALL_TAC >>
  drule_then strip_assume_tac vv_post_read_ok >>
  `value_has_type (ArrayTV stv bd) v` by simp[] >>
  `?av. v = ArrayV av` by (Cases_on `bd` >> Cases_on `v` >> fs[value_has_type_def]) >>
  qpat_x_assum `v = ArrayV av` SUBST_ALL_TAC >>
  `~is_word_type (post_value_type c e) /\ ~is_bytestring_type (post_value_type c e)` by
    (drule linked_post_value_type_widens >>
     qpat_assum `expr_type e = _` SUBST1_TAC >>
     Cases_on `post_value_type c e` >>
     simp[type_widens_to_def, arg_type_fits_def, is_word_type_def, is_bytestring_type_def]) >>
  Q.SUBGOAL_THEN `(?src id. rv = PlaceR (ImmutablePlace src id [])) \/
    (?v. rv = Value v) \/ (?id path. rv = PlaceR (MemoryPlace id path))` ASSUME_TAC
  >- (irule for_array_iterator_source_kind >>
      goal_assum (drule_at (Pat `eval_expr cx e _ = _`)) >>
      goal_assum (drule_at (Pat `contract_inv _ _ _ _ _`)) >>
      goal_assum (drule_at (Pat `well_typed_iterator _ _ _`)) >> simp[]) >>
  Q.SUBGOAL_THEN `(!tr slot tv b. rv <> PlaceR (StoragePlace tr slot (ArrayTV tv b))) /\
    (loc = LocMemory \/ loc = LocCode) /\
    (loc = LocMemory ==> rv = Value (ArrayV av) \/
      ?name path. rv = PlaceR (MemoryPlace name path))` (map_every assume_tac o CONJUNCTS)
  >- (qpat_assum `vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [vv_post_def]) >>
      Cases_on `loc = LocCode`
      >- (qpat_assum `(?src id. rv = _) \/ _` mp_tac >>
          rpt strip_tac >> gvs[]) >>
      irule for_array_iterator_location >>
      conj_tac >- first_assum ACCEPT_TAC >>
      goal_assum (drule_at (Pat `vv_at _ _ _ _ _ _ _ _ _`)) >> simp[] >>
      qx_genl_tac [`v`,`ann`,`lptr`] >> strip_tac >>
      qpat_assum `!v. rv = Value v /\ _ ==> _` (qspec_then `v` mp_tac) >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      disch_then (qspecl_then [`ann`,`lptr`] mp_tac o CONJUNCT2) >>
      (impl_tac >- first_assum ACCEPT_TAC) >>
      disch_then (DISJ_CASES_THEN2 ACCEPT_TAC strip_assume_tac) >>
      `loc = LocCode` by fs[vv_location_def] >>
      fs[]) >>
  drule_then assume_tac read_result_gas_obs >>
  qpat_x_assum `loc = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  `env.type_defs = get_tenv cx` by
    fs[expr_body_pre_mods_def, expr_sim_inv_mods_def, env_consistent_def,
       env_context_consistent_def] >>
  qexistsl [`stv`, `av`, `array_elements (ArrayTV stv bd) av`] >>
  simp[extract_elements_def, array_iterator_results_copy, bind_def, lift_option_type_def,
       return_def] >>
  conj_tac >- (Cases_on `bd` >> Cases_on `av` >>
               gvs[value_has_type_inv, array_elements_def, bound_length_def]) >>
  conj_tac >- (rpt strip_tac >> gvs[eval_result_typed_def]) >>
  rpt strip_tac >> gvs[] >>
  drule_all_then ACCEPT_TAC nonslot_iterator_live_read
QED
