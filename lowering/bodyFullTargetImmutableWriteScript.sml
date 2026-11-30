(* A successful, typed target selects a writable constructor path. *)
Theory bodyFullTargetImmutableWrite
Ancestors
  bodySimAugPlaceLoad exprSimPopNestedLocalSource exprSimSubscriptArrayLiveImmutableView
  targetPlaceSim
  exprSimHypsDefs vyperTypeSystem vyperTypeInvariants vyperTargetPlaceWrite
  vyperPlaceWriteSoundness vyperInterpreter vyperState immutableDeployAssignMemoryFrame
  exprSimSource vyperTypeExprSoundness loweringPosts bodyFullTargetRoots tuplePlaceSourceHead
  immutableDeployAssignFacts vyperTypeEnv vyperTypeInitialState finite_map alist

Theorem immutable_target_write_entry:
  expr_sim_inv_mods mods ce cx env mid /\ target_indices_pre_mods mods ce cx env bt /\
  type_place_target env bt = SOME (Type ty) /\
  call_evaluation_safe cx (int_calls_target bt) /\
  eval_target_place cx bt (mid with gas_obs := gs) =
    (INL (ImmutablePlace src id path),ee) /\
  FLOOKUP (case ALOOKUP ee.immutables cx.txn.target of NONE => FEMPTY
    | SOME imms => get_source_immutables src imms) id = SOME (itv,old) /\
  mem_path_offset itv path = SOME (k,tv) /\
  evaluate_subscripts itv old path = INL selected ==>
  expr_sim_inv_mods mods ce cx env ee /\
  ?fin. write_place cx (ImmutablePlace src id path) v ee = (INL (),fin)
Proof
  strip_tac >>
  `expr_sim_inv_mods mods ce cx env (mid with gas_obs := gs)` by simp[] >>
  drule_all_then assume_tac aug_place_target_inv_mods >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `well_typed_target env bt ty` by simp[well_typed_target_def] >>
  `env_consistent env cx (mid with gas_obs := gs) /\
   state_well_typed (mid with gas_obs := gs) /\ context_well_typed cx /\
   accounts_well_typed (mid with gas_obs := gs).accounts /\ functions_well_typed cx` by
    fs[expr_sim_inv_mods_def] >>
  drule_all_then assume_tac eval_target_place_writable >>
  `state_well_typed ee` by fs[expr_sim_inv_mods_def] >>
  `?imms. ALOOKUP ee.immutables cx.txn.target = SOME imms` by
    (Cases_on `ALOOKUP ee.immutables cx.txn.target` >> gvs[]) >>
  pop_assum strip_assume_tac >> gvs[] >>
  `mutable_place_path itv path` by
    (fs[writable_place_result_def,runtime_place_writable_def,get_immutables_def,
        get_address_immutables_def,bind_def,lift_option_type_def,return_def] >>
     gvs[]) >>
  `imms_well_typed imms` by
    (drule_all vyperTypeEnvTheory.state_well_typed_immutables_ALOOKUP >> simp[]) >>
  drule_all_then strip_assume_tac vyperTypeEnvTheory.imms_well_typed_get_source_immutables >>
  irule immutableDeployAssignMemoryFrameTheory.immutable_path_write_live >>
  rpt (CHANGED_TAC (first_assum (irule_at Any))) >> simp[]
QED

Theorem immutable_target_write_root:
  immutable_root cx bt /\
  target_root bt = TopLevelNameTarget (src,id) /\
  eval_target_place cx bt es = (INL (ImmutablePlace place_src name path),ee) /\
  expr_sim_inv_mods mods ce cx env ee /\
  FLOOKUP env.bare_globals (src,id) = SOME ity /\
  FLOOKUP (case ALOOKUP ee.immutables cx.txn.target of NONE => FEMPTY
    | SOME imms => get_source_immutables place_src imms) name = SOME (itv,old) ==>
  place_src = src /\ name = id /\
  ce.ce_module_var_type (src,id) = SOME ity /\
  evaluate_type (get_tenv cx) ity = SOME itv
Proof
  strip_tac >>
  drule_then assume_tac tuple_place_target_base_inversion >>
  drule_all_then strip_assume_tac immutable_target_base_place_result >>
  gvs[] >>
  qpat_x_assum `expr_sim_inv_mods _ _ _ _ _` mp_tac >>
  simp[expr_sim_inv_mods_def, bare_globals_layout_def, env_consistent_def,
       env_immutables_consistent_def] >>
  Cases_on `ALOOKUP ee.immutables cx.txn.target` >>
  gvs[] >> metis_tac[]
QED
