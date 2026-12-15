(* Rebuild the value post for a captured immutable path in any linked module. *)
Theory forSelectedImmutableLinkedLayout
Ancestors
  exprBodyPreProps exprSimHypsDefs exprSimProps targetSubscriptMemory loweringPosts context
  vyperBareGlobalName vyperPlaceTyping vyperTypeEnv vyperPlaceStatePreservation
  vyperTypeInvariants vyperState finite_map words

Theorem immutable_lookup_cell:
  lookup_immutable cx es src id =
    FLOOKUP (case ALOOKUP es.immutables cx.txn.target of
               NONE => FEMPTY | SOME imms => get_source_immutables src imms) id
Proof
  Cases_on `ALOOKUP es.immutables cx.txn.target` >> simp[lookup_immutable_def]
QED

Theorem immutable_lookup_read_path:
  lookup_immutable cx es src id = SOME (rt,root) /\
  evaluate_subscripts rt root path = INL v ==>
  read_result cx (PlaceR (ImmutablePlace src id path)) es = (INL v,es)
Proof
  Cases_on `ALOOKUP es.immutables cx.txn.target` >>
  simp[lookup_immutable_def,read_result_def,read_place_def,get_immutables_def,
       get_address_immutables_def,bind_def,lift_option_type_def,lift_sum_def,return_def]
QED

Theorem immutable_lookup_path_type[local]:
  lookup_immutable cx es src id = SOME (rt,root) /\
  runtime_place_typed cx es (ImmutablePlace src id path) tv ==>
  subscripts_type rt path = SOME tv
Proof
  Cases_on `ALOOKUP es.immutables cx.txn.target` >>
  simp[lookup_immutable_def,runtime_place_typed_immutable,get_immutables_def,
       get_address_immutables_def,bind_def,lift_option_type_def,return_def] >>
  rpt strip_tac >> gvs[]
QED

Theorem immutable_lookup_root_type[local]:
  env_consistent env cx es /\ FLOOKUP env.bare_globals (src,id) = SOME ty /\
  lookup_immutable cx es src id = SOME (rt,root) ==>
  evaluate_type (get_tenv cx) ty = SOME rt
Proof
  Cases_on `ALOOKUP es.immutables cx.txn.target` >>
  simp[lookup_immutable_def,env_consistent_def,env_immutables_consistent_def] >>
  metis_tac[]
QED

Theorem immutable_lookup_offset_bound[local]:
  expr_sim_inv_mods mods c cx env es /\ ~cx_const_name_mods mods (src,id) /\
  FLOOKUP c.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
  lookup_immutable cx es src id = SOME (rt,root) ==>
  off + type_memory_size rt < dimword (:256) /\
  ?ty. FLOOKUP env.bare_globals (src,id) = SOME ty /\
       evaluate_type (get_tenv cx) ty = SOME rt
Proof
  strip_tac >>
  `?ty. FLOOKUP env.bare_globals (src,id) = SOME ty` by
    (fs[expr_sim_inv_mods_def,bare_globals_layout_def] >> metis_tac[]) >>
  `evaluate_type (get_tenv cx) ty = SOME rt` by
    (drule_then assume_tac expr_sim_inv_mods_env >>
     drule_all_then ACCEPT_TAC immutable_lookup_root_type) >>
  reverse conj_tac >- (qexists `ty` >> simp[]) >>
  qpat_x_assum `expr_sim_inv_mods _ _ _ _ _` mp_tac >>
  simp[expr_sim_inv_mods_def] >> strip_tac >>
  qpat_x_assum `!src id ty. FLOOKUP env.bare_globals (src,id) = SOME ty /\ _ ==> _`
    (qspecl_then [`src`,`id`,`ty`] mp_tac) >> simp[]
QED

Theorem immutable_lookup_sub_layout[local]:
  state_well_typed es /\ lookup_immutable cx es src id = SOME (rt,root) /\
  mem_path_offset rt path = SOME (k,tv) /\ evaluate_subscripts rt root path = INL v ==>
  sub_layout rt root k tv v /\ value_has_type tv v
Proof
  Cases_on `ALOOKUP es.immutables cx.txn.target` >> simp[lookup_immutable_def] >>
  strip_tac >> drule_all_then assume_tac state_well_typed_immutables_ALOOKUP >>
  drule_all_then strip_assume_tac imms_well_typed_get_source_immutables >>
  drule_then strip_assume_tac mem_path_offset_sound >>
  simp[sub_layout_def] >> conj_tac
  >- (rpt strip_tac >> drule_all_then ACCEPT_TAC mem_path_offset_current_value) >>
  drule_all_then ACCEPT_TAC evaluate_subscripts_type
QED

Theorem selected_immutable_value_holds_mods_kept:
  expr_sim_inv_mods mods c cx env em /\ expr_sim_inv_mods mods c cx env ep /\
  ~cx_const_name_mods mods (src,id) /\
  vv_place_ptr c cx em u (PlaceR (ImmutablePlace src id path)) vv /\
  vv_location vv = SOME LocCode /\ eval_operand (vv_operand vv) u = SOME bw /\
  runtime_place_typed cx em (ImmutablePlace src id path) tv /\
  evaluate_type (get_tenv cx) ty = SOME tv /\
  lookup_immutable cx ep src id = SOME (re,root) /\
  evaluate_subscripts re root path = INL v ==>
  immutable_holds (c with ce_is_ctor := F) cx ty (Value v) bw ep z
Proof
  Cases_on `vv` >- simp[vv_location_def] >>
  simp[vv_location_def,vv_operand_def,vv_place_ptr_def] >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?off itv iv k tvk. _`
    (qx_choosel_then [`off`,`itv`,`iv`,`k`,`tvk`] (map_every assume_tac o CONJUNCTS)) >>
  `bw = n2w (off+k)` by fs[arithmeticTheory.ADD_COMM] >>
  `lookup_immutable cx em src id = SOME (itv,iv)` by simp[immutable_lookup_cell] >>
  qpat_assum `lookup_immutable cx em src id = SOME (itv,iv)`
    (mp_then (Pat `lookup_immutable _ _ _ _ = _`) mp_tac immutable_lookup_offset_bound) >>
  disch_then (drule_all_then strip_assume_tac) >>
  `re = itv` by
    (qpat_assum `expr_sim_inv_mods _ _ _ _ ep`
       (mp_then Any assume_tac expr_sim_inv_mods_env) >>
     qpat_assum `lookup_immutable cx ep src id = SOME (re,root)`
       (mp_then (Pat `lookup_immutable _ _ _ _ = _`) mp_tac immutable_lookup_root_type) >>
     disch_then (drule_all_then assume_tac) >> fs[]) >>
  `tvk = tv` by
    (drule_all_then assume_tac immutable_lookup_path_type >>
     drule_then strip_assume_tac mem_path_offset_sound >> fs[]) >>
  `state_well_typed ep` by fs[expr_sim_inv_mods_def] >>
  qpat_x_assum `re = itv` SUBST_ALL_TAC >>
  qpat_x_assum `tvk = tv` SUBST_ALL_TAC >>
  drule_all_then strip_assume_tac immutable_lookup_sub_layout >>
  simp[immutable_holds_def] >>
  qexistsl [`src`,`id`,`off`,`itv`,`root`,`k`,`v`] >>
  simp[GSYM immutable_lookup_cell,read_result_def,return_def]
QED

Theorem selected_immutable_value_holds_mods:
  expr_sim_inv_mods mods c cx env em /\ expr_sim_inv_mods mods c cx env ep /\
  ~cx_const_name_mods mods (src,id) /\
  vv_place_ptr c cx em u (PlaceR (ImmutablePlace src id path)) vv /\
  vv_location vv = SOME LocCode /\ eval_operand (vv_operand vv) u = SOME bw /\
  runtime_place_typed cx em (ImmutablePlace src id path) tv /\
  evaluate_type (get_tenv cx) ty = SOME tv /\
  lookup_immutable cx ep src id = SOME (re,root) /\
  evaluate_subscripts re root path = INL v ==>
  immutable_holds c cx ty (Value v) bw ep z
Proof
  strip_tac >> drule_all_then mp_tac selected_immutable_value_holds_mods_kept >>
  simp[immutable_holds_def] >> metis_tac[]
QED
