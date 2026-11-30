(* Typing and writability at the place actually reached by a linked Pop. *)
Theory bodyPopSourceMods
Ancestors
  exprSimPopNestedLocalSource exprBodyPreTypingProps exprBodyPreCallSafetyProps
  vyperTypeAssignContext vyperTypeExprSoundness vyperTypeInvariants
  vyperTypeSystem vyperTypeCallGraph vyperPlaceTyping vyperPlaceStatePreservation
  vyperInterpreter vyperState vyperTyping vyperValue vyperAST
  exprSimPopNestedLocalHandoff exprSimPopNestedLocalSuffix exprBodyPreProps
  exprSimAbiDecodeCompose exprSimPopStorage typedMemoryCopy tuplePlaceGeometry
  exprSimPopNestedLocalPost exprSimPopNestedLocalPtrs exprSimWordArgs localPtrsProps
  exprSimVVFrame exprSimHypsDefs exprSimFieldLayout compileEnv
  bodyRawLocalBytesLayoutMods placeMemoryTypedBase exprSimProps loweringPosts
  vyperTypeABI alist list pair rich_list stateRelProj venomState venomExecSemantics
  words exprLoweringProps valueEncoding valueEncodingDefs vyperLookup
  loweringStateRelDefs stmtPoppedKeys

Theorem pop_target_source_facts_mods:
  expr_body_pre_mods mods cenv cx env (Pop ann bt) s /\
  eval_target_place cx bt s = (INL p,t) ==>
  ?n. well_typed_target env bt (ArrayT ann (Dynamic n)) /\
      state_well_typed t /\ env_consistent env cx t /\
      accounts_well_typed t.accounts /\
      writable_place_result cx t (PlaceR p) /\
      eval_result_typed (env,cx,t) (PlaceR p) (Type (ArrayT ann (Dynamic n)))
Proof
  strip_tac >>
  drule expr_body_pre_mods_runtime_typing >> simp[runtime_consistent_def] >>
  strip_tac >>
  drule_then strip_assume_tac well_typed_expr_Pop_dynamic_target >>
  drule expr_body_pre_mods_call_evaluation_safe >> simp[int_calls_expr_def] >>
  strip_tac >>
  `well_typed_target env bt (ArrayT ann (Dynamic n))` by simp[well_typed_target_def] >>
  drule_all_then strip_assume_tac eval_target_place_runtime_facts >>
  drule_all_then assume_tac eval_target_place_writable >>
  qexists `n` >>
  fs[eval_result_typed_def]
QED

Triviality pop_linked_step_exists:
  evaluate_type (get_tenv cx) ty = SOME tv /\
  sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx) /\
  mem_step_offset tv sb = SOME (k,etv) ==>
  ?z. type_step_offset cenv ty sb = SOME z
Proof
  strip_tac >> drule mem_step_offset_shape >> strip_tac >> gvs[]
  >- (`?sid. ty = StructT sid` by
        (qpat_x_assum `evaluate_type _ ty = _` mp_tac >>
         Cases_on `ty` >> simp[evaluate_type_def, AllCaseEqs()]) >>
      gvs[] >> drule_all typed_memory_struct_evaluation >> strip_tac >> gvs[] >>
      drule mem_field_offset_sound >> strip_tac >>
      `LENGTH (MAP FST args) = LENGTH tvs` by
        (qpat_assum `MAP FST fields = MAP FST args` (mp_tac o Q.AP_TERM `LENGTH`) >> simp[]) >>
      `ALOOKUP fields id <> NONE` by
        (strip_tac >>
         `ALOOKUP (ZIP (MAP FST args,tvs)) id = NONE` by
           (simp[ALOOKUP_NONE, MAP_ZIP] >> metis_tac[ALOOKUP_NONE]) >>
         gvs[]) >>
      Cases_on `ALOOKUP fields id` >> gvs[type_step_offset_def,get_struct_fields_def])
  >- (`?et. ty = ArrayT et (Fixed n)` by
        (qpat_x_assum `evaluate_type _ ty = _` mp_tac >>
         Cases_on `ty` >> simp[evaluate_type_def, AllCaseEqs()]) >>
      gvs[type_step_offset_def])
  >- (`?et. ty = ArrayT et (Dynamic n)` by
        (qpat_x_assum `evaluate_type _ ty = _` mp_tac >>
         Cases_on `ty` >> simp[evaluate_type_def, AllCaseEqs()]) >>
      gvs[type_step_offset_def]) >>
  `?tys. ty = TupleT tys` by
    (qpat_x_assum `evaluate_type _ ty = _` mp_tac >>
     Cases_on `ty` >> simp[evaluate_type_def, AllCaseEqs()]) >>
  gvs[] >> qpat_x_assum `evaluate_type _ (TupleT _) = _` mp_tac >>
  simp[evaluate_type_def, AllCaseEqs(), evaluate_types_OPT_MMAP] >>
  strip_tac >> drule OPT_MMAP_LENGTH >> simp[type_step_offset_def]
QED

Theorem mem_path_offset_type_mods:
  !path ty tv k ptv.
    expr_sim_inv_mods mods cenv cx env es /\
    evaluate_type (get_tenv cx) ty = SOME tv /\
    mem_path_offset tv path = SOME (k,ptv) ==>
    ?pt. type_path_offset cenv ty path = SOME (k,pt) /\
         evaluate_type (get_tenv cx) pt = SOME ptv
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[type_path_offset_def, mem_path_offset_def] >>
  gvs[mem_path_offset_def, AllCaseEqs(), EXISTS_PROD, PULL_EXISTS] >>
  `sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx)` by fs[expr_sim_inv_mods_def] >>
  drule_all pop_linked_step_exists >> strip_tac >> PairCases_on `z` >>
  `type_path_offset cenv ty [h] = SOME (z0,z1)` by simp[type_path_offset_def] >>
  drule_all type_path_offset_mem_mods >> simp[mem_path_offset_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >> first_x_assum drule_all >> strip_tac >>
  simp[type_path_offset_def]
QED

Triviality mutable_path_dynarray_len_untupled_mods:
  expr_sim_inv_mods mods cenv cx env es /\
  cenv.ce_var_type id = SOME root_ty /\
  evaluate_type (get_tenv cx) root_ty = SOME root_tv /\
  mutable_place_path root_tv path /\
  mem_path_offset root_tv path = SOME (k,ArrayTV etv (Dynamic n)) ==>
  dynarray_len_untupled cenv id k
Proof
  strip_tac >>
  `tuple_place_no_tuple_step root_tv path` by metis_tac[tuple_place_mutable_path_barrier] >>
  drule_all mem_path_offset_type_mods >> strip_tac >>
  `?et. pt = ArrayT et (Dynamic n)` by
    (qpat_x_assum `evaluate_type _ pt = _` mp_tac >>
     Cases_on `pt` >> simp[evaluate_type_def, AllCaseEqs()]) >>
  gvs[dynarray_len_untupled_def] >>
  qexistsl_tac [`path`, `et`, `n`] >> simp[] >> rpt strip_tac >>
  drule_all type_path_offset_mem_mods >> strip_tac >>
  `?tvs. ptv = TupleTV tvs` by
    (qpat_x_assum `evaluate_type _ (TupleT _) = _` mp_tac >>
     simp[evaluate_type_def, AllCaseEqs(), evaluate_types_OPT_MMAP] >>
     rpt strip_tac >> qexists_tac `tvs` >> simp[]) >>
  qpat_x_assum `tuple_place_no_tuple_step _ _`
    (mp_tac o REWRITE_RULE [tuple_place_no_tuple_step_def]) >>
  disch_then (qspecl_then [`pre`, `sb`, `rest`, `j`, `tvs`] mp_tac) >> simp[]
QED

Theorem pop_memory_live_suffix_post_mods:
  expr_has_effect e /\
  expr_sim_inv_mods mods cenv cx env es /\
  stmt_state_rel H ctx func cenv cx es s0 /\
  stmt_state_rel H ctx func cenv cx mid s /\
  storage_well_formed_on cx mid (FST H) /\
  wb_frame cenv es mid sa s0 s /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM mid.scopes /\
  MAP FDOM mid.scopes = MAP FDOM scopes' /\
  sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id /\
  popped_keys_indexed mid.scopes /\
  lookup_scopes id mid.scopes = SOME entry /\
  lookup_scopes id scopes' =
    SOME (entry with <|value := updated;
            popped := (path ++ [ValueSubscript (IntV &(LENGTH vs - 1))], LAST vs)
                      :: entry.popped|>) /\
  (!j. j <> id ==> lookup_scopes j scopes' = lookup_scopes j mid.scopes) /\
  FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz) /\ lookup_var p s = SOME b /\
  local_region cenv mid.scopes s id (w2n b) sz /\ k + 32 <= sz /\
  mutable_place_path entry.type path /\ value_has_type entry.type entry.value /\
  well_formed_type_value entry.type /\ val_wf entry.type entry.value /\
  val_in_memory entry.type entry.value (w2n b) s.vs_memory /\
  type_memory_size entry.type <= sz /\
  mem_path_offset entry.type path = SOME (k,ArrayTV etv (Dynamic n)) /\
  local_path_at cenv cx id k (ArrayTV etv (Dynamic n)) /\
  (?root_ty. cenv.ce_var_type id = SOME root_ty /\
             evaluate_type (get_tenv cx) root_ty = SOME entry.type) /\
  evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs)) /\
  vs <> [] /\
  assign_subscripts entry.type entry.value path
    (Replace (ArrayV (DynArrayV (FRONT vs)))) = INL updated /\
  u = s with <|vs_vars := u.vs_vars; vs_memory := u.vs_memory|> /\
  u.vs_memory = (mstore (w2n b + k) (n2w (LENGTH vs - 1)) s).vs_memory /\
  (!x. not_fresh_at sm x ==> lookup_var x u = lookup_var x s) /\
  read_result cx result (mid with scopes := scopes') =
    (INL (LAST vs),mid with scopes := scopes') /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME etv /\
  post_value_type cenv e = expr_type e /\
  eval_operand op u = SOME w /\
  w2n w = w2n b + k + 32 + (LENGTH vs - 1) * type_memory_size etv /\
  local_place_at cenv cx id (k + 32 + (LENGTH vs - 1) * type_memory_size etv)
    etv result /\
  result = PlaceR (MemoryPlace id (path ++ [ValueSubscript (IntV &(LENGTH vs - 1))])) ==>
  vv_post H ctx func cenv cx e es sa sb s0 (mid with scopes := scopes') result
    (LocatedValue (expr_type e) (mk_ptr op LocMemory)) (u with vs_inst_idx := idx)
Proof
  pure_rewrite_tac[vv_post_inst_idx] >> strip_tac >>
  `local_ptrs_rel func cenv mid.scopes s` by
    metis_tac[stmt_state_rel_local_ptrs_alloca] >>
  `u.vs_allocas = s.vs_allocas /\ u.vs_alloca_next = s.vs_alloca_next` by
    (qpat_x_assum `u = _ with <|vs_vars := _; vs_memory := _|>`
      (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `!q j sq. FLOOKUP cenv.ce_vars j = SOME (PtrVar (Var q) sq) ==>
     lookup_var q u = lookup_var q s` by
    (rpt strip_tac >> first_x_assum irule >> fs[local_ptrs_reserved_def] >> metis_tac[]) >>
  `local_ptrs_rel func cenv scopes' u` by
    (drule_all pop_path_local_ptrs_rel >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx (mid with scopes := scopes') u` by
    (drule_all pop_path_stmt_state_rel >> simp[]) >>
  `dynarray_len_untupled cenv id k` by
    (irule mutable_path_dynarray_len_untupled_mods >> metis_tac[]) >>
  `wb_frame cenv mid (mid with scopes := scopes') sm s u` by
    (qspecl_then [`func`, `cenv`, `mid`, `mid with scopes := scopes'`, `s`, `u`,
                  `id`, `w2n b`, `sz`, `k`, `n2w (LENGTH vs - 1)`, `sm`, `entry`,
                  `updated`,
                  `(path ++ [ValueSubscript (IntV &(LENGTH vs - 1))], LAST vs)`,
                  `path`, `ArrayV (DynArrayV vs)`, `etv`, `n`]
       mp_tac pop_path_wb_frame >>
     impl_tac
     >- (fs[] >> rpt conj_tac
         >~ [`snapshot_in`]
         >- (`k + w2n b = w2n b + k` by decide_tac >>
             pop_assum (fn th => rewrite_tac[th]) >>
             irule pop_path_snapshot_in >> simp[] >> metis_tac[])
         >~ [`EVERY`]
         >- metis_tac[exprSimSourceTheory.popped_keys_indexed_lookup_dead] >>
         metis_tac[]) >>
     simp[]) >>
  `wb_frame cenv es (mid with scopes := scopes') sa s0 u` by
    (drule_all wb_frame_trans >> simp[]) >>
  `local_region cenv scopes' u id (w2n b) sz` by
    (simp[local_region_def] >> metis_tac[]) >>
  `storage_well_formed_on cx (mid with scopes := scopes') (FST H)` by
    fs[vyperStorageFootprintTheory.storage_well_formed_on_def,
       vyperStorageBackendTheory.get_storage_scopes] >>
  irule pop_path_vv_post >>
  qpat_assum `mem_path_offset _ _ = _` (irule_at Any) >>
  qpat_assum `evaluate_subscripts _ _ _ = _` (irule_at Any) >>
  qpat_assum `val_in_memory entry.type _ _ s.vs_memory` (irule_at Any) >>
  simp[] >>
  qpat_assum `local_region _ scopes' u _ _ _` (irule_at Any) >>
  simp[] >>
  `k + (type_memory_size etv * (LENGTH vs - 1) + 32) =
   k + 32 + (LENGTH vs - 1) * type_memory_size etv` by simp[] >>
  pop_assum SUBST1_TAC >> fs[]
QED

Theorem pop_target_entry_compile_type_mods:
  expr_body_pre_mods mods cenv cx env (Pop ann bt) es /\
  env_consistent env cx t /\
  lookup_scopes id t.scopes = SOME entry ==>
  ?root_ty. cenv.ce_var_type id = SOME root_ty /\
    evaluate_type (get_tenv cx) root_ty = SOME entry.type
Proof
  strip_tac >>
  `env_scopes_consistent env cx t` by fs[env_consistent_def] >>
  `?root_ty. FLOOKUP env.var_types id = SOME root_ty /\
     evaluate_type (get_tenv cx) root_ty = SOME entry.type` by
    (fs[env_scopes_consistent_def] >>
     `IS_SOME (FLOOKUP env.var_types id)` by
       (qpat_x_assum `!id entry. _` drule >> simp[]) >>
     Cases_on `FLOOKUP env.var_types id` >> gvs[] >>
     qpat_x_assum `!id ty entry. _` drule_all >> simp[]) >>
  qexists_tac `root_ty` >> simp[] >>
  fs[expr_body_pre_mods_def, expr_sim_inv_mods_def]
QED

Theorem pop_storage_element_size_mods:
  expr_sim_inv_mods mods cenv cx env es /\
  evaluate_type (get_tenv cx) et = SOME tv ==>
    elem_size_in_location cenv (if tr then LocTransient else LocStorage) et =
      type_slot_size tv
Proof
  strip_tac >>
  `type_memory_bytes cenv et = type_memory_size tv` by
    (irule typed_copy_memory_size >> qexists_tac `get_tenv cx` >>
     fs[expr_sim_inv_mods_def] >> metis_tac[]) >>
  Cases_on `tr` >>
  simp[elem_size_in_location_def, is_slot_addressed_def,
       slot_count_of_memory_size]
QED

Theorem pop_array_element_layout_mods:
  expr_sim_inv_mods mods cenv cx env es /\
  evaluate_type (get_tenv cx) (ArrayT ann bd) = SOME (ArrayTV etv bd') ==>
  evaluate_type (get_tenv cx) ann = SOME etv /\
  type_memory_bytes cenv ann = type_memory_size etv
Proof
  strip_tac >>
  `evaluate_type (get_tenv cx) ann = SOME etv` by
    gvs[vyperValueTheory.evaluate_type_def, AllCaseEqs()] >>
  simp[] >> irule typed_copy_memory_size >>
  qexists_tac `get_tenv cx` >>
  fs[expr_sim_inv_mods_def] >> metis_tac[]
QED


Theorem pop_reached_local_live_array:
  value_has_type entry.type entry.value /\ well_formed_type_value entry.type /\
  evaluate_subscripts entry.type entry.value path = INL v /\
  lookup_scopes id t.scopes = SOME entry /\
  evaluate_type env.type_defs (ArrayT ann (Dynamic n)) = SOME tv /\
  runtime_place_typed cx t (MemoryPlace id path) tv ==>
  ?etv vs. subscripts_type entry.type path = SOME (ArrayTV etv (Dynamic n)) /\
           v = ArrayV (DynArrayV vs)
Proof
  strip_tac >>
  gvs[evaluate_type_def, runtime_place_typed_memory, AllCaseEqs()] >>
  drule_all evaluate_subscripts_type >> strip_tac >>
  Cases_on `v` >> gvs[value_has_type_def] >>
  rename1 `value_has_type _ (ArrayV av)` >>
  Cases_on `av` >> gvs[value_has_type_def]
QED
