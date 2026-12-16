(* Classify the successful source of the non-slot iterator without a
   singleton-module restriction or a separate compiled offset witness. *)
Theory forArrayIteratorSource
Ancestors
  bodyInvCodeProps moduleVariableKeyProps bodyStorageMetadata
  whitelistForIter vyperInterpreter vyperState vyperTyping
  loweringPosts loweringStateRelDefs vyperValue context exprSimHypsDefs vyperAST option finite_map
  vyperTypeSystem supportedDecls alist exprBodyPreProps exprSimHyps compileEnv

(* Both forms of capture read the same selected path in each round. *)
Definition for_array_local_path_def:
  for_array_local_path e rv em name path <=>
    rv = PlaceR (MemoryPlace name path) \/
    ?v entry target attrs suffix.
      rv = Value v /\
      lookup_scopes name em.scopes = SOME entry /\
      evaluate_subscripts entry.type entry.value path = INL v /\
      MEM target (expr_places e) /\
      place_access target [] = (NameTarget name,attrs) /\
      path = MAP AttrSubscript attrs ++ suffix
End

Theorem for_array_widened_local_path:
  vv_widened_local c cx e (post_value_type c e) em (ArrayV av) vv u /\
  expr_writes_ok (λ_. F) e /\
  evaluate_type (get_tenv cx) (post_value_type c e) = SOME (ArrayTV tv bd) /\
  eval_operand (vv_operand vv) u = SOME bw ==>
  ?name path entry root room rw delta src.
    for_array_local_path e (Value (ArrayV av)) em name path /\
    lookup_scopes name em.scopes = SOME entry /\
    evaluate_subscripts entry.type entry.value path = INL (ArrayV av) /\
    FLOOKUP c.ce_vars name = SOME (PtrVar (Var root) room) /\
    lookup_var root u = SOME rw /\ w2n bw = w2n rw + delta /\
    mem_path_offset entry.type path = SOME (delta,ArrayTV src bd) /\
    evaluated_memory_layout src = evaluated_memory_layout tv
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `vv_widened_local _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [vv_widened_local_def]) >>
  qpat_x_assum `local_region _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [local_region_def]) >>
  gvs[vv_operand_def] >>
  Cases_on `src` >>
  gvs[evaluated_type_fits_def, evaluated_memory_layout_def] >>
  qpat_assum `!pending. ?target attrs tail. _`
    (qspec_then `[]` (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  qmatch_asmsub_rename_tac `SOME (PtrVar (Var root) sz)` >>
  qmatch_asmsub_rename_tac `lookup_var root u = SOME rw` >>
  qmatch_asmsub_rename_tac `mem_path_offset entry.type path = SOME (k,ArrayTV source_tv bd)` >>
  qexistsl_tac [`id`,`path`,`entry`,`root`,`sz`,`rw`,`k`,`source_tv`] >>
  simp[for_array_local_path_def] >> metis_tac[]
QED

Theorem for_array_iterator_source_kind:
  contract_inv mods exps ctx c cx /\
  (!src name. e = TopLevelName (expr_type e) (src,name) ==>
    ?ts. ALOOKUP mods src = SOME ts /\
      IS_SOME (supported_immutable_type ts (NONE,name))) /\
  (~(?ty nid. e = TopLevelName ty nid) ==>
    !tgt nid. loop_iterator_place e = SOME tgt ==>
      target_root tgt <> TopLevelNameTarget nid) /\
  well_typed_iterator env elem (Array e) /\
  eval_expr cx e es = (INL rv,ee) ==>
  (?src id. rv = PlaceR (ImmutablePlace src id [])) \/
  (?v. rv = Value v) \/ (?id path. rv = PlaceR (MemoryPlace id path))
Proof
  strip_tac >> Cases_on `?ty nid. e = TopLevelName ty nid`
  >- (pop_assum (qx_choosel_then [`ty`,`nid`] SUBST_ALL_TAC) >>
      PairCases_on `nid` >>
      qpat_assum `!src name. _` (qspecl_then [`nid0`,`nid1`] mp_tac) >>
      simp[NoAsms, expr_type_def, IS_SOME_EXISTS] >> strip_tac >>
      drule contract_inv_unqualified_variable_keys >>
      disch_then (drule_then assume_tac) >>
      drule_all_then strip_assume_tac supported_immutable_type_find_NONE >>
      drule contract_inv_module_codes >> strip_tac >>
      `get_module_code cx nid0 = SOME ts` by simp[] >>
      qpat_x_assum `eval_expr _ _ _ = _` mp_tac >>
      simp[Once evaluate_def, lookup_global_def, bind_def, lift_option_type_def,
           get_immutables_def, get_address_immutables_def, return_def,
           raise_def] >>
      Cases_on `ALOOKUP es.immutables cx.txn.target` >>
      simp[return_def, raise_def] >>
      rename1 `ALOOKUP es.immutables cx.txn.target = SOME cells` >>
      Cases_on `FLOOKUP (get_source_immutables nid0 cells) nid1` >>
      simp[return_def, raise_def] >> metis_tac[]) >>
  disj2_tac >> irule memory_iterator_source_classify >>
  goal_assum (drule_at (Pat `eval_expr _ _ _ = _`)) >>
  fs[well_typed_iterator_def]
QED

Theorem for_array_iterator_location:
  ((?src id. rv = PlaceR (ImmutablePlace src id [])) \/
   (?v. rv = Value v) \/ (?id path. rv = PlaceR (MemoryPlace id path))) /\
  read_result cx rv ee = (INL value,ee) /\
  vv_at c cx ty sa sb ee rv vv u /\ vv_place_ptr c cx ee u rv vv /\
  ~is_word_type ty /\ ~is_bytestring_type ty /\
  (!v t' p. rv = Value v /\ vv = LocatedValue t' p ==>
    p.ptr_location = LocMemory) /\
  loc = (case vv_location vv of NONE => LocMemory | SOME l => l) ==>
  (!tr slot tv b. rv <> PlaceR (StoragePlace tr slot (ArrayTV tv b))) /\
  (loc = LocMemory \/ loc = LocCode) /\
  (loc = LocMemory ==> rv = Value value \/
    ?id path. rv = PlaceR (MemoryPlace id path))
Proof
  strip_tac >> gvs[read_result_def, return_def] >> Cases_on `vv` >>
  gvs[vv_at_def, vv_place_ptr_def, vv_location_def] >> metis_tac[]
QED

Theorem linked_post_value_type_widens:
  expr_body_pre_mods mods c cx env e es ==>
  type_widens_to env.type_defs (post_value_type c e) (expr_type e)
Proof
  strip_tac >> drule expr_body_pre_mods_well_typed >> strip_tac >>
  drule expr_body_pre_mods_inv >> strip_tac >>
  Cases_on `?ty abstract fid args drv. e = Call ty (IntCall abstract fid) args drv`
  >- (gvs[] >> rename1 `IntCall abstract fid` >> PairCases_on `fid` >>
      gvs[Once well_typed_expr_def, expr_type_def] >>
      drule_all_then assume_tac expr_sim_inv_mods_return_type >>
      simp[post_value_type_def, exprLoweringTheory.lowered_value_type_def] >>
      IF_CASES_TAC >> fs[type_widens_to_def]) >>
  `post_value_type c e = expr_type e` by metis_tac[post_value_type_not_int_call] >>
  simp[type_widens_to_def]
QED
