Theory bodyForScopeMods
Ancestors bodyExprPreFacts exprSimHypsDefs stmtSimProps compileEnv
  vyperTypeSystem vyperTypeEnvPreservation vyperTypeValues vyperState vyperTyping
  finite_map placeTypingProps vyperPlaceInvariants

Theorem scope_mods_clean_popped[local]:
  popped_keys_indexed scs ==>
  popped_keys_indexed
    ((FEMPTY |+ (id, <|assignable := F; type := tyv; value := v;
                       popped := []|>)) :: scs)
Proof
  rw[popped_keys_indexed_def, FLOOKUP_UPDATE] >> gvs[]
QED

(* A loop binder changes only the local tables of the linked invariant. *)
Theorem expr_sim_inv_mods_for_scope:
  expr_sim_inv_mods mods cenv cx env es /\ id NOTIN FDOM env.var_types /\
  evaluate_type (get_tenv cx) fty = SOME tyv /\ value_has_type tyv v /\
  declare_local cenv id fty st = (bc,st1) /\ cenv.ce_alloca_locals ==>
  expr_sim_inv_mods mods bc cx (extend_local env id fty F)
    (es with scopes :=
      (FEMPTY |+ (id, <|assignable := F; type := tyv; value := v;
                      popped := []|>)) :: es.scopes)
Proof
  strip_tac >> rewrite_tac[scopes_CONS_updated] >>
  qpat_x_assum `expr_sim_inv_mods _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
  `env_consistent (extend_local env id fty F) cx
     (es with scopes updated_by
       CONS (FEMPTY |+ (id, <|assignable := F; type := tyv; value := v;
                             popped := []|>)))` by
    (irule push_scope_with_var_env_consistent >> simp[]) >>
  `well_formed_type_value tyv` by
    metis_tac[evaluate_type_well_formed_type_value] >>
  drule_all for_pushed_state_well_typed >>
  disch_then (qspec_then `id` assume_tac) >>
  `popped_keys_indexed
     (FEMPTY |+ (id, <|assignable := F; type := tyv; value := v;
                       popped := []|>) :: es.scopes)` by
    simp[scope_mods_clean_popped] >>
  drule declare_local_var_type >> strip_tac >>
  drule_all declare_local_ptr >> strip_tac >>
  `!n ty. FLOOKUP (extend_local env id fty F).var_types n = SOME ty ==>
          ?p sz. FLOOKUP bc.ce_vars n = SOME (PtrVar (Var p) sz)` by
    (rpt gen_tac >> Cases_on `n = id` >>
     simp[extend_local_def, FLOOKUP_UPDATE, combinTheory.C_THM] >>
     metis_tac[]) >>
  `!n ty. FLOOKUP (extend_local env id fty F).var_types n = SOME ty ==>
          bc.ce_var_type n = SOME ty` by
    (rpt gen_tac >> Cases_on `n = id` >>
     simp[extend_local_def, FLOOKUP_UPDATE, combinTheory.C_THM,
          combinTheory.APPLY_UPDATE_THM]) >>
  qpat_x_assum
    `_ with <| ce_vars := _; ce_var_type := _;
               ce_dynarray_capacity := _ |> = cenv`
    (strip_assume_tac o
     SIMP_RULE (srw_ss()) [compile_env_component_equality]) >>
  `(place_map_tables_agree_on_defined bc (extend_local env id fty F) <=>
    place_map_tables_agree_on_defined cenv env)` by
    (irule place_map_tables_agree_on_defined_cong >> fs[extend_local_def]) >>
  asm_rewrite_tac[expr_sim_inv_mods_def] >> simp_tac bool_ss [] >>
  gvs[extend_local_def] >> first_assum ACCEPT_TAC
QED
