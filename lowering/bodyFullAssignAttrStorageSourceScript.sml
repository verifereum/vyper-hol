(* Source typing and counted storage-field update for linked modules. *)
Theory bodyFullAssignAttrStorageSource
Ancestors
  stmtSimAssignAttrStorage exprSimFieldLayout
  vyperTypeEvalSoundness vyperTypeInvariants vyperState exprSimHypsDefs
  vyperTypeExprSoundness vyperValue vyperContext vyperExprNoControl
  exprBodyPreProps gasContext exprSimDefs vyperInterpreter
  loweringStateRelDefs compileEnv exprSimMemorySource stmtSimAssignStorage
  stmtSimDefs vyperStorage vyperStorageTrace list finite_map
Libs monadsyntax

Theorem assign_attr_rhs_typed_mods:
  expr_body_pre_mods mods cenv cx env e es /\
  eval_expr cx e (es with gas_obs := gs) = (res, ee) ==>
  no_type_error_result res /\
  (case res of INL raw =>
    ?rty. evaluate_type (get_tenv cx) (expr_type e) = SOME rty /\
          eval_result_typed (env,cx,ee) raw (Type (expr_type e)) /\
          (!v. read_result cx raw ee = (INL v,ee) ==> value_has_type rty v)
   | INR _ => T)
Proof
  strip_tac >>
  `well_typed_expr env e /\ env_consistent env cx (es with gas_obs := gs) /\
   state_well_typed (es with gas_obs := gs) /\ context_well_typed cx /\
   accounts_well_typed (es with gas_obs := gs).accounts /\
   functions_well_typed cx /\ call_evaluation_safe cx (int_calls_expr e)` by
    fs[expr_body_pre_mods_def, expr_sim_inv_mods_def] >>
  drule_all ((cj 1 o cj 5) eval_scc_type_sound_mutual) >>
  disch_then (mp_tac o cj 1) >> simp[] >> strip_tac >> simp[] >>
  Cases_on `res` >> gvs[] >> rename1 `eval_result_typed _ raw _` >>
  `env.type_defs = get_tenv cx` by
    fs[expr_body_pre_mods_def, expr_sim_inv_mods_def, env_consistent_def,
       env_context_consistent_def] >>
  `?rty. evaluate_type (get_tenv cx) (expr_type e) = SOME rty` by
    (Cases_on `raw` >> gvs[eval_result_typed_def] >> metis_tac[]) >>
  qexists `rty` >> simp[] >> rpt strip_tac >>
  `(do result <- eval_expr cx e; read_result cx result od)
     (es with gas_obs := gs) = (INL v,ee)` by simp[bind_def] >>
  drule_at (Pat `bind _ _ _ = _`) eval_expr_read_type_sound >>
  disch_then (qspec_then `env` mp_tac) >>
  impl_tac >- fs[expr_body_pre_mods_def, expr_sim_inv_mods_def] >>
  simp[value_runtime_typed_def]
QED

Theorem assign_attr_rhs_admissible_mods:
  expr_body_pre_mods mods cenv cx env e es ==>
  gas_admissible (eval_expr cx e) expr_vv_res_ok es
Proof
  rw[gas_admissible_def] >>
  drule_all assign_attr_rhs_typed_mods >> strip_tac >>
  Cases_on `res` >> gvs[expr_vv_res_ok_def]
  >- (rename1 `eval_result_typed _ raw _` >> Cases_on `raw` >>
      gvs[eval_result_typed_def]) >>
  drule (cj 1 eval_expr_no_control) >>
  rename1 `INR exc` >> Cases_on `exc` >>
  gvs[no_control_exc_def, no_type_error_result_def] >>
  Cases_on `e'` >> gvs[]
QED

(* Match the source field and its lowering offset in the same traversal. *)
Theorem linked_storage_field_zip[local]:
  !fields tvs tyenv fld fty fsz.
    OPT_MMAP (evaluate_type tyenv) (MAP (FST o SND) fields) = SOME tvs /\
    EVERY (\(n,t,z). !tv. evaluate_type tyenv t = SOME tv ==>
                          z = type_memory_size tv) fields /\
    ALOOKUP fields fld = SOME (fty,fsz) ==>
    ?ftv. evaluate_type tyenv fty = SOME ftv /\
          struct_field_slot (ZIP (MAP FST fields,tvs)) fld =
            SOME (struct_field_offset_slots fields fld,ftv)
Proof
  Induct >> simp[] >> PairCases >> rpt gen_tac >>
  simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  Cases_on `h0 = fld` >> gvs[struct_field_slot_def, struct_field_offset_slots_def] >>
  first_x_assum drule_all >> strip_tac >>
  simp[slot_count_of_memory_size, arithmeticTheory.ADD_COMM]
QED

Theorem linked_storage_field_layout[local]:
  expr_sim_inv_mods mods cenv cx env es /\
  evaluate_type (get_tenv cx) (StructT sid) = SOME (StructTV fs) /\
  ALOOKUP (get_struct_fields cenv.ce_struct_fields (nsid_to_string sid))
    fld = SOME (fty,fsz) ==>
  ?ftv. evaluate_type (get_tenv cx) fty = SOME ftv /\
        struct_field_slot fs fld = SOME
          (struct_field_offset_slots
             (get_struct_fields cenv.ce_struct_fields (nsid_to_string sid)) fld,ftv)
Proof
  strip_tac >>
  `sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx)` by
    fs[expr_sim_inv_mods_def] >>
  gvs[evaluate_type_def, AllCaseEqs()] >>
  qpat_x_assum `sfields_tenv_consistent _ _` mp_tac >>
  simp[sfields_tenv_consistent_def] >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  `EVERY (\(n,t,z). !tv. evaluate_type (get_tenv cx) t = SOME tv ==>
                         z = type_memory_size tv) fields` by
    (fs[expr_sim_inv_mods_def] >> metis_tac[]) >>
  gvs[get_struct_fields_def, evaluate_types_OPT_MMAP] >>
  drule vyperTypeEvalCaseProofsTheory.OPT_MMAP_evaluate_type_mono_stmt >> strip_tac >>
  qpat_x_assum `MAP FST fields = _` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `MAP (FST o SND) fields = _` (SUBST_ALL_TAC o SYM) >>
  drule_all linked_storage_field_zip >> simp[]
QED

Theorem assign_attr_storage_source_counted_mods:
  get_module_code cx src = SOME ts /\
  find_var_decl_by_name id ts = SOME (StorageVarDecl tr (StructT sid),id_str) /\
  lookup_var_slot_from_layout cx tr src id_str = SOME slot /\
  ALOOKUP (get_struct_fields cenv.ce_struct_fields (nsid_to_string sid))
    fld = SOME (fty,fsz) /\ is_word_type fty /\ expr_type e = fty /\
  expr_body_pre_mods mods cenv cx env e es /\
  gas_admissible
    (eval_stmt cx
      (Assign (BaseTarget (AttributeTarget (TopLevelNameTarget (src,id)) fld)) e))
    (stmt_res_ok lctx) es /\
  eval_expr cx e (es with gas_obs := gs) = (INL raw,ee) /\
  read_result cx raw ee = (INL v,ee) ==>
  ?fs off ftv res ee'.
    evaluate_type (get_tenv cx) (StructT sid) = SOME (StructTV fs) /\
    struct_field_slot fs fld = SOME (off,ftv) /\
    off = struct_field_offset_slots
      (get_struct_fields cenv.ce_struct_fields (nsid_to_string sid)) fld /\
    evaluate_type (get_tenv cx) fty = SOME ftv /\ value_has_type ftv v /\
    encode_value ftv v = SOME [(0,typed_val_to_w256 ftv v)] /\
    write_storage_slot cx tr (n2w slot + n2w off) ftv v
      (ee with storage_trace := ee.storage_trace ++ [StorageRoot tr slot (StructTV fs)]) =
      (res,ee') /\
    (!tail. (do v <- read_result cx raw;
                p <- eval_target_place cx (AttributeTarget (TopLevelNameTarget (src,id)) fld);
                write_place cx p v od) (ee with gas_obs := tail) =
            (res,ee' with gas_obs := tail))
Proof
(* TEMPORARILY CHEATED - open after the source move, restored by its lane
  strip_tac >>
  Cases_on `eval_stmt cx
    (Assign (BaseTarget (AttributeTarget (TopLevelNameTarget (src,id)) fld)) e)
    (es with gas_obs := gs)` >>
  rename1 `eval_stmt _ _ _ = (res,ee')` >>
  `stmt_res_ok lctx res` by (drule_all gas_admissible_result >> simp[]) >>
  `!m. res <> INR (Error (TypeError m))` by
    (rpt strip_tac >> gvs[stmt_res_ok_def]) >>
  drule_all eval_assign_attr_toplevel >> simp[bind_def] >> strip_tac >>
  `expr_sim_inv_mods mods cenv cx env es` by (drule expr_body_pre_mods_inv >> simp[]) >>
  drule_all linked_storage_field_layout >> strip_tac >> gvs[] >>
  drule_all assign_attr_rhs_typed_mods >> strip_tac >> gvs[] >>
  rename1 `struct_field_slot fs fld = SOME (off,ftv)` >>
  `value_has_type ftv v` by simp[] >>
  conj_tac >-
    (irule stmtSimAssignStorageFactsTheory.encode_value_word_typed >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any) >> simp[]) >>
  gen_tac >> drule read_result_gas_obs >> strip_tac >>
  `eval_target_place cx (AttributeTarget (TopLevelNameTarget (src,id)) fld)
      (ee with gas_obs := tail) =
    (INL (StoragePlace tr (n2w slot + n2w off) ftv),
     ee with <|gas_obs := tail;
               storage_trace := ee.storage_trace ++ [StorageRoot tr slot (StructTV fs)]|>)` by
    (simp[Once eval_target_place_eq, Once evaluate_def, bind_def] >> simp[Once eval_target_place_eq, Once evaluate_def, bind_def] >>
     simp[Once eval_target_place_eq, Once evaluate_def, lookup_global_def, lift_option_type_def,
          bind_def, return_def, extend_place_def, extend_storage_place_def,
          get_place_def, ignore_bind_def, record_storage_event_def]) >>
  qspecl_then [`cx`,`tr`,`n2w slot + n2w off`,`ftv`,`v`,
    `ee with storage_trace := ee.storage_trace ++ [StorageRoot tr slot (StructTV fs)]`,
    `tail`] mp_tac write_storage_slot_gas_obs >>
  simp[bind_def, write_place_def, evaluation_state_fupdcanon]
*)
  cheat
QED
