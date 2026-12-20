Theory exprEnvAgree
Ancestors
  runtimeDefaultCompile exprLowering exprLoweringEquations exprCallbackContracts
  exprCallBounds compileEnv vyperAST vyperContext vyperTypeCallGraph
  supportedExprs supportedExprTraverse list rich_list pair finite_map alist
  allocLimitsProps bodyExprPreFacts boolChainOpsCong boolChainOperandsSupported ctorCallFreeBoolChain
  s1PrefixBoolChainActualHistory s1PrefixSyntaxCalls targetPlaceSim
Libs
  monadsyntax

val local_update =
  ``ce with <| ce_vars := vars; ce_dynarray_capacity := cap;
              ce_var_type := tys |>``;

val reads_local = ``\id x.
  (?t. x = Name t id) \/
  (?t tgt. x = Pop t tgt /\ target_root tgt = NameTarget id)``;

val bad_builtin_arity = ``\x. case x of
    Builtin _ bt args => ~builtin_args_length_ok bt (LENGTH args)
  | TypeBuiltin _ bt _ args => ~type_builtin_args_length_ok bt (LENGTH args)
  | _ => F``;

val name_agrees = ``\ce vars tys cap id.
  FLOOKUP vars id = FLOOKUP ce.ce_vars id /\
  tys id = ce.ce_var_type id /\ cap id = ce.ce_dynarray_capacity id``;

val default_agrees = ``\ce vars tys cap callee.
  !ds. ALOOKUP ce.ce_func_defaults (nsid_to_string callee) = SOME ds ==>
    ~supported_exprs_exists
       (\x. expr_internal_call_root x \/ (^bad_builtin_arity) x) ds /\
    !id. supported_exprs_exists (^reads_local id) ds ==>
         ^name_agrees ce vars tys cap id``;

val expr_ready = ``\ce vars tys cap e.
  ~supported_expr_exists ^bad_builtin_arity e /\
  (!id. supported_expr_exists (^reads_local id) e ==>
       ^name_agrees ce vars tys cap id) /\
  EVERY (^default_agrees ce vars tys cap) (int_calls_expr e)``;

Theorem expr_env_agree_list[local]:
  EVERY (^expr_ready ce vars tys cap) es <=>
  ~supported_exprs_exists ^bad_builtin_arity es /\
  (!id. supported_exprs_exists (^reads_local id) es ==>
       ^name_agrees ce vars tys cap id) /\
  EVERY (^default_agrees ce vars tys cap) (int_calls_exprs es)
Proof
  Induct_on `es` >>
  simp[supported_expr_exists_def, int_calls_expr_def, EVERY_APPEND] >>
  metis_tac[]
QED

Theorem expr_env_agree_fields[local]:
  EVERY (^expr_ready ce vars tys cap) (MAP SND fields) <=>
  ~supported_fields_exists ^bad_builtin_arity fields /\
  (!id. supported_fields_exists (^reads_local id) fields ==>
       ^name_agrees ce vars tys cap id) /\
  EVERY (^default_agrees ce vars tys cap) (int_calls_named_exprs fields)
Proof
  Induct_on `fields` >> simp[supported_expr_exists_def, int_calls_expr_def] >>
  qx_gen_tac `named_expr` >> PairCases_on `named_expr` >>
  simp[supported_expr_exists_def, int_calls_expr_def, EVERY_APPEND] >>
  metis_tac[]
QED

Theorem expr_env_agree_target_indices[local]:
  ~supported_target_exists ^bad_builtin_arity tgt /\
  (!id. supported_target_exists (^reads_local id) tgt ==> ^name_agrees ce vars tys cap id) /\
  EVERY (^default_agrees ce vars tys cap) (int_calls_target tgt) ==>
  EVERY (^expr_ready ce vars tys cap) (target_indices tgt)
Proof
  simp[int_calls_target_indices, supported_target_exists_indices, EXISTS_MEM] >>
  simp[EVERY_MEM] >> metis_tac[]
QED

val expr_ih_tac =
  qpat_assum `!child ce' ty st. _ ==> _ ==> compile_expr _ _ child st = _` irule;

val expr_env_frames =
  [runtime_default_value_size, runtime_default_unwrap_vars,
   runtime_default_ifexp_arm_vars, runtime_default_memory_layout_vars,
   runtime_default_store_vars];

Theorem unwrap_local_update[local]:
  unwrap_value ^local_update = unwrap_value ce
Proof
  simp[FUN_EQ_THM, runtime_default_unwrap_vars]
QED

Theorem elem_size_local_update[local]:
  elem_size_in_location ^local_update loc = elem_size_in_location ce loc
Proof
  simp[FUN_EQ_THM, elem_size_in_location_def, runtime_default_value_size]
QED

Theorem materialize_local_update[local]:
  compile_materialize_vv ^local_update ty vv = compile_materialize_vv ce ty vv
Proof
  simp[compile_materialize_vv_def, runtime_default_value_size,
       runtime_default_unwrap_vars, runtime_default_store_vars]
QED

Theorem snapshot_local_update[local]:
  compile_snapshot_vv ^local_update copy vv = compile_snapshot_vv ce copy vv
Proof
  simp[compile_snapshot_vv_def, materialize_local_update, runtime_default_unwrap_vars]
QED

Theorem target_reference_local_update[local]:
  !tgt.
    (!id. target_root tgt = NameTarget id ==> ^name_agrees ce vars tys cap id) /\
    (!e ty. MEM e (target_indices tgt) ==> f ^local_update ty e = f ce ty e) ==>
    compile_target_reference f ^local_update tgt = compile_target_reference f ce tgt
Proof
  gen_tac >> measureInduct_on `base_assignment_target_size tgt` >>
  Cases_on `tgt` >>
  fs[target_root_def, target_indices_def, expr_size_def] >>
  simp[compile_target_reference_def, elem_size_local_update, lower_mapping_key_def,
       lower_value_def, unwrap_local_update]
QED

Theorem lowered_type_local_update[local,simp]:
  lowered_value_type ^local_update = lowered_value_type ce
Proof
  simp[FUN_EQ_THM] >> gen_tac >> irule lowered_value_type_frame >> simp[]
QED

Theorem can_mutate_local_update[local,simp]:
  exprs_can_mutate ^local_update = exprs_can_mutate ce
Proof
  simp[FUN_EQ_THM] >> gen_tac >> irule (List.nth (CONJUNCTS expr_can_mutate_frame, 1)) >> simp[]
QED

Theorem abi_dec_info_local_update[local,simp]:
  type_to_abi_dec_info fields ^local_update ty = type_to_abi_dec_info fields ce ty
Proof
  irule type_to_abi_dec_info_layout_cong >> simp[]
QED

Theorem type_to_abi_enc_info_local_update[local,simp]:
  !sfields ce.
    type_to_abi_enc_info sfields ^local_update = type_to_abi_enc_info sfields ce
Proof
  rewrite_tac[FUN_EQ_THM] >>
  ho_match_mp_tac type_to_abi_enc_info_ind >> rpt strip_tac >>
  once_rewrite_tac[type_to_abi_enc_info_def] >> gs[Cong MAP_CONG, runtime_default_value_size] >> rw[] >~ [`GENLIST`]
  >- (Cases_on `n` >> gs[] >> first_x_assum (qspec_then `0` mp_tac) >> gs[]) >>
  CASE_TAC >> gs[] >> irule MAP_CONG >> simp[FORALL_PROD] >>
  rpt strip_tac >> first_x_assum drule >> simp[]
QED

Theorem compile_abi_encode_value_rows_local_update[local,simp]:
  !ce dst cursor static_ofst rows.
    compile_abi_encode_value_rows ^local_update dst cursor static_ofst rows = compile_abi_encode_value_rows ce dst cursor static_ofst rows
Proof
  ho_match_mp_tac compile_abi_encode_value_rows_ind >> rpt strip_tac >>
  once_rewrite_tac[compile_abi_encode_value_rows_def] >>
  gs[unwrap_local_update, runtime_default_store_vars]
QED

Theorem compile_abi_encode_values_to_buf_local_update[local,simp]:
  !ce. compile_abi_encode_values_to_buf ^local_update = compile_abi_encode_values_to_buf ce
Proof
  rw[FUN_EQ_THM, compile_abi_encode_values_to_buf_def]
QED

Theorem compile_abi_encode_payload_local_update[local,simp]:
  !ce. compile_abi_encode_payload ^local_update = compile_abi_encode_payload ce
Proof
  rw[FUN_EQ_THM, compile_abi_encode_payload_def, unwrap_local_update]
QED

Theorem ext_args_local_update[local]:
  !es ts. (!e ty. MEM e es ==> f ^local_update ty e = g ce ty e) ==>
    compile_ext_call_args f ^local_update kws ts es = compile_ext_call_args g ce kws ts es
Proof
  Induct >> simp[compile_ext_call_args_def] >>
  Cases_on `ts` >> gs[compile_ext_call_args_def, snapshot_local_update]
QED

Theorem abi_args_local_update[local]:
  (!e ty. MEM e es ==> f ^local_update ty e = f ce ty e) ==>
    compile_abi_encode_args f ^local_update es = compile_abi_encode_args f ce es
Proof
  simp[compile_abi_encode_args_def, ext_args_local_update]
QED

Theorem concat_local_update[local]:
  !es infos. (!e ty. MEM e es ==> lower_value f ^local_update ty e = lower_value f ce ty e) ==>
    compile_concat f ^local_update es data infos off =
    compile_concat f ce es data infos off
Proof
  Induct >> simp[compile_concat_def] >> Cases_on `infos` >> simp[compile_concat_def] >>
  rename1 `p::ps` >> PairCases_on `p` >> simp[compile_concat_def]
QED

val updated_callback =
  ``\ce. (f:compile_env -> type -> expr -> compile_state -> vyper_value # compile_state) (^local_update)``;

Theorem ext_args_callback_local_update[local,simp]:
  compile_ext_call_args f ^local_update kws ts es =
  compile_ext_call_args ^updated_callback ce kws ts es
Proof
  irule ext_args_local_update >> simp[]
QED

Theorem lower_value_callback_local_update[local]:
  lower_value f ^local_update = lower_value ^updated_callback ce
Proof
  simp[FUN_EQ_THM, lower_value_def, unwrap_local_update]
QED

Theorem stage_intcall_local_update[local,simp]:
  !es flags ts.
    compile_stage_intcall_args f ^local_update es flags ts =
    compile_stage_intcall_args ^updated_callback ce es flags ts
Proof
  Induct_on `es` >> simp[compile_stage_intcall_args_def] >>
  qx_genl_tac [`arg`, `by_stack`, `arg_tys`] >>
  Cases_on `by_stack` >> Cases_on `arg_tys` >>
  simp[compile_stage_intcall_args_def, unwrap_local_update] >>
  rename1 `(flag:bool)::rest_flags` >> Cases_on `flag` >>
  simp[compile_stage_intcall_args_def, LET_THM, unwrap_local_update,
       runtime_default_value_size, runtime_default_store_vars]
QED

Theorem ext_kwargs_local_update[local,simp]:
  !es kws. compile_ext_call_kwargs f ^local_update rt kws es =
           compile_ext_call_kwargs ^updated_callback ce rt kws es
Proof
  Induct >> Cases_on `kws` >>
  simp[compile_ext_call_kwargs_def, compile_ext_call_kwarg_def, materialize_local_update,
       lower_value_callback_local_update]
QED

Theorem default_return_local_update[local,simp]:
  compile_default_return_path ^local_update = compile_default_return_path ce
Proof
  simp[FUN_EQ_THM, compile_default_return_path_def, runtime_default_store_vars]
QED

Theorem external_call_local_update[local,simp]:
  compile_external_call_kwargs ^local_update = compile_external_call_kwargs ce
Proof
  simp[FUN_EQ_THM, compile_external_call_kwargs_def, LET_THM]
QED

Theorem create_ctor_local_update[local,simp]:
  !es. compile_create_ctor_args f ^local_update es =
       compile_create_ctor_args ^updated_callback ce es
Proof
  Induct >> simp[compile_create_ctor_args_def, snapshot_local_update]
QED

Theorem create_salt_local_update[local,simp]:
  compile_create_salt f ^local_update salt = compile_create_salt ^updated_callback ce salt
Proof
  Cases_on `salt` >> simp[compile_create_salt_def, lower_value_callback_local_update]
QED

Theorem create_blueprint_args_local_update[local,simp]:
  compile_create_blueprint_args f ^local_update raw later es =
  compile_create_blueprint_args ^updated_callback ce raw later es
Proof
  Cases_on `raw` >> simp[compile_create_blueprint_args_def] >>
  simp[snapshot_local_update, unwrap_local_update]
QED

Theorem create_call_local_update[local,simp]:
  compile_create_call f ^local_update ck salted rof args =
  compile_create_call ^updated_callback ce ck salted rof args
Proof
  Cases_on `args` >- simp[compile_create_call_def] >>
  rename1 `compile_create_call _ _ _ _ _ (_::tail)` >>
  Cases_on `tail` >> Cases_on `ck` >>
  simp[compile_create_call_def, compile_raw_create_def, LET_THM,
       compile_create_snapshot_def, runtime_default_value_size, unwrap_local_update,
       lower_value_callback_local_update]
QED

Theorem local_update_without_defaults[local]:
  cenv_without_defaults ^local_update name =
  cenv_without_defaults ce name with
    <| ce_vars := vars; ce_dynarray_capacity := cap; ce_var_type := tys |>
Proof
  simp[compile_env_component_equality, cenv_without_defaults_def]
QED

Theorem multi_exprs_local_update[local]:
  !es. compile_multi_exprs f ^local_update es =
       compile_multi_exprs ^updated_callback ce es
Proof
  Induct >> simp[compile_multi_exprs_def, lower_value_callback_local_update]
QED

Theorem compile_call_local_update[local]:
  compile_call f ^local_update rt ty target args dflt st =
  compile_call ^updated_callback ce rt ty target args dflt st
Proof
  Cases_on `target` >>
  simp[compile_call_def, LET_THM, local_update_without_defaults, omitted_defaults_def,
       runtime_default_value_size, ext_args_local_update, lower_value_callback_local_update,
       multi_exprs_local_update]
  >~ [`ExtCall _ _ _ _`] >-
    (rename1 `ExtCall _ _ signature _` >> PairCases_on `signature` >>
     simp[compile_call_def, LET_THM, runtime_default_value_size, lower_value_callback_local_update] >>
     Cases_on `args` >> simp[])
  >> rpt (BasicProvers.TOP_CASE_TAC >> simp[])
QED

Theorem compile_call_default_ret[local]:
  compile_call f ce rt ty target args (dflt:expr option) st =
  compile_call f ce rt ty target args (NONE:expr option) st
Proof
  Cases_on `target` >> simp[compile_call_def] >>
  rename1 `ExtCall _ _ signature _` >> PairCases_on `signature` >>
  simp[compile_call_def]
QED

Theorem raw_topics_ready[local]:
  ^expr_ready ce vars tys cap e ==>
  EVERY (^expr_ready ce vars tys cap) (raw_log_topic_exprs e)
Proof
  Cases_on `e` >> simp[raw_log_topic_exprs_def] >>
  rename1 `Builtin ann bi es` >> Cases_on `bi` >>
  simp[raw_log_topic_exprs_def, BETA_RULE expr_env_agree_list,
       supported_expr_exists_def, int_calls_expr_def]
QED

Theorem bool_operands_ready[local]:
  ^expr_ready ce vars tys cap e ==>
  EVERY (^expr_ready ce vars tys cap) (bool_chain_operands d n e)
Proof
  BETA_TAC >> strip_tac >>
  drule bool_chain_operands_calls >> strip_tac >>
  `EVERY (\x. ~supported_expr_exists ^bad_builtin_arity x)
     (bool_chain_operands d n e)` by (irule bool_chain_operands_supported >> simp[]) >>
  simp[EVERY_MEM] >> rpt gen_tac >> strip_tac >>
  conj_tac >- (fs[EVERY_MEM] >> res_tac) >>
  conj_tac
  >- (qx_gen_tac `id` >>
      Cases_on `supported_expr_exists
        (\x. (?t. x = Name t id) \/
             (?t tgt. x = Pop t tgt /\ target_root tgt = NameTarget id)) e` >> fs[] >>
      qpat_assum `~supported_expr_exists
        (\x. (?t. x = Name t id) \/
             (?t tgt. x = Pop t tgt /\ target_root tgt = NameTarget id)) e`
        (mp_tac o INST [``k:num`` |-> ``n:num``] o MATCH_MP bool_chain_operands_supported) >>
      simp[EVERY_MEM]) >>
  fs[EVERY_MEM] >>
  qpat_assum `!k b a. MEM a (bool_chain_operands b k _) ==> _`
    (qspecl_then [`n`, `d`, `e'`] mp_tac) >> simp[]
QED

Theorem omitted_defaults_ready[local]:
  ^default_agrees ce vars tys cap callee /\
  MEM e (omitted_defaults ce (nsid_to_string callee) n) ==>
  ^expr_ready (cenv_without_defaults ce (nsid_to_string callee)) vars tys cap e
Proof
  BETA_TAC >>
  simp[omitted_defaults_def, cenv_without_defaults_def, LET_THM] >>
  Cases_on `ALOOKUP ce.ce_func_defaults (nsid_to_string callee)` >>
  simp[supported_expr_exists_disj] >> strip_tac >>
  drule MEM_DROP_IMP >> strip_tac >>
  fs[supported_exprs_exists_every, EXISTS_MEM] >>
  `int_calls_expr e = []` by
    (irule (CONJUNCT1 no_internal_call_int_calls) >>
     metis_tac[]) >>
  simp[supported_expr_exists_disj] >> rpt strip_tac >> res_tac >> fs[] >> metis_tac[]
QED

Theorem compile_expr_env_agree_mutual:
  (!ce ty e st. ^expr_ready ce vars tys cap e ==>
    compile_expr ^local_update ty e st = compile_expr ce ty e st) /\
  (!ce rt ty bi args st.
    builtin_args_length_ok bi (LENGTH args) /\
    EVERY (^expr_ready ce vars tys cap) args ==>
    compile_builtin_dispatch ^local_update rt ty bi args st =
      compile_builtin_dispatch ce rt ty bi args st) /\
  (!ce vt ty tb rt args st.
    type_builtin_args_length_ok tb (LENGTH args) /\
    EVERY (^expr_ready ce vars tys cap) args ==>
    compile_type_builtin_dispatch ^local_update vt ty tb rt args st =
      compile_type_builtin_dispatch ce vt ty tb rt args st)
Proof
  ho_match_mp_tac compile_expr_raw_ind >> rpt conj_tac >>
  rpt gen_tac >> DISCH_TAC >>
  once_rewrite_tac[compile_expr_raw_def] >>
  simp[runtime_default_compile_defaults_size, SF ETA_ss] >>
  rpt (disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))
  >~ [`compile_expr_body`] >- suspend "expr"
  >~ [`compile_builtin_dispatch_body`] >- suspend "builtin"
  >> suspend "type_builtin"
QED

Resume compile_expr_env_agree_mutual[expr]:
  Cases_on `e`
  >~ [`compile_expr_body _ _ _ _ _ (Builtin _ _ _) _`] >- suspend "expr_builtin"
  >~ [`compile_expr_body _ _ _ _ _ (TypeBuiltin _ _ _ _) _`] >- suspend "expr_type"
  >~ [`compile_expr_body _ _ _ _ _ (StructLit _ _ _) _`] >- suspend "expr_struct"
  >~ [`compile_expr_body _ _ _ _ _ (IfExp _ _ _ _) _`] >- suspend "expr_if"
  >~ [`compile_expr_body _ _ _ _ _ (Subscript _ _ _) _`] >- suspend "expr_subscript"
  >~ [`compile_expr_body _ _ _ _ _ (Attribute _ _ _) _`] >- suspend "expr_attribute"
  >~ [`compile_expr_body _ _ _ _ _ (Pop _ _) _`] >- suspend "expr_pop"
  >~ [`compile_expr_body _ _ _ _ _ (Call _ _ _ _) _`] >- suspend "expr_call"
  >~ [`compile_expr_body _ _ _ _ _ (Name _ _) _`] >-
    (fs[supported_expr_exists_def] >>
     once_rewrite_tac[compile_expr_body_def] >> simp[compile_name_vv_def, expr_type_def]) >>
  once_rewrite_tac[compile_expr_body_def] >> simp[expr_type_def]
QED

Resume compile_expr_env_agree_mutual[expr_type]:
  once_rewrite_tac[compile_expr_body_def] >>
  fs[expr_type_def, type_child_callback_def, expr_size_def,
     supported_expr_exists_def, int_calls_expr_def, runtime_default_compile_defaults_size] >>
  qpat_assum `!args ce' vt ty tb rt st. _ ==> _ ==> compile_type_builtin_dispatch _ _ _ _ _ _ _ = _` irule >>
  simp[BETA_RULE expr_env_agree_list]
QED

Resume compile_expr_env_agree_mutual[expr_if]:
  rename1 `IfExp ann cond yes no` >>
  fs[supported_expr_exists_def, int_calls_expr_def, EVERY_APPEND] >>
  `!e ty st. e IN {cond;yes;no} ==>
     compile_expr ^local_update ty e st = compile_expr ce ty e st` by
    (simp[] >> rpt gen_tac >>
     disch_then (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
     expr_ih_tac >> simp[expr_size_def] >> metis_tac[]) >>
  once_rewrite_tac[compile_expr_body_def] >>
  simp (expr_env_frames @
    [expr_type_def, expr_child_callback_def, runtime_default_compile_defaults_size,
     expr_size_def, ifexp_arm_refs_def, lower_value_def, comp_bind_def, LET_THM])
QED

Resume compile_expr_env_agree_mutual[expr_attribute]:
  rename1 `Attribute ann base_e field_name` >>
  fs[supported_expr_exists_def, int_calls_expr_def] >>
  `!ty st. compile_expr ^local_update ty base_e st = compile_expr ce ty base_e st` by
    (rpt gen_tac >> expr_ih_tac >> simp[expr_size_def]) >>
  once_rewrite_tac[compile_expr_body_def] >>
  simp[expr_type_def, compile_attribute_child_call, runtime_default_compile_defaults_size,
       compile_attribute_def, comp_bind_def, SF ETA_ss]
QED

Resume compile_expr_env_agree_mutual[expr_subscript]:
  rename1 `Subscript ann base_e idx_e` >>
  fs[supported_expr_exists_def, int_calls_expr_def, EVERY_APPEND] >>
  `!e ty st. e IN {base_e;idx_e} ==>
     compile_expr ^local_update ty e st = compile_expr ce ty e st` by
    (simp[] >> rpt gen_tac >> disch_then (DISJ_CASES_THEN SUBST1_TAC) >>
     expr_ih_tac >> simp[expr_size_def] >> metis_tac[]) >>
  `!e ty. e IN {base_e;idx_e} ==>
     expr_child_callback (cenv_defaults_size ce + expr_size (Subscript ann base_e idx_e))
       compile_expr ^local_update ty e =
     expr_child_callback (cenv_defaults_size ce + expr_size (Subscript ann base_e idx_e))
       compile_expr ce ty e` by
    (simp[FUN_EQ_THM, expr_child_callback_def, runtime_default_compile_defaults_size] >>
     metis_tac[]) >>
  once_rewrite_tac[compile_expr_body_def] >>
  fs (expr_env_frames @
    [expr_type_def, expr_size_def, unwrap_local_update, compile_subscript_def, copies_subscript_base_def, snapshot_local_update,
     elem_size_local_update, lower_mapping_key_def, lower_value_def,
     runtime_default_compile_defaults_size, SF ETA_ss, LET_THM])
QED

Resume compile_expr_env_agree_mutual[expr_struct]:
  rename1 `StructLit ann struct_id fields` >>
  fs[supported_expr_exists_def, int_calls_expr_def] >>
  `EVERY (^expr_ready ce vars tys cap) (MAP SND fields)` by
    simp[BETA_RULE expr_env_agree_fields] >>
  `!name e st. MEM (name,e) fields ==>
     expr_child_callback (cenv_defaults_size ce + expr_size (StructLit ann struct_id fields))
       compile_expr ^local_update (expr_type e) e st =
     expr_child_callback (cenv_defaults_size ce + expr_size (StructLit ann struct_id fields))
       compile_expr ce (expr_type e) e st` by
    (rpt strip_tac >>
     qpat_assum `EVERY _ (MAP SND fields)` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then (qspec_then `e:expr` mp_tac) >>
     impl_tac >- (simp[MEM_MAP] >> qexists_tac `(name,e)` >> simp[]) >>
     strip_tac >>
     `expr_size e < expr_size (StructLit ann struct_id fields)` by
       metis_tac[expr_struct_field_bound] >>
     fs[expr_child_callback_def, runtime_default_compile_defaults_size, expr_size_def] >>
     expr_ih_tac >> fs[EVERY_MEM] >>
     rpt strip_tac >> res_tac) >>
  qmatch_asmsub_abbrev_tac `expr_child_callback lim compile_expr` >>
  `!buf. compile_struct_lit (expr_child_callback lim compile_expr)
          ^local_update (StructT struct_id) fields buf 0 =
         compile_struct_lit (expr_child_callback lim compile_expr)
          ce (StructT struct_id) fields buf 0` by
    (gen_tac >> irule runtime_default_struct_vars >> first_assum ACCEPT_TAC) >>
  once_rewrite_tac[compile_expr_body_def] >>
  fs[expr_type_def, expr_size_def, runtime_default_compile_defaults_size, LET_THM, SF ETA_ss]
QED

Resume compile_expr_env_agree_mutual[expr_builtin]:
  rename1 `Builtin ann bi args` >>
  fs[supported_expr_exists_def, int_calls_expr_def, expr_size_def] >>
  Cases_on `(?at a bt b mt m. bi = AddMod /\ args = [Name at a; Name bt b; Name mt m]) \/
            (?at a bt b mt m. bi = MulMod /\ args = [Name at a; Name bt b; Name mt m]) \/
            (?at a bt b. bi = PowMod256 /\ args = [Name at a; Name bt b])`
  >- (qpat_x_assum `_ \/ _` strip_assume_tac >>
      gvs[supported_expr_exists_def, compile_expr_body_def, expr_type_def,
          compile_addmod_names_def, compile_mulmod_names_def, compile_powmod256_names_def] >>
      simp[compile_name_vv_def, runtime_default_unwrap_vars]) >>
  fs[compile_expr_body_builtin_default, builtin_child_callback_def,
     runtime_default_compile_defaults_size] >>
  qpat_assum `!args ce' rt ty bi st. _ ==> _ ==> compile_builtin_dispatch _ _ _ _ _ _ = _`
    irule >>
  simp[BETA_RULE expr_env_agree_list]
QED

Resume compile_expr_env_agree_mutual[expr_pop]:
  rename1 `Pop ann tgt` >>
  fs[supported_expr_exists_def, int_calls_expr_def] >>
  `EVERY (^expr_ready ce vars tys cap) (target_indices tgt)` by
    (BETA_TAC >> irule (BETA_RULE expr_env_agree_target_indices) >> simp[] >> metis_tac[]) >>
  `!e ty st. MEM e (target_indices tgt) ==>
     compile_expr ^local_update ty e st = compile_expr ce ty e st` by
    (rpt strip_tac >> drule target_indices_size >> strip_tac >>
     expr_ih_tac >> fs[expr_size_def, EVERY_MEM] >>
     rpt strip_tac >> res_tac >> fs[]) >>
  once_rewrite_tac[compile_expr_body_def] >>
  simp[expr_type_def, compile_get_target_ptr_def, elem_size_local_update, LET_THM,
       runtime_default_compile_defaults_size, SF ETA_ss] >>
  qmatch_goalsub_abbrev_tac `expr_child_callback lim compile_expr` >>
  `compile_target_reference (expr_child_callback lim compile_expr) ^local_update tgt =
   compile_target_reference (expr_child_callback lim compile_expr) ce tgt` by
    (irule target_reference_local_update >>
     simp[FUN_EQ_THM, expr_child_callback_def, runtime_default_compile_defaults_size] >>
     metis_tac[]) >>
  simp[]
QED

Resume compile_expr_env_agree_mutual[expr_call]:
  rename1 `Call ann target args dflt` >>
  `EVERY (^expr_ready ce vars tys cap) args` by
    (Cases_on `target` >>
     fs[BETA_RULE expr_env_agree_list, supported_expr_exists_def, int_calls_expr_def,
        EVERY_APPEND] >> metis_tac[]) >>
  once_rewrite_tac[compile_expr_body_def] >>
  simp[expr_type_def, runtime_default_compile_defaults_size, SF ETA_ss] >>
  qmatch_goalsub_abbrev_tac `expr_child_callback lim compile_expr` >>
  qabbrev_tac `f = expr_child_callback lim compile_expr` >>
  simp[compile_call_local_update, compile_call_default_ret] >>
  irule compile_call_callback_contract >>
  simp[expr_callbacks_agree_def] >> conj_tac
  >- (rpt strip_tac >> gvs[] >>
      drule omitted_default_bound >> strip_tac >>
      `^default_agrees ce vars tys cap id` by
        fs[int_calls_expr_def, EVERY_APPEND] >>
      `^expr_ready (cenv_without_defaults ce (nsid_to_string id)) vars tys cap e` by
        (BETA_TAC >> irule (BETA_RULE omitted_defaults_ready) >> fs[] >>
         qexists_tac `LENGTH args` >> simp[]) >>
      simp[Abbr `f`, Abbr `lim`, expr_child_callback_def,
           runtime_default_compile_defaults_size] >>
      expr_ih_tac >> fs[]) >>
  rpt strip_tac >>
  `expr_size e < expr_size (Call ann target args dflt)` by
    (irule call_callback_child_bound >>
     Cases_on `dflt` >> fs[call_callback_children_def]) >>
  `EVERY (^expr_ready ce vars tys cap) (call_callback_children args NONE)` by
    (fs[call_callback_children_def, EVERY_APPEND, EVERY_FLAT, EVERY_MAP] >>
     irule EVERY_MONOTONIC >> goal_assum (drule_at Any) >>
     simp[BETA_RULE raw_topics_ready]) >>
  `^expr_ready ce vars tys cap e` by
    (qpat_assum `EVERY _ (call_callback_children _ _)`
       (qspec_then `e` mp_tac o ONCE_REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
  simp[Abbr `f`, Abbr `lim`, expr_child_callback_def,
       runtime_default_compile_defaults_size] >>
  expr_ih_tac >> fs[]
QED

val dispatch_callbacks_tac =
  fs[Excl "expr_child_callback_def"] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  qabbrev_tac `lim = cenv_defaults_size ce + list_size expr_size args` >>
  `!e ty. expr_size e < list_size expr_size args /\ ^expr_ready ce vars tys cap e ==>
     expr_child_callback lim compile_expr ^local_update ty e =
     expr_child_callback lim compile_expr ce ty e` by
    (rpt strip_tac >>
     simp[FUN_EQ_THM, expr_child_callback_def, runtime_default_compile_defaults_size, Abbr `lim`] >>
     gen_tac >> expr_ih_tac >> simp[] >> metis_tac[]) >>
  `!e ty. MEM e args ==>
     expr_child_callback lim compile_expr ^local_update ty e =
     expr_child_callback lim compile_expr ce ty e` by
    (rpt strip_tac >> drule expr_list_member_bound >> strip_tac >>
     simp[FUN_EQ_THM, expr_child_callback_def, runtime_default_compile_defaults_size, Abbr `lim`] >>
     gen_tac >> expr_ih_tac >> fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> fs[]) >>
  `!e ty. MEM e args ==>
     lower_value (expr_child_callback lim compile_expr) ^local_update ty e =
     lower_value (expr_child_callback lim compile_expr) ce ty e` by
    (rpt strip_tac >> simp[lower_value_def, unwrap_local_update]);

Resume compile_expr_env_agree_mutual[type_builtin]:
  dispatch_callbacks_tac >>
  Cases_on `tb` >>
  fs[type_builtin_args_length_ok_def, LENGTH_EQ_NUM_compute, Excl "expr_child_callback_def"] >>
  asm_simp_tac (srw_ss()) [compile_type_builtin_dispatch_body_def, LET_THM,
    runtime_default_value_size, unwrap_local_update, abi_args_local_update,
    Excl "expr_child_callback_def"]
QED

Resume compile_expr_env_agree_mutual[builtin]:
  dispatch_callbacks_tac >>
  qpat_x_assum `!e ce' ty st. _ ==> _ ==> compile_expr _ _ e st = _` kall_tac >>
  Cases_on `bi` >>
  qpat_x_assum `builtin_args_length_ok _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [builtin_args_length_ok_def, LENGTH_EQ_NUM_compute]) >>
  asm_simp_tac (srw_ss()) [compile_builtin_dispatch_body_def, LET_THM,
    runtime_default_value_size, unwrap_local_update, runtime_default_builtin_env_vars,
    runtime_default_acc_vars, concat_local_update, Excl "expr_child_callback_def"] >>
  fs[Excl "expr_child_callback_def"]
  >~ [`extcode_addr_expr`] >-
    (IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[] >>
     qpat_assum `is_extcode _` (strip_assume_tac o REWRITE_RULE [is_extcode_characterization]) >>
     gvs[extcode_addr_expr_def, supported_expr_exists_def, int_calls_expr_def,
         lower_value_def, unwrap_local_update, Excl "expr_child_callback_def"] >>
     `expr_size addr < list_size expr_size [Builtin ann (Acc Code) [addr];h';h'']`
       by simp[expr_size_def, list_size_def] >>
     fs[Excl "expr_child_callback_def"])
  >~ [`compile_bool_chain_ops`] >-
    (rename1 `bool_chain_operands d (n - 1) arg` >>
     `EVERY (^expr_ready ce vars tys cap) (bool_chain_operands d (n - 1) arg)`
       by (BETA_TAC >> irule (BETA_RULE bool_operands_ready) >> simp[]) >>
     `!r exit. compile_bool_chain_ops (expr_child_callback lim compile_expr)
       ^local_update d r exit (bool_chain_operands d (n - 1) arg) =
       compile_bool_chain_ops (expr_child_callback lim compile_expr)
       ce d r exit (bool_chain_operands d (n - 1) arg)` by
       (rpt gen_tac >> irule compile_bool_chain_ops_lower_value_cong >>
        rpt strip_tac >>
        drule bool_chain_operand_size >> strip_tac >>
        `expr_size e < list_size expr_size [arg]` by simp[list_size_def] >>
        qpat_assum `EVERY _ (bool_chain_operands _ _ _)`
          (qspec_then `e` mp_tac o ONCE_REWRITE_RULE [EVERY_MEM]) >>
        qpat_assum `!e ty. _ /\ _ ==> expr_child_callback _ _ _ _ e = _`
          (qspecl_then [`e`, `BaseT BoolT`] mp_tac) >>
        simp[lower_value_def, unwrap_local_update, list_size_def,
             Excl "expr_child_callback_def"]) >>
     simp[Excl "expr_child_callback_def"])
  >~ [`compile_make_tuple`] >-
    (`type_memory_bytes ^local_update = type_memory_bytes ce` by
       simp[FUN_EQ_THM, runtime_default_value_size] >>
     BasicProvers.TOP_CASE_TAC >>
     simp[compile_make_array_def, comp_bind_def, comp_ignore_bind_def,
          runtime_default_make_array_vars, runtime_default_make_tuple_vars,
          runtime_default_value_size, Excl "expr_child_callback_def"])
  >> IF_CASES_TAC >> simp[Excl "expr_child_callback_def"] >>
  Cases_on `h'` >> simp[Excl "expr_child_callback_def"] >>
  rename1 `Builtin ann bi es` >> Cases_on `bi` >>
  simp[Excl "expr_child_callback_def"] >>
  rename1 `Builtin ann (MakeArray elem bound) es` >>
  `EVERY (^expr_ready ce vars tys cap) es` by
    fs[BETA_RULE expr_env_agree_list, supported_expr_exists_def, int_calls_expr_def,
       Excl "expr_child_callback_def"] >>
  `compile_multi_exprs (expr_child_callback lim compile_expr) ^local_update es =
    compile_multi_exprs (expr_child_callback lim compile_expr) ce es` by
    (irule runtime_default_multi_exprs_vars >> rpt strip_tac >>
     drule expr_list_member_bound >> strip_tac >>
     qpat_assum `EVERY _ es` (qspec_then `e` mp_tac o ONCE_REWRITE_RULE [EVERY_MEM]) >>
     qpat_assum `!e ty. _ /\ _ ==> expr_child_callback _ _ _ _ e = _`
       (qspecl_then [`e`, `expr_type e`] mp_tac) >>
     simp[expr_size_def, Excl "expr_child_callback_def"]) >>
  simp[Excl "expr_child_callback_def"]
QED

Finalise compile_expr_env_agree_mutual[local]

Theorem compile_expr_env_agree:
  !ce vars tys cap ty e.
    ~supported_expr_exists
       (\x. case x of
              Builtin _ bt args => ~builtin_args_length_ok bt (LENGTH args)
            | TypeBuiltin _ bt _ args =>
                ~type_builtin_args_length_ok bt (LENGTH args)
            | _ => F) e /\
    (!id. supported_expr_exists
            (\x. (?t. x = Name t id) \/
                 (?t tgt. x = Pop t tgt /\ target_root tgt = NameTarget id)) e ==>
          FLOOKUP vars id = FLOOKUP ce.ce_vars id /\
          tys id = ce.ce_var_type id /\ cap id = ce.ce_dynarray_capacity id) /\
    (!callee ds.
       MEM callee (int_calls_expr e) /\
       ALOOKUP ce.ce_func_defaults (nsid_to_string callee) = SOME ds ==>
       ~supported_exprs_exists
          (\x. expr_internal_call_root x \/
               case x of
                 Builtin _ bt args => ~builtin_args_length_ok bt (LENGTH args)
               | TypeBuiltin _ bt _ args =>
                   ~type_builtin_args_length_ok bt (LENGTH args)
               | _ => F) ds /\
       !id. supported_exprs_exists
              (\x. (?t. x = Name t id) \/
                   (?t tgt. x = Pop t tgt /\ target_root tgt = NameTarget id)) ds ==>
            FLOOKUP vars id = FLOOKUP ce.ce_vars id /\
            tys id = ce.ce_var_type id /\ cap id = ce.ce_dynarray_capacity id) ==>
    compile_expr
      (ce with <| ce_vars := vars; ce_var_type := tys;
                  ce_dynarray_capacity := cap |>) ty e =
    compile_expr ce ty e
Proof
  simp[FUN_EQ_THM] >> rpt strip_tac >>
  irule (CONJUNCT1 compile_expr_env_agree_mutual) >>
  simp[EVERY_MEM] >> metis_tac[]
QED
