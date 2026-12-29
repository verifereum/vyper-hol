Theory o2M2vReturnBoundHeadersScratch
Ancestors
  externalReturnBufferedMetadata abiTypeBoundProps vyperABI vyperTypeValues
  vyperValue list arithmetic
  exprSimAbiEncodePlanTranslation abiEncoderProps abiTupleValueEncoding
  retAbiPlanProps sourceAbiShape abiCallerTupleLayout vyperTypeSystem
  compileUnit compileVyper linkedReturnAbiLayout
  loweringInvokeIndex externalReturnSupport linkedGroupedDefaultSource
  defaultDispatchModsGetter vyperImportRefsProps vyperTypeContract alist
  runtimePeakScopedSuppliersScratch[qualified]

val _ = Parse.hide "body";

Theorem dynamic_return_abi_list_lower[local]:
  !ts. vyper_any_dynamic tenv ts /\
       (!t. MEM t ts /\ vyper_is_dynamic tenv t ==>
            lower <= vyper_abi_size_bound tenv t) ==>
       32 + lower <= vyper_abi_size_bound_list tenv ts
Proof
  Induct >> simp[vyper_is_dynamic_def, vyper_abi_size_bound_def] >>
  rpt strip_tac >> Cases_on `vyper_is_dynamic tenv h` >> gvs[]
  >- (qpat_x_assum `!t. _` (qspec_then `h` mp_tac) >>
      simp[] >> decide_tac) >>
  res_tac >> decide_tac
QED

Theorem dynamic_return_abi_type_lower[local]:
  evaluate_type tenv ty = SOME tv /\ vyper_is_dynamic tenv ty ==>
  32 <= vyper_abi_size_bound tenv ty
Proof
  Cases_on `ty` >> simp[vyper_is_dynamic_def, vyper_abi_size_bound_def]
  >~ [`BaseT bt`]
  >- (Cases_on `bt` >> simp[vyper_is_dynamic_def, vyper_abi_size_bound_def] >>
      Cases_on `b` >> simp[vyper_is_dynamic_def, vyper_abi_size_bound_def])
  >~ [`ArrayT t bd`]
  >- (Cases_on `bd` >> simp[vyper_is_dynamic_def, vyper_abi_size_bound_def] >>
      fs[Once evaluate_type_def, AllCaseEqs()] >>
      rpt strip_tac >>
      `32 = 1 * 32` by simp[] >>
      pop_assum (fn th => CONV_TAC (LAND_CONV (REWR_CONV th))) >>
      irule LESS_MONO_MULT2 >> decide_tac)
  >~ [`FLOOKUP _ _`]
  >- (strip_tac >> Cases_on `FLOOKUP tenv p` >> fs[] >>
      rename1 `FLOOKUP tenv p = SOME args` >> Cases_on `args` >> fs[] >>
      irule (SIMP_RULE arith_ss []
        (Q.INST [`lower` |-> `0`] dynamic_return_abi_list_lower)) >> simp[]) >>
  rpt strip_tac >>
  irule (SIMP_RULE arith_ss []
    (Q.INST [`lower` |-> `0`] dynamic_return_abi_list_lower)) >> simp[]
QED

Theorem o2_dynamic_return_buffer_bound:
  !tenv ce ty tv.
    sfields_tenv_consistent ce.ce_struct_fields tenv /\
    evaluate_type tenv ty = SOME tv /\
    is_abi_dynamic ce.ce_struct_fields ty ==>
    32 <= vyper_abi_size_bound tenv ty /\
    64 <= (update_cenv_ret_abi ce ty).ce_max_return_size
Proof
  rpt strip_tac >>
  drule_all abi_props_vyper_typed >> strip_tac >>
  `vyper_is_dynamic tenv ty` by fs[] >>
  `32 <= vyper_abi_size_bound tenv ty` by
    metis_tac[dynamic_return_abi_type_lower] >>
  simp[return_source_abi_fields] >>
  Cases_on `needs_external_call_wrap ty` >> simp[]
  >- (`abi_size_bound ce.ce_struct_fields (TupleT [ty]) =
       vyper_abi_size_bound tenv (TupleT [ty])` by
        (irule abi_size_bound_tuple_typed >> simp[]) >>
      simp[vyper_abi_size_bound_def] >> decide_tac) >>
  `?ts. ty = TupleT ts` by
    (Cases_on `ty` >> fs[needs_external_call_wrap_def]) >>
  gvs[vyper_is_dynamic_def, vyper_abi_size_bound_def] >>
  drule evaluate_type_TupleT_cases >> strip_tac >>
  `!t. MEM t ts ==> ?v. evaluate_type tenv t = SOME v` by
    (rpt strip_tac >>
     mp_tac (Q.ISPECL [`ts : type list`, `tvs : type_value list`,
       `\t v. evaluate_type tenv t = SOME v`, `t : type`] LIST_REL_MEM_IMP) >>
     simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`lower` |-> `32`] dynamic_return_abi_list_lower) >>
  disch_then (qspec_then `ts` mp_tac) >>
  simp[] >> disch_then irule >>
  metis_tac[dynamic_return_abi_type_lower]
QED

Theorem o2_static_encoder_copy_length:
  !tenv ce ty.
    assignable_type tenv ty /\
    sfields_tenv_consistent ce.ce_struct_fields tenv /\
    (!t v. evaluate_type tenv t = SOME v ==>
       type_memory_bytes ce t = type_memory_size v) /\
    ~is_abi_dynamic ce.ce_struct_fields ty ==>
    type_to_abi_enc_info ce.ce_struct_fields ce ty =
      AbiCopy (type_memory_bytes ce ty) /\
    type_memory_bytes ce ty = abi_size_bound ce.ce_struct_fields ty
Proof
  rpt strip_tac >>
  `?tv. evaluate_type tenv ty = SOME tv` by
    metis_tac[assignable_type_well_formed, well_formed_type_def, optionTheory.IS_SOME_EXISTS] >>
  drule_all abi_props_vyper_typed >> strip_tac >>
  `~vyper_is_dynamic tenv ty` by fs[] >>
  `~is_dynamic (vyper_to_abi_type tenv ty)` by
    simp[cj 1 source_abi_dynamic_shape] >>
  `type_memory_bytes ce ty = type_memory_size tv` by metis_tac[]
  >>~- ([`type_to_abi_enc_info _ _ _ = AbiCopy _`],
      `abi_enc_plan tenv ty (type_to_abi_enc_info ce.ce_struct_fields ce ty)` by
        metis_tac[abi_encode_translated_plan, finite_mapTheory.SUBMAP_REFL] >>
      qpat_x_assum `abi_enc_plan _ _ _` mp_tac >>
      simp[Once abi_enc_plan_cases] >> strip_tac >>
      gvs[source_abi_dynamic_shape, vyper_is_dynamic_def] >>
      `type_to_abi_enc_info ce.ce_struct_fields ce ty = AbiCopy 32` by
        metis_tac[abi_word_metadata] >>
      gvs[]) >>
  drule_all (cj 1 vyper_to_abi_static_length) >> strip_tac >>
  drule_all abi_caller_static_memory >> strip_tac >> metis_tac[]
QED

Theorem runtime_return_environment_fields[local]:
  start_env.ce_max_return_size = 0 /\
  ce = (update_cenv_nonreentrant
        (if ret = NoneT then start_env else update_cenv_ret_abi start_env ret)
        nr key ut iv with ce_target := target) ==>
  (ret = NoneT ==> ce.ce_max_return_size = 0) /\
  (ret <> NoneT ==>
     ce.ce_max_return_size = (update_cenv_ret_abi ce ret).ce_max_return_size /\
     ce.ce_ret_enc_info = (update_cenv_ret_abi ce ret).ce_ret_enc_info)
Proof
  strip_tac >> Cases_on `ret = NoneT`
  >- gvs[update_cenv_nonreentrant_def] >>
  `ce.ce_struct_fields = start_env.ce_struct_fields` by
    fs[update_cenv_nonreentrant_def, update_cenv_ret_abi_def] >>
  `(update_cenv_ret_abi start_env ret).ce_max_return_size =
       (update_cenv_ret_abi ce ret).ce_max_return_size /\
     (update_cenv_ret_abi start_env ret).ce_ret_enc_info =
       (update_cenv_ret_abi ce ret).ce_ret_enc_info` by
    (qpat_x_assum `ce = _` kall_tac >> simp[return_source_abi_fields] >>
     rpt strip_tac >> irule type_to_abi_enc_info_struct_fields >> simp[]) >>
  gvs[update_cenv_nonreentrant_def]
QED

Theorem o2_runtime_package_return_tie:
  (!mods exps rp unit exts ints fb ctor imp_ctors
    src mut nr rr name args dflts ret fbody
    lbl cenv pos_args min_cds is_payable nr' nkey ut iv body rt.
     lower_vyper_runtime_unit_mods mods exps rp = SOME unit /\
     classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
     MEM (src,(mut,nr,rr,name,args,dflts,ret,fbody)) exts /\
     set_external_package_target rp.rpol_target
       (package_external_fn_unit mods T (K global_nonreentrant_slot)
         (src,(mut,nr,rr,name,args,dflts,ret,fbody))) =
       (lbl,cenv,pos_args,min_cds,is_payable,nr',nkey,ut,iv,body,rt) ==>
     (stmts_valued_return body /\ ~cenv.ce_raw_return /\ ~is_word_type ret ==>
        cenv.ce_max_return_size < 2 ** 64) /\
     (ret = NoneT ==> cenv.ce_max_return_size = 0) /\
     (ret <> NoneT ==>
        cenv.ce_max_return_size = (update_cenv_ret_abi cenv ret).ce_max_return_size /\
        cenv.ce_ret_enc_info = (update_cenv_ret_abi cenv ret).ce_ret_enc_info) /\
     (!common entries specs offset.
        package_external_group_unit mods rp.rpol_target T
          (K global_nonreentrant_slot)
          (src,(mut,nr,rr,name,args,dflts,ret,fbody)) =
          ExternalDefaults common entries specs offset ==>
        common.ec_env = cenv)) /\
  (!mods exps rp unit exts ints fb ctor imp_ctors
    src mut nr rr name args dflts ret fbody
    cenv is_payable nr' nkey ut iv body rt.
     lower_vyper_runtime_unit_mods mods exps rp = SOME unit /\
     classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
     fb = SOME (src,(mut,nr,rr,name,args,dflts,ret,fbody)) /\
     set_fallback_package_target rp.rpol_target
       (package_fallback_fn_unit mods T (K global_nonreentrant_slot)
         (SOME (src,(mut,nr,rr,name,args,dflts,ret,fbody)))) =
       SOME (cenv,is_payable,nr',nkey,ut,iv,body,rt) ==>
     (stmts_valued_return body /\ ~cenv.ce_raw_return /\ ~is_word_type ret ==>
        cenv.ce_max_return_size < 2 ** 64) /\
     (ret = NoneT ==> cenv.ce_max_return_size = 0) /\
     (ret <> NoneT ==>
        cenv.ce_max_return_size = (update_cenv_ret_abi cenv ret).ce_max_return_size /\
        cenv.ce_ret_enc_info = (update_cenv_ret_abi cenv ret).ce_ret_enc_info))
Proof
  conj_tac >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `start_env =
    build_compile_env_unit mods src External mut name args ret fbody T
      with ce_raw_return := rr` >>
  `start_env.ce_max_return_size = 0` by
    simp[Abbr `start_env`, build_compile_env_unit_def, pairTheory.ELIM_UNCURRY]
  >| [(`!common entries specs offset.
          package_external_group_unit mods rp.rpol_target T
            (K global_nonreentrant_slot)
            (src,(mut,nr,rr,name,args,dflts,ret,fbody)) =
            ExternalDefaults common entries specs offset ==>
          common.ec_env = cenv` by
        (Cases_on `NULL dflts` >> fs[package_external_group_unit_def]) >>
      asm_rewrite_tac[] >>
      `external_return_buffer_ok
         (lbl,cenv,pos_args,min_cds,is_payable,nr',nkey,ut,iv,body,rt)` by
        (qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = _` mp_tac >>
         simp[lower_vyper_runtime_unit_mods_def, AllCaseEqs(),
              EVERY_MEM, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
      `cenv = (update_cenv_nonreentrant
          (if ret = NoneT then start_env else update_cenv_ret_abi start_env ret)
          nr global_nonreentrant_slot T (mut = View)
            with ce_target := rp.rpol_target) /\
        rt = (if ret = NoneT then NONE else SOME ret)` by
        (Cases_on `ret = NoneT` >>
         gvs[package_external_fn_unit_def, set_external_package_target_def, Abbr `start_env`])),
      (`external_return_buffer_ok
         ("",cenv,([] : num list),0n,is_payable,nr',nkey,ut,iv,body,rt)` by
        (qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = _` mp_tac >>
         simp[lower_vyper_runtime_unit_mods_def, AllCaseEqs()]) >>
      `cenv = (update_cenv_nonreentrant
          (if ret = NoneT then start_env else update_cenv_ret_abi start_env ret)
          nr global_nonreentrant_slot T (mut = View)
            with ce_target := rp.rpol_target) /\
        rt = (if ret = NoneT then NONE else SOME ret)` by
        (Cases_on `ret = NoneT` >>
         gvs[package_fallback_fn_unit_def, set_fallback_package_target_def, Abbr `start_env`]))] >>
  drule_all runtime_return_environment_fields >> strip_tac >>
  Cases_on `ret = NoneT` >> fs[external_return_buffer_ok_def, return_buffer_ok_def]
QED

Theorem o2_classified_return_type_assignable:
  (!layouts addr mods art exps exts ints fb ctor imp_ctors
    src mut nr rr name args dflts ret body.
     check_contract F layouts addr mods = SOME art /\
     exports_ok layouts addr mods exps /\
     classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
     MEM (src,(mut,nr,rr,name,args,dflts,ret,body)) exts ==>
     ret = NoneT \/ assignable_type (type_env_all_modules mods) ret) /\
  (!layouts addr mods art exps exts ints fb ctor imp_ctors
    src mut nr rr name args dflts ret body.
     check_contract F layouts addr mods = SOME art /\
     exports_ok layouts addr mods exps /\
     classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
     fb = SOME (src,(mut,nr,rr,name,args,dflts,ret,body)) ==>
     ret = NoneT \/ assignable_type (type_env_all_modules mods) ret)
Proof
  conj_tac >> rpt gen_tac >> strip_tac
  >- (drule check_contract_main_module_present >> strip_tac >>
      drule_all classified_runtime_decl_for_arity >> strip_tac
      >- metis_tac[ALOOKUP_MEM, check_contract_function_return_type] >>
      drule_all classified_external_owner_allocated_mods >> strip_tac >>
      fs[tagged_getter_source_tuple] >>
      drule_all return_checked_getter_type >> simp[check_value_type_def]) >>
  gvs[] >>
  drule_all classified_fallback_live_source >> strip_tac >>
  metis_tac[ALOOKUP_MEM, check_contract_function_return_type]
QED

Theorem o2_packaged_struct_fields:
  (!target mods ut nkeys fn.
     (FST (SND (set_external_package_target target
        (package_external_fn_unit mods ut nkeys fn)))).ce_struct_fields =
     make_struct_fields_map_mods mods) /\
  (!target mods ut nkeys fn package.
     set_fallback_package_target target
       (package_fallback_fn_unit mods ut nkeys fn) = SOME package ==>
     (FST package).ce_struct_fields = make_struct_fields_map_mods mods) /\
  (!target mods ut nkeys fn common entries specs offset.
     package_external_group_unit mods target ut nkeys fn =
       ExternalDefaults common entries specs offset ==>
     common.ec_env.ce_struct_fields = make_struct_fields_map_mods mods)
Proof
  rpt conj_tac >> rpt gen_tac
  >- (PairCases_on `fn` >> Cases_on `fn7 = NoneT` >>
      simp[package_external_fn_unit_def, set_external_package_target_def,
           update_cenv_nonreentrant_def, update_cenv_ret_abi_def,
           build_compile_env_unit_def, pairTheory.ELIM_UNCURRY])
  >- (Cases_on `fn`
      >- simp[package_fallback_fn_unit_def, set_fallback_package_target_def] >>
      rename1 `package_fallback_fn_unit _ _ _ (SOME decl)` >>
      PairCases_on `decl` >> Cases_on `decl7 = NoneT` >>
      simp[package_fallback_fn_unit_def, set_fallback_package_target_def,
           update_cenv_nonreentrant_def, update_cenv_ret_abi_def,
           build_compile_env_unit_def, pairTheory.ELIM_UNCURRY] >> strip_tac >> gvs[]) >>
  metis_tac[runtimePeakScopedSuppliersScratchTheory.linked_group_common_fields]
QED
