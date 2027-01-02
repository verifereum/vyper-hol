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
  o2LoweredReturnBoundDefsScratch linkedStructFields linkedStructMemorySize
  annassignRelayoutSource[qualified] placeRelayoutSemantic vyperTypeContractContext words finite_map
  runtimePeakMemoryStmt[qualified] runtimePeakMemoryPackage[qualified]
  entryStateRel[qualified] entryLocals[qualified] calldataRegistrationExec[qualified]
  loweringFunctionOpcodes[qualified] stmtLowering[qualified]
  compileEnv[qualified] moduleLowering[qualified]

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
    (~is_inf_bytestring_type ty ==> 64 <= (update_cenv_ret_abi ce ty).ce_max_return_size)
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
    (qpat_x_assum `ce = _` kall_tac >> conj_tac
     >- (Cases_on `is_inf_bytestring_type ret` >- simp[update_cenv_ret_abi_def] >>
         simp[return_source_abi_fields]) >>
     simp[return_source_abi_fields] >> irule type_to_abi_enc_info_struct_fields >> simp[]) >>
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
     ret = NoneT \/ assignable_type (type_env_all_modules mods) ret \/
     is_inf_bytestring_type ret) /\
  (!layouts addr mods art exps exts ints fb ctor imp_ctors
    src mut nr rr name args dflts ret body.
     check_contract F layouts addr mods = SOME art /\
     exports_ok layouts addr mods exps /\
     classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
     fb = SOME (src,(mut,nr,rr,name,args,dflts,ret,body)) ==>
     ret = NoneT \/ assignable_type (type_env_all_modules mods) ret \/
     is_inf_bytestring_type ret)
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

Theorem return_layout_copy_at_32[local]:
  assignable_type tenv ty /\
  sfields_tenv_consistent ce.ce_struct_fields tenv /\
  (!t v. evaluate_type tenv t = SOME v ==>
     type_memory_bytes ce t = type_memory_size v) /\
  (update_cenv_ret_abi ce ty).ce_max_return_size < 2 ** 64 /\
  n2w (update_cenv_ret_abi ce ty).ce_max_return_size = (32w:bytes32) ==>
  (update_cenv_ret_abi ce ty).ce_ret_enc_info =
    AbiCopy (update_cenv_ret_abi ce ty).ce_max_return_size
Proof
  strip_tac >> Cases_on `is_inf_bytestring_type ty`
  >- gvs[update_cenv_ret_abi_def, wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >>
  Cases_on `is_abi_dynamic ce.ce_struct_fields ty`
  >- (`?tv. evaluate_type tenv ty = SOME tv` by
        metis_tac[assignable_type_well_formed, well_formed_type_def, optionTheory.IS_SOME_EXISTS] >>
      drule_all o2_dynamic_return_buffer_bound >> strip_tac >>
      qabbrev_tac `ret_max_bound = (update_cenv_ret_abi ce ty).ce_max_return_size` >>
      `ret_max_bound < dimword (:256)` by
        (irule arithmeticTheory.LESS_TRANS >> qexists_tac `2 ** 64` >>
         simp[wordsTheory.dimword_def]) >>
      `32 < dimword (:256)` by simp[wordsTheory.dimword_def] >>
      qpat_x_assum `n2w ret_max_bound = (32w:bytes32)` mp_tac >>
      simp[wordsTheory.n2w_11, arithmeticTheory.LESS_MOD] >> strip_tac >> fs[]) >>
  drule_all o2_static_encoder_copy_length >> strip_tac >>
  simp[return_source_abi_fields]
QED

Theorem runtime_cenv_return_bound[local]:
  contract_namespaces_ok F mods /\
  ce.ce_struct_fields = make_struct_fields_map_mods mods /\
  assignable_type (type_env_all_modules mods) ty /\
  (~ce.ce_raw_return /\ ~is_word_type ty ==> ce.ce_max_return_size < 2 ** 64) /\
  ce.ce_max_return_size = (update_cenv_ret_abi ce ty).ce_max_return_size /\
  ce.ce_ret_enc_info = (update_cenv_ret_abi ce ty).ce_ret_enc_info ==>
  cenv_return_bound_ok ce ty
Proof
  strip_tac >>
  `sfields_tenv_consistent ce.ce_struct_fields (type_env_all_modules mods)` by
    metis_tac[make_struct_fields_map_mods_consistent] >>
  `!t v. evaluate_type (type_env_all_modules mods) t = SOME v ==>
      type_memory_bytes ce t = type_memory_size v` by
    metis_tac[make_struct_fields_map_mods_memory_size, SUBMAP_REFL] >>
  PURE_REWRITE_TAC [cenv_return_bound_ok_def] >> rpt strip_tac
  >- (gvs[] >>
      match_mp_tac (Q.INST [`tenv` |-> `type_env_all_modules mods`] return_layout_copy_at_32) >>
      simp[]) >>
  `assignable_type (type_env_all_modules mods) src` by
    metis_tac[cj 1 arg_type_fits_source_well_formed, cj 1 annassignRelayoutSourceTheory.arg_type_fits_source_assignable,
      assignable_type_well_formed] >>
  `(update_cenv_ret_abi ce src).ce_max_return_size <=
      (update_cenv_ret_abi ce ty).ce_max_return_size` by
    (irule return_abi_size_fits >> simp[]) >>
  `(update_cenv_ret_abi ce src).ce_max_return_size < 2 ** 64` by
    (irule arithmeticTheory.LESS_EQ_LESS_TRANS >>
     qexists_tac `(update_cenv_ret_abi ce ty).ce_max_return_size` >> metis_tac[]) >>
  gvs[] >>
  match_mp_tac (Q.INST [`tenv` |-> `type_env_all_modules mods`] return_layout_copy_at_32) >>
  simp[]
QED

Overload body_return_ok[local] = ``\cenv stmts ret.
  stmts_valued_return stmts ==>
  cenv_return_bound_ok cenv (case ret of SOME t => t | NONE => BaseT BoolT)``

Overload package_return_ok[local] = ``\(lbl:string,cenv,pos_args:(string # bool # bool # num # abi_dec_info) list,
    min_cds:num,is_payable:bool,nr:bool,nkey:num,ut:bool,iv:bool,stmts,ret).
  body_return_ok cenv stmts ret``

Overload fallback_return_ok[local] = ``\fb.
  case fb of
    NONE => T
  | SOME (cenv,is_payable:bool,nr:bool,nkey:num,ut:bool,iv:bool,stmts,ret) =>
      body_return_ok cenv stmts ret``

Overload common_return_ok[local] = ``\common.
  body_return_ok common.ec_env common.ec_body common.ec_return``

Overload group_return_ok[local] = ``\g.
  case g of
    ExternalSingle sel package => package_return_ok package
  | ExternalDefaults common entries specs offset => common_return_ok common``

Theorem runtime_package_body_bound[local]:
  contract_namespaces_ok F mods /\
  ce.ce_struct_fields = make_struct_fields_map_mods mods /\
  (ty = NoneT \/ assignable_type (type_env_all_modules mods) ty \/
   is_inf_bytestring_type ty) /\
  (ret = if ty = NoneT then NONE else SOME ty) /\
  (stmts_valued_return stmts /\ ~ce.ce_raw_return /\ ~is_word_type ty ==>
     ce.ce_max_return_size < 2 ** 64) /\
  (ty <> NoneT ==>
     ce.ce_max_return_size = (update_cenv_ret_abi ce ty).ce_max_return_size /\
     ce.ce_ret_enc_info = (update_cenv_ret_abi ce ty).ce_ret_enc_info) ==>
  body_return_ok ce stmts ret
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> Cases_on `ty = NoneT`
  >- fs[cenv_return_bound_ok_def, cj 3 compileEnvTheory.is_word_type_def] >>
  Cases_on `is_inf_bytestring_type ty`
  >- (gvs[] >> strip_tac >>
      `(update_cenv_ret_abi ce ty).ce_max_return_size = 0` by simp[update_cenv_ret_abi_def] >>
      simp[cenv_return_bound_ok_def] >> rpt strip_tac >>
      gvs[wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >>
      Cases_on `ty` >> gvs[] >> rename1 `is_inf_bytestring_type (BaseT bt)` >>
      Cases_on `bt` >> gvs[] >> Cases_on `src` >> gvs[arg_type_fits_def] >>
      rename1 `arg_type_fits (BaseT sbt) _` >> Cases_on `sbt` >> gvs[arg_type_fits_def] >>
      rename1 `BytesT bd` >> Cases_on `bd` >> gvs[arg_type_fits_def]) >>
  gvs[] >> strip_tac >>
  match_mp_tac (Q.INST [`mods` |-> `mods`] runtime_cenv_return_bound) >> simp[]
QED

Theorem o2_runtime_packages_return_ok:
  !layouts target mods art exps rp unit exts ints fb ctor imp_ctors.
    check_contract F layouts target mods = SOME art /\
    exports_ok layouts target mods exps /\
    lower_vyper_runtime_unit_mods mods exps rp = SOME unit /\
    classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) ==>
    EVERY package_return_ok
      (MAP (set_external_package_target rp.rpol_target o
            package_external_fn_unit mods T (K global_nonreentrant_slot)) exts) /\
    EVERY group_return_ok
      (MAP (package_external_group_unit mods rp.rpol_target T
              (K global_nonreentrant_slot)) exts) /\
    fallback_return_ok
      (set_fallback_package_target rp.rpol_target
        (package_fallback_fn_unit mods T (K global_nonreentrant_slot) fb))
Proof
  rpt gen_tac >> strip_tac >>
  drule check_contract_namespaces_ok >> strip_tac >>
  `!decl. MEM decl exts ==>
     package_return_ok (set_external_package_target rp.rpol_target
       (package_external_fn_unit mods T (K global_nonreentrant_slot) decl))` by
    (rpt strip_tac >> PairCases_on `decl` >>
     qabbrev_tac `pack = set_external_package_target rp.rpol_target
       (package_external_fn_unit mods T (K global_nonreentrant_slot)
          (decl0,decl1,decl2,decl3,decl4,decl5,decl6,decl7,decl8))` >>
     PairCases_on `pack` >>
     qpat_assum `Abbrev (_ = set_external_package_target _ _)`
       (assume_tac o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     simp[] >>
     `pack10 = if decl7 = NoneT then NONE else SOME decl7` by
       (qpat_assum `set_external_package_target _ _ = _`
          (mp_tac o Q.AP_TERM `\(lbl,ce,args,cds,pay,nr,key,ut,iv,ss,ret). ret`) >>
        simp_tac (srw_ss()) [package_external_fn_unit_def, set_external_package_target_def,
                              LET_THM, pairTheory.ELIM_UNCURRY] >>
     disch_then (ACCEPT_TAC o SYM)) >>
     `pack1.ce_struct_fields = make_struct_fields_map_mods mods` by
       (qpat_assum `set_external_package_target _ _ = _`
          (fn th => PURE_ONCE_REWRITE_TAC [GSYM (SIMP_RULE bool_ss
            [pairTheory.FST, pairTheory.SND] (Q.AP_TERM `\p. FST (SND p)` th))]) >>
        simp[cj 1 o2_packaged_struct_fields]) >>
     drule_all (cj 1 o2_classified_return_type_assignable) >> disch_then assume_tac >>
     drule_all (cj 1 o2_runtime_package_return_tie) >> strip_tac >>
     match_mp_tac (Q.INST [`mods` |-> `mods`, `ty` |-> `decl7`]
    runtime_package_body_bound) >> simp[]) >>
  simp[EVERY_MAP, EVERY_MEM] >> conj_tac
  >- (rpt strip_tac >> rename1 `MEM decl exts` >>
      qpat_x_assum `!decl. MEM decl exts ==> _` (drule_then mp_tac) >>
      PairCases_on `decl` >>
      Cases_on `NULL decl6` >> simp[package_external_group_unit_def] >>
      qabbrev_tac `pack = set_external_package_target rp.rpol_target
        (package_external_fn_unit mods T (K global_nonreentrant_slot)
          (decl0,decl1,decl2,decl3,decl4,decl5,decl6,decl7,decl8))` >>
      PairCases_on `pack` >> simp[]) >>
  Cases_on `fb`
  >- simp[package_fallback_fn_unit_def, set_fallback_package_target_def] >>
  rename1 `classify_functions_unit _ _ = (_,_,SOME decl,_,_)` >>
  PairCases_on `decl` >>
  qabbrev_tac `opt_pack = set_fallback_package_target rp.rpol_target
    (package_fallback_fn_unit mods T (K global_nonreentrant_slot)
       (SOME (decl0,decl1,decl2,decl3,decl4,decl5,decl6,decl7,decl8)))` >>
  Cases_on `opt_pack` >- simp[] >>
  rename1 `Abbrev (SOME pack = _)` >> PairCases_on `pack` >>
  qpat_assum `Abbrev (_ = set_fallback_package_target _ _)`
    (assume_tac o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[] >>
  `pack7 = if decl7 = NoneT then NONE else SOME decl7` by
    (qpat_assum `set_fallback_package_target _ _ = _`
       (mp_tac o Q.AP_TERM `OPTION_MAP (\(ce,pay,nr,key,ut,iv,ss,ret). ret)`) >>
     simp_tac (srw_ss()) [package_fallback_fn_unit_def, set_fallback_package_target_def,
                           LET_THM, pairTheory.ELIM_UNCURRY] >>
     disch_then (ACCEPT_TAC o SYM)) >>
  drule_then (assume_tac o SIMP_RULE bool_ss [pairTheory.FST])
    (cj 2 o2_packaged_struct_fields) >>
  qpat_assum `classify_functions_unit _ _ = (_,_,SOME _,_,_)`
    (assume_tac o REFL o rhs o concl o SIMP_RULE bool_ss [pairTheory.FST, pairTheory.SND] o
       Q.AP_TERM `\p. FST (SND (SND p))`) >>
  drule_all (cj 2 o2_classified_return_type_assignable) >> disch_then assume_tac >>
  drule_all (cj 2 o2_runtime_package_return_tie) >> strip_tac >>
  match_mp_tac (Q.INST [`mods` |-> `mods`, `ty` |-> `decl7`]
    runtime_package_body_bound) >> simp[]
QED

Overload same_return_fields[local] = ``\c' c.
  c'.ce_raw_return = c.ce_raw_return /\
  c'.ce_ret_enc_info = c.ce_ret_enc_info /\
  c'.ce_max_return_size = c.ce_max_return_size /\
  c'.ce_struct_fields = c.ce_struct_fields``

Overload job_return_ok[local] = ``\job.
  case job of
    ExternalLegacyJob package => package_return_ok package
  | ExternalCommonJob common vars => common_return_ok common``

Theorem o2_return_fields_kept:
  (!cenv id ty st cenv' st'.
     declare_local cenv id ty st = (cenv',st') ==> same_return_fields cenv' cenv) /\
  (!cenv s st cenv' st'.
     declare_stmt_local cenv s st = (cenv',st') ==> same_return_fields cenv' cenv) /\
  (!cenv args off st cenv' st'.
     compile_register_positional_args cenv args off st = (cenv',st') ==>
     same_return_fields cenv' cenv) /\
  (!cenv args off size st cenv' st'.
     compile_register_constructor_args cenv args off size st = (cenv',st') ==>
     same_return_fields cenv' cenv) /\
  (!vars cenv. same_return_fields (compile_register_kwarg_vars cenv vars) cenv)
Proof
  rpt conj_tac
  >- (rpt strip_tac >>
      mp_tac (Q.SPEC `st` (Q.INST [`ce` |-> `cenv`]
        (cj 1 runtimePeakMemoryStmtTheory.peak_stmt_declaration_fields))) >>
      asm_simp_tac (srw_ss()) [] >> strip_tac >>
      Cases_on `cenv.ce_alloca_locals` >>
      gvs[stmtLoweringTheory.declare_local_def, compileEnvTheory.comp_bind_def,
          compileEnvTheory.fresh_var_def, compileEnvTheory.comp_return_def])
  >- (rpt strip_tac >>
      mp_tac (Q.SPEC `st` (Q.INST [`ce` |-> `cenv`]
        (cj 2 runtimePeakMemoryStmtTheory.peak_stmt_declaration_fields))) >>
      asm_simp_tac (srw_ss()) [] >> strip_tac >>
      Cases_on `s` >> gvs[stmtLoweringTheory.declare_stmt_local_def, compileEnvTheory.comp_return_def] >>
      Cases_on `cenv.ce_alloca_locals` >>
      gvs[stmtLoweringTheory.declare_local_def, compileEnvTheory.comp_bind_def,
          compileEnvTheory.fresh_var_def, compileEnvTheory.comp_return_def])
  >- (rpt strip_tac >>
      drule_then strip_assume_tac calldataRegistrationExecTheory.registration_env_fields >>
      drule (cj 1 entryStateRelTheory.compile_register_positional_args_cenv) >>
      disch_then (fn eq => once_rewrite_tac [eq]) >> simp[])
  >- (`!args cenv off size st cenv' st'.
      compile_register_constructor_args cenv args off size st = (cenv',st') ==>
      cenv'.ce_raw_return = cenv.ce_raw_return /\
      cenv'.ce_ret_enc_info = cenv.ce_ret_enc_info /\
      cenv'.ce_max_return_size = cenv.ce_max_return_size` by
        (Induct >- simp[moduleLoweringTheory.compile_register_constructor_args_def, compileEnvTheory.comp_return_def] >>
         PairCases >> rpt gen_tac >>
         Cases_on `FLOOKUP cenv.ce_vars h0` >>
         simp[Once moduleLoweringTheory.compile_register_constructor_args_def] >- metis_tac[] >>
         rename1 `FLOOKUP cenv.ce_vars h0 = SOME loc` >>
         Cases_on `var_location_memory_size loc` >> simp[] >- metis_tac[] >>
         simp[compileEnvTheory.comp_bind_def, compileEnvTheory.comp_return_def, compileEnvTheory.comp_ignore_bind_def] >>
         rpt (pairarg_tac >> gvs[]) >> strip_tac >>
         drule entryLocalsTheory.register_abi_arg_allocation >> strip_tac >> gvs[] >>
         first_x_assum drule >> simp[]) >>
      rpt strip_tac >> first_x_assum drule >> strip_tac >>
      qpat_assum `compile_register_constructor_args _ _ _ _ _ = _`
        (mp_tac o AP_TERM ``\r:compile_env # compile_state. (FST r).ce_struct_fields``) >>
      simp[loweringFunctionOpcodesTheory.register_constructor_args_struct_fields]) >>
  rpt gen_tac >>
  mp_tac (Q.SPECL [`vars`, `cenv`] (cj 1 entryStateRelTheory.compile_register_kwarg_vars_cenv)) >>
  disch_then (mp_tac o AP_TERM
    ``\ce:compile_env. (ce.ce_raw_return,ce.ce_ret_enc_info,
                         ce.ce_max_return_size,ce.ce_struct_fields)``) >> simp[]
QED
Theorem cenv_return_bound_ok_frame:
  !c' c ty.
    same_return_fields c' c ==>
    (cenv_return_bound_ok c' ty <=> cenv_return_bound_ok c ty)
Proof
  rpt gen_tac >> strip_tac >>
  `!t. type_to_abi_enc_info c.ce_struct_fields c' t =
       type_to_abi_enc_info c.ce_struct_fields c t` by
    (gen_tac >> irule type_to_abi_enc_info_struct_fields >> simp[]) >>
  `!t. (update_cenv_ret_abi c' t).ce_max_return_size =
       (update_cenv_ret_abi c t).ce_max_return_size` by simp[update_cenv_ret_abi_def] >>
  asm_simp_tac (srw_ss()) [cenv_return_bound_ok_def, DISJ_IMP_THM,
    FORALL_AND_THM, PULL_EXISTS, return_source_abi_fields]
QED
Theorem o2_group_jobs_return_ok:
  !groups fallback st jobs st'.
    EVERY group_return_ok groups /\
    compile_group_dispatch_linear groups fallback st = (jobs,st') ==>
    EVERY job_return_ok jobs
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`P` |-> `\job (label:string). job_return_ok job`,
    `rows` |-> `MAP (\g. (0:num,case g of ExternalSingle sel package => []
      | ExternalDefaults common entries specs off => [common.ec_common_label])) groups`,
    `fb` |-> `fallback`, `s` |-> `st`]
    (INST_TYPE [alpha |-> ``:num``]
       runtimePeakMemoryPackageTheory.runtime_region_dispatch_jobs_result)) >>
  simp[] >> impl_tac
  >- (fs[LIST_REL_MAP2, LIST_REL_EL_EQN, EVERY_EL] >>
      rpt strip_tac >>
      qpat_x_assum `!n. _ ==> _` drule >> Cases_on `EL n groups` >> simp[]) >>
  simp[LIST_REL_EL_EQN, EVERY_EL]
QED
Theorem o2_constructor_package_return_ok:
  !target mods ut nkeys fn cenv pos_args pay nr nkey ut' body ret.
    set_constructor_package_target target
      (package_constructor_unit mods ut nkeys fn) =
      (cenv,pos_args,pay,nr,nkey,ut',body,ret) ==>
    cenv_return_bound_ok cenv NoneT
Proof
  rpt gen_tac >> PairCases_on `fn` >>
  simp[package_constructor_unit_def, set_constructor_package_target_def,
       update_cenv_nonreentrant_def, build_compile_env_unit_def, pairTheory.ELIM_UNCURRY] >>
  strip_tac >> gvs[cenv_return_bound_ok_def] >>
  rpt strip_tac >> gvs[]
  >- fs[wordsTheory.dimword_def, venomLayoutTheory.dimindex_256, arithmeticTheory.LESS_MOD] >>
  Cases_on `src` >> fs[arg_type_fits_def]
QED
