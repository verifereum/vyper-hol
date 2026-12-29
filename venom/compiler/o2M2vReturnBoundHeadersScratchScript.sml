Theory o2M2vReturnBoundHeadersScratch
Ancestors
  externalReturnBufferedMetadata abiTypeBoundProps vyperABI vyperTypeValues
  vyperValue list arithmetic
  exprSimAbiEncodePlanTranslation abiEncoderProps abiTupleValueEncoding
  retAbiPlanProps sourceAbiShape abiCallerTupleLayout vyperTypeSystem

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
