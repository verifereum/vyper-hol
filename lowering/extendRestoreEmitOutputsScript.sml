Theory extendRestoreEmitOutputs
Ancestors
  extendRestoreDecodeCopy exprLowering exprLoweringProps compileEnv emitHelper context builtinStrings
  abiEncoder venomInst vyperAST option list pred_set targetPlaceSimCasesBase[qualified]
  builtinSimple[qualified] builtinCreate[qualified] builtinSystem[qualified]
  builtinHashing[qualified] builtinBytes[qualified] builtinMisc[qualified] builtinMath[qualified]
  builtinAbi[qualified] exprSimHypsDefs[qualified] exprCallBounds[qualified]
  compilerFirstEmission compilerInstructionSuffix loweringShapeDefs loweringShapeRules[qualified]
  pointerConfinedDefs
  fragFuel[qualified]

Theorem extend_emit_outputs_reserved[local]:
  set reserved = set extra /\ extend_copy_outputs reserved m ==>
  extend_copy_outputs extra m
Proof
  simp[extend_copy_outputs_def, extend_copy_output_frame_def, EVERY_MEM,
       Once EXTENSION] >> metis_tac[]
QED

Theorem extend_emit_merge_then[simp]:
  !vars args reserved. extend_copy_outputs (MAP THE (FILTER IS_SOME vars) ++ reserved)
    (merge_then_edge vars args)
Proof
  Induct >> gen_tac >> Cases_on `args` >> simp[merge_then_edge_def] >>
  rename1 `merge_then_edge (opt::vars) (arg::rest)` >>
  Cases_on `opt` >> simp[merge_then_edge_def] >> rpt gen_tac >>
  rename1 `emit_inst ASSIGN [arg] [out]` >>
  irule extend_copy_outputs_ignore >> simp[] >>
  qpat_x_assum `!args reserved. _` (qspecl_then [`rest`, `out::reserved`] mp_tac) >>
  strip_tac >> irule extend_emit_outputs_reserved >>
  qexists_tac `MAP THE (FILTER IS_SOME vars) ++ out::reserved` >>
  simp[LIST_TO_SET_APPEND, EXTENSION, MEM_APPEND] >> metis_tac[]
QED

Theorem extend_emit_merge_else:
  !lhs rhs reserved k.
    (!vars. extend_copy_outputs (MAP THE (FILTER IS_SOME vars) ++ reserved) (k vars)) ==>
    extend_copy_outputs reserved (comp_bind (merge_else_edge lhs rhs) k)
Proof
  Induct >> gen_tac >> Cases_on `rhs` >>
  simp[merge_else_edge_def, comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
  rpt gen_tac >> strip_tac >>
  TRY (first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o Q.SPEC `[]`)) >>
  rename1 `merge_else_edge lhs rhs` >>
  rename1 `if left = right then _ else _` >> Cases_on `left = right` >>
  simp[comp_bind_assoc, fragFuelTheory.comp_bind_return, comp_ignore_bind_def]
  >- (qpat_x_assum `!rhs reserved k. _` irule >> gen_tac >>
      qpat_x_assum `!vars. extend_copy_outputs _ (k vars)`
        (qspec_then `NONE::vars` mp_tac) >> simp[]) >>
  irule extend_copy_outputs_fresh >> gen_tac >> BETA_TAC >>
  irule extend_copy_outputs_bind >> simp[] >>
  qpat_x_assum `!rhs reserved k. _` irule >> gen_tac >>
  qpat_x_assum `!vars. extend_copy_outputs _ (k vars)`
    (qspec_then `SOME ctr::vars` assume_tac) >>
  irule extend_emit_outputs_reserved >>
  qexists_tac `MAP THE (FILTER IS_SOME (SOME ctr::vars)) ++ reserved` >>
  fs[LIST_TO_SET_APPEND, EXTENSION, MEM_APPEND] >> metis_tac[]
QED

fun emit_outputs_let th =
  SIMP_RULE (srw_ss()) [LET_THM, SF ETA_ss]
    (CONV_RULE (RAND_CONV (RAND_CONV
      (REWR_CONV (GSYM ETA_AX) THENC ABS_CONV (REWR_CONV comp_bind_def)))) th);

val extend_emit_bind_let = emit_outputs_let extend_copy_outputs_bind;
val extend_emit_fresh_let = emit_outputs_let extend_copy_outputs_fresh;
val extend_emit_merge_else_let = emit_outputs_let (SPEC_ALL extend_emit_merge_else);

fun split_emit_outputs defs =
  rpt (FIRST [CHANGED_TAC (simp[SF ETA_ss, LET_THM, extend_copy_outputs_ignore,
                               extend_copy_outputs_bind, comp_bind_assoc] >> simp defs),
              irule extend_copy_outputs_fresh,
              irule extend_copy_outputs_bind >> conj_tac,
              gen_tac, IF_CASES_TAC, BasicProvers.TOP_CASE_TAC] >> BETA_TAC);

val step_emit_outputs =
  FIRST [irule extend_copy_outputs_fresh >> gen_tac,
         irule extend_copy_outputs_bind >> reverse conj_tac,
         irule extend_copy_outputs_ignore >> reverse conj_tac];

fun chain_emit_outputs defs =
  rpt (step_emit_outputs >> BETA_TAC >> simp defs >> rpt gen_tac) >> simp defs;

fun emit_outputs_cases defs =
  rpt (FIRST [CHANGED_TAC (simp defs), step_emit_outputs, gen_tac, conj_tac,
              disch_tac, IF_CASES_TAC, BasicProvers.TOP_CASE_TAC] >> BETA_TAC);

Theorem extend_emit_alloc_buffer[simp]:
  extend_copy_outputs reserved (compile_alloc_buffer n)
Proof
  simp[compile_alloc_buffer_def, extend_copy_outputs_bind]
QED

Theorem extend_emit_lower_value:
  extend_copy_outputs reserved (cfn ce ty e) ==>
  extend_copy_outputs reserved (lower_value cfn ce ty e)
Proof
  simp[lower_value_def, extend_copy_outputs_bind]
QED

Theorem extend_emit_ifexp_arm[simp]:
  extend_copy_outputs reserved (compile_ifexp_arm ce t at v)
Proof
  simp[compile_ifexp_arm_def] >> split_emit_outputs []
QED

Theorem extend_emit_ifexp:
  (!r. extend_copy_outputs r (lower_value cfn ce (BaseT BoolT) cond)) /\
  (!r. extend_copy_outputs r (cfn ce ty yes)) /\
  (!r. extend_copy_outputs r (cfn ce ty no)) ==>
  extend_copy_outputs reserved (compile_expr_body cfn bfn tfn ce ty (IfExp t cond yes no))
Proof
  strip_tac >> CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_expr_body_def, vyperASTTheory.expr_type_def, LET_THM] >>
  Cases_on `is_word_type t` >> simp[] >>
  rpt (FIRST [ho_match_mp_tac extend_emit_fresh_let,
              ho_match_mp_tac extend_emit_merge_else_let,
              ho_match_mp_tac extend_emit_bind_let >> reverse conj_tac] >>
       simp[SF ETA_ss] >> rpt gen_tac >> BETA_TAC) >>
  simp[SF ETA_ss, extend_copy_outputs_ignore, extend_copy_outputs_bind] >>
  simp[extend_copy_outputs_def, extend_copy_output_frame_def, ci_mono_refl,
       loweringShapeDefsTheory.added_insts_def]
QED

Theorem extend_emit_bool_chain:
  (!e. MEM e es ==> extend_copy_outputs (result::reserved) (cfn ce (BaseT BoolT) e)) ==>
  extend_copy_outputs (result::reserved) (compile_bool_chain_ops cfn ce is_and result exit_lbl es)
Proof
  Cases_on `is_and` >> Induct_on `es` >> simp[compile_bool_chain_ops_def] >>
  Cases_on `es` >> simp[compile_bool_chain_ops_def] >>
  rpt strip_tac >> split_emit_outputs [extend_emit_lower_value, comp_ignore_bind_def] >>
  fs[extend_emit_lower_value] >> metis_tac[extend_emit_lower_value]
QED

Theorem extend_emit_cond[local,simp]:
  extend_copy_outputs r (if guard then m else n) <=>
  if guard then extend_copy_outputs r m else extend_copy_outputs r n
Proof
  Cases_on `guard` >> simp[]
QED

Theorem extend_emit_array_membership_loop:
  (!r a. extend_copy_outputs r (loader a)) ==>
  extend_copy_outputs reserved
    (compile_array_membership_loop needle arr len elem offset loader bound is_in)
Proof
  strip_tac >>
  `!r. extend_copy_outputs r (case bound of NONE => return () | SOME cap =>
     do inv <- emit_op GT [len; Lit (n2w cap)]; valid <- emit_op ISZERO [inv];
        emit_inst ASSERT [valid] [] od)` by
    (Cases_on `bound` >> simp[extend_copy_outputs_bind]) >>
  simp[compile_array_membership_loop_def] >> chain_emit_outputs []
QED

Theorem extend_emit_uint2str[simp]:
  extend_copy_outputs reserved (compile_uint2str value cap bytes)
Proof
  simp[compile_uint2str_def] >> chain_emit_outputs []
QED

Theorem extend_emit_clamps[simp]:
  extend_copy_outputs reserved (compile_clamp value ty) /\
  extend_copy_outputs reserved (clamp_and_return value ty)
Proof
  `extend_copy_outputs reserved (compile_clamp value ty)` by
    (Cases_on `type_bounds ty` >>
     Cases_on `is_signed_type ty` >> simp[compile_clamp_def] >> chain_emit_outputs []) >>
  simp[clamp_and_return_def, extend_copy_outputs_bind, extend_copy_outputs_ignore]
QED

Theorem extend_emit_safe_pow[local,simp]:
  extend_copy_outputs reserved (compile_safe_pow x y ty base_lit exponent_lit)
Proof
  Cases_on `base_lit` >> Cases_on `exponent_lit` >>
  simp[compile_safe_pow_def, extend_copy_outputs_bind, extend_copy_outputs_ignore] >>
  strip_tac >> disj2_tac >> chain_emit_outputs []
QED

Theorem extend_emit_safe_arithmetic[local,simp]:
  extend_copy_outputs reserved (compile_safe_add x y ty) /\
  extend_copy_outputs reserved (compile_safe_sub x y ty) /\
  extend_copy_outputs reserved (compile_safe_mul x y ty) /\
  extend_copy_outputs reserved (compile_safe_div x y ty) /\
  extend_copy_outputs reserved (compile_safe_decimal_div x y divisor ty) /\
  extend_copy_outputs reserved (compile_safe_mod x y ty)
Proof
  simp[compile_safe_add_def, compile_safe_sub_def, compile_safe_mul_def,
       compile_safe_div_def, compile_safe_decimal_div_def, compile_safe_mod_def,
       compile_mul_overflow_check_def] >>
  rpt conj_tac >> chain_emit_outputs [] >>
  simp[extend_copy_outputs_bind, extend_copy_outputs_ignore] >>
  rpt (FIRST [disch_tac, IF_CASES_TAC, step_emit_outputs] >>
       BETA_TAC >> simp[] >> rpt gen_tac)
QED

Theorem extend_emit_binop[simp]:
  extend_copy_outputs reserved (compile_binop op x y ty base_lit exponent_lit)
Proof
  `!cop. extend_copy_outputs reserved (compile_compare cop x y ty)` by
    (Cases >> simp[compile_compare_def, extend_copy_outputs_bind,
                   extend_copy_outputs_ignore]) >>
  `!p. extend_copy_outputs reserved (wrap_truncate p ty)` by
    simp[wrap_truncate_def] >>
  Cases_on `op` >> simp[compile_binop_def, builtinSimpleTheory.compile_select_def] >>
  chain_emit_outputs []
QED

Theorem extend_emit_wrapped_result[simp]:
  (extend_copy_outputs reserved (\s. as_stack_val t (m s)) <=>
     extend_copy_outputs reserved m) /\
  (extend_copy_outputs reserved (\s. as_ptr_val t l (m s)) <=>
     extend_copy_outputs reserved m)
Proof
  `!p:operand # compile_state. SND (as_stack_val t p) = SND p /\
      SND (as_ptr_val t l p) = SND p` by
    (Cases >> simp[as_stack_val_def, as_ptr_val_def]) >>
  fs[FORALL_AND_THM, extend_copy_outputs_def]
QED

Theorem extend_emit_get[simp]:
  extend_copy_outputs reserved comp_get
Proof
  simp[extend_copy_outputs_def, extend_copy_output_frame_def,
       comp_get_def, ci_mono_refl, loweringShapeDefsTheory.added_insts_def]
QED

Theorem extend_emit_jmp[simp]:
  extend_copy_outputs reserved (emit_jmp_if_not_terminated lbl)
Proof
  simp[emit_jmp_if_not_terminated_def, extend_copy_outputs_bind]
QED

Theorem extend_emit_multi_exprs:
  (!ty e. MEM e es ==> extend_copy_outputs reserved (cfn ce ty e)) ==>
  extend_copy_outputs reserved (compile_multi_exprs cfn ce es)
Proof
  Induct_on `es` >> simp[compile_multi_exprs_def] >> rpt strip_tac >>
  split_emit_outputs [extend_emit_lower_value] >> metis_tac[extend_emit_lower_value]
QED

Theorem extend_emit_array_subscript:
  (!x. extend_copy_outputs reserved (loader x)) ==>
  extend_copy_outputs reserved
    (compile_array_subscript arr idx dyn static_count scale sz signed_idx loader)
Proof
  strip_tac >> Cases_on `dyn` >> Cases_on `signed_idx` >>
  simp[compile_array_subscript_def] >> chain_emit_outputs []
QED

Theorem extend_emit_concat:
  (!ty e. extend_copy_outputs reserved (cfn ce ty e)) ==>
  !es dst infos off. extend_copy_outputs reserved (compile_concat cfn ce es dst infos off)
Proof
  strip_tac >> Induct >> simp[compile_concat_def] >> rpt gen_tac >>
  Cases_on `infos` >> simp[compile_concat_def] >> PairCases_on `h'` >>
  Cases_on `h'0` >> simp[compile_concat_def] >> chain_emit_outputs [extend_emit_lower_value]
QED

Theorem extend_emit_tuple:
  (!ty e. extend_copy_outputs reserved (cfn ce ty e)) ==>
  !es tys dst off. extend_copy_outputs reserved (compile_make_tuple cfn ce es tys dst off)
Proof
  strip_tac >> Induct >> simp[compile_make_tuple_def] >> rpt gen_tac >>
  Cases_on `tys` >> simp[compile_make_tuple_def] >> chain_emit_outputs []
QED

Theorem extend_emit_array:
  (!ty e. extend_copy_outputs reserved (cfn ce ty e)) ==>
  extend_copy_outputs reserved (compile_make_array cfn ce es ty sz len_word dst)
Proof
  strip_tac >>
  `!xs idx. extend_copy_outputs reserved
    (compile_make_array_elems cfn ce xs ty sz len_word dst idx)` suffices_by
    (strip_tac >> simp[compile_make_array_def] >> chain_emit_outputs []) >>
  Induct >> simp[compile_make_array_elems_def, extend_copy_outputs_bind,
                 extend_copy_outputs_ignore]
QED

Theorem extend_emit_struct:
  (!ty e. extend_copy_outputs reserved (cfn ce ty e)) ==>
  !fields dst off. extend_copy_outputs reserved (compile_struct_lit cfn ce ty fields dst off)
Proof
  strip_tac >> Induct >> simp[compile_struct_lit_def] >> rpt gen_tac >>
  PairCases_on `h` >> simp[compile_struct_lit_def] >> chain_emit_outputs []
QED

Theorem extend_emit_store_byte_chunks[local,simp]:
  !dst bytes off. extend_copy_outputs reserved (compile_store_byte_chunks dst bytes off)
Proof
  recInduct compile_store_byte_chunks_ind >> simp[compile_store_byte_chunks_def] >>
  rpt strip_tac >> chain_emit_outputs []
QED

Theorem extend_emit_bytelike[simp]:
  extend_copy_outputs reserved (compile_bytelike_literal bytes max_len)
Proof
  simp[compile_bytelike_literal_def] >> chain_emit_outputs []
QED

Theorem extend_emit_literal[simp]:
  extend_copy_outputs reserved (compile_literal_vv ty lit)
Proof
  Cases_on `lit` >> simp[compile_literal_vv_def] >>
  emit_outputs_cases [extend_copy_outputs_bind] >>
  Cases_on `b` >> simp[compile_literal_vv_def]
QED

Theorem extend_emit_convert_helpers[local,simp]:
  extend_copy_outputs reserved (load_bytestring_as_word v opc) /\
  extend_copy_outputs reserved (compile_int_clamp signed bits v) /\
  extend_copy_outputs reserved (compile_bytestring_widen_copy dst_sz v src_sz)
Proof
  simp[load_bytestring_as_word_def, compile_int_clamp_def,
       compile_bytestring_widen_copy_def] >> emit_outputs_cases []
QED

Theorem extend_emit_convert[simp]:
  extend_copy_outputs reserved (compile_type_convert v conv)
Proof
  Cases_on `conv` >> simp[compile_type_convert_def] >>
  emit_outputs_cases [] >> PairCases_on `x` >> simp[] >> chain_emit_outputs []
QED

Theorem extend_emit_basic_exprs[simp]:
  extend_copy_outputs reserved (compile_name_vv ce ty id) /\
  extend_copy_outputs reserved (compile_bytestring_hash off) /\
  extend_copy_outputs reserved (compile_neg v ty) /\
  extend_copy_outputs reserved (compile_dynarray_pop base_op scale elem ctor imm loc) /\
  extend_copy_outputs reserved (compile_env_var ev)
Proof
  rpt conj_tac
  >- (simp[compile_name_vv_def] >> emit_outputs_cases [])
  >- (simp[compile_bytestring_hash_def] >> chain_emit_outputs [])
  >- (Cases_on `type_bounds ty` >> simp[compile_neg_def] >> chain_emit_outputs [])
  >- (simp[compile_dynarray_pop_def] >> emit_outputs_cases []) >>
  Cases_on `ev` >> simp[compile_env_var_def] >> emit_outputs_cases []
QED

Theorem extend_emit_attr:
  extend_copy_outputs reserved (cfn ce ty e) ==>
  extend_copy_outputs reserved (compile_attribute cfn ce ret_ty ty e field_name)
Proof
  strip_tac >> simp[compile_attribute_def] >> chain_emit_outputs []
QED

Theorem extend_emit_materialize[simp]:
  extend_copy_outputs reserved (compile_materialize_vv ce ty v) /\
  extend_copy_outputs reserved (compile_snapshot_vv ce copy v)
Proof
  `!t. extend_copy_outputs reserved (compile_materialize_vv ce t v)` by
    (gen_tac >> simp[compile_materialize_vv_def] >> emit_outputs_cases []) >>
  simp[compile_snapshot_vv_def] >> emit_outputs_cases []
QED

Theorem extend_emit_address_helpers[local,simp]:
  extend_copy_outputs reserved (compile_mapping_subscript base_op key) /\
  extend_copy_outputs reserved (compile_tuple_subscript base_op offset) /\
  extend_copy_outputs reserved (compile_array_subscript base_op idx dyn n ws sz
    sign_idx (compile_ptr_load ctor imm loc))
Proof
  simp[compile_mapping_subscript_def, compile_tuple_subscript_def] >>
  rpt conj_tac >> emit_outputs_cases [extend_emit_array_subscript]
QED

Theorem extend_emit_mapping_key[local]:
  extend_copy_outputs reserved (cfn ce (expr_type e) e) ==>
  extend_copy_outputs reserved (lower_mapping_key cfn ce kt e)
Proof
  strip_tac >> simp[lower_mapping_key_def] >> emit_outputs_cases [extend_emit_lower_value]
QED

Theorem extend_emit_subscript:
  (!env aty ex. extend_copy_outputs reserved (cfn env aty ex)) ==>
  extend_copy_outputs reserved (compile_subscript cfn ce rt ty b idx)
Proof
  strip_tac >> simp[compile_subscript_def] >>
  emit_outputs_cases [extend_emit_lower_value, extend_emit_mapping_key]
QED

Theorem extend_emit_target_reference:
  (!env aty ex. extend_copy_outputs reserved (cfn env aty ex)) ==>
  !bt. extend_copy_outputs reserved (compile_target_reference cfn ce bt)
Proof
  strip_tac >> ho_match_mp_tac targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
  simp[compile_target_reference_def] >>
  emit_outputs_cases [extend_emit_lower_value, extend_emit_mapping_key] >>
  PairCases_on `x` >> simp[] >>
  emit_outputs_cases [extend_emit_lower_value, extend_emit_mapping_key]
QED

Theorem extend_emit_get_target:
  (!env aty ex. extend_copy_outputs reserved (cfn env aty ex)) ==>
  extend_copy_outputs reserved (compile_get_target_ptr cfn ce bt)
Proof
  strip_tac >> simp[compile_get_target_ptr_def, extend_copy_outputs_bind,
    extend_emit_target_reference]
QED

Theorem extend_emit_abi_encode_static[simp]:
  extend_copy_outputs reserved (compile_abi_encode_static dst src) /\
  extend_copy_outputs reserved (compile_abi_encode_static_info dst src info)
Proof
  Cases_on `info` >>
  simp[compile_abi_encode_static_def, compile_abi_encode_static_info_def,
       extend_copy_outputs_bind, extend_copy_outputs_ignore]
QED

Theorem extend_emit_abi_encode_dyn_static[simp]:
  extend_copy_outputs reserved (compile_abi_encode_dyn_static_loop dst src info asz msz len)
Proof
  simp[compile_abi_encode_dyn_static_loop_def] >> chain_emit_outputs []
QED

Theorem extend_emit_abi_encode:
  (!dst cp ci dyn off dp. extend_copy_outputs reserved
    (compile_abi_encode_child dst cp ci dyn off dp)) /\
  (!dst src info. extend_copy_outputs reserved (compile_abi_encode_to_buf dst src info)) /\
  (!dst src elems so ho dp. extend_copy_outputs reserved
    (compile_abi_encode_complex_elems dst src elems so ho dp)) /\
  (!dst src ei asz msz len. extend_copy_outputs reserved
    (compile_abi_encode_dyn_loop dst src ei asz msz len))
Proof
  ho_match_mp_tac compile_abi_encode_child_ind >> rpt strip_tac >>
  simp[Once compile_abi_encode_child_def] >>
  chain_emit_outputs [] >>
  TRY (rename1 `~dyn \/ extend_copy_outputs _ _` >> Cases_on `dyn` >> fs[]) >>
  rpt strip_tac >>
  rpt (FIRST [step_emit_outputs, IF_CASES_TAC] >> fs[] >> rpt gen_tac >> BETA_TAC) >>
  fs[] >> metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem extend_emit_abi_decode_helpers[simp]:
  extend_copy_outputs reserved (compile_abi_clamp_basetype v clamp) /\
  extend_copy_outputs reserved (compile_abi_dec_addr bop pos) /\
  extend_copy_outputs reserved (compile_abi_decode_range_check lo upper hi) /\
  extend_copy_outputs reserved (compile_getelemptr_abi src dyn off opc bop hi) /\
  extend_copy_outputs reserved (compile_abi_decode_dyn_elem_ptr opc bop src pos hi sz)
Proof
  Cases_on `clamp` >> Cases_on `dyn` >> Cases_on `hi = Lit 0w` >>
  simp[compile_abi_clamp_basetype_def, compile_abi_int_clamp_def,
       compile_abi_bytes_clamp_def, compile_abi_dec_addr_def,
       compile_abi_decode_range_check_def, compile_getelemptr_abi_def,
       compile_abi_decode_dyn_elem_ptr_def] >>
  rpt (FIRST [step_emit_outputs, conj_tac, IF_CASES_TAC] >>
       simp[] >> rpt gen_tac >> BETA_TAC) >>
  simp[]
QED

Theorem extend_emit_abi_decode:
  (!dst src opc bop hi info. extend_copy_outputs reserved
    (compile_abi_decode_to_buf dst src opc bop hi info)) /\
  (!dst src opc bop hi elems ao vo. extend_copy_outputs reserved
    (compile_abi_decode_complex_elems dst src opc bop hi elems ao vo)) /\
  (!dst src opc bop hi ei asz msz ip cnt. extend_copy_outputs reserved
    (compile_abi_decode_dyn_loop dst src opc bop hi ei asz msz ip cnt))
Proof
  ho_match_mp_tac compile_abi_decode_to_buf_ind >> rpt strip_tac >>
  simp[Once compile_abi_decode_to_buf_def, compile_abi_decode_static_def] >>
  rpt (FIRST [step_emit_outputs, IF_CASES_TAC, disch_tac,
              W (fn (_, g) => DISJ_CASES_TAC (SPEC (fst (dest_disj g)) EXCLUDED_MIDDLE))] >>
       fs[] >> rpt gen_tac >> BETA_TAC) >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  fs[] >> metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem extend_emit_abi_encode_rows[local,simp]:
  !rows dst cursor offset. extend_copy_outputs reserved
    (compile_abi_encode_value_rows ce dst cursor offset rows)
Proof
  Induct >> simp[compile_abi_encode_value_rows_def] >> gen_tac >> PairCases_on `h` >>
  simp[compile_abi_encode_value_rows_def] >>
  emit_outputs_cases [cj 2 extend_emit_abi_encode] >>
  disj2_tac >> chain_emit_outputs [cj 2 extend_emit_abi_encode]
QED

Theorem extend_emit_abi_encode_values[simp]:
  extend_copy_outputs reserved (compile_abi_encode_values_to_buf ce dst rows)
Proof
  simp[compile_abi_encode_values_to_buf_def] >> chain_emit_outputs []
QED

Theorem extend_emit_select[simp]:
  extend_copy_outputs reserved (builtinSimple$compile_select cond x y)
Proof
  simp[builtinSimpleTheory.compile_select_def] >> chain_emit_outputs []
QED

Theorem extend_emit_external_return[local,simp]:
  extend_copy_outputs reserved (compile_extcodesize_check addr) /\
  extend_copy_outputs reserved (compile_return_value_decode lo hi) /\
  extend_copy_outputs reserved
    (compile_default_return_path ce ty dty buf result d addr skip lo hi info)
Proof
  `!a l h. extend_copy_outputs reserved (compile_extcodesize_check a) /\
           extend_copy_outputs reserved (compile_return_value_decode l h)` by
    (simp[compile_extcodesize_check_def, compile_return_value_decode_def] >>
     emit_outputs_cases []) >>
  simp[compile_default_return_path_def] >> emit_outputs_cases [cj 1 extend_emit_abi_decode]
QED

Theorem extend_emit_external_call[simp]:
  extend_copy_outputs reserved (compile_external_call_kwargs ce addr vals tys asz mid rsz
    mins memsz static v gas skip has d rt dty info)
Proof
  simp[compile_external_call_kwargs_def] >> emit_outputs_cases [cj 1 extend_emit_abi_decode] >>
  disj2_tac >> chain_emit_outputs [cj 1 extend_emit_abi_decode]
QED

Theorem extend_emit_internal_call_args:
  (!env aty e. extend_copy_outputs reserved (cfn env aty e)) ==>
  !es flags tys. extend_copy_outputs reserved (compile_stage_intcall_args cfn ce es flags tys)
Proof
  strip_tac >> Induct >> simp[compile_stage_intcall_args_def] >> gen_tac >>
  Cases_on `flags` >> Cases_on `tys` >> simp[compile_stage_intcall_args_def] >>
  TRY (rename1 `compile_stage_intcall_args _ _ (_::_) (fl::_) (_::_)` >> Cases_on `fl`) >>
  simp[compile_stage_intcall_args_def] >> emit_outputs_cases [] >>
  simp[extend_copy_outputs_ignore]
QED

Theorem extend_emit_store_results[simp]:
  !ops offset. extend_copy_outputs reserved (store_multi_results dst ops offset)
Proof
  Induct >> simp[store_multi_results_def, extend_copy_outputs_bind, extend_copy_outputs_ignore]
QED

Theorem extend_emit_ext_positional:
  (!env aty e. extend_copy_outputs reserved (cfn env aty e)) ==>
  !es tys. extend_copy_outputs reserved (compile_ext_call_args cfn ce kws tys es)
Proof
  strip_tac >> Induct >> gen_tac >> Cases_on `tys` >>
  simp[compile_ext_call_args_def, extend_copy_outputs_bind]
QED

Theorem extend_emit_ext_keywords[local]:
  (!env aty e. extend_copy_outputs reserved (cfn env aty e)) ==>
  !es ks. extend_copy_outputs reserved (compile_ext_call_kwargs cfn ce rt ks es)
Proof
  strip_tac >>
  `!kw e. extend_copy_outputs reserved (compile_ext_call_kwarg cfn ce rt kw e)` by
    (simp[compile_ext_call_kwarg_def] >> emit_outputs_cases [extend_emit_lower_value]) >>
  Induct >> gen_tac >> Cases_on `ks` >> simp[compile_ext_call_kwargs_def] >>
  emit_outputs_cases [] >> PairCases_on `x` >> simp[] >>
  emit_outputs_cases [] >> PairCases_on `x` >> simp[]
QED

Theorem extend_emit_create_primitives[local,simp]:
  extend_copy_outputs reserved (builtinCreate$compile_check_create_result res rof) /\
  extend_copy_outputs reserved (builtinCreate$compile_create_proxy_buf a) /\
  extend_copy_outputs reserved (builtinCreate$compile_create_dispatch dst len v salt rof) /\
  extend_copy_outputs reserved (builtinCreate$compile_create_copy a v salt rof) /\
  extend_copy_outputs reserved (builtinCreate$compile_create_blueprint_check ilit a off) /\
  extend_copy_outputs reserved
    (builtinCreate$compile_create_blueprint_append a v salt off sz dst len rof)
Proof
  simp[builtinCreateTheory.compile_check_create_result_def,
       builtinCreateTheory.compile_create_proxy_buf_def,
       builtinCreateTheory.compile_create_dispatch_def,
       builtinCreateTheory.compile_create_copy_def,
       builtinCreateTheory.compile_create_blueprint_check_def,
       builtinCreateTheory.compile_create_blueprint_append_def, compile_alloc_dynamic_def] >>
  emit_outputs_cases [] >> disj2_tac >> chain_emit_outputs []
QED

Theorem extend_emit_create_snapshot[local,simp]:
  extend_copy_outputs reserved (compile_create_snapshot ce vv ty)
Proof
  simp[compile_create_snapshot_def, compile_slot_to_memory_def, compile_word_copy_loop_def,
       compile_word_copy_loop_op_def] >> emit_outputs_cases []
QED

Theorem extend_emit_create_inputs[local]:
  (!env aty e. extend_copy_outputs reserved (cfn env aty e)) ==>
  (!salt. extend_copy_outputs reserved (compile_create_salt cfn ce salt)) /\
  (!es. extend_copy_outputs reserved (compile_create_ctor_args cfn ce es))
Proof
  strip_tac >> conj_tac
  >- (Cases >> simp[compile_create_salt_def] >> emit_outputs_cases [extend_emit_lower_value]) >>
  Induct >> simp[compile_create_ctor_args_def, extend_copy_outputs_bind]
QED

Theorem extend_emit_create_call:
  (!env aty e. extend_copy_outputs reserved (cfn env aty e)) ==>
  extend_copy_outputs reserved (compile_create_call cfn ce ck has_salt rof args)
Proof
  strip_tac >> drule extend_emit_create_inputs >> strip_tac >>
  `!raw later es. extend_copy_outputs reserved
    (compile_create_blueprint_args cfn ce raw later es)` by
    (Cases >> simp[compile_create_blueprint_args_def] >> emit_outputs_cases [] >>
     disj2_tac >> chain_emit_outputs []) >>
  `!code value es salt. extend_copy_outputs reserved
    (compile_raw_create cfn ce code value es salt rof)` by
    (rpt gen_tac >> Cases_on `es = []` >> simp[compile_raw_create_def] >>
     emit_outputs_cases [extend_emit_lower_value] >>
     PairCases_on `x` >> simp[] >> emit_outputs_cases [extend_emit_lower_value]) >>
  Cases_on `ck` >> simp[compile_create_call_def] >>
  emit_outputs_cases [extend_emit_lower_value] >>
  rename1 `extend_copy_outputs _ (_ (result:operand # operand))` >> PairCases_on `result` >>
  simp[] >> emit_outputs_cases [extend_emit_lower_value]
QED

Theorem extend_emit_raw_call[simp]:
  extend_copy_outputs reserved (builtinSystem$compile_raw_call_outbuf n) /\
  extend_copy_outputs reserved builtinSystem$compile_msg_data_to_memory /\
  extend_copy_outputs reserved (builtinSystem$compile_raw_revert data) /\
  extend_copy_outputs reserved (builtinSystem$compile_selfdestruct dst) /\
  extend_copy_outputs reserved (builtinSystem$compile_raw_call_finish dest data len gas v
    ct n reverts outval outptr)
Proof
  Cases_on `ct` >>
  simp[builtinSystemTheory.compile_raw_call_outbuf_def,
       builtinSystemTheory.compile_msg_data_to_memory_def, compile_alloc_dynamic_def,
       builtinSystemTheory.compile_raw_revert_def, builtinSystemTheory.compile_selfdestruct_def,
       builtinSystemTheory.compile_raw_call_finish_def] >> emit_outputs_cases []
QED

Theorem extend_emit_return_state[local,simp]:
  extend_copy_outputs reserved (\st. (v st, st)) /\ extend_copy_outputs reserved ($, value)
Proof
  simp[extend_copy_outputs_def, extend_copy_output_frame_def, ci_mono_refl,
       loweringShapeDefsTheory.added_insts_def]
QED

fun explicit_emit_outputs rules =
  rpt (FIRST [step_emit_outputs,
              CHANGED_TAC (simp([LET_THM, compilerFirstEmissionTheory.state_pair_let_bind,
                                 SF ETA_ss] @ rules)),
              gen_tac, conj_tac, CHANGED_TAC pairarg_tac, IF_CASES_TAC,
              BasicProvers.TOP_CASE_TAC] >> BETA_TAC);

Theorem extend_emit_call:
  (!env aty e. extend_copy_outputs reserved (cfn env aty e)) ==>
  extend_copy_outputs reserved (compile_call cfn ce rt ty target args d)
Proof
  strip_tac >> Cases_on `target` >>
  TRY (rename1 `compile_call _ _ _ _ (ExtCall _ _ sigdata _) _ _` >> PairCases_on `sigdata`) >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  pure_rewrite_tac[compile_call_def] >>
  explicit_emit_outputs [extend_emit_create_call, extend_emit_internal_call_args,
    extend_emit_ext_positional, extend_emit_ext_keywords, extend_emit_multi_exprs,
    extend_emit_lower_value, builtinSystemTheory.compile_send_def]
QED

Theorem extend_emit_hashing[local,simp]:
  extend_copy_outputs reserved (builtinHashing$compile_keccak256_word v) /\
  extend_copy_outputs reserved (builtinHashing$compile_keccak256_bytes v) /\
  extend_copy_outputs reserved (builtinHashing$compile_keccak256_bytesm v n) /\
  extend_copy_outputs reserved (builtinHashing$compile_sha256_word v) /\
  extend_copy_outputs reserved (builtinHashing$compile_sha256_bytes v) /\
  extend_copy_outputs reserved (builtinHashing$compile_sha256_bytesm v n) /\
  extend_copy_outputs reserved (builtinHashing$compile_method_id_runtime ty v flag)
Proof
  simp[builtinHashingTheory.compile_keccak256_word_def,
    builtinHashingTheory.compile_keccak256_bytes_def, builtinHashingTheory.compile_keccak256_bytesm_def,
    builtinHashingTheory.compile_sha256_word_def, builtinHashingTheory.compile_sha256_bytes_def,
    builtinHashingTheory.compile_sha256_bytesm_def, builtinHashingTheory.compile_method_id_runtime_def,
    oneline builtinHashingTheory.compile_method_id_hash_def] >>
  explicit_emit_outputs [builtinHashingTheory.compile_keccak256_bytes_def,
                         builtinHashingTheory.compile_keccak256_bytesm_def] >>
  disj2_tac >> chain_emit_outputs []
QED

Theorem extend_emit_slices[local,simp]:
  extend_copy_outputs reserved (builtinBytes$compile_slice_calldata src len n) /\
  extend_copy_outputs reserved (builtinBytes$compile_slice_code src len n) /\
  extend_copy_outputs reserved (builtinBytes$compile_slice_extcode addr src len n) /\
  extend_copy_outputs reserved (builtinBytes$compile_slice_data n0 src off len n)
Proof
  simp[builtinBytesTheory.compile_slice_calldata_def, builtinBytesTheory.compile_slice_code_def,
       builtinBytesTheory.compile_slice_extcode_def, builtinBytesTheory.compile_slice_data_def] >>
  emit_outputs_cases [builtinBytesTheory.compile_slice_out_buf_def,
                      builtinBytesTheory.compile_assert_slice_bounds_def] >>
  PairCases_on `x` >> simp[] >> chain_emit_outputs []
QED

Theorem extend_emit_misc_builtins[local,simp]:
  extend_copy_outputs reserved (builtinMisc$compile_ecrecover x y z v) /\
  extend_copy_outputs reserved (builtinMisc$compile_ecadd_points x y) /\
  extend_copy_outputs reserved (builtinMisc$compile_ecmul_point x y) /\
  extend_copy_outputs reserved (builtinMisc$compile_blockhash x) /\
  extend_copy_outputs reserved (builtinMisc$compile_blobhash x) /\
  extend_copy_outputs reserved (builtinMisc$compile_ceil x n) /\
  extend_copy_outputs reserved (builtinMisc$compile_floor x n) /\
  extend_copy_outputs reserved (builtinMisc$compile_as_wei_value_int x n sg) /\
  extend_copy_outputs reserved (builtinMisc$compile_as_wei_value_decimal x n divr)
Proof
  simp[builtinMiscTheory.compile_ecrecover_def, builtinMiscTheory.compile_ecadd_points_def,
       builtinMiscTheory.compile_ecmul_point_def, builtinMiscTheory.compile_blockhash_def,
       builtinMiscTheory.compile_blobhash_def, builtinMiscTheory.compile_ceil_def,
       builtinMiscTheory.compile_floor_def, builtinMiscTheory.compile_as_wei_value_int_def,
       builtinMiscTheory.compile_as_wei_value_decimal_def] >> emit_outputs_cases [] >>
  disj2_tac >> chain_emit_outputs []
QED

Theorem extend_emit_simple_builtins[local,simp]:
  extend_copy_outputs reserved (compile_invert v ty ce) /\
  extend_copy_outputs reserved (builtinSimple$compile_builtin_abs v) /\
  extend_copy_outputs reserved builtinSimple$compile_builtin_calldatasize /\
  extend_copy_outputs reserved (builtinSimple$compile_builtin_len ctor imm v loc) /\
  extend_copy_outputs reserved (builtinMath$compile_addmod v y z) /\
  extend_copy_outputs reserved (builtinMath$compile_mulmod v y z) /\
  extend_copy_outputs reserved (builtinMath$compile_pow_mod256 v y)
Proof
  simp[oneline compile_invert_def, builtinSimpleTheory.compile_builtin_abs_def,
       builtinSimpleTheory.compile_builtin_calldatasize_def, builtinSimpleTheory.compile_builtin_len_def,
       builtinMathTheory.compile_addmod_def, builtinMathTheory.compile_mulmod_def,
       builtinMathTheory.compile_pow_mod256_def] >> emit_outputs_cases []
QED

Theorem extend_emit_acc[local]:
  (!env aty e. extend_copy_outputs reserved (cfn env aty e)) ==>
  extend_copy_outputs reserved (compile_acc cfn ce addr item)
Proof
  strip_tac >> Cases_on `item` >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  pure_rewrite_tac[compile_acc_def] >> explicit_emit_outputs [extend_emit_lower_value]
QED

Theorem extend_emit_membership_fold[local,simp]:
  (!es. extend_copy_outputs reserved (emit_membership_eqs needle es)) /\
  (!es v. extend_copy_outputs reserved (fold_membership_or v es)) /\
  (!es v. extend_copy_outputs reserved (fold_membership_and v es))
Proof
  rpt conj_tac >> Induct_on `es` >>
  simp[emit_membership_eqs_def, fold_membership_or_def, fold_membership_and_def,
       extend_copy_outputs_bind]
QED

Theorem extend_emit_membership[local,simp]:
  extend_copy_outputs reserved (compile_list_membership_in needle es) /\
  extend_copy_outputs reserved (compile_list_membership_notin needle es) /\
  extend_copy_outputs reserved (compile_var_array_membership ce needle vv ty yes)
Proof
  simp[compile_list_membership_in_def, compile_list_membership_notin_def,
       compile_var_array_membership_def] >> emit_outputs_cases [extend_emit_array_membership_loop]
QED

Theorem extend_emit_zero_words[local,simp]:
  !n. extend_copy_outputs reserved (builtinSimple$compile_zero_words dst n)
Proof
  Induct >> simp[builtinSimpleTheory.compile_zero_words_def, extend_copy_outputs_bind,
                 extend_copy_outputs_ignore]
QED

Theorem extend_emit_type_support[local,simp]:
  extend_copy_outputs reserved (builtinSimple$compile_builtin_empty_complex sz flag) /\
  extend_copy_outputs reserved (builtinBytes$compile_bytestring_src v) /\
  extend_copy_outputs reserved (builtinBytes$compile_extract32_load len v off) /\
  extend_copy_outputs reserved (compile_clamp_basetype v ty)
Proof
  simp[builtinSimpleTheory.compile_builtin_empty_complex_def,
       builtinBytesTheory.compile_bytestring_src_def, builtinBytesTheory.compile_extract32_load_def,
       builtinBytesTheory.compile_assert_slice_bounds_def, oneline compile_clamp_basetype_def] >>
  emit_outputs_cases []
QED

Theorem extend_emit_abi_payload[local,simp]:
  extend_copy_outputs reserved (compile_abi_encode_payload ce single vals tys dst) /\
  extend_copy_outputs reserved (builtinAbi$lower_abi_decode src info lo hi sz)
Proof
  simp[compile_abi_encode_payload_def, builtinAbiTheory.lower_abi_decode_def] >>
  emit_outputs_cases [cj 2 extend_emit_abi_encode, cj 1 extend_emit_abi_decode] >>
  disj2_tac >> chain_emit_outputs []
QED

Theorem extend_emit_type_builtin[local]:
  (!env aty e r. extend_copy_outputs r (cfn env aty e)) ==>
  extend_copy_outputs reserved (compile_type_builtin_dispatch_body cfn ce vt ty tb rt args)
Proof
  strip_tac >> Cases_on `tb` >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  pure_rewrite_tac[compile_type_builtin_dispatch_body_def] >>
  explicit_emit_outputs [compile_abi_encode_args_def, builtinAbiTheory.lower_abi_encode_def,
    extend_emit_ext_positional, extend_emit_lower_value]
QED

Theorem extend_emit_shift[local,simp]:
  extend_copy_outputs reserved (compile_shift value bits signed signed_amount)
Proof
  Cases_on `signed_amount` >> Cases_on `signed` >>
  simp[builtinMathTheory.compile_shift_def] >> chain_emit_outputs []
QED

Theorem extend_emit_builtin[local]:
  (!env aty e r. extend_copy_outputs r (cfn env aty e)) ==>
  extend_copy_outputs reserved (compile_builtin_dispatch_body cfn ce rt ty bi args)
Proof
  strip_tac >> Cases_on `bi` >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  pure_rewrite_tac[compile_builtin_dispatch_body_def] >>
  explicit_emit_outputs [extend_emit_lower_value, extend_emit_acc, extend_emit_multi_exprs,
    extend_emit_bool_chain, extend_emit_concat, extend_emit_tuple, extend_emit_array]
QED

Theorem extend_emit_modular_names[local,simp]:
  extend_copy_outputs reserved (compile_addmod_names ce rt aty a bty b mty m) /\
  extend_copy_outputs reserved (compile_mulmod_names ce rt aty a bty b mty m) /\
  extend_copy_outputs reserved (compile_powmod256_names ce rt aty a bty b)
Proof
  rpt conj_tac >> CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  pure_rewrite_tac[compile_addmod_names_def, compile_mulmod_names_def,
                   compile_powmod256_names_def] >> explicit_emit_outputs []
QED

Theorem extend_emit_expr_body[local]:
  (!env aty e r. extend_copy_outputs r (cfn env aty e)) /\
  (!rt bi args r. e = Builtin rt bi args ==> extend_copy_outputs r (bfn ce rt ty bi args)) /\
  (!vt tb rt args r. e = TypeBuiltin vt tb rt args ==>
     extend_copy_outputs r (tfn ce vt ty tb rt args)) ==>
  extend_copy_outputs reserved (compile_expr_body cfn bfn tfn ce ty e)
Proof
  Cases_on `e` >> simp[] >> strip_tac >>
  all_tac >~ [`compile_expr_body _ _ _ _ _ (IfExp _ _ _ _)`] >-
    (irule extend_emit_ifexp >> simp[extend_emit_lower_value]) >>
  all_tac >~ [`compile_expr_body _ _ _ _ _ (Builtin _ bi args)`] >-
    (Cases_on `exprSimHypsDefs$names_builtin bi args`
     >- (qpat_x_assum `exprSimHypsDefs$names_builtin _ _` mp_tac >>
         map_every qid_spec_tac [`args`, `bi`] >>
         recInduct exprSimHypsDefsTheory.names_builtin_ind >>
         simp[exprSimHypsDefsTheory.names_builtin_def] >>
         rpt strip_tac >> CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
         pure_rewrite_tac[compile_expr_body_def] >> simp[SF ETA_ss]) >>
     rename1 `Builtin rt bi args` >>
     `compile_expr_body cfn bfn tfn ce ty (Builtin rt bi args) = bfn ce rt ty bi args` by
       simp[FUN_EQ_THM, exprSimHypsDefsTheory.compile_expr_body_builtin_dispatch] >> simp[]) >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  pure_rewrite_tac[compile_expr_body_def] >>
  explicit_emit_outputs [vyperASTTheory.expr_type_def, extend_emit_subscript, extend_emit_attr,
                         extend_emit_struct, extend_emit_call, extend_emit_get_target]
QED

Theorem extend_emit_compile_expr_at[local]:
  (!ce ty e st reserved. EVERY (not_fresh_at st) reserved ==>
     extend_copy_output_frame reserved st (SND (compile_expr ce ty e st))) /\
  (!ce rt ty bi args st reserved. EVERY (not_fresh_at st) reserved ==>
     extend_copy_output_frame reserved st (SND (compile_builtin_dispatch ce rt ty bi args st))) /\
  (!ce vt ty tb rt args st reserved. EVERY (not_fresh_at st) reserved ==>
     extend_copy_output_frame reserved st
       (SND (compile_type_builtin_dispatch ce vt ty tb rt args st)))
Proof
  ho_match_mp_tac compile_expr_ind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> rpt strip_tac >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
  PURE_REWRITE_TAC [COND_CLAUSES] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  FIRST (map (irule o REWRITE_RULE [extend_copy_outputs_def])
    [extend_emit_expr_body, extend_emit_builtin, extend_emit_type_builtin]) >>
  simp[] >> rpt strip_tac >>
  PURE_REWRITE_TAC [exprCallBoundsTheory.expr_child_callback_def,
                    exprCallBoundsTheory.builtin_child_callback_def,
                    exprCallBoundsTheory.type_child_callback_def] >>
  fs[extend_copy_outputs_def] >> IF_CASES_TAC >>
  simp[exprCallBoundsTheory.invalid_expr_call_def, pairTheory.ELIM_UNCURRY,
       REWRITE_RULE [extend_copy_outputs_def] extend_copy_outputs_instruction] >>
  first_assum irule >> simp[]
QED

Theorem extend_emit_compile_expr:
  (!ce ty e reserved. extend_copy_outputs reserved (compile_expr ce ty e)) /\
  (!ce rt ty bi args reserved.
     extend_copy_outputs reserved (compile_builtin_dispatch ce rt ty bi args)) /\
  (!ce vt ty tb rt args reserved.
     extend_copy_outputs reserved (compile_type_builtin_dispatch ce vt ty tb rt args))
Proof
  simp[extend_copy_outputs_def, extend_emit_compile_expr_at]
QED

Definition extend_pointer_output_frame_def:
  extend_pointer_output_frame reserved a b <=>
    ci_mono a b /\
    !inst v. MEM inst (added_insts a b) /\
      is_pointer_preserving_op inst.inst_opcode /\ MEM v inst.inst_outputs ==>
      MEM v reserved \/ (~not_fresh_at a v /\ not_fresh_at b v)
End

Definition extend_pointer_outputs_def:
  extend_pointer_outputs reserved m <=>
    !a. EVERY (not_fresh_at a) reserved ==>
      extend_pointer_output_frame reserved a (SND (m a))
End

Theorem extend_pointer_outputs_from_copy:
  extend_copy_outputs reserved m ==> extend_pointer_outputs reserved m
Proof
  simp[extend_copy_outputs_def, extend_pointer_outputs_def,
       extend_copy_output_frame_def, extend_pointer_output_frame_def] >> metis_tac[]
QED

Theorem extend_pointer_output_frame_compose:
  extend_pointer_output_frame reserved a b /\ extend_pointer_output_frame reserved b c ==>
  extend_pointer_output_frame reserved a c
Proof
  simp[extend_pointer_output_frame_def] >> strip_tac >>
  `ci_mono a c /\ cs_extends a b /\ cs_extends b c /\
    a.cs_next_var <= b.cs_next_var /\ b.cs_next_var <= c.cs_next_var` by
    metis_tac[ci_mono_trans, ci_mono_def] >> simp[] >>
  drule_all added_insts_append >> disch_then SUBST1_TAC >>
  simp[MEM_APPEND] >> metis_tac[not_fresh_at_mono]
QED

Theorem extend_pointer_outputs_bind:
  extend_pointer_outputs reserved m /\ (!x. extend_pointer_outputs reserved (k x)) ==>
  extend_pointer_outputs reserved (comp_bind m k)
Proof
  simp[extend_pointer_outputs_def] >> rpt strip_tac >>
  Cases_on `m a` >> rename1 `m a = (x,b)` >> simp[comp_bind_def] >>
  `extend_pointer_output_frame reserved a b` by metis_tac[pairTheory.SND] >>
  `a.cs_next_var <= b.cs_next_var` by fs[extend_pointer_output_frame_def, ci_mono_def] >>
  `EVERY (not_fresh_at b) reserved` by (fs[EVERY_MEM] >> metis_tac[not_fresh_at_mono]) >>
  metis_tac[extend_pointer_output_frame_compose]
QED

Theorem extend_pointer_outputs_ignore:
  extend_pointer_outputs reserved m /\ extend_pointer_outputs reserved n ==>
  extend_pointer_outputs reserved (comp_ignore_bind m n)
Proof
  simp[comp_ignore_bind_def, extend_pointer_outputs_bind]
QED

Theorem extend_pointer_outputs_fresh:
  (!v. extend_pointer_outputs (v::reserved) (k v)) ==>
  extend_pointer_outputs reserved (comp_bind fresh_var k)
Proof
  simp[extend_pointer_outputs_def] >> rpt strip_tac >>
  Cases_on `fresh_var a` >> rename1 `fresh_var a = (v,b)` >>
  `b = a with cs_next_var := a.cs_next_var + 1 /\ b.cs_next_var = a.cs_next_var + 1 /\
   v = STRING #"%" (toString a.cs_next_var)` by gvs[fresh_var_def] >>
  `not_fresh_at b v /\ ~not_fresh_at a v` by
    metis_tac[loweringShapeRulesTheory.fresh_output_props] >>
  `ci_mono a b /\ cs_extends a b /\ added_insts a b = []` by
    fs[ci_mono_def, cs_extends_def, added_insts_def, state_insts_def, all_blocks_def] >>
  `a.cs_next_var <= b.cs_next_var` by simp[] >>
  `EVERY (not_fresh_at b) (v::reserved)` by (fs[EVERY_MEM] >> metis_tac[not_fresh_at_mono]) >>
  `extend_pointer_output_frame (v::reserved) b (SND (k v b))` by metis_tac[EVERY_DEF] >>
  qabbrev_tac `c = SND (k v b)` >>
  simp[comp_bind_def, extend_pointer_output_frame_def] >>
  `cs_extends b c /\ ci_mono b c` by fs[extend_pointer_output_frame_def, ci_mono_def] >>
  `added_insts a c = added_insts b c` by metis_tac[added_insts_append, APPEND] >>
  `b.cs_next_var <= c.cs_next_var` by fs[ci_mono_def] >>
  simp[] >> fs[extend_pointer_output_frame_def] >>
  metis_tac[ci_mono_trans, not_fresh_at_mono, MEM]
QED

Theorem extend_pointer_outputs_other_inst[simp]:
  ~is_pointer_preserving_op opc ==>
  extend_pointer_outputs reserved (emit_inst opc ops outs)
Proof
  simp[extend_pointer_outputs_def, extend_pointer_output_frame_def] >> rpt strip_tac >>
  Cases_on `emit_inst opc ops outs a` >> drule added_insts_emit_inst >>
  simp[ci_mono_emit_inst, mk_inst_def] >> strip_tac >> gvs[]
QED
