Theory extendRestoreEmitOutputs
Ancestors
  extendRestoreDecodeCopy exprLowering exprLoweringProps compileEnv emitHelper context builtinStrings
  abiEncoder venomInst vyperAST option list pred_set builtinSimple[qualified] fragFuel[qualified]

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
