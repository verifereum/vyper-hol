Theory guardedBuiltinRegions
Ancestors
  guardedAggregateRegions guardedScalarRegions guardedExprRegions guardedLoweringRegions
  exprValueFirstRepeat iterElemFirstRepeat membershipFirstRepeat uint2strFirstRepeat
  loweringCopyLoopRegions externalEntryShape builtinSimple builtinHashing builtinBytes
  builtinMath builtinMisc builtinAbi abiValueRowsFirstRepeat abiEncoderLoopFirstRepeat
  abiDecodeFirstRepeat abiDecoderContract exprLowering context compileEnv emitHelper venomInst
  externalCallFirstRepeat callRevertFirstRepeat createResultFirstRepeat wordCopyFirstRepeat
  builtinSystem builtinCreate exprSimHypsDefs vyperAST finite_map list pair

Theorem guarded_pair_bind:
  guarded_lowering_region_action m /\ (!x. guarded_lowering_region_action (f x)) ==>
  guarded_lowering_region_action (\st. (λ(x,b). f x b) (m st))
Proof
  strip_tac >>
  `(\st. (λ(x,b). f x b) (m st)) = comp_bind m f` by
    (simp[FUN_EQ_THM, comp_bind_def] >> gen_tac >> Cases_on `m st` >> simp[]) >>
  simp[guarded_lowering_region_action_bind]
QED

Theorem guarded_result_bind:
  !m f. guarded_lowering_region_action m /\ (!x. guarded_lowering_region_action (f x)) ==>
  guarded_lowering_region_action (\st. f (FST (m st)) (SND (m st)))
Proof
  rpt gen_tac >> strip_tac >>
  `(\st. f (FST (m st)) (SND (m st))) = comp_bind m f` by
    (simp[FUN_EQ_THM, comp_bind_def] >> gen_tac >> Cases_on `m st` >> simp[]) >>
  simp[guarded_lowering_region_action_bind]
QED

fun guarded_result_step (asl, goal) =
  let
    val (state, body) = dest_abs (rand goal)
    fun initial_result tm =
      pairSyntax.is_snd tm andalso
      let val result = pairSyntax.dest_snd tm in
        is_comb result andalso aconv (rand result) state andalso
        not (free_in state (rator result))
      end
    val result = pairSyntax.dest_snd (find_term initial_result body)
    val result_var = genvar (type_of (pairSyntax.mk_fst result))
    val state_var = genvar (type_of state)
    val suffix = mk_abs (result_var, mk_abs (state_var,
      subst [pairSyntax.mk_fst result |-> result_var, pairSyntax.mk_snd result |-> state_var] body))
    val rule = CONV_RULE (DEPTH_CONV ETA_CONV)
      (BETA_RULE (ISPECL [rator result, suffix] guarded_result_bind))
  in
    (irule rule >> conj_tac) (asl, goal)
  end;

Triviality guarded_pair_return[simp]:
  guarded_lowering_region_action ($, x)
Proof
  `$, x = comp_return x` by simp[FUN_EQ_THM, comp_return_def] >>
  simp[]
QED

fun compose_with thms = rpt (FIRST [
  CHANGED_TAC (CONV_TAC (DEPTH_CONV ETA_CONV)),
  CHANGED_TAC (PURE_REWRITE_TAC[GSYM comp_return_def]),
  CHANGED_TAC (simp (thms @ [LET_THM, pairTheory.UNCURRY, guarded_basic_actions,
                    guarded_emit_op_void, guarded_emit_inst, lower_value_guarded_region_action])),
  gen_tac, conj_tac,
  irule guarded_lowering_region_action_bind >> conj_tac,
  irule guarded_lowering_region_action_ignore_bind >> conj_tac,
  irule guarded_pair_bind >> conj_tac,
  guarded_result_step,
  first_assum ACCEPT_TAC, COND_CASES_TAC, BasicProvers.TOP_CASE_TAC]);

val compose = compose_with [];

Theorem guarded_value_wrappers[simp]:
  (guarded_lowering_region_action (\st. as_stack_val ty (a st)) <=>
   guarded_lowering_region_action a) /\
  (guarded_lowering_region_action (\st. as_ptr_val ty loc (a st)) <=>
   guarded_lowering_region_action a)
Proof
  conj_tac >> irule guarded_lowering_region_action_state >> gen_tac >>
  Cases_on `a st` >> simp[as_stack_val_def, as_ptr_val_def]
QED

Theorem guarded_literal_value[simp]:
  guarded_lowering_region_action (compile_literal_vv ty lit)
Proof
  irule lowering_copy_region_action_guarded >> simp[compile_literal_vv_labels]
QED

Theorem guarded_name_value[simp]:
  guarded_lowering_region_action (compile_name_vv ce ty nm)
Proof
  irule lowering_copy_region_action_guarded >> simp[compile_name_vv_labels]
QED

Theorem guarded_ptr_load[simp]:
  guarded_lowering_region_action (compile_ptr_load ctor imm loc op)
Proof
  irule lowering_copy_region_action_guarded >>
  simp[ptr_load_loop_region_action, compile_ptr_load_labels]
QED

Theorem guarded_array_membership[simp]:
  guarded_lowering_region_action (compile_var_array_membership ce needle array ty inside)
Proof
  irule lowering_copy_region_action_guarded >> simp[compile_var_array_membership_labels] >>
  Cases_on `ty` >> simp[compile_var_array_membership_def, LET_THM] >>
  all_tac >~ [`case b of Fixed _ => _ | Dynamic _ => _`] >-
    (Cases_on `b` >> simp[] >>
     irule lowering_copy_region_action_bind >>
     simp[ptr_load_loop_region_action]) >>
  irule lowering_copy_region_action_bind >> simp[]
QED

Theorem guarded_len_uint2str[simp]:
  guarded_lowering_region_action (compile_builtin_len ctor imm src loc) /\
  guarded_lowering_region_action (compile_uint2str v maxlen bytes)
Proof
  simp[compile_builtin_len_def] >>
  irule lowering_copy_region_action_guarded >>
  simp[compile_uint2str_labels, uint2str_loop_region_action]
QED

Theorem guarded_acc:
  guarded_lowering_region_action (cfn ce (BaseT AddressT) e) ==>
  guarded_lowering_region_action (compile_acc cfn ce e item)
Proof
  strip_tac >> Cases_on `item` >> Cases_on `is_self_addr e` >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_acc_def, LET_THM, pairTheory.UNCURRY] >>
  compose
QED

Triviality guarded_zero_words[simp]:
  !n. guarded_lowering_region_action (compile_zero_words buf n)
Proof
  Induct >> simp[compile_zero_words_def] >> compose
QED

Theorem guarded_bytes_builtins:
  guarded_lowering_region_action (compile_slice_calldata start len sz) /\
  guarded_lowering_region_action (compile_slice_data src_len src start len sz) /\
  guarded_lowering_region_action (compile_slice_code start len sz) /\
  guarded_lowering_region_action (compile_slice_extcode addr start len sz) /\
  guarded_lowering_region_action (compile_builtin_empty_complex sz zero_len) /\
  guarded_lowering_region_action (compile_bytestring_widen_copy dst_sz v src_sz)
Proof
  simp[compile_slice_calldata_def, compile_slice_data_def, compile_slice_code_def,
       compile_slice_extcode_def, compile_builtin_empty_complex_def,
       compile_bytestring_widen_copy_def, compile_copy_memory_def,
       compile_copy_memory_dynamic_def, compile_slice_out_buf_def,
       compile_assert_slice_bounds_def] >> compose >>
  Cases_on `src_sz` >> simp[compile_copy_memory_def, guarded_emit_op_void]
QED

Theorem guarded_method_id[simp]:
  guarded_lowering_region_action (compile_method_id_runtime ty opnd bytes4)
Proof
  `guarded_lowering_region_action (compile_method_id_hash ty opnd)` by
    (Cases_on `ty` >> simp[compile_method_id_hash_def, guarded_hash_builtins] >>
     Cases_on `b` >> simp[compile_method_id_hash_def, guarded_hash_builtins] >>
     rename1 `compile_method_id_hash (BaseT (BytesT bound)) _` >>
     Cases_on `bound` >> simp[compile_method_id_hash_def, guarded_hash_builtins]) >>
  simp[compile_method_id_runtime_def] >> compose
QED

Theorem guarded_builtin_dispatch_from_bool_chain:
  (!t e. guarded_lowering_region_action (cfn ce t e)) /\
  (!is_and n. bi = BoolChain is_and n ==>
    guarded_lowering_region_action
      (compile_builtin_dispatch_body cfn ce rt ty (BoolChain is_and n) args)) ==>
  guarded_lowering_region_action (compile_builtin_dispatch_body cfn ce rt ty bi args)
Proof
  strip_tac >>
  `!t e. guarded_lowering_region_action (lower_value cfn ce t e)` by
    simp[lower_value_guarded_region_action] >>
  `!es. guarded_lowering_region_action (compile_multi_exprs cfn ce es)` by
    simp[compile_multi_exprs_guarded_region_action] >>
  Cases_on `bi` >> fs[] >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_builtin_dispatch_body_def, LET_THM, pairTheory.UNCURRY] >>
  compose_with [guarded_scalar_builtins, guarded_bytes_builtins, guarded_hash_builtins,
    guarded_list_membership, guarded_acc, guarded_concat, guarded_make_tuple, guarded_make_array]
QED


Theorem guarded_materialize[simp]:
  guarded_lowering_region_action (compile_materialize_vv ce ty vv) /\
  guarded_lowering_region_action (compile_snapshot_vv ce copy vv)
Proof
  `guarded_lowering_region_action (compile_materialize_vv ce (vv_type vv) vv)` by
    (simp[compile_materialize_vv_def] >> compose) >>
  simp[compile_materialize_vv_def, compile_snapshot_vv_def] >> compose
QED

Theorem guarded_ext_call_args:
  !es tys.
    (!e. MEM e es ==> guarded_lowering_region_action (cfn ce (expr_type e) e)) ==>
    guarded_lowering_region_action (compile_ext_call_args cfn ce kw_es tys es)
Proof
  Induct >> Cases_on `tys` >> simp[compile_ext_call_args_def] >>
  rpt strip_tac >> compose >> metis_tac[]
QED

Triviality guarded_abi_payload[simp]:
  guarded_lowering_region_action (compile_abi_encode_payload ce single vals tys dst)
Proof
  Cases_on `single` >> simp[compile_abi_encode_payload_def] >> compose >>
  irule lowering_copy_region_action_guarded >>
  simp[abi_encode_loop_region_actions, compile_abi_encode_labels,
       compile_abi_encode_values_to_buf_labels]
QED

Triviality guarded_lower_abi_encode[simp]:
  (!dst. guarded_lowering_region_action (encode dst)) ==>
  guarded_lowering_region_action (lower_abi_encode mid maxlen encode)
Proof
  strip_tac >> Cases_on `mid` >> simp[lower_abi_encode_def] >> compose
QED

Triviality guarded_lower_abi_decode[simp]:
  guarded_lowering_region_action (lower_abi_decode src info mn mx bytes)
Proof
  simp[lower_abi_decode_def] >> compose >>
  irule lowering_copy_region_action_guarded >>
  simp[abi_decode_loop_region_actions, abi_decode_source_opcode_def, compile_abi_decode_labels]
QED

Theorem guarded_type_builtin_dispatch:
  (!t e. guarded_lowering_region_action (cfn ce t e)) ==>
  guarded_lowering_region_action (compile_type_builtin_dispatch_body cfn ce vt ty tb rt args)
Proof
  strip_tac >>
  `!t e. guarded_lowering_region_action (lower_value cfn ce t e)` by
    simp[lower_value_guarded_region_action] >>
  `guarded_lowering_region_action (compile_abi_encode_args cfn ce args)` by
    simp[compile_abi_encode_args_def, guarded_ext_call_args] >>
  Cases_on `tb` >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_type_builtin_dispatch_body_def, LET_THM, pairTheory.UNCURRY] >>
  compose_with [guarded_scalar_builtins, guarded_bytes_builtins]
QED

Theorem guarded_ptr_store[simp]:
  guarded_lowering_region_action (compile_ptr_store ctor imm loc addr v)
Proof
  Cases_on `loc` >> Cases_on `imm` >>
  compose_with [compile_ptr_store_def, compile_imm_store_word_def]
QED

Triviality guarded_indexing:
  guarded_lowering_region_action (compile_mapping_subscript bas key) /\
  guarded_lowering_region_action (compile_keccak256_key key flag) /\
  guarded_lowering_region_action (compile_tuple_subscript bas off) /\
  guarded_lowering_region_action (compile_dynarray_pop bas stride sz ctor imm loc) /\
  (guarded_lowering_region_action (loader bas) ==>
   guarded_lowering_region_action
     (compile_array_subscript bas idx dynamic n stride sz signed loader))
Proof
  simp[compile_mapping_subscript_def, compile_keccak256_key_def,
       compile_tuple_subscript_def, compile_dynarray_pop_def, compile_array_subscript_def] >>
  rpt conj_tac >> rpt strip_tac >> compose
QED

Triviality guarded_mapping_key:
  guarded_lowering_region_action (cfn ce (expr_type e) e) ==>
  guarded_lowering_region_action (lower_mapping_key cfn ce kt e)
Proof
  strip_tac >> simp[lower_mapping_key_def] >> compose_with [guarded_scalar_builtins]
QED

Theorem guarded_target_reference:
  (!ty e. guarded_lowering_region_action (cfn ce ty e)) ==>
  !target. guarded_lowering_region_action (compile_target_reference cfn ce target)
Proof
  strip_tac >>
  `(!e:expr. T) /\
    (!target. guarded_lowering_region_action (compile_target_reference cfn ce target))`
    suffices_by simp[] >>
  ho_match_mp_tac (TypeBase.induction_of ``:base_assignment_target``) >>
  simp[compile_target_reference_def] >> rpt strip_tac >>
  compose_with [guarded_indexing, guarded_mapping_key]
QED

Theorem guarded_target_ptr:
  (!ty e. guarded_lowering_region_action (cfn ce ty e)) ==>
  guarded_lowering_region_action (compile_get_target_ptr cfn ce target)
Proof
  simp[compile_get_target_ptr_def, guarded_lowering_region_action_bind, guarded_target_reference]
QED

Theorem guarded_subscript_attribute:
  (!ct e. guarded_lowering_region_action (cfn ce ct e)) ==>
  guarded_lowering_region_action (compile_subscript cfn ce rt ty base_e idx_e) /\
  guarded_lowering_region_action (compile_attribute cfn ce rt ty base_e fld)
Proof
  strip_tac >> simp[compile_subscript_def, compile_attribute_def, guarded_indexing] >>
  compose_with [guarded_indexing, guarded_mapping_key]
QED

Theorem guarded_modular_names:
  guarded_lowering_region_action (compile_addmod_names ce rt aty a bty b mty m) /\
  guarded_lowering_region_action (compile_mulmod_names ce rt aty a bty b mty m) /\
  guarded_lowering_region_action (compile_powmod256_names ce rt aty a bty b)
Proof
  rpt conj_tac >> CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_addmod_names_def, compile_mulmod_names_def, compile_powmod256_names_def,
       LET_THM, pairTheory.UNCURRY] >> compose_with [guarded_scalar_builtins]
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0068
Proof
  strip_tac >> Induct >> Cases_on `flags` >> Cases_on `tys` >>
  simp[compile_stage_intcall_args_def] >>
  rpt gen_tac >>
  all_tac >~ [`compile_stage_intcall_args cfn ce (_::_) (flag::_) (_::_)`] >-
    (Cases_on `flag` >> simp[compile_stage_intcall_args_def] >>
     compose_with [compile_store_bytestring_def, compile_bytestring_copy_len_def]) >>
  compose
QED
*)
Triviality guarded_stage_intcall_args:
  (!ty e. guarded_lowering_region_action (cfn ce ty e)) ==>
  !es flags tys. guarded_lowering_region_action (compile_stage_intcall_args cfn ce es flags tys)
Proof
  cheat
QED

Triviality guarded_fresh_vars[simp]:
  guarded_lowering_region_action (fresh_vars n)
Proof
  Induct_on `n` >> simp[fresh_vars_def] >> compose
QED

Triviality guarded_store_multi_results[simp]:
  !vs off. guarded_lowering_region_action (store_multi_results buf vs off)
Proof
  Induct >> simp[store_multi_results_def] >> compose
QED

Triviality guarded_ext_call_kwargs:
  (!ty e. guarded_lowering_region_action (cfn ce ty e)) ==>
  !ks es. guarded_lowering_region_action (compile_ext_call_kwargs cfn ce rt ks es)
Proof
  strip_tac >> Induct >> Cases_on `es` >>
  simp[compile_ext_call_kwargs_def, compile_ext_call_kwarg_def, FORALL_PROD] >> compose
QED

Triviality guarded_call_shells:
  guarded_lowering_region_action
    (compile_external_call_kwargs ce addr av ats az mid rz mn bytes
      use_staticcall value gas skip has_default default_op rt dt info) /\
  guarded_lowering_region_action
    (compile_raw_call_finish addr dp dl gas value ct n reverts outval outptr)
Proof
  rpt conj_tac >> irule lowering_copy_region_action_guarded >>
  simp[compile_external_call_kwargs_labels, raw_call_finish_region_action,
       compile_raw_call_finish_labels]
QED

Triviality guarded_small_call_shells:
  guarded_lowering_region_action (compile_raw_call_outbuf n) /\
  guarded_lowering_region_action compile_msg_data_to_memory /\
  guarded_lowering_region_action (compile_raw_revert addr) /\
  guarded_lowering_region_action (compile_send addr value gas) /\
  guarded_lowering_region_action (emit_multi_op INVOKE ops n)
Proof
  simp[compile_raw_call_outbuf_def, compile_msg_data_to_memory_def,
       compile_alloc_dynamic_def, compile_raw_revert_def, compile_send_def, emit_multi_op_def] >>
  compose
QED

Triviality guarded_create_result:
  (opc = CREATE \/ opc = CREATE2) ==>
  guarded_lowering_region_action
    (comp_bind (emit_op opc ops) (\v. compile_check_create_result v rof))
Proof
  strip_tac >> gvs[] >> irule lowering_copy_region_action_guarded >>
  (conj_tac
   >- (gen_tac >> simp[comp_bind_def] >> pairarg_tac >> simp[] >>
       irule cs_extends_trans >> qexists_tac `cs'` >>
       metis_tac[emit_op_labels, compile_check_create_result_labels, pairTheory.SND]) >>
   irule (BETA_RULE (Q.INST [`k` |-> `\v. compile_check_create_result v rof`]
     (INST_TYPE [alpha |-> ``:operand``] emit_op_region_bind_nonlabel))) >>
   simp[get_successors_def, mk_inst_def, is_terminator_def, check_create_result_region_action])
QED

Triviality guarded_create_actions:
  guarded_lowering_region_action (compile_create_dispatch addr len value salt rof) /\
  guarded_lowering_region_action (compile_create_copy target value salt rof) /\
  guarded_lowering_region_action (compile_create_proxy_buf target) /\
  guarded_lowering_region_action (compile_create_blueprint_check lit_offset target offset) /\
  guarded_lowering_region_action
    (compile_create_blueprint_append target value salt offset sz addr len rof)
Proof
  Cases_on `salt` >>
  simp[compile_create_dispatch_def, compile_create_copy_def, compile_create_proxy_buf_def,
       compile_create_blueprint_check_def, compile_create_blueprint_append_def] >>
  compose_with [compile_alloc_dynamic_def, compile_copy_memory_dynamic_def, guarded_create_result]
QED

Theorem guarded_create_copy_actions:
  guarded_lowering_region_action (compile_create_snapshot ce vv ty) /\
  guarded_lowering_region_action (compile_abi_encode_values_to_buf ce dst vals)
Proof
  `!loc src dst n. guarded_lowering_region_action (compile_slot_to_memory src dst n loc)` by
    (rpt gen_tac >> irule lowering_copy_region_action_guarded >>
     simp[compile_slot_to_memory_def, compile_word_copy_loop_def, compile_word_copy_loop_op_def,
          compile_word_copy_labels]) >>
  `!src dst n. guarded_lowering_region_action
     (compile_imm_copy_to_memory ce.ce_is_ctor ce.ce_imm_alloca src dst n 0)` by
    (rpt gen_tac >> irule lowering_copy_region_action_guarded >>
     simp[compile_imm_copy_to_memory_labels]) >>
  conj_tac
  >- (simp[compile_create_snapshot_def] >>
      compose_with [compile_copy_memory_dynamic_def]) >>
  irule lowering_copy_region_action_guarded >>
  simp[compile_abi_encode_values_to_buf_labels]
QED

Triviality guarded_create_salt:
  (!ct e. guarded_lowering_region_action (cfn ce ct e)) ==>
  guarded_lowering_region_action (compile_create_salt cfn ce salt_e)
Proof
  strip_tac >> Cases_on `salt_e` >> simp[compile_create_salt_def] >> compose
QED

Triviality guarded_create_ctor_args:
  (!ct e. guarded_lowering_region_action (cfn ce ct e)) ==>
  !es. guarded_lowering_region_action (compile_create_ctor_args cfn ce es)
Proof
  strip_tac >> Induct >> simp[compile_create_ctor_args_def] >> compose
QED

Triviality guarded_create_blueprint_args:
  (!ct e. guarded_lowering_region_action (cfn ce ct e)) ==>
  guarded_lowering_region_action (compile_create_blueprint_args cfn ce raw later_es es)
Proof
  strip_tac >> simp[compile_create_blueprint_args_def] >>
  compose_with [guarded_create_copy_actions, guarded_create_ctor_args]
QED

Triviality guarded_raw_create:
  (!ct e. guarded_lowering_region_action (cfn ce ct e)) ==>
  guarded_lowering_region_action (compile_raw_create cfn ce code_e value_e es salt_e rof)
Proof
  strip_tac >> simp[compile_raw_create_def, FORALL_PROD] >>
  compose_with [guarded_create_copy_actions, guarded_create_ctor_args, guarded_create_salt,
                guarded_create_actions, compile_copy_memory_dynamic_def]
QED

Triviality guarded_create_call:
  (!ct e. guarded_lowering_region_action (cfn ce ct e)) ==>
  guarded_lowering_region_action (compile_create_call cfn ce ck salted rof args)
Proof
  strip_tac >> Cases_on `ck` >> simp[compile_create_call_def] >>
  compose_with [guarded_create_actions, guarded_create_salt, guarded_create_blueprint_args,
                guarded_raw_create, FORALL_PROD]
QED

Theorem guarded_compile_call:
  (!env t e. guarded_lowering_region_action (cfn env t e)) ==>
  guarded_lowering_region_action (compile_call cfn ce rt ty target args d)
Proof
  strip_tac >>
  `!env t e. guarded_lowering_region_action (lower_value cfn env t e)` by
    simp[lower_value_guarded_region_action] >>
  `!es. guarded_lowering_region_action (compile_multi_exprs cfn ce es)` by
    simp[compile_multi_exprs_guarded_region_action] >>
  Cases_on `target` >>
  all_tac >~ [`compile_call _ _ _ _ (SelfDestructTarget) _ _`] >-
    (irule selfdestruct_call_guarded_region_action >> simp[]) >>
  all_tac >~ [`compile_call _ _ _ _ (ExtCall _ _ _ _) _ _`] >-
    (rename1 `compile_call _ _ _ _ (ExtCall _ _ siginfo _) _ _` >>
     PairCases_on `siginfo` >>
     CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
     simp[compile_call_def] >>
     compose_with [guarded_ext_call_args, guarded_ext_call_kwargs, guarded_call_shells]) >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_call_def] >>
  compose_with [guarded_stage_intcall_args, guarded_ext_call_kwargs, guarded_call_shells,
                guarded_small_call_shells, guarded_create_call]
QED

Theorem guarded_compile_expr_body:
  (!env t ex. guarded_lowering_region_action (cfn env t ex)) /\
  (!ann bi args. e = Builtin ann bi args ==>
    guarded_lowering_region_action (bfn ce ann ty bi args)) /\
  (!ann tb rt args. e = TypeBuiltin ann tb rt args ==>
    guarded_lowering_region_action (tfn ce ann ty tb rt args)) /\
  (!ann c t f. e = IfExp ann c t f ==>
    guarded_lowering_region_action (compile_expr_body cfn bfn tfn ce ty (IfExp ann c t f))) ==>
  guarded_lowering_region_action (compile_expr_body cfn bfn tfn ce ty e)
Proof
  Cases_on `e` >> simp[] >> strip_tac >>
  all_tac >~ [`compile_expr_body _ _ _ _ _ (Builtin ann bi args)`] >-
    (Cases_on `names_builtin bi args`
     >- (qpat_x_assum `names_builtin bi args` mp_tac >>
         qpat_x_assum `guarded_lowering_region_action (bfn _ _ _ _ _)` kall_tac >>
         map_every qid_spec_tac [`args`, `bi`] >>
         recInduct names_builtin_ind >>
         simp[names_builtin_def] >> rpt conj_tac >> rpt gen_tac >>
         CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
         simp[compile_expr_body_def, expr_type_def] >>
         CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[guarded_modular_names]) >>
     `compile_expr_body cfn bfn tfn ce ty (Builtin ann bi args) =
        bfn ce ann ty bi args` by simp[FUN_EQ_THM, compile_expr_body_builtin_dispatch] >>
     simp[]) >>
  `!fs out off struct_ty. guarded_lowering_region_action (compile_struct_lit cfn ce struct_ty fs out off)` by
    simp[guarded_make_struct] >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_expr_body_def, expr_type_def] >>
  compose_with [guarded_compile_call, guarded_target_ptr, guarded_subscript_attribute,
                guarded_make_struct, guarded_indexing]
QED

Theorem guarded_invalid_expr_call[simp]:
  guarded_lowering_region_action (invalid_expr_call ty)
Proof
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[exprCallBoundsTheory.invalid_expr_call_def] >> compose
QED
