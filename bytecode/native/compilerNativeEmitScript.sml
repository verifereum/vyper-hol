(*
 * Build-time generator for the native (unchecked) bytecode parity runner.
 *
 * Exports, through EmitML's printer, the equations that EVAL uses for
 * compile_vyper and the parity fixture programs, so the same equations run as
 * compiled Standard ML. The O1 specialization is proved in HOL. The generated
 * code is trusted, not kernel-checked. See README.md in this directory.
 *)
Theory compilerNativeEmit
Ancestors compileVyper compileUnit evalCompiler evalCompilerSubsetAbiBuiltins evalCompilerSubsetAbiEvents
  evalCompilerSubsetAbiExternalCalls evalCompilerSubsetAbiExternal evalCompilerSubsetAbiInternalCalls
  evalCompilerSubsetBuiltins evalCompilerSubsetControlDeploy evalCompilerSubsetScalars evalCompilerSubsetState
  integer_word alist jsonToVyperCV vyperTestRunner supportedProgram asmOptimizer dispatchForTesting
  expMod venomPositionTrace functionInlinerDefs venomPassDispatcher
  icfAliasesEmit icfAliasPositionsEmit ircfReadersEmit ricfBlockEmit
  cfgReachEmit readonlyMemoryArgsEmit
Libs EmitML finite_mapLib wordsLib cv_typeLib memoryStoreWitnessLib

val o1_stage_schedules = ``
  FLAT (MAP (\stage. case stage of PS_MapFunctions passes => [passes]
                                 (* the inlining stage is not emitted *)
                                 | PS_InlineFunctions threshold => []
                                 | PS_DiscardAnalyses => [])
    (o1_pipeline_spec.ps_pre_walk_stages ++
     o1_pipeline_spec.ps_post_walk_stages))``;

Theorem o1_native_schedule_stages[local]:
  ^o1_stage_schedules =
  [[CFP_Simple VP_SimplifyCFG]; [CFP_Simple VP_DretDesugar]]
Proof
  EVAL_TAC
QED

val o1_schedules = let
  val fn_passes = rhs (concl (EVAL ``o1_pipeline_spec.ps_fn_passes``))
  val stages = rhs (concl o1_native_schedule_stages)
in fn_passes :: fst (listSyntax.dest_list stages) end;
val o1_passes = Lib.op_mk_set aconv
  (List.concat (map (fst o listSyntax.dest_list) o1_schedules));
val o1_pass_list = listSyntax.mk_list (o1_passes, ``:configured_fn_pass``);

(* The native fixture runner exports only O1. Specialize the dispatcher to
   the pipeline's passes and leave its checked runners in place. *)
val execute_native_o1_pass_def = let
  val rpolicy = mk_var ("rpolicy", ``:resolved_compiler_policy``)
  val pass = mk_var ("pass", ``:configured_fn_pass``)
  val unit = mk_var ("unit", ``:compilation_unit``)
  val supply = mk_var ("s", ``:ir_supply``)
  val ir_fn = mk_var ("fn", ``:ir_function``)
  val dispatcher = ``execute_configured_fn_pass``
  val native = mk_var ("execute_native_o1_pass", type_of dispatcher)
  fun arm (configured, otherwise) = let
    val call = list_mk_comb (dispatcher, [rpolicy, configured, unit, supply, ir_fn])
    val result = rhs (concl (SIMP_CONV (srw_ss())
      [venomPassDispatcherTheory.execute_configured_fn_pass_def] call))
  in boolSyntax.mk_cond (mk_eq (pass, configured), result, otherwise) end
  val body = List.foldr arm ``NONE:fn_pass_output option`` o1_passes
in new_definition ("execute_native_o1_pass_def",
     mk_eq (list_mk_comb (native, [rpolicy, pass, unit, supply, ir_fn]), body)) end;

Theorem execute_native_o1_pass_correct[local]:
  MEM pass ^o1_pass_list ==>
  execute_configured_fn_pass rpolicy pass = execute_native_o1_pass rpolicy pass
Proof
  simp[listTheory.MEM] >> strip_tac >>
  gvs[FUN_EQ_THM, execute_native_o1_pass_def,
      venomPassDispatcherTheory.execute_configured_fn_pass_def]
QED

Theorem run_native_o1_fold_correct[local]:
  !passes unit s fn labels data.
    EVERY (\pass. runner rpolicy pass = other rpolicy pass) passes ==>
    run_configured_fn_pass_fold runner rpolicy passes unit s fn labels data =
    run_configured_fn_pass_fold other rpolicy passes unit s fn labels data
Proof
  Induct >> simp[venomFnScheduleRunnerTheory.run_configured_fn_pass_fold_def] >>
  rw[] >> simp[]
QED

Theorem run_native_o1_schedules_correct[local]:
  !names unit s.
    EVERY (\pass. runner rpolicy pass = other rpolicy pass) passes ==>
    run_named_fn_schedules runner rpolicy passes names unit s =
    run_named_fn_schedules other rpolicy passes names unit s
Proof
  Induct >- simp[venomPipelineRunnerTheory.run_named_fn_schedules_def] >>
  rpt strip_tac >>
  `!fn. run_configured_fn_pass_fold runner rpolicy passes unit s fn [] [] =
        run_configured_fn_pass_fold other rpolicy passes unit s fn [] []` by
    (gen_tac >> irule run_native_o1_fold_correct >> first_assum ACCEPT_TAC) >>
  simp[venomPipelineRunnerTheory.run_named_fn_schedules_def,
       venomFnScheduleRunnerTheory.run_configured_fn_passes_def]
QED

Theorem trace_pipeline_stage_hook[local]:
  run_pipeline_stage rpolicy stage unit s = trace_pipeline_stage rpolicy stage unit s
Proof
  Cases_on `stage` >>
  simp[venomPipelineRunnerTheory.run_pipeline_stage_def,
       venomPositionTraceTheory.trace_pipeline_stage_def,
       venomPositionTraceTheory.trace_venom_unit_def] >>
  BasicProvers.every_case_tac >>
  gvs[venomPositionTraceTheory.trace_venom_unit_def, pairTheory.pair_CASE_def] >>
  BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem trace_configured_fn_pass_hook[local]:
  trace_configured_fn_pass = execute_configured_fn_pass
Proof
  simp[FUN_EQ_THM, venomPositionTraceTheory.trace_configured_fn_pass_def] >>
  rpt gen_tac >> BasicProvers.TOP_CASE_TAC >>
  simp[venomPositionTraceTheory.trace_venom_function_def]
QED

Theorem trace_callee_first_hook[local]:
  run_callee_first rpolicy passes names unit s = trace_callee_first rpolicy passes names unit s
Proof
  simp[venomPipelineRunnerTheory.run_callee_first_def,
       venomPositionTraceTheory.trace_callee_first_def, trace_configured_fn_pass_hook,
       venomPositionTraceTheory.trace_venom_unit_def, pairTheory.pair_CASE_def] >>
  BasicProvers.TOP_CASE_TAC >> simp[]
QED

val trace_native_o1_pass = ``\rpolicy pass unit s fn.
  OPTION_MAP (\out. out with fpo_function := trace_venom_function out.fpo_function)
    (execute_native_o1_pass rpolicy pass unit s fn)``;

Theorem trace_native_o1_pass_correct[local]:
  MEM pass ^o1_pass_list ==>
  trace_configured_fn_pass rpolicy pass = (^trace_native_o1_pass) rpolicy pass
Proof
  strip_tac >> drule execute_native_o1_pass_correct >> strip_tac >>
  simp[FUN_EQ_THM, venomPositionTraceTheory.trace_configured_fn_pass_def] >>
  rpt gen_tac >> BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem run_native_o1_schedule[local]:
  EVERY (\pass. MEM pass ^o1_pass_list) passes ==>
  run_named_fn_schedules execute_configured_fn_pass rpolicy passes names unit s =
  run_named_fn_schedules execute_native_o1_pass rpolicy passes names unit s
Proof
  strip_tac >> irule run_native_o1_schedules_correct >>
  pure_rewrite_tac[listTheory.EVERY_MEM] >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
  rpt strip_tac >>
  irule execute_native_o1_pass_correct >>
  qpat_x_assum `EVERY _ _` (mp_tac o REWRITE_RULE [listTheory.EVERY_MEM]) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_then irule >>
  first_assum ACCEPT_TAC
QED

Theorem run_native_o1_position_schedule[local]:
  EVERY (\pass. MEM pass ^o1_pass_list) passes ==>
  run_named_fn_schedules trace_configured_fn_pass rpolicy passes names unit s =
  run_named_fn_schedules (^trace_native_o1_pass) rpolicy passes names unit s
Proof
  strip_tac >> irule run_native_o1_schedules_correct >>
  pure_rewrite_tac[listTheory.EVERY_MEM] >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
  rpt strip_tac >>
  irule (CONV_RULE (DEPTH_CONV BETA_CONV) trace_native_o1_pass_correct) >>
  qpat_x_assum `EVERY _ _` (mp_tac o REWRITE_RULE [listTheory.EVERY_MEM]) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_then irule >>
  first_assum ACCEPT_TAC
QED

fun specialize_o1_schedules theorem = let
  fun specialize passes = let
    val rule = INST [mk_var ("passes", type_of passes) |-> passes] (SPEC_ALL theorem)
    val premise = fst (dest_imp (concl rule))
  in MP rule (EQT_ELIM (EVAL premise)) end
in map specialize o1_schedules end;

fun specialize_o1_pipeline name rules = let
  val pipeline = ``run_venom_pipeline (K T) (K T) (K T) rpolicy o1_pipeline_spec unit``
  val stages = SIMP_CONV (srw_ss())
    [venomPipelineDriverTheory.run_venom_pipeline_def,
     venomPassScheduleTheory.o1_pipeline_spec_def,
     venomPassScheduleTheory.o1_fn_passes_def,
     venomPipelineRunnerTheory.run_pipeline_stages_def] pipeline
  val equation = CONV_RULE (RAND_CONV (SIMP_CONV (srw_ss())
    (venomPipelineRunnerTheory.run_mapped_functions_def ::
     specialize_o1_schedules run_native_o1_schedule @ rules))) stages
  val body = rhs (concl equation)
  val native = mk_var (name, ``:resolved_compiler_policy -> compilation_unit ->
                  pipeline_output option``)
  val def = new_definition (name ^ "_def",
    mk_eq (list_mk_comb (native, [``rpolicy:resolved_compiler_policy``,
                                ``unit:compilation_unit``]), body))
  val correct = save_thm (name ^ "_equation",
    TRANS equation (GSYM (SPEC_ALL def)))
in (def, correct) end;

val (native_o1_pipeline_def, native_o1_pipeline_equation) =
  specialize_o1_pipeline "native_o1_pipeline"
    [venomPipelineRunnerTheory.run_pipeline_stage_def,
     venomPipelineRunnerTheory.run_callee_first_def];
val (native_o1_position_pipeline_def, native_o1_position_pipeline_equation) =
  specialize_o1_pipeline "native_o1_position_pipeline"
    ([trace_pipeline_stage_hook, venomPositionTraceTheory.trace_pipeline_stage_def,
      trace_callee_first_hook, venomPositionTraceTheory.trace_callee_first_def,
      venomPassScheduleTheory.fn_pass_tag_def] @
     specialize_o1_schedules run_native_o1_position_schedule);

val () = computeLib.add_funs [execute_native_o1_pass_def, native_o1_pipeline_def,
                             native_o1_position_pipeline_def];

val () = computeLib.upd_compset finite_mapLib.add_finite_map_compset;
val () = computeLib.upd_compset (computeLib.add_thms [alistTheory.fmap_to_alist_FEMPTY]);
val () = computeLib.upd_compset (computeLib.add_thms [integer_wordTheory.i2w_pos]);
val () = computeLib.upd_compset (computeLib.add_thms
  [vyperPinFoldTheory.pin_fold_expr_def,
   vyperOriginFoldTheory.origin_fold_value_def]);

(* Static annotations read by holbuild; no-ops when the script runs. *)
fun holbuild_extra_outputs (_ : string list) = ();
val () = holbuild_extra_outputs ["compilerNativeML.sml",
                              "compilerNativePositionML.sml", ".hol/o2PassML.sml"];
fun holbuild_extra_deps (_ : string list) = ();
val () = holbuild_extra_deps
  ["../abi-codegen/oracle",
   "../builtin-forms/oracle",
   "../conversions/oracle",
   "../ctor-locals/oracle",
   "../custom-errors/oracle",
   "../external-calls/oracle",
   "../for-iterables/oracle",
   "../immutables/oracle",
   "../internal-defaults/oracle",
   "../internal-frames/oracle",
   "../internal-labels/oracle",
   "../memory-stores/oracle",
   "../name-collisions/oracle",
   "../narrow-elems/oracle",
   "../phi-pointers/oracle",
   "../raw-calls/oracle",
   "../slice-buffers/oracle",
   "../upstream-fixes/oracle",
   "../../tests/fixtures/load_timing/oracle"];

fun pr s = TextIO.print s;

(* ---------- fixtures: the hand-written program each main-corpus oracle
   file (python-o1-no-asm-opt/NAME.hex and python-o1-asm-opt/NAME.hex) is
   compiled from ---------- *)
val fixtures = [
  ("EMPTY", "empty.hex"),
  ("account_items_program", "account_items.hex"),
  ("add_arg_program", "add_arg.hex"),
  ("assert_bare_program", "assert_bare.hex"),
  ("assert_reason_program", "assert_reason.hex"),
  ("deploy_storage_program", "deploy_storage.hex"),
  ("ec_builtins_program", "ec_builtins.hex"),
  ("env_block_program", "env_block.hex"),
  ("env_message_core_program", "env_message_core.hex"),
  ("env_tx_chain_program", "env_tx_chain.hex"),
  ("event_log_program", "event_log.hex"),
  ("for_accum_program", "for_accum.hex"),
  ("for_break_program", "for_break.hex"),
  ("for_continue_program", "for_continue.hex"),
  ("for_pass_program", "for_pass.hex"),
  ("function_modes_program", "function_modes.hex"),
  ("hash_builtins_program", "hash_builtins.hex"),
  ("hashmap_read_program", "hashmap_read.hex"),
  ("hashmap_write_program", "hashmap_write.hex"),
  ("if_bool_program", "if_bool.hex"),
  ("if_join_program", "if_join.hex"),
  ("indexed_event_log_program", "indexed_event_log.hex"),
  ("internal_call_arg_program", "internal_call_arg.hex"),
  ("internal_call_program", "internal_call.hex"),
  ("local_uint_program", "local_uint.hex"),
  ("loops_program", "loops.hex"),
  ("mixed_event_log_program", "mixed_event_log.hex"),
  ("noop_program", "noop.hex"),
  ("raise_bare_program", "raise_bare.hex"),
  ("raise_reason_program", "raise_reason.hex"),
  ("return_arg_program", "return_arg.hex"),
  ("return_uint_program", "return_uint.hex"),
  ("scalar_arith_decimal_div_program", "scalar_arith_decimal_div.hex"),
  ("scalar_arith_decimal_mul_program", "scalar_arith_decimal_mul.hex"),
  ("scalar_arith_decimal_program", "scalar_arith_decimal.hex"),
  ("scalar_arith_decimal_sub_program", "scalar_arith_decimal_sub.hex"),
  ("scalar_arith_int_program", "scalar_arith_int.hex"),
  ("scalar_arith_pow_base_program", "scalar_arith_pow_base.hex"),
  ("scalar_arith_pow_program", "scalar_arith_pow.hex"),
  ("scalar_arith_uint_program", "scalar_arith_uint.hex"),
  ("scalar_arith_unsafe_int_program", "scalar_arith_unsafe_int.hex"),
  ("scalar_arith_unsafe_uint_program", "scalar_arith_unsafe_uint.hex"),
  ("scalar_bits_program", "scalar_bits.hex"),
  ("scalar_compare_eq_program", "scalar_compare_eq.hex"),
  ("scalar_compare_order_int_program", "scalar_compare_order_int.hex"),
  ("scalar_compare_order_uint_program", "scalar_compare_order_uint.hex"),
  ("scalar_convert_address_program", "scalar_convert_address.hex"),
  ("scalar_convert_bytes32_to_address_program", "scalar_convert_bytes32_to_address.hex"),
  ("scalar_convert_bytes32_to_bytes4_program", "scalar_convert_bytes32_to_bytes4.hex"),
  ("scalar_convert_bytes32_to_decimal_program", "scalar_convert_bytes32_to_decimal.hex"),
  ("scalar_convert_bytes_dynamic_program", "scalar_convert_bytes_dynamic.hex"),
  ("scalar_convert_bytes_fixed_program", "scalar_convert_bytes_fixed.hex"),
  ("scalar_convert_decimal_program", "scalar_convert_decimal.hex"),
  ("scalar_convert_int_to_decimal_program", "scalar_convert_int_to_decimal.hex"),
  ("scalar_convert_integer_program", "scalar_convert_integer.hex"),
  ("scalar_convert_uint_to_bytes32_program", "scalar_convert_uint_to_bytes32.hex"),
  ("scalar_decimal_bounds_program", "scalar_decimal_bounds.hex"),
  ("scalar_decimal_max_program", "scalar_decimal_max.hex"),
  ("scalar_decimal_min_program", "scalar_decimal_min.hex"),
  ("scalar_empty_program", "scalar_empty.hex"),
  ("scalar_integer_bounds_program", "scalar_integer_bounds.hex"),
  ("scalar_integer_max_int256_program", "scalar_integer_max_int256.hex"),
  ("scalar_integer_min_int256_program", "scalar_integer_min_int256.hex"),
  ("scalar_integer_min_uint8_program", "scalar_integer_min_uint8.hex"),
  ("scalar_literal_decimal_program", "scalar_literal_decimal.hex"),
  ("scalar_literals_bool_program", "scalar_literals_bool.hex"),
  ("scalar_literals_bytes_program", "scalar_literals_bytes.hex"),
  ("scalar_literals_int_small_program", "scalar_literals_int_small.hex"),
  ("scalar_literals_int_wide_program", "scalar_literals_int_wide.hex"),
  ("scalar_minmax_int_program", "scalar_minmax_int.hex"),
  ("scalar_minmax_uint_program", "scalar_minmax_uint.hex"),
  ("scalar_modular_program", "scalar_modular.hex"),
  ("scalar_shifts_program", "scalar_shifts.hex"),
  ("scalar_unary_program", "scalar_unary.hex"),
  ("scalar_wei_large_program", "scalar_wei_large.hex"),
  ("scalar_wei_small_program", "scalar_wei_small.hex"),
  ("scalar_widths_int_high_program", "scalar_widths_int_high.hex"),
  ("scalar_widths_int_low_program", "scalar_widths_int_low.hex"),
  ("scalar_widths_uint_high_program", "scalar_widths_uint_high.hex"),
  ("scalar_widths_uint_low_program", "scalar_widths_uint_low.hex"),
  ("storage_array_program", "storage_array.hex"),
  ("storage_dynarray_program", "storage_dynarray.hex"),
  ("storage_mapping_program", "storage_mapping.hex"),
  ("storage_read_program", "storage_read.hex"),
  ("storage_scalar_loop_program", "storage_scalar_loop.hex"),
  ("storage_struct_program", "storage_struct.hex"),
  ("storage_write_program", "storage_write.hex"),
  ("task090_external_arrays_program", "external_arrays.hex"),
  ("task090_external_dynamic_program", "external_dynamic.hex"),
  ("task090_external_scalars_program", "external_scalars.hex"),
  ("task090_external_struct_program", "external_struct.hex"),
  ("task090_interface_calls_program", "interface_calls.hex"),
  ("task090_mixed_event_types_program", "mixed_event_types.hex"),
  ("task090_internal_bytes_call_program", "internal_bytes_call.hex"),
  ("task090_internal_struct_call_program", "internal_struct_call.hex"),
  ("task090_internal_tuple_call_program", "internal_tuple_call.hex"),
  ("task090_send_value_program", "send_value.hex"),
  ("transient_scalar_program", "transient_scalar.hex"),
  ("two_external_program", "two_external.hex")];
fun program_term "EMPTY" = ``[] : toplevel list``
  | program_term p = Term [QUOTE p];

(* ---------- feature suites: each oracle directory SUITE/oracle relative to bytecode/ holds
   NAME.json (the annotated AST and storage layout Python compiled) beside
   NAME.hex; the program is the frontend's translation of the JSON, which the
   HOL checker must accept in runtime and deployment mode ---------- *)
val suite_fixtures = [
  ("abi-codegen", [
    "arr_dyn_of_fixed", "arr_string_arg", "arr_string_ret", "arr_struct_noclamp",
    "dec_bytes_unwrapT", "dec_uint_unwrapT", "enc_ensF_dynamic_tuple",
    "enc_ensT_bytes", "enc_multi",
    "flag256_arg", "flag256_array_arg", "st_string_field_arg", "tup_string_arg"]),
  ("builtin-forms", [
    "ceil_dec", "concat_bytes2", "concat_bytesn", "concat_one_bytes_arg",
    "concat_storage", "concat_string3", "concat_string3args", "concat_wide_local",
    "ext_code_slice",
    "extract32_addr", "extract32_bytes4", "extract32_default",
    "extract32_int128", "extract32_uint", "floor_dec", "len_bytes_arg",
    "len_concat", "p102_rbuf_bytes_ret_word_arg",
    "p103_rbuf_control_word_ret_concat_arg", "p58_int_bytes_local",
    "p94_rbuf_bytes_ret_concat_arg", "p97_rbuf_stack_tuple_ret_concat_arg",
    "p98_rbuf_mem_tuple_ret_concat_arg", "p99_rbuf_string_ret_concat_arg",
    "self_code_slice", "slice_bytes32", "struct_code_slice", "struct_data_slice",
    "uint2str_local"]),
  ("conversions", [
    "b4_to_i256", "bool_to_i8", "bys16_to_dec", "bys1_to_u8", "bys20_to_addr",
    "bys32_to_i8", "bys32_to_u8", "bys4_to_b4", "flag_to_b32", "lit_int_to_addr",
    "str_to_bys", "u160_to_b20", "u256_to_flag"]),
  ("ctor-locals", [
    "ctor_arg_ifelse_local", "ctor_arg_local_array", "ctor_bare_return",
    "ctor_for_range", "ctor_immutable_early_return", "ctor_local_across_call",
    "ctor_local_word"]),
  ("custom-errors", [
    "ce_assert_dynamic", "ce_assert_noargs", "ce_assert_static",
    "ce_raise_dynamic", "ce_raise_dynarray", "ce_raise_kwargs",
    "ce_raise_noargs", "ce_raise_static"]),
  ("external-calls", [
    "c03_iface_address_attr", "e04_ret_string", "e05_ret_bytes", "e19_gas_kw",
    "e21_default_ret", "e22_static_default", "e25_arg_strlit_short",
    "e26_arg_str_smaller", "e27_arg_dyn_smaller", "e29_default_ret_skip",
    "e30_default_ret_tuple", "e36_arg_bytes_literal", "e37_default_ret_string",
    "e38_default_ret_local_array", "e40_extcall_gas", "e41_staticcall_gas",
    "e42_extcall_gas_value_order", "e43_extcall_all_kwargs",
    "e44_skip_contract_check", "e45_default_ret_ifexp", "e46_arg_storage_str",
    "i02_iface_default_param", "i03_two_ifaces_same_name", "i09_iface_ret_iface",
    "i13_ext_fn_before_iface", "i15_iface_ret_iface_direct",
    "m10c_iface_storage_main", "s01_send", "s02_send_gas"]),
  ("for-iterables", [
    "f01_for_calldata_dynarray", "f03_for_storage_dynarray",
    "f04_for_storage_fixed", "f05_for_literal_list", "f06_for_calldata_fixed",
    "f20_for_list_of_vars", "f23_for_local_fixed", "f24_for_local_dynarray",
    "f38_for_storage_struct_field_arr_set", "f50_for_subscript_row",
    "f60_for_storage_dynarray_extcall", "f61_for_transient_dynarray_raw_call",
    "f62_for_storage_dynarray_send_internal",
    "f63_for_storage_dynarray_staticcall", "f64_for_storage_fixed_extcall",
    "g8_a_iter_struct_elem", "g8_a_iter_transient"]),
  ("immutables", [
    "i01_immut_uint", "i06_multiple_immutables", "i08_immut_read_in_ctor",
    "i09_immut_widen_bytes",
    "p23_imm_uint256", "p24_imm_uint8", "p25_imm_address",
    "p29b_imm_multi_nostr", "p59_imm_with_runtime_internal"]),
  ("internal-defaults", [
    "d01_int_default_word", "d02_int_default_partial", "d03_int_default_env",
    "d04_int_default_string", "d05_int_default_nested", "d06_int_default_constant"]),
  ("internal-frames", [
    "p01_int_local_word", "p02_int_local_string", "p03_int_local_array",
    "p04_int_local_struct", "p06_int_for_range", "p09_int_chain",
    "p10_int_diamond", "p21_for_body_call", "p39_int_local_clobber",
    "p40_int_for_clobber", "p41_int_local_and_call", "p47_len_of_string_call",
    "p74_int_ext_call", "p76_int_assert_raise", "p92_int_revert_branch"]),
  ("internal-labels", [
    "nm_int_deploy", "nm_int_entry", "p69_int_name_code_end",
    "p70_int_name_reachable", "p71_int_name_return_label", "p87_int_name_revert",
    "p88_int_name_fn_prefix", "p89_int_name_entry",
    "p90_int_name_fn_prefix_unused"]),
  ("memory-stores", [
    "a01_str_local_reassign", "a02_bytes_local_from_arg",
    "a09_local_array_from_storage", "a11_local_string_from_intcall",
    "a12_local_dynarray_from_arg",
    "append_immutable_to_memory", "append_immutable_to_storage",
    "append_storage_to_memory", "append_storage_to_storage",
    "append_transient_to_memory", "append_transient_to_storage",
    "arr_dyn_lit_word", "arr_local_elem_assign",
    "b20_dynarr_lit", "c01_ctrl_str_local_decl", "c03_annassign_empty_dynarray",
    "c04_annassign_empty_bytes", "c05_assign_empty_builtin_string",
    "c06_assign_empty_storage_dynarray", "c07_annassign_str_same_len",
    "c10_assign_empty_struct", "c11_annassign_empty_fixed_array",
    "c12_annassign_empty_bytes_ret", "c13_in_const_array_empty_elem",
    "c14_assign_const_alias_empty", "c15_assign_const_subscript_empty",
    "c16_assign_folded_empty_arrays",
    "dec_from_memory2", "e70_noData_live_mem2",
    "dflt_narrower_dynarray",
    "empty_dynarr_local", "empty_string_ret", "enc_in_assign",
    "long_bytes_literal", "long_string_literal", "method_id_lit",
    "p06_local_append_struct", "p15_local_append_bytes",
    "p16_return_tuple_bytes_widen", "p20_nested_pop",
    "p21_storage_field_append", "p22_memory_field_append",
    "p23_subscript_append", "p24_transient_field_append",
    "p25_complex_field_append", "p26_root_append",
    "p64_string_annassign_call", "r07_assert_storage_string_reason",
    "st_empty_ret", "st_forward_ref_lit", "st_nested_lit",
    "storage_one_word_array", "t01_tuple_assign_intcall",
    "t03_tuple_assign_abi_decode", "t04_tuple_assign_extcall",
    "t05_tuple_assign_storage_targets", "t06_tuple_assign_mixed_targets",
    "t07_tuple_assign_string_elems", "t08_tuple_assign_ret_type_mismatch",
    "t11_tuple_onew_decode_mem", "tup_nested_ret",
    "w01_return_intcall_dynarray_bytes_widen"]),
  ("narrow-elems", [
    "n01_intcall_tuple_narrow_str", "n02_intcall_dynarr_lit_narrow_str",
    "n03_struct_lit_narrow_str", "n04_intcall_tuple_wider_str",
    "n05_intcall_dynarr_lit_wider_str", "n06_struct_lit_wider_str",
    "n07_intcall_str_arg_wider", "n08_annassign_tuple_lit_wider_str",
    "n09_intcall_two_str_args_wider", "n10_intcall_dynarr_lit_wider_str_len",
    "n11_intcall_dynarr_lit_same_str"]),
  ("name-collisions", [
    "ctl_local_internal", "nm_arg_return_pc", "nm_arg_storage",
    "nm_ext_arg_return_pc", "nm_local_return_buf", "nm_local_storage_types",
    "nm_redeclared_local", "nm_redeclared_loop_var", "nm_transient_local"]),
  ("phi-pointers", [
    "ctl_ret_string_phi", "ctl_sarray_assign", "ifexp_bytes", "ifexp_bytes20",
    "ifexp_decimal", "ifexp_dynarray", "ifexp_flag", "ifexp_sarray",
    "ifexp_string", "ifexp_struct", "uint2str_arg"]),
  ("raw-calls", [
    "rc01_stmt_nooutsize", "rc02_outsize_ret", "rc03_value_gas", "rc04_static",
    "rc06_rof_false_bool", "rc07_rof_false_tuple", "rc10_msgdata",
    "rc11_msgdata_outsize", "rc12_msgdata_gas", "rc13_msgdata_value",
    "rc14_msgdata_rof", "rc15_msgdata_static", "rc17_nested_len",
    "rc19_dyn_data", "rc20_storage_data", "rc21_internal_value_gas_order",
    "rc22_bool_in_if", "rc25_stmt_argdata", "rc29_delegate"]),
  ("../tests/fixtures/load_timing", [
    "builtin_eager_read", "call_memory_pop", "call_storage_read",
    "conditional_memory_view", "conditional_snapshot", "pop_refill",
    "subscript_base_copy", "subscript_base_live"]),
  ("slice-buffers", [
    "slice_bytes_var", "slice_msg_data", "slice_msg_data_var",
    "slice_storage_bytes", "slice_string_lit"]),
  ("upstream-fixes", [
    "uf5236_ifexp_nested_narrow", "uf5256_tuple_widen_bytes",
    "uf5298_int_to_decimal_bound", "uf5331_ifexp_narrow_string"])];


(* The compilation each oracle is compared with: Python's O1 without the final
   assembly optimizer, and with it (python-o1-asm-opt). *)
fun no_asm_opt p = ``compile_vyper (K SOME) (o1_policy all_capabilities) ^p``;
fun asm_opt p = ``compile_vyper asm_opt_finalizer (o1_policy all_capabilities) ^p``;

(* Every fixture as (its .hex path under bytecode/, the compilation of its
   program).  The main corpus is also compared with the asm-opt oracles. *)
val all_fixtures =
  map (fn (p, h) => ("python-o1-no-asm-opt/" ^ h, no_asm_opt (program_term p))) fixtures @
  map (fn (p, h) => ("python-o1-asm-opt/" ^ h, asm_opt (program_term p))) fixtures @
  List.concat (map (fn (suite, names) => let val dir = suite ^ "/oracle" in
      map (fn n => (dir ^ "/" ^ n ^ ".hex",
                    no_asm_opt (memoryStoreWitnessLib.program ("../" ^ dir) n))) names end)
    suite_fixtures);
val () = pr ("fixtures: " ^ Int.toString (length all_fixtures) ^ "\n");

(* ---------- generic helpers ---------- *)
type key = string * string;  (* (Thy, Name) *)
val key_cmp = Lib.pair_compare (String.compare, String.compare);
fun key c = let val {Thy, Name, ...} = dest_thy_const c in (Thy, Name) end;
fun show (t, n) = t ^ "$" ^ n;
(* The definition being normalised, named in the Stuck messages of its code. *)
val eq_owner = ref "";
fun generic (t, n) = prim_mk_const {Thy = t, Name = n};
fun sanitize s = String.translate (fn c =>
  if Char.isAlphaNum c orelse c = #"_" then String.str c else "_") s;

(* Tarjan: dependencies before dependants, mutually recursive nodes grouped. *)
fun sccs (n : int) (edges : int -> int list) = let
  val indices = Array.array (n, ~1)
  val lowlinks = Array.array (n, ~1)
  val on_stack = Array.array (n, false)
  val next_index = ref 0
  val stack = ref ([] : int list)
  val groups = ref ([] : int list list)
  fun visit v = let
    val index = !next_index
    val () = next_index := index + 1
    val () = Array.update (indices, v, index)
    val () = Array.update (lowlinks, v, index)
    val () = Array.update (on_stack, v, true)
    val () = stack := v :: !stack
    fun edge w =
      if Array.sub (indices, w) = ~1 then
        (visit w;
         Array.update (lowlinks, v,
           Int.min (Array.sub (lowlinks, v), Array.sub (lowlinks, w))))
      else if Array.sub (on_stack, w) then
        Array.update (lowlinks, v,
          Int.min (Array.sub (lowlinks, v), Array.sub (indices, w)))
      else ()
    val () = List.app edge (edges v)
    fun pop acc = case !stack of
        [] => raise Fail "sccs: empty stack"
      | w :: rest =>
          (stack := rest; Array.update (on_stack, w, false);
           if w = v then w :: acc else pop (w :: acc))
  in
    if Array.sub (lowlinks, v) = index then groups := pop [] :: !groups else ()
  end
  val () = List.app (fn i => if Array.sub (indices, i) = ~1 then visit i else ())
                    (List.tabulate (n, fn i => i))
in rev (!groups) end;

(* Theory builds run in the script's directory; loading the script from the
   project root must not leave a copy of the module there. *)
val output_dir =
  if (OS.FileSys.access ("compilerNativeEmitScript.sml", [OS.FileSys.A_READ])
      handle OS.SysErr _ => false) then "."
  else "bytecode/native";

(* One emission into <module_name>ML.sml, whose structures are named after it. *)
datatype entry_set = Compile | Trace | PassDispatch;

fun emit (module_name, entry_set) = let
val position_trace = entry_set = Trace;
val pass_dispatch = entry_set = PassDispatch;
val all_fixtures = if pass_dispatch then [] else all_fixtures;

(* ---------- compset view ---------- *)
val rules_tab = List.foldl (fn (((n, t), trs), d) =>
    Redblackmap.insert (d, (t, n), trs))
  (Redblackmap.mkDict key_cmp) (computeLib.listItems (computeLib.the_compset ()));
fun rrules k = case Redblackmap.peek (rules_tab, k) of
    NONE => []
  | SOME trs => List.concat (map (fn clauses.RRules ths => ths | _ => []) trs);

(* ---------- natives ---------- *)
(* Constants implemented by compilerNativeRuntime.  Each maps to hn_<name>.
   Width-dependent results (result_width) get one instance per concrete
   result width, hn_<name>__<width>. *)
val native_names =
  (if pass_dispatch then
     [("While", ["OWHILE"]), ("bit", ["LOG2"]), ("finite_map", ["FMAP_MAP2"])]
   else []) @ [
  ("arithmetic", ["+", "-", "*", "DIV", "MOD", "EXP", "<=", ">", ">=", "MAX", "MIN",
                  "ODD", "EVEN", "DIV2", "FUNPOW", "NUMERAL", "BIT1", "BIT2", "ZERO"]),
  ("prim_rec", ["<", "PRE"]), ("num", ["SUC"]),
  ("words", ["n2w_itself", "w2n", "w2w_itself", "sw2sw_itself", "word_concat_itself",
             "word_extract_itself", "word_eq", "word_add", "word_sub", "word_mul",
             "word_2comp", "word_1comp", "word_and", "word_or", "word_xor", "word_lsl",
             "word_lsr", "word_ror", "word_rol", "word_msb", "word_lsb",
             "word_lo", "word_ls", "word_hi", "word_hs", "word_lt", "word_le", "word_gt",
             "word_ge", "word_sdiv", "word_bits", "word_slice",
             "word_bit", "word_index", "dimword", "INT_MIN", "INT_MAX", "UINT_MAX",
             "concat_word_list", "word_log2", "w2i", "n2w", "w2w", "sw2sw"]),
  ("integer", ["int_of_num", "int_neg", "Num", "int_lt", "int_le", "int_gt", "int_ge",
               "int_add", "int_sub", "int_mul", "int_div", "int_mod", "int_quot",
               "int_rem", "ABS"]),
  ("integer_word", ["i2w", "w2i"]),
  ("string", ["CHR", "ORD"]),
  ("finite_map", ["FEMPTY", "FUPDATE", "FLOOKUP", "FAPPLY", "FDOM", "FUNION", "DRESTRICT",
                  "fdomsub", "FEVERY", "FUPDATE_LIST", "FRANGE", "o_f"]),
  ("alist", ["fmap_to_alist"]),
  ("pred_set", ["EMPTY", "INSERT", "DIFF", "DELETE", "COMPL", "UNION", "INTER", "SUBSET"]),
  ("bool", ["IN", "!", "?", "?!", "@"]),
  ("min", ["==>", "@"]),
  ("list", ["LIST_TO_SET", "SET_TO_LIST", "GENLIST", "SNOC", "EL", "LENGTH"]),
  ("relation", ["RTC"]),
  ("toto", ["apto"]),
  ("fcp", ["dimindex"]),
  ("byte", ["byte_index", "get_byte", "set_byte", "word_of_bytes", "word_of_bytes_be",
            "word_to_bytes", "word_to_bytes_aux"]),
  ("bitstring", ["v2w", "w2v"])] @
  (if position_trace then
     [("venomPositionTrace", ["trace_venom_unit", "trace_venom_function"])]
   else []);
val result_width_names =
  [("words", "concat_word_list"), ("integer_word", "i2w"), ("byte", "word_of_bytes_be"),
   ("bitstring", "v2w")];
fun is_native ((kt, kn) : key) = List.exists (fn (t, ns) => t = kt andalso mem kn ns) native_names;
fun is_result_width k = mem k result_width_names;
val symbolic_names = [("+", "add"), ("-", "sub"), ("*", "mul"), ("<", "lt"), ("<=", "le"),
  (">", "gt"), (">=", "ge"), ("!", "forall"), ("?", "exists"), ("?!", "exists1"),
  ("@", "select"), ("==>", "imp")];
fun native_ml_name (_, n) = "hn_" ^
  (case List.find (fn (s, _) => s = n) symbolic_names of SOME (_, m) => m | NONE => sanitize n);

(* ---------- definitional rule selection ---------- *)
(* TypeBase.is_case recognises applied case terms, not the bare constant. *)
fun is_case_const c =
  same_const c (TypeBase.case_const_of (fst (dom_rng (type_of c)))) handle _ => false;
fun is_constructor c = TypeBase.is_constructor c orelse
  (case total dest_thy_const c of
     SOME {Thy = "pair", Name = ",", ...} => true
   | _ => false);
fun is_lit tm = numSyntax.is_numeral tm orelse
  can Literal.relaxed_dest_string_lit tm orelse can stringSyntax.fromHOLchar tm;
fun pattern_ok tm =
  is_var tm orelse is_lit tm orelse
  (let val (f, args) = strip_comb tm
   in is_const f andalso is_constructor f andalso List.all pattern_ok args end);
fun linear args = let val vs = List.concat (map free_vars args)
  in length vs = length (Lib.op_mk_set aconv vs) end;
fun definitional c th =
  let val body = snd (strip_forall (concl th)) in
    if is_imp body orelse not (is_eq body) then false else
    let val (f, args) = strip_comb (lhs body) in
      is_const f andalso same_const f c andalso List.all pattern_ok args andalso linear args
    end
  end;
(* An equation with no arguments defines the constant outright; extra compset
   rules for it (e.g. num_to_dec_string's specialisation) are dropped. *)
fun about c th = let val body = snd (strip_forall (concl th))
                     val body = if is_imp body then snd (dest_imp body) else body
  in is_eq body andalso same_const (fst (strip_comb (lhs body))) c end handle HOL_ERR _ => false;
(* When the compset states some equations with numeral patterns (TAKE's
   NUMERAL (BIT1 n)) or side conditions, the definitional ones alone would
   define a partial function; use the constant's definition instead. *)
val replaced : (key * string) list ref = ref [];
fun stored_def k = let
  val c = generic k
  val eqs = List.concat (map (fn (_, th) => List.filter (fn eq => about c (ASSUME eq))
              (map (snd o strip_forall) (strip_conj (concl th)))) (DB.definitions (#1 k)))
  fun recursion_combinator tm = is_const tm andalso
    mem (key tm) [("relation", "WFREC"), ("relation", "WF"), ("min", "@")]
in if not (null eqs) andalso List.all (fn eq => definitional c (ASSUME eq)) eqs andalso
      not (List.exists (can (find_term recursion_combinator)) eqs) then SOME eqs else NONE end;
(* Equations given here rather than taken from the compset: computable
   restatements, proved here, of definitions whose quantifiers EVAL leaves
   unevaluated in a term it later discards (native code is strict, so it needs
   them decided), and definitions EVAL does not use. *)
fun code_eqs th = map (snd o strip_forall o concl) (CONJUNCTS (SPEC_ALL th));
val code_equations = map (fn th => (key (fst (strip_comb (lhs (hd (code_eqs th))))), th))
  ((if pass_dispatch then [
  icf_aliases_step_list_equation,
  icf_collect_aliases_list_equation,
  icf_multi_defined_vars_equation,
  ircf_is_ret_buf_source_list_equation,
  ircf_try_forward_list_equation,
  fn_succ_lookup_equation,
  reachable_dfs_equation,
  rma_handle_invoke_list_equation,
  rma_analyze_fn_list_equation] else []) @ [
  prove (``lower_dload_invalidates_layout fn <=>
           EXISTS (\bb. EXISTS (\inst. inst.inst_opcode = DLOAD /\
                     LENGTH inst.inst_operands = 1 /\ LENGTH inst.inst_outputs = 1)
                   bb.bb_instructions) fn.fn_blocks``,
    rw[lowerDloadDefsTheory.lower_dload_invalidates_layout_def, listTheory.EXISTS_MEM,
       listTheory.LENGTH_EQ_NUM_compute] >> metis_tac[]),
  (* CV projections, used by the to_ functions that decode the JSON frontend's
     output; cv_compute evaluates them, so they are not in EVAL's compset. *)
  cvTheory.cv_fst_def, cvTheory.cv_snd_def,
  (* Binary-digit compset rules use HOL's internal numeral constructors. *)
  numposrepTheory.l2n_def]);
(* Proved rewrites applied to every right-hand side: they turn set
   inclusions over finite collections and bounded quantifiers into the list
   and finite-map functions that native code computes. *)
val pipeline_equation = if position_trace then native_o1_position_pipeline_equation
                        else native_o1_pipeline_equation;
val code_rewrites = (if pass_dispatch then [
  GSYM alistTheory.LENGTH_fmap_to_alist,
  prove (
    ``(left : ('a, 'b) fmap option) = right <=>
      case left of
        NONE => IS_NONE right
      | SOME m => case right of NONE => F | SOME n => m = n``,
    Cases_on `left` >> Cases_on `right` >> simp[]),
  prove (
    ``(s : effects) = {} <=>
      EVERY (\e. e NOTIN s)
        [Eff_STORAGE; Eff_TRANSIENT; Eff_MEMORY; Eff_FMP; Eff_IMMUTABLES;
         Eff_RETURNDATA; Eff_LOG; Eff_BALANCE; Eff_EXTCODE]``,
    rw[pred_setTheory.EXTENSION] >> eq_tac >> rw[] >> Cases_on `x` >> rw[]),
  prove (
    ``DISJOINT (s : effects) t <=>
      EVERY (\e. e NOTIN s \/ e NOTIN t)
        [Eff_STORAGE; Eff_TRANSIENT; Eff_MEMORY; Eff_FMP; Eff_IMMUTABLES;
         Eff_RETURNDATA; Eff_LOG; Eff_BALANCE; Eff_EXTCODE]``,
    rw[pred_setTheory.DISJOINT_DEF, pred_setTheory.EXTENSION] >>
    eq_tac >> rw[] >> Cases_on `x` >> rw[]),
  integer_wordTheory.UINT_MAX_def, integer_wordTheory.INT_MIN_def,
  integer_wordTheory.INT_MAX_def, wordsTheory.INT_MIN_def, wordsTheory.UINT_MAX_def,
  prove (
    ``{x | P x} = P``,
    rw[pred_setTheory.EXTENSION, pred_setTheory.GSPECIFICATION, pred_setTheory.SPECIFICATION]),
  prove (
    ``FUN_FMAP f (FDOM m) = FMAP_MAP2 (\(k,v). f k) m``,
    simp[ETA_THM, finite_mapTheory.FMAP_MAP2_def]),
  prove (
    ``FUN_FMAP f (FDOM m INTER p) =
       FMAP_MAP2 (\(k,v). f k) (DRESTRICT m p)``,
    simp[ETA_THM, finite_mapTheory.FMAP_MAP2_def, finite_mapTheory.FDOM_DRESTRICT])] else []) @ [pipeline_equation,
  prove (``FDOM m SUBSET s <=> FEVERY (\kv. FST kv IN s) m``,
    rw[finite_mapTheory.FEVERY_DEF, pred_setTheory.SUBSET_DEF]),
  prove (``set l SUBSET s <=> EVERY (\x. x IN s) l``,
    rw[pred_setTheory.SUBSET_DEF, listTheory.EVERY_MEM]),
  (* effect sets are compared with the empty set (DFT's entry_instructions);
     native sets are predicates, so test each effect instead *)
  prove (``(s : effects) = empty_effects <=>
           EVERY (\e. e NOTIN s)
             [Eff_STORAGE; Eff_TRANSIENT; Eff_MEMORY; Eff_FMP; Eff_IMMUTABLES;
              Eff_RETURNDATA; Eff_LOG; Eff_BALANCE; Eff_EXTCODE]``,
    rw[venomEffectsTheory.empty_effects_def, pred_setTheory.EXTENSION] >>
    eq_tac >> rw[] >> Cases_on `x` >> rw[]),
  (* alloc_limits_expr asks whether a builtin is a Slice *)
  prove (``(?n. bi = Slice n) <=> (case bi of Slice _ => T | _ => F)``,
    Cases_on `bi` >> rw[]),
  (* pin_fold_builtin asks whether an argument type is a BaseT *)
  vyperPinFoldTheory.pin_base_type_case,
  (* supported_program's quantifiers: the storage dynamic-array tests of
     supported_stmt and supported_append_target, and supported_iterator's
     general iterable *)
  prove (``(?vis mut dn slot.
              supported_variable_decl tops id =
                SOME (vis, mut, ArrayT ty (Dynamic dn), SOME slot)) <=>
           (case supported_variable_decl tops id of
              SOME (vis, mut, ArrayT ty' (Dynamic dn), SOME slot) => ty' = ty
            | _ => F)``,
    BasicProvers.every_case_tac >> gvs[]),
  prove (``(?vis mut elem dn slot.
              supported_variable_decl tops id =
                SOME (vis, mut, ArrayT elem (Dynamic dn), SOME slot) /\
              (mut = Storage \/ mut = Transient) /\ ~supported_full_word_type elem) <=>
           (case supported_variable_decl tops id of
              SOME (vis, mut, ArrayT elem (Dynamic dn), SOME slot) =>
                (mut = Storage \/ mut = Transient) /\ ~supported_full_word_type elem
            | _ => F)``,
    BasicProvers.every_case_tac >> gvs[]),
  (* supported_stmt's word Append to a non-top-level target *)
  prove (``(?dn. supported_target_info tops bindings target =
                   SOME (ValPT (ArrayT ty (Dynamic dn)))) <=>
           (case supported_target_info tops bindings target of
              SOME (ValPT (ArrayT ty' (Dynamic dn))) => ty' = ty
            | _ => F)``,
    BasicProvers.every_case_tac >> gvs[]),
  prove (``(?t c l r. x = IfExp t c l r) <=> (case x of IfExp _ _ _ _ => T | _ => F)``,
    Cases_on `x` >> rw[]),
  prove (``(!tgt nid. p = SOME tgt ==> FST (place_access tgt []) <> TopLevelNameTarget nid) <=>
           (case p of
              NONE => T
            | SOME tgt => (case FST (place_access tgt []) of
                             TopLevelNameTarget _ => F
                           | _ => T))``,
    BasicProvers.every_case_tac >> gvs[]),
  prove (``(!t abstract fid args drv. e = Call t (IntCall abstract fid) args drv ==>
             ?m nr rr ps ds b.
               supported_function_decl tops fid Internal = SOME (m,nr,rr,ps,ds,t,b)) <=>
           (case e of
              Call t (IntCall abstract fid) args drv =>
                (case supported_function_decl tops fid Internal of
                   SOME (m,nr,rr,ps,ds,t',b) => t' = t
                 | NONE => F)
            | _ => T)``,
    BasicProvers.every_case_tac >> gvs[]),
  prove (``(?bd. expr_type e = ArrayT ty bd /\ bound_length bd <= n) <=>
           (case expr_type e of
              ArrayT ty' bd => ty' = ty /\ bound_length bd <= n
            | _ => F)``,
    Cases_on `expr_type e` >> rw[EQ_IMP_THM]),
  GSYM listTheory.EXISTS_MEM, GSYM listTheory.EVERY_MEM,
  (* entry_instructions' no-effects test. *)
  prove (``(s:effects) = empty_effects <=> effects_to_list s = []``,
    rw[dftDefsTheory.effects_to_list_def, venomEffectsTheory.empty_effects_def,
       pred_setTheory.EXTENSION, listTheory.FILTER_EQ_NIL, EQ_IMP_THM] >>
    Cases_on `x` >> fs[])] @
  (* Inline polymorphic wrappers at the caller's concrete type.
     Include their function forms for partially applied occurrences. *)
  List.concat (map (fn th => let
    val eq = SPEC_ALL th
    val (_, args) = strip_comb (lhs (concl eq))
    val abstracted = List.foldr (fn (v, th) => ABS v th) eq args
    val eta = QCONV (DEPTH_CONV ETA_CONV) (lhs (concl abstracted))
  in [th, TRANS (GSYM eta) abstracted] end)
    [cfgDefsTheory.build_reachable_def, dfAnalyzeDefsTheory.df_fold_block_def,
     dominatorDefsTheory.compute_idom_def, dominatorDefsTheory.compute_dominated_def,
     prove (``fmp_plan_of_list kvs = FOLDR (\kv m. m |+ kv) FEMPTY kvs``,
       Induct_on `kvs` >> simp[fmpReclaimDefsTheory.fmp_plan_of_list_def, pairTheory.FORALL_PROD]),
     cv_typeTheory.to_word_def, sha2Theory.rotr_def, wordsTheory.l2w_def,
     wordsTheory.word_from_bin_list_def, wordsTheory.word_div_def,
     wordsTheory.word_mod_def, wordsTheory.word_quot_def,
     wordsTheory.word_rem_def, wordsTheory.word_asr_n2w,
     prove (``(i : int) ** (n : num) =
                if i < 0 /\ ODD n then ~&(Num i EXP n) else &(Num i EXP n)``,
       Cases_on `i` >> simp[integerTheory.INT_EXP, integerTheory.NUM_OF_INT] >>
       Cases_on `EVEN n` >>
       full_simp_tac std_ss
         [arithmeticTheory.ODD_EVEN, integerTheory.INT_EXP_NEG]),
     prove (``word_exp (b : 'a word) e =
                n2w (expMod$exp_mod_binary (w2n b) (w2n e) (dimword (:'a)))``,
       simp[wordsTheory.word_exp_def, expModTheory.exp_mod_binary_eqn,
            wordsTheory.ZERO_LT_dimword, wordsTheory.n2w_mod])]);
(* Some code rewrites match implications. Short-circuit the ones left over. *)
val rewrite_rhs_conv =
  QCONV (Ho_Rewrite.PURE_REWRITE_CONV code_rewrites) THENC
  QCONV (Ho_Rewrite.PURE_REWRITE_CONV [boolTheory.IMP_DISJ_THM]);
fun rewrite_rhs eq = mk_eq (lhs eq, rhs (concl (rewrite_rhs_conv (rhs eq))));
fun def_rules k = map rewrite_rhs (case Lib.assoc1 k code_equations of
    SOME (_, th) => code_eqs th
  | NONE => def_rules0 k)
and def_rules0 k = let
  val c = generic k
  val rules = List.filter (about c) (rrules k)
  val eqs = Lib.op_mk_set aconv
    (map (snd o strip_forall o concl) (List.filter (definitional c) rules))
  val eqs = if List.all (definitional c) rules then eqs
            else case stored_def k of
                   SOME d => (replaced := (k, "definition") :: !replaced; d)
                 | NONE => (replaced := (k, "PARTIAL") :: !replaced; eqs)
  (* Several catch-all equations (a definition plus a computable restatement,
     like lower_dload_invalidates_layout's): ML would only ever use the first,
     so keep one, preferring one without quantifiers. *)
  fun catch_all eq = List.all is_var (snd (strip_comb (lhs eq)))
  fun quantified eq = can (find_term (fn t => is_const t andalso
    mem (key t) [("bool", "!"), ("bool", "?"), ("bool", "?!"), ("min", "@")])) (rhs eq)
  val eqs = case List.filter catch_all eqs of
      _ :: _ :: _ => let val alls = List.filter catch_all eqs
                         val best = case List.find (not o quantified) alls of
                                      SOME eq => eq | NONE => hd alls
                     in List.filter (fn eq => not (catch_all eq) orelse aconv eq best) eqs end
    | _ => eqs
in case List.find (is_const o lhs) eqs of SOME eq => [eq] | NONE => eqs end;

(* Record field updates: derived from the accessor equations' constructor. *)
fun record_info k = let
  val c = generic k
  val (_, rty) = dom_rng (snd (dom_rng (type_of c)))
in
  case TypeBase.fields_of rty of
    [] => NONE
  | fields => let
      val (_, {ty = fty, ...}) = valOf (List.find (fn (_, {fupd, ...}) =>
          same_const fupd c) fields) handle Option => raise Fail "record_info"
      val idx = Lib.index (fn (_, {fupd, ...}) => same_const fupd c) fields
    in SOME (rty, fields, idx) end
end handle HOL_ERR _ => NONE;
fun fupd_rules k = case record_info k of
    NONE => []
  | SOME (rty, fields, idx) => let
      val cons = case TypeBase.constructors_of rty of [x] => x | _ => raise Fail "fupd"
      val (argtys, _) = strip_fun (type_of cons)
      val vars = mapi (fn i => fn ty => mk_var ("r" ^ Int.toString i, ty)) argtys
      val c = generic k
      val f = mk_var ("f", fst (dom_rng (type_of c)))
      val cons = Term.inst (match_type (snd (strip_fun (type_of cons))) rty) cons
      val c = Term.inst (match_type (snd (dom_rng (snd (dom_rng (type_of c))))) rty) c
      val pat = list_mk_comb (cons, vars)
      val newv = mapi (fn i => fn v => if i = idx then mk_comb (f, v) else v) vars
    in [mk_eq (list_mk_comb (c, [f, pat]), list_mk_comb (cons, newv))] end
    handle HOL_ERR _ => [];

(* ML names: c<i>_<name> for emitted constants, K<i>_<name> for constructors. *)
val name_tab : (key, string) Redblackmap.dict ref = ref (Redblackmap.mkDict key_cmp);
val name_count = ref 0;
fun ml_name prefix k = case Redblackmap.peek (!name_tab, k) of
    SOME s => s
  | NONE => let val s = prefix ^ Int.toString (!name_count) ^ "_" ^ sanitize (#2 k)
            in name_count := !name_count + 1;
               name_tab := Redblackmap.insert (!name_tab, k, s); s end;

(* toto values: equations apto C x y = rhs define C as a comparison function,
   which is how the runtime represents a toto. *)
fun toto_rules k = let
  val c = generic k
  val apto_rules = rrules (key ``toto$apto``)
  fun for_c eq = let val (l, r) = dest_eq (snd (strip_forall (concl eq)))
                     val (_, args) = strip_comb l
                 in case args of
                      [t, x, y] => if is_const t andalso same_const t c
                                   then let val f = list_mk_abs ([x, y], r)
                                        in SOME (mk_eq (mk_var ("^" ^ ml_name "c" k, type_of f), f)) end
                                   else NONE
                    | _ => NONE end
in List.mapPartial for_c apto_rules end;

(* ---------- closure ---------- *)
val seen : (key, unit) Redblackmap.dict ref = ref (Redblackmap.mkDict key_cmp);
val defs : (key * term list) list ref = ref [];
val missing : (key * string) list ref = ref [];
val natives_used : (key, unit) Redblackmap.dict ref = ref (Redblackmap.mkDict key_cmp);
val users : (key, key list) Redblackmap.dict ref = ref (Redblackmap.mkDict key_cmp);
fun note_user k u = users := Redblackmap.insert (!users, k,
  u :: (case Redblackmap.peek (!users, k) of NONE => [] | SOME l => l));
fun consts_of tm = find_terms is_const tm;
fun visit u c =
  let val k = key c
      val () = note_user k u in
    if isSome (Redblackmap.peek (!seen, k)) then () else
    (seen := Redblackmap.insert (!seen, k, ());
     if is_native k then natives_used := Redblackmap.insert (!natives_used, k, ())
     else if is_constructor c orelse is_case_const c then ()
     else if mem k [("bool", "COND"), ("bool", "LET"), ("min", "="), ("bool", "/\\"),
                    ("bool", "\\/"), ("bool", "~"), ("bool", "T"), ("bool", "F"),
                    ("bool", "ARB"), ("bool", "literal_case"), ("bool", "the_value")]
     then ()
     else
       let val eqs = case def_rules k of
                       [] => (case fupd_rules k of [] => toto_rules k | l => l)
                     | l => l
       in
         if null eqs then
           missing := (k, type_to_string (type_of (generic k))) :: !missing
         else (defs := (k, eqs) :: !defs;
               List.app (List.app (visit k) o consts_of o rhs) eqs)
       end)
  end;
(* ---------- entry points for programs read at run time ----------
   The JSON frontend runs as the emitted CV translation of
   translate_annotated_ast (vyperTestEmit), so its translated sources arrive
   as CV values.  These entries decode them with the CV representation's own
   to_ functions, annotate storage slots and compile, as the witness theories'
   prepare_check_input does by EVAL. *)
val translated_sources_ty = let
  val result_ty = snd (dom_rng (type_of ``translate_annotated_ast``))
in fst (pairSyntax.dest_prod (optionSyntax.dest_option result_ty)) end;
val annotate_slots_tm = let
  val c = ``annotate_sources_slots``
  val sources_ty = fst (dom_rng (snd (dom_rng (type_of c))))
  val c = Term.inst (match_type sources_ty translated_sources_ty) c
  val layout_ty = fst (dom_rng (type_of c))
  val l = mk_var ("layout", cvSyntax.cv)
  val s = mk_var ("sources", cvSyntax.cv)
in list_mk_abs ([l, s], list_mk_comb (c,
     [mk_comb (cv_typeLib.to_term_for layout_ty, l),
      mk_comb (cv_typeLib.to_term_for translated_sources_ty, s)])) end;
(* A linked unit: the layout import map and exports arrive as CV values too. *)
val annotate_slots_mods_tm = let
  val c = ``annotate_sources_slots_mods``
  val (layout_ty, rest_ty) = dom_rng (type_of c)
  val lmap_ty = fst (dom_rng rest_ty)
  val sources_ty = fst (dom_rng (snd (dom_rng rest_ty)))
  val c = Term.inst (match_type sources_ty translated_sources_ty) c
  val l = mk_var ("layout", cvSyntax.cv)
  val m = mk_var ("lmap", cvSyntax.cv)
  val s = mk_var ("sources", cvSyntax.cv)
in list_mk_abs ([l, m, s], list_mk_comb (c,
     [mk_comb (cv_typeLib.to_term_for layout_ty, l),
      mk_comb (cv_typeLib.to_term_for lmap_ty, m),
      mk_comb (cv_typeLib.to_term_for translated_sources_ty, s)])) end;
fun compile_mods_tm finalizer = let
  val exps_ty = ``:(string # num) list``
  val e = mk_var ("exps", cvSyntax.cv)
  val mods = mk_var ("mods", ``:(num option # toplevel list) list``)
in list_mk_abs ([mods, e],
     ``compile_vyper_mods ^finalizer (o1_policy all_capabilities) ^mods
         ^(mk_comb (cv_typeLib.to_term_for exps_ty, e))``) end;
val entries = [
  ("compile", ``compile_vyper_o1 (K SOME)``),
  ("compile_asm_opt", ``compile_vyper_o1 asm_opt_finalizer``),
  ("compile_sparse", ``compile_vyper_dispatch_for_testing Sparse``),
  ("annotate_sources_slots", annotate_slots_tm),
  ("compile_mods", compile_mods_tm ``K SOME : assembly_finalizer``),
  ("compile_mods_asm_opt", compile_mods_tm ``asm_opt_finalizer``),
  ("annotate_sources_slots_mods", annotate_slots_mods_tm),
  ("supported", ``\tops. supported_program tops /\ supported_program_deploy tops``),
  ("cv_num", ``\n. cv$Num n``),
  ("cv_pair", ``\a b. cv$Pair a b``)] @
  (if position_trace then [
    ("trace_unit_parts", ``\(u : compilation_unit).
       (u.cu_context.ctx_entry,u.cu_context.ctx_functions,u.cu_data_segment)``),
    ("trace_fn_parts", ``\(f : ir_function). (f.fn_name,f.fn_blocks)``),
    ("trace_block_parts", ``\(b : basic_block). (b.bb_label,b.bb_instructions)``),
    ("trace_inst_parts", ``\(i : instruction).
       (i.inst_opcode,python_stack_operands i.inst_opcode i.inst_operands,
        i.inst_outputs)``),
    ("trace_operand_parts", ``\(arg : operand). case arg of
       Lit w => ("lit",SOME (w2n w),"")
     | Var v => ("var",NONE,v)
     | Label l => ("label",NONE,l)``),
    ("trace_allocation_escapes", ``\(f : ir_function).
       let bpr = bp_analyze_fuel (concretize_memloc_fuel f) (cfg_analyze f) f in
       MAP (\b. MAP (\i.
         let vars = FILTER (\v. bp_get_ptrs bpr v <> [])
                      (fmp_escaping_operands i) in
           ~MEM i.inst_opcode [INVOKE; RET; RETFMP] /\
           2 <= LENGTH (nub_first vars) /\
           2 <= LENGTH (nub_first (FLAT
             (MAP (\v. MAP ptr_base (bp_get_ptrs bpr v)) vars))))
         b.bb_instructions) f.fn_blocks``),
    ("trace_section_parts", ``\(d : data_section). (d.ds_label,d.ds_items)``),
    ("trace_item_parts", ``\(item : data_item). case item of
       DataBytes bytes => (SOME bytes,"")
     | DataLabel label => (NONE,label)``)]
   else []);
fun pass_dispatch_entries () = let
val opcodes = listSyntax.mk_list
  (map (fn con => pairSyntax.mk_pair
    (stringSyntax.fromMLstring (String.map Char.toLower (#Name (dest_thy_const con))), con))
    (TypeBase.constructors_of ``:opcode``), ``:string # opcode``);

(* Specialize the block rule at the dispatch boundary using its proved
   equation. The function loop and the function step retain their HOL bodies. *)
val ricf_dispatch_equation =
  CONV_RULE (RAND_CONV (PURE_REWRITE_CONV
    [readonlyInvokeCopyFwdDefsTheory.ricf_transform_function_def,
     readonlyInvokeCopyFwdDefsTheory.ricf_function_step_def,
     ricf_pass_block_list_equation]))
    (REFL ``ricf_transform_function (icf_pin_block functions)
               fn_meta ctx_fns rma func``);

val dispatch = let
  val walk = fst (listSyntax.dest_list (rhs (concl venomPassScheduleTheory.o2_fn_passes_def)))
  val passes = [``CFP_Simple VP_SimplifyCFG``, ``CFP_Simple VP_DretDesugar``] @ walk
  val unit = mk_var ("unit", ``:compilation_unit``)
  val supply = mk_var ("s", ``:ir_supply``)
  val func = mk_var ("func", ``:ir_function``)
  val policy = ``<| rpol_target := all_capabilities;
                    rpol_frontend_dispatch := Linear;
                    rpol_final_assembly := FAP_Optimize |>``
  fun arm configured = let
    val call = ``execute_configured_fn_pass ^policy ^configured ^unit ^supply ^func``
    val body = rhs (concl (SIMP_CONV (srw_ss())
      [venomPassDispatcherTheory.execute_configured_fn_pass_def, ricf_dispatch_equation]
      call))
    val supported = if optionSyntax.is_none body then boolSyntax.F else boolSyntax.T
  in pairSyntax.mk_pair (supported, list_mk_abs ([unit, supply, func], body)) end
  val arms = map arm passes
in listSyntax.mk_list (arms, type_of (hd arms)) end;

in [
  ("dispatch", dispatch),
  ("opcodes", opcodes),
  ("make_inst", ``mk_inst``),
  ("make_func", ``\name noinline buffer returns fmp eom bounds forced bbs.
    mk_raw_function name
      (MAP (\(label, insts). <| bb_label := label; bb_instructions := insts |>) bbs)
    with <| fn_noinline := noinline;
            fn_call_abi := <| ica_has_memory_return_buffer := buffer;
                              ica_user_return_count := returns |>;
            fn_eom := eom;
            fn_bb_eom := FUPDATE_LIST FEMPTY bounds;
            fn_forced_alloc_positions := FUPDATE_LIST FEMPTY forced;
            fn_fmp_signature := OPTION_MAP
              (\(param, publishes). <| fms_has_fmp_param := param;
                                        fms_publishes := publishes |>) fmp |>``),
  ("read_func", ``\func.
    (func.fn_name, func.fn_noinline, func.fn_call_abi.ica_has_memory_return_buffer,
     func.fn_call_abi.ica_user_return_count,
     OPTION_MAP (\sig. (sig.fms_has_fmp_param, sig.fms_publishes)) func.fn_fmp_signature,
     MAP (\bb. (bb.bb_label,
       MAP (\i. (i.inst_opcode, i.inst_operands, i.inst_outputs)) bb.bb_instructions))
       func.fn_blocks)``),
  ("make_unit", ``\entry reserved funcs data.
    <| cu_context := mk_venom_context funcs entry with ctx_global_reserved := reserved;
       cu_data_segment := data |>``),
  ("make_data", ``\label items. <| ds_label := label; ds_items := items |>``),
  ("data_label", ``DataLabel``),
  ("data_bytes", ``\bytes. DataBytes (MAP n2w bytes)``),
  ("parts", ``\unit. (unit.cu_context.ctx_entry, unit.cu_context.ctx_functions)``),
  ("find_func", ``\unit name. lookup_unique_function name unit.cu_context.ctx_functions``),
  ("put_func", ``unit_with_current_fn``),
  ("seed_func", ``\unit func.
    case lookup_unique_function func.fn_name unit.cu_context.ctx_functions of
      SOME prior =>
        THE (unit_with_current_fn unit
               (func with fn_mems_used := prior.fn_mems_used))
    | NONE => unit with cu_context := unit.cu_context with ctx_functions :=
                unit.cu_context.ctx_functions ++ [func]``),
  ("isolated_supply", ``\counter func supply.
    supply with <| irs_next_var := counter; irs_used_vars := fn_ir_vars func |>``),
  ("next_id", ``\s. s.irs_next_inst``),
  ("next_var", ``\s. s.irs_next_var``),
  ("make_supply", ``\unit.
    let s = init_ir_supply unit in
    let alloc_ids = FLAT (MAP (\fn. MAP (\(a,p,sz). allocation_id a)
                                      fn.fn_mems_used)
                               unit.cu_context.ctx_functions) in
    s with <| irs_next_inst := FOLDL (\n id. MAX n (SUC id))
                                    s.irs_next_inst alloc_ids;
              irs_used_inst_ids := FOLDL (\ids id. if MEM id ids then ids else id::ids)
                                         s.irs_used_inst_ids alloc_ids |>``),
  ("pass_result", ``\res. (res.fpo_function, res.fpo_label_map, res.fpo_data_relabels,
                            res.fpo_supply)``),
  ("update_labels", ``\labels relabels unit.
    OPTION_MAP (apply_unit_data_relabels relabels) (apply_unit_label_map labels unit)``),
  ("stack_operands", ``python_stack_operands``),
  ("is_param", ``is_param_opcode``),
  ("mk_v", ``Var``), ("mk_l", ``Label``), ("mk_n", ``\n. Lit (n2w n)``),
  ("read_operand", ``\op. case op of Var v => ("v",v,0) | Label l => ("l",l,0)
                                  | Lit w => ("n","",w2n w)``),
  ("inline_pass", ``\unit.
     unit with cu_context := function_inliner_ctx 15 unit.cu_context``),
  ("prune_pass", ``\unit. prune_unit_fcg_unreachable unit (fcg_analyze unit.cu_context)``)] end;
val entries = if pass_dispatch then pass_dispatch_entries () else entries;
val root_terms = map #2 entries @ map #2 all_fixtures;
val () = List.app (List.app (visit ("", "ROOT")) o consts_of) root_terms;
fun users_of k = let val us = Lib.mk_set (Redblackmap.find (!users, k)) handle NotFound => []
  in String.concatWith " " (map show (List.take (us, Int.min (4, length us)))) end;
val () = pr ("defined constants: " ^ Int.toString (length (!defs)) ^ ", rules " ^
  Int.toString (List.foldl (fn ((_, l), n) => n + length l) 0 (!defs)) ^ "\n");
val () = pr ("natives used: " ^ String.concatWith " " (map (show o #1)
  (Redblackmap.listItems (!natives_used))) ^ "\n");
val () = pr ("missing (" ^ Int.toString (length (!missing)) ^ "):\n" ^
  String.concat (map (fn (k, s) => "  " ^ show k ^ " : " ^ s ^ "\n    used by " ^
    users_of k ^ "\n") (rev (!missing))));
val () = if null (!missing) then () else raise Fail "constants without equations";
val () = pr ("rules replaced (" ^ Int.toString (length (!replaced)) ^ "): " ^
  String.concatWith " " (map (fn (k, s) => show k ^ "=" ^ s) (rev (!replaced))) ^ "\n");

(* ---------- equation normalisation ---------- *)
val var_count = ref 0;
fun fresh_var ty = (var_count := !var_count + 1;
                    mk_var ("hv" ^ Int.toString (!var_count), ty));
fun is_raw_var v = is_var v andalso String.isPrefix "^" (fst (dest_var v));

(* Fully apply constructors, case constants and equality, so EmitML prints
   them as ML constructor applications, case expressions and infix =. *)
fun needed_arity c =
  if is_constructor c then
    (if same_const c pairSyntax.comma_tm then 2 else length (fst (strip_fun (type_of c))))
  else if is_case_const c then
    1 + length (TypeBase.constructors_of (fst (dom_rng (type_of c))))
  else if same_const c boolSyntax.equality then 2
  else 0;
fun eta_full tm =
  if is_abs tm then let val (v, b) = dest_abs tm in mk_abs (v, eta_full b) end
  else let
    val (h, args) = strip_comb tm
    val args = map eta_full args
    val h = if is_abs h then eta_full h else h
  in
    if is_const h andalso length args < needed_arity h then let
      val (argtys, _) = strip_fun (type_of (list_mk_comb (h, args)))
      val extra = List.take (argtys, needed_arity h - length args)
      val vs = map fresh_var extra
    in list_mk_abs (vs, list_mk_comb (h, args @ vs)) end
    else list_mk_comb (h, args)
  end;

fun rename_bound tm =
  if is_abs tm then let val (v, b) = dest_abs tm
                        val nv = fresh_var (type_of v)
                    in mk_abs (nv, rename_bound (subst [v |-> nv] b)) end
  else if is_comb tm then mk_comb (rename_bound (rator tm), rename_bound (rand tm))
  else tm;
fun rename_vars eq = let
  val fvs = free_vars eq
  val theta = map (fn v => v |-> fresh_var (type_of v)) (List.filter (not o is_raw_var) fvs)
in rename_bound (subst theta eq) end;

fun drop_literal_case tm =
  if is_abs tm then let val (v, b) = dest_abs tm in mk_abs (v, drop_literal_case b) end
  else if is_comb tm then let
    val (h, args) = strip_comb tm
  in
    if is_const h andalso same_const h ``literal_case`` andalso length args >= 2 then
      drop_literal_case (list_mk_comb (beta_conv (mk_comb (hd args, el 2 args))
                                       handle HOL_ERR _ => mk_comb (hd args, el 2 args),
                                       List.drop (args, 2)))
    else mk_comb (drop_literal_case (rator tm), drop_literal_case (rand tm))
  end
  else tm;

(* Uniform clause arity: peel leading (paired) abstractions of the right-hand
   side, or apply it to fresh variables, until every clause has as many
   arguments as the longest. *)
fun lam_depth tm = if pairSyntax.is_pabs tm then 1 + lam_depth (snd (pairSyntax.dest_pabs tm)) else 0;
fun uniform_arity eqs = let
  val arity = List.foldl Int.max 0 (map (fn eq => length (snd (strip_comb (lhs eq))) +
                                          (if length eqs = 1 then lam_depth (rhs eq) else 0)) eqs)
  fun pad eq = let
    val (l, r) = dest_eq eq
    val n = length (snd (strip_comb l))
  in
    if n >= arity then eq
    else if pairSyntax.is_pabs r then let
      val (vs, b) = pairSyntax.dest_pabs r
    in pad (mk_eq (mk_comb (l, vs), b)) end
    else let val v = fresh_var (fst (dom_rng (type_of r)))
         in pad (mk_eq (mk_comb (l, v), mk_comb (r, v))) end
  end
in map pad eqs end;

(* ---------- literals ---------- *)
val lit_decls : (string * string) list ref = ref [];  (* (ml text, var name) *)
fun hoist prefix text = case List.find (fn (t, _) => t = text) (!lit_decls) of
    SOME (_, v) => v
  | NONE => let val v = prefix ^ Int.toString (length (!lit_decls))
            in lit_decls := (text, v) :: !lit_decls; v end;
fun raw ty s = mk_var ("^" ^ s, ty);
fun num_text n = Arbnum.toString n;
(* Leading space: EmitML prints h::t without spaces, and ::# would lex as one
   symbolic identifier. *)
fun char_text c = " #\"" ^ String.toString (String.str c) ^ "\"";
fun concrete_width ty =
  SOME (Arbnum.toInt (fcpSyntax.dest_numeric_type (wordsSyntax.dest_word_type ty)))
  handle HOL_ERR _ => NONE;
fun is_char_lit tm = can stringSyntax.fromHOLchar tm;
fun is_string_lit tm = can Literal.relaxed_dest_string_lit tm andalso
                       type_of tm = stringSyntax.string_ty;
fun lits side tm =
  if numSyntax.is_numeral tm then
    let val n = num_text (numSyntax.dest_numeral tm) in
      if side = EmitML.LEFT then raw (type_of tm) ("(" ^ n ^ ":IntInf.int)")
      else raw (type_of tm) (hoist "numlit_" ("(" ^ n ^ " : IntInf.int)")) end
  else if is_string_lit tm then tm
  else if is_char_lit tm then raw (type_of tm) (char_text (stringSyntax.fromHOLchar tm))
  else if side = EmitML.RIGHT andalso wordsSyntax.is_n2w tm andalso
          numSyntax.is_numeral (rand tm) andalso isSome (concrete_width (type_of tm)) then
    raw (type_of tm) (hoist "wordlit_" ("hn_n2w " ^ Int.toString (valOf (concrete_width (type_of tm))) ^
          " (" ^ num_text (numSyntax.dest_numeral (rand tm)) ^ " : IntInf.int)"))
  else if is_const tm andalso same_const tm ``the_value`` then raw (type_of tm) "()"
  else if is_abs tm then let val (v, b) = dest_abs tm in mk_abs (v, lits side b) end
  else if is_comb tm then mk_comb (lits side (rator tm), lits side (rand tm))
  else tm;
fun literal_eq eq = let val (l, r) = dest_eq eq
                        val (f, args) = strip_comb l
                    in mk_eq (list_mk_comb (f, map (lits EmitML.LEFT) args), lits EmitML.RIGHT r) end;

(* Native nums have no SUC constructor: a clause f (SUC n) = r becomes
   f m = if m = 0 then ARB else let n = m - 1 in r, placed after the other
   clauses so that literal patterns still take priority. *)
fun suc_pattern eq = let
  val (l, r) = dest_eq eq
  val (f, args) = strip_comb l
  fun arg (a, (acc, conds, binds)) =
    if numSyntax.is_suc a then let
      val n = numSyntax.dest_suc a
      val () = if is_var n then () else raise Fail "nested SUC pattern"
      val m = fresh_var numSyntax.num
    in (m :: acc, mk_eq (m, numSyntax.zero_tm) :: conds,
        (n, numSyntax.mk_minus (m, numSyntax.term_of_int 1)) :: binds) end
    else (if can (find_term numSyntax.is_suc) a then raise Fail "SUC inside a pattern" else ();
          (a :: acc, conds, binds))
  val (args', conds, binds) = List.foldl arg ([], [], []) args
in
  if null conds then (false, eq)
  else (true, mk_eq (list_mk_comb (f, rev args'),
          mk_cond (list_mk_disj conds, raw (type_of r) ("(hn_nomatch " ^ Lib.mlquote (!eq_owner) ^ ")"),
                   List.foldl (fn ((n, e), b) => mk_let (mk_abs (n, b), e)) r binds)))
end;
fun suc_patterns eqs = let val es = map suc_pattern eqs
  in map #2 (List.filter (not o #1) es @ List.filter #1 es) end;

(* Sets and functions have no ML equality, nor do datatypes that contain
   them; HOL equality at such a type becomes hn_badeq, which raises Stuck when
   run.  Equality between finite maps is hn_fmap_eq, which is extensional. *)
fun noneq_ty seen ty =
  not (is_vartype ty) andalso
  let val {Thy, Tyop, Args} = dest_thy_type ty
      val k = (Thy, Tyop)
  in case k of
       ("min", "fun") => true
     | ("toto", "toto") => true
     | ("fcp", "cart") => false
     | _ => List.exists (noneq_ty seen) Args orelse
            (not (mem k seen) andalso
             List.exists (fn c => List.exists (noneq_ty (k :: seen)) (fst (strip_fun (type_of c))))
               (TypeBase.constructors_of (mk_thy_type {Thy = Thy, Tyop = Tyop,
                  Args = map (K alpha) Args}) handle HOL_ERR _ => []))
  end;
(* Quantifiers raise Stuck when run; they carry the definition they occur in. *)
val quantifiers = [("bool", "!"), ("bool", "?"), ("bool", "?!"), ("min", "@")];
fun badeq ty = raw ty ("(hn_badeq " ^ Lib.mlquote (!eq_owner) ^ ")");
fun is_eq_fmap ty = can finite_mapSyntax.dest_fmap_ty ty andalso
  let val (a, b) = finite_mapSyntax.dest_fmap_ty ty in
    not (noneq_ty [] a) andalso not (noneq_ty [] b) end;
fun fempty_text ty = let
  val (k, _) = finite_mapSyntax.dest_fmap_ty ty
in
  if k = stringSyntax.string_ty then "hn_FEMPTY_string"
  else if k = numSyntax.num then "hn_FEMPTY_num"
  else if k = pairSyntax.mk_prod (stringSyntax.string_ty, numSyntax.num) then
    "hn_FEMPTY_position"
  else if pass_dispatch orelse null (type_vars k) then "hn_FEMPTY_plain"
  else raise Fail ("polymorphic FEMPTY key in " ^ !eq_owner ^ ": " ^ type_to_string k)
end;
(* ARB: a placeholder that EVAL carries along unevaluated (an absent
   constructor's environment, say).  Native code needs a value, so ARB becomes
   a default value of its type: a nullary or non-recursive constructor applied
   to defaults.  A function-typed ARB raises Stuck when applied. *)
fun default_text seen ty =
  if is_vartype ty then raise mk_HOL_ERR "native" "default_text" "type variable" else
  let val {Thy, Tyop, Args} = dest_thy_type ty
      fun d t = default_text seen t
  in case (Thy, Tyop) of
      ("min", "bool") => "false"
    | ("min", "fun") => "(fn _ => hn_arb \"function\")"
    | ("num", "num") => "(0 : IntInf.int)"
    | ("integer", "int") => "(0 : IntInf.int)"
    | ("string", "char") => "#\"\\000\""
    | ("list", "list") => if hd Args = stringSyntax.char_ty then "\"\"" else "[]"
    | ("option", "option") => "NONE"
    | ("pair", "prod") => "(" ^ d (hd Args) ^ ", " ^ d (el 2 Args) ^ ")"
    | ("one", "one") => "()"
    | ("bool", "itself") => "()"
    | ("finite_map", "fmap") => fempty_text ty
    | ("fcp", "cart") => (case concrete_width ty of
                            SOME w => "(W (" ^ Int.toString w ^ ", 0))"
                          | NONE => raise mk_HOL_ERR "native" "default_text" "width")
    | k => if mem k seen then raise mk_HOL_ERR "native" "default_text" "recursive" else let
        val cs = TypeBase.constructors_of ty
        fun try c = let
          val c = Term.inst (match_type (snd (strip_fun (type_of c))) ty) c
          val args = fst (strip_fun (type_of c))
          val name = ml_name "K" (key c)
        in if null args then name
           else name ^ "(" ^ String.concatWith ", " (map (default_text (k :: seen)) args) ^ ")" end
        fun first [] = raise mk_HOL_ERR "native" "default_text" "no constructor"
          | first (c :: rest) = (try c handle HOL_ERR _ => first rest)
      in "(" ^ first cs ^ ")" end
  end;
fun guard_eq tm =
  if is_eq tm andalso is_eq_fmap (type_of (lhs tm)) then let val ty = type_of (lhs tm)
    in list_mk_comb (raw (ty --> ty --> bool) "hn_fmap_eq", [guard_eq (lhs tm), guard_eq (rhs tm)]) end
  else if is_eq tm andalso noneq_ty [] (type_of (lhs tm)) then let val ty = type_of (lhs tm)
    in list_mk_comb (badeq (ty --> ty --> bool), [guard_eq (lhs tm), guard_eq (rhs tm)]) end
  else if listSyntax.is_mem tm andalso noneq_ty [] (type_of (fst (listSyntax.dest_mem tm))) then
    let val (x, l) = listSyntax.dest_mem tm
    in list_mk_comb (badeq (type_of x --> type_of l --> bool), [guard_eq x, guard_eq l]) end
  else if is_abs tm then let val (v, b) = dest_abs tm in mk_abs (v, guard_eq b) end
  else if is_comb tm then mk_comb (guard_eq (rator tm), guard_eq (rand tm))
  else if is_const tm andalso key tm = ("bool", "ARB") then
    raw (type_of tm) (default_text [] (type_of tm)
                      handle HOL_ERR _ => "(hn_arb " ^ Lib.mlquote (!eq_owner) ^ ")")
  else if is_const tm andalso mem (key tm) quantifiers then
    raw (type_of tm) ("(" ^ native_ml_name (key tm) ^ " " ^ Lib.mlquote (!eq_owner) ^ ")")
  else tm;
fun guard_eq_rhs eq = mk_eq (lhs eq, guard_eq (rhs eq));

(* EmitML parenthesises neither a case expression nor a fn that ends a case
   arm or an if branch, so a following arm would be parsed as part of it.
   Wrapping them in the identity hn_paren makes EmitML print parentheses. *)
fun paren tm = mk_comb (raw (type_of tm --> type_of tm) "hn_paren", tm);
fun parens tm =
  if is_abs tm then let val (v, b) = dest_abs tm in mk_abs (v, parens b) end
  else if is_comb tm then let
    val (h, args) = strip_comb tm
  in
    if is_const h andalso is_case_const h then let
      val n = needed_arity h
      val (args0, extra) = (List.take (args, n), List.drop (args, n))
      val dty = type_of (hd args0)
      val arities = map (length o fst o strip_fun o type_of) (TypeBase.constructors_of dty)
      fun arm (k, b) = let
        val (vs, body) = strip_abs b
      in if length vs < k then parens b
         else let val (bvs, rest) = (List.take (vs, k), List.drop (vs, k))
                  val body' = parens (list_mk_abs (rest, body))
              in list_mk_abs (bvs, if is_abs body' then paren body' else body') end
      end
      val c = list_mk_comb (h, parens (hd args0) :: map arm (zip arities (tl args0)))
    in list_mk_comb (paren c, map parens extra) end
    else if is_cond tm then let
      val (c, t, e) = dest_cond tm
      fun br x = let val x' = parens x in if is_abs x' then paren x' else x' end
    in mk_cond (parens c, br t, br e) end
    (* EmitML ranks = below /\ and \/, but ML's andalso and orelse bind
       looser than =, so (a /\ b) = c would print as a andalso (b = c). *)
    else if is_eq tm then let
      val (l, r) = dest_eq tm
      fun side x = let val x' = parens x
                   in if is_conj x' orelse is_disj x' then paren x' else x' end
    in mk_eq (side l, side r) end
    else list_mk_comb (parens h, map parens args)
  end
  else tm;
fun parens_rhs eq = mk_eq (lhs eq, parens (rhs eq));

(* A record literal <| f1 := v1; ... |> is a chain of field updates on ARB.
   When every field is set, build the constructor application instead. *)
fun fupd_info c = if is_const c then (record_info (key c) handle Fail _ => NONE) else NONE;
fun update_value f =
  case strip_comb f of
    (k, [v]) => if is_const k andalso key k = ("combin", "K") then SOME v else NONE
  | _ => if is_abs f andalso not (free_in (bvar f) (body f)) then SOME (body f) else NONE;
fun record_literals tm =
  if is_abs tm then let val (v, b) = dest_abs tm in mk_abs (v, record_literals b) end
  else if not (is_comb tm) then tm
  else let
    val (h, args) = strip_comb tm
    val info = if length args = 2 then fupd_info h else NONE
    fun chain t acc =
      case strip_comb t of
        (u, [f, r]) =>
          (case (fupd_info u, update_value f) of
             (SOME (_, _, i), SOME v) =>
               chain r (if isSome (Lib.assoc1 i acc) then acc else (i, v) :: acc)
           | _ => NONE)
      | (a, []) => if is_const a andalso key a = ("bool", "ARB") then SOME acc else NONE
      | _ => NONE
  in
    case (info, chain tm []) of
      (SOME (_, fields, _), SOME vals) =>
        if length vals = length fields then let
          val rty = type_of tm
          val cons = hd (TypeBase.constructors_of rty)
          val cons = Term.inst (match_type (snd (strip_fun (type_of cons))) rty) cons
        in list_mk_comb (cons, List.tabulate (length fields, fn i =>
             record_literals (Lib.assoc i vals)))
        end
        else list_mk_comb (record_literals h, map record_literals args)
    | _ => list_mk_comb (record_literals h, map record_literals args)
  end;
fun record_literals_rhs eq = mk_eq (lhs eq, record_literals (rhs eq));

(* Strings: HOL's string is char list, and here it is an ML string, so string
   comparisons are not list traversals.  A string literal prints as one.  CONS
   and a case on a string become hn_scons and hn_scase.  A polymorphic
   constant whose generic type applies list to a type variable that is
   instantiated to char works on lists in ML, so its uses at char convert the
   arguments and result between strings and char lists (explode, implode). *)
val char_ty = stringSyntax.char_ty;
val string_ty = stringSyntax.string_ty;
fun ml_const_name c = let val k = key c in
  if is_native k then
    (if is_result_width k orelse mem k [("words", "n2w"), ("words", "w2w"),
          ("words", "sw2sw"), ("fcp", "dimindex"), ("words", "dimword")]
     then raise Fail ("string coercion of width-indexed native " ^ show k)
     else native_ml_name k)
  else if is_constructor c then ml_name "K" k
  else ml_name "c" k end;
(* Coercions between the instance's ML representation and the generic one:
   NONE when they agree. *)
fun is_char_list theta ty = case total listSyntax.dest_list_type ty of
    SOME a => is_vartype a andalso type_subst theta a = char_ty
  | NONE => false;
fun coercion theta to_generic ty =
  if is_vartype ty then NONE
  else if is_char_list theta ty then
    SOME (if to_generic then "String.explode" else "String.implode")
  else let
    val {Thy, Tyop, Args} = dest_thy_type ty
    val cs = map (coercion theta to_generic) Args
    fun get (SOME s) = s | get NONE = "(fn x => x)"
  in
    if List.all (not o isSome) cs then NONE
    else case ((Thy, Tyop), Args, cs) of
      (("list", "list"), _, [a]) => SOME ("(List.map " ^ get a ^ ")")
    | (("option", "option"), _, [a]) => SOME ("(Option.map " ^ get a ^ ")")
    | (("pair", "prod"), _, [a, b]) =>
        SOME ("(fn (x, y) => (" ^ get a ^ " x, " ^ get b ^ " y))")
    | (("min", "fun"), [a, _], [_, b]) =>
        SOME ("(fn f => fn x => " ^ get b ^ " (f (" ^
              get (coercion theta (not to_generic) a) ^ " x)))")
    | _ => raise Fail ("no string coercion through " ^ type_to_string ty)
  end;
(* List functions at char that have a string counterpart in the runtime, and
   membership-based list functions at string and num elements, which the
   runtime computes by sorting instead of pairwise comparison. *)
val instance_natives = [
  ((("list", "APPEND"), char_ty), "hn_sAPPEND"), ((("list", "LENGTH"), char_ty), "hn_sLENGTH"),
  ((("list", "FLAT"), char_ty), "hn_sFLAT"),
  ((("venomFnScheduleRunner", "list_subset"), string_ty), "hn_list_subset_str"),
  ((("venomFnScheduleRunner", "list_subset"), numSyntax.num), "hn_list_subset_num"),
  ((("list", "ALL_DISTINCT"), string_ty), "hn_ALL_DISTINCT_str"),
  ((("list", "ALL_DISTINCT"), numSyntax.num), "hn_ALL_DISTINCT_num"),
  ((("list", "nub"), string_ty), "hn_nub_str"), ((("list", "nub"), numSyntax.num), "hn_nub_num")];
val instance_natives_used : string list ref = ref [];
(* The constant behind each coerced use's raw text, so that the definition
   order (def_deps) still sees the dependency. *)
val coerced_consts : (string, key) Redblackmap.dict ref = ref (Redblackmap.mkDict String.compare);
fun string_const c =
  if key c = ("finite_map", "FEMPTY") then raw (type_of c) (fempty_text (type_of c))
  else if is_constructor c orelse is_case_const c then c else let
    val gty = type_of (generic (key c))
    val theta = match_type gty (type_of c)
  in case theta of
       [{redex, residue}] =>
         (case List.find (fn ((k, ty), _) => k = key c andalso ty = residue) instance_natives of
            SOME (_, f) => (instance_natives_used := f :: !instance_natives_used;
                            raw (type_of c) f)
          | NONE => raise mk_HOL_ERR "native" "string_const" "no instance native")
     | _ => raise mk_HOL_ERR "native" "string_const" "no instance native"
  end handle HOL_ERR _ => let
    val gty = type_of (generic (key c))
    val theta = match_type gty (type_of c)
  in case coercion theta false gty of
       NONE => c
     | SOME f => let val text = "(" ^ f ^ " " ^ ml_const_name c ^ ")"
       in coerced_consts := Redblackmap.insert (!coerced_consts, text, key c);
          raw (type_of c) text end
  end handle HOL_ERR _ => c;
fun is_string_cons c = is_const c andalso same_const c listSyntax.cons_tm andalso
  type_of c = (char_ty --> string_ty --> string_ty);
fun strings tm =
  if is_string_lit tm then tm
  else if is_abs tm then let val (v, b) = dest_abs tm in mk_abs (v, strings b) end
  else if is_comb tm then let
    val (h, args) = strip_comb tm
  in
    if is_string_cons h andalso length args = 2 then
      list_mk_comb (raw (type_of h) "hn_scons", map strings args)
    else if is_const h andalso is_case_const h andalso
            type_of (hd args) = string_ty then let
      val (s, n, f, extra) = case args of
          s :: n :: f :: extra => (s, n, f, extra)
        | _ => raise Fail "string case arity"
      val u = fresh_var oneSyntax.one_ty
      val thunk = mk_abs (u, strings n)
      val rty = type_of n
    in list_mk_comb (raw (string_ty --> type_of thunk --> type_of f --> rty) "hn_scase",
                     [strings s, thunk, strings f] @ map strings extra) end
    else list_mk_comb ((if is_const h then string_const h else strings h), map strings args)
  end
  else if is_const tm then string_const tm
  else tm;
(* Patterns stay as they are: a string literal or "" is an ML pattern, but
   CONS at char is not. *)
fun string_pattern_ok tm =
  is_string_lit tm orelse is_var tm orelse
  (let val (h, args) = strip_comb tm in
     not (is_string_cons h) andalso List.all string_pattern_ok args end);
(* A clause that takes a string apart in its pattern (TFL completes a pattern
   like "code" into one clause per character) has no ML pattern.  Such
   clauses become one final clause that tests them in turn: each test
   matches its clause's pattern with case expressions and returns SOME of the
   right-hand side or NONE.  Every clause is a theorem, so whenever several
   clauses match their right-hand sides agree, and the order of the tests
   does not matter. *)
fun has_string_cons tm =
  not (is_string_lit tm) andalso
  (let val (h, args) = strip_comb tm in
     is_string_cons h orelse List.exists has_string_cons args end);
fun match_pattern (p, x) body = let
  val none = optionSyntax.mk_none (optionSyntax.dest_option (type_of body))
in
  if is_var p then subst [p |-> x] body
  else if is_lit p then mk_cond (mk_eq (x, p), body, none)
  else let
    val (c, ps) = strip_comb p
    val ty = type_of x
    fun arm c' = let
      val c' = Term.inst (match_type (snd (strip_fun (type_of c'))) ty) c'
      val vs = map fresh_var (fst (strip_fun (type_of c')))
    in list_mk_abs (vs, if same_const c c'
                        then List.foldr (fn (pv, b) => match_pattern pv b) body (zip ps vs)
                        else none) end
  in boolSyntax.list_mk_icomb (TypeBase.case_const_of ty,
       x :: map arm (TypeBase.constructors_of ty)) end
end;
fun string_patterns eqs = let
  val (split, plain) = List.partition (List.exists has_string_cons o snd o strip_comb o lhs) eqs
in
  if null split then eqs else let
    val (f, args0) = strip_comb (lhs (hd split))
    val vs = map (fresh_var o type_of) args0
    val rty = type_of (rhs (hd split))
    fun test eq = List.foldr (fn (pv, b) => match_pattern pv b)
      (optionSyntax.mk_some (rhs eq)) (zip (snd (strip_comb (lhs eq))) vs)
    val r = fresh_var rty
    val cascade = List.foldr (fn (eq, rest) =>
        boolSyntax.list_mk_icomb (TypeBase.case_const_of (optionSyntax.mk_option rty),
          [test eq, rest, mk_abs (r, r)]))
      (raw rty ("(hn_nomatch " ^ Lib.mlquote (!eq_owner) ^ ")")) split
  in plain @ [mk_eq (list_mk_comb (f, vs), cascade)] end
end;
val string_pattern_defs : string list ref = ref [];
fun strings_eq eq = let
  val (l, r) = dest_eq eq
  val () = if List.all string_pattern_ok (snd (strip_comb l)) then ()
           else string_pattern_defs := !eq_owner :: !string_pattern_defs
in mk_eq (l, strings r) end;

fun normalise eqs =
  map (literal_eq o parens_rhs o guard_eq_rhs o rename_vars o strings_eq o record_literals_rhs o
       eta_full o drop_literal_case)
    (string_patterns (suc_patterns (uniform_arity eqs)));

val normal_defs = map (fn (k, eqs) => (eq_owner := show k; (k, normalise eqs))) (rev (!defs));
(* A program translated from JSON can hold record literals, so it goes through
   the same normalisation as an equation's right-hand side. *)
val fixture_terms = map (fn (h, tm) =>
    (eq_owner := h;
     (h, lits EmitML.RIGHT (parens (guard_eq (rename_vars (strings (record_literals (eta_full
       tm)))))))))
  all_fixtures;
val entry_terms = map (fn (name, tm) =>
    (name, lits EmitML.RIGHT (rename_vars (strings (eta_full tm))))) entries;
val () = pr ("normalised\n");
val () = pr ("instance natives used: " ^
  String.concatWith " " (Lib.mk_set (!instance_natives_used)) ^ "\n");
val () = if null (!string_pattern_defs) then ()
         else (pr ("string CONS patterns in: " ^
                   String.concatWith " " (Lib.mk_set (!string_pattern_defs)) ^ "\n");
               raise Fail "string CONS patterns")

(* ---------- types ---------- *)
val builtin_tyops = [("min", "bool"), ("min", "fun"), ("num", "num"), ("integer", "int"),
  ("string", "char"), ("list", "list"), ("option", "option"), ("pair", "prod"),
  ("one", "one"), ("fcp", "cart"), ("fcp", "bit0"), ("fcp", "bit1"), ("bool", "itself"),
  ("finite_map", "fmap"), ("toto", "toto")];
fun tyop_key ty = let val {Thy, Tyop, ...} = dest_thy_type ty in (Thy, Tyop) end;
fun tyops ty acc =
  if is_vartype ty then acc
  else let val {Thy, Tyop, Args} = dest_thy_type ty
       in List.foldl (fn (a, acc) => tyops a acc) ((Thy, Tyop) :: acc) Args end;
fun term_tyops tm acc =
  List.foldl (fn (t, acc) => tyops (type_of t) acc) acc
    (find_terms (fn t => is_var t orelse is_const t) tm);

val datatype_tab : (key, int) Redblackmap.dict ref = ref (Redblackmap.mkDict key_cmp);
val datatypes : (key * hol_type * term list) list ref = ref [];  (* reversed *)
fun add_tyop k =
  if mem k builtin_tyops orelse isSome (Redblackmap.peek (!datatype_tab, k)) then ()
  else case TypeBase.read {Thy = #1 k, Tyop = #2 k} of
    NONE => raise Fail ("not a datatype: " ^ show k)
  | SOME info => let
      val ty = TypeBasePure.ty_of info
      val cs = TypeBasePure.constructors_of info
      val () = datatype_tab := Redblackmap.insert (!datatype_tab, k, length (!datatypes))
      val () = datatypes := (k, ty, cs) :: !datatypes
    in List.app (fn c => List.app add_tyop (tyops (type_of c) [])) cs end;
val () = List.app (fn (_, eqs) => List.app (fn eq => List.app add_tyop (term_tyops eq [])) eqs)
                  normal_defs;
val () = List.app (fn (_, tm) => List.app add_tyop (term_tyops tm [])) fixture_terms;
val () = List.app (fn (_, tm) => List.app add_tyop (term_tyops tm [])) entry_terms;
val datatype_vec = Vector.fromList (rev (!datatypes));

fun ml_tyvar ty = "'" ^ sanitize (String.extract (dest_vartype ty, 1, NONE));
fun ml_ty ty =
  if is_vartype ty then ml_tyvar ty else
  let val {Thy, Tyop, Args} = dest_thy_type ty
      fun app1 s = "(" ^ ml_ty (hd Args) ^ ") " ^ s
  in case (Thy, Tyop) of
      ("min", "bool") => "bool"
    | ("min", "fun") => "(" ^ ml_ty (hd Args) ^ " -> " ^ ml_ty (el 2 Args) ^ ")"
    | ("num", "num") => "hn_num"
    | ("integer", "int") => "hn_int"
    | ("string", "char") => "char"
    | ("list", "list") => if hd Args = stringSyntax.char_ty then "string" else app1 "list"
    | ("option", "option") => app1 "option"
    | ("pair", "prod") => "(" ^ ml_ty (hd Args) ^ " * " ^ ml_ty (el 2 Args) ^ ")"
    | ("one", "one") => "unit"
    | ("fcp", "cart") => if hd Args = bool then "hn_word"
                         else raise Fail ("unsupported fcp type " ^ type_to_string ty)
    | ("bool", "itself") => "unit"
    | ("finite_map", "fmap") => "(" ^ ml_ty (hd Args) ^ ", " ^ ml_ty (el 2 Args) ^ ") hn_fmap"
    | ("toto", "toto") => "(" ^ ml_ty (hd Args) ^ " -> " ^ ml_ty (hd Args) ^ " -> " ^
                          ml_ty ``:ordering`` ^ ")"
    | k => (case Redblackmap.peek (!datatype_tab, k) of
              NONE => raise Fail ("no ML type for " ^ type_to_string ty)
            | SOME i => let val name = "t" ^ Int.toString i ^ "_" ^ sanitize Tyop in
                case Args of
                  [] => name
                | _ => "(" ^ String.concatWith ", " (map ml_ty Args) ^ ") " ^ name end)
  end;

fun constructor_decl ty c = let
  val c = Term.inst (match_type (snd (strip_fun (type_of c))) ty) c
  val (args, _) = strip_fun (type_of c)
  val name = ml_name "K" (key c)
in case args of
     [] => name
   | _ => name ^ " of " ^ String.concatWith " * " (map ml_ty args) end;
fun datatype_decl i = let
  val (k, ty, cs) = Vector.sub (datatype_vec, i)
  val params = case snd (dest_type ty) of
      [] => ""
    | [a] => ml_tyvar a ^ " "
    | l => "(" ^ String.concatWith ", " (map ml_tyvar l) ^ ") "
in params ^ "t" ^ Int.toString i ^ "_" ^ sanitize (#2 k) ^ " =\n    " ^
     String.concatWith "\n  | " (map (constructor_decl ty) cs) end;
fun datatype_deps i = let val (_, ty, cs) = Vector.sub (datatype_vec, i)
  in List.mapPartial (fn k => Redblackmap.peek (!datatype_tab, k))
       (List.foldl (fn (c, acc) => tyops (type_of c) acc) [] cs) end;
val datatype_text = String.concat (map (fn group =>
    "datatype " ^ String.concatWith "\nand " (map datatype_decl group) ^ "\n\n")
  (sccs (Vector.length datatype_vec) datatype_deps));
val () = pr ("datatypes: " ^ Int.toString (Vector.length datatype_vec) ^ "\n");

(* ---------- constant names ---------- *)
fun map_const is_con name c =
  ConstMapML.prim_insert (c, (is_con, "", name, type_of c));
val () = Vector.app (fn (_, _, cs) => List.app (fn c => map_const true (ml_name "K" (key c)) c) cs)
                    datatype_vec;
val () = map_const true "SOME" ``SOME``;
val () = map_const true "NONE" ``NONE``;
val () = List.app (fn (k, _) => map_const false (ml_name "c" k) (generic k)) normal_defs;
val () = Redblackmap.app (fn (k, ()) =>
    if is_result_width k orelse mem k [("words", "n2w"), ("words", "w2w"), ("words", "sw2sw"),
                                       ("fcp", "dimindex"), ("words", "dimword")]
    then () else map_const false (native_ml_name k) (generic k)) (!natives_used);

(* Natives whose result depends on a word width taken from their type. *)
val indexed_natives =
  [(("words", "n2w"), true), (("words", "w2w"), true), (("words", "sw2sw"), true),
   (("integer_word", "i2w"), true), (("words", "concat_word_list"), true),
   (("byte", "word_of_bytes_be"), true), (("bitstring", "v2w"), true),
   (("fcp", "dimindex"), false), (("words", "dimword"), false)];
val indexed_decls : string list ref = ref [];
val unindexed : string list ref = ref [];
fun index_const owner c =
  case List.find (fn (k, _) => k = key c) indexed_natives of
    NONE => ()
  | SOME (k, by_result) => let
      val ty = type_of c
      val wty = if by_result then snd (strip_fun ty)
                else wordsSyntax.mk_word_type (hd (snd (dest_type (fst (dom_rng ty)))))
    in case concrete_width wty of
         NONE => unindexed := (show k ^ " at " ^ type_to_string ty ^ " in " ^ owner) :: !unindexed
       | SOME w => let val name = native_ml_name k ^ "__" ^ Int.toString w
                   in if mem ("val " ^ name ^ " = " ^ native_ml_name k ^ " " ^ Int.toString w)
                            (!indexed_decls) then ()
                      else indexed_decls := ("val " ^ name ^ " = " ^ native_ml_name k ^ " " ^
                                             Int.toString w) :: !indexed_decls;
                      map_const false name c end
    end;
val () = List.app (fn (k, eqs) => List.app (fn eq => List.app (index_const (show k))
                    (find_terms is_const eq)) eqs) normal_defs;
val () = List.app (fn (h, tm) => List.app (index_const h) (find_terms is_const tm)) fixture_terms;
val () = List.app (fn (h, tm) => List.app (index_const h) (find_terms is_const tm)) entry_terms;
val () = pr ("width-polymorphic natives (" ^ Int.toString (length (!unindexed)) ^ "):\n  " ^
             String.concatWith "\n  " (Lib.mk_set (!unindexed)) ^ "\n");

(* ---------- printing ---------- *)
val () = EmitML.is_int_literal_hook := (fn _ => false);
val def_index = List.foldl (fn ((i, (k, _)), d) => Redblackmap.insert (d, k, i))
  (Redblackmap.mkDict key_cmp) (Lib.enumerate 0 normal_defs);
val def_vec = Vector.fromList normal_defs;
fun dep_keys tm =
  map key (find_terms is_const tm) @
  List.mapPartial (fn v => Redblackmap.peek (!coerced_consts,
                             String.extract (fst (dest_var v), 1, NONE)))
    (find_terms is_raw_var tm);
fun def_deps i = List.mapPartial (fn k => Redblackmap.peek (def_index, k))
  (List.concat (map (dep_keys o rhs) (#2 (Vector.sub (def_vec, i)))));
fun pp_defn tm = PP.pp_to_string 100 (EmitML.pp_defn_as_ML []) tm;
fun pp_term tm = PP.pp_to_string 100 (EmitML.pp_term_as_ML [] EmitML.RIGHT) tm;
val failed = ref 0;
(* A value whose HOL type is monomorphic gets that type written out.  Its ML
   expression can have a type the value restriction leaves ungeneralised
   (all_capabilities = K T), which only a later use fixes, and a use in a
   later structure can't. *)
fun annotate_val [i] text = let
      val (k, eqs) = Vector.sub (def_vec, i)
      val l = lhs (snd (strip_forall (hd eqs)))
      val prefix = "val " ^ ml_name "c" k ^ " ="
    in if is_const l andalso null (type_vars_in_term l) andalso String.isPrefix prefix text
       then "val " ^ ml_name "c" k ^ " : " ^ ml_ty (type_of l) ^ " =" ^
            String.extract (text, size prefix, NONE)
       else text end
  | annotate_val _ text = text;
fun group_text group = let
  val t0 = Time.now ()
  val r = group_text0 group
  val dt = Time.toReal (Time.- (Time.now (), t0))
in if dt > 0.5 then pr ("slow group " ^ Real.toString dt ^ "s: " ^
     String.concatWith " " (map (show o #1 o fn i => Vector.sub (def_vec, i)) group) ^ "\n") else ();
   r end
and group_text0 group =
  (annotate_val group (pp_defn (list_mk_conj (List.concat (map (#2 o fn i => Vector.sub (def_vec, i)) group)))) ^ "\n\n")
  handle e => (failed := !failed + 1;
               pr ("PRINT FAIL " ^ String.concatWith " " (map (show o #1 o fn i => Vector.sub (def_vec, i)) group) ^
                   ": " ^ General.exnMessage e ^ "\n"); "");
val def_groups = sccs (Vector.length def_vec) def_deps;
val () = pr ("def groups: " ^ Int.toString (length def_groups) ^ ", largest " ^
  Int.toString (List.foldl Int.max 0 (map length def_groups)) ^ "\n");
(* Poly/ML 5.9.2 doesn't finish compiling a structure of more than about
   2300 functions, so the definitions go in structures of chunk_size groups,
   each opening the ones before it. *)
val chunk_size = 500;
fun chunks l = if length l <= chunk_size then [l]
               else List.take (l, chunk_size) :: chunks (List.drop (l, chunk_size));
val def_chunks = chunks (map group_text def_groups);
val fixtures_text =
  "val fixtures = [\n" ^ String.concatWith ",\n" (map (fn (h, tm) =>
    "  (" ^ Lib.mlquote h ^ ", fn () => " ^ pp_term tm ^ ")") fixture_terms) ^ "]\n";
val entries_text = String.concat (map (fn (name, tm) =>
  "val " ^ name ^ " = " ^ pp_term tm ^ "\n") entry_terms);
val lits_text = String.concat (map (fn (t, v) => "val " ^ v ^ " = " ^ t ^ "\n") (rev (!lit_decls)));
val generated_dir =
  if pass_dispatch then
    let
      val dir = OS.Path.concat (output_dir, ".hol")
      val exists = OS.FileSys.isDir dir handle OS.SysErr _ => false
      val () = if exists then () else OS.FileSys.mkDir dir
    in dir end
  else output_dir;
val generated_path = OS.Path.concat (generated_dir, module_name ^ "ML.sml");
val () = pr ("print failures: " ^ Int.toString (!failed) ^ "\n");
val () = if !failed = 0 then () else raise Fail "EmitML could not print some equations";
fun chunk_name n = module_name ^ "ML_" ^ Int.toString n;
fun structure_text name n body =
  "structure " ^ name ^ " = struct\nlocal open " ^
  (if pass_dispatch then "compilerNativeO2Runtime " else "compilerNativeRuntime ") ^
  String.concatWith " " (List.tabulate (n, chunk_name)) ^ "\nin\n\n" ^ body ^ "end\nend;\n\n";
val trace_hooks = if not position_trace then "" else
  "datatype venom_event = VenomUnit of hn_num * " ^ ml_ty ``:compilation_unit`` ^
  " | VenomFunction of " ^ ml_ty ``:ir_function`` ^ "\n" ^
  "val venom_events = ref ([] : venom_event list)\n" ^
  "fun hn_trace_venom_unit k u = (venom_events := VenomUnit (k,u) :: !venom_events; u)\n" ^
  "fun hn_trace_venom_function f = (venom_events := VenomFunction f :: !venom_events; f)\n";
val trace_entries = if not position_trace then "" else
  "fun take_trace () = rev (!venom_events) before venom_events := []\n" ^
  "fun trace_opcode opc = case opc of\n  " ^
  String.concatWith "\n| " (map (fn con =>
    ml_name "K" (key con) ^ " => " ^
    Lib.mlquote (String.map Char.toLower (#2 (key con))))
    (TypeBase.constructors_of ``:opcode``)) ^ "\n";
val () = let val o' = TextIO.openOut generated_path in
  TextIO.output (o', "(* Generated by compilerNativeEmitScript.sml.  Do not edit. *)\n" ^
    String.concat (Lib.mapi (fn n => fn texts => structure_text (chunk_name n) n
      ((if n = 0 then datatype_text ^ trace_hooks ^ lits_text ^ "\n" ^
                      String.concatWith "\n" (rev (!indexed_decls)) ^ "\n\n"
        else "") ^ String.concat texts)) def_chunks) ^
    structure_text (module_name ^ "ML") (length def_chunks)
      (fixtures_text ^ entries_text ^ trace_entries));
  TextIO.closeOut o' end;
in () end;

val () = emit ("compilerNative", Compile);

fun emit_failure module_name reason e = let
  val o' = TextIO.openOut (OS.Path.concat (output_dir, module_name ^ "ML.sml"))
in TextIO.output (o', "val () = raise Fail " ^
     Lib.mlquote (reason ^ ": " ^ General.exnMessage e) ^ ";\n");
   TextIO.closeOut o' end;

fun emit_position () = let
  val spec = REWRITE_RULE [venomPassScheduleTheory.o1_fn_passes_def]
    venomPassScheduleTheory.o1_pipeline_spec_def
  val () = if aconv (rhs (concl spec))
       ``<|ps_pre_walk_stages :=
             [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
              PS_MapFunctions [CFP_Simple VP_DretDesugar];
              PS_DiscardAnalyses];
           ps_fn_passes :=
             [CFP_Simple VP_MakeSSA; CFP_Simple VP_LowerDload;
              CFP_Simple VP_ConcretizeMemLoc; CFP_Simple VP_FmpLowering;
              CFP_Simple VP_MakeSSA; CFP_Simple VP_SimplifyCFG;
              CFP_Simple VP_SingleUseExpansion; CFP_Simple VP_DFT;
              CFP_Simple VP_CFGNormalization];
           ps_prune_unreachable := T;
           ps_require_acyclic_calls := T;
           ps_post_walk_stages := [];
           ps_final_assembly := FAP_Optimize|>``
    then () else raise Fail "update the Venom position trace for the new O1 schedule"
in emit ("compilerNativePosition", Trace) end;

val () = emit_position ()
  handle e => emit_failure "compilerNativePosition" "the Venom position emission failed" e;

val () = emit ("o2Pass", PassDispatch);
