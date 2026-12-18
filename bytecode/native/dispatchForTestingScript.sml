(*
 * Testing-only compiler entry with an explicit selector dispatch strategy.
 *
 * compile_vyper takes its dispatch from the resolved O1 policy, which is
 * always Linear (lowering_policy_ok refuses any other), and passes no bucket
 * count.  The pinned Vyper emits its sparse (jump-table) selector at O2 for
 * contracts with more than 3 external functions.  To compare that selector's
 * bytes with the HOL lowering's, this entry lowers the runtime unit with a
 * given dispatch strategy and the pin's bucket count, and otherwise runs the
 * same O1 pipeline, deploy lowering and identity finalizer as the native
 * parity runner's compile_vyper.
 *
 * TOP-LEVEL: compile_vyper_dispatch_for_testing, and
 * compile_vyper_dispatch_for_testing_linear: on programs without default
 * arguments, under Linear it is compile_vyper.
 *)
Theory dispatchForTesting
Ancestors
  compileVyper vyperCompiler venomPipelineDriver moduleLowering jumptableUtils

(* lower_vyper_runtime_unit with the dispatch strategy as an argument and the
   pin's sparse bucket count; programs with external functions with default
   arguments, which take the grouped dispatch, are not lowered. *)
Definition lower_vyper_runtime_unit_dispatch_def:
  lower_vyper_runtime_unit_dispatch dispatch (tops : toplevel list)
                                    (rpolicy : resolved_compiler_policy) =
    let tenv = type_env tops in
    let nkey_map = (K global_nonreentrant_slot : string -> num) in
    let use_trans = T in
    let (ext_fns, int_fns, fb_fn, ctor_fn) = classify_functions tops in
    let selectors = build_selectors tenv ext_fns in
    let external_fns =
          MAP (set_external_package_target rpolicy.rpol_target o
               package_external_fn tops use_trans nkey_map) ext_fns in
    let ordered_int_fns =
          order_internals (runtime_internal_order tops int_fns) int_fns in
    let runtime_int_fns =
          MAP (set_internal_package_target rpolicy.rpol_target o
               package_internal_fn tops use_trans nkey_map F 0)
              ordered_int_fns in
    let fallback_fn =
          set_fallback_package_target rpolicy.rpol_target
            (package_fallback_fn tops use_trans nkey_map fb_fn) in
    let entry_info = build_dense_entry_info selectors external_fns in
    let bucket_count =
          FST (generate_sparse_jumptable_buckets (MAP FST selectors)) in
    if compute_immutables_len (get_struct_fields (make_struct_fields_map tops))
         tops < 0x6000 ∧
       EVERY external_return_buffer_ok external_fns ∧
       OPTION_ALL (λ(cenv,pay,nr,nkey,ut,iv,body,ret_opt).
                     external_return_buffer_ok
                       ("", cenv, ([] : num list), 0, pay, nr, nkey, ut, iv, body,
                        ret_opt))
         fallback_fn ∧
       EVERY (fn_allocs_ok tops)
         (ext_fns ++ ordered_int_fns ++ (case fb_fn of NONE => [] | SOME f => [f])) ∧
       EVERY (no_sha256_expr o SND) (module_consts_env tops []) ∧
       EVERY (no_neg_exp_expr o SND) (module_consts_env tops []) ∧
       EVERY no_neg_exp_fn
         (ext_fns ++ int_fns ++ (case fb_fn of NONE => [] | SOME f => [f])) ∧
       ¬EXISTS external_has_defaults ext_fns ∧
       lowering_policy_ok rpolicy
    then
      let ((), st) =
        compile_generate_runtime selectors external_fns runtime_int_fns
          fallback_fn dispatch bucket_count 0 ([] : dense_bucket list)
          entry_info (initial_compile_state "__entry") in
      case extract_context_with_internals "__entry" runtime_int_fns st of
        NONE => NONE
      | SOME (ctx, data) =>
          if lowering_context_ok ctx then
            SOME <| cu_context := ctx; cu_data_segment := data |>
          else NONE
    else NONE
End

(* compile_vyper (K SOME) (o1_policy all_capabilities), with the runtime unit
   lowered by lower_vyper_runtime_unit_dispatch. *)
Definition compile_vyper_dispatch_for_testing_def:
  compile_vyper_dispatch_for_testing dispatch (tops : toplevel list) =
    let pipeline = (λrpolicy unit.
          run_venom_pipeline (K T) (K T) (K T) rpolicy o1_pipeline_spec unit) in
    case resolve_o1_policy (o1_policy all_capabilities) of
      NONE => NONE
    | SOME rpolicy =>
        case lower_vyper_runtime_unit_dispatch dispatch tops rpolicy of
          NONE => NONE
        | SOME runtime_unit =>
            case checked_unit_pipeline pipeline (K SOME) rpolicy runtime_unit of
              NONE => NONE
            | SOME runtime_bytecode =>
                case lower_vyper_deploy_unit tops rpolicy runtime_bytecode of
                  NONE => NONE
                | SOME deploy_unit =>
                    case checked_unit_pipeline pipeline (K SOME) rpolicy
                           deploy_unit of
                      NONE => NONE
                    | SOME deploy_bytecode =>
                        SOME (deploy_bytecode, runtime_bytecode)
End

(* Without external default arguments, the testing entry under Linear is the
   runtime lowering itself. *)
Theorem lower_vyper_runtime_unit_dispatch_linear:
  ¬EXISTS external_has_defaults (FST (classify_functions tops)) ==>
  lower_vyper_runtime_unit_dispatch Linear tops rpolicy =
  lower_vyper_runtime_unit tops rpolicy
Proof
  Cases_on `classify_functions tops` >> rename1 `FST (ext_fns, rest)` >>
  PairCases_on `rest` >>
  simp[lower_vyper_runtime_unit_dispatch_def, lower_vyper_runtime_unit_def,
       run_lowering_def] >>
  strip_tac >>
  qmatch_goalsub_rename_tac `compile_generate_runtime s e i f Linear n` >>
  `compile_generate_runtime s e i f Linear n =
   compile_generate_runtime s e i f Linear 0` by
    simp[FUN_EQ_THM, compile_generate_runtime_def] >>
  rw[] >> gvs[lowering_policy_ok_def] >>
  gvs[listTheory.EVERY_MEM, listTheory.EXISTS_MEM]
QED

(* The drift check: on programs without external default arguments, the
   testing entry under Linear is compile_vyper. *)
Theorem compile_vyper_dispatch_for_testing_linear:
  ¬EXISTS external_has_defaults (FST (classify_functions tops)) ==>
  compile_vyper_dispatch_for_testing Linear tops =
  compile_vyper (K SOME) (o1_policy all_capabilities) tops
Proof
  strip_tac >> drule lower_vyper_runtime_unit_dispatch_linear >>
  simp[compile_vyper_dispatch_for_testing_def, compile_vyper_def,
       compile_vyper_with_def]
QED
