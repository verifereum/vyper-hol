Theory o2LoweredReturnCountScratch
Ancestors
  bodyFullShadowInternalRun bodyFullShadowInternalCode intCallLookup
  linkedEmptyDeployCode runtimeUnitShapeMods ctorDeployShapeMods
  vyperCompiler o1ScheduleDecompHelpers unitShapeDefs venomWf venomInst
  list option pair

Triviality extracted_nonentry_return_count:
  extract_context_with_internals entry ips st = SOME (raw,data) /\
  raw.ctx_functions = ctx.ctx_functions /\
  entry_fn_first ctx /\ ctx_distinct_fn_names ctx ==>
  EVERY (\fn. ctx.ctx_entry <> SOME fn.fn_name ==>
              IS_SOME fn.fn_call_abi.ica_user_return_count) ctx.ctx_functions
Proof
  strip_tac >>
  drule extract_context_internal_names >> strip_tac >>
  `ctx.ctx_entry = SOME entry` by gvs[entry_fn_first_def] >>
  `ALL_DISTINCT (ctx_fn_names raw)` by
    gvs[ctx_distinct_fn_names_def, ctx_fn_names_def] >>
  rw[EVERY_MEM] >>
  `MEM fn.fn_name (MAP (\f. f.fn_name) raw.ctx_functions)` by
    metis_tac[MEM_MAP] >>
  `MEM fn.fn_name (MAP FST (internal_fn_descriptors ips))` by
    (qpat_x_assum `MEM fn.fn_name (MAP _ raw.ctx_functions)` mp_tac >>
     qpat_x_assum `MAP _ raw.ctx_functions = _` (fn eq => REWRITE_TAC[eq, MEM]) >>
     metis_tac[]) >>
  `?buf rc. MEM (fn.fn_name,buf,rc) (internal_fn_descriptors ips)` by
    (fs[MEM_MAP, EXISTS_PROD] >> metis_tac[]) >>
  `lookup_function fn.fn_name raw.ctx_functions = SOME fn` by
    metis_tac[lookup_function_member_iff, ctx_fn_names_def] >>
  drule_all packaged_ordered_internal_lookup >> strip_tac >>
  gvs[] >>
  qpat_x_assum `mk_internal_function _ _ _ _ = fn`
    (mp_tac o Q.AP_TERM `\f. f.fn_call_abi` o SYM) >>
  simp[mk_internal_function_metadata] >> strip_tac >> simp[]
QED

Theorem lower_vyper_unit_nonentry_return_count:
  !deploy mods exps rp runtime_bc unit.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
    EVERY (\fn. unit.cu_context.ctx_entry <> SOME fn.fn_name ==>
                IS_SOME fn.fn_call_abi.ica_user_return_count)
      unit.cu_context.ctx_functions
Proof
  rpt gen_tac >>
  qabbrev_tac `classified = classify_functions_unit mods exps` >>
  PairCases_on `classified` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `(_,_,_,_,_) = classify_functions_unit mods exps`
    (assume_tac o SYM) >>
  rename1 `classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors)` >>
  Cases_on `deploy` >> simp[] >> strip_tac
  >- (
    `entry_fn_first unit.cu_context` by
      (drule lowered_deploy_unit_source_shape_mods >>
       simp[o1_source_unit_ok_def, unit_shape_ok_def]) >>
    Cases_on `ctor`
    >- (
      `?fn. unit.cu_context.ctx_functions = [fn]` by
        (drule_all lower_vyper_deploy_unit_no_ctor_shape_mods >> strip_tac >>
         simp[empty_deploy_reservation_preserves_functions, mk_venom_context_def]) >>
      gvs[entry_fn_first_def]) >>
    drule_all (SIMP_RULE bool_ss [] (Q.INST [`ips` |->
      `MAP (set_internal_package_target rp.rpol_target o
          package_internal_fn_unit mods T (K global_nonreentrant_slot) T
            (imm_len_mods mods))
        (order_internals_unit (deploy_internal_order_unit (SOME constructor)
          (ints ++ ctors)) (ints ++ ctors))`] deploy_unit_ordered_run)) >>
    strip_tac >>
    metis_tac[extracted_nonentry_return_count, lowering_context_ok_integrity])
  >- (
    `entry_fn_first unit.cu_context` by
      (drule lowered_runtime_unit_source_shape_mods >>
       simp[o1_source_unit_ok_def, unit_shape_ok_def]) >>
    drule_all (SIMP_RULE bool_ss [] (Q.INST [`ips` |->
      `MAP (set_internal_package_target rp.rpol_target o
          package_internal_fn_unit mods T (K global_nonreentrant_slot) F 0)
        (order_internals_unit (runtime_internal_order_unit
          (exported_runtime_fns mods exps) (main_module mods) ints) ints)`]
      runtime_unit_ordered_run)) >>
    strip_tac >>
    metis_tac[extracted_nonentry_return_count, lowering_context_ok_integrity])
QED
