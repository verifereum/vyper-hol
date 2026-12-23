Theory runtimePeakScopedSuppliersScratch
Ancestors
  runtimePeakMemoryPackage linkedRuntimeDallocaWindows deployPeakMemoryBound
  runtimePeakMemoryCode exprLoweringProps context emitHelper
  loweringShapeProps loweringShapeDefs compileUnit compileVyper moduleLowering
  stmtLowering compileEnv venomInst list pair pred_set runtimeUnitShapeMods
  loweringStateRelDefs externalEntryChecks defaultDispatchModsRun fragFuelRuntime vyperCompiler
  runtimePeakMemoryStmtAll runtimePeakMemoryStmt runtimePeakMemoryExprAll
  runtimePeakMemoryExpr supportedStmtTraverseFalse supportedTraverseFalse
  compileUnitPackageShape ctorDeployEntryLabels ctorGeneratorShape loweringShapeSource
  runtimePeakEntryScopeScratch groupedInternalLabels
  ctorRegisterShape loweringShapeRules loweringFunctionOpcodes intCallPrologueShape
  unitShapeDefs runtimePeakMemoryCode abiDecoderCounters emitHelperProps placeMemoryCodeLayout

Theorem peak_compile_stmt_scoped_with_runs:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  ((!env lp rt stmt st.
      env.ce_func_defaults = ce.ce_func_defaults /\
      env.ce_struct_fields = compileUnit$make_struct_fields_map_mods mods /\
      compile_state_ok st /\ shape_state st /\
      cenv_shape_mode_ok (K T) F st env /\ loop_ctx_shape_ok lp ==>
      peak_region_with_scoped_extend_runs mods window (peak_stmt_targets env lp) {} st
        (SND (compile_stmt env lp rt stmt st)) /\
      shape_state (SND (compile_stmt env lp rt stmt st))) /\
   (!env lp rt body st.
      env.ce_func_defaults = ce.ce_func_defaults /\
      env.ce_struct_fields = compileUnit$make_struct_fields_map_mods mods /\
      compile_state_ok st /\ shape_state st /\
      cenv_shape_mode_ok (K T) F st env /\ loop_ctx_shape_ok lp ==>
      peak_region_with_scoped_extend_runs mods window (peak_stmt_targets env lp) {} st
        (SND (compile_stmts env lp rt body st)) /\
      shape_state (SND (compile_stmts env lp rt body st))))
Proof
  strip_tac >>
  `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
  `!ce ty e. preserves_dalloca_windows window (compile_expr ce ty e)` by
    (simp[dalloca_windows_result_state] >>
     mp_tac dalloca_windows_compile_expr_all_mutual >> simp[]) >>
  `!ce ty e a. compile_state_ok a ==>
     peak_target_region_step window {} {} a (SND (compile_expr ce ty e a))` by
    (rpt strip_tac >> Cases_on `compile_expr ce ty e a` >> simp[] >>
     metis_tac[peak_compile_expr_from_windows]) >>
  drule_all dalloca_windows_compile_stmt_targets_all >> strip_tac >>
  mp_tac (Q.INST [`w` |-> `window`] peak_compile_stmt_scoped_from_regions) >>
  impl_tac >-
    (asm_simp_tac bool_ss [supported_stmt_exists_false, supported_exists_false] >>
     rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`w` |-> `window`, `ce` |-> `ce`, `lc` |-> `lc`,
       `ty` |-> `ty`, `bt` |-> `bt`, `e` |-> `e`, `a` |-> `a`, `mods` |-> `mods`]
        peak_stmt_extend_scoped_from_regions) >> asm_simp_tac bool_ss []) >>
  strip_tac >> conj_tac >> rpt gen_tac >> strip_tac
  >- (conj_tac >- (first_x_assum irule >> simp[]) >>
      mp_tac (Q.SPECL [`env`,`lp`,`rt`,`stmt`]
       (Q.INST [`VP` |-> `K T`, `static` |-> `F`] (cj 1 compile_stmt_shape_mode))) >>
      simp[supported_stmt_exists_false] >> simp_tac bool_ss [shape_mode_step_def] >>
      disch_then (qspec_then `st` mp_tac) >>
      Cases_on `compile_stmt env lp rt stmt st` >> simp[]) >>
  conj_tac >- (first_x_assum irule >> simp[]) >>
  rename1 `shape_state (SND (compile_stmts env lp rt ss st))` >>
  mp_tac (Q.SPECL [`env`,`lp`,`rt`,`ss`]
    (Q.INST [`VP` |-> `K T`, `static` |-> `F`] (cj 2 compile_stmt_shape_mode))) >>
  simp[supported_stmt_exists_false] >> simp_tac bool_ss [shape_mode_step_def] >>
  disch_then (qspec_then `st` mp_tac) >>
  Cases_on `compile_stmts env lp rt ss st` >> simp[]
QED

Triviality linked_scoped_noloop:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  !env ty body st. env.ce_struct_fields = make_struct_fields_map_mods mods /\
     env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\ shape_state st /\
     cenv_shape_mode_ok (K T) F st env ==>
     peak_region_with_scoped_extend_runs mods window {} {} st
       (SND (compile_stmts env NoLoop ty body st)) /\
     shape_state (SND (compile_stmts env NoLoop ty body st))
Proof
  strip_tac >>
  qx_genl_tac [`env`,`ty`,`stmts`,`st`] >> strip_tac >>
  mp_tac (Q.INST [`ce` |-> `env`, `window` |-> `window`]
    peak_compile_stmt_scoped_with_runs) >>
  asm_rewrite_tac[] >>
  disch_then (qspecl_then [`env`,`NoLoop`,`ty`,`stmts`,`st`] mp_tac o CONJUNCT2) >>
  simp[loop_ctx_shape_ok_def, peak_stmt_targets_def]
QED

Triviality linked_external_env_exit:
  (build_compile_env_unit mods src External mut name args rt ss tr).ce_ctor_exit_label = NONE
Proof
  simp[build_compile_env_unit_def, pairTheory.ELIM_UNCURRY]
QED

Theorem linked_runtime_group_regions_scoped:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  groups = MAP (package_external_group_unit mods target tr keys) fs /\
  EVERY (external_group_shape_mode_ok F) groups ==>
  EVERY (\g. case g of
    ExternalSingle sel (k,ce,args,cds,pay,nr,key,trans,view,ss,rt) =>
      ce.ce_ctor_exit_label = NONE /\
      (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
        env.ce_struct_fields = make_struct_fields_map_mods mods /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\ shape_state st /\
        cenv_shape_mode_ok (K T) F st env ==>
        peak_region_with_scoped_extend_runs mods window {} {} st
          (SND (compile_stmts env NoLoop ty ss st)) /\
          shape_state (SND (compile_stmts env NoLoop ty ss st)))
  | ExternalDefaults common entries specs offset =>
      common.ec_env.ce_ctor_exit_label = NONE /\
      (!env ty st. env.ce_func_defaults = common.ec_env.ce_func_defaults /\
        env.ce_struct_fields = make_struct_fields_map_mods mods /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\ shape_state st /\
        cenv_shape_mode_ok (K T) F st env ==>
        peak_region_with_scoped_extend_runs mods window {} {} st
          (SND (compile_stmts env NoLoop ty common.ec_body st)) /\
          shape_state (SND (compile_stmts env NoLoop ty common.ec_body st))) /\
      (!e ct st. MEM e (MAP (\(_,_,d). d) specs) /\
        compile_state_ok st /\ shape_state st /\
        cenv_shape_mode_ok (K T) F st common.ec_env ==>
        peak_region_with_scoped_extend_runs mods window {} {} st
          (SND (compile_expr common.ec_env ct e st)))) groups
Proof
  strip_tac >> mp_tac linked_scoped_noloop >> asm_rewrite_tac[] >> disch_tac >>
  `!ce ct e st. compile_state_ok st ==>
     peak_region_with_scoped_extend_runs mods window {} {} st
       (SND (compile_expr ce ct e st))` by
    (`!ce ct e. preserves_dalloca_windows window (compile_expr ce ct e)` by
       (simp[dalloca_windows_result_state] >>
        mp_tac dalloca_windows_compile_expr_all_mutual >> simp[]) >>
     rpt gen_tac >> strip_tac >> Cases_on `compile_expr ce ct e st` >>
     `preserves_dalloca_windows window (compile_expr ce ct e)` by simp[] >>
     drule_all peak_compile_expr_from_windows_no_restore >>
     simp_tac bool_ss [pairTheory.SND] >> strip_tac >>
     CONV_TAC (REDEPTH_CONV BETA_CONV) >>
     match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV)
       (Q.INST [`binds` |-> `{}:string set`] peak_target_region_step_no_restore_scoped_runs)) >>
     asm_rewrite_tac[]) >>
  qpat_assum `groups = _` SUBST1_TAC >>
  simp_tac bool_ss [EVERY_MAP] >> simp_tac bool_ss [EVERY_MEM, combinTheory.o_THM] >>
  qx_gen_tac `decl` >> PairCases_on `decl` >>
  Cases_on `NULL decl6` >> Cases_on `decl7 = NoneT` >>
  simp[package_external_group_unit_def, package_external_fn_unit_def,
    set_external_package_target_def, update_cenv_nonreentrant_def, update_cenv_ret_abi_def, linked_external_env_exit] >>
  asm_simp_tac (srw_ss()) [] >>
  disch_tac >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  FIRST [
    qpat_x_assum `!env ty stmts st. env.ce_struct_fields = _ /\ _ ==> _`
      (qspecl_then [`env`,`ty`,`decl8`,`st`] mp_tac) >>
    asm_simp_tac (srw_ss()) [EVERY_MEM] >>
    disch_then (ACCEPT_TAC o CONJUNCT2 o CONJUNCT1),
    qmatch_goalsub_abbrev_tac `compile_expr def_env ct e st` >>
    qpat_x_assum `!ce ct e st. compile_state_ok st ==> _`
      (qspecl_then [`def_env`,`ct`,`e`,`st`] mp_tac) >>
    asm_simp_tac (srw_ss()) [EVERY_MEM] >>
    disch_then (ACCEPT_TAC o CONJUNCT2)]
QED

Theorem runtime_common_body_region_scoped:
  external_common_shape_mode_ok F common /\ common.ec_env.ce_ctor_exit_label = NONE /\
  common.ec_env.ce_struct_fields = make_struct_fields_map_mods mods /\
  (!env ty st. env.ce_func_defaults = common.ec_env.ce_func_defaults /\
    env.ce_struct_fields = make_struct_fields_map_mods mods /\
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\ shape_state st /\
    cenv_shape_mode_ok (K T) F st env ==>
    peak_region_with_scoped_extend_runs mods window {} {} st
      (SND (compile_stmts env NoLoop ty common.ec_body st)) /\
      shape_state (SND (compile_stmts env NoLoop ty common.ec_body st))) /\
  compile_state_ok st /\ shape_state st /\ kwarg_vars_shape_mode (K T) F st vars ==>
  peak_region_with_scoped_extend_runs mods window {} {} st
    (SND (compile_common_function_body common.ec_env common.ec_pos_args vars
      common.ec_nonreentrant common.ec_nkey common.ec_transient common.ec_view
      common.ec_body common.ec_return st)) /\
  shape_state (SND (compile_common_function_body common.ec_env common.ec_pos_args vars
    common.ec_nonreentrant common.ec_nkey common.ec_transient common.ec_view
    common.ec_body common.ec_return st))
Proof
  strip_tac >>
  qabbrev_tac `env1 = compile_register_kwarg_vars common.ec_env vars` >>
  `cenv_shape_mode_ok (K T) F st common.ec_env` by
    fs[external_common_shape_mode_ok_def, cenv_static_ok_shape_ok_mode] >>
  `cenv_shape_mode_ok (K T) F st env1` by
    (simp[Abbr `env1`] >> metis_tac[compile_register_kwarg_vars_shape_mode]) >>
  Cases_on `compile_register_positional_args env1 common.ec_pos_args 4 st` >>
  rename1 `compile_register_positional_args _ _ _ _ = (env,pos)` >>
  `env.ce_func_defaults = common.ec_env.ce_func_defaults /\
   env.ce_struct_fields = make_struct_fields_map_mods mods /\ env.ce_ctor_exit_label = NONE` by
    (drule (cj 1 entryStateRelTheory.compile_register_positional_args_cenv) >>
     disch_then (fn th => once_rewrite_tac[th]) >>
     simp[Abbr `env1`, loweringRuntimeOpcodesTheory.register_kwarg_vars_defaults,
       cj 1 fragFuelRuntimeBodyTheory.compile_register_kwarg_vars_ptrs,
       cj 1 callRejectMemoryTheory.registered_kwarg_fields]) >>
  `shape_state pos /\ cenv_shape_mode_ok (K T) F pos env /\ st.cs_next_var <= pos.cs_next_var` by
    (mp_tac (Q.SPECL [`common.ec_pos_args`,`env1`,`4`]
       (Q.INST [`VP` |-> `K T`,`static` |-> `F`] compile_register_positional_args_shape_mode)) >>
     simp_tac bool_ss [shape_mode_step_def] >>
     disch_then (qspecl_then [`st`,`env`,`pos`] mp_tac) >>
     asm_simp_tac bool_ss [shape_fresh_names_unrestricted, shape_mode_extends_def] >> simp[]) >>
  `peak_target_region_step window {} {} st pos /\
   EVERY (\i. i.inst_opcode <> SETFMP) (added_insts st pos)` by
    (mp_tac (Q.INST [`ce` |-> `env1`,`args` |-> `common.ec_pos_args`,`off` |-> `4`,
       `w` |-> `window`] runtime_positional_args_plain_prefix) >>
     asm_simp_tac bool_ss [pairTheory.SND]) >>
  conj_tac >-
    (simp_tac bool_ss [compile_common_function_body_def, LET_THM] >>
     qpat_assum `Abbrev (env1 = _)`
       (fn th => ONCE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     asm_simp_tac bool_ss [comp_bind_def, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
     qabbrev_tac `lock_end = SND ((if common.ec_nonreentrant then
       compile_nonreentrant_lock common.ec_nkey common.ec_transient common.ec_view
       else comp_return ()) pos)` >>
     `compile_state_ok pos` by fs[peak_target_region_step_def, peak_target_emit_step_def] >>
     `peak_target_region_step window {} {} pos lock_end /\
      EVERY (\i. i.inst_opcode <> SETFMP) (added_insts pos lock_end)` by
       (Cases_on `common.ec_nonreentrant` >>
        simp[Abbr `lock_end`, comp_return_def, cj 1 peak_target_region_step_rules,
          added_insts_def, runtime_region_locking] >>
        rewrite_tac[GSYM ctorCallFreeRulesTheory.state_inst_suffix_def] >>
        irule (BETA_RULE (Q.INST [`P` |-> `\opc. opc <> SETFMP`]
          (cj 1 loweringFunctionOpcodesTheory.outcomes_free_nonreentrant))) >>
        simp[ctorCallFreeRulesTheory.state_inst_suffix_def]) >>
     `compile_state_ok lock_end` by
       fs[peak_target_region_step_def, peak_target_emit_step_def] >>
     `shape_state lock_end /\ cenv_shape_mode_ok (K T) F lock_end env /\
      pos.cs_next_var <= lock_end.cs_next_var` by
       (Cases_on `common.ec_nonreentrant` >>
        simp[Abbr `lock_end`, comp_return_def] >>
        qspecl_then [`F`,`compiler_label`,`common.ec_nkey`,
          `common.ec_transient`,`common.ec_view`] mp_tac
          (Q.INST [`VP` |-> `K T`,`static` |-> `F`] compile_nonreentrant_lock_shape_mode) >>
        simp_tac bool_ss [shape_mode_step_def] >>
        Cases_on `compile_nonreentrant_lock common.ec_nkey common.ec_transient common.ec_view pos` >>
        disch_then (qspecl_then [`pos`,`q`,`r`] mp_tac) >>
        asm_simp_tac bool_ss [pairTheory.SND, shape_fresh_names_unrestricted] >>
        strip_tac >> drule_all (SIMP_RULE bool_ss [shape_mode_stable_def]
          (Q.SPEC `env` (Q.INST [`VP` |-> `K T`,`static` |-> `F`] cenv_shape_ok_stable_mode))) >>
        fs[shape_mode_extends_def]) >>
     qabbrev_tac `ty = case common.ec_return of NONE => BaseT BoolT | SOME t => t` >>
     qabbrev_tac `stmts_end = SND (compile_stmts env NoLoop ty common.ec_body lock_end)` >>
     `peak_region_with_scoped_extend_runs mods window {} {} lock_end stmts_end /\ shape_state stmts_end` by
       (qpat_assum `!env ty st. _ ==> _` (qspecl_then [`env`,`ty`,`lock_end`] mp_tac) >>
        asm_simp_tac bool_ss [Abbr `stmts_end`]) >>
     qabbrev_tac `guard_end = SND ((if block_is_terminated stmts_end then comp_return ()
       else comp_ignore_bind (if common.ec_nonreentrant then
         compile_nonreentrant_unlock common.ec_nkey common.ec_transient common.ec_view
         else comp_return ())
         (emit_inst (case common.ec_return of NONE => STOP | SOME _ => INVALID) [] [])) stmts_end)` >>
     `SND (compile_guarded_body env common.ec_nonreentrant common.ec_nkey common.ec_transient
        common.ec_view common.ec_body common.ec_return pos) = guard_end` by
       (Cases_on `common.ec_return` >>
        simp[compile_guarded_body_def, comp_ignore_bind_def, comp_bind_def, comp_get_def,
          pairTheory.UNCURRY, Abbr `lock_end`, Abbr `stmts_end`, Abbr `ty`, Abbr `guard_end`]) >>
     `peak_target_region_step window {} {} stmts_end guard_end` by
       (simp[Abbr `guard_end`] >> irule runtime_guarded_suffix_geometry >>
        fs[peak_target_region_step_def, peak_target_emit_step_def]) >>
     `lock_end.cs_next_var <= stmts_end.cs_next_var` by
       (simp[Abbr `stmts_end`] >> metis_tac[ci_mono_def, cj 2 stmtLoweringMonoTheory.compile_stmt_ci_mono]) >>
     `stmts_end.cs_next_var <= guard_end.cs_next_var` by
       (Cases_on `common.ec_nonreentrant` >> Cases_on `common.ec_transient` >>
        Cases_on `common.ec_view` >> Cases_on `block_is_terminated stmts_end` >>
        Cases_on `common.ec_return` >>
        simp[Abbr `guard_end`, compile_nonreentrant_unlock_def, comp_return_def,
          comp_ignore_bind_def, comp_bind_def, pairTheory.UNCURRY, emit_void_def,
          emit_inst_def, fresh_id_def, emit_def]) >>
     `peak_region_with_scoped_extend_runs mods window {} {} lock_end guard_end` by
       (irule (INST_TYPE [alpha |-> ``:type``] runtime_entry_guarded_scope_cut) >>
        qexistsl_tac [`stmts_end`,`common.ec_nkey`,`common.ec_nonreentrant`,
          `common.ec_return`,`common.ec_transient`,`common.ec_view`] >>
        asm_simp_tac bool_ss [Abbr `guard_end`]) >>
     `peak_target_region_step window {} {} st lock_end` by metis_tac[peak_target_region_step_compose] >>
     `EVERY (\i. i.inst_opcode <> SETFMP) (added_insts st lock_end)` by
       (mp_tac (Q.INST [`a` |-> `st`,`b` |-> `pos`,`c` |-> `lock_end`]
          compilerInstructionSuffixTheory.added_insts_append) >>
        impl_tac >- fs[peak_target_region_step_def, peak_target_emit_step_def] >>
        disch_then SUBST1_TAC >> simp[EVERY_APPEND]) >>
     `peak_target_region_step window {} {} st guard_end` by
       (irule peak_target_region_step_compose >> qexists_tac `lock_end` >> fs[]) >>
     `peak_target_emit_step {} st lock_end` by fs[peak_target_region_step_def] >>
     `st.cs_next_var <= lock_end.cs_next_var` by decide_tac >>
     mp_tac (Q.INST [`a` |-> `st`,`b` |-> `lock_end`,`c` |-> `guard_end`,`w` |-> `window`,
        `t` |-> `{}:string set`,`p` |-> `{}:string set`,`more` |-> `{}:string set`,
        `binds` |-> `{}:string set`] (BETA_RULE peak_target_scoped_runs_after_plain_prefix)) >>
     RULE_ASSUM_TAC BETA_RULE >> asm_simp_tac bool_ss [pred_setTheory.NOT_IN_EMPTY]) >>
  qmatch_goalsub_abbrev_tac `shape_state (SND (action st))` >>
  Cases_on `action st` >>
  mp_tac (Q.SPECL [`common.ec_env`,`common.ec_pos_args`,`vars`,`common.ec_nonreentrant`,
     `common.ec_nkey`,`common.ec_transient`,`common.ec_view`,`common.ec_body`,`common.ec_return`]
    (Q.INST [`VP` |-> `K T`,`static` |-> `F`] compile_common_function_body_shape_mode)) >>
  fs[external_common_shape_mode_ok_def, Abbr `action`, shape_mode_step_def] >>
  disch_then (qspecl_then [`st`,`r`] mp_tac) >>
  simp[shape_fresh_names_unrestricted]
QED

Theorem linked_runtime_external_body_regions_scoped:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  exts = MAP (set_external_package_target target o package_external_fn_unit mods tr keys) fs /\
  EVERY (external_fn_shape_mode_ok F) exts ==>
  EVERY (\(k,ce,args,cds,pay,nr,key,trans,view,ss,rt).
    !st. compile_state_ok st /\ shape_state st ==>
      peak_region_with_scoped_extend_runs mods window {} {} st
        (SND (compile_external_function_body ce args nr key trans view ss rt st)) /\
      shape_state
        (SND (compile_external_function_body ce args nr key trans view ss rt st))) exts
Proof
  strip_tac >> mp_tac linked_scoped_noloop >> asm_rewrite_tac[] >> disch_tac >>
  qpat_x_assum `exts = _` SUBST_ALL_TAC >>
  fs[EVERY_MAP, combinTheory.o_THM] >> simp_tac bool_ss [EVERY_MEM] >>
  qx_gen_tac `decl` >> strip_tac >>
  qabbrev_tac `pkg = set_external_package_target target (package_external_fn_unit mods tr keys decl)` >>
  `external_fn_shape_mode_ok F pkg` by simp[Abbr `pkg`,package_external_fn_unit_shape_dynamic] >>
  PairCases_on `pkg` >>
  `pkg1.ce_ctor_exit_label = NONE /\ pkg1.ce_struct_fields = make_struct_fields_map_mods mods` by
    (qpat_x_assum `Abbrev _` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     PairCases_on `decl` >> Cases_on `decl7 = NoneT` >>
     simp[package_external_fn_unit_def, set_external_package_target_def,
       update_cenv_nonreentrant_def, update_cenv_ret_abi_def,
       linked_external_env_exit, build_compile_env_unit_def, pairTheory.ELIM_UNCURRY]) >>
  qabbrev_tac `common = <|ec_env := pkg1; ec_pos_args := pkg2; ec_common_label := pkg0;
    ec_nonreentrant := pkg5; ec_nkey := pkg6; ec_transient := pkg7; ec_view := pkg8;
    ec_payable := pkg4; ec_body := pkg9; ec_return := pkg10|>` >>
  simp_tac bool_ss [pairTheory.UNCURRY] >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`vars` |-> `[]`] runtime_common_body_region_scoped) >>
  impl_tac >-
    (fs[Abbr `common`, external_common_shape_mode_ok_def, external_fn_shape_mode_ok_def,
        jump_label_ok_def, kwarg_vars_shape_mode_def] >>
     qpat_x_assum `!env ty stmts st. env.ce_struct_fields = _ /\ _ ==> _`
       (mp_tac o Q.ISPEC `pkg9` o Q.GEN `body` o SPEC_ALL) >> simp[]) >>
  simp[Abbr `common`, compile_common_function_body_def, compile_external_function_body_def,
    compile_register_kwarg_vars_def, EVERY_MEM] >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >> simp_tac (srw_ss()) [EVERY_MEM] >>
  disch_then (ACCEPT_TAC o CONJUNCT2 o CONJUNCT1)
QED

Theorem linked_runtime_fallback_body_regions_scoped:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  fb = set_fallback_package_target target (package_fallback_fn_unit mods tr keys fallback) /\
  fallback_shape_mode_ok F fb ==>
  case fb of NONE => T | SOME (ce,pay,nr,key,trans,view,ss,rt) =>
    !st. compile_state_ok st /\ shape_state st ==>
      peak_region_with_scoped_extend_runs mods window {} {} st
        (SND (compile_fallback_body ce pay nr key trans view ss rt st)) /\
      shape_state (SND (compile_fallback_body ce pay nr key trans view ss rt st))
Proof
  strip_tac >> mp_tac linked_scoped_noloop >> asm_rewrite_tac[] >> disch_tac >>
  qpat_x_assum `fb = _` (assume_tac o GSYM) >>
  Cases_on `fb` >> asm_simp_tac bool_ss [optionTheory.option_case_def] >> PairCases_on `x` >>
  `x0.ce_ctor_exit_label = NONE /\ x0.ce_struct_fields = make_struct_fields_map_mods mods` by
    (qpat_x_assum `set_fallback_package_target _ _ = SOME _` mp_tac >>
     Cases_on `fallback` >> simp[package_fallback_fn_unit_def, set_fallback_package_target_def] >>
     rename1 `package_fallback_fn_unit _ _ _ (SOME decl)` >> PairCases_on `decl` >>
     Cases_on `decl7 = NoneT` >>
     simp[package_fallback_fn_unit_def, set_fallback_package_target_def, update_cenv_ret_abi_def,
       update_cenv_nonreentrant_def, linked_external_env_exit, build_compile_env_unit_def,
       pairTheory.ELIM_UNCURRY] >> strip_tac >> gvs[]) >>
  qabbrev_tac `common = <|ec_env := x0; ec_pos_args := []; ec_common_label := "fn_";
    ec_nonreentrant := x2; ec_nkey := x3; ec_transient := x4; ec_view := x5;
    ec_payable := x1; ec_body := x6; ec_return := x7|>` >>
  simp_tac bool_ss [TypeBase.case_def_of ``:α # β``, pairTheory.UNCURRY] >> gen_tac >> strip_tac >>
  mp_tac (Q.INST [`w` |-> `window`, `s` |-> `st`, `ce` |-> `x0`,
        `args` |-> `[]`, `cds` |-> `4`, `pay` |-> `x1`, `nr` |-> `x2`, `key` |-> `x3`,
        `tr` |-> `x4`, `vw` |-> `x5`, `fss` |-> `x6`, `rt` |-> `x7`]
      runtime_selector_package_scoped) >>
  impl_tac >- (asm_rewrite_tac[] >> gen_tac >> strip_tac >> fs[fallback_shape_mode_ok_def] >>
    mp_tac (Q.INST [`vars` |-> `[]`, `st` |-> `t`] runtime_common_body_region_scoped) >>
    simp[Abbr `common`, external_common_shape_mode_ok_def, fallback_shape_mode_ok_def,
      jump_label_ok_def, kwarg_vars_shape_mode_def, compile_common_function_body_def,
      compile_register_kwarg_vars_def, compile_external_function_body_def, EVERY_MEM] >>
    CONV_TAC (REDEPTH_CONV BETA_CONV) >> asm_simp_tac (srw_ss()) [EVERY_MEM,
      compile_register_positional_args_def, comp_return_def, comp_bind_def, LET_THM,
      pairTheory.UNCURRY, fallback_shape_mode_ok_def] >>
    impl_tac >-
      (rpt gen_tac >> strip_tac >> qpat_x_assum `!env ty stmts st. env.ce_struct_fields = _ /\ _ ==> _`
        (qspecl_then [`env`,`ty`,`x6`,`st'`] mp_tac) >> simp[EVERY_MEM] >>
       disch_then (ACCEPT_TAC o CONJUNCT2 o CONJUNCT1)) >> simp_tac bool_ss []) >>
  `compile_external_fn_body (x0,[],4,x1,x2,x3,x4,x5,x6,x7) =
    compile_fallback_body x0 x1 x2 x3 x4 x5 x6 x7` by
    simp[compile_external_fn_body_def, compile_entry_checks_def, compile_external_function_body_def,
      compile_register_positional_args_def, compile_fallback_body_def, comp_ignore_bind_def,
      comp_bind_def, comp_return_def, FUN_EQ_THM, pairTheory.ELIM_UNCURRY] >>
  asm_rewrite_tac[] >>
  imp_res_tac (SIMP_RULE bool_ss [shape_mode_step_def] (Q.INST [`VP` |-> `K T`, `static` |-> `F`]
    compile_fallback_body_shape_mode)) >>
  Cases_on `compile_fallback_body x0 x1 x2 x3 x4 x5 x6 x7 st` >> fs[]
QED

Theorem internal_scoped_prefix_shape:
  cenv_static_mode_ok F ce ==>
  shape_mode_step (K T) F T compiler_label (\st. internal_label_ok st.cs_current_bb)
    (do imm <- (if ctor /\ im > 0 then
                  do p <- compile_fixed_region_with_id im;
                     return (SOME (SND p).buf_operand) od else return NONE);
        rb <- (if buf then do op <- emit_op PARAM [Lit 0w]; return (SOME op) od
               else return NONE);
        r <- compile_internal_prologue_args ce params (if buf then 1 else 0);
        pc <- emit_op RETPC_PARAM [Lit (n2w (SND r))];
        (case ret of SOME ty => if ce.ce_returns_count > 0 then
             do compile_alloc_buffer (type_memory_bytes ce ty); return () od
           else return () | NONE => return ());
        (if nr then compile_nonreentrant_lock key tr vw else return ());
        return ((FST r) with
          <| ce_return_buf := (case (rb,ce.ce_return_buf) of
                (SOME op,SOME (MemLoc _ sz)) => SOME (PtrVar op sz)
                | _ => ce.ce_return_buf);
             ce_return_pc := SOME (PtrVar pc 0);
             ce_imm_alloca := imm; ce_alloca_locals := T |>,pc) od)
    (\(env,pc) st. cenv_shape_mode_ok (K T) F st env /\
       env.ce_func_defaults = ce.ce_func_defaults /\ env.ce_struct_fields = ce.ce_struct_fields /\
       retpc_operand (K T) st pc)
Proof
  strip_tac >> irule shape_step_bind_mode >>
  qexists_tac `\imm st. (!b. imm = SOME b ==> plain_operand (K T) st b) /\
    internal_label_ok st.cs_current_bb` >> reverse conj_tac
  >- (qspecl_then [`ctor`,`im`] assume_tac
        (Q.INST [`VP` |-> `K T`,`static` |-> `F`] compile_internal_imm_alloc_shape_mode) >>
      drule_then (qspec_then `internal_label_ok` mp_tac) shape_step_keep_bb_mode >>
      impl_tac >- (rpt gen_tac >> IF_CASES_TAC >>
        simp[compile_fixed_region_with_id_def,comp_bind_def,comp_ignore_bind_def,
             comp_return_def,fresh_id_def,fresh_var_def,emit_def] >> strip_tac >> gvs[]) >>
      simp[]) >>
  qx_gen_tac `imm` >> BETA_TAC >>
  qabbrev_tac `imm_ok = \st. !b. imm = SOME b ==> plain_operand (K T) st b` >>
  `shape_mode_stable (K T) F imm_ok` by
    (simp[Abbr `imm_ok`,shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  irule shape_step_bind_mode >> qexists_tac
    `\rb st. (imm_ok st /\ (!op. rb = SOME op ==> plain_operand (K T) st op)) /\
      internal_label_ok st.cs_current_bb` >> reverse conj_tac
  >- (Cases_on `buf` >> simp[] >-
      (irule shape_step_bind_mode >>
       qexists_tac `\op st. (imm_ok st /\ plain_operand (K T) st op) /\
          internal_label_ok st.cs_current_bb` >> conj_tac
       >- (gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
       mp_tac (Q.SPECL [`T`,`compiler_label`,`imm_ok`,`PARAM`,`[Lit 0w]`]
           (Q.INST [`VP` |-> `K T`,`static` |-> `F`] shape_step_emit_op_mode)) >>
       simp[shape_mode_stable_def,label_or_plain_def,plain_operand_def,
         stackPlanTypesTheory.is_label_operand_def,lowered_inst_mode_ok_def,
         mk_inst_def,raw_opcode_ok_def,inst_shape_ok_def,inst_jump_labels_ok_def,
         is_read0_opcode_def,label_positions_ok_def,is_terminator_def] >> strip_tac >>
       drule_then (qspec_then `internal_label_ok` mp_tac) shape_step_keep_bb_mode >>
       impl_tac >- MATCH_ACCEPT_TAC emit_op_keep_bb >> simp[]) >>
      irule shape_step_return_mode >> simp[]) >>
  qx_gen_tac `rb` >> BETA_TAC >>
  qabbrev_tac `rb_ok = \st. imm_ok st /\ (!op. rb = SOME op ==> plain_operand (K T) st op)` >>
  `shape_mode_stable (K T) F rb_ok` by
    (simp[Abbr `rb_ok`] >> ho_match_mp_tac shape_stable_conj_mode >>
      simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  irule shape_step_bind_mode >> qexists_tac
    `\r st. (rb_ok st /\ cenv_shape_mode_ok (K T) F st
         (FST r with <|ce_return_pc := NONE; ce_ctor_exit_label := NONE|>)) /\
      internal_label_ok st.cs_current_bb /\
      FST r = ce with ce_vars := (FST r).ce_vars` >> reverse conj_tac
  >- (qspecl_then [`params`,`ce`,`if buf then 1 else 0`] assume_tac
       (Q.INST [`VP` |-> `K T`,`static` |-> `F`] compile_internal_prologue_args_shape_mode) >>
      drule shape_step_frame_mode >> disch_then (qspec_then `rb_ok` mp_tac) >>
      simp[] >> strip_tac >>
      drule_then (qspec_then `internal_label_ok` mp_tac) shape_step_keep_bb_mode >>
      impl_tac >- MATCH_ACCEPT_TAC compile_internal_prologue_args_keep_bb >>
      simp[shape_mode_step_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
      `cenv_shape_mode_ok (K T) F st (ce with <|ce_return_pc := NONE; ce_ctor_exit_label := NONE|>)` by
        (irule cenv_static_ok_shape_ok_mode >> fs[cenv_static_mode_ok_def] >> conj_tac >> first_assum ACCEPT_TAC) >>
      qpat_x_assum `!st x st'. compile_internal_prologue_args _ _ _ st = _ /\ _ ==> _`
        (qspecl_then [`st`,`r`,`st'`] mp_tac) >> simp[] >> strip_tac >>
      drule_all_then strip_assume_tac (SRULE [] compile_internal_prologue_args_shape) >> gvs[]) >>
  qx_gen_tac `r` >> BETA_TAC >>
  qabbrev_tac `args_ok = \st. rb_ok st /\ cenv_shape_mode_ok (K T) F st
    (FST r with <|ce_return_pc := NONE; ce_ctor_exit_label := NONE|>) /\
       FST r = ce with ce_vars := (FST r).ce_vars` >>
  `shape_mode_stable (K T) F args_ok` by
    (simp[Abbr `args_ok`] >> ho_match_mp_tac shape_stable_conj_mode >>
     simp[] >> ho_match_mp_tac shape_stable_conj_mode >>
     simp[cenv_shape_ok_stable_mode,shape_mode_stable_def]) >>
  irule shape_step_bind_mode >> qexists_tac
    `\pc st. args_ok st /\ retpc_operand (K T) st pc` >> reverse conj_tac
  >- (irule shape_step_conseq_mode >>
      irule_at Any (Q.SPECL [`compiler_label`,`args_ok`,`n2w (SND r)`]
        shape_step_emit_op_retpc_mode) >> simp[Abbr `args_ok`] >>
      qexists_tac `\st. rb_ok st /\ cenv_shape_mode_ok (K T) F st
        (FST r with <|ce_return_pc := NONE; ce_ctor_exit_label := NONE|>) /\
        FST r = ce with ce_vars := (FST r).ce_vars` >> simp[]) >>
  qx_gen_tac `pc` >> BETA_TAC >>
  qabbrev_tac `pc_ok = \st. args_ok st /\ retpc_operand (K T) st pc` >>
  `shape_mode_stable (K T) F pc_ok` by
    (simp[Abbr `pc_ok`] >> ho_match_mp_tac shape_stable_conj_mode >>
      simp[shape_mode_stable_def] >> metis_tac[retpc_operand_mono_mode]) >>
  irule shape_step_ignore_bind_mode >> qexists_tac `\u st. pc_ok st` >> reverse conj_tac
  >- (Cases_on `ret` >> simp[shape_step_return_mode] >>
      IF_CASES_TAC >> simp[shape_step_return_mode] >>
      irule shape_step_ignore_bind_mode >> qexists_tac `\u st. pc_ok st` >>
      simp[shape_step_return_mode] >>
      irule shape_step_frame_from_mode >> irule_at Any compile_alloc_buffer_shape_triv_mode >>
      qexists_tac `pc_ok` >> simp[]) >>
  gen_tac >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. pc_ok st` >> reverse conj_tac
  >- (Cases_on `nr` >> simp[shape_step_return_mode] >>
      irule shape_step_frame_from_mode >> irule_at Any compile_nonreentrant_lock_shape_mode >>
      qexists_tac `pc_ok` >> simp[]) >>
  gen_tac >> BETA_TAC >> irule shape_step_return_mode >>
  simp[Abbr `pc_ok`,Abbr `args_ok`,Abbr `rb_ok`,Abbr `imm_ok`] >> rpt strip_tac >>
  qpat_x_assum `FST r = ce with ce_vars := _` (fn th =>
    map_every (fn tm => assume_tac (SIMP_RULE (srw_ss()) [] (AP_TERM (Parse.Term tm) th)))
      [`\e:compile_env. e.ce_func_defaults`, `\e:compile_env. e.ce_struct_fields`,
       `\e:compile_env. e.ce_return_buf`]) >>
  fs[cenv_shape_mode_ok_def,cenv_static_mode_ok_def] >>
  Cases_on `rb` >> Cases_on `ce.ce_return_buf` >> gvs[loc_shape_ok_def] >>
  rpt strip_tac >> res_tac >> fs[]
QED

Triviality internal_scoped_region:
  cenv_static_mode_ok F ce /\ ce.ce_ctor_exit_label = NONE /\
  (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_struct_fields = ce.ce_struct_fields /\ env.ce_ctor_exit_label = NONE /\
    compile_state_ok st /\ shape_state st /\ cenv_shape_mode_ok (K T) F st env ==>
    peak_region_with_scoped_extend_runs mods window {} {} st
      (SND (compile_stmts env NoLoop ty ss st))) /\
  compile_state_ok st /\ shape_state st /\ internal_label_ok st.cs_current_bb ==>
  peak_region_with_scoped_extend_runs mods window {} {} st
    (SND (compile_internal_function ce params buf nr key tr vw ctor im ss ret st))
Proof
  strip_tac >>
  qabbrev_tac `p = (do imm <- (if ctor /\ im > 0 then
                  do p <- compile_fixed_region_with_id im;
                     return (SOME (SND p).buf_operand) od else return NONE);
        rb <- (if buf then do op <- emit_op PARAM [Lit 0w]; return (SOME op) od
               else return NONE);
        r <- compile_internal_prologue_args ce params (if buf then 1 else 0);
        pc <- emit_op RETPC_PARAM [Lit (n2w (SND r))];
        (case ret of SOME ty => if ce.ce_returns_count > 0 then
             do compile_alloc_buffer (type_memory_bytes ce ty); return () od
           else return () | NONE => return ());
        (if nr then compile_nonreentrant_lock key tr vw else return ());
        return ((FST r) with
          <| ce_return_buf := (case (rb,ce.ce_return_buf) of
                (SOME op,SOME (MemLoc _ sz)) => SOME (PtrVar op sz)
                | _ => ce.ce_return_buf);
             ce_return_pc := SOME (PtrVar pc 0);
             ce_imm_alloca := imm; ce_alloca_locals := T |>,pc) od)` >>
  Cases_on `p st` >> PairCases_on `q` >> rename1 `_ = ((env,pc),b)` >>
  qmatch_asmsub_abbrev_tac `prefix st = ((env,pc),b)` >>
  qabbrev_tac `ty = case ret of SOME t => t | NONE => BaseT BoolT` >>
  qabbrev_tac `t = SND (compile_stmts env NoLoop ty ss b)` >>
  qabbrev_tac `fin = SND ((do cs <- comp_get;
    (if block_is_terminated cs then return () else
       do (if nr then compile_nonreentrant_unlock key tr vw else return ());
          (case ret of NONE => emit_inst RET [pc] [] | SOME _ => emit_inst INVALID [] []) od);
    return () od) t)` >>
  `peak_target_region_step window {} {} st b /\
    EVERY (\i. i.inst_opcode <> SETFMP) (added_insts st b)` by
    (mp_tac (Q.INST [`s` |-> `st`,`w` |-> `window`] runtime_internal_scaffold_prefix) >> simp[GSYM (Abbr `prefix`)]) >>
  `shape_mode_extends (K T) F T compiler_label st b /\ shape_state b /\
    cenv_shape_mode_ok (K T) F b env /\ env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_struct_fields = ce.ce_struct_fields /\ retpc_operand (K T) b pc` by
    (mp_tac internal_scoped_prefix_shape >> simp[shape_mode_step_def,GSYM (Abbr `prefix`)] >>
     strip_tac >> first_x_assum (qspecl_then [`st`,`(env,pc)`,`b`] mp_tac) >> simp[]) >>
  `env.ce_ctor_exit_label = NONE` by
    (qpat_x_assum `prefix st = _` mp_tac >>
     simp_tac bool_ss [Abbr `prefix`,Abbr `p`,comp_bind_def,comp_ignore_bind_def,comp_return_def,pairTheory.UNCURRY] >>
     simp_tac bool_ss [pairTheory.ELIM_UNCURRY,LET_THM] >> strip_tac >>
     qmatch_asmsub_abbrev_tac `compile_internal_prologue_args ce params idx mid` >>
     Cases_on `compile_internal_prologue_args ce params idx mid` >>
     drule compile_internal_prologue_args_shape >> strip_tac >> gvs[]) >>
  `compile_state_ok b /\ st.cs_next_var <= b.cs_next_var` by
    fs[peak_target_region_step_def,peak_target_emit_step_def,shape_mode_extends_def] >>
  `peak_region_with_scoped_extend_runs mods window {} {} b t` by simp[Abbr `t`] >>
  `compile_state_ok t` by fs[peak_target_region_step_def,peak_target_emit_step_def] >>
  `b.cs_next_var <= t.cs_next_var` by simp[Abbr `t`,SRULE [abi_decoder_vars_mono_def] compile_stmts_vars_mono] >>
  `peak_target_region_step window {} {} t fin /\ EVERY (\i. i.inst_opcode <> SETFMP) (added_insts t fin) /\
    EVERY (shape_inst_names (not_fresh_at b)) (added_insts t fin) /\ fin.cs_next_var = t.cs_next_var` by
    (mp_tac (Q.INST [`b` |-> `b`, `s` |-> `t`, `w` |-> `window`] (INST_TYPE [alpha |-> ``:type``] runtime_internal_scaffold_suffix)) >> simp[Abbr `fin`]) >>
  `peak_region_with_scoped_extend_runs mods window {} {} t fin` by
    (mp_tac (Q.INST [`window` |-> `window`,`allowed` |-> `{}:string set`,`binds` |-> `{}:string set`,
      `st` |-> `t`,`st'` |-> `fin`] peak_target_region_step_no_restore_scoped_runs) >> simp[]) >>
  `peak_region_with_scoped_extend_runs mods window {} {} b fin` by
    (irule peak_target_region_step_compose_scoped_extend_runs >> qexists_tac `t` >> simp[] >>
     rpt strip_tac >> fs[EVERY_MEM,shape_inst_names_def] >> rpt strip_tac >>
     disj1_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >> qexists_tac `b` >> simp[] >> res_tac) >>
  `peak_target_region_step window {} {} st fin` by
    (irule peak_target_region_step_compose >> qexists_tac `b` >> simp[]) >>
  `peak_region_with_scoped_extend_runs mods window {} {} st fin` by
    (mp_tac (Q.INST [`a` |-> `st`,`b` |-> `b`,`c` |-> `fin`,
      `t` |-> `{}:string set`,`p` |-> `{}:string set`,`more` |-> `{}:string set`,
      `binds` |-> `{}:string set`,`w` |-> `window`] peak_target_scoped_runs_after_plain_prefix) >>
     impl_tac >- (simp[] >> fs[peak_target_region_step_def]) >> simp[]) >>
  `compile_internal_function ce params buf nr key tr vw ctor im ss ret =
    comp_bind prefix (\(e,r). do compile_stmts e NoLoop ty ss; cs <- comp_get;
      (if block_is_terminated cs then return () else do
         (if nr then compile_nonreentrant_unlock key tr vw else return ());
         (case ret of NONE => emit_inst RET [r] [] | SOME _ => emit_inst INVALID [] []) od);
      return () od)` by
    simp[Abbr `prefix`,Abbr `p`,Abbr `ty`,compile_internal_function_def,
         comp_bind_assoc,comp_ignore_bind_def,fragFuelTheory.comp_bind_return] >>
  `SND (compile_internal_function ce params buf nr key tr vw ctor im ss ret st) = fin` suffices_by
    (simp_tac bool_ss [] >> disch_then SUBST1_TAC >>
     RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_rewrite_tac []) >>
  asm_simp_tac bool_ss [comp_bind_def,comp_ignore_bind_def,pairTheory.ELIM_UNCURRY] >>
  simp_tac bool_ss [Abbr `fin`,Abbr `t`,comp_bind_def,comp_ignore_bind_def,
    comp_get_def,comp_return_def,pairTheory.ELIM_UNCURRY,LET_THM,pairTheory.FST,pairTheory.SND]
QED

Theorem linked_internal_package_regions_scoped:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  packages =
    MAP (set_internal_package_target target o package_internal_fn_unit mods tr keys mode ilen) fs /\
  EVERY (internal_fn_shape_mode_ok F) packages ==>
  EVERY (\(k,ce,ps,buf,nr,key,tr,vw,ctor,im,ss,rt).
    !st. compile_state_ok st /\ shape_state st /\ internal_label_ok st.cs_current_bb ==>
      peak_region_with_scoped_extend_runs mods window {} {} st
        (SND (compile_internal_function ce ps buf nr key tr vw ctor im ss rt st))) packages
Proof
  suspend "assembly"
QED

Resume linked_internal_package_regions_scoped[assembly]:
  strip_tac >> gvs[] >> fs[EVERY_MAP,EVERY_MEM] >>
  qx_gen_tac `f` >> PairCases_on `f` >> strip_tac >>
  first_x_assum drule >> simp[combinTheory.o_DEF,package_internal_fn_unit_def,
    set_internal_package_target_def,internal_fn_shape_mode_ok_def] >> strip_tac >>
  simp[combinTheory.o_DEF,package_internal_fn_unit_def,set_internal_package_target_def] >>
  gen_tac >> strip_tac >>
  irule (SIMP_RULE (srw_ss()) [EVERY_MEM] internal_scoped_region) >> asm_simp_tac bool_ss [] >>
  simp[update_cenv_nonreentrant_def,build_compile_env_unit_def] >>
  rpt (pairarg_tac >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`ce` |-> `env`, `window` |-> `window`, `mods` |-> `mods`]
    (cj 2 peak_compile_stmt_scoped_with_runs)) >>
  asm_simp_tac bool_ss [] >>
  disch_then (qspecl_then [`env`,`NoLoop`,`ty`,`f8`,`st'`] mp_tac) >>
  simp[peak_stmt_targets_def,loop_ctx_shape_ok_def,EVERY_MEM] >>
  strip_tac >> first_assum ACCEPT_TAC
QED
Finalise linked_internal_package_regions_scoped

Triviality ctor_scoped_prefix_shape:
  cenv_static_mode_ok F ce /\ ce.ce_return_pc = NONE ==>
  shape_mode_step (K T) F F compiler_label (\st. T)
    (do compile_entry_checks 0 pay;
        imm <- (if cap > 0 then do p <- compile_fixed_region_with_id cap;
                   return (SND p).buf_operand od else return (Lit 0w));
        env <- compile_register_constructor_args
          (ce with ce_imm_alloca := (if cap > 0 then SOME imm else NONE)) args 0 data_size;
        (if nr then compile_nonreentrant_lock key tr vw else return ());
        lbl <- fresh_label "ctor_exit";
        return (imm,env with ce_ctor_exit_label := SOME lbl,lbl) od)
    (\(imm,env,lbl) st. cenv_shape_mode_ok (K T) F st env /\ plain_operand (K T) st imm /\
       env.ce_func_defaults = ce.ce_func_defaults /\ env.ce_struct_fields = ce.ce_struct_fields /\
       env.ce_return_pc = NONE /\ env.ce_ctor_exit_label = SOME lbl /\ compiler_label lbl)
Proof
  strip_tac >> irule shape_step_ignore_bind_mode >> qexists_tac `\u st. T` >>
  reverse conj_tac >- simp[compile_entry_checks_shape_mode] >> gen_tac >> BETA_TAC >>
  irule shape_step_bind_mode >> qexists_tac `\imm st. plain_operand (K T) st imm` >>
  reverse conj_tac
  >- (IF_CASES_TAC
      >- (irule shape_step_bind_mode >> qexists_tac `\p st. plain_operand (K T) st (SND p).buf_operand` >>
          reverse conj_tac >- irule deploy_fixed_region_plain_mode >>
          gen_tac >> BETA_TAC >> irule shape_step_return_mode >> simp[]) >>
      irule shape_step_return_mode >> simp[plain_operand_def,stackPlanTypesTheory.is_label_operand_def]) >>
  qx_gen_tac `imm` >> BETA_TAC >> irule shape_step_bind_mode >>
  qexists_tac `\env st. cenv_shape_mode_ok (K T) F st env /\ plain_operand (K T) st imm /\
    env.ce_func_defaults = ce.ce_func_defaults /\ env.ce_struct_fields = ce.ce_struct_fields /\
    env.ce_return_pc = NONE` >>
  reverse conj_tac >-
    (qmatch_goalsub_abbrev_tac `compile_register_constructor_args ce0 args 0 data_size` >>
     `!st. plain_operand (K T) st imm ==> cenv_shape_mode_ok (K T) F st ce0` by
       (rpt strip_tac >> simp[Abbr `ce0`] >> irule cenv_shape_ok_install_imm_alloca_mode >>
        simp[] >> metis_tac[cenv_static_ok_shape_ok_mode]) >>
     `ce0.ce_return_pc = NONE /\ ce0.ce_func_defaults = ce.ce_func_defaults /\
       ce0.ce_struct_fields = ce.ce_struct_fields` by simp[Abbr `ce0`] >>
     mp_tac (Q.SPECL [`args`,`ce0`,`0`,`data_size`]
       (Q.INST [`VP` |-> `K T`,`static` |-> `F`] compile_register_constructor_args_shape_mode)) >>
     simp[shape_mode_step_def] >> rpt strip_tac >> first_x_assum drule_all >> strip_tac >>
     metis_tac[plain_operand_mono_mode, register_constructor_args_defaults,
       register_constructor_args_struct_fields, pairTheory.FST]) >>
  qx_gen_tac `env` >> BETA_TAC >> irule shape_step_ignore_bind_mode >>
  qexists_tac `\u st. cenv_shape_mode_ok (K T) F st env /\ plain_operand (K T) st imm /\
    env.ce_func_defaults = ce.ce_func_defaults /\ env.ce_struct_fields = ce.ce_struct_fields /\
    env.ce_return_pc = NONE` >>
  reverse conj_tac >-
    (Cases_on `nr` >> simp[shape_step_return_mode] >>
     mp_tac (Q.SPECL [`F`,`compiler_label`,`key`,`tr`,`vw`]
       (Q.INST [`VP` |-> `K T`,`static` |-> `F`] compile_nonreentrant_lock_shape_mode)) >>
     simp[shape_mode_step_def] >> rpt strip_tac >> first_x_assum drule_all >> strip_tac >>
     metis_tac[plain_operand_mono_mode, SIMP_RULE bool_ss [shape_mode_stable_def]
       (Q.SPEC `env` (Q.INST [`VP` |-> `K T`,`static` |-> `F`] cenv_shape_ok_stable_mode))]) >>
  gen_tac >> BETA_TAC >> irule shape_step_bind_mode >>
  qexists_tac `\lbl st. (cenv_shape_mode_ok (K T) F st env /\ plain_operand (K T) st imm /\
    env.ce_func_defaults = ce.ce_func_defaults /\ env.ce_struct_fields = ce.ce_struct_fields /\
    env.ce_return_pc = NONE) /\ compiler_label lbl` >>
  reverse conj_tac >-
    (ho_match_mp_tac shape_step_fresh_label_mode >> simp[shape_mode_stable_def] >>
     metis_tac[plain_operand_mono_mode, SIMP_RULE bool_ss [shape_mode_stable_def]
       (Q.SPEC `env` (Q.INST [`VP` |-> `K T`,`static` |-> `F`] cenv_shape_ok_stable_mode))]) >>
  qx_gen_tac `lbl` >> BETA_TAC >> irule shape_step_return_mode >>
  simp[cenv_shape_mode_ok_def,jump_label_ok_def] >> metis_tac[]
QED

Triviality ctor_scoped_suffix_gap:
  shape_state t /\ plain_operand (K T) a imm /\
  plain_operand (K T) t imm /\
  a.cs_next_var <= t.cs_next_var /\ compiler_label lbl /\
  a.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= t.cs_next_var /\
  fin = SND ((do emit_jmp_if_not_terminated lbl; new_block lbl;
      (if nr then compile_nonreentrant_unlock key tr vw else return ());
      compile_constructor_epilogue runtime_size cap imm od) t) ==>
    t.cs_next_var <= fin.cs_next_var /\
    EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
      (added_insts t fin)
Proof
  strip_tac >>
  qabbrev_tac `VP = \v. not_fresh_at es v \/ ~not_fresh_at es' v` >>
  `shape_fresh_names VP t` by
    (simp[shape_fresh_names_def,Abbr `VP`] >> metis_tac[not_fresh_at_mono]) >>
  `plain_operand VP t imm` by
    (fs[plain_operand_def,Abbr `VP`] >> metis_tac[not_fresh_at_mono]) >>
  qabbrev_tac `R = \st. plain_operand VP st imm` >>
  `shape_mode_stable VP F R` by
    (rw[shape_mode_stable_def,Abbr `R`] >> metis_tac[plain_operand_mono_mode]) >>
  `shape_mode_step VP F F compiler_label (\st. T)
      (emit_jmp_if_not_terminated lbl) (\u st. T)` by
    (simp[emit_jmp_if_not_terminated_def] >>
     irule shape_step_bind_mode >> qexists_tac `\cs st. T` >>
     conj_tac >- (gen_tac >> BETA_TAC >> IF_CASES_TAC
       >- simp[shape_step_return_mode] >>
       mp_tac (Q.SPECL [`F`,`compiler_label`,`\st. T`,`JMP`,`[Label lbl]`,`[]`]
         (Q.INST [`VP` |-> `VP`,`static` |-> `F`] shape_step_emit_inst_mode)) >>
       simp[shape_mode_stable_def,label_or_plain_def,stackPlanTypesTheory.is_label_operand_def,
         lowered_inst_mode_ok_def,mk_inst_def,raw_opcode_ok_def,inst_shape_ok_def,
         inst_jump_labels_ok_def,is_terminator_def,is_read0_opcode_def,
         label_positions_ok_def,operand_case_not_label,is_param_opcode_def,jump_label_ok_def]) >>
     simp[shape_mode_step_def,comp_get_def,shape_extends_refl_mode]) >>
  `!m:unit compiler. shape_mode_step VP F F compiler_label (\st. T) m (\u st. T) ==>
      shape_mode_step VP F F compiler_label R m (\u st. R st)` by
    (rpt strip_tac >> drule_all (Q.INST [`R` |-> `R`] shape_step_frame_mode) >> simp[Abbr `R`]) >>
  `shape_mode_step VP F F compiler_label R
    (do emit_jmp_if_not_terminated lbl; new_block lbl;
      (if nr then compile_nonreentrant_unlock key tr vw else return ());
      compile_constructor_epilogue runtime_size cap imm od) (\u st. T)` by
    (irule shape_step_ignore_bind_mode >> qexists_tac `\u st. R st` >>
     simp[] >>
     irule shape_step_ignore_bind_mode >> qexists_tac `\u st. R st` >>
     reverse conj_tac >- (simp[Abbr `R`,shape_step_new_block_mode,compiler_label_not_internal,
       shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
     simp[] >> irule shape_step_ignore_bind_mode >> qexists_tac `\u st. R st` >>
     conj_tac >- (gen_tac >> simp[Abbr `R`,ctorShapePropsTheory.compile_constructor_epilogue_shape_mode]) >>
     Cases_on `nr` >> simp[ETA_AX] >>
     RULE_ASSUM_TAC (SIMP_RULE bool_ss [ETA_AX]) >> first_x_assum irule >>
     simp[compile_nonreentrant_unlock_shape_mode,shape_step_return_mode]) >>
  qpat_x_assum `shape_mode_step _ _ _ _ R _ _` mp_tac >>
  simp[shape_mode_step_def,Abbr `R`] >> disch_then (qspec_then `t` mp_tac) >>
  qmatch_goalsub_abbrev_tac `SND p` >> Cases_on `p` >>
  simp[shape_mode_extends_def,Abbr `VP`]
QED

Theorem deploy_constructor_entry_region_scoped:
  cenv_static_mode_ok F ce /\ ce.ce_return_pc = NONE /\
  ce.ce_struct_fields = make_struct_fields_map_mods mods /\
  (!env st. env.ce_func_defaults = ce.ce_func_defaults /\ env.ce_return_pc = NONE /\
    env.ce_struct_fields = make_struct_fields_map_mods mods /\
    compile_state_ok st /\ shape_state st /\ cenv_shape_mode_ok (K T) F st env ==>
    peak_region_with_scoped_extend_runs mods window (peak_stmt_targets env NoLoop) {} st
      (SND (compile_stmts env NoLoop NoneT fbody st)) /\
      shape_state (SND (compile_stmts env NoLoop NoneT fbody st))) /\
  compile_state_ok s /\ shape_state s ==>
  peak_region_with_scoped_extend_runs mods window {} {} s
    (SND (compile_generate_deploy T runtime_size cap args data_size [] ce fbody pay nr key tr s))
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `?x y z vw. ce.ce_nonreentrant = (x,y,z,vw)` by metis_tac[pairTheory.ABS_PAIR_THM] >>
  qabbrev_tac `p = do compile_entry_checks 0 pay;
       imm <- (if cap > 0 then do v <- compile_fixed_region_with_id cap;
                 return (SND v).buf_operand od else return (Lit 0w));
       env <- compile_register_constructor_args
         (ce with ce_imm_alloca := (if cap > 0 then SOME imm else NONE)) args 0 data_size;
       (if nr then compile_nonreentrant_lock key tr vw else return ());
       return (imm,env) od` >>
  Cases_on `p s` >> PairCases_on `q` >> rename1 `p s = ((imm,env),a)` >>
  Cases_on `fresh_label "ctor_exit" a` >> rename1 `fresh_label "ctor_exit" a = (lbl,b)` >>
  qabbrev_tac `env1 = env with ce_ctor_exit_label := SOME lbl` >>
  qabbrev_tac `t = SND (compile_stmts env1 NoLoop NoneT fbody b)` >>
  qabbrev_tac `fin = SND ((do emit_jmp_if_not_terminated lbl; new_block lbl;
    (if nr then compile_nonreentrant_unlock key tr vw else return ());
    compile_constructor_epilogue runtime_size cap imm od) t)` >>
  `peak_target_region_step window {} {} s a /\ EVERY (\i. i.inst_opcode <> SETFMP) (added_insts s a)` by
    (mp_tac (CONJUNCT1 deploy_constructor_scaffold_cuts) >> simp[GSYM (Abbr `p`)]) >>
  `compile_state_ok a /\ cs_extends s a` by fs[peak_target_region_step_def,peak_target_emit_step_def] >>
  drule_all_then strip_assume_tac fresh_label_produces_external >>
  `shape_state b /\ cenv_shape_mode_ok (K T) F b env1 /\
    plain_operand (K T) b imm /\ env1.ce_func_defaults = ce.ce_func_defaults /\
    env1.ce_struct_fields = ce.ce_struct_fields /\ env1.ce_return_pc = NONE /\
    compiler_label lbl /\ s.cs_next_var <= b.cs_next_var` by
    (mp_tac (Q.INST [`vw` |-> `vw`] ctor_scoped_prefix_shape) >>
     simp[shape_mode_step_def] >> strip_tac >>
     first_x_assum (qspecl_then [`s`,`(imm,env1,lbl)`,`b`] mp_tac) >>
     impl_tac >-
       (qpat_x_assum `p s = _` (mp_tac o AP_TERM
          ``\((i:operand,e:compile_env),st:compile_state). (\(l,m). ((i,e with ce_ctor_exit_label := SOME l,l),m))
                          (fresh_label "ctor_exit" st)``) >>
        simp[Abbr `p`,Abbr `env1`,comp_bind_def,comp_return_def,comp_ignore_bind_def,
             pairTheory.ELIM_UNCURRY]) >>
     simp[shape_mode_extends_def]) >>
  `peak_region_with_scoped_extend_runs mods window {lbl} {} b t /\ shape_state t` by
    (qpat_x_assum `!env st. _ ==> _` (qspecl_then [`env1`,`b`] mp_tac) >>
     simp[Abbr `t`,Abbr `env1`,peak_stmt_targets_def,pred_setTheory.EXTENSION]) >>
  `peak_target_region_step window {lbl} {} b t` by fs[] >>
  `compile_state_ok t /\ label_external t lbl` by
    (conj_tac >- fs[peak_target_region_step_def,peak_target_emit_step_def] >>
     qpat_x_assum `peak_target_region_step window {lbl} {} b t` mp_tac >>
     simp_tac bool_ss [peak_target_region_step_def,peak_target_emit_step_def] >> strip_tac >>
     drule block_labels_cs_extends >> disch_then (mp_tac o AP_TERM ``MEM (lbl:string)``) >>
     drule emitHelperPropsTheory.compiler_labels_future_antimono >>
     fs[label_external_def,bound_labels_def,all_blocks_def,MAP_APPEND,MAP_REVERSE,EVERY_MEM,SUBSET_DEF] >>
     metis_tac[]) >>
  `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM,expr_shape_root_mode_def] >>
  `plain_operand (K T) t imm` by
    (mp_tac (Q.SPECL [`env1`,`NoLoop`,`NoneT`,`fbody`]
       (Q.INST [`VP` |-> `K T`,`static` |-> `F`] (cj 2 compile_stmt_shape_mode))) >>
     simp[supported_stmt_exists_false] >> simp_tac bool_ss [shape_mode_step_def] >>
     disch_then (qspec_then `b` mp_tac) >>
     Cases_on `compile_stmts env1 NoLoop NoneT fbody b` >>
     fs[Abbr `t`,shape_fresh_names_def,loop_ctx_shape_ok_def] >>
     metis_tac[plain_operand_mono_mode]) >>
  `b.cs_next_var <= t.cs_next_var` by
    simp[Abbr `t`,SRULE [abi_decoder_vars_mono_def] compile_stmts_vars_mono] >>
  `peak_target_region_step window {lbl} {lbl} t fin /\
    EVERY (\i. i.inst_opcode <> SETFMP) (added_insts t fin)` by
    (simp_tac bool_ss [Abbr `fin`] >>
     irule (SIMP_RULE bool_ss [] (CONJUNCT2 deploy_constructor_scaffold_cuts)) >> simp[]) >>
  `peak_region_with_scoped_extend_runs mods window {lbl} {lbl} t fin` by
    (mp_tac (Q.INST [`window` |-> `window`,`allowed` |-> `{lbl}`,`binds` |-> `{lbl}`,
       `st` |-> `t`,`st'` |-> `fin`] peak_target_region_step_no_restore_scoped_runs) >> simp[]) >>
  `peak_region_with_scoped_extend_runs mods window {lbl} {lbl} b t` by
    (irule peak_target_region_mono_scoped_runs >> qexistsl_tac [`{lbl}`,`{}`] >> simp[]) >>
  `t.cs_next_var <= fin.cs_next_var` by
    (mp_tac (Q.INST [`a` |-> `b`,`es` |-> `b`,`es'` |-> `t`,`t` |-> `t`,
      `fin` |-> `fin`] ctor_scoped_suffix_gap) >> simp[Abbr `fin`]) >>
  `peak_region_with_scoped_extend_runs mods window {lbl} {lbl} b fin` by
    (irule peak_target_region_step_compose_scoped_extend_runs >> qexists_tac `t` >>
     simp[] >> rpt strip_tac >>
     mp_tac (Q.INST [`a` |-> `b`,`es` |-> `es`,`es'` |-> `es'`,
       `t` |-> `t`,`fin` |-> `fin`] ctor_scoped_suffix_gap) >> simp[Abbr `fin`]) >>
  `!ai ri. peak_scoped_extend_run mods b fin ai ri ==> peak_scoped_extend_run mods a fin ai ri` by
    (simp_tac bool_ss [] >> rpt gen_tac >> disch_tac >>
     irule (SIMP_RULE bool_ss [] peak_scoped_extend_run_weaken_start) >> qexists_tac `b` >>
     imp_res_tac cs_extends_fresh_label >> imp_res_tac fresh_label_next_var >> asm_simp_tac bool_ss [arithmeticTheory.LESS_EQ_REFL]) >>
  `peak_region_with_scoped_extend_runs mods window {} {} a fin` by
    (mp_tac (Q.INST [`witness` |-> `peak_scoped_extend_run mods`,
       `allowed` |-> `{}`,`binds` |-> `{}`,`st` |-> `a`,`mid` |-> `b`,
       `suffix` |-> `"ctor_exit"`,`fin` |-> `fin`,`lbl` |-> `lbl`,
       `window` |-> `window`] peak_target_region_step_fresh_label_scope_with_restore) >>
     RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_simp_tac bool_ss [] >>
     disch_then irule >> first_assum ACCEPT_TAC) >>
  `peak_target_region_step window {} {} s fin` by
    (irule peak_target_region_step_compose >> qexists_tac `a` >> simp[]) >>
  `peak_target_emit_step {} s a` by fs[peak_target_region_step_def] >>
  `s.cs_next_var <= a.cs_next_var` by (imp_res_tac fresh_label_next_var >> fs[]) >>
  `peak_region_with_scoped_extend_runs mods window {} {} s fin` by
    (mp_tac (Q.INST [`w` |-> `window`,`t` |-> `{}`,`p` |-> `{}`,`a` |-> `s`,
       `b` |-> `a`,`c` |-> `fin`,`more` |-> `{}`,`binds` |-> `{}`]
      peak_target_scoped_runs_after_plain_prefix) >> simp[]) >>
  `SND (compile_generate_deploy T runtime_size cap args data_size [] ce fbody pay nr key tr s) = fin` suffices_by
    (simp_tac bool_ss [] >> disch_then SUBST1_TAC >> RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_rewrite_tac[]) >>
  qpat_x_assum `p s = _` (mp_tac o AP_TERM
    ``\((imm:operand,env:compile_env),st:compile_state).
      SND ((do lbl <- fresh_label "ctor_exit";
          compile_stmts (env with ce_ctor_exit_label := SOME lbl) NoLoop NoneT fbody;
          emit_jmp_if_not_terminated lbl; new_block lbl;
          (if nr then compile_nonreentrant_unlock key tr vw else return ());
          compile_constructor_epilogue runtime_size cap imm od) st)``) >>
  simp[Abbr `p`,Abbr `fin`,Abbr `t`,Abbr `env1`,compile_generate_deploy_def,
       compile_entry_checks_def,emit_jmp_if_not_terminated_def,compile_internal_fn_bodies_def,
       comp_bind_def,comp_ignore_bind_def,comp_return_def,comp_get_def,pairTheory.ELIM_UNCURRY]
QED

Theorem run_deploy_lowering_without_constructor_scoped:
  run_deploy_lowering F rpolicy bc ilen args data_size ints ce ss pay nr key tr lbl =
    SOME dunit /\ MEM fn dunit.cu_context.ctx_functions ==>
  function_dalloca_windows window fn /\
  !bk r. MEM bk fn.fn_blocks /\ r < LENGTH bk.bb_instructions /\
    (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
    ?b0 i mids start finish. extend_restore_ok fn.fn_blocks b0 i mids bk r /\
      peak_scoped_extend_run mods start finish (EL i b0.bb_instructions) (EL r bk.bb_instructions) /\
      (ALL_DISTINCT (fn_labels fn) ==> fn_has_code start finish fn)
Proof
  simp[run_deploy_lowering_def, compile_generate_deploy_def,
       comp_ignore_bind_def, comp_bind_def, comp_return_def, pairTheory.ELIM_UNCURRY] >>
  qabbrev_tac `st' = SND (compile_simple_deploy (LENGTH (bc:byte list)) ilen
                              (initial_compile_state lbl))` >>
  gvs[AllCaseEqs()] >>
  rpt strip_tac >> gvs[install_immutable_reservation_def] >>
  `compile_simple_deploy (LENGTH bc) ilen =
   compile_constructor_epilogue (LENGTH bc + ilen) 0 (Lit 0w)` by
    simp[compile_simple_deploy_def, compile_constructor_epilogue_def] >>
  `EVERY (\i. i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP)
    (state_insts st')` by
    (mp_tac (Q.INST [`P` |-> `\opc. opc <> DALLOCA /\ opc <> SETFMP`,
        `sz` |-> `LENGTH (bc:byte list) + ilen`, `cap` |-> `0`, `imm` |-> `Lit 0w`]
      loweringFunctionOpcodesTheory.outcomes_free_constructor_epilogue) >> simp[] >>
     disch_then (qspec_then `initial_compile_state lbl` mp_tac) >>
     fs[Abbr `st'`, loweringPackageInstsTheory.initial_compile_state_insts]) >>
  drule_all loweringPackageInstsTheory.extract_context_with_internals_every >>
  simp[fn_insts_def, EVERY_MEM, function_dalloca_windows_def] >>
  rpt strip_tac >>
  metis_tac[EL_MEM, unitShapeDefsTheory.MEM_fn_insts_blocks]
QED

Theorem package_fallback_fn_unit_shape_dynamic:
  fallback_shape_mode_ok F
    (set_fallback_package_target target (package_fallback_fn_unit mods tr keys fallback))
Proof
  Cases_on `fallback` >-
    simp[package_fallback_fn_unit_def, set_fallback_package_target_def,
      fallback_shape_mode_ok_def] >>
  rename1 `SOME decl` >> PairCases_on `decl` >>
  qabbrev_tac `ce = build_compile_env_unit mods decl0 External decl1 decl4 decl5 decl7 decl8 tr` >>
  `cenv_static_mode_ok F ce /\ (External <> Internal ==> ce.ce_return_pc = NONE)` by
    (unabbrev_all_tac >> match_mp_tac build_compile_env_unit_static_mode >>
     simp[expr_shape_root_mode_dynamic, EVERY_MEM, dynamic_raw_expr_shape]) >>
  Cases_on `decl7 = NoneT` >>
  gvs[package_fallback_fn_unit_def, set_fallback_package_target_def,
    fallback_shape_mode_ok_def, update_cenv_ret_abi_def, update_cenv_nonreentrant_def,
    cenv_static_mode_ok_def, expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape] >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Theorem linked_runtime_ordinary_package_cut_scoped:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  check_contract F layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (fs,internal_src,fallback,ctor,imports) /\
  sels = build_selectors (type_env_all_modules mods) (MAP SND fs) /\
  exts = MAP (set_external_package_target target o package_external_fn_unit mods tr keys) fs /\
  fb = set_fallback_package_target target (package_fallback_fn_unit mods tr keys fallback) /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  run_lowering sels exts ints fb policy 0 0 [] info "__entry" = SOME unit /\
  compile_generate_runtime sels exts ints fb Linear 0 0 [] info
    (initial_compile_state "__entry") = ((),fin) ==>
  ?mid r.
    peak_region_with_scoped_extend_runs mods window (set (MAP FST exts)) (set (MAP FST exts))
      (initial_compile_state "__entry") mid /\
    shape_state mid /\ compile_internal_fn_bodies ints mid = (r,fin) /\
    (!k. k IN set (MAP FST exts) ==> isPREFIX "fn_" k)
Proof
  strip_tac >>
  `MAP (FST o SND) sels = MAP FST exts /\ EVERY (\p. isPREFIX "fn_" (FST p)) exts` by
    asm_simp_tac bool_ss [linked_runtime_selector_labels] >>
  `EVERY (\(sel,k,z). isPREFIX "fn_" k) sels` by asm_simp_tac bool_ss [build_selectors_fn_labels] >>
  `ALL_DISTINCT (MAP FST exts)` by
    (irule runtime_ordinary_package_labels_distinct >>
     fs[internal_label_ok_def] >> metis_tac[]) >>
  `EVERY (external_fn_shape_mode_ok F) exts /\ fallback_shape_mode_ok F fb` by
    simp[EVERY_MAP, combinTheory.o_DEF, package_external_fn_unit_shape_dynamic,
      package_fallback_fn_unit_shape_dynamic] >>
  drule_all_then assume_tac linked_runtime_external_body_regions_scoped >>
  drule_all_then assume_tac linked_runtime_fallback_body_regions_scoped >>
  qabbrev_tac `lsels = MAP (\(sel,k,z). (sel,k)) sels` >>
  `MAP SND lsels = MAP FST exts` by
    (qpat_assum `MAP (FST o SND) sels = _` (SUBST1_TAC o SYM) >>
     simp_tac bool_ss [Abbr `lsels`, MAP_MAP_o] >>
     irule MAP_CONG >> simp[pairTheory.FORALL_PROD, combinTheory.o_DEF]) >>
  `compile_state_ok (initial_compile_state "__entry")` by
    (simp[compile_state_ok_def, initial_compile_state_def, bound_labels_def, DISJOINT_ALT] >>
     strip_tac >> drule runtime_future_label_prefix >> simp[]) >>
  `EVERY (\(sel,k). isPREFIX "fn_" k) lsels` by
    (qpat_assum `EVERY (\p. isPREFIX "fn_" (FST p)) exts` mp_tac >>
     qpat_assum `MAP SND lsels = _`
       (mp_tac o AP_TERM ``EVERY (isPREFIX "fn_")``) >>
     simp[EVERY_MAP, combinTheory.o_DEF, LAMBDA_PROD]) >>
  `!k. MEM k (MAP FST exts) ==> label_external (initial_compile_state "__entry") k` by
    (rpt strip_tac >> irule runtime_initial_external >> fs[EVERY_MEM, MEM_MAP]) >>
  qpat_x_assum `exts = _` kall_tac >> qpat_x_assum `fb = _` kall_tac >>
  qpat_x_assum `sels = _` kall_tac >>
  qpat_x_assum `compile_generate_runtime _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp_tac bool_ss [compile_generate_runtime_linear_split] >>
  once_rewrite_tac[comp_ignore_bind_def] >> once_rewrite_tac[comp_bind_def] >>
  simp_tac bool_ss [LET_THM, pairTheory.UNCURRY] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `comp_bind _ _ mid` >>
  Cases_on `compile_internal_fn_bodies ints mid` >>
  rename1 `compile_internal_fn_bodies ints mid = (res,final)` >>
  `final = fin` by fs[comp_bind_def, comp_return_def] >>
  qexistsl_tac [`mid`, `res`] >>
  conj_tac
  >- (mp_tac (Q.INST [`s` |-> `initial_compile_state "__entry"`, `sels` |-> `lsels`,
        `a` |-> `set (MAP FST exts)`, `w` |-> `window`] runtime_ordinary_fresh_entry_scoped) >>
      impl_tac >- asm_simp_tac bool_ss [SUBSET_REFL, shape_state_initial_compile_state] >>
      simp_tac bool_ss [Abbr `mid`, comp_bind_def, comp_ignore_bind_def,
        LET_THM, pairTheory.UNCURRY] >>
      qpat_assum `Abbrev (lsels = _)` (fn ab =>
        REWRITE_TAC [GSYM (SIMP_RULE bool_ss [markerTheory.Abbrev_def] ab)]) >>
      asm_simp_tac bool_ss []) >>
  conj_tac
  >- (mp_tac (Q.SPECL [`sels`,`exts`,`fb`,`0`,`0`,`[]`,`info`]
        (Q.INST [`VP` |-> `K T`,`static` |-> `F`] compile_linear_runtime_entry_shape_mode)) >>
      asm_simp_tac bool_ss [shape_mode_step_def] >>
      disch_then (qspecl_then [`initial_compile_state "__entry"`,`()`,`mid`] mp_tac) >>
      simp[shape_fresh_names_def, shape_state_initial_compile_state,
        compile_generate_runtime_linear_split, compile_internal_fn_bodies_def, comp_bind_def,
        comp_ignore_bind_def, comp_return_def, Abbr `mid`, Abbr `lsels`, pairTheory.UNCURRY]) >>
  asm_rewrite_tac[] >> simp_tac bool_ss [MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  qpat_assum `EVERY (\p. isPREFIX "fn_" (FST p)) exts`
    (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then (qspec_then `y` mp_tac) >> simp[]
QED

Triviality linked_group_common_fields:
  package_external_group_unit mods target tr keys decl =
    ExternalDefaults c entries specs off ==>
  c.ec_env.ce_struct_fields = make_struct_fields_map_mods mods
Proof
  PairCases_on `decl` >> Cases_on `NULL decl6` >> Cases_on `decl7 = NoneT` >>
  simp[package_external_group_unit_def, package_external_fn_unit_def,
    set_external_package_target_def, update_cenv_nonreentrant_def,
    update_cenv_ret_abi_def, build_compile_env_unit_def, pairTheory.ELIM_UNCURRY] >>
  strip_tac >> gvs[]
QED

Theorem linked_runtime_grouped_package_cut_scoped:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  check_contract F layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (fs,internal_src,fallback,ctor,imports) /\
  groups = MAP (package_external_group_unit mods target tr keys) fs /\
  fb = set_fallback_package_target target (package_fallback_fn_unit mods tr keys fallback) /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  run_grouped_lowering groups ints fb policy "__entry" = SOME unit /\
  compile_generate_grouped_runtime groups ints fb (initial_compile_state "__entry") = ((),fin) ==>
  ?mid r allowed pending.
    peak_region_with_scoped_extend_runs mods window allowed pending
      (initial_compile_state "__entry") mid /\
    shape_state mid /\ compile_internal_fn_bodies ints mid = (r,fin) /\
    (!k. k IN allowed ==> isPREFIX "fn_" k) /\
    (!k. k IN pending ==> isPREFIX "fn_" k)
Proof
  strip_tac >>
  `EVERY group_entry_labels_ok groups` by
    simp[EVERY_MAP, package_external_group_unit_labels] >>
  `EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints)` by
    fs[internal_label_ok_def] >>
  `?rows. LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = (FST pkg,[]) /\ k = FST pkg
    | ExternalDefaults c entries specs off =>
        row = (c.ec_common_label,MAP (\(_,k,_,_). k) entries)) groups rows /\
    EVERY (isPREFIX "fn_") (FLAT (MAP SND rows) ++ MAP FST rows)` by
    (qpat_assum `groups = _` SUBST1_TAC >>
     MATCH_ACCEPT_TAC runtime_group_unit_package_rows) >>
  drule_all runtime_group_phase_rows >> strip_tac >>
  drule_all runtime_group_rows_distinct >> strip_tac >>
  `EVERY (external_group_shape_mode_ok F) groups` by
    (qpat_assum `groups = _` SUBST1_TAC >>
     simp_tac bool_ss [EVERY_MAP] >> simp_tac bool_ss [EVERY_MEM, combinTheory.o_THM] >>
     rpt strip_tac >>
     irule package_external_group_unit_shape_from_package >>
     simp[package_external_fn_unit_shape_dynamic]) >>
  `fallback_shape_mode_ok F fb` by simp[package_fallback_fn_unit_shape_dynamic] >>
  drule_all_then assume_tac linked_runtime_group_regions_scoped >>
  drule_all_then assume_tac linked_runtime_fallback_body_regions_scoped >>
  mp_tac (BETA_RULE (Q.INST [`w` |-> `window`, `rows` |-> `phases`,
    `labels` |-> `FLAT (MAP FST phases) ++ FLAT (MAP SND phases)`]
    runtime_grouped_package_cut_scoped)) >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >-
      (rpt gen_tac >> MATCH_ACCEPT_TAC (BETA_RULE runtime_grouped_entry_scoped_tail)) >-
     (qpat_assum `groups = _` SUBST1_TAC >>
     simp_tac bool_ss [EVERY_MAP] >> simp_tac bool_ss [EVERY_MEM, combinTheory.o_THM] >>
     qx_gen_tac `decl` >> strip_tac >>
     Cases_on `package_external_group_unit mods target tr keys decl` >>
     simp_tac bool_ss [TypeBase.case_def_of ``:external_group``] >-
       (rename1 `package_external_group_unit _ _ _ _ _ = ExternalSingle sel pkg` >>
        `pkg = set_external_package_target target (package_external_fn_unit mods tr keys decl)` by
          (PairCases_on `decl` >>
           qpat_x_assum `package_external_group_unit _ _ _ _ _ = _` mp_tac >>
           Cases_on `NULL decl6` >> simp[package_external_group_unit_def] >>
           pairarg_tac >> simp[]) >>
        mp_tac (Q.INST [`fs` |-> `[decl]`, `exts` |-> `[pkg]`]
          (INST_TYPE [alpha |-> ``:expr``] linked_runtime_external_body_regions_scoped)) >>
        impl_tac >- simp[package_external_fn_unit_shape_dynamic] >>
        PairCases_on `pkg` >>
        simp_tac bool_ss [TypeBase.case_def_of ``:external_job``,
          EVERY_DEF, pairTheory.UNCURRY, pairTheory.FST] >>
        CONV_TAC (REDEPTH_CONV BETA_CONV) >>
        simp_tac bool_ss [TypeBase.case_def_of ``:α # β``, pairTheory.FST,
          pairTheory.SND, EVERY_MEM, NOT_IN_EMPTY] >>
        CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) >> simp_tac (srw_ss()) [] >>
        strip_tac >> gen_tac >> strip_tac >>
        qpat_x_assum `!st. compile_state_ok st /\ shape_state st ==> _`
          (qspec_then `st` mp_tac) >> asm_rewrite_tac[] >>
        disch_then (ACCEPT_TAC o CONJUNCT2 o CONJUNCT1)) >>
     rename1 `package_external_group_unit _ _ _ _ _ = ExternalDefaults c entries specs off` >>
     simp_tac bool_ss [TypeBase.case_def_of ``:external_job``] >>
     `MEM (ExternalDefaults c entries specs off) groups` by
       (simp[MEM_MAP] >> qexists_tac `decl` >> simp[]) >>
     `external_common_shape_mode_ok F c` by
       (qpat_assum `EVERY (external_group_shape_mode_ok F) groups`
          (mp_tac o Q.SPEC `ExternalDefaults c entries specs off` o REWRITE_RULE [EVERY_MEM]) >>
        simp[external_group_shape_mode_ok_def]) >>
     `c.ec_env.ce_struct_fields = make_struct_fields_map_mods mods` by
       drule_then ACCEPT_TAC linked_group_common_fields >>
     qpat_assum `EVERY (\g. case g of ExternalSingle _ _ => _ | ExternalDefaults _ _ _ _ => _) groups`
       (mp_tac o Q.SPEC `ExternalDefaults c entries specs off` o REWRITE_RULE [EVERY_MEM]) >>
     asm_simp_tac bool_ss [TypeBase.case_def_of ``:external_group``] >> strip_tac >>
     conj_tac >-
       (rpt gen_tac >> strip_tac >>
        mp_tac (BETA_RULE (Q.INST [`common` |-> `c`, `st` |-> `st`, `vars` |-> `vars`]
          runtime_common_body_region_scoped)) >>
        RULE_ASSUM_TAC BETA_RULE >> impl_tac >-
          (asm_simp_tac bool_ss [] >> rpt gen_tac >> strip_tac >>
           qpat_x_assum `!env ty st. env.ce_func_defaults = c.ec_env.ce_func_defaults /\ _ ==> _`
             (qspecl_then [`env`,`ty`,`st'`] mp_tac) >>
           asm_simp_tac bool_ss [] >> CONV_TAC (REDEPTH_CONV BETA_CONV) >>
           simp_tac (srw_ss()) [EVERY_MEM] >>
           disch_then (ACCEPT_TAC o CONJUNCT2 o CONJUNCT1)) >>
        CONV_TAC (REDEPTH_CONV BETA_CONV) >> simp_tac (srw_ss()) [EVERY_MEM] >>
        disch_then (ACCEPT_TAC o CONJUNCT2 o CONJUNCT1)) >>
     mp_tac (Q.INST [`fs` |-> `[decl]`, `window` |-> `window`]
       linked_runtime_group_regions_with_runs) >>
     asm_simp_tac (srw_ss()) [] >> rpt strip_tac >>
     first_x_assum drule >> asm_simp_tac bool_ss []) >>
     Cases_on `fb` >> fs[] >> PairCases_on `x` >> fs[]) >>
  strip_tac >>
  qexistsl_tac [`last`,`r`,
    `set (FLAT (MAP FST phases) ++ FLAT (MAP SND phases))`,
    `set (FLAT (MAP FST phases) ++ FLAT (MAP SND phases))`] >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  RULE_ASSUM_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qpat_assum `EVERY (isPREFIX "fn_") (FLAT (MAP FST phases) ++ FLAT (MAP SND phases))`
    (ACCEPT_TAC o REWRITE_RULE [EVERY_MEM])
QED

Theorem linked_deploy_constructor_package_cut_scoped:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  check_contract T layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (fs,internal_src,fallback,SOME cf,imports) /\
  set_constructor_package_target target (package_constructor_unit mods tr keys cf) =
    (ce,args,pay,nr,key,tr,fbody,ret) /\
  compile_generate_deploy T runtime_size cap args data_size ints ce fbody pay nr key tr
    (initial_compile_state "__deploy") = ((),fin) ==>
  ?mid r.
    peak_region_with_scoped_extend_runs mods window {} {}
      (initial_compile_state "__deploy") mid /\
    mid = SND (compile_generate_deploy T runtime_size cap args data_size [] ce fbody pay nr key tr
      (initial_compile_state "__deploy")) /\
    shape_state mid /\ compile_internal_fn_bodies ints mid = (r,fin)
Proof
  strip_tac >>
  `!env st. env.ce_func_defaults = ce.ce_func_defaults /\ env.ce_return_pc = NONE /\
    env.ce_struct_fields = make_struct_fields_map_mods mods /\
    compile_state_ok st /\ shape_state st /\ cenv_shape_mode_ok (K T) F st env ==>
    peak_region_with_scoped_extend_runs mods window (peak_stmt_targets env NoLoop) {} st
      (SND (compile_stmts env NoLoop NoneT fbody st)) /\
    shape_state (SND (compile_stmts env NoLoop NoneT fbody st))` by
    (mp_tac peak_compile_stmt_scoped_with_runs >> asm_rewrite_tac[] >>
     disch_then (mp_tac o CONJUNCT2) >>
     disch_then (fn th => rpt strip_tac >>
       mp_tac (Q.SPECL [`env`,`NoLoop`,`NoneT`,`fbody`,`st`] th) >>
       asm_simp_tac bool_ss [loop_ctx_shape_ok_def])) >>
  `cenv_static_mode_ok F ce /\ ce.ce_return_pc = NONE /\
   ce.ce_struct_fields = make_struct_fields_map_mods mods` by
    (PairCases_on `cf` >>
     `cenv_static_mode_ok F
        (build_compile_env_unit mods NONE Deploy cf0 cf3 cf4 cf6 cf7 tr) /\
      (build_compile_env_unit mods NONE Deploy cf0 cf3 cf4 cf6 cf7 tr).ce_return_pc = NONE` by
       simp[Q.INST [`static` |-> `F`, `vis` |-> `Deploy`] build_compile_env_unit_static_mode,
         EVERY_MEM, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
     gvs[package_constructor_unit_def, set_constructor_package_target_def,
       cenv_static_mode_ok_def, update_cenv_nonreentrant_def] >>
     fs[build_compile_env_unit_def] >> rpt (pairarg_tac >> fs[]) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `init = initial_compile_state "__deploy"` >>
  qabbrev_tac `mid = SND (compile_generate_deploy T runtime_size cap args data_size []
    ce fbody pay nr key tr init)` >>
  `compile_state_ok init` by
    (simp[Abbr `init`, compile_state_ok_def, initial_compile_state_def, bound_labels_def, DISJOINT_ALT] >>
     strip_tac >> drule runtime_future_label_prefix >> simp[]) >>
  `shape_state init` by simp[Abbr `init`, shape_state_initial_compile_state] >>
  `peak_region_with_scoped_extend_runs mods window {} {} init mid` by
    (mp_tac (Q.INST [`s` |-> `init`] (BETA_RULE deploy_constructor_entry_region_scoped)) >>
     RULE_ASSUM_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
     impl_tac >- (BETA_TAC >> asm_rewrite_tac[]) >>
     simp_tac bool_ss [Abbr `mid`]) >>
  `compile_internal_fn_bodies ints mid = ((),fin)` by
    (qpat_assum `compile_generate_deploy T _ _ _ _ ints _ _ _ _ _ _ init = _`
       (mp_tac o ONCE_REWRITE_RULE [compile_deploy_internal_suffix]) >>
     qpat_assum `Abbrev (mid = _)` (fn ab =>
       REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] ab)])) >>
  `compile_generate_deploy T runtime_size cap args data_size [] ce fbody pay nr key tr init = ((),mid)` by
    (simp_tac bool_ss [Abbr `mid`] >>
     CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [compile_deploy_internal_suffix])) >>
     simp[compile_internal_fn_bodies_def, comp_return_def]) >>
  `shape_state mid` by
    (mp_tac (Q.SPECL [`T`,`runtime_size`,`cap`,`args`,`data_size`,`[]`,
        `ce`,`fbody`,`pay`,`nr`,`key`,`tr`,`mid`]
        (Q.INST [`static` |-> `F`] compile_generate_deploy_shape_mode)) >>
     qpat_assum `Abbrev (init = _)` (fn ab =>
       REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] ab)]) >>
     asm_simp_tac bool_ss [expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape,
       EVERY_DEF, internal_fn_descriptors_def]) >>
  qexistsl_tac [`mid`,`()`] >> asm_rewrite_tac[] >> simp[Abbr `mid`]
QED

val scoped_extend_run_with_target_guard = ``
  \mods first last ai ri.
    ?ce dst loc elem cap src_ty src_vv es es'.
      cs_extends first es /\ cs_extends es es' /\ cs_extends es' last /\
      first.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= last.cs_next_var /\
      compile_state_ok es /\ shape_state es /\ cenv_shape_mode_ok (K T) F es ce /\
      plain_operand (not_fresh_at es) es dst /\
      value_shape_ok (not_fresh_at es) es src_vv /\
      ce.ce_struct_fields = make_struct_fields_map_mods mods /\
      EVERY (\inst. EVERY (\lbl. lbl NOTIN compiler_labels_future es.cs_next_label)
        (extend_window_targets inst)) (state_insts es) /\
      compile_extend_array ce dst loc elem cap src_ty src_vv es = ((),es') /\
      MEM ai (added_insts es es') /\ MEM ri (added_insts es es') /\
      EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
        (added_insts es' last)
``;

val scoped_region_with_target_guard = ``
  \mods window allowed binds st st'.
    peak_target_region_step window allowed binds st st' /\
    ((EVERY (\inst. EVERY (\lbl. lbl NOTIN compiler_labels_future st.cs_next_label)
        (extend_window_targets inst)) (state_insts st) /\
      (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future st.cs_next_label)) ==>
     !bk r. peak_new_position st st' bk r /\
       (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
       ?b0 a mids. peak_restore_region st st' b0 a mids bk r /\
         peak_new_position st st' b0 a /\
         ^scoped_extend_run_with_target_guard mods st st'
           (EL a b0.bb_instructions) (EL r bk.bb_instructions))
``;

val scoped_extend_region_guarded_text = ``
  !a b ce dst vv mods loc elem cap sty w.
    compile_state_ok a /\ shape_state a /\ cenv_shape_mode_ok (K T) F a ce /\
    plain_operand (K T) a dst /\ value_shape_ok (K T) a vv /\
    ce.ce_struct_fields = compileUnit$make_struct_fields_map_mods mods /\
    a.cs_next_var <= b.cs_next_var /\
    compile_extend_array ce dst loc elem cap sty vv a = ((),b) ==>
    ^scoped_region_with_target_guard mods w {} {} a b
``;

val scoped_package_with_body_stream_text = ``
  !lbl mods w a p mid ints r fin ctx data.
    (lbl = "__entry" \/ lbl = "__deploy") /\
    ^scoped_region_with_target_guard mods w a p (initial_compile_state lbl) mid /\
    (!k. k IN a ==> isPREFIX "fn_" k) /\
    (!k. k IN p ==> isPREFIX "fn_" k) /\
    compile_internal_fn_bodies ints mid = (r,fin) /\ shape_state mid /\
    EVERY (internal_fn_shape_mode_ok F) ints /\
    EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
    EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
      !st. compile_state_ok st /\ shape_state st /\ internal_label_ok st.cs_current_bb ==>
        ^scoped_region_with_target_guard mods w {} {} st
          (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt st))) ints /\
    extract_context_with_internals lbl ints fin = SOME (ctx,data) /\
    ALL_DISTINCT (ctx_fn_names ctx) /\
    EVERY (\fn. ALL_DISTINCT (fn_labels fn)) ctx.ctx_functions ==>
    !fn. MEM fn ctx.ctx_functions ==> function_dalloca_windows w fn /\
      !bk j. MEM bk fn.fn_blocks /\ j < LENGTH bk.bb_instructions /\
        (EL j bk.bb_instructions).inst_opcode = SETFMP ==>
        ?b0 i mids start finish. extend_restore_ok fn.fn_blocks b0 i mids bk j /\
          ^scoped_extend_run_with_target_guard mods start finish
            (EL i b0.bb_instructions) (EL j bk.bb_instructions) /\
          (ALL_DISTINCT (fn_labels fn) ==> fn_has_code start finish fn) /\
          (!inst. MEM inst (fn_insts fn) ==> MEM inst (state_insts finish))
``;

fun print_statement_inventory (name, tm) =
  let
    fun print_free v = print ("  " ^ term_to_string v ^ " : " ^
      type_to_string (type_of v) ^ "\n")
    fun print_const c =
      let val {Thy, Name, Ty} = dest_thy_const c
      in print ("  " ^ Thy ^ "$" ^ Name ^ " : " ^ type_to_string Ty ^ "\n") end
  in
    print ("RESTORE TEXT " ^ name ^ "\nFree variables\n");
    List.app print_free (free_vars tm);
    print "Resolved constants\n";
    List.app print_const (Lib.op_mk_set aconv (find_terms is_const tm));
    print ("END RESTORE TEXT " ^ name ^ "\n")
  end;

val _ = List.app print_statement_inventory [
  ("peak_compile_stmt_scoped_with_runs", concl peak_compile_stmt_scoped_with_runs),
  ("runtime_common_body_region_scoped", concl runtime_common_body_region_scoped),
  ("linked_runtime_group_regions_scoped", concl linked_runtime_group_regions_scoped),
  ("linked_internal_package_regions_scoped", concl linked_internal_package_regions_scoped),
  ("deploy_constructor_entry_region_scoped", concl deploy_constructor_entry_region_scoped),
  ("linked_runtime_ordinary_package_cut_scoped", concl linked_runtime_ordinary_package_cut_scoped),
  ("linked_runtime_grouped_package_cut_scoped", concl linked_runtime_grouped_package_cut_scoped),
  ("linked_deploy_constructor_package_cut_scoped", concl linked_deploy_constructor_package_cut_scoped),
  ("package_fallback_fn_unit_shape_dynamic", concl package_fallback_fn_unit_shape_dynamic),
  ("run_deploy_lowering_without_constructor_scoped", concl run_deploy_lowering_without_constructor_scoped)];

val _ = List.app (fn (name, tm) =>
  if null (free_vars tm) then print_statement_inventory (name, tm)
  else raise Fail ("Free variables in " ^ name)) [
  ("scoped_extend_run_with_target_guard", scoped_extend_run_with_target_guard),
  ("scoped_region_with_target_guard", scoped_region_with_target_guard),
  ("scoped_extend_region_guarded_text", scoped_extend_region_guarded_text),
  ("scoped_package_with_body_stream_text", scoped_package_with_body_stream_text)];

(* Anchor alternatives for statement review. *)

val interior_peak_scoped_extend_run = ``
\mods first last ai inside ri.
    ?ce dst loc elem cap src_ty src_vv es es'.
      cs_extends first es /\ cs_extends es es' /\ cs_extends es' last /\
      first.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= last.cs_next_var /\
      compile_state_ok es /\ shape_state es /\ cenv_shape_mode_ok (K T) F es ce /\
      plain_operand (not_fresh_at es) es dst /\
      value_shape_ok (not_fresh_at es) es src_vv /\
      ce.ce_struct_fields = make_struct_fields_map_mods mods /\
      compile_extend_array ce dst loc elem cap src_ty src_vv es = ((),es') /\
      MEM ai (added_insts es es') /\ MEM ri (added_insts es es') /\
      (?prefix. added_insts es es' = prefix ++ [ai] ++ inside ++ [ri]) /\
      EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
        (added_insts es' last)
``;

val interior_peak_region_with_scoped_extend_runs = ``
  \mods window allowed binds st st'.
    peak_target_region_step window allowed binds st st' /\
    ((EVERY (\inst. EVERY (\lbl. lbl NOTIN compiler_labels_future st.cs_next_label)
        (extend_window_targets inst)) (state_insts st) /\
      (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future st.cs_next_label)) ==>
     !bk r. peak_new_position st st' bk r /\
       (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
       ?b0 a mids. peak_restore_region st st' b0 a mids bk r /\
         peak_new_position st st' b0 a /\
         ^interior_peak_scoped_extend_run mods st st'
           (EL a b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 a mids bk r)
          (EL r bk.bb_instructions))
``;

val interior_peak_compile_extend_array_region_scoped = ``
  !a b ce dst vv mods loc elem cap sty w.
    compile_state_ok a /\ shape_state a /\ cenv_shape_mode_ok (K T) F a ce /\
    plain_operand (K T) a dst /\ value_shape_ok (K T) a vv /\
    ce.ce_struct_fields = compileUnit$make_struct_fields_map_mods mods /\
    a.cs_next_var <= b.cs_next_var /\
    compile_extend_array ce dst loc elem cap sty vv a = ((),b) ==>
    ^interior_peak_region_with_scoped_extend_runs mods w {} {} a b
``;

val interior_runtime_finish_region_package_with_scoped_code = ``
  !lbl mods w a p mid ints r fin ctx data.
    (lbl = "__entry" \/ lbl = "__deploy") /\
    ^interior_peak_region_with_scoped_extend_runs mods w a p (initial_compile_state lbl) mid /\
    (!k. k IN a ==> isPREFIX "fn_" k) /\
    (!k. k IN p ==> isPREFIX "fn_" k) /\
    compile_internal_fn_bodies ints mid = (r,fin) /\ shape_state mid /\
    EVERY (internal_fn_shape_mode_ok F) ints /\
    EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
    EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
      !st. compile_state_ok st /\ shape_state st /\ internal_label_ok st.cs_current_bb ==>
        ^interior_peak_region_with_scoped_extend_runs mods w {} {} st
          (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt st))) ints /\
    extract_context_with_internals lbl ints fin = SOME (ctx,data) /\
    ALL_DISTINCT (ctx_fn_names ctx) /\
    EVERY (\fn. ALL_DISTINCT (fn_labels fn)) ctx.ctx_functions ==>
    !fn. MEM fn ctx.ctx_functions ==> function_dalloca_windows w fn /\
      !bk j. MEM bk fn.fn_blocks /\ j < LENGTH bk.bb_instructions /\
        (EL j bk.bb_instructions).inst_opcode = SETFMP ==>
        ?b0 i mids start finish. extend_restore_ok fn.fn_blocks b0 i mids bk j /\
          ^interior_peak_scoped_extend_run mods start finish
            (EL i b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 i mids bk j)
          (EL j bk.bb_instructions) /\
          (ALL_DISTINCT (fn_labels fn) ==> fn_has_code start finish fn) /\
          (!inst. MEM inst (fn_insts fn) ==> MEM inst (state_insts finish))
``;

val interior_run_deploy_lowering_without_constructor_scoped = ``
  !rpolicy bc ilen args data_size ints ce ss pay nr key tr lbl dunit fn window mods.
  run_deploy_lowering F rpolicy bc ilen args data_size ints ce ss pay nr key tr lbl =
    SOME dunit /\ MEM fn dunit.cu_context.ctx_functions ==>
  function_dalloca_windows window fn /\
  !bk r. MEM bk fn.fn_blocks /\ r < LENGTH bk.bb_instructions /\
    (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
    ?b0 i mids start finish. extend_restore_ok fn.fn_blocks b0 i mids bk r /\
      ^interior_peak_scoped_extend_run mods start finish (EL i b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 i mids bk r)
          (EL r bk.bb_instructions) /\
      (ALL_DISTINCT (fn_labels fn) ==> fn_has_code start finish fn) /\
      (!inst. MEM inst (fn_insts fn) ==> MEM inst (state_insts finish))
``;

val interior_scoped_restore_at = ``
  \mods fn. !closing r. MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
    ?opening a mids start finish. extend_restore_ok fn.fn_blocks opening a mids closing r /\
      ^interior_peak_scoped_extend_run mods start finish
        (EL a opening.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior opening a mids closing r)
          (EL r closing.bb_instructions) /\
      fn_has_code start finish fn /\
      (!inst. MEM inst (fn_insts fn) ==> MEM inst (state_insts finish))
``;

val interior_peak_extend_ordered_window = ``
  !st ce dst loc elem cap sty vv st'.
  compile_state_ok st /\
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future st.cs_next_label)
    (extend_window_targets i)) (state_insts st) ==>
  ?b0 a mids bk r prefix.
    peak_restore_region st st' b0 a mids bk r /\
    added_insts st st' = prefix ++ [EL a b0.bb_instructions] ++
      inl_restore_interior b0 a mids bk r ++ [EL r bk.bb_instructions] /\
    peak_new_position st st' b0 a /\
    (!bb j. peak_new_position st st' bb j /\
      (EL j bb.bb_instructions).inst_opcode = SETFMP ==> bb = bk /\ j = r)
``;

val interior_runtime_internal_region_segments_with_code_ready = ``
  !entry_ok body_ok window slice_witness.
  !ints mid r fin.
    compile_internal_fn_bodies ints mid = (r,fin) /\
    compile_state_ok mid /\ entry_ok mid /\
    EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future mid.cs_next_label)
            (extend_window_targets i)) (state_insts mid) /\
    ALL_DISTINCT (MAP FST (internal_fn_descriptors ints)) /\
    EVERY (\d. label_external mid (FST d)) (internal_fn_descriptors ints) /\
    EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
      (!s. entry_ok s ==> body_ok (SND (new_block lbl s))) /\
      (!s t r. body_ok s /\
         compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s = (r,t) ==>
         entry_ok t) /\
      (!s. compile_state_ok s /\ body_ok s ==>
          peak_target_region_step window {} {} s
            (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s))) /\
      !s t r bk j. compile_state_ok s /\ body_ok s /\
        EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future s.cs_next_label)
          (extend_window_targets i)) (state_insts s) /\
        compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s = (r,t) /\
        peak_new_position s t bk j /\ (EL j bk.bb_instructions).inst_opcode = SETFMP ==>
        ?b0 i mids. peak_restore_region s t b0 i mids bk j /\
          peak_new_position s t b0 i /\
          slice_witness s t (EL i b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 i mids bk j)
          (EL j bk.bb_instructions)) ints ==>
    ?segs. all_blocks fin = all_blocks mid ++ FLAT segs /\
           LIST_REL (\d seg. seg <> [] /\ (HD seg).bb_label = FST d /\
                         EVERY (\bb. isPREFIX "@" bb.bb_label) (TL seg))
             (internal_fn_descriptors ints) segs /\
           EVERY (\seg. !fn. fn.fn_blocks = seg ==> function_dalloca_windows window fn /\
          !bk r. MEM bk fn.fn_blocks /\ r < LENGTH bk.bb_instructions /\
            (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
            ?b0 i mids start finish.
              extend_restore_ok fn.fn_blocks b0 i mids bk r /\
              slice_witness start finish (EL i b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 i mids bk r)
          (EL r bk.bb_instructions) /\
              (ALL_DISTINCT (fn_labels fn) ==> fn_has_code start finish fn) /\
              (!inst. MEM inst (fn_insts fn) ==> MEM inst (state_insts finish))) segs
``;

val interior_runtime_order_region_with_code = ``
  !window func blocks slice_witness.
  function_dalloca_windows window (func with fn_blocks := blocks) /\
  (!bk r. MEM bk blocks /\ r < LENGTH bk.bb_instructions /\
     (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
     ?b0 i mids start finish. extend_restore_ok blocks b0 i mids bk r /\
       slice_witness start finish (EL i b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 i mids bk r)
          (EL r bk.bb_instructions) /\
       (ALL_DISTINCT (fn_labels (func with fn_blocks := blocks)) ==>
        fn_has_code start finish (func with fn_blocks := blocks)) /\
       (!inst. MEM inst (fn_insts (func with fn_blocks := blocks)) ==>
         MEM inst (state_insts finish))) /\
  func.fn_blocks = order_abi_encode_blocks blocks ==>
  function_dalloca_windows window func /\
  !bk r. MEM bk func.fn_blocks /\ r < LENGTH bk.bb_instructions /\
    (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
    ?b0 i mids start finish. extend_restore_ok func.fn_blocks b0 i mids bk r /\
      slice_witness start finish (EL i b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 i mids bk r)
          (EL r bk.bb_instructions) /\
      (ALL_DISTINCT (fn_labels func) ==> fn_has_code start finish func) /\
      (!inst. MEM inst (fn_insts func) ==> MEM inst (state_insts finish))
``;

val interior_runtime_finish_region_package_with_code_ready = ``
  !lbl w a p mid ints r fin entry_ok body_ok slice_witness ctx data.
  (lbl = "__entry" \/ lbl = "__deploy") /\
  peak_target_region_step w a p (initial_compile_state lbl) mid /\
  (!bk r. peak_new_position (initial_compile_state lbl) mid bk r /\
    (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
    ?b0 i mids. peak_restore_region (initial_compile_state lbl) mid b0 i mids bk r /\
      peak_new_position (initial_compile_state lbl) mid b0 i /\
      slice_witness (initial_compile_state lbl) mid
        (EL i b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 i mids bk r)
          (EL r bk.bb_instructions)) /\
  (!k. k IN a ==> isPREFIX "fn_" k) /\
  (!k. k IN p ==> isPREFIX "fn_" k) /\
  compile_internal_fn_bodies ints mid = (r,fin) /\ entry_ok mid /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
    EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
    (!s. entry_ok s ==> body_ok (SND (new_block lbl s))) /\
    (!s t r. body_ok s /\
       compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s = (r,t) ==>
       entry_ok t) /\
    (!s. compile_state_ok s /\ body_ok s ==>
        peak_target_region_step w {} {} s
          (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s))) /\
    !s t r bk j. compile_state_ok s /\ body_ok s /\
      EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future s.cs_next_label)
        (extend_window_targets i)) (state_insts s) /\
      compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s = (r,t) /\
      peak_new_position s t bk j /\ (EL j bk.bb_instructions).inst_opcode = SETFMP ==>
      ?b0 i mids. peak_restore_region s t b0 i mids bk j /\
        peak_new_position s t b0 i /\
        slice_witness s t (EL i b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 i mids bk j)
          (EL j bk.bb_instructions)) ints /\
  extract_context_with_internals lbl ints fin = SOME (ctx,data) /\
  ALL_DISTINCT (ctx_fn_names ctx) /\
  EVERY (\fn. ALL_DISTINCT (fn_labels fn)) ctx.ctx_functions ==>
  !fn. MEM fn ctx.ctx_functions ==> function_dalloca_windows w fn /\
    !bk r. MEM bk fn.fn_blocks /\ r < LENGTH bk.bb_instructions /\
      (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
      ?b0 i mids start finish. extend_restore_ok fn.fn_blocks b0 i mids bk r /\
        slice_witness start finish (EL i b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 i mids bk r)
          (EL r bk.bb_instructions) /\
        (ALL_DISTINCT (fn_labels fn) ==> fn_has_code start finish fn) /\
        (!inst. MEM inst (fn_insts fn) ==> MEM inst (state_insts finish))
``;

val interior_target_restore_witnesses = ``
  \witness allowed st st'.
    (EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future st.cs_next_label)
       (extend_window_targets i)) (state_insts st) /\
     (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future st.cs_next_label)) ==>
    !bk r. peak_new_position st st' bk r /\
      (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
      ?b0 a mids. peak_restore_region st st' b0 a mids bk r /\
        peak_new_position st st' b0 a /\
        witness (EL a b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 a mids bk r)
          (EL r bk.bb_instructions)
``;

val interior_peak_target_region_step_compose_with_restore = ``
  !window allowed binds a b c witness.
  peak_target_region_step window allowed binds a b /\
  peak_target_region_step window allowed binds b c /\
  ^interior_target_restore_witnesses (witness a b) allowed a b /\
  ^interior_target_restore_witnesses (witness b c) allowed b c /\
  (!ai inside ri. witness a b ai inside ri \/ witness b c ai inside ri ==> witness a c ai inside ri) ==>
  peak_target_region_step window allowed binds a c /\
  ^interior_target_restore_witnesses (witness a c) allowed a c
``;

val interior_peak_target_region_step_fresh_label_scope_with_restore = ``
  !st suffix lbl mid window allowed binds fin witness.
  compile_state_ok st /\ fresh_label suffix st = (lbl,mid) /\
  peak_target_region_step window (lbl INSERT allowed) (lbl INSERT binds) mid fin /\
  ^interior_target_restore_witnesses (witness mid fin) (lbl INSERT allowed) mid fin /\
  (!ai inside ri. witness mid fin ai inside ri ==> witness st fin ai inside ri) ==>
  peak_target_region_step window allowed binds st fin /\
  ^interior_target_restore_witnesses (witness st fin) allowed st fin
``;

val interior_peak_target_region_step_no_restore_with_witness = ``
  !window allowed binds st st' witness.
  peak_target_region_step window allowed binds st st' /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts st st') ==>
  ^interior_target_restore_witnesses witness allowed st st'
``;

val interior_runtime_region_step_slice_windows_with_restore = ``
  !a b window allowed binds witness seg.
  compile_state_ok a /\ a.cs_current_insts = [] /\
  peak_target_region_step window allowed binds a b /\
  (!bk r. peak_new_position a b bk r /\
    (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
    ?b0 i mids. peak_restore_region a b b0 i mids bk r /\
      peak_new_position a b b0 i /\
      witness (EL i b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 i mids bk r)
          (EL r bk.bb_instructions)) /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future a.cs_next_label)
          (extend_window_targets i)) (state_insts a) /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) /\
  all_blocks b = REVERSE a.cs_blocks ++ seg /\ seg <> [] /\
  (HD seg).bb_label = a.cs_current_bb ==>
  !fn. fn.fn_blocks = seg ==>
    function_dalloca_windows window fn /\
    !bk r. MEM bk fn.fn_blocks /\ r < LENGTH bk.bb_instructions /\
      (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
      ?b0 i mids. extend_restore_ok fn.fn_blocks b0 i mids bk r /\
        witness (EL i b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 i mids bk r)
          (EL r bk.bb_instructions)
``;

val interior_runtime_internal_region_segment_with_restore = ``
  !mid lbl old start fin window witness.
  compile_state_ok mid /\ label_external mid lbl /\
  EVERY (\i. EVERY (\k. k NOTIN compiler_labels_future mid.cs_next_label)
          (extend_window_targets i)) (state_insts mid) /\
  new_block lbl mid = (old,start) /\
  peak_target_region_step window {} {} start fin /\
  (EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future start.cs_next_label)
    (extend_window_targets i)) (state_insts start) ==>
   !bk r. peak_new_position start fin bk r /\
    (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
    ?b0 i mids. peak_restore_region start fin b0 i mids bk r /\
      peak_new_position start fin b0 i /\
      witness (EL i b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 i mids bk r)
          (EL r bk.bb_instructions)) ==>
  compile_state_ok fin /\
  EVERY (\i. EVERY (\k. k NOTIN compiler_labels_future fin.cs_next_label)
          (extend_window_targets i)) (state_insts fin) /\
  (!k. label_external mid k /\ k <> lbl ==> label_external fin k) /\
  ?seg. all_blocks fin = all_blocks mid ++ seg /\
        seg <> [] /\ (HD seg).bb_label = lbl /\
        EVERY (\bb. isPREFIX "@" bb.bb_label) (TL seg) /\
        !fn. fn.fn_blocks = seg ==> function_dalloca_windows window fn /\
          !bk r. MEM bk fn.fn_blocks /\ r < LENGTH bk.bb_instructions /\
            (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
            ?b0 i mids. extend_restore_ok fn.fn_blocks b0 i mids bk r /\
              witness (EL i b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 i mids bk r)
          (EL r bk.bb_instructions)
``;

val interior_function_dalloca_windows_order_abi_encode_blocks_with_restore = ``
  !window func blocks witness.
  function_dalloca_windows window (func with fn_blocks := blocks) /\
  (!bk r. MEM bk blocks /\ r < LENGTH bk.bb_instructions /\
     (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
     ?b0 i mids. extend_restore_ok blocks b0 i mids bk r /\
       witness (EL i b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 i mids bk r)
          (EL r bk.bb_instructions)) /\
  func.fn_blocks = order_abi_encode_blocks blocks ==>
  function_dalloca_windows window func /\
  !bk r. MEM bk func.fn_blocks /\ r < LENGTH bk.bb_instructions /\
    (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
    ?b0 i mids. extend_restore_ok func.fn_blocks b0 i mids bk r /\
      witness (EL i b0.bb_instructions)
          (extendRestoreGeometry$inl_restore_interior b0 i mids bk r)
          (EL r bk.bb_instructions)
``;

val interior_peak_target_restore_transport_interior = ``
  !a b b0 i mids bk j allowed c.
  peak_restore_region a b b0 i mids bk j /\ compile_state_ok b /\
  peak_target_emit_step allowed b c /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) ==>
  ?b0' bk' p q.
    peak_restore_region a c b0' i mids bk' j /\
    MEM b0' (all_blocks c) /\ MEM bk' (all_blocks c) /\
    b0'.bb_label = b0.bb_label /\ bk'.bb_label = bk.bb_label /\
    b0'.bb_instructions = b0.bb_instructions ++ p /\
    bk'.bb_instructions = bk.bb_instructions ++ q /\
    extendRestoreGeometry$inl_restore_interior b0' i mids bk' j =
    extendRestoreGeometry$inl_restore_interior b0 i mids bk j
``;

val interior_peak_target_region_step_compose_scoped_extend_runs = ``
  !mods w t p a b c.
  ^interior_peak_region_with_scoped_extend_runs mods w t p a b /\
  ^interior_peak_region_with_scoped_extend_runs mods w t p b c /\
  a.cs_next_var <= b.cs_next_var /\ b.cs_next_var <= c.cs_next_var /\
  (!es es'. a.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= b.cs_next_var ==>
    EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
      (added_insts b c)) ==>
  ^interior_peak_region_with_scoped_extend_runs mods w t p a c
``;

val interior_peak_target_scoped_runs_after_plain_prefix = ``
  !mods w t p a b c more binds.
  peak_target_region_step w t p a c /\
  peak_target_emit_step t a b /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b) /\
  a.cs_next_var <= b.cs_next_var /\
  ^interior_peak_region_with_scoped_extend_runs mods w more binds b c /\
  (!lbl. lbl IN more /\ lbl NOTIN t ==>
      lbl NOTIN compiler_labels_future b.cs_next_label) ==>
  ^interior_peak_region_with_scoped_extend_runs mods w t p a c
``;

val interior_unscoped_extend_run_adapter = ``
  \first last ai (inside:instruction list) ri.
    ?ce dst loc elem cap src_ty src_vv st st'.
      cs_extends first st /\ cs_extends st st' /\ cs_extends st' last /\
      compile_state_ok st /\
      compile_extend_array ce dst loc elem cap src_ty src_vv st = ((),st') /\
      MEM ai (added_insts st st') /\ MEM ri (added_insts st st')
``;

val interior_peak_region_with_extend_runs = ``
\window allowed binds st st'.
    peak_target_region_step window allowed binds st st' /\
    ^interior_target_restore_witnesses (^interior_unscoped_extend_run_adapter st st') allowed st st'
``;

val interior_peak_target_region_step_compose_extend_runs = ``
  !window allowed binds a b c.
  peak_target_region_step window allowed binds a b /\
  peak_target_region_step window allowed binds b c /\
  ^interior_target_restore_witnesses (^interior_unscoped_extend_run_adapter a b) allowed a b /\
  ^interior_target_restore_witnesses (^interior_unscoped_extend_run_adapter b c) allowed b c ==>
  peak_target_region_step window allowed binds a c /\
  ^interior_target_restore_witnesses (^interior_unscoped_extend_run_adapter a c) allowed a c
``;

val interior_peak_compile_extend_array_step_with_run = ``
  !st st' cenv dst loc elem cap src_ty src_vv window.
  compile_state_ok st /\
  compile_extend_array cenv dst loc elem cap src_ty src_vv st = ((),st') ==>
  peak_target_region_step window {} {} st st' /\
  ^interior_target_restore_witnesses (^interior_unscoped_extend_run_adapter st st') {} st st'
``;

val interior_peak_target_region_fresh_label_extend_runs = ``
  !st suffix lbl mid window allowed binds fin.
  compile_state_ok st /\ fresh_label suffix st = (lbl,mid) /\
  ^interior_peak_region_with_extend_runs window (lbl INSERT allowed) (lbl INSERT binds) mid fin ==>
  ^interior_peak_region_with_extend_runs window allowed binds st fin
``;

val interior_peak_target_region_step_no_restore_runs = ``
  !window allowed binds st st'.
    peak_target_region_step window allowed binds st st' /\
    EVERY (\i. i.inst_opcode <> SETFMP) (added_insts st st') ==>
    ^interior_target_restore_witnesses (^interior_unscoped_extend_run_adapter st st') allowed st st'
``;

val interior_peak_scoped_extend_run_weaken_start = ``
  !a b c mods ai inside ri.
  cs_extends a b /\ a.cs_next_var <= b.cs_next_var /\
  ^interior_peak_scoped_extend_run mods b c ai inside ri ==> ^interior_peak_scoped_extend_run mods a c ai inside ri
``;

val interior_peak_scoped_extend_run_append = ``
  !a b c mods ai inside ri.
  cs_extends b c /\ b.cs_next_var <= c.cs_next_var /\
  (!es es'. a.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= b.cs_next_var ==>
    EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
      (added_insts b c)) /\
  ^interior_peak_scoped_extend_run mods a b ai inside ri ==> ^interior_peak_scoped_extend_run mods a c ai inside ri
``;

val fence_peak_scoped_extend_run = ``
  \mods first last ai ri.
    ?ce dst loc elem cap src_ty src_vv es es'.
      cs_extends first es /\ cs_extends es es' /\ cs_extends es' last /\
      first.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= last.cs_next_var /\
      first.cs_next_label <= es.cs_next_label /\ es'.cs_next_label <= last.cs_next_label /\
      compile_state_ok es /\ shape_state es /\ cenv_shape_mode_ok (K T) F es ce /\
      plain_operand (not_fresh_at es) es dst /\
      value_shape_ok (not_fresh_at es) es src_vv /\
      ce.ce_struct_fields = make_struct_fields_map_mods mods /\
      EVERY (\inst. EVERY (\lbl. lbl NOTIN compiler_labels_future es.cs_next_label)
        (extend_window_targets inst)) (state_insts es) /\
      compile_extend_array ce dst loc elem cap src_ty src_vv es = ((),es') /\
      MEM ai (added_insts es es') /\ MEM ri (added_insts es es') /\
      EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
        (added_insts es' last) /\
      EVERY (\inst. EVERY (\lbl. lbl NOTIN (compiler_labels_future es.cs_next_label DIFF
           compiler_labels_future es'.cs_next_label))
        (extend_window_targets inst)) (added_insts es' last)
``;

val fence_peak_region_with_scoped_extend_runs = ``
  \mods window allowed binds st st'.
    peak_target_region_step window allowed binds st st' /\
    ((EVERY (\inst. EVERY (\lbl. lbl NOTIN compiler_labels_future st.cs_next_label)
        (extend_window_targets inst)) (state_insts st) /\
      (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future st.cs_next_label)) ==>
     !bk r. peak_new_position st st' bk r /\
       (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
       ?b0 a mids. peak_restore_region st st' b0 a mids bk r /\
         peak_new_position st st' b0 a /\
         ^fence_peak_scoped_extend_run mods st st'
           (EL a b0.bb_instructions) (EL r bk.bb_instructions))
``;

val fence_peak_compile_extend_array_region_scoped = ``
  !a b ce dst vv mods loc elem cap sty w.
    compile_state_ok a /\ shape_state a /\ cenv_shape_mode_ok (K T) F a ce /\
    plain_operand (K T) a dst /\ value_shape_ok (K T) a vv /\
    ce.ce_struct_fields = compileUnit$make_struct_fields_map_mods mods /\
    a.cs_next_var <= b.cs_next_var /\
    compile_extend_array ce dst loc elem cap sty vv a = ((),b) ==>
    ^fence_peak_region_with_scoped_extend_runs mods w {} {} a b
``;

val fence_runtime_finish_region_package_with_scoped_code = ``
  !lbl mods w a p mid ints r fin ctx data.
    (lbl = "__entry" \/ lbl = "__deploy") /\
    ^fence_peak_region_with_scoped_extend_runs mods w a p (initial_compile_state lbl) mid /\
    (!k. k IN a ==> isPREFIX "fn_" k) /\
    (!k. k IN p ==> isPREFIX "fn_" k) /\
    compile_internal_fn_bodies ints mid = (r,fin) /\ shape_state mid /\
    EVERY (internal_fn_shape_mode_ok F) ints /\
    EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
    EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
      !st. compile_state_ok st /\ shape_state st /\ internal_label_ok st.cs_current_bb ==>
        ^fence_peak_region_with_scoped_extend_runs mods w {} {} st
          (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt st))) ints /\
    extract_context_with_internals lbl ints fin = SOME (ctx,data) /\
    ALL_DISTINCT (ctx_fn_names ctx) /\
    EVERY (\fn. ALL_DISTINCT (fn_labels fn)) ctx.ctx_functions ==>
    !fn. MEM fn ctx.ctx_functions ==> function_dalloca_windows w fn /\
      !bk j. MEM bk fn.fn_blocks /\ j < LENGTH bk.bb_instructions /\
        (EL j bk.bb_instructions).inst_opcode = SETFMP ==>
        ?b0 i mids start finish. extend_restore_ok fn.fn_blocks b0 i mids bk j /\
          ^fence_peak_scoped_extend_run mods start finish
            (EL i b0.bb_instructions) (EL j bk.bb_instructions) /\
          (ALL_DISTINCT (fn_labels fn) ==> fn_has_code start finish fn) /\
          (!inst. MEM inst (fn_insts fn) ==> MEM inst (state_insts finish))
``;

val fence_run_deploy_lowering_without_constructor_scoped = ``
  !rpolicy bc ilen args data_size ints ce ss pay nr key tr lbl dunit fn window mods.
  run_deploy_lowering F rpolicy bc ilen args data_size ints ce ss pay nr key tr lbl =
    SOME dunit /\ MEM fn dunit.cu_context.ctx_functions ==>
  function_dalloca_windows window fn /\
  !bk r. MEM bk fn.fn_blocks /\ r < LENGTH bk.bb_instructions /\
    (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
    ?b0 i mids start finish. extend_restore_ok fn.fn_blocks b0 i mids bk r /\
      ^fence_peak_scoped_extend_run mods start finish (EL i b0.bb_instructions) (EL r bk.bb_instructions) /\
      (ALL_DISTINCT (fn_labels fn) ==> fn_has_code start finish fn) /\
      (!inst. MEM inst (fn_insts fn) ==> MEM inst (state_insts finish))
``;

val fence_scoped_restore_at = ``
  \mods fn. !closing r. MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
    ?opening a mids start finish. extend_restore_ok fn.fn_blocks opening a mids closing r /\
      ^fence_peak_scoped_extend_run mods start finish
        (EL a opening.bb_instructions) (EL r closing.bb_instructions) /\
      fn_has_code start finish fn /\
      (!inst. MEM inst (fn_insts fn) ==> MEM inst (state_insts finish))
``;

val fence_peak_extend_ordered_window = ``
  !st ce dst loc elem cap sty vv st'.
  compile_state_ok st /\
  compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future st.cs_next_label)
    (extend_window_targets i)) (state_insts st) ==>
  ?b0 a mids bk r prefix.
    peak_restore_region st st' b0 a mids bk r /\
    added_insts st st' = prefix ++ [EL a b0.bb_instructions] ++
      inl_restore_interior b0 a mids bk r ++ [EL r bk.bb_instructions]
``;

val fence_runtime_internal_region_segments_with_code_ready = ``
  !entry_ok body_ok window slice_witness.
  !ints mid r fin.
    compile_internal_fn_bodies ints mid = (r,fin) /\
    compile_state_ok mid /\ entry_ok mid /\
    EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future mid.cs_next_label)
            (extend_window_targets i)) (state_insts mid) /\
    ALL_DISTINCT (MAP FST (internal_fn_descriptors ints)) /\
    EVERY (\d. label_external mid (FST d)) (internal_fn_descriptors ints) /\
    EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
      (!s. entry_ok s ==> body_ok (SND (new_block lbl s))) /\
      (!s t r. body_ok s /\
         compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s = (r,t) ==>
         entry_ok t) /\
      (!s. compile_state_ok s /\ body_ok s ==>
          peak_target_region_step window {} {} s
            (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s))) /\
      !s t r bk j. compile_state_ok s /\ body_ok s /\
        EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future s.cs_next_label)
          (extend_window_targets i)) (state_insts s) /\
        compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s = (r,t) /\
        peak_new_position s t bk j /\ (EL j bk.bb_instructions).inst_opcode = SETFMP ==>
        ?b0 i mids. peak_restore_region s t b0 i mids bk j /\
          peak_new_position s t b0 i /\
          slice_witness s t (EL i b0.bb_instructions) (EL j bk.bb_instructions)) ints ==>
    ?segs. all_blocks fin = all_blocks mid ++ FLAT segs /\
           LIST_REL (\d seg. seg <> [] /\ (HD seg).bb_label = FST d /\
                         EVERY (\bb. isPREFIX "@" bb.bb_label) (TL seg))
             (internal_fn_descriptors ints) segs /\
           EVERY (\seg. !fn. fn.fn_blocks = seg ==> function_dalloca_windows window fn /\
          !bk r. MEM bk fn.fn_blocks /\ r < LENGTH bk.bb_instructions /\
            (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
            ?b0 i mids start finish.
              extend_restore_ok fn.fn_blocks b0 i mids bk r /\
              slice_witness start finish (EL i b0.bb_instructions) (EL r bk.bb_instructions) /\
              (ALL_DISTINCT (fn_labels fn) ==> fn_has_code start finish fn) /\
              (!inst. MEM inst (fn_insts fn) ==> MEM inst (state_insts finish))) segs
``;

val fence_runtime_order_region_with_code = ``
  !window func blocks slice_witness.
  function_dalloca_windows window (func with fn_blocks := blocks) /\
  (!bk r. MEM bk blocks /\ r < LENGTH bk.bb_instructions /\
     (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
     ?b0 i mids start finish. extend_restore_ok blocks b0 i mids bk r /\
       slice_witness start finish (EL i b0.bb_instructions) (EL r bk.bb_instructions) /\
       (ALL_DISTINCT (fn_labels (func with fn_blocks := blocks)) ==>
        fn_has_code start finish (func with fn_blocks := blocks)) /\
       (!inst. MEM inst (fn_insts (func with fn_blocks := blocks)) ==>
         MEM inst (state_insts finish))) /\
  func.fn_blocks = order_abi_encode_blocks blocks ==>
  function_dalloca_windows window func /\
  !bk r. MEM bk func.fn_blocks /\ r < LENGTH bk.bb_instructions /\
    (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
    ?b0 i mids start finish. extend_restore_ok func.fn_blocks b0 i mids bk r /\
      slice_witness start finish (EL i b0.bb_instructions) (EL r bk.bb_instructions) /\
      (ALL_DISTINCT (fn_labels func) ==> fn_has_code start finish func) /\
      (!inst. MEM inst (fn_insts func) ==> MEM inst (state_insts finish))
``;

val fence_runtime_finish_region_package_with_code_ready = ``
  !lbl w a p mid ints r fin entry_ok body_ok slice_witness ctx data.
  (lbl = "__entry" \/ lbl = "__deploy") /\
  peak_target_region_step w a p (initial_compile_state lbl) mid /\
  (!bk r. peak_new_position (initial_compile_state lbl) mid bk r /\
    (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
    ?b0 i mids. peak_restore_region (initial_compile_state lbl) mid b0 i mids bk r /\
      peak_new_position (initial_compile_state lbl) mid b0 i /\
      slice_witness (initial_compile_state lbl) mid
        (EL i b0.bb_instructions) (EL r bk.bb_instructions)) /\
  (!k. k IN a ==> isPREFIX "fn_" k) /\
  (!k. k IN p ==> isPREFIX "fn_" k) /\
  compile_internal_fn_bodies ints mid = (r,fin) /\ entry_ok mid /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
    EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
    (!s. entry_ok s ==> body_ok (SND (new_block lbl s))) /\
    (!s t r. body_ok s /\
       compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s = (r,t) ==>
       entry_ok t) /\
    (!s. compile_state_ok s /\ body_ok s ==>
        peak_target_region_step w {} {} s
          (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s))) /\
    !s t r bk j. compile_state_ok s /\ body_ok s /\
      EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future s.cs_next_label)
        (extend_window_targets i)) (state_insts s) /\
      compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s = (r,t) /\
      peak_new_position s t bk j /\ (EL j bk.bb_instructions).inst_opcode = SETFMP ==>
      ?b0 i mids. peak_restore_region s t b0 i mids bk j /\
        peak_new_position s t b0 i /\
        slice_witness s t (EL i b0.bb_instructions) (EL j bk.bb_instructions)) ints /\
  extract_context_with_internals lbl ints fin = SOME (ctx,data) /\
  ALL_DISTINCT (ctx_fn_names ctx) /\
  EVERY (\fn. ALL_DISTINCT (fn_labels fn)) ctx.ctx_functions ==>
  !fn. MEM fn ctx.ctx_functions ==> function_dalloca_windows w fn /\
    !bk r. MEM bk fn.fn_blocks /\ r < LENGTH bk.bb_instructions /\
      (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
      ?b0 i mids start finish. extend_restore_ok fn.fn_blocks b0 i mids bk r /\
        slice_witness start finish (EL i b0.bb_instructions) (EL r bk.bb_instructions) /\
        (ALL_DISTINCT (fn_labels fn) ==> fn_has_code start finish fn) /\
        (!inst. MEM inst (fn_insts fn) ==> MEM inst (state_insts finish))
``;

val fence_target_restore_witnesses = ``
  \witness allowed st st'.
    (EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future st.cs_next_label)
       (extend_window_targets i)) (state_insts st) /\
     (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future st.cs_next_label)) ==>
    !bk r. peak_new_position st st' bk r /\
      (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
      ?b0 a mids. peak_restore_region st st' b0 a mids bk r /\
        peak_new_position st st' b0 a /\
        witness (EL a b0.bb_instructions) (EL r bk.bb_instructions)
``;

val fence_peak_target_region_step_compose_with_restore = ``
  !window allowed binds a b c witness.
  peak_target_region_step window allowed binds a b /\
  peak_target_region_step window allowed binds b c /\
  ^fence_target_restore_witnesses (witness a b) allowed a b /\
  ^fence_target_restore_witnesses (witness b c) allowed b c /\
  ((EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future a.cs_next_label)
       (extend_window_targets i)) (state_insts a) /\
     (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label)) ==>
    !ai ri. witness a b ai ri \/ witness b c ai ri ==> witness a c ai ri) ==>
  peak_target_region_step window allowed binds a c /\
  ^fence_target_restore_witnesses (witness a c) allowed a c
``;

val fence_peak_target_region_step_compose_scoped_extend_runs = ``
  !mods w t p a b c.
  ^fence_peak_region_with_scoped_extend_runs mods w t p a b /\
  ^fence_peak_region_with_scoped_extend_runs mods w t p b c /\
  a.cs_next_var <= b.cs_next_var /\ b.cs_next_var <= c.cs_next_var /\
  (!es es'. a.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= b.cs_next_var ==>
    EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
      (added_insts b c)) ==>
  ^fence_peak_region_with_scoped_extend_runs mods w t p a c
``;

val fence_peak_target_scoped_runs_after_plain_prefix = ``
  !mods w t p a b c more binds.
  peak_target_region_step w t p a c /\
  peak_target_emit_step t a b /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b) /\
  a.cs_next_var <= b.cs_next_var /\
  ^fence_peak_region_with_scoped_extend_runs mods w more binds b c /\
  (!lbl. lbl IN more /\ lbl NOTIN t ==>
      lbl NOTIN compiler_labels_future b.cs_next_label) ==>
  ^fence_peak_region_with_scoped_extend_runs mods w t p a c
``;

val fence_peak_scoped_extend_run_weaken_start = ``
  !a b c mods ai ri.
  cs_extends a b /\ a.cs_next_var <= b.cs_next_var /\ a.cs_next_label <= b.cs_next_label /\
  ^fence_peak_scoped_extend_run mods b c ai ri ==> ^fence_peak_scoped_extend_run mods a c ai ri
``;

val fence_peak_scoped_extend_run_append = ``
  !a b c mods ai ri.
  cs_extends b c /\ b.cs_next_var <= c.cs_next_var /\ b.cs_next_label <= c.cs_next_label /\
  (!es es'. a.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= b.cs_next_var ==>
    EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
      (added_insts b c)) /\
  (!es es'. a.cs_next_label <= es.cs_next_label /\ es'.cs_next_label <= b.cs_next_label ==>
    EVERY (\inst. EVERY (\lbl. lbl NOTIN
      (compiler_labels_future es.cs_next_label DIFF compiler_labels_future es'.cs_next_label))
      (extend_window_targets inst)) (added_insts b c)) /\
  ^fence_peak_scoped_extend_run mods a b ai ri ==> ^fence_peak_scoped_extend_run mods a c ai ri
``;

val _ = List.app (fn (name, tm) =>
  if null (free_vars tm) then print_statement_inventory (name, tm)
  else raise Fail ("Free variables in " ^ name)) [
  ("interior_peak_scoped_extend_run", interior_peak_scoped_extend_run),
  ("interior_peak_region_with_scoped_extend_runs", interior_peak_region_with_scoped_extend_runs),
  ("interior_peak_compile_extend_array_region_scoped", interior_peak_compile_extend_array_region_scoped),
  ("interior_runtime_finish_region_package_with_scoped_code", interior_runtime_finish_region_package_with_scoped_code),
  ("interior_run_deploy_lowering_without_constructor_scoped", interior_run_deploy_lowering_without_constructor_scoped),
  ("interior_scoped_restore_at", interior_scoped_restore_at),
  ("interior_peak_extend_ordered_window", interior_peak_extend_ordered_window),
  ("interior_runtime_internal_region_segments_with_code_ready", interior_runtime_internal_region_segments_with_code_ready),
  ("interior_runtime_order_region_with_code", interior_runtime_order_region_with_code),
  ("interior_runtime_finish_region_package_with_code_ready", interior_runtime_finish_region_package_with_code_ready),
  ("interior_target_restore_witnesses", interior_target_restore_witnesses),
  ("interior_peak_target_region_step_compose_with_restore", interior_peak_target_region_step_compose_with_restore),
  ("interior_peak_target_region_step_fresh_label_scope_with_restore", interior_peak_target_region_step_fresh_label_scope_with_restore),
  ("interior_peak_target_region_step_no_restore_with_witness", interior_peak_target_region_step_no_restore_with_witness),
  ("interior_runtime_region_step_slice_windows_with_restore", interior_runtime_region_step_slice_windows_with_restore),
  ("interior_runtime_internal_region_segment_with_restore", interior_runtime_internal_region_segment_with_restore),
  ("interior_function_dalloca_windows_order_abi_encode_blocks_with_restore", interior_function_dalloca_windows_order_abi_encode_blocks_with_restore),
  ("interior_peak_target_restore_transport_interior", interior_peak_target_restore_transport_interior),
  ("interior_peak_target_region_step_compose_scoped_extend_runs", interior_peak_target_region_step_compose_scoped_extend_runs),
  ("interior_peak_target_scoped_runs_after_plain_prefix", interior_peak_target_scoped_runs_after_plain_prefix),
  ("interior_unscoped_extend_run_adapter", interior_unscoped_extend_run_adapter),
  ("interior_peak_region_with_extend_runs", interior_peak_region_with_extend_runs),
  ("interior_peak_target_region_step_compose_extend_runs", interior_peak_target_region_step_compose_extend_runs),
  ("interior_peak_compile_extend_array_step_with_run", interior_peak_compile_extend_array_step_with_run),
  ("interior_peak_target_region_fresh_label_extend_runs", interior_peak_target_region_fresh_label_extend_runs),
  ("interior_peak_target_region_step_no_restore_runs", interior_peak_target_region_step_no_restore_runs),
  ("interior_peak_scoped_extend_run_weaken_start", interior_peak_scoped_extend_run_weaken_start),
  ("interior_peak_scoped_extend_run_append", interior_peak_scoped_extend_run_append),
  ("fence_peak_scoped_extend_run", fence_peak_scoped_extend_run),
  ("fence_peak_region_with_scoped_extend_runs", fence_peak_region_with_scoped_extend_runs),
  ("fence_peak_compile_extend_array_region_scoped", fence_peak_compile_extend_array_region_scoped),
  ("fence_runtime_finish_region_package_with_scoped_code", fence_runtime_finish_region_package_with_scoped_code),
  ("fence_run_deploy_lowering_without_constructor_scoped", fence_run_deploy_lowering_without_constructor_scoped),
  ("fence_scoped_restore_at", fence_scoped_restore_at),
  ("fence_peak_extend_ordered_window", fence_peak_extend_ordered_window),
  ("fence_runtime_internal_region_segments_with_code_ready", fence_runtime_internal_region_segments_with_code_ready),
  ("fence_runtime_order_region_with_code", fence_runtime_order_region_with_code),
  ("fence_runtime_finish_region_package_with_code_ready", fence_runtime_finish_region_package_with_code_ready),
  ("fence_target_restore_witnesses", fence_target_restore_witnesses),
  ("fence_peak_target_region_step_compose_with_restore", fence_peak_target_region_step_compose_with_restore),
  ("fence_peak_target_region_step_compose_scoped_extend_runs", fence_peak_target_region_step_compose_scoped_extend_runs),
  ("fence_peak_target_scoped_runs_after_plain_prefix", fence_peak_target_scoped_runs_after_plain_prefix),
  ("fence_peak_scoped_extend_run_weaken_start", fence_peak_scoped_extend_run_weaken_start),
  ("fence_peak_scoped_extend_run_append", fence_peak_scoped_extend_run_append)];
