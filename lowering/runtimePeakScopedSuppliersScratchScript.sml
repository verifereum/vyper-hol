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
  cheat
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
  cheat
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
