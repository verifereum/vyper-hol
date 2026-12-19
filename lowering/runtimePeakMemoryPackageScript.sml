(* Typed runtime packages satisfy the expression, statement and default gates. *)
Theory runtimePeakMemoryPackage
Ancestors
  runtimePeakMemoryRuntime runtimePeakMemoryStmt runtimePeakMemoryExprDispatch
  runtimePeakMemoryCode runtimePeakMemorySourceGate runtimePeakMemoryArity
  loweringShapeSource loweringShapeProps loweringShapeRules
  supportedExprTraverse supportedStmtTraverse compileVyper compileEnv
  vyperCompiler moduleLowering venomInst e2eDefs vyperTypeContract vyperAST list arithmetic
  loweringShapeDefs loweringStateRelDefs loweringCallBudgetHistory
  internalBlockPackagingProps pred_set abiEncoder context fragFuelRuntime[qualified]
  groupedInternalLabels[qualified] entryRejectCode[qualified]
  externalEntryChecks[qualified] externalEntryShape[qualified]
  groupedEntryCounters[qualified] entryCompileIntervals[qualified]
  fragExec exprLoweringProps loweringPackageInsts sorting alist
  intCallPrologueShape[qualified]
  extendRestoreDecodeCopy extendRestoreWindowFrame extendRestoreOperandScope
  extendRestoreEntryUse compilerInstructionSuffix functionInlinerRestoreContract venomWfProps

Theorem runtime_packaged_stmt_target_step:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    compile_env_blueprint_free ce) /\ compile_env_builtin_arity ce /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    ~supported_stmts_expr_exists blueprint_create_root ss) /\
  ~supported_stmts_expr_exists short_builtin_args ss /\ compile_state_ok st ==>
  peak_target_region_step window (peak_stmt_targets ce lc) {} st
    (SND (compile_stmts ce lc ty ss st))
Proof
  strip_tac >>
  qabbrev_tac `blueprint_ok = !chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1` >>
  mp_tac (Q.INST [
    `policy` |-> `\ce. (~blueprint_ok ==> compile_env_blueprint_free ce) /\
                       compile_env_builtin_arity ce`,
    `r1` |-> `if blueprint_ok then short_builtin_args else blueprint_create_root`,
    `r2` |-> `short_builtin_args`] runtimePeakMemoryStmtTheory.peak_compile_stmt_policy_mutual) >>
  (impl_tac >-
    (conj_tac
     >- simp[compile_env_blueprint_free_def, compile_env_builtin_arity_def] >>
     Cases_on `blueprint_ok` >> simp[] >> rpt strip_tac >>
     rename1 `peak_target_region_step _ {} {} a (SND (compile_expr env ety e a))` >>
     `preserves_dalloca_windows window (compile_expr env ety e)` by
       (irule dalloca_windows_compile_expr >> fs[markerTheory.Abbrev_def] >> metis_tac[]) >>
     Cases_on `compile_expr env ety e a` >> simp[] >>
     metis_tac[peak_compile_expr_from_windows])) >>
  Cases_on `blueprint_ok` >> simp[] >> metis_tac[]
QED

Theorem dalloca_windows_packaged_stmts:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    compile_env_blueprint_free ce) /\ compile_env_builtin_arity ce /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    ~supported_stmts_expr_exists blueprint_create_root fbody) /\
  ~supported_stmts_expr_exists short_builtin_args fbody /\
  ~EXISTS stmt_has_extend fbody /\
  env.ce_func_defaults = ce.ce_func_defaults ==>
  preserves_dalloca_windows
    window
    (compile_stmts env lc rt fbody)
Proof
  strip_tac >> irule dalloca_windows_compile_stmts_no_extend >>
  fs[compile_env_blueprint_free_def, compile_env_builtin_arity_def]
QED

Theorem runtime_blueprint_free_internal[local]:
  runtime_blueprint_free source_tops ==>
  !mut nr rr name args ds ret ss.
    MEM (FunctionDecl Internal mut nr rr name args ds ret ss) source_tops ==>
    ~supported_stmts_expr_exists blueprint_create_root ss /\
    EVERY (\d. ~supported_expr_exists blueprint_create_root d) ds
Proof
  simp[runtime_blueprint_free_def] >> metis_tac[function_visibility_distinct]
QED

Theorem dalloca_windows_external_env[local]:
  check_contract F layouts addr [(NONE, source_tops)] = SOME art /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) ==>
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
   compile_env_blueprint_free
    (FST (SND (set_external_package_target target
                (package_external_fn source_tops tr keys (mut,nr,rr,name,args,ds,ret,fbody)))))) /\
  compile_env_builtin_arity
    (FST (SND (set_external_package_target target
                (package_external_fn source_tops tr keys (mut,nr,rr,name,args,ds,ret,fbody)))))
Proof
  strip_tac >>
  `~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    compile_env_blueprint_free
      (build_compile_env source_tops External mut name args ret fbody tr)` by
    metis_tac[runtime_blueprint_free_internal, build_compile_env_blueprint_free] >>
  `compile_env_builtin_arity
     (build_compile_env source_tops External mut name args ret fbody tr)` by
    metis_tac[build_compile_env_builtin_arity] >>
  Cases_on `ret = NoneT` >>
  gvs[package_external_fn_def, set_external_package_target_def,
      update_cenv_ret_abi_def, update_cenv_nonreentrant_def,
      compile_env_blueprint_free_def, compile_env_builtin_arity_def]
QED

Theorem zip_snd_mem[local]:
  !xs ys a b. MEM (a,b) (ZIP (xs,ys)) ==> MEM b ys
Proof
  Induct >> simp[ZIP_def] >> gen_tac >> Cases >> simp[ZIP_def] >> metis_tac[]
QED

Theorem group_spec_default_mem[local]:
  MEM e (MAP (\(_,_,d). d)
    (MAP (\((name,ty),d). (name,ty,d)) (ZIP (xs,ds)))) ==> MEM e ds
Proof
  simp[MEM_MAP, pairTheory.EXISTS_PROD] >> metis_tac[zip_snd_mem]
QED

Theorem runtime_packaged_body_target_step:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    compile_env_blueprint_free ce) /\ compile_env_builtin_arity ce /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    ~supported_stmts_expr_exists blueprint_create_root fbody) /\
  ~supported_stmts_expr_exists short_builtin_args fbody ==>
  !env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
    peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty fbody st))
Proof
  rpt strip_tac >>
  `peak_target_region_step window (peak_stmt_targets env NoLoop) {} st
     (SND (compile_stmts env NoLoop ty fbody st))` by
    (irule runtime_packaged_stmt_target_step >>
     fs[compile_env_blueprint_free_def, compile_env_builtin_arity_def]) >>
  gvs[peak_stmt_targets_def]
QED

(* The source defaults cover every default used by a grouped adapter. *)
Theorem runtime_external_source_region_input[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  check_contract F layouts addr [(NONE,source_tops)] = SOME art /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) /\
  MEM (mut,nr,rr,name,args,ds,ret,fbody) (FST (classify_functions source_tops)) ==>
  !tr target keys.
  case set_external_package_target target
    (package_external_fn source_tops tr keys (mut,nr,rr,name,args,ds,ret,fbody)) of
    (_,ce,_,_,_,_,_,_,_,ss,_) =>
  ce.ce_ctor_exit_label = NONE /\
  (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
    peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty ss st))) /\
  (!e ct st. MEM e ds /\ compile_state_ok st ==>
    peak_target_region_step window {} {} st (SND (compile_expr ce ct e st)))
Proof
  strip_tac >> rpt gen_tac >>
  drule_all_then strip_assume_tac classify_external_builtin_arity >>
  `~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
     ~supported_stmts_expr_exists blueprint_create_root fbody /\
     EVERY (\d. ~supported_expr_exists blueprint_create_root d) ds` by
    (disch_tac >> irule classify_external_blueprint_free >> metis_tac[]) >>
  qabbrev_tac `ce = FST (SND (set_external_package_target target
    (package_external_fn source_tops tr keys (mut,nr,rr,name,args,ds,ret,fbody))))` >>
  `(~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
      compile_env_blueprint_free ce) /\ compile_env_builtin_arity ce` by
    (unabbrev_all_tac >> irule dalloca_windows_external_env >> metis_tac[]) >>
  Cases_on `ret = NoneT` >>
  gvs[package_external_fn_def, set_external_package_target_def, LET_THM,
      update_cenv_nonreentrant_def, update_cenv_ret_abi_def, EVERY_MEM] >>
  (conj_tac >- simp[Abbr `ce`] >>
   conj_tac
   >- (rpt strip_tac >> irule runtime_packaged_body_target_step >> metis_tac[]) >>
   rpt strip_tac >>
   `preserves_dalloca_windows window (compile_expr ce ct e)` by
     (irule dalloca_windows_compile_expr >> metis_tac[]) >>
   Cases_on `compile_expr ce ct e st` >> simp[] >>
   metis_tac[peak_compile_expr_from_windows])
QED

Theorem runtime_external_source_region_inputs[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  source_typing_ok source_tops am tx /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) ==>
  EVERY (\(lbl,ce,args,cds,pay,nr,key,ut,vw,fbody,rt).
    ce.ce_ctor_exit_label = NONE /\
    !env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
      env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
      peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty fbody st)))
    (MAP (set_external_package_target target o package_external_fn source_tops tr keys)
      (FST (classify_functions source_tops)))
Proof
  simp[source_typing_ok_def, EVERY_MAP, EVERY_MEM, combinTheory.o_DEF] >>
  strip_tac >> qx_gen_tac `e` >> PairCases_on `e` >> strip_tac >>
  drule_all (SIMP_RULE (srw_ss ()) [] runtime_external_source_region_input) >>
  simp[package_external_fn_def, set_external_package_target_def] >> metis_tac[]
QED

Theorem runtime_group_source_region_inputs[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  source_typing_ok source_tops am tx /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) ==>
  EVERY (\g. case g of
    ExternalSingle sel (lbl,ce,args,cds,pay,nr,key,ut,vw,fbody,rt) =>
      ce.ce_ctor_exit_label = NONE /\
      (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
        peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty fbody st)))
  | ExternalDefaults common entries specs offset =>
      common.ec_env.ce_ctor_exit_label = NONE /\
      (!env ty st. env.ce_func_defaults = common.ec_env.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
        peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty common.ec_body st))) /\
      (!e ct st. MEM e (MAP (\(_,_,d). d) specs) /\ compile_state_ok st ==>
        peak_target_region_step window {} {} st (SND (compile_expr common.ec_env ct e st))))
    (MAP (package_external_group source_tops target tr keys) (FST (classify_functions source_tops)))
Proof
  simp[source_typing_ok_def, EVERY_MAP, EVERY_MEM] >>
  strip_tac >> qx_gen_tac `e` >> PairCases_on `e` >> strip_tac >>
  drule_all (SIMP_RULE (srw_ss ()) [] runtime_external_source_region_input) >>
  simp[package_external_group_def, package_external_fn_def, set_external_package_target_def] >>
  disch_then (qspecl_then [`tr`,`target`,`keys`] strip_assume_tac) >>
  Cases_on `NULL e5` >> simp[] >>
  rpt strip_tac >> first_x_assum irule >> metis_tac[group_spec_default_mem]
QED

Theorem runtime_internal_source_region_inputs[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  source_typing_ok source_tops am tx /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) ==>
  EVERY (\(lbl,ce,ps,buf,nr,key,ut,vw,ctor,im,fbody,rt).
    ce.ce_ctor_exit_label = NONE /\
    !env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
      env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
      peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty fbody st)))
    (MAP (set_internal_package_target target o package_internal_fn source_tops tr keys ctor_mode ilen)
      (order_internals order (FST (SND (classify_functions source_tops)))))
Proof
  simp[source_typing_ok_def, EVERY_MAP, EVERY_MEM, combinTheory.o_DEF, MEM_order_internals] >>
  strip_tac >> qx_gen_tac `e` >> PairCases_on `e` >> strip_tac >>
  drule_all_then strip_assume_tac classify_internal_builtin_arity >>
  `~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
     ~supported_stmts_expr_exists blueprint_create_root e7` by
    metis_tac[runtime_blueprint_free_internal, classify_internal_blueprint_free] >>
  simp[package_internal_fn_def, set_internal_package_target_def, update_cenv_nonreentrant_def] >>
  rpt strip_tac >> irule runtime_packaged_body_target_step >> simp[] >>
  qexists_tac `build_compile_env source_tops Internal e0 e3 e4 e6 e7 tr` >> simp[] >>
  metis_tac[build_compile_env_builtin_arity, build_compile_env_blueprint_free,
            runtime_blueprint_free_internal]
QED

Theorem runtime_fallback_source_region_inputs[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  source_typing_ok source_tops am tx /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) ==>
  (case set_fallback_package_target target
     (package_fallback_fn source_tops tr keys (FST (SND (SND (classify_functions source_tops))))) of
     NONE => T
   | SOME (ce,pay,nr,key,ut,vw,fbody,rt) =>
       ce.ce_ctor_exit_label = NONE /\
       !env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
         env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
         peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty fbody st)))
Proof
  simp[source_typing_ok_def] >> strip_tac >>
  Cases_on `FST (SND (SND (classify_functions source_tops)))`
  >- simp[package_fallback_fn_def, set_fallback_package_target_def] >>
  rename1 `SOME src` >> PairCases_on `src` >>
  drule_all_then strip_assume_tac classify_fallback_builtin_arity >>
  `~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
     ~supported_stmts_expr_exists blueprint_create_root src7` by
    metis_tac[classify_fallback_blueprint_free] >>
  Cases_on `src6 = NoneT` >>
  gvs[package_fallback_fn_def, set_fallback_package_target_def,
      update_cenv_nonreentrant_def, update_cenv_ret_abi_def] >>
  rpt strip_tac >> irule runtime_packaged_body_target_step >> simp[] >>
  qmatch_asmsub_rename_tac `(build_compile_env source_tops External src0 src3 src4 rt src7 tr).ce_func_defaults` >>
  qexists_tac `build_compile_env source_tops External src0 src3 src4 rt src7 tr` >> simp[] >>
  metis_tac[build_compile_env_builtin_arity, build_compile_env_blueprint_free,
            runtime_blueprint_free_internal]
QED

Theorem classify_external_extend_free[local]:
  runtime_extend_free source_tops /\
  MEM (mut,nr,rr,name,args,ds,ret,ss) (FST (classify_functions source_tops)) ==>
  ~EXISTS stmt_has_extend ss
Proof
  strip_tac >> drule classify_functions_external_source >> strip_tac >>
  gvs[constSubstTheory.subst_consts_fn_def] >>
  pure_rewrite_tac[GSYM NOT_EXISTS, subst_consts_stmt_has_extend] >>
  metis_tac[runtime_extend_free_def, public_getter_has_no_extend,
            function_visibility_distinct]
QED

Theorem dalloca_windows_packaged_externals[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  runtime_extend_free source_tops /\
  check_contract F layouts addr [(NONE, source_tops)] = SOME art /\ (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) ==>
  EVERY (runtime_external_package_windows window)
    (MAP (set_external_package_target target o package_external_fn source_tops tr keys)
      (FST (classify_functions source_tops)))
Proof
  strip_tac >>
  Cases_on `!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1` >>
  fs[] >>
  (simp[EVERY_MAP, EVERY_MEM, combinTheory.o_DEF] >>
  qx_gen_tac `e` >> PairCases_on `e` >> strip_tac >>
  drule_all_then assume_tac classify_external_extend_free >>
  imp_res_tac classify_external_blueprint_free >>
  imp_res_tac classify_external_builtin_arity >>
  mp_tac (Q.INST [`mut` |-> `e0`, `nr` |-> `e1`, `rr` |-> `e2`,
    `name` |-> `e3`, `args` |-> `e4`, `ds` |-> `e5`, `ret` |-> `e6`,
    `fbody` |-> `e7`] dalloca_windows_external_env) >> (impl_tac >- simp[]) >> strip_tac >>
  simp[package_external_fn_def, set_external_package_target_def,
       runtime_external_package_windows_def] >>
  irule dalloca_windows_external_function_body >>
  rpt strip_tac >> irule dalloca_windows_packaged_stmts >> fs[combinTheory.o_DEF] >>
  qexists_tac `FST (SND (set_external_package_target target
    (package_external_fn source_tops tr keys (e0,e1,e2,e3,e4,e5,e6,e7))))` >>
  gvs[package_external_fn_def, set_external_package_target_def])
QED

Theorem dalloca_windows_packaged_groups[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  runtime_extend_free source_tops /\
  check_contract F layouts addr [(NONE, source_tops)] = SOME art /\ (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) ==>
  EVERY (runtime_external_group_windows window)
    (MAP (package_external_group source_tops target tr keys) (FST (classify_functions source_tops)))
Proof
  strip_tac >>
  mp_tac (Q.INST [`target` |-> `target`, `tr` |-> `tr`, `keys` |-> `keys`]
    dalloca_windows_packaged_externals) >>
  (impl_tac >- simp[]) >>
  disch_then (assume_tac o SIMP_RULE (srw_ss ())
    [EVERY_MAP, EVERY_MEM, combinTheory.o_DEF]) >>
  Cases_on `!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1` >>
  fs[] >>
  (simp[EVERY_MAP, EVERY_MEM] >>
  qx_gen_tac `e` >> PairCases_on `e` >> strip_tac >>
  drule_all_then assume_tac classify_external_extend_free >>
  imp_res_tac classify_external_blueprint_free >>
  imp_res_tac classify_external_builtin_arity >>
  mp_tac (Q.INST [`mut` |-> `e0`, `nr` |-> `e1`, `rr` |-> `e2`,
    `name` |-> `e3`, `args` |-> `e4`, `ds` |-> `e5`, `ret` |-> `e6`,
    `fbody` |-> `e7`] dalloca_windows_external_env) >> (impl_tac >- simp[]) >> strip_tac >>
  simp[package_external_group_def] >> COND_CASES_TAC
  >- (qpat_assum `!e. MEM e _ ==> runtime_external_package_windows _ _` drule >>
      simp[runtime_external_group_windows_def]) >>
  simp[runtime_external_group_windows_def, package_external_fn_def,
       set_external_package_target_def] >> conj_tac
  >- (rpt strip_tac >> irule dalloca_windows_packaged_stmts >> fs[combinTheory.o_DEF] >>
      qexists_tac `FST (SND (set_external_package_target target
        (package_external_fn source_tops tr keys (e0,e1,e2,e3,e4,e5,e6,e7))))` >>
      gvs[package_external_fn_def, set_external_package_target_def]) >>
  rpt strip_tac >> irule dalloca_windows_compile_expr >> simp[] >>
  fs[package_external_fn_def, set_external_package_target_def, EVERY_MEM] >>
  metis_tac[group_spec_default_mem])
QED

Theorem dalloca_windows_packaged_internals:
  check_contract F layouts addr [(NONE, source_tops)] = SOME art /\
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!mut nr rr name args ds ret ss.
     MEM (FunctionDecl Internal mut nr rr name args ds ret ss) source_tops ==>
     ~EXISTS stmt_has_extend ss) /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    !mut nr rr name args ds ret ss.
    MEM (FunctionDecl Internal mut nr rr name args ds ret ss) source_tops ==>
    ~supported_stmts_expr_exists blueprint_create_root ss /\
    EVERY (\d. ~supported_expr_exists blueprint_create_root d) ds) ==>
  EVERY (\(lbl,ce,ps,buf,nr,key,ut,vw,ctor,im,fbody,rt).
    preserves_dalloca_windows
      window
      (compile_internal_function ce ps buf nr key ut vw ctor im fbody rt))
    (MAP (set_internal_package_target target o package_internal_fn source_tops tr keys ctor_mode ilen)
      (order_internals order (FST (SND (classify_functions source_tops)))))
Proof
  strip_tac >>
  fs[] >> simp[EVERY_MAP, EVERY_MEM, combinTheory.o_DEF, MEM_order_internals] >>
  qx_gen_tac `e` >> PairCases_on `e` >> strip_tac >>
  `~EXISTS stmt_has_extend e7` by
    (gvs[MEM_classify_internal, constSubstTheory.subst_consts_fn_def] >>
     RULE_ASSUM_TAC (PURE_REWRITE_RULE [GSYM NOT_EXISTS]) >>
     pure_rewrite_tac[GSYM NOT_EXISTS, subst_consts_stmt_has_extend] >> metis_tac[]) >>
  imp_res_tac classify_internal_builtin_arity >>
  simp[package_internal_fn_def, set_internal_package_target_def] >>
  irule dalloca_windows_internal_function >>
  rpt strip_tac >> irule dalloca_windows_packaged_stmts >>
  fs[GSYM LEFT_EXISTS_AND_THM, combinTheory.o_DEF] >>
  qmatch_goalsub_abbrev_tac
    `update_cenv_nonreentrant (base_env with <|ce_is_ctor := _; ce_raw_return := _|>) _ _ _ _` >>
  qexists_tac `base_env` >>
  simp[update_cenv_nonreentrant_def, Abbr `base_env`] >>
  conj_tac
  >- (conj_tac >- metis_tac[build_compile_env_builtin_arity] >>
      disch_tac >>
      qpat_assum `(?chunk. create_blueprint_dalloca_chunk chunk 1 /\ ~window chunk 1) ==> _`
        (fn th => drule th >> strip_tac) >>
      irule build_compile_env_blueprint_free >> metis_tac[]) >>
  disch_tac >>
  qpat_assum `(?chunk. create_blueprint_dalloca_chunk chunk 1 /\ ~window chunk 1) ==> _`
    (fn th => drule th >> strip_tac) >>
  drule_all classify_internal_blueprint_free >> simp[]
QED

Theorem dalloca_windows_packaged_fallback[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  runtime_extend_free source_tops /\
  check_contract F layouts addr [(NONE, source_tops)] = SOME art /\ (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) ==>
  (case set_fallback_package_target target
     (package_fallback_fn source_tops tr keys (FST (SND (SND (classify_functions source_tops))))) of
     NONE => T
   | SOME (ce,pay,nr,key,ut,vw,fbody,rt) =>
     preserves_dalloca_windows
       window
       (compile_fallback_body ce pay nr key ut vw fbody rt))
Proof
  strip_tac >>
  Cases_on `!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1` >>
  fs[] >>
  (TRY (drule runtime_blueprint_free_internal >> strip_tac) >>
  Cases_on `FST (SND (SND (classify_functions source_tops)))`
  >- simp[package_fallback_fn_def, set_fallback_package_target_def] >>
  rename1 `SOME src` >> PairCases_on `src` >>
  `~EXISTS stmt_has_extend src7` by
    (drule classify_functions_fallback_mem >> strip_tac >>
     gvs[constSubstTheory.subst_consts_fn_def] >>
     pure_rewrite_tac[GSYM NOT_EXISTS, subst_consts_stmt_has_extend] >>
     metis_tac[runtime_extend_free_def, function_visibility_distinct]) >>
  imp_res_tac classify_fallback_blueprint_free >>
  imp_res_tac classify_fallback_builtin_arity >>
  imp_res_tac build_compile_env_blueprint_free >>
  imp_res_tac build_compile_env_builtin_arity >>
  simp[package_fallback_fn_def, set_fallback_package_target_def] >>
  irule dalloca_windows_fallback_body >>
  rpt strip_tac >> irule dalloca_windows_packaged_stmts >> fs[combinTheory.o_DEF] >>
  qexists_tac `build_compile_env source_tops External src0 src3 src4 src6 src7 tr` >>
  Cases_on `src6 = NoneT` >>
  gvs[update_cenv_ret_abi_def, update_cenv_nonreentrant_def] >>
  metis_tac[build_compile_env_blueprint_free, build_compile_env_builtin_arity])
QED

Theorem run_lowering_dalloca_windows:
  run_lowering selectors exts ints fb policy 0 0 [] info lbl = SOME unit /\
  preserves_dalloca_windows window
    (compile_generate_runtime selectors exts ints fb policy.rpol_frontend_dispatch 0 0 [] info) ==>
  !fn bb. MEM fn unit.cu_context.ctx_functions /\ MEM bb fn.fn_blocks ==>
    dalloca_windows window bb.bb_instructions
Proof
  simp[run_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[extract_context_dalloca_windows, preserves_dalloca_windows_def,
            dalloca_windows_initial]
QED

Theorem run_grouped_lowering_dalloca_windows:
  run_grouped_lowering groups ints fb policy lbl = SOME unit /\
  preserves_dalloca_windows window (compile_generate_grouped_runtime groups ints fb) ==>
  !fn bb. MEM fn unit.cu_context.ctx_functions /\ MEM bb fn.fn_blocks ==>
    dalloca_windows window bb.bb_instructions
Proof
  simp[run_grouped_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[extract_context_dalloca_windows, preserves_dalloca_windows_def,
            dalloca_windows_initial]
QED

Theorem runtime_external_package_windows_eq[local]:
  runtime_external_package_windows window =
  (\(lbl,ce,args,cds,pay,nr,key,tr,vw,fbody,rt).
     preserves_dalloca_windows window
       (compile_external_function_body ce args nr key tr vw fbody rt))
Proof
  simp[FUN_EQ_THM, pairTheory.FORALL_PROD, runtime_external_package_windows_def]
QED

(* Compose runtime scaffolding using primitive rules that exclude both
   DALLOCA and SETFMP. *)
val [runtime_step_refl, _, _, runtime_step_mono, _, runtime_step_return,
     runtime_step_get, runtime_step_var, runtime_step_id, runtime_step_fresh,
     runtime_step_block, runtime_step_instruction, runtime_step_emit] =
  CONJUNCTS peak_target_region_step_rules;

Theorem runtime_step_bind_result:
  peak_target_region_step w a {} s (SND (m s)) /\
  (!l. l IN p ==> label_external s l) /\
  (compile_state_ok (SND (m s)) /\
   (!l. l IN p ==> label_external (SND (m s)) l) ==>
    peak_target_region_step w a p (SND (m s))
      (SND (f (FST (m s)) (SND (m s))))) ==>
  peak_target_region_step w a p s (SND (comp_bind m f s))
Proof
  strip_tac >> simp[comp_bind_def, pairTheory.UNCURRY] >>
  irule peak_target_region_step_compose >> qexists_tac `SND (m s)` >>
  conj_tac >- (irule runtime_step_mono >> qexistsl_tac [`a`, `{}`] >> simp[]) >>
  first_x_assum match_mp_tac >>
  qmatch_goalsub_abbrev_tac `compile_state_ok t` >>
  fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  `bound_labels t = bound_labels s UNION set (added_labels s t)` by
    (drule block_labels_cs_extends >>
     disch_then (mp_tac o AP_TERM ``set : string list -> string set``) >>
     simp[bound_labels_def, all_blocks_def, MAP_APPEND, MAP_REVERSE,
          LIST_TO_SET_APPEND, EXTENSION] >> metis_tac[]) >>
  drule emitHelperPropsTheory.compiler_labels_future_antimono >>
  fs[label_external_def, EVERY_MEM, SUBSET_DEF] >> metis_tac[]
QED

Theorem runtime_step_bind[local]:
  (peak_target_region_step w a {} s (SND (m s)) /\
   (!l. l IN p ==> label_external s l) /\
   (!x t. compile_state_ok t /\ (!l. l IN p ==> label_external t l) ==>
       peak_target_region_step w a p t (SND (f x t))) ==>
   peak_target_region_step w a p s (SND (comp_bind m f s))) /\
  (peak_target_region_step w a {} s (SND (m s)) /\
   (!l. l IN p ==> label_external s l) /\
   (!t. compile_state_ok t /\ (!l. l IN p ==> label_external t l) ==>
       peak_target_region_step w a p t (SND (n t))) ==>
   peak_target_region_step w a p s (SND (comp_ignore_bind m n s)))
Proof
  simp[comp_ignore_bind_def] >> conj_tac >> strip_tac >>
  irule runtime_step_bind_result >> simp[]
QED

Theorem runtime_step_fresh_bind:
  compile_state_ok s /\ (!l. l IN p ==> label_external s l) /\
  (!k t. compile_state_ok t /\ k NOTIN p /\
        (!l. l IN k INSERT p ==> label_external t l) ==>
       peak_target_region_step w (k INSERT a) (k INSERT p) t (SND (f k t))) ==>
  peak_target_region_step w a p s (SND (comp_bind (fresh_label suffix) f s))
Proof
  strip_tac >> Cases_on `fresh_label suffix s` >>
  rename1 `fresh_label suffix s = (k,t)` >>
  drule_all emitHelperPropsTheory.fresh_label_produces_external >> strip_tac >>
  `k IN compiler_labels_future s.cs_next_label DIFF compiler_labels_future t.cs_next_label`
    by metis_tac[runtime_step_fresh] >>
  `k NOTIN p` by (fs[label_external_def] >> metis_tac[]) >>
  `!l. l IN k INSERT p ==> label_external t l` by
    (simp[] >>
     `compiler_labels_future t.cs_next_label SUBSET compiler_labels_future s.cs_next_label` by
       (irule emitHelperPropsTheory.compiler_labels_future_antimono >> simp[]) >>
     fs[label_external_def, SUBSET_DEF] >> metis_tac[]) >>
  simp[comp_bind_def] >> irule peak_target_region_step_fresh_label_scope >>
  simp[] >> qexistsl_tac [`k`, `t`, `suffix`] >> metis_tac[]
QED

Theorem runtime_step_open_block:
  compile_state_ok s /\ l IN a /\ l IN p /\
  (!k. k IN p ==> label_external s k) /\
  (!t. compile_state_ok t /\ (!k. k IN p DELETE l ==> label_external t k) ==>
       peak_target_region_step w a (p DELETE l) t (SND (n t))) ==>
  peak_target_region_step w a p s (SND (comp_ignore_bind (new_block l) n s))
Proof
  strip_tac >> Cases_on `new_block l s` >> rename1 `new_block l s = (old,t)` >>
  `peak_target_region_step w a {l} s t` by metis_tac[runtime_step_block, IN_SING] >>
  `label_external s l` by simp[] >>
  drule_all emitHelperPropsTheory.compile_state_ok_new_block >> strip_tac >>
  `!k. k IN p DELETE l ==> label_external t k` by
    (fs[label_external_def] >> metis_tac[]) >>
  simp[comp_ignore_bind_def, comp_bind_def] >>
  irule peak_target_region_step_compose >> qexists_tac `t` >>
  conj_tac >- (irule runtime_step_mono >> qexistsl_tac [`a`, `{l}`] >> simp[SUBSET_DEF]) >>
  `peak_target_region_step w a (p DELETE l) t (SND (n t))` by simp[] >>
  irule runtime_step_mono >> qexistsl_tac [`a`, `p DELETE l`] >> simp[DELETE_SUBSET]
QED

val [runtime_bind, runtime_ignore] = CONJUNCTS runtime_step_bind;

(* Peel one monadic command at a time; branch-binding commands have their
   own rules and do not use the ordinary (no new reserved binding) rule. *)
fun runtime_region_tac facts =
  rpt (FIRST [
    CHANGED_TAC (simp ([LET_THM, runtime_step_refl, runtime_step_get,
      runtime_step_return, runtime_step_emit, peak_extend_window_targets_mk_inst,
      DISJ_IMP_THM, FORALL_AND_THM, DELETE_INSERT, DE_MORGAN_THM] @ facts)),
    conj_tac, gen_tac, DISCH_THEN strip_assume_tac,
    irule runtime_step_fresh_bind, irule runtime_step_open_block,
    irule runtime_bind, irule runtime_ignore,
    COND_CASES_TAC, BasicProvers.TOP_CASE_TAC]);

Theorem runtime_region_alloc_buffer:
  compile_state_ok s ==>
  peak_target_region_step w a {} s (SND (compile_alloc_buffer n s))
Proof
  simp[compile_alloc_buffer_def] >> runtime_region_tac []
QED

Theorem runtime_region_abi_addr_range[local]:
  compile_state_ok s ==>
  peak_target_region_step w a {} s (SND (compile_abi_dec_addr bop pos s)) /\
  peak_target_region_step w a {} s (SND (compile_abi_decode_range_check lo hi lim s))
Proof
  simp[compile_abi_dec_addr_def, compile_abi_decode_range_check_def] >>
  runtime_region_tac []
QED

Theorem packaged_region_abi_load_helpers[local]:
  (opc = CALLDATALOAD \/ opc = DLOAD) /\ compile_state_ok s ==>
  peak_target_region_step w a {} s (SND (compile_abi_clamp_basetype v clamp s)) /\
  peak_target_region_step w a {} s (SND (compile_getelemptr_abi src dyn off opc bop hi s)) /\
  peak_target_region_step w a {} s (SND (compile_abi_decode_dyn_elem_ptr opc bop src srcptr hi sz s)) /\
  peak_target_region_step w a {} s (SND (compile_abi_arg_ptr_guard opc src srcptr s))
Proof
  Cases_on `clamp` >> disch_then strip_assume_tac >> gvs[] >>
  simp[compile_abi_clamp_basetype_def, compile_abi_int_clamp_def,
       compile_abi_bytes_clamp_def, compile_abi_arg_ptr_guard_def,
       compile_getelemptr_abi_def, compile_abi_decode_dyn_elem_ptr_def] >>
  runtime_region_tac [runtime_region_abi_addr_range]
QED

Theorem runtime_region_abi_helpers[local]:
  compile_state_ok s ==>
  peak_target_region_step w a {} s (SND (compile_abi_clamp_basetype v clamp s)) /\
  peak_target_region_step w a {} s (SND (compile_getelemptr_abi src dyn off CALLDATALOAD bop hi s)) /\
  peak_target_region_step w a {} s (SND (compile_abi_decode_dyn_elem_ptr CALLDATALOAD bop src srcptr hi sz s)) /\
  peak_target_region_step w a {} s (SND (compile_abi_arg_ptr_guard CALLDATALOAD src srcptr s))
Proof
  mp_tac (Q.INST [`opc` |-> `CALLDATALOAD`] packaged_region_abi_load_helpers) >> simp[]
QED

Theorem packaged_region_abi_load_decode[local]:
  (!dst src opc bop hi info a s. (opc = CALLDATALOAD \/ opc = DLOAD) /\ compile_state_ok s ==>
    peak_target_region_step w a {} s (SND (compile_abi_decode_to_buf dst src opc bop hi info s))) /\
  (!dst src opc bop hi elems off vo a s. (opc = CALLDATALOAD \/ opc = DLOAD) /\ compile_state_ok s ==>
    peak_target_region_step w a {} s (SND (compile_abi_decode_complex_elems dst src opc bop hi elems off vo s))) /\
  (!dst src opc bop hi ei asz msz ip cnt a s. (opc = CALLDATALOAD \/ opc = DLOAD) /\ compile_state_ok s ==>
    peak_target_region_step w a {} s (SND (compile_abi_decode_dyn_loop dst src opc bop hi ei asz msz ip cnt s)))
Proof
  ho_match_mp_tac compile_abi_decode_to_buf_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac >> gvs[] >>
  simp[Once compile_abi_decode_to_buf_def, compile_abi_decode_static_def] >>
  runtime_region_tac [runtime_region_abi_addr_range, packaged_region_abi_load_helpers,
                      runtime_region_alloc_buffer] >>
  first_assum irule >> fs[DE_MORGAN_THM]
QED

Theorem runtime_region_calldata_decode[local]:
  (!dst src opc bop hi info a s. opc = CALLDATALOAD /\ compile_state_ok s ==>
    peak_target_region_step w a {} s (SND (compile_abi_decode_to_buf dst src opc bop hi info s))) /\
  (!dst src opc bop hi elems off vo a s. opc = CALLDATALOAD /\ compile_state_ok s ==>
    peak_target_region_step w a {} s (SND (compile_abi_decode_complex_elems dst src opc bop hi elems off vo s))) /\
  (!dst src opc bop hi ei asz msz ip cnt a s. opc = CALLDATALOAD /\ compile_state_ok s ==>
    peak_target_region_step w a {} s (SND (compile_abi_decode_dyn_loop dst src opc bop hi ei asz msz ip cnt s)))
Proof
  mp_tac packaged_region_abi_load_decode >> simp[]
QED

Theorem packaged_region_decode_args_load:
  !args ce off opc hi adj a s.
    (opc = CALLDATALOAD \/ opc = DLOAD) /\ compile_state_ok s ==>
    peak_target_region_step w a {} s
      (SND (compile_decode_args ce args off opc hi adj s))
Proof
  Induct >> simp[compile_decode_args_def, runtime_step_return] >>
  gen_tac >> PairCases_on `h` >> simp[compile_decode_args_def] >>
  rpt gen_tac >> rpt strip_tac >> gvs[] >>
  runtime_region_tac [packaged_region_abi_load_helpers, packaged_region_abi_load_decode]
QED

Theorem runtime_region_register_abi_arg:
  (opc = CALLDATALOAD \/ opc = DLOAD) /\ compile_state_ok s ==>
    peak_target_region_step w a {} s
      (SND (compile_register_abi_arg ce name prim dyn info bytes off opc hi adj s))
Proof
  rpt strip_tac >> gvs[compile_register_abi_arg_def] >>
  runtime_region_tac [runtime_region_alloc_buffer, packaged_region_abi_load_helpers,
                      packaged_region_abi_load_decode]
QED

Theorem runtime_region_positional_args[local]:
  !args ce off a s. compile_state_ok s ==>
    peak_target_region_step w a {} s
      (SND (compile_register_positional_args ce args off s))
Proof
  Induct >> simp[compile_register_positional_args_def, runtime_step_return] >>
  gen_tac >> PairCases_on `h` >> simp[compile_register_positional_args_def] >>
  runtime_region_tac [runtime_region_register_abi_arg]
QED

Theorem runtime_region_materialize_params[local]:
  !params ce s. compile_state_ok s ==>
    peak_target_region_step w {} {} s (SND (materialize_internal_params ce params s))
Proof
  Induct >> simp[materialize_internal_params_def, runtime_step_return] >>
  gen_tac >> PairCases_on `h` >> simp[materialize_internal_params_def] >>
  runtime_region_tac []
QED

Triviality runtime_region_internal_prologue_args:
  !params ce idx s. compile_state_ok s ==>
    peak_target_region_step w {} {} s (SND (compile_internal_prologue_args ce params idx s))
Proof
  Induct >> simp[compile_internal_prologue_args_def, runtime_step_return] >>
  Cases >> simp[compile_internal_prologue_args_def] >>
  runtime_region_tac [runtime_region_materialize_params]
QED

Theorem runtime_region_locking:
  compile_state_ok s ==>
  peak_target_region_step w a {} s (SND (compile_nonreentrant_lock key tr view s)) /\
  peak_target_region_step w a {} s (SND (compile_nonreentrant_unlock key tr view s))
Proof
  simp[compile_nonreentrant_lock_def, compile_nonreentrant_unlock_def] >>
  runtime_region_tac []
QED

Theorem runtime_region_guarded_body[local]:
  (!ty s. compile_state_ok s ==>
     peak_target_region_step window {} {} s (SND (compile_stmts ce NoLoop ty fbody s))) ==>
  !st. compile_state_ok st ==>
    peak_target_region_step window {} {} st
      (SND (compile_guarded_body ce nr key tr view fbody ret st))
Proof
  strip_tac >> simp[compile_guarded_body_def] >> runtime_region_tac [runtime_region_locking]
QED

Theorem runtime_region_external_body:
  ce.ce_ctor_exit_label = NONE /\
  (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
    peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty fbody st))) ==>
  !st. compile_state_ok st ==>
    peak_target_region_step window {} {} st
      (SND (compile_external_function_body ce args nr key tr view fbody ret st))
Proof
  rpt strip_tac >> simp[compile_external_function_body_def] >>
  irule runtime_step_bind_result >>
  simp[runtime_region_positional_args] >> strip_tac >>
  Cases_on `compile_register_positional_args ce args 4 st` >> gvs[] >>
  irule runtime_region_guarded_body >>
  drule (cj 1 entryStateRelTheory.compile_register_positional_args_cenv) >>
  disch_then (fn th => once_rewrite_tac[th]) >> simp[]
QED

Theorem runtime_region_common_body[local]:
  ce.ce_ctor_exit_label = NONE /\
  (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
    peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty fbody st))) ==>
  !st. compile_state_ok st ==>
    peak_target_region_step window {} {} st
      (SND (compile_common_function_body ce args kwvars nr key tr view fbody ret st))
Proof
  rpt strip_tac >>
  simp[compile_common_function_body_def, GSYM compile_external_function_body_def] >>
  irule runtime_region_external_body >>
  simp[loweringRuntimeOpcodesTheory.register_kwarg_vars_defaults,
       cj 1 fragFuelRuntimeBodyTheory.compile_register_kwarg_vars_ptrs]
QED

Theorem runtime_region_fallback_body:
  ce.ce_ctor_exit_label = NONE /\
  (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
    peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty fbody st))) ==>
  !st. compile_state_ok st ==>
    peak_target_region_step window {} {} st
      (SND (compile_fallback_body ce pay nr key tr view fbody ret st))
Proof
  strip_tac >> simp[compile_fallback_body_def] >>
  runtime_region_tac [runtime_region_guarded_body]
QED

Theorem runtime_region_internal_immutable_base[local]:
  compile_state_ok s ==>
  peak_target_region_step w {} {} s
    (SND ((if ctor_mode /\ ilen > 0 then
             do alloc_result <- compile_fixed_region_with_id ilen;
                return (SOME (SND alloc_result).buf_operand)
             od
           else return NONE) s))
Proof
  strip_tac >> IF_CASES_TAC >> simp[compile_fixed_region_with_id_def, runtime_step_return] >>
  runtime_region_tac [runtime_step_var, runtime_step_id, runtime_step_instruction,
                      emitHelperPropsTheory.mk_inst_opcode]
QED

Theorem packaged_region_internal_body:
  ce.ce_ctor_exit_label = NONE /\
  (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
    peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty fbody st))) ==>
  !st. compile_state_ok st ==>
    peak_target_region_step window {} {} st
      (SND (compile_internal_function ce params buf nr key tr view ctor_mode ilen fbody ret st))
Proof
  rpt strip_tac >> simp[compile_internal_function_def, fragFuelTheory.comp_bind_return] >>
  irule runtime_bind >> simp[runtime_region_internal_immutable_base] >>
  rpt strip_tac >>
  irule runtime_bind >> simp[] >>
  reverse conj_tac >- runtime_region_tac [] >>
  rpt strip_tac >>
  irule runtime_step_bind_result >> simp[runtime_region_internal_prologue_args] >>
  strip_tac >>
  qmatch_goalsub_abbrev_tac `compile_internal_prologue_args ce params idx start` >>
  Cases_on `compile_internal_prologue_args ce params idx start` >> gvs[] >>
  drule intCallPrologueShapeTheory.compile_internal_prologue_args_shape >> strip_tac >>
  runtime_region_tac [runtime_region_locking, runtime_region_alloc_buffer] >>
  fs[runtime_step_return, runtime_region_alloc_buffer, runtime_step_emit,
     runtime_step_get, peak_extend_window_targets_mk_inst]
QED

Theorem runtime_region_internal_body[local]:
  ce.ce_ctor_exit_label = NONE /\
  (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
    peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty fbody st))) ==>
  !st. compile_state_ok st ==>
    peak_target_region_step window {} {} st
      (SND (compile_internal_function ce params buf nr key tr view F 0 fbody ret st))
Proof
  ACCEPT_TAC (Q.INST [`ctor_mode` |-> `F`, `ilen` |-> `0`] packaged_region_internal_body)
QED

Theorem runtime_region_no_reserved[local]:
  peak_target_region_step w {} {} s t ==>
  peak_target_region_step w a {} s t
Proof
  strip_tac >> irule runtime_step_mono >> qexistsl_tac [`{}`, `{}`] >> simp[]
QED

(* The two phases consume disjoint binding sets. Jumps may use any of
   the reserved labels in either phase. *)
Theorem runtime_region_partition[local]:
  peak_target_region_step w a p s t /\ peak_target_region_step w a q t u ==>
  peak_target_region_step w a (p UNION q) s u
Proof
  strip_tac >> irule peak_target_region_step_compose >> qexists_tac `t` >>
  conj_tac >- (irule runtime_step_mono >> qexistsl_tac [`a`,`p`] >> simp[SUBSET_DEF]) >>
  irule runtime_step_mono >> qexistsl_tac [`a`,`q`] >> simp[SUBSET_DEF]
QED

Theorem runtime_region_partition_bind[local]:
  peak_target_region_step w a p s (SND (m s)) /\ DISJOINT p q /\
  (!l. l IN q ==> label_external s l) /\
  (compile_state_ok (SND (m s)) /\ (!l. l IN q ==> label_external (SND (m s)) l) ==>
   peak_target_region_step w a q (SND (m s))
     (SND (f (FST (m s)) (SND (m s))))) ==>
  peak_target_region_step w a (p UNION q) s (SND (comp_bind m f s))
Proof
  strip_tac >> simp[comp_bind_def, pairTheory.UNCURRY] >>
  irule runtime_region_partition >> qexists_tac `SND (m s)` >>
  conj_tac >- first_assum ACCEPT_TAC >> first_x_assum match_mp_tac >>
  qmatch_goalsub_abbrev_tac `compile_state_ok t` >>
  fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  rpt strip_tac >>
  drule block_labels_cs_extends >> disch_then (mp_tac o AP_TERM ``MEM (l:string)``) >>
  drule emitHelperPropsTheory.compiler_labels_future_antimono >>
  fs[label_external_def, bound_labels_def, all_blocks_def, MAP_APPEND,
     MAP_REVERSE, EVERY_MEM, SUBSET_DEF, DISJOINT_ALT] >> metis_tac[]
QED

Theorem runtime_region_selector_case[local]:
  compile_state_ok s /\ k IN a /\ label_external s k /\
  (!t. compile_state_ok t ==> peak_target_region_step w a {} t (SND (body_code t))) ==>
  peak_target_region_step w a {k} s
    (SND (compile_selector_case method sel k body_code s))
Proof
  simp[compile_selector_case_def] >> strip_tac >>
  runtime_region_tac [DELETE_NON_ELEMENT_RWT] >>
  irule runtime_step_mono >> qexistsl_tac [`a`, `{}`] >> simp[SUBSET_DEF]
QED

Theorem runtime_region_entry_checks[local]:
  compile_state_ok s ==>
  peak_target_region_step w a {} s (SND (compile_entry_checks cds pay s))
Proof
  simp[compile_entry_checks_def] >> runtime_region_tac []
QED

Theorem runtime_region_linear_fn_checks[local]:
  !sels a s. compile_state_ok s /\
    ALL_DISTINCT (MAP SND sels) /\ set (MAP SND sels) SUBSET a /\
    (!k. MEM k (MAP SND sels) ==> label_external s k) /\
    EVERY (\(k,ce,args,cds,pay,nr,key,tr,vw,fss,rt).
      !t. compile_state_ok t ==> peak_target_region_step w {} {} t
        (SND (compile_external_function_body ce args nr key tr vw fss rt t))) exts ==>
    peak_target_region_step w a (set (MAP SND sels)) s
      (SND (compile_linear_fn_checks mid sels exts s))
Proof
  Induct >- simp[compile_linear_fn_checks_def, runtime_step_return] >>
  gen_tac >> PairCases_on `h` >>
  simp[Once compile_linear_fn_checks_def, INSERT_SUBSET, DISJ_IMP_THM, FORALL_AND_THM] >>
  rpt strip_tac >>
  once_rewrite_tac[comp_ignore_bind_def] >>
  once_rewrite_tac[INSERT_SING_UNION] >>
  irule runtime_region_partition_bind >> simp[DISJOINT_ALT] >>
  Cases_on `ALOOKUP exts h1` >> simp[runtime_step_return] >>
  irule runtime_region_selector_case >> simp[] >>
  drule alistTheory.ALOOKUP_MEM >> strip_tac >>
  qpat_x_assum `EVERY _ exts` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then drule >> rename1 `ALOOKUP exts h1 = SOME pkg` >> PairCases_on `pkg` >>
  simp[compile_external_fn_body_def] >> rpt strip_tac >>
  irule runtime_ignore >> simp[runtime_region_entry_checks] >>
  rpt strip_tac >> irule runtime_region_no_reserved >> simp[]
QED

Theorem runtime_region_external_entries[local]:
  !exts a s. compile_state_ok s /\
    ALL_DISTINCT (MAP FST exts) /\ set (MAP FST exts) SUBSET a /\
    (!k. k IN set (MAP FST exts) ==> label_external s k) /\
    EVERY (\(k,ce,args,cds,pay,nr,key,tr,vw,body,rt).
      !t. compile_state_ok t ==> peak_target_region_step w {} {} t
        (SND (compile_external_function_body ce args nr key tr vw body rt t))) exts ==>
    peak_target_region_step w a (set (MAP FST exts)) s
      (SND (compile_external_fn_bodies exts s))
Proof
  Induct >- simp[compile_external_fn_bodies_def, runtime_step_return] >>
  gen_tac >> PairCases_on `h` >>
  simp[Once compile_external_fn_bodies_def, compile_external_fn_body_def,
       INSERT_SUBSET, FORALL_AND_THM,
       DISJ_IMP_THM] >> rpt gen_tac >> strip_tac >>
  irule runtime_step_open_block >> simp[INSERT_SUBSET, DISJ_IMP_THM, FORALL_AND_THM] >>
  simp[DELETE_INSERT, DELETE_NON_ELEMENT_RWT] >> rpt strip_tac >>
  irule runtime_ignore >> simp[] >>
  conj_tac >- metis_tac[] >>
  irule runtime_ignore >> simp[runtime_region_entry_checks] >>
  rpt strip_tac >> irule runtime_region_no_reserved >> simp[]
QED

Theorem runtime_region_fallback_case[local]:
  compile_state_ok s /\
  (case fb of NONE => T | SOME (ce,pay,nr,nkey,tr,vw,fss,rt) =>
    !t. compile_state_ok t ==> peak_target_region_step w {} {} t
      (SND (compile_fallback_body ce pay nr nkey tr vw fss rt t))) ==>
  peak_target_region_step w a {} s
    (SND ((case fb of NONE => compile_empty_revert
          | SOME (ce,pay,nr,nkey,tr,vw,fss,rt) =>
              compile_fallback_body ce pay nr nkey tr vw fss rt) s))
Proof
  Cases_on `fb`
  >- (simp[stmtLoweringTheory.compile_empty_revert_def] >>
      runtime_region_tac [runtime_region_alloc_buffer]) >>
  PairCases_on `x` >> simp[] >> metis_tac[runtime_region_no_reserved]
QED

Theorem runtime_region_fallback_after[local]:
  k IN a /\ k NOTIN p /\ label_external s k /\
  peak_target_region_step w a p s (SND (m s)) /\
  (case fb of NONE => T | SOME (ce,pay,nr,nkey,tr,vw,fss,rt) =>
    !t. compile_state_ok t ==> peak_target_region_step w {} {} t
      (SND (compile_fallback_body ce pay nr nkey tr vw fss rt t))) ==>
  peak_target_region_step w a (k INSERT p) s
    (SND (comp_ignore_bind m
      (comp_ignore_bind (new_block k)
        (case fb of NONE => compile_empty_revert
         | SOME (ce,pay,nr,nkey,tr,vw,fss,rt) =>
              compile_fallback_body ce pay nr nkey tr vw fss rt)) s))
Proof
  strip_tac >> once_rewrite_tac[comp_ignore_bind_def] >>
  once_rewrite_tac[comp_bind_def] >> simp[pairTheory.UNCURRY] >>
  irule peak_target_region_step_compose >> qexists_tac `SND (m s)` >>
  conj_tac >- (irule runtime_step_mono >> qexistsl_tac [`a`,`p`] >> simp[SUBSET_DEF]) >>
  `compile_state_ok (SND (m s)) /\ label_external (SND (m s)) k` by
    (qmatch_goalsub_abbrev_tac `compile_state_ok t` >>
     fs[peak_target_region_step_def, peak_target_emit_step_def] >>
     drule block_labels_cs_extends >> disch_then (mp_tac o AP_TERM ``MEM (k:string)``) >>
     drule emitHelperPropsTheory.compiler_labels_future_antimono >>
     fs[label_external_def, bound_labels_def, all_blocks_def, MAP_APPEND,
        MAP_REVERSE, EVERY_MEM, SUBSET_DEF] >> metis_tac[]) >>
  irule runtime_step_mono >> qexistsl_tac [`a`, `{k}`] >> simp[SUBSET_DEF] >>
  irule runtime_step_open_block >> simp[] >>
  rpt strip_tac >> irule runtime_region_fallback_case >> simp[]
QED

Theorem runtime_region_ordinary_prefix[local]:
  compile_state_ok s /\
  ALL_DISTINCT (MAP FST exts) /\ set (MAP FST exts) SUBSET a /\
  (!k. MEM k (MAP FST exts) ==> label_external s k) /\
  MAP SND lsels = MAP FST exts /\
  EVERY (\(k,ce,args,cds,pay,nr,nkey,tr,vw,fss,rt).
    !t. compile_state_ok t ==> peak_target_region_step w {} {} t
      (SND (compile_external_function_body ce args nr nkey tr vw fss rt t))) exts /\
  (case fb of NONE => T | SOME (ce,pay,nr,nkey,tr,vw,fss,rt) =>
    !t. compile_state_ok t ==> peak_target_region_step w {} {} t
      (SND (compile_fallback_body ce pay nr nkey tr vw fss rt t))) ==>
  peak_target_region_step w a (set (MAP FST exts)) s
    (SND (comp_bind (fresh_label "fallback") (\k.
       comp_ignore_bind
         (do mid <- compile_linear_dispatch_prefix k;
             compile_linear_fn_checks mid lsels exts;
             emit_inst JMP [Label k] []
          od)
         (comp_ignore_bind (new_block k)
           (case fb of NONE => compile_empty_revert
            | SOME (ce,pay,nr,nkey,tr,vw,fss,rt) =>
                 compile_fallback_body ce pay nr nkey tr vw fss rt))) s))
Proof
  strip_tac >> irule runtime_step_fresh_bind >> simp[] >>
  rpt strip_tac >> irule runtime_region_fallback_after >> simp[] >>
  `!a' method t. a SUBSET a' /\ k IN a' /\ compile_state_ok t /\
     (!l. MEM l (MAP FST exts) ==> label_external t l) ==>
     peak_target_region_step w a' (set (MAP FST exts)) t
       (SND (comp_ignore_bind (compile_linear_fn_checks method lsels exts)
                               (emit_inst JMP [Label k] []) t))` by
    (rpt strip_tac >> irule (cj 3 peak_target_region_step_rules) >>
     simp[runtime_step_emit, peak_extend_window_targets_mk_inst] >>
     qpat_assum `MAP SND lsels = _` (SUBST1_TAC o SYM) >>
     irule runtime_region_linear_fn_checks >> simp[] >>
     fs[SUBSET_DEF] >> metis_tac[]) >>
  simp[compile_linear_dispatch_prefix_def] >>
  runtime_region_tac [DELETE_NON_ELEMENT_RWT, SUBSET_DEF] >> metis_tac[]
QED

Theorem runtime_ordinary_entry_region_cut[local]:
  compile_generate_runtime sels exts ints fb Linear 0 0 [] info
    (initial_compile_state lbl) = ((),fin) /\
  lbl NOTIN compiler_labels_future 0 /\
  ALL_DISTINCT (MAP FST exts) /\ set (MAP FST exts) SUBSET a /\
  (!k. MEM k (MAP FST exts) ==> label_external (initial_compile_state lbl) k) /\
  MAP (FST o SND) sels = MAP FST exts /\
  EVERY (\(k,ce,args,cds,pay,nr,nkey,tr,vw,fss,rt).
    !t. compile_state_ok t ==> peak_target_region_step w {} {} t
      (SND (compile_external_function_body ce args nr nkey tr vw fss rt t))) exts /\
  (case fb of NONE => T | SOME (ce,pay,nr,nkey,tr,vw,fss,rt) =>
    !t. compile_state_ok t ==> peak_target_region_step w {} {} t
      (SND (compile_fallback_body ce pay nr nkey tr vw fss rt t))) ==>
  ?mid r. peak_target_region_step w a (set (MAP FST exts)) (initial_compile_state lbl) mid /\
          compile_internal_fn_bodies ints mid = (r,fin)
Proof
  simp[fragFuelRuntimeTheory.compile_generate_runtime_linear_split] >> strip_tac >>
  qpat_x_assum `comp_ignore_bind _ _ _ = _` mp_tac >>
  once_rewrite_tac[comp_ignore_bind_def] >> once_rewrite_tac[comp_bind_def] >>
  simp[pairTheory.UNCURRY] >>
  strip_tac >> qmatch_asmsub_abbrev_tac `comp_bind _ _ mid` >>
  qexists_tac `mid` >> conj_tac
  >- (simp[Abbr `mid`] >> irule runtime_region_ordinary_prefix >>
      simp[compile_state_ok_def, initial_compile_state_def, bound_labels_def,
           DISJOINT_DEF, EXTENSION, MAP_MAP_o, combinTheory.o_DEF,
           pairTheory.LAMBDA_PROD] >>
      qpat_x_assum `MAP _ sels = _` (SUBST1_TAC o SYM) >>
      irule MAP_CONG >> simp[pairTheory.FORALL_PROD, combinTheory.o_DEF]) >>
  qpat_x_assum `comp_bind _ _ mid = _` mp_tac >>
  simp[comp_bind_def, comp_return_def, pairTheory.UNCURRY] >>
  Cases_on `compile_internal_fn_bodies ints mid` >> simp[]
QED

Theorem runtime_region_create_kwargs[local]:
  !specs ce a s. compile_state_ok s ==>
    peak_target_region_step w a {} s
      (SND (compile_create_kwarg_allocas ce specs s))
Proof
  Induct >> simp[compile_create_kwarg_allocas_def, runtime_step_return] >>
  gen_tac >> PairCases_on `h` >> simp[compile_create_kwarg_allocas_def] >>
  runtime_region_tac [runtime_region_alloc_buffer]
QED

Theorem runtime_region_store_bytestring[local]:
  compile_state_ok s ==>
  peak_target_region_step w a {} s (SND (compile_store_bytestring src dst s))
Proof
  simp[compile_store_bytestring_def, compile_bytestring_copy_len_def] >>
  runtime_region_tac []
QED

Theorem runtime_region_store_typed[local]:
  compile_state_ok s ==>
  peak_target_region_step w a {} s
    (SND (compile_store_memory_typed ce dst dt src st s))
Proof
  strip_tac >> irule runtime_region_no_reserved >>
  irule peak_target_region_step_from_open >> irule peak_copy_step_to_region_step >>
  Cases_on `compile_store_memory_typed ce dst dt src st s` >>
  simp[] >> metis_tac[peak_typed_copy_step]
QED

Theorem runtime_region_init_kwargs[local]:
  !vars ce off n hi a s.
    compile_state_ok s /\
    (!e ct t. MEM e (MAP (\(_,_,_,d). d) vars) /\ compile_state_ok t ==>
      peak_target_region_step w {} {} t (SND (compile_expr ce ct e t))) ==>
    peak_target_region_step w a {} s
      (SND (compile_init_kwargs ce vars off n hi s))
Proof
  Induct >- simp[compile_init_kwargs_def, runtime_step_return] >>
  gen_tac >> PairCases_on `h` >>
  simp[Once compile_init_kwargs_def, DISJ_IMP_THM, FORALL_AND_THM] >>
  rpt gen_tac >> strip_tac >> IF_CASES_TAC
  >- runtime_region_tac [runtime_region_abi_helpers, runtime_region_calldata_decode] >>
  irule runtime_bind >> simp[] >> conj_tac
  >- (rpt strip_tac >> irule runtime_ignore >> simp[] >>
      runtime_region_tac [runtime_region_store_bytestring, runtime_region_store_typed]) >>
  simp[exprLoweringTheory.lower_value_def] >> irule runtime_step_bind_result >>
  simp[] >> reverse conj_tac >- (irule runtime_region_no_reserved >> simp[]) >>
  Cases_on `compile_expr ce h2 h3 s` >> simp[] >> strip_tac >>
  rename1 `compile_expr ce h2 h3 s = (vv,eval_st)` >>
  Cases_on `vv` >> simp[exprLoweringTheory.unwrap_value_def, runtime_step_return] >>
  rename1 `compile_expr ce h2 h3 s = (LocatedValue ty p,eval_st)` >>
  IF_CASES_TAC
  >- runtime_region_tac [oneline compile_ptr_load_def, compile_imm_load_word_def] >>
  (let
     fun word_copy loc =
       rename1 `peak_target_region_step _ _ {} st
         (SND (compile_word_copy_loop_base p.ptr_operand buf.buf_operand _ _ LocMemory F NONE st))` >>
       irule runtime_region_no_reserved >> irule peak_target_region_step_from_open >>
       irule peak_copy_step_to_region_step >>
       Cases_on `compile_word_copy_loop_base p.ptr_operand buf.buf_operand
         (Lit (n2w ((type_memory_bytes ce ty + 31) DIV 32))) ^loc LocMemory F NONE st` >>
       simp[] >> metis_tac[peak_extend_word_copy_step]
   in
     (Cases_on `p.ptr_location` >>
      simp[compile_ensure_in_memory_def, runtime_step_return] >>
      runtime_region_tac [runtime_region_alloc_buffer, compile_storage_to_memory_def,
        compile_transient_to_memory_def, compile_word_copy_loop_def,
        compile_word_copy_loop_op_def])
     >- word_copy ``LocStorage`` >- word_copy ``LocTransient``
   end) >>
  suspend "immutable_default"
QED

Resume runtime_region_init_kwargs[immutable_default]:
  (* An immutable copy appends ordinary instructions to the current block. *)
  rename1 `peak_target_region_step _ _ {} t'
    (SND (compile_imm_copy_to_memory _ _ p.ptr_operand x.buf_operand _ 0 t'))` >>
  `!op off u. (SND (compile_lit_byte_offset op off u)).cs_next_label = u.cs_next_label` by
    (Cases >> rpt gen_tac >> Cases_on `off = 0` >>
     simp[compile_lit_byte_offset_def, comp_return_def, loweringShapeRulesTheory.emit_op_eq]) >>
  `!op u. (SND (compile_imm_load_word ce.ce_is_ctor ce.ce_imm_alloca op u)).cs_next_label =
          u.cs_next_label` by
    (Cases_on `ce.ce_is_ctor` >> Cases_on `ce.ce_imm_alloca` >>
     simp[compile_imm_load_word_def, comp_bind_def, loweringShapeRulesTheory.emit_op_eq]) >>
  `!k off u. (SND (compile_imm_copy_to_memory ce.ce_is_ctor ce.ce_imm_alloca
                        p.ptr_operand x.buf_operand k off u)).cs_next_label = u.cs_next_label` by
    (Induct >> simp[compile_imm_copy_to_memory_def, comp_return_def, comp_bind_def,
                    comp_ignore_bind_def, pairTheory.UNCURRY,
                    loweringShapeRulesTheory.emit_void_eq]) >>
  qabbrev_tac `words = (type_memory_bytes ce ty + 31) DIV 32` >>
  Cases_on `compile_imm_copy_to_memory ce.ce_is_ctor ce.ce_imm_alloca
                p.ptr_operand x.buf_operand words 0 t'` >>
  rename1 `compile_imm_copy_to_memory _ _ _ _ _ _ t' = (u,fin)` >>
  Cases_on `u` >>
  `fin.cs_next_label = t'.cs_next_label` by metis_tac[pairTheory.SND] >>
  `same_blocks t' fin /\ ?code. fin.cs_current_insts = t'.cs_current_insts ++ code /\
      EVERY (\i. MEM i.inst_opcode [ADD; ILOAD; DLOAD; MSTORE]) code` by
    (Cases_on `ce.ce_is_ctor` >> fs[]
     >- (drule exprSimCopyTheory.code_ctor_copy_insts >> simp[EVERY_MEM] >> metis_tac[]) >>
     drule exprSimCopyTheory.code_copy_insts >> simp[EVERY_MEM] >> metis_tac[]) >>
  simp[] >> irule (el 5 (CONJUNCTS peak_target_region_step_rules)) >>
  `added_insts t' fin = code /\ added_labels t' fin = []` by
    fs[same_blocks_def, added_insts_def, added_labels_def, all_blocks_def,
       state_insts_def, DROP_APPEND] >>
  `cs_extends t' fin` by
    (irule cs_extends_same_block >> fs[same_blocks_def]) >>
  `compile_state_ok fin` by fs[same_blocks_def, compile_state_ok_def, bound_labels_def] >>
  `!i. MEM i code ==>
       i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP /\ extend_window_targets i = []` by
    (rpt gen_tac >> disch_tac >> qpat_x_assum `EVERY _ code` mp_tac >>
     simp[EVERY_MEM] >> disch_then (qspec_then `i` mp_tac) >>
     simp[] >> strip_tac >> simp[extend_window_targets_def]) >>
  simp[peak_target_emit_step_def, EVERY_MEM]
QED

Finalise runtime_region_init_kwargs[local]

Theorem runtime_region_entry_kwargs[local]:
  compile_state_ok s /\ k IN a /\
  (!e ct t. MEM e (MAP (\(_,_,_,d). d) vars) /\ compile_state_ok t ==>
    peak_target_region_step w {} {} t (SND (compile_expr ce ct e t))) ==>
  peak_target_region_step w a {} s
    (SND (compile_entry_point_kwargs ce vars off n k s))
Proof
  simp[compile_entry_point_kwargs_def] >>
  runtime_region_tac [runtime_region_init_kwargs]
QED

Theorem runtime_region_group_entries[local]:
  !entries a s. compile_state_ok s /\ common.ec_common_label IN a /\
    ALL_DISTINCT (MAP (\(_,k,_,_). k) entries) /\
    set (MAP (\(_,k,_,_). k) entries) SUBSET a /\
    (!k. MEM k (MAP (\(_,l,_,_). l) entries) ==> label_external s k) /\
    (!e ct t. MEM e (MAP (\(_,_,_,d). d) vars) /\ compile_state_ok t ==>
      peak_target_region_step w {} {} t (SND (compile_expr common.ec_env ct e t))) ==>
    peak_target_region_step w a (set (MAP (\(_,k,_,_). k) entries)) s
      (SND (compile_group_entries method entries common vars off s))
Proof
  Induct >- simp[compile_group_entries_def, runtime_step_return] >>
  gen_tac >> PairCases_on `h` >>
  simp[Once compile_group_entries_def, INSERT_SUBSET, DISJ_IMP_THM, FORALL_AND_THM] >>
  rpt strip_tac >> once_rewrite_tac[comp_ignore_bind_def] >>
  once_rewrite_tac[INSERT_SING_UNION] >>
  irule runtime_region_partition_bind >> simp[DISJOINT_ALT] >>
  irule runtime_region_selector_case >> simp[] >> rpt strip_tac >>
  irule runtime_ignore >> simp[runtime_region_entry_checks, runtime_region_entry_kwargs]
QED

Theorem runtime_snd_bind_return[local]:
  SND (comp_bind m (\x. comp_return (f x)) s) = SND (m s)
Proof
  simp[comp_bind_def, comp_return_def, pairTheory.UNCURRY]
QED

(* The first list records labels opened by dispatch. The second records
   labels opened by the deferred common bodies. *)
Theorem runtime_region_external_groups[local]:
  !groups rows method a s.
    compile_state_ok s /\
    LIST_REL (\g row. case g of
      ExternalSingle (sel,k,z) (lbl,ce,args,cds,pay,nr,key,tr,vw,fss,rt) =>
        FST row = [k] /\
        (!t. compile_state_ok t ==> peak_target_region_step w {} {} t
          (SND (compile_external_function_body ce args nr key tr vw fss rt t)))
    | ExternalDefaults common entries specs off =>
        FST row = MAP (\(_,k,_,_). k) entries /\ common.ec_common_label IN a /\
        (!e ct t. MEM e (MAP (\(_,_,d). d) specs) /\ compile_state_ok t ==>
          peak_target_region_step w {} {} t (SND (compile_expr common.ec_env ct e t)))) groups rows /\
    ALL_DISTINCT (FLAT (MAP FST rows)) /\ set (FLAT (MAP FST rows)) SUBSET a /\
    (!k. MEM k (FLAT (MAP FST rows)) ==> label_external s k) ==>
    peak_target_region_step w a (set (FLAT (MAP FST rows))) s
      (SND (compile_external_groups method groups s))
Proof
  Induct >- (Cases >> simp[compile_external_groups_def, runtime_step_return]) >>
  gen_tac >> Cases >> simp[] >>
  Cases_on `h` >> rename1 `LIST_REL _ groups rows` >>
  simp[LIST_TO_SET_APPEND, ALL_DISTINCT_APPEND, UNION_SUBSET] >>
  rpt gen_tac >> strip_tac
  >- (rename1 `ExternalSingle sel pkg` >> PairCases_on `sel` >> PairCases_on `pkg` >>
      gvs[compile_external_groups_def, INSERT_SUBSET, DISJ_IMP_THM, FORALL_AND_THM] >>
      once_rewrite_tac[comp_ignore_bind_def, INSERT_SING_UNION] >>
      irule runtime_region_partition_bind >> simp[DISJOINT_ALT] >>
      irule runtime_region_selector_case >> simp[compile_external_fn_body_def] >>
      rpt strip_tac >> irule runtime_ignore >> simp[runtime_region_entry_checks] >>
      rpt strip_tac >> irule runtime_region_no_reserved >> simp[]) >>
  simp[compile_external_groups_def] >>
  irule runtime_step_bind_result >> simp[runtime_region_create_kwargs, MEM_APPEND] >>
  conj_tac >- metis_tac[] >>
  strip_tac >> once_rewrite_tac[comp_ignore_bind_def] >>
  irule runtime_region_partition_bind >>
  simp[MEM_APPEND, DISJOINT_ALT, runtime_snd_bind_return] >>
  irule runtime_region_group_entries >>
  simp[runtimePeakMemoryModuleTheory.dalloca_windows_kwarg_alloca_defaults] >>
  metis_tac[]
QED

Theorem runtime_region_group_jobs_result[local]:
  !groups rows method s.
    LIST_REL (\g row. case g of
      ExternalSingle sel pkg => SND row = []
    | ExternalDefaults common entries specs off =>
        SND row = [common.ec_common_label] /\
        !vars. P (ExternalCommonJob common vars) common.ec_common_label) groups rows ==>
    LIST_REL P (FST (compile_external_groups method groups s)) (FLAT (MAP SND rows))
Proof
  Induct >- (Cases >> simp[compile_external_groups_def, comp_return_def]) >>
  gen_tac >> Cases >> simp[] >> Cases_on `h`
  >- (rename1 `ExternalSingle sel pkg` >> PairCases_on `sel` >> PairCases_on `pkg` >>
      simp[compile_external_groups_def, comp_ignore_bind_def, comp_bind_def,
           comp_return_def, pairTheory.UNCURRY]) >>
  simp[compile_external_groups_def, comp_ignore_bind_def, comp_bind_def,
       comp_return_def, pairTheory.UNCURRY]
QED

Theorem runtime_region_dispatch_jobs_result[local]:
  LIST_REL (\g row. case g of
    ExternalSingle sel pkg => SND row = []
  | ExternalDefaults common entries specs off =>
      SND row = [common.ec_common_label] /\
      !vars. P (ExternalCommonJob common vars) common.ec_common_label) groups rows ==>
  LIST_REL P (FST (compile_group_dispatch_linear groups fb s)) (FLAT (MAP SND rows))
Proof
  simp[compile_group_dispatch_linear_def, comp_ignore_bind_def, comp_bind_def,
       comp_return_def, pairTheory.UNCURRY] >>
  metis_tac[runtime_region_group_jobs_result]
QED

Theorem runtime_region_group_dispatch[local]:
  compile_state_ok s /\ fb IN a /\ (!k. k IN p ==> label_external s k) /\
  (!a' method t. a SUBSET a' /\ compile_state_ok t /\
    (!k. k IN p ==> label_external t k) ==>
    peak_target_region_step w a' p t (SND (compile_external_groups method groups t))) ==>
  peak_target_region_step w a p s (SND (compile_group_dispatch_linear groups fb s))
Proof
  strip_tac >>
  `!a' method t. a SUBSET a' /\ compile_state_ok t /\
      (!k. k IN p ==> label_external t k) ==>
      peak_target_region_step w a' p t
        (SND (comp_bind (compile_external_groups method groups) (\jobs.
          comp_ignore_bind (emit_inst JMP [Label fb] []) (comp_return jobs)) t))` by
    (rpt strip_tac >> `fb IN a'` by fs[SUBSET_DEF] >>
     irule (cj 2 peak_target_region_step_rules) >> simp[] >>
     rpt strip_tac >> irule (cj 3 peak_target_region_step_rules) >>
     simp[runtime_step_emit, runtime_step_return, peak_extend_window_targets_mk_inst]) >>
  simp[compile_group_dispatch_linear_def, compile_linear_dispatch_prefix_def] >>
  runtime_region_tac [DELETE_NON_ELEMENT_RWT, SUBSET_DEF] >> metis_tac[]
QED

Theorem runtime_region_compile_jobs[local]:
  !jobs ls a s.
    compile_state_ok s /\ ALL_DISTINCT ls /\ set ls SUBSET a /\
    (!k. MEM k ls ==> label_external s k) /\
    LIST_REL (\job l. case job of
      ExternalLegacyJob (k,ce,args,cds,pay,nr,key,trans,view,fbody,rt) =>
        k = l /\ (!t. compile_state_ok t ==> peak_target_region_step w {} {} t
          (SND (compile_external_function_body ce args nr key trans view fbody rt t)))
    | ExternalCommonJob c vars =>
        c.ec_common_label = l /\ (!t. compile_state_ok t ==>
          peak_target_region_step w {} {} t (SND (compile_common_function_body
            c.ec_env c.ec_pos_args vars c.ec_nonreentrant c.ec_nkey
            c.ec_transient c.ec_view c.ec_body c.ec_return t)))) jobs ls ==>
    peak_target_region_step w a (set ls) s (SND (compile_external_jobs jobs s))
Proof
  Induct >- (Cases >> simp[compile_external_jobs_def, runtime_step_return]) >>
  gen_tac >> Cases >> simp[] >> Cases_on `h`
  >- (rename1 `ExternalLegacyJob pkg` >> PairCases_on `pkg` >>
      simp[Once compile_external_jobs_def, INSERT_SUBSET, DISJ_IMP_THM, FORALL_AND_THM] >>
      rpt strip_tac >> once_rewrite_tac[comp_ignore_bind_def] >>
      once_rewrite_tac[INSERT_SING_UNION] >>
      irule runtime_region_partition_bind >> simp[DISJOINT_ALT] >>
      match_mp_tac (SIMP_RULE (srw_ss()) []
        (Q.SPEC `[(k,ce,args,cds,pay,nr,key,trans,view,fbody,rt)]`
          runtime_region_external_entries)) >> simp[]) >>
  simp[Once compile_external_jobs_def, INSERT_SUBSET, DISJ_IMP_THM, FORALL_AND_THM] >>
  rpt strip_tac >> irule runtime_step_open_block >>
  simp[INSERT_SUBSET, DISJ_IMP_THM, FORALL_AND_THM, DELETE_INSERT, DELETE_NON_ELEMENT_RWT] >>
  rpt strip_tac >> irule runtime_ignore >> simp[runtime_region_no_reserved] >>
  fs[] >> metis_tac[]
QED

Theorem runtime_region_grouped_prefix[local]:
  compile_state_ok s /\ DISJOINT p q /\ q SUBSET a /\
  (!k. k IN p UNION q ==> label_external s k) /\
  (!b k t. a SUBSET b /\ k IN b /\ compile_state_ok t /\
    (!l. l IN p ==> label_external t l) ==>
    peak_target_region_step w b p t (SND (compile_group_dispatch_linear groups k t))) /\
  (!b k t u. a SUBSET b /\ compile_state_ok u /\
    (!l. l IN q ==> label_external u l) ==>
    peak_target_region_step w b q u
      (SND (compile_external_jobs (FST (compile_group_dispatch_linear groups k t)) u))) /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,trans,view,fbody,rt) =>
    !t. compile_state_ok t ==> peak_target_region_step w {} {} t
      (SND (compile_fallback_body ce pay nr key trans view fbody rt t))) ==>
  peak_target_region_step w a (p UNION q) s
    (SND (comp_bind (fresh_label "fallback") (\k.
       comp_bind (compile_group_dispatch_linear groups k) (\jobs.
         comp_ignore_bind (compile_external_jobs jobs)
           (comp_ignore_bind (new_block k)
             (case fb of NONE => compile_empty_revert
              | SOME (ce,pay,nr,key,trans,view,fbody,rt) =>
                   compile_fallback_body ce pay nr key trans view fbody rt)))) s))
Proof
  strip_tac >> irule runtime_step_fresh_bind >> simp[] >>
  rpt strip_tac >>
  `k INSERT (p UNION q) = p UNION (k INSERT q)` by (simp[EXTENSION] >> metis_tac[]) >>
  pop_assum SUBST1_TAC >> irule runtime_region_partition_bind >>
  simp[DISJOINT_ALT, SUBSET_DEF, DISJ_IMP_THM, FORALL_AND_THM] >>
  strip_tac >> irule runtime_region_fallback_after >> simp[] >>
  first_x_assum irule >> simp[SUBSET_DEF]
QED

Theorem runtime_list_rel_every[local]:
  !xs ys. LIST_REL R xs ys /\ EVERY P xs /\ EVERY V ys /\
    (!x y. R x y /\ P x /\ V y ==> Q x y) ==> LIST_REL Q xs ys
Proof
  Induct >> Cases_on `ys` >> simp[] >> metis_tac[]
QED

Theorem runtime_grouped_entry_region_cut[local]:
  compile_generate_grouped_runtime groups ints fb (initial_compile_state lbl) = ((),fin) /\
  lbl NOTIN compiler_labels_future 0 /\
  LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = ([k],[])
    | ExternalDefaults common entries specs off =>
        row = (MAP (\(_,k,_,_). k) entries, [common.ec_common_label])) groups rows /\
  ALL_DISTINCT (FLAT (MAP FST rows) ++ FLAT (MAP SND rows)) /\
  set (FLAT (MAP FST rows) ++ FLAT (MAP SND rows)) SUBSET a /\
  (!k. MEM k (FLAT (MAP FST rows) ++ FLAT (MAP SND rows)) ==>
    label_external (initial_compile_state lbl) k) /\
  EVERY (\g. case g of
    ExternalSingle sel (k,ce,args,cds,pay,nr,key,trans,view,fbody,rt) =>
      ce.ce_ctor_exit_label = NONE /\
      (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
        peak_target_region_step w {} {} st (SND (compile_stmts env NoLoop ty fbody st)))
  | ExternalDefaults common entries specs offset =>
      common.ec_env.ce_ctor_exit_label = NONE /\
      (!env ty st. env.ce_func_defaults = common.ec_env.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
        peak_target_region_step w {} {} st (SND (compile_stmts env NoLoop ty common.ec_body st))) /\
      (!e ct st. MEM e (MAP (\(_,_,d). d) specs) /\ compile_state_ok st ==>
        peak_target_region_step w {} {} st (SND (compile_expr common.ec_env ct e st)))) groups /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,trans,view,fbody,rt) =>
    !t. compile_state_ok t ==> peak_target_region_step w {} {} t
      (SND (compile_fallback_body ce pay nr key trans view fbody rt t))) ==>
  ?mid r. peak_target_region_step w a (set (FLAT (MAP FST rows) ++ FLAT (MAP SND rows)))
            (initial_compile_state lbl) mid /\
          compile_internal_fn_bodies ints mid = (r,fin)
Proof
  simp[fragFuelRuntimeTheory.compile_generate_grouped_runtime_split] >> strip_tac >>
  qpat_x_assum `comp_ignore_bind _ _ _ = _` mp_tac >>
  once_rewrite_tac[comp_ignore_bind_def] >> once_rewrite_tac[comp_bind_def] >>
  simp[pairTheory.UNCURRY] >>
  strip_tac >> qmatch_asmsub_abbrev_tac `comp_bind _ _ mid` >>
  qexists_tac `mid` >> reverse conj_tac
  >- (qpat_x_assum `comp_bind _ _ mid = _` mp_tac >>
      simp[comp_bind_def, comp_return_def, pairTheory.UNCURRY] >>
      Cases_on `compile_internal_fn_bodies ints mid` >> simp[]) >>
  `compile_state_ok (initial_compile_state lbl)` by
    simp[compile_state_ok_def, initial_compile_state_def, bound_labels_def, DISJOINT_ALT] >>
  simp[Abbr `mid`, LIST_TO_SET_APPEND] >> irule runtime_region_grouped_prefix >>
  fs[ALL_DISTINCT_APPEND, UNION_SUBSET, DISJOINT_ALT, DISJ_IMP_THM, FORALL_AND_THM] >>
  `EVERY (\row. set (SND row) SUBSET a) rows` by
    (qpat_x_assum `set (FLAT (MAP SND rows)) SUBSET a` mp_tac >>
     simp[SUBSET_DEF, EVERY_MEM, MEM_MAP, MEM_FLAT] >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >> irule runtime_region_compile_jobs >> simp[] >>
      conj_tac >- metis_tac[SUBSET_TRANS] >>
      irule runtime_region_dispatch_jobs_result >>
      drule (REWRITE_RULE [GSYM AND_IMP_INTRO] runtime_list_rel_every) >>
      disch_then drule >> disch_then drule >> disch_then irule >>
      qx_gen_tac `g` >> namedCases_on `g` ["sel pkg", "common entries specs off"] >> simp[]
      >- (PairCases_on `sel` >> simp[]) >>
      metis_tac[runtime_region_common_body]) >>
  rpt strip_tac >> irule runtime_region_group_dispatch >> simp[] >>
  rpt strip_tac >> irule runtime_region_external_groups >> simp[] >>
  conj_tac >- metis_tac[SUBSET_TRANS] >>
  drule (REWRITE_RULE [GSYM AND_IMP_INTRO] runtime_list_rel_every) >>
  disch_then drule >> disch_then drule >> disch_then irule >>
  qx_gen_tac `g` >> namedCases_on `g` ["sel pkg", "common entries specs off"] >> simp[]
  >- (PairCases_on `sel` >> PairCases_on `pkg` >> simp[] >>
      metis_tac[runtime_region_external_body]) >>
  rpt strip_tac >> fs[SUBSET_DEF] >> metis_tac[]
QED

(* The instruction indices and the intervening code do not change when a
   restore witness is restricted. Cross-block witnesses also need a head test. *)
Theorem runtime_restore_restrict[local]:
  extend_restore_ok blocks b0 i mids bk r /\
  (!bb. MEM bb seg ==> MEM bb blocks) /\
  MEM b0 seg /\ MEM bk seg /\ EVERY (\bb. MEM bb seg) mids /\
  (b0 <> bk ==> ~MEM (HD seg) (bk::mids)) ==>
  extend_restore_ok seg b0 i mids bk r
Proof
  simp[loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM] >>
  Cases_on `b0 = bk` >> strip_tac >> fs[] >> metis_tac[]
QED

Theorem runtime_region_slice_restore[local]:
  compile_state_ok a /\ all_blocks b = REVERSE a.cs_blocks ++ seg /\
  (HD seg).bb_label = a.cs_current_bb /\
  MEM b0 seg /\ peak_restore_region a b b0 i mids bk r ==>
  extend_restore_ok seg b0 i mids bk r
Proof
  strip_tac >> fs[peak_restore_region_def] >>
  drule (REWRITE_RULE [GSYM AND_IMP_INTRO] runtime_restore_restrict) >>
  disch_then (qspec_then `seg` mp_tac) >> simp[] >>
  (disch_then irule) >> simp[] >>
  Cases_on `b0 = bk`
  >- (gvs[extend_restore_ok_def, LET_THM]) >>
  fs[] >>
  `a.cs_current_bb NOTIN compiler_labels_future a.cs_next_label` by
    fs[compile_state_ok_def, bound_labels_def, DISJOINT_ALT] >>
  `EVERY (\bb. MEM bb (all_blocks b)) (bk::mids)` by
    fs[loweringCallBudgetHistoryTheory.extend_restore_ok_def] >>
  `!bb. MEM bb (bk::mids) ==> MEM bb seg /\ bb <> HD seg` by
    (gen_tac >> strip_tac >>
     `bb.bb_label IN compiler_labels_future a.cs_next_label` by
       (fs[EVERY_MEM] >> metis_tac[]) >>
     `~MEM bb a.cs_blocks` by
       (strip_tac >>
        fs[compile_state_ok_def, bound_labels_def, DISJOINT_ALT, MEM_MAP] >>
        metis_tac[]) >>
     qpat_assum `all_blocks b = _` (fn th => fs[th, EVERY_MEM, MEM_APPEND]) >>
     metis_tac[]) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem runtime_region_slice_position[local]:
  a.cs_current_insts = [] /\ compile_state_ok b /\
  all_blocks b = REVERSE a.cs_blocks ++ seg /\ j < LENGTH bb.bb_instructions ==>
  (peak_new_position a b bb j <=> MEM bb seg)
Proof
  strip_tac >>
  `!q. MEM q seg ==> ~MEM q a.cs_blocks` by
    (`ALL_DISTINCT (MAP (\q. q.bb_label) (all_blocks b))` by
       (qpat_x_assum `all_blocks b = _` kall_tac >>
        fs[compile_state_ok_def, all_blocks_def, MAP_APPEND, MAP_REVERSE,
           ALL_DISTINCT_APPEND]) >>
     qpat_assum `all_blocks b = _` (fn th => fs[th, MAP_APPEND,
       ALL_DISTINCT_APPEND, MEM_MAP]) >> metis_tac[]) >>
  simp[peak_new_position_def, all_blocks_def, MEM_APPEND] >>
  `bb <> <|bb_label := a.cs_current_bb; bb_instructions := []|>` by
    (strip_tac >> gvs[]) >>
  metis_tac[]
QED

Theorem runtime_region_step_slice_windows:
  compile_state_ok a /\ a.cs_current_insts = [] /\
  peak_target_region_step window allowed binds a b /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future a.cs_next_label)
          (extend_window_targets i)) (state_insts a) /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) /\
  all_blocks b = REVERSE a.cs_blocks ++ seg /\ seg <> [] /\
  (HD seg).bb_label = a.cs_current_bb ==>
  !fn. fn.fn_blocks = seg ==> function_dalloca_windows window fn
Proof
  strip_tac >> fs[peak_target_region_step_def] >>
  `compile_state_ok b` by fs[peak_target_emit_step_def] >>
  simp[function_dalloca_windows_def] >> gen_tac >> disch_tac >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `peak_new_position a b bb j` by metis_tac[runtime_region_slice_position] >>
      qpat_x_assum `!x i. peak_new_position a b x i /\
                     (EL i x.bb_instructions).inst_opcode = DALLOCA ==> _`
        (qspecl_then [`bb`, `j`] mp_tac) >>
      simp[dalloca_region_at_def, peak_local_window_def] >>
      metis_tac[runtime_region_slice_restore]) >>
  rpt gen_tac >> strip_tac >>
  `peak_new_position a b bk r` by metis_tac[runtime_region_slice_position] >>
  qpat_x_assum `!x i. peak_new_position a b x i /\
                   (EL i x.bb_instructions).inst_opcode = SETFMP ==> _`
    (qspecl_then [`bk`, `r`] mp_tac) >> simp[] >> strip_tac >>
  `MEM b0 seg` by
    (qpat_assum `all_blocks b = _` (fn th => fs[peak_new_position_def, th]) >>
     metis_tac[all_blocks_def, MEM_APPEND, MEM_REVERSE]) >>
  metis_tac[runtime_region_slice_restore]
QED

Definition function_decode_windows_def:
  function_decode_windows fn <=>
    !closing r. MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
      (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
      ?opening i mids. extend_restore_ok fn.fn_blocks opening i mids closing r /\
        extend_decode_window_ok fn opening i mids closing r
End

Theorem runtime_ordered_restore[local]:
  extend_restore_ok blocks opening j mids closing r ==>
  extend_restore_ok (order_abi_encode_blocks blocks) opening j mids closing r
Proof
  simp[extend_restore_ok_def, LET_THM,
       order_abi_encode_blocks_mem, order_abi_encode_blocks_entry]
QED

Triviality runtime_ordered_segment_insts:
  a.cs_current_insts = [] /\ all_blocks b = REVERSE a.cs_blocks ++ seg /\
  fn.fn_blocks = order_abi_encode_blocks seg ==>
  !i. MEM i (fn_insts fn) <=> MEM i (added_insts a b)
Proof
  strip_tac >>
  `state_insts a = FLAT (MAP (\bb. bb.bb_instructions) (REVERSE a.cs_blocks))` by
    simp[state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND] >>
  simp[fn_insts_def, fn_insts_blocks_flat, added_insts_def, state_insts_def,
       MAP_APPEND, FLAT_APPEND, rich_listTheory.DROP_LENGTH_APPEND, MEM_FLAT, MEM_MAP] >>
  metis_tac[order_abi_encode_blocks_mem]
QED

Theorem runtime_decode_region_slice_windows:
  compile_state_ok a /\ a.cs_current_insts = [] /\
  peak_decode_region_step [] allowed a b /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future a.cs_next_label)
    (extend_window_targets i)) (state_insts a) /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) /\
  all_blocks b = REVERSE a.cs_blocks ++ seg /\ seg <> [] /\
  (HD seg).bb_label = a.cs_current_bb /\ fn.fn_blocks = order_abi_encode_blocks seg ==>
  function_decode_windows fn
Proof
  strip_tac >>
  drule_all runtime_ordered_segment_insts >> strip_tac >>
  `compile_state_ok b` by fs[peak_decode_region_step_def, peak_target_emit_step_def] >>
  simp[function_decode_windows_def] >> rpt gen_tac >> strip_tac >>
  `peak_new_position a b closing r` by metis_tac[runtime_region_slice_position, order_abi_encode_blocks_mem] >>
  fs[peak_decode_region_step_def] >>
  qpat_x_assum `!closing r. peak_new_position a b closing r /\ _ ==> _`
    (qspecl_then [`closing`, `r`] mp_tac) >> simp[] >> strip_tac >>
  `j < LENGTH opening.bb_instructions` by fs[peak_new_position_def] >>
  `MEM opening seg` by metis_tac[runtime_region_slice_position, order_abi_encode_blocks_mem] >>
  `extend_restore_ok fn.fn_blocks opening j mids closing r` by
    metis_tac[runtime_region_slice_restore, runtime_ordered_restore] >>
  qexistsl_tac [`opening`, `j`, `mids`] >> gvs[] >>
  irule extend_decode_window_from_slices >> simp[] >>
  `EVERY (extend_copy_asserts (pointer_derived_vars fn {root}))
    (extend_copy_window_slices opening j mids closing r)` suffices_by
    simp[extend_copy_window_slices_def] >>
  irule extend_copy_window_frame_asserts >> conj_tac
  >- metis_tac[extend_copy_window_slices_mem, order_abi_encode_blocks_mem] >>
  qexistsl_tac [`a`, `b`] >> simp[]
QED

Theorem runtime_future_label_prefix:
  k IN compiler_labels_future n ==> isPREFIX "@" k
Proof
  simp[compiler_labels_future_def] >> strip_tac >> gvs[fresh_label_output_def]
QED

Theorem runtime_scope_region_slice:
  compile_state_ok a /\ a.cs_current_insts = [] /\
  peak_scope_step allowed a b /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future a.cs_next_label)
    (extend_window_targets i)) (state_insts a) /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) /\
  all_blocks b = REVERSE a.cs_blocks ++ seg /\ seg <> [] /\
  (HD seg).bb_label = a.cs_current_bb /\ fn.fn_blocks = order_abi_encode_blocks seg /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
  ?opening j mids root ready.
    extend_restore_ok fn.fn_blocks opening j mids closing r /\
    extend_decode_window_ok fn opening j mids closing r /\
    inl_restore_confined fn opening j mids closing r /\
    (EL j opening.bb_instructions).inst_outputs = [root] /\
    cs_extends a ready /\ opening.bb_label = ready.cs_current_bb /\
    TAKE j opening.bb_instructions = ready.cs_current_insts /\
    shape_base_state ready /\
    (!v. v IN pointer_derived_vars fn {root} ==> ~not_fresh_at ready v) /\
    (ALL_DISTINCT (fn_labels fn) /\ fn_inst_ids_distinct fn ==>
      inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {root}))
Proof
  strip_tac >>
  `compile_state_ok b` by fs[peak_scope_step_def, peak_target_emit_step_def] >>
  `peak_new_position a b closing r` by metis_tac[runtime_region_slice_position, order_abi_encode_blocks_mem] >>
  qpat_x_assum `peak_scope_step _ _ _` mp_tac >>
  simp[peak_scope_step_def] >> strip_tac >>
  qpat_x_assum `!c k. peak_new_position _ _ c k /\ _ ==> _`
    (qspecl_then [`closing`,`r`] mp_tac) >> simp[] >>
  simp[peak_scoped_restore_def] >> strip_tac >>
  rename1 `peak_restore_region a b opening j mids closing r` >>
  `j < LENGTH opening.bb_instructions` by fs[peak_new_position_def] >>
  `MEM opening seg` by metis_tac[runtime_region_slice_position, order_abi_encode_blocks_mem] >>
  `extend_restore_ok fn.fn_blocks opening j mids closing r` by
    metis_tac[runtime_region_slice_restore, runtime_ordered_restore] >>
  `!i. MEM i (fn_insts fn) ==> MEM i (state_insts b)` by
    (simp[fn_insts_def, fn_insts_blocks_flat, state_insts_def, MAP_APPEND, FLAT_APPEND,
          MEM_FLAT, MEM_MAP] >> metis_tac[order_abi_encode_blocks_mem]) >>
  `inl_restore_confined fn opening j mids closing r /\
    pointer_derived_vars fn {root} SUBSET
      {w | ~not_fresh_at ready w /\ not_fresh_at restored w}` by
    (irule extend_window_confined_from_emitted_slice >> simp[] >>
     metis_tac[]) >>
  `extend_decode_window_ok fn opening j mids closing r` by
    (irule extend_window_decode_from_emitted_slice >> simp[] >>
     qexistsl_tac [`ready`,`restored`] >> simp[]) >>
  `!v. v IN pointer_derived_vars fn {root} ==> ~not_fresh_at ready v` by
    fs[SUBSET_DEF] >>
  `ALL_DISTINCT (fn_labels fn) /\ fn_inst_ids_distinct fn ==>
    inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {root})` by
    (strip_tac >>
     qpat_x_assum `peak_window_assignment _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [peak_window_assignment_def]) >>
     irule extend_window_local_assignment_redefined >> simp[] >>
     qexistsl_tac [`j`,`not_fresh_at ready`,`labels`,`mids`,`opening`] >>
     simp[] >> metis_tac[]) >>
  qexistsl_tac [`opening`,`j`,`mids`,`root`,`ready`] >>
  simp[] >> metis_tac[]
QED

(* Opening a delimiter seals the entire previous stream.  Certify the
   new segment at its own cut, before opening the next delimiter. *)
Theorem runtime_internal_certified_segment[local]:
  !mid lbl old start window m r fin cert segment_ok P.
  compile_state_ok mid /\ P start /\ label_external mid lbl /\
  EVERY (\i. EVERY (\k. k NOTIN compiler_labels_future mid.cs_next_label)
          (extend_window_targets i)) (state_insts mid) /\
  new_block lbl mid = (old,start) /\
  (!s. compile_state_ok s /\ P s /\ s.cs_current_bb = lbl ==>
    peak_target_region_step window {} {} s (SND (m s)) /\ cert s (SND (m s)) /\
    P (SND (m s))) /\
  m start = (r,fin) /\
  (!a b seg. compile_state_ok a /\ a.cs_current_insts = [] /\
    EVERY (\i. EVERY (\k. k NOTIN compiler_labels_future a.cs_next_label)
      (extend_window_targets i)) (state_insts a) /\ cert a b /\
    all_blocks b = REVERSE a.cs_blocks ++ seg /\ seg <> [] /\
    (HD seg).bb_label = a.cs_current_bb ==> segment_ok seg) ==>
  compile_state_ok fin /\ P fin /\
  EVERY (\i. EVERY (\k. k NOTIN compiler_labels_future fin.cs_next_label)
          (extend_window_targets i)) (state_insts fin) /\
  (!k. label_external mid k /\ k <> lbl ==> label_external fin k) /\
  ?seg. all_blocks fin = all_blocks mid ++ seg /\
        seg <> [] /\ (HD seg).bb_label = lbl /\
        EVERY (\bb. isPREFIX "@" bb.bb_label) (TL seg) /\
        segment_ok seg
Proof
  rpt gen_tac >> strip_tac >>
  drule_all emitHelperPropsTheory.compile_state_ok_new_block >> strip_tac >>
  `start.cs_current_bb = lbl /\ start.cs_current_insts = [] /\
   REVERSE start.cs_blocks = all_blocks mid` by gvs[new_block_def, all_blocks_def] >>
  `peak_target_region_step window {} {} start fin /\ cert start fin /\ P fin` by
    metis_tac[pairTheory.SND] >>
  `compile_state_ok fin` by fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  `state_insts start = state_insts mid /\ start.cs_next_label = mid.cs_next_label` by
    gvs[new_block_def, state_insts_def, all_blocks_def, MAP_APPEND] >>
  `EVERY (\i. EVERY (\k. k NOTIN compiler_labels_future start.cs_next_label)
      (extend_window_targets i)) (state_insts start)` by simp[] >>
  simp[] >> conj_tac
  >- (qpat_assum `peak_target_region_step window {} {} start fin`
        (strip_assume_tac o REWRITE_RULE [peak_target_region_step_def, peak_target_emit_step_def]) >>
      drule state_insts_cs_extends >> disch_then SUBST1_TAC >>
      simp[EVERY_APPEND] >> conj_tac
      >- (drule emitHelperPropsTheory.compiler_labels_future_antimono >>
          fs[SUBSET_DEF, EVERY_MEM] >> metis_tac[]) >>
      fs[EVERY_MEM] >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >> `label_external start k` by fs[label_external_def] >>
      qpat_x_assum `peak_target_region_step window {} {} start fin` mp_tac >>
      simp[peak_target_region_step_def, peak_target_emit_step_def] >> strip_tac >>
      qpat_assum `cs_extends start fin`
        (mp_tac o AP_TERM ``MEM (k:string)`` o MATCH_MP block_labels_cs_extends) >>
      drule emitHelperPropsTheory.compiler_labels_future_antimono >>
      fs[label_external_def, bound_labels_def, all_blocks_def, MAP_APPEND,
         MAP_REVERSE, EVERY_MEM, SUBSET_DEF] >> metis_tac[]) >>
  `cs_extends start fin /\
   EVERY (\k. k IN compiler_labels_future start.cs_next_label) (added_labels start fin)` by
    fs[peak_target_region_step_def, peak_target_emit_step_def, EVERY_MEM] >>
  drule cs_extends_block_stream >> strip_tac >>
  qexists_tac `<|bb_label := lbl; bb_instructions := insts|> :: tail` >> simp[] >>
  conj_tac
  >- (`MAP (\bb. bb.bb_label) tail = added_labels start fin` by
        (drule block_labels_cs_extends >> simp[all_blocks_def, MAP_APPEND]) >>
      `EVERY (isPREFIX "@") (added_labels start fin)` by
        (pure_rewrite_tac[EVERY_MEM] >> gen_tac >> disch_tac >>
         irule runtime_future_label_prefix >> qexists_tac `start.cs_next_label` >>
         qpat_assum `EVERY _ (added_labels start fin)`
           (match_mp_tac o SIMP_RULE bool_ss [EVERY_MEM]) >> simp[]) >>
      qpat_x_assum `MAP _ tail = _` (SUBST_ALL_TAC o SYM) >> fs[EVERY_MAP]) >>
  first_x_assum irule >> simp[] >> qexistsl_tac [`start`, `fin`] >> simp[]
QED

Theorem runtime_internal_certified_segments_under:
  !ints mid r fin.
    compile_internal_fn_bodies ints mid = (r,fin) /\
    compile_state_ok mid /\ P mid /\
    (!a lbl old b. P a /\ new_block lbl a = (old,b) ==> P b) /\
    EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future mid.cs_next_label)
            (extend_window_targets i)) (state_insts mid) /\
    ALL_DISTINCT (MAP FST (internal_fn_descriptors ints)) /\
    EVERY (\d. label_external mid (FST d)) (internal_fn_descriptors ints) /\
    EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
      !s. compile_state_ok s /\ P s /\ s.cs_current_bb = lbl ==>
          peak_target_region_step window {} {} s
            (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s)) /\
          cert s (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s)) /\
          P (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s))) ints /\
    (!a b seg. compile_state_ok a /\ a.cs_current_insts = [] /\
      EVERY (\i. EVERY (\k. k NOTIN compiler_labels_future a.cs_next_label)
        (extend_window_targets i)) (state_insts a) /\ cert a b /\
      all_blocks b = REVERSE a.cs_blocks ++ seg /\ seg <> [] /\
      (HD seg).bb_label = a.cs_current_bb ==> segment_ok seg) ==>
    ?segs. all_blocks fin = all_blocks mid ++ FLAT segs /\
           LIST_REL (\d seg. seg <> [] /\ (HD seg).bb_label = FST d /\
                         EVERY (\bb. isPREFIX "@" bb.bb_label) (TL seg))
             (internal_fn_descriptors ints) segs /\
           EVERY segment_ok segs
Proof
  Induct
  >- (simp[compile_internal_fn_bodies_def, comp_return_def, internal_fn_descriptors_def] >>
      rpt strip_tac >> qexists_tac `[]` >> simp[]) >>
  qx_gen_tac `pkg` >> PairCases_on `pkg` >>
  simp[Once compile_internal_fn_bodies_def, internal_fn_descriptors_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `new_block pkg0 mid` >>
  rename1 `new_block pkg0 mid = (old,start)` >>
  fs[comp_ignore_bind_def, comp_bind_def] >>
  pairarg_tac >> fs[] >>
  rename1 `compile_internal_fn_bodies ints cut = ((),fin)` >>
  `P start` by metis_tac[] >>
  drule_all runtime_internal_certified_segment >> strip_tac >>
  qpat_x_assum `!s t. compile_internal_fn_bodies ints s = _ /\ _ ==> _`
    (qspecl_then [`cut`, `fin`] mp_tac) >>
  simp[] >>
  (impl_tac >- (fs[EVERY_MEM, MEM_MAP] >> metis_tac[])) >> strip_tac >>
  qexists_tac `seg::segs` >> fs[APPEND_ASSOC]
QED

Theorem runtime_internal_certified_segments:
  !ints mid r fin.
    compile_internal_fn_bodies ints mid = (r,fin) /\
    compile_state_ok mid /\
    EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future mid.cs_next_label)
            (extend_window_targets i)) (state_insts mid) /\
    ALL_DISTINCT (MAP FST (internal_fn_descriptors ints)) /\
    EVERY (\d. label_external mid (FST d)) (internal_fn_descriptors ints) /\
    EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
      !s. compile_state_ok s ==>
          peak_target_region_step window {} {} s
            (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s)) /\
          cert s (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s))) ints /\
    (!a b seg. compile_state_ok a /\ a.cs_current_insts = [] /\
      EVERY (\i. EVERY (\k. k NOTIN compiler_labels_future a.cs_next_label)
        (extend_window_targets i)) (state_insts a) /\ cert a b /\
      all_blocks b = REVERSE a.cs_blocks ++ seg /\ seg <> [] /\
      (HD seg).bb_label = a.cs_current_bb ==> segment_ok seg) ==>
    ?segs. all_blocks fin = all_blocks mid ++ FLAT segs /\
           LIST_REL (\d seg. seg <> [] /\ (HD seg).bb_label = FST d /\
                         EVERY (\bb. isPREFIX "@" bb.bb_label) (TL seg))
             (internal_fn_descriptors ints) segs /\
           EVERY segment_ok segs
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`ints`,`mid`,`r`,`fin`]
    (SIMP_RULE bool_ss [] (Q.INST [`P` |-> `\s. T`]
      runtime_internal_certified_segments_under))) >>
  simp[] >> impl_tac
  >- (conj_tac
      >- (qpat_assum `EVERY _ ints` (mp_tac o SIMP_RULE bool_ss [EVERY_MEM]) >>
          simp[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
      fs[EVERY_MEM] >> first_assum ACCEPT_TAC) >>
  simp[]
QED

Theorem runtime_internal_region_segments:
  !ints mid r fin.
    compile_internal_fn_bodies ints mid = (r,fin) /\
    compile_state_ok mid /\
    EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future mid.cs_next_label)
            (extend_window_targets i)) (state_insts mid) /\
    ALL_DISTINCT (MAP FST (internal_fn_descriptors ints)) /\
    EVERY (\d. label_external mid (FST d)) (internal_fn_descriptors ints) /\
    EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
      !s. compile_state_ok s ==>
          peak_target_region_step window {} {} s
            (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s))) ints ==>
    ?segs. all_blocks fin = all_blocks mid ++ FLAT segs /\
           LIST_REL (\d seg. seg <> [] /\ (HD seg).bb_label = FST d /\
                         EVERY (\bb. isPREFIX "@" bb.bb_label) (TL seg))
             (internal_fn_descriptors ints) segs /\
           EVERY (\seg. !fn. fn.fn_blocks = seg ==> function_dalloca_windows window fn) segs
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`ints`, `mid`, `r`, `fin`]
    (Q.INST [`cert` |-> `\a b. peak_target_region_step window {} {} a b`,
             `segment_ok` |-> `\seg. !fn. fn.fn_blocks = seg ==> function_dalloca_windows window fn`]
      runtime_internal_certified_segments)) >>
  simp[] >> disch_then irule >>
  rpt strip_tac >> irule runtime_region_step_slice_windows >>
  goal_assum (drule_at (Pat `peak_target_region_step _ _ _ _ _`)) >> simp[]
QED

Theorem runtime_extract_region_segments:
  all_blocks st = entry ++ FLAT segs /\
  LIST_REL
    (\d seg. seg <> [] /\ (HD seg).bb_label = FST d /\
             EVERY (\bb. tail_label_ok bb.bb_label) (TL seg))
    (internal_fn_descriptors ints) segs /\
  ALL_DISTINCT (MAP FST (internal_fn_descriptors ints)) /\
  EVERY (\d. ~tail_label_ok (FST d) /\
             ~MEM (FST d) (MAP (\bb. bb.bb_label) entry))
    (internal_fn_descriptors ints) /\
  extract_context_with_internals lbl ints st = SOME (ctx,data) ==>
  !fn. MEM fn ctx.ctx_functions ==>
    fn.fn_blocks = order_abi_encode_blocks entry \/
    ?seg. MEM seg segs /\ fn.fn_blocks = order_abi_encode_blocks seg
Proof
  strip_tac >> drule_all package_internal_blocks_separated_segments >> strip_tac >>
  qpat_x_assum `extract_context_with_internals _ _ _ = _` mp_tac >>
  simp[extract_context_with_internals_def, GSYM all_blocks_def] >>
  simp[mk_venom_context_def] >> strip_tac >> gvs[] >>
  rpt strip_tac
  >- simp[mk_raw_function_def] >>
  fs[MEM_MAP] >>
  drule combinatoricsTheory.MEM_MAP2 >>
  strip_tac >> gvs[mk_internal_function_metadata] >> metis_tac[]
QED

Theorem runtime_entry_label_namespaces[local]:
  (isPREFIX "fn_" k ==> k <> "__entry" /\ ~isPREFIX "@" k /\ ~isPREFIX "internal " k) /\
  (isPREFIX "internal " k ==> k <> "__entry" /\ ~isPREFIX "@" k)
Proof
  Cases_on `k` >> simp[] >> Cases_on `t` >> simp[]
QED

Theorem runtime_initial_external[local]:
  (isPREFIX "fn_" k \/ isPREFIX "internal " k) ==>
  label_external (initial_compile_state "__entry") k
Proof
  disch_tac >> simp[label_external_def, initial_compile_state_def, bound_labels_def] >>
  metis_tac[runtime_entry_label_namespaces, runtime_future_label_prefix]
QED

Theorem runtime_initial_entry_fresh[local]:
  "__entry" NOTIN compiler_labels_future 0
Proof
  strip_tac >> drule runtime_future_label_prefix >> simp[]
QED

Theorem runtime_linked_internal_descriptor_labels:
  EVERY (\d. isPREFIX "internal " (FST d))
    (internal_fn_descriptors
      (MAP (set_internal_package_target target o package_internal_fn_unit mods tr keys ctor ilen) linked_fs))
Proof
  Induct_on `linked_fs` >> simp[internal_fn_descriptors_def] >>
  gen_tac >> PairCases_on `h` >>
  simp_tac bool_ss [combinTheory.o_DEF, compileUnitTheory.package_internal_fn_unit_def, LET_THM,
    set_internal_package_target_def, internal_fn_descriptors_def, EVERY_DEF,
    pairTheory.FST, pairTheory.SND, pairTheory.UNCURRY, internal_fn_label_prefix] >>
  fs[combinTheory.o_DEF, internal_fn_label_def]
QED

Theorem runtime_internal_descriptor_labels:
  EVERY (\d. isPREFIX "internal " (FST d))
    (internal_fn_descriptors
      (MAP (set_internal_package_target target o package_internal_fn source_tops tr keys ctor_mode ilen) fs))
Proof
  mp_tac (Q.INST [`mods` |-> `[(NONE,source_tops)]`,
    `linked_fs` |-> `MAP (\f. (NONE,f)) fs`, `ctor` |-> `ctor_mode`]
    runtime_linked_internal_descriptor_labels) >>
  simp[MAP_MAP_o, combinTheory.o_DEF, compileUnitTheory.package_internal_fn_unit_singleton]
QED

Theorem runtime_internal_body_regions[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  source_typing_ok source_tops am tx /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) ==>
  EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
      !s. compile_state_ok s ==>
          peak_target_region_step window {} {} s
            (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s)))
    (MAP (set_internal_package_target target o package_internal_fn source_tops tr keys F 0)
         (order_internals order (FST (SND (classify_functions source_tops)))))
Proof
  strip_tac >> drule_all runtime_internal_source_region_inputs >>
  disch_then (qspecl_then [`tr`,`target`,`order`,`keys`,`0`,`F`] mp_tac) >>
  simp[EVERY_MAP, EVERY_MEM, combinTheory.o_DEF] >>
  disch_tac >> qx_gen_tac `p` >> PairCases_on `p` >> simp[] >> strip_tac >>
  first_x_assum drule >>
  simp[package_internal_fn_def, set_internal_package_target_def] >>
  rpt strip_tac >> irule runtime_region_internal_body >> simp[]
QED

Theorem runtime_finish_certified_package[local]:
  peak_target_region_step w a p (initial_compile_state entry) mid /\
  ~isPREFIX "internal " entry /\
  P mid /\ (!a lbl old b. P a /\ new_block lbl a = (old,b) ==> P b) /\
  (!k. k IN a ==> isPREFIX "fn_" k) /\
  (!k. k IN p ==> isPREFIX "fn_" k) /\
  compile_internal_fn_bodies ints mid = (r,fin) /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
      !s. compile_state_ok s /\ P s /\ s.cs_current_bb = lbl ==>
          peak_target_region_step w {} {} s
            (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s)) /\
          cert s (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s)) /\
          P (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s))) ints /\
  (!fn. fn.fn_blocks = order_abi_encode_blocks (all_blocks mid) ==> property fn) /\
  (!a b seg. compile_state_ok a /\ a.cs_current_insts = [] /\
    EVERY (\i. EVERY (\k. k NOTIN compiler_labels_future a.cs_next_label)
      (extend_window_targets i)) (state_insts a) /\ cert a b /\
    all_blocks b = REVERSE a.cs_blocks ++ seg /\ seg <> [] /\
    (HD seg).bb_label = a.cs_current_bb ==> !fn. fn.fn_blocks = order_abi_encode_blocks seg ==> property fn) /\
  extract_context_with_internals entry ints fin = SOME (ctx,data) /\
  ALL_DISTINCT (ctx_fn_names ctx) ==>
  !fn. MEM fn ctx.ctx_functions ==> property fn
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP FST (internal_fn_descriptors ints))` by
    (fs[ctx_fn_names_def] >>
     qpat_x_assum `extract_context_with_internals _ _ _ = _` mp_tac >>
     simp[extract_context_with_internals_def, AllCaseEqs()] >>
     strip_tac >> gvs[mk_venom_context_def, mk_raw_function_def, MAP_MAP_o, combinTheory.o_DEF] >>
     drule package_internal_blocks_metadata >>
     qpat_x_assum `ALL_DISTINCT (MAP _ _)` mp_tac >>
     rpt strip_tac >>
     `MAP FST (internal_fn_descriptors ints) = MAP (\f. f.fn_name) functions` by
       (irule LIST_EQ >> fs[LIST_REL_EL_EQN, EL_MAP] >> rpt strip_tac >>
        `internal_fn_matches_descriptor (EL x (internal_fn_descriptors ints)) (EL x functions)` by fs[] >>
        Cases_on `EL x (internal_fn_descriptors ints)` >>
        rename1 `EL x (internal_fn_descriptors ints) = d` >> PairCases_on `d` >>
        fs[internal_fn_matches_descriptor_def]) >> simp[]) >>
  `!k. k IN a ==> k NOTIN compiler_labels_future (initial_compile_state entry).cs_next_label` by
    metis_tac[runtime_entry_label_namespaces, runtime_future_label_prefix] >>
  `EVERY (\i. EVERY (\k. k NOTIN compiler_labels_future mid.cs_next_label)
      (extend_window_targets i)) (state_insts mid)` by
    (qpat_assum `peak_target_region_step w a p _ mid`
       (strip_assume_tac o REWRITE_RULE [peak_target_region_step_def, peak_target_emit_step_def]) >>
     `state_insts (initial_compile_state entry) = []` by
       simp[state_insts_def, all_blocks_def, initial_compile_state_def] >>
     drule state_insts_cs_extends >> disch_then SUBST1_TAC >> simp[] >>
     drule emitHelperPropsTheory.compiler_labels_future_antimono >>
     fs[SUBSET_DEF, EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\d. label_external mid (FST d)) (internal_fn_descriptors ints)` by
    (simp_tac bool_ss [EVERY_MEM] >> rpt strip_tac >>
     `isPREFIX "internal " (FST d)` by fs[EVERY_MEM] >>
     qmatch_goalsub_abbrev_tac `label_external mid k` >>
     `k <> entry /\ k NOTIN p /\ !n. k NOTIN compiler_labels_future n` by
       (conj_tac >- metis_tac[] >>
        metis_tac[runtime_entry_label_namespaces, runtime_future_label_prefix]) >>
     qpat_assum `peak_target_region_step _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [peak_target_region_step_def, peak_target_emit_step_def]) >>
     `~MEM k (added_labels (initial_compile_state entry) mid)` by
       (qpat_assum `EVERY _ (added_labels _ _)` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
        simp[] >> metis_tac[]) >>
     drule block_labels_cs_extends >> disch_then (mp_tac o AP_TERM ``MEM (k:string)``) >>
     simp[label_external_def, bound_labels_def, all_blocks_def,
          initial_compile_state_def, MAP_APPEND, MAP_REVERSE]) >>
  `compile_state_ok mid` by fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  drule_all (BETA_RULE (Q.INST [`segment_ok` |-> `\seg. !fn. fn.fn_blocks = order_abi_encode_blocks seg ==> property fn`]
     runtime_internal_certified_segments_under)) >> strip_tac >>
  `EVERY (\d. ~isPREFIX "@" (FST d) /\
       ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks mid))) (internal_fn_descriptors ints)` by
    (simp_tac bool_ss [EVERY_MEM] >> rpt strip_tac
     >- (qpat_assum `EVERY (\d. isPREFIX "internal " (FST d)) _`
           (assume_tac o SIMP_RULE bool_ss [EVERY_MEM]) >>
         metis_tac[runtime_entry_label_namespaces]) >>
     fs[EVERY_MEM, label_external_def, bound_labels_def, all_blocks_def, MAP_APPEND, MAP_REVERSE] >>
     metis_tac[]) >>
  `!fn. MEM fn ctx.ctx_functions ==> fn.fn_blocks = order_abi_encode_blocks (all_blocks mid) \/
      ?seg. MEM seg segs /\ fn.fn_blocks = order_abi_encode_blocks seg` by
    (drule_at (Pat `extract_context_with_internals _ _ _ = SOME _`)
       (Q.INST [`tail_label_ok` |-> `isPREFIX "@"`] runtime_extract_region_segments) >>
     rpt gen_tac >> disch_then (qspecl_then [`segs`,`all_blocks mid`] mp_tac) >> simp[]) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem runtime_finish_region_package[local]:
  peak_target_region_step w a p (initial_compile_state "__entry") mid /\
  (!k. k IN a ==> isPREFIX "fn_" k) /\
  (!k. k IN p ==> isPREFIX "fn_" k) /\
  compile_internal_fn_bodies ints mid = (r,fin) /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
      !s. compile_state_ok s ==>
          peak_target_region_step w {} {} s
            (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s))) ints /\
  extract_context_with_internals "__entry" ints fin = SOME (ctx,data) /\
  lowering_context_ok ctx ==>
  !fn. MEM fn ctx.ctx_functions ==> function_dalloca_windows w fn
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP FST (internal_fn_descriptors ints))` by
    (drule lowering_context_ok_integrity >> strip_tac >>
     fs[venomWfTheory.ctx_distinct_fn_names_def, ctx_fn_names_def] >>
     qpat_x_assum `extract_context_with_internals _ _ _ = _` mp_tac >>
     simp[extract_context_with_internals_def, AllCaseEqs()] >>
     strip_tac >> gvs[mk_venom_context_def, mk_raw_function_def, MAP_MAP_o, combinTheory.o_DEF] >>
     drule package_internal_blocks_metadata >>
     qpat_x_assum `ALL_DISTINCT (MAP _ _)` mp_tac >>
     rpt strip_tac >>
     `MAP FST (internal_fn_descriptors ints) = MAP (\f. f.fn_name) functions` by
       (irule LIST_EQ >> fs[LIST_REL_EL_EQN, EL_MAP] >> rpt strip_tac >>
        `internal_fn_matches_descriptor (EL x (internal_fn_descriptors ints)) (EL x functions)` by fs[] >>
        Cases_on `EL x (internal_fn_descriptors ints)` >>
        rename1 `EL x (internal_fn_descriptors ints) = d` >> PairCases_on `d` >>
        fs[internal_fn_matches_descriptor_def]) >> simp[]) >>
  `!k. k IN a ==> k NOTIN compiler_labels_future (initial_compile_state "__entry").cs_next_label` by
    metis_tac[runtime_entry_label_namespaces, runtime_future_label_prefix] >>
  `EVERY (\i. EVERY (\k. k NOTIN compiler_labels_future mid.cs_next_label)
      (extend_window_targets i)) (state_insts mid)` by
    (qpat_assum `peak_target_region_step w a p _ mid`
       (strip_assume_tac o REWRITE_RULE [peak_target_region_step_def, peak_target_emit_step_def]) >>
     `state_insts (initial_compile_state "__entry") = []` by
       simp[state_insts_def, all_blocks_def, initial_compile_state_def] >>
     drule state_insts_cs_extends >> disch_then SUBST1_TAC >> simp[] >>
     drule emitHelperPropsTheory.compiler_labels_future_antimono >>
     fs[SUBSET_DEF, EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\d. label_external mid (FST d)) (internal_fn_descriptors ints)` by
    (simp_tac bool_ss [EVERY_MEM] >> rpt strip_tac >>
     `isPREFIX "internal " (FST d)` by fs[EVERY_MEM] >>
     qmatch_goalsub_abbrev_tac `label_external mid k` >>
     `k <> "__entry" /\ k NOTIN p /\ !n. k NOTIN compiler_labels_future n` by
       metis_tac[runtime_entry_label_namespaces, runtime_future_label_prefix] >>
     qpat_assum `peak_target_region_step _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [peak_target_region_step_def, peak_target_emit_step_def]) >>
     `~MEM k (added_labels (initial_compile_state "__entry") mid)` by
       (qpat_assum `EVERY _ (added_labels _ _)` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
        simp[] >> metis_tac[]) >>
     drule block_labels_cs_extends >> disch_then (mp_tac o AP_TERM ``MEM (k:string)``) >>
     simp[label_external_def, bound_labels_def, all_blocks_def,
          initial_compile_state_def, MAP_APPEND, MAP_REVERSE]) >>
  `compile_state_ok mid` by fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  drule_all runtime_internal_region_segments >> strip_tac >>
  `EVERY (\d. ~isPREFIX "@" (FST d) /\
       ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks mid))) (internal_fn_descriptors ints)` by
    (simp_tac bool_ss [EVERY_MEM] >> rpt strip_tac
     >- (qpat_assum `EVERY (\d. isPREFIX "internal " (FST d)) _`
           (assume_tac o SIMP_RULE bool_ss [EVERY_MEM]) >>
         metis_tac[runtime_entry_label_namespaces]) >>
     fs[EVERY_MEM, label_external_def, bound_labels_def, all_blocks_def, MAP_APPEND, MAP_REVERSE] >>
     metis_tac[]) >>
  `!fn. MEM fn ctx.ctx_functions ==>
    fn.fn_blocks = order_abi_encode_blocks (all_blocks mid) \/
    ?seg. MEM seg segs /\ fn.fn_blocks = order_abi_encode_blocks seg` by
    (drule_at (Pat `extract_context_with_internals _ _ _ = SOME _`)
       (Q.INST [`tail_label_ok` |-> `isPREFIX "@"`] runtime_extract_region_segments) >>
     disch_then (qspecl_then [`segs`,`all_blocks mid`] mp_tac) >> simp[]) >>
  rpt strip_tac >>
  qpat_assum `!fn. MEM fn ctx.ctx_functions ==> _` drule >> strip_tac
  >- (irule function_dalloca_windows_order_abi_encode_blocks >>
      qexists_tac `all_blocks mid` >> simp[] >>
      irule runtime_region_step_slice_windows >>
      qexistsl_tac [`initial_compile_state "__entry"`,`a`,`mid`,`p`] >>
      `cs_extends (initial_compile_state "__entry") mid` by
        fs[peak_target_region_step_def, peak_target_emit_step_def] >>
      drule cs_extends_block_stream >>
      simp[initial_compile_state_def, compile_state_ok_def, bound_labels_def,
           DISJOINT_ALT, state_insts_def, all_blocks_def, runtime_initial_entry_fresh] >>
      strip_tac >> simp[]) >>
  irule function_dalloca_windows_order_abi_encode_blocks >>
  qexists_tac `seg` >> fs[EVERY_MEM]
QED

Theorem runtime_external_selector_labels[local]:
  MAP (FST o SND) (build_selectors tenv fs) =
  MAP FST (MAP (set_external_package_target target o package_external_fn source_tops tr keys) fs) /\
  MAP FST (MAP (set_external_package_target target o package_external_fn source_tops tr keys) fs) =
  MAP (\(mut,nr,rr,name,args,ds,ret,b). "fn_" ++ name) fs
Proof
  Induct_on `fs` >- simp[build_selectors_def] >>
  gen_tac >> PairCases_on `h` >>
  simp[build_selectors_def, compute_selector_def, package_external_fn_def,
       set_external_package_target_def]
QED


Theorem runtime_external_body_regions[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  source_typing_ok source_tops am tx /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) ==>
  EVERY (\(k,ce,args,cds,pay,nr,key,tr,vw,fbody,rt).
    !t. compile_state_ok t ==> peak_target_region_step window {} {} t
      (SND (compile_external_function_body ce args nr key tr vw fbody rt t)))
    (MAP (set_external_package_target target o package_external_fn source_tops tr keys)
      (FST (classify_functions source_tops)))
Proof
  strip_tac >> drule_all runtime_external_source_region_inputs >>
  disch_then (qspecl_then [`tr`,`target`,`keys`] mp_tac) >>
  simp[EVERY_MEM] >> disch_tac >> qx_gen_tac `p` >> PairCases_on `p` >> simp[] >>
  rpt strip_tac >> irule runtime_region_external_body >>
  first_x_assum drule >> simp[]
QED

Theorem runtime_fallback_body_regions[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  source_typing_ok source_tops am tx /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) ==>
  (case set_fallback_package_target target
     (package_fallback_fn source_tops tr keys (FST (SND (SND (classify_functions source_tops))))) of
     NONE => T
   | SOME (ce,pay,nr,key,tr,vw,fbody,rt) =>
       !t. compile_state_ok t ==> peak_target_region_step window {} {} t
         (SND (compile_fallback_body ce pay nr key tr vw fbody rt t)))
Proof
  strip_tac >> drule_all runtime_fallback_source_region_inputs >>
  disch_then (qspecl_then [`tr`,`target`,`keys`] mp_tac) >>
  Cases_on `set_fallback_package_target target
     (package_fallback_fn source_tops tr keys (FST (SND (SND (classify_functions source_tops)))))` >> simp[] >>
  rename1 `set_fallback_package_target _ _ = SOME pkg` >> PairCases_on `pkg` >> simp[] >>
  metis_tac[runtime_region_fallback_body]
QED

Theorem runtime_ordinary_package_cut[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  source_typing_ok source_tops am tx /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) /\
  exts = MAP (set_external_package_target target o package_external_fn source_tops tr keys)
      (FST (classify_functions source_tops)) /\
  sels = build_selectors (type_env source_tops) (FST (classify_functions source_tops)) /\
  fb = set_fallback_package_target target
     (package_fallback_fn source_tops tr keys (FST (SND (SND (classify_functions source_tops))))) /\
  compile_generate_runtime sels exts ints fb Linear 0 0 [] info
    (initial_compile_state "__entry") = ((),fin) ==>
  ?mid r a p. peak_target_region_step window a p (initial_compile_state "__entry") mid /\
              compile_internal_fn_bodies ints mid = (r,fin) /\
              (!k. k IN a ==> isPREFIX "fn_" k) /\
              (!k. k IN p ==> isPREFIX "fn_" k)
Proof
  strip_tac >>
  `EVERY (\k. isPREFIX "fn_" k) (MAP FST exts) /\
   ALL_DISTINCT (MAP FST exts) /\
   MAP (FST o SND) sels = MAP FST exts` by
    (qpat_x_assum `exts = _` SUBST1_TAC >> qpat_x_assum `sels = _` SUBST1_TAC >>
     simp_tac bool_ss [externalEntryChecksTheory.runtime_external_selector_labels] >> conj_tac
     >- (simp[EVERY_MAP, EVERY_MEM, pairTheory.FORALL_PROD, combinTheory.o_DEF]) >>
     irule externalEntryChecksTheory.classified_external_labels_distinct >>
     fs[source_typing_ok_def] >> drule check_contract_external_names_distinct >>
     simp[contract_keys_def]) >>
  `?mid r. peak_target_region_step window (set (MAP FST exts)) (set (MAP FST exts))
             (initial_compile_state "__entry") mid /\
           compile_internal_fn_bodies ints mid = (r,fin)` by
    (drule runtime_ordinary_entry_region_cut >>
     disch_then (qspecl_then [`window`,`set (MAP FST exts)`] mp_tac) >>
     simp_tac bool_ss [runtime_initial_entry_fresh, SUBSET_REFL] >>
     qpat_assum `ALL_DISTINCT (MAP FST exts)` (fn th => simp_tac bool_ss [th]) >>
     qpat_assum `MAP _ sels = MAP FST exts` (fn th => simp_tac bool_ss [th]) >>
     impl_tac
     >- (rpt conj_tac
         >- (rpt strip_tac >> irule runtime_initial_external >>
             fs[EVERY_MEM])
         >- (qpat_x_assum `exts = _` SUBST1_TAC >> drule_all runtime_external_body_regions >> simp[]) >>
         qpat_x_assum `fb = _` SUBST1_TAC >> drule_all runtime_fallback_body_regions >> simp[]) >> simp[]) >>
  qexistsl_tac [`mid`,`r`,`set (MAP FST exts)`,`set (MAP FST exts)`] >> fs[EVERY_MEM]
QED

(* These occurrences are counted in compiler order, even when two source
   names would collide with a generated adapter name. Success rules out such
   collisions by checking the actual entry function's block labels. *)
Theorem runtime_label_occurrences_compose[local]:
  cs_extends a b /\ cs_extends b c /\
  rich_list$sublist x (added_labels a b) /\ rich_list$sublist y (added_labels b c) ==>
  rich_list$sublist (x ++ y) (added_labels a c)
Proof
  strip_tac >> drule_all externalEntryShapeTheory.added_labels_trans >>
  disch_then SUBST1_TAC >> simp[rich_listTheory.sublist_append_pair]
QED

Theorem runtime_label_occurrence_open[local]:
  cs_extends a b /\ new_block lbl b = (r,c) /\ cs_extends c d ==>
  rich_list$sublist [lbl] (added_labels a d)
Proof
  strip_tac >>
  `cs_extends b c` by metis_tac[cs_extends_new_block] >>
  `added_labels b c = [lbl]` by metis_tac[externalEntryShapeTheory.added_labels_new_block] >>
  `rich_list$sublist [lbl] (added_labels b d)` by
    (drule_at (Pat `cs_extends b c`) externalEntryShapeTheory.added_labels_trans >>
     disch_then drule >> simp[rich_listTheory.sublist_def]) >>
  `added_labels a d = added_labels a b ++ added_labels b d` by
    metis_tac[cs_extends_trans, externalEntryShapeTheory.added_labels_trans] >>
  simp[rich_listTheory.sublist_append_include]
QED

Theorem runtime_external_body_occurrences[local]:
  !pkgs a b. compile_external_fn_bodies pkgs a = ((),b) ==>
    cs_extends a b /\ rich_list$sublist (MAP FST pkgs) (added_labels a b)
Proof
  Induct
  >- simp[compile_external_fn_bodies_def, comp_return_def, cs_extends_refl,
          rich_listTheory.sublist_nil] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[compile_external_fn_bodies_def, comp_ignore_bind_def, comp_bind_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  rename1 `new_block lbl a = (old,start)` >>
  rename1 `compile_external_fn_body _ start = (_,cut)` >>
  `cs_extends start cut` by
    metis_tac[externalEntryShapeTheory.compile_external_fn_body_labels, pairTheory.SND] >>
  `cs_extends a cut` by metis_tac[cs_extends_new_block, cs_extends_trans] >>
  `rich_list$sublist [lbl] (added_labels a cut)` by
    metis_tac[runtime_label_occurrence_open, cs_extends_refl] >>
  `cs_extends cut b /\ rich_list$sublist (MAP FST pkgs) (added_labels cut b)` by
    metis_tac[] >>
  conj_tac >- metis_tac[cs_extends_trans] >>
  drule_all runtime_label_occurrences_compose >> simp[]
QED

Theorem runtime_selector_case_occurrence[local]:
  compile_selector_case method sel lbl action a = ((),b) /\
  (!t. cs_extends t (SND (action t))) ==>
  cs_extends a b /\ sublist [lbl] (added_labels a b)
Proof
  simp[compile_selector_case_def, comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  rename1 `emit_op EQ _ a = (_,s1)` >>
  rename1 `fresh_label "next" s1 = (_,s2)` >>
  rename1 `emit_inst JNZ _ _ s2 = (_,pre)` >>
  rename1 `new_block lbl pre = (_,start)` >>
  rename1 `action start = (_,done)` >>
  `cs_extends a pre` by
    (`cs_extends a s1 /\ cs_extends s1 s2 /\ cs_extends s2 pre` by
       metis_tac[cs_appends_def, cs_appends_emit_helpers, cs_appends_prims] >>
     metis_tac[cs_extends_trans]) >>
  `cs_extends start b` by metis_tac[cs_extends_new_block, cs_extends_trans, pairTheory.SND] >>
  metis_tac[runtime_label_occurrence_open, cs_extends_new_block, cs_extends_trans]
QED

Theorem runtime_group_entry_occurrences[local]:
  !entries a b.
    compile_group_entries mid entries common vars off a = ((),b) ==>
    sublist (MAP (\(_,lbl,_,_). lbl) entries) (added_labels a b)
Proof
  Induct >- simp[rich_listTheory.sublist_nil] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[Once compile_group_entries_def, comp_ignore_bind_def, comp_bind_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  drule runtime_selector_case_occurrence >>
  impl_tac
  >- (gen_tac >> simp[comp_ignore_bind_def, comp_bind_def] >> pairarg_tac >> simp[] >>
      metis_tac[externalEntryShapeTheory.compile_entry_checks_labels, pairTheory.SND,
        REWRITE_RULE [ci_mono_def] groupedEntryCountersTheory.compile_entry_point_kwargs_ci_mono,
        cs_extends_trans]) >>
  strip_tac >>
  rename1 `compile_group_entries _ entries _ _ _ cut = _` >>
  `cs_extends cut b` by
    metis_tac[REWRITE_RULE [ci_mono_def] groupedEntryCountersTheory.compile_group_entries_ci_mono,
      pairTheory.SND] >>
  first_x_assum drule >> strip_tac >>
  drule_all runtime_label_occurrences_compose >> simp[]
QED

Theorem runtime_external_group_occurrences[local]:
  !groups rows a jobs b.
    LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => FST row = [k]
    | ExternalDefaults common entries specs off => FST row = MAP (\(_,k,_,_). k) entries)
      groups rows /\
    compile_external_groups method groups a = (jobs,b) ==>
    sublist (FLAT (MAP FST rows)) (added_labels a b)
Proof
  Induct >- (Cases >> simp[rich_listTheory.sublist_nil]) >>
  gen_tac >> Cases >> simp[] >> Cases_on `h`
  >- (rename1 `ExternalSingle sel pkg` >> PairCases_on `sel` >> PairCases_on `pkg` >>
      rpt gen_tac >> simp[compile_external_groups_def, comp_ignore_bind_def, comp_bind_def] >>
      rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
      drule runtime_selector_case_occurrence >>
      simp[externalEntryShapeTheory.compile_external_fn_body_labels] >> strip_tac >>
      rename1 `compile_external_groups _ groups cut = (jobs,b)` >>
      `cs_extends cut b` by
        metis_tac[REWRITE_RULE [ci_mono_def] groupedEntryCountersTheory.compile_external_groups_ci_mono,
          pairTheory.SND] >>
      `sublist (FLAT (MAP FST t)) (added_labels cut b)` by metis_tac[] >>
      drule_all runtime_label_occurrences_compose >> simp[]) >>
  rpt gen_tac >> simp[compile_external_groups_def, comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  rename1 `compile_create_kwarg_allocas _ _ a = (_,alloc)` >>
  rename1 `compile_group_entries _ entries _ _ _ alloc = (_,cut)` >>
  `cs_extends a alloc /\ cs_extends alloc cut /\ cs_extends cut b` by
    metis_tac[REWRITE_RULE [ci_mono_def] groupedKeywordAllocasTheory.compile_create_kwarg_allocas_mono,
      REWRITE_RULE [ci_mono_def] groupedEntryCountersTheory.compile_group_entries_ci_mono,
      REWRITE_RULE [ci_mono_def] groupedEntryCountersTheory.compile_external_groups_ci_mono, pairTheory.SND] >>
  `sublist (FLAT (MAP FST t)) (added_labels cut b)` by metis_tac[] >>
  `sublist (MAP (\(_,k,_,_). k) entries) (added_labels alloc cut)` by
    metis_tac[runtime_group_entry_occurrences] >>
  drule_all runtime_label_occurrences_compose >> strip_tac >>
  `added_labels a b = added_labels a alloc ++ added_labels alloc b` by
    metis_tac[externalEntryShapeTheory.added_labels_trans, cs_extends_trans] >>
  simp[rich_listTheory.sublist_append_include]
QED

Theorem runtime_group_job_occurrences[local]:
  !jobs labels a b.
    LIST_REL (\j k. case j of ExternalLegacyJob pkg => k = FST pkg
                  | ExternalCommonJob common vars => k = common.ec_common_label) jobs labels /\
    compile_external_jobs jobs a = ((),b) ==>
    cs_extends a b /\ sublist labels (added_labels a b)
Proof
  Induct >- (Cases >> simp[compile_external_jobs_def, comp_return_def, cs_extends_refl, rich_listTheory.sublist_nil]) >>
  gen_tac >> Cases >> simp[] >> Cases_on `h`
  >- (rename1 `ExternalLegacyJob pkg` >> PairCases_on `pkg` >> rpt gen_tac >>
      simp[compile_external_jobs_def, comp_ignore_bind_def, comp_bind_def] >>
      rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
      rename1 `compile_external_fn_bodies [(lbl,_,_,_,_,_,_,_,_,_,_)] a = (_,cut)` >>
      drule runtime_external_body_occurrences >> simp[] >> strip_tac >>
      `cs_extends cut b /\ sublist t (added_labels cut b)` by metis_tac[] >>
      conj_tac >- metis_tac[cs_extends_trans] >>
      drule_all runtime_label_occurrences_compose >> simp[]) >>
  rpt gen_tac >> simp[compile_external_jobs_def, comp_ignore_bind_def, comp_bind_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  rename1 `new_block common.ec_common_label a = (old,start)` >>
  rename1 `compile_common_function_body _ _ _ _ _ _ _ _ _ start = (_,cut)` >>
  `cs_extends start cut` by
    (qpat_x_assum `compile_common_function_body _ _ _ _ _ _ _ _ _ start = _` mp_tac >>
     simp[compile_common_function_body_def, comp_bind_def] >> pairarg_tac >> fs[] >>
     metis_tac[externalEntryShapeTheory.compile_register_positional_args_labels,
       externalEntryShapeTheory.compile_guarded_body_labels, pairTheory.SND, cs_extends_trans]) >>
  `cs_extends a cut` by metis_tac[cs_extends_new_block, cs_extends_trans] >>
  `sublist [common.ec_common_label] (added_labels a cut)` by
    metis_tac[runtime_label_occurrence_open, cs_extends_refl] >>
  `cs_extends cut b /\ sublist t (added_labels cut b)` by metis_tac[] >>
  conj_tac >- metis_tac[cs_extends_trans] >>
  drule_all runtime_label_occurrences_compose >> simp[]
QED

Theorem runtime_group_dispatch_occurrences[local]:
  LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => FST row = [k]
    | ExternalDefaults common entries specs off => FST row = MAP (\(_,k,_,_). k) entries)
      groups rows /\
  compile_group_dispatch_linear groups fb a = (jobs,b) ==>
  sublist (FLAT (MAP FST rows)) (added_labels a b)
Proof
  strip_tac >> qpat_x_assum `compile_group_dispatch_linear _ _ _ = _` mp_tac >>
  simp[compile_group_dispatch_linear_def, comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  rename1 `compile_external_groups _ groups cut = (jobs,last)` >>
  `sublist (FLAT (MAP FST rows)) (added_labels cut last)` by
    metis_tac[runtime_external_group_occurrences] >>
  `cs_extends cut last` by
    metis_tac[REWRITE_RULE [ci_mono_def] groupedEntryCountersTheory.compile_external_groups_ci_mono,
      pairTheory.SND] >>
  `cs_extends last b` by metis_tac[cs_appends_def, cs_appends_emit_helpers] >>
  `cs_extends a cut` by
    metis_tac[externalEntryShapeTheory.compile_linear_dispatch_prefix_labels, pairTheory.SND] >>
  `added_labels a b = added_labels a cut ++ (added_labels cut last ++ added_labels last b)` by
    metis_tac[externalEntryShapeTheory.added_labels_trans, cs_extends_trans] >>
  qpat_assum `added_labels a b = _` SUBST1_TAC >>
  irule rich_listTheory.sublist_append_include >>
  irule rich_listTheory.sublist_trans >>
  qexists_tac `added_labels cut last` >> simp[rich_listTheory.sublist_append_suffix]
QED

Theorem runtime_group_unit_package_rows:
  ?rows. LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = (FST pkg,[]) /\ k = FST pkg
    | ExternalDefaults common entries specs off =>
        row = (common.ec_common_label, MAP (\(_,k,_,_). k) entries))
      (MAP (package_external_group_unit mods target tr keys) linked_fs) rows /\
    EVERY (isPREFIX "fn_") (FLAT (MAP SND rows) ++ MAP FST rows)
Proof
  Induct_on `linked_fs` >- (qexists_tac `[]` >> simp[]) >>
  gen_tac >> PairCases_on `h` >> first_x_assum strip_assume_tac >>
  fs[EVERY_APPEND] >>
  simp[compileUnitTheory.package_external_group_unit_def, compileUnitTheory.package_external_fn_unit_def,
       set_external_package_target_def] >>
  Cases_on `NULL h6` >> simp[]
  >- (qexists_tac `("fn_" ++ h4,[])::rows` >> simp[compute_selector_def]) >>
  qexists_tac `(external_common_label h4,
       MAP (\(args,k). external_prefix_label h4 k) (abi_entries h5 h6))::rows` >>
  simp[compute_selector_def, MAP_MAP_o, MAP_EQ_f, combinTheory.o_DEF, external_common_label_def,
       EVERY_MAP, EVERY_MEM, pairTheory.FORALL_PROD, external_prefix_label_def] >>
  fs[EVERY_MEM, MEM_MAP, pairTheory.FORALL_PROD, pairTheory.EXISTS_PROD] >>
  conj_tac >- (rpt strip_tac >> gvs[]) >> metis_tac[]
QED

Theorem runtime_group_package_rows[local]:
  ?rows. LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = (FST pkg,[]) /\ k = FST pkg
    | ExternalDefaults common entries specs off =>
        row = (common.ec_common_label, MAP (\(_,k,_,_). k) entries))
      (MAP (package_external_group source_tops target tr keys) fs) rows /\
    EVERY (isPREFIX "fn_") (FLAT (MAP SND rows) ++ MAP FST rows)
Proof
  mp_tac (Q.INST [`mods` |-> `[(NONE,source_tops)]`, `linked_fs` |-> `MAP (\f. (NONE,f)) fs`]
    runtime_group_unit_package_rows) >>
  simp[MAP_MAP_o, combinTheory.o_DEF, compileUnitTheory.package_external_group_unit_singleton] >>
  strip_tac >> qexists_tac `rows` >> asm_rewrite_tac[] >>
  `MAP (\f. package_external_group source_tops target tr keys f) fs =
   MAP (package_external_group source_tops target tr keys) fs` by
    (irule MAP_CONG >> simp[]) >>
  gvs[]
QED

Theorem runtime_grouped_run_result[local]:
  run_grouped_lowering groups ints fb policy "__entry" = SOME unit ==>
  ?fin data.
    compile_generate_grouped_runtime groups ints fb (initial_compile_state "__entry") = ((),fin) /\
    extract_context_with_internals "__entry" ints fin = SOME (unit.cu_context,data) /\
    lowering_context_ok unit.cu_context
Proof
  simp[run_grouped_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
QED

Theorem runtime_group_phase_rows[local]:
  !groups rows.
    LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = (FST pkg,[]) /\ k = FST pkg
    | ExternalDefaults common entries specs off =>
        row = (common.ec_common_label, MAP (\(_,k,_,_). k) entries)) groups rows /\
    EVERY P (FLAT (MAP SND rows) ++ MAP FST rows) ==>
    ?phases. LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = ([k],[])
    | ExternalDefaults common entries specs off =>
        row = (MAP (\(_,k,_,_). k) entries, [common.ec_common_label])) groups phases /\
      EVERY P (FLAT (MAP FST phases) ++ FLAT (MAP SND phases))
Proof
  Induct >- (Cases >> simp[] >> qexists_tac `[]` >> simp[]) >>
  gen_tac >> Cases >> simp[] >>
  namedCases_on `h` ["sel pkg", "common entries specs off"]
  >- (PairCases_on `sel` >>
      simp[EVERY_APPEND] >> rpt strip_tac >> gvs[] >>
      first_x_assum drule >> simp[] >> strip_tac >>
      qexists_tac `([FST pkg],[])::phases` >> simp[EVERY_APPEND]) >>
  simp[EVERY_APPEND] >> rpt strip_tac >> gvs[] >>
  first_x_assum drule >> simp[] >> strip_tac >>
  qexists_tac `(MAP (\(_,k,_,_). k) entries,[common.ec_common_label])::phases` >>
  simp[EVERY_APPEND]
QED

Theorem runtime_group_rows_distinct[local]:
  run_grouped_lowering groups ints fb policy "__entry" = SOME unit /\
  EVERY group_entry_labels_ok groups /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) /\
  LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = ([k],[])
    | ExternalDefaults common entries specs off =>
        row = (MAP (\(_,k,_,_). k) entries, [common.ec_common_label])) groups rows ==>
  ALL_DISTINCT (FLAT (MAP FST rows) ++ FLAT (MAP SND rows))
Proof
  strip_tac >>
  `?fn. venomInst$lookup_function "__entry" unit.cu_context.ctx_functions = SOME fn` by
    (drule runtime_grouped_run_result >> strip_tac >>
     qpat_x_assum `extract_context_with_internals _ _ _ = _` mp_tac >>
     simp[extract_context_with_internals_def, AllCaseEqs()] >> strip_tac >>
     qpat_x_assum `_ = unit.cu_context` (SUBST1_TAC o SYM) >>
     simp[mk_venom_context_def, mk_raw_function_def, lookup_function_def, FIND_thm]) >>
  drule_all entryRejectCodeTheory.run_grouped_lowering_dispatch_code >> strip_tac >>
  `sublist (FLAT (MAP FST rows)) (added_labels sf sd)` by
    (irule runtime_group_dispatch_occurrences >>
     goal_assum (drule_at Any) >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >>
     Cases >> simp[] >> PairCases_on `p` >> simp[]) >>
  `LIST_REL (\j k. case j of ExternalLegacyJob pkg => k = FST pkg
               | ExternalCommonJob common vars => k = common.ec_common_label)
     jobs (FLAT (MAP SND rows))` by
    (qpat_assum `compile_group_dispatch_linear groups _ _ = _`
       (SUBST1_TAC o SYM o REWRITE_RULE [pairTheory.FST] o Q.AP_TERM `FST`) >>
     irule runtime_region_dispatch_jobs_result >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >>
     Cases >> simp[] >> PairCases_on `p` >> simp[]) >>
  drule_all runtime_group_job_occurrences >> strip_tac >>
  drule_all runtime_label_occurrences_compose >> strip_tac >>
  `ALL_DISTINCT (added_labels sf sx)` by
    (`cs_extends sf sx` by metis_tac[cs_extends_trans] >>
     `added_labels sf se = added_labels sf sx ++ added_labels sx se` by
       metis_tac[externalEntryShapeTheory.added_labels_trans] >>
     `ALL_DISTINCT (added_labels sf se)` by
       metis_tac[cs_extends_trans, block_labels_cs_extends, ALL_DISTINCT_APPEND] >>
     qpat_x_assum `ALL_DISTINCT (added_labels sf se)` mp_tac >>
     simp[ALL_DISTINCT_APPEND]) >>
  metis_tac[rich_listTheory.sublist_ALL_DISTINCT]
QED

Theorem runtime_grouped_package_cut[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  source_typing_ok source_tops am tx /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) /\
  groups = MAP (package_external_group source_tops target tr keys)
      (FST (classify_functions source_tops)) /\
  fb = set_fallback_package_target target
     (package_fallback_fn source_tops tr keys (FST (SND (SND (classify_functions source_tops))))) /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  run_grouped_lowering groups ints fb policy "__entry" = SOME unit /\
  compile_generate_grouped_runtime groups ints fb (initial_compile_state "__entry") = ((),fin) ==>
  ?mid r a p. peak_target_region_step window a p (initial_compile_state "__entry") mid /\
              compile_internal_fn_bodies ints mid = (r,fin) /\
              (!k. k IN a ==> isPREFIX "fn_" k) /\
              (!k. k IN p ==> isPREFIX "fn_" k)
Proof
  strip_tac >>
  `?rows. LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = (FST pkg,[]) /\ k = FST pkg
    | ExternalDefaults common entries specs off =>
        row = (common.ec_common_label, MAP (\(_,k,_,_). k) entries)) groups rows /\
    EVERY (isPREFIX "fn_") (FLAT (MAP SND rows) ++ MAP FST rows)` by
    (qpat_x_assum `groups = _` SUBST1_TAC >> MATCH_ACCEPT_TAC runtime_group_package_rows) >>
  `EVERY group_entry_labels_ok groups` by
    (qpat_x_assum `groups = _` SUBST1_TAC >>
     simp[EVERY_MAP, EVERY_MEM, groupedInternalLabelsTheory.package_external_group_labels]) >>
  `EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints)` by
    fs[internal_label_ok_def] >>
  drule_all runtime_group_phase_rows >> strip_tac >>
  drule_all runtime_group_rows_distinct >> strip_tac >>
  `?mid r. peak_target_region_step window (set (FLAT (MAP FST phases) ++ FLAT (MAP SND phases)))
             (set (FLAT (MAP FST phases) ++ FLAT (MAP SND phases))) (initial_compile_state "__entry") mid /\
           compile_internal_fn_bodies ints mid = (r,fin)` by
    (drule runtime_grouped_entry_region_cut >>
     disch_then (qspecl_then [`window`,`phases`,`set (FLAT (MAP FST phases) ++ FLAT (MAP SND phases))`] mp_tac) >>
     simp_tac bool_ss [runtime_initial_entry_fresh, SUBSET_REFL] >>
     impl_tac
     >- (rpt conj_tac
         >- first_assum ACCEPT_TAC
         >- first_assum ACCEPT_TAC
         >- (rpt strip_tac >> irule runtime_initial_external >> fs[EVERY_MEM])
         >- (qpat_x_assum `groups = _` SUBST1_TAC >> drule_all runtime_group_source_region_inputs >> simp[]) >>
         qpat_x_assum `fb = _` SUBST1_TAC >> drule_all runtime_fallback_body_regions >> simp[]) >>
     simp[]) >>
  qexistsl_tac [`mid`,`r`,`set (FLAT (MAP FST phases) ++ FLAT (MAP SND phases))`,
                         `set (FLAT (MAP FST phases) ++ FLAT (MAP SND phases))`] >>
  asm_simp_tac bool_ss [] >>
  qpat_x_assum `EVERY (isPREFIX "fn_") _` mp_tac >> simp_tac bool_ss [EVERY_MEM]
QED

Theorem runtime_grouped_package_region_windows:
  run_grouped_lowering groups ints fb policy "__entry" = SOME unit /\
  EVERY group_entry_labels_ok groups /\
  LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = (FST pkg,[]) /\ k = FST pkg
    | ExternalDefaults common entries specs off =>
        row = (common.ec_common_label, MAP (\(_,k,_,_). k) entries)) groups rows /\
  EVERY (isPREFIX "fn_") (FLAT (MAP SND rows) ++ MAP FST rows) /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  EVERY (\g. case g of
    ExternalSingle sel (k,ce,args,cds,pay,nr,key,trans,view,ss,rt) =>
      ce.ce_ctor_exit_label = NONE /\
      (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
        peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty ss st)))
  | ExternalDefaults common entries specs offset =>
      common.ec_env.ce_ctor_exit_label = NONE /\
      (!env ty st. env.ce_func_defaults = common.ec_env.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
        peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty common.ec_body st))) /\
      (!e ct st. MEM e (MAP (\(_,_,d). d) specs) /\ compile_state_ok st ==>
        peak_target_region_step window {} {} st (SND (compile_expr common.ec_env ct e st)))) groups /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,ss,rt) =>
    !st. compile_state_ok st ==> peak_target_region_step window {} {} st
      (SND (compile_fallback_body ce pay nr key tr vw ss rt st))) /\
  EVERY (\(k,ce,ps,buf,nr,key,tr,vw,ctor,im,ss,rt).
    !st. compile_state_ok st ==> peak_target_region_step window {} {} st
      (SND (compile_internal_function ce ps buf nr key tr vw ctor im ss rt st))) ints ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==> function_dalloca_windows window fn
Proof
  strip_tac >>
  `EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints)` by
    fs[internal_label_ok_def] >>
  drule_all runtime_group_phase_rows >> strip_tac >>
  drule_all runtime_group_rows_distinct >> strip_tac >>
  drule runtime_grouped_run_result >> strip_tac >>
  qabbrev_tac `labels = set (FLAT (MAP FST phases) ++ FLAT (MAP SND phases))` >>
  `!k. k IN labels ==> isPREFIX "fn_" k` by
    (qpat_assum `EVERY (isPREFIX "fn_") _` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[Abbr `labels`]) >>
  `?mid r. peak_target_region_step window labels labels (initial_compile_state "__entry") mid /\
            compile_internal_fn_bodies ints mid = (r,fin)` by
    (drule runtime_grouped_entry_region_cut >>
     disch_then (qspecl_then [`window`,`phases`,`labels`] mp_tac) >>
     `set (FLAT (MAP FST phases) ++ FLAT (MAP SND phases)) = labels` by simp[Abbr `labels`] >>
     simp[runtime_initial_entry_fresh, SUBSET_REFL] >>
     impl_tac >-
       (rpt strip_tac >> irule runtime_initial_external >> fs[EVERY_MEM, Abbr `labels`]) >>
     simp[]) >>
  rpt strip_tac >> irule runtime_finish_region_package >>
  goal_assum (drule_at (Pat `peak_target_region_step _ _ _ _ _`)) >>
  asm_simp_tac bool_ss [] >>
  qexistsl_tac [`unit.cu_context`,`data`,`fin`,`ints`] >> Cases_on `r` >> gvs[]
QED

Theorem runtime_ordinary_run_result[local]:
  run_lowering sels exts ints fb policy 0 0 [] info "__entry" = SOME unit ==>
  ?fin data.
    compile_generate_runtime sels exts ints fb Linear 0 0 [] info
      (initial_compile_state "__entry") = ((),fin) /\
    extract_context_with_internals "__entry" ints fin = SOME (unit.cu_context,data) /\
    lowering_context_ok unit.cu_context
Proof
  simp[run_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  rpt strip_tac >> gvs[lowering_policy_ok_def]
QED

Theorem runtime_ordinary_package_region_windows:
  run_lowering sels exts ints fb policy 0 0 [] info "__entry" = SOME unit /\
  MAP (FST o SND) sels = MAP FST exts /\
  EVERY (\p. isPREFIX "fn_" (FST p)) exts /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  EVERY (\(k,ce,args,cds,pay,nr,key,tr,vw,ss,rt).
    !st. compile_state_ok st ==> peak_target_region_step window {} {} st
      (SND (compile_external_function_body ce args nr key tr vw ss rt st))) exts /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,ss,rt) =>
    !st. compile_state_ok st ==> peak_target_region_step window {} {} st
      (SND (compile_fallback_body ce pay nr key tr vw ss rt st))) /\
  EVERY (\(k,ce,ps,buf,nr,key,tr,vw,ctor,im,ss,rt).
    !st. compile_state_ok st ==> peak_target_region_step window {} {} st
      (SND (compile_internal_function ce ps buf nr key tr vw ctor im ss rt st))) ints ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==> function_dalloca_windows window fn
Proof
  strip_tac >>
  `EVERY (\(sel,k,z). isPREFIX "fn_" k) sels` by
    (qpat_assum `MAP _ sels = MAP _ exts` (mp_tac o AP_TERM ``EVERY (isPREFIX "fn_")``) >>
     simp[EVERY_MAP, combinTheory.o_DEF, pairTheory.LAMBDA_PROD]) >>
  `ALL_DISTINCT (MAP FST exts)` by
    (irule externalEntryChecksTheory.runtime_ordinary_package_labels_distinct >>
     fs[internal_label_ok_def] >> metis_tac[]) >>
  drule runtime_ordinary_run_result >> strip_tac >>
  qabbrev_tac `labels = set (MAP FST exts)` >>
  `!k. k IN labels ==> isPREFIX "fn_" k` by
    (simp[Abbr `labels`, MEM_MAP] >> fs[EVERY_MEM] >> metis_tac[]) >>
  `?mid r. peak_target_region_step window labels labels (initial_compile_state "__entry") mid /\
            compile_internal_fn_bodies ints mid = (r,fin)` by
    (drule runtime_ordinary_entry_region_cut >>
     disch_then (qspecl_then [`window`,`labels`] mp_tac) >>
     `set (MAP FST exts) = labels` by simp[Abbr `labels`] >>
     simp[runtime_initial_entry_fresh, SUBSET_REFL] >>
     impl_tac >-
       (rpt strip_tac >> irule runtime_initial_external >>
        fs[Abbr `labels`, EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
     simp[]) >>
  rpt strip_tac >> irule runtime_finish_region_package >>
  goal_assum (drule_at (Pat `peak_target_region_step _ _ _ _ _`)) >>
  asm_simp_tac bool_ss [] >>
  qexistsl_tac [`unit.cu_context`,`data`,`fin`,`ints`] >> Cases_on `r` >> gvs[]
QED

(* Invert the selected runner before using the shared internal-tail and
   extraction proof. The two cuts account for different entry scaffolding. *)
Theorem runtime_run_package_windows[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  source_typing_ok source_tops am tx /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) /\
  exts = MAP (set_external_package_target target o package_external_fn source_tops tr keys)
      (FST (classify_functions source_tops)) /\
  sels = build_selectors (type_env source_tops) (FST (classify_functions source_tops)) /\
  groups = MAP (package_external_group source_tops target tr keys)
      (FST (classify_functions source_tops)) /\
  fb = set_fallback_package_target target
     (package_fallback_fn source_tops tr keys (FST (SND (SND (classify_functions source_tops))))) /\
  ints = MAP (set_internal_package_target target o package_internal_fn source_tops tr keys F 0)
         (order_internals order (FST (SND (classify_functions source_tops)))) /\
  (run_grouped_lowering groups ints fb policy "__entry" = SOME unit \/
   run_lowering sels exts ints fb policy 0 0 [] info "__entry" = SOME unit) ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==> function_dalloca_windows window fn
Proof
  ntac 9 (disch_then (CONJUNCTS_THEN2 assume_tac mp_tac)) >>
  `EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints)` by
    (qpat_x_assum `ints = _` SUBST1_TAC >> MATCH_ACCEPT_TAC runtime_internal_descriptor_labels) >>
  `EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
      !s. compile_state_ok s ==>
          peak_target_region_step window {} {} s
            (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s))) ints` by
    (qpat_x_assum `ints = _` SUBST1_TAC >> drule_all runtime_internal_body_regions >> simp[]) >>
  disch_tac >>
  `?mid r a p fin data.
      peak_target_region_step window a p (initial_compile_state "__entry") mid /\
      compile_internal_fn_bodies ints mid = (r,fin) /\
      (!k. k IN a ==> isPREFIX "fn_" k) /\
      (!k. k IN p ==> isPREFIX "fn_" k) /\
      extract_context_with_internals "__entry" ints fin = SOME (unit.cu_context,data) /\
      lowering_context_ok unit.cu_context` suffices_by
    (rpt strip_tac >> irule runtime_finish_region_package >>
     goal_assum (drule_at (Pat `peak_target_region_step _ _ _ _ _`)) >>
     asm_simp_tac bool_ss [] >>
     qexistsl_tac [`unit.cu_context`,`data`,`fin`,`ints`] >> Cases_on `r` >> gvs[]) >>
  qpat_x_assum `run_grouped_lowering _ _ _ _ _ = _ \/ _` strip_assume_tac
  >- (drule runtime_grouped_run_result >> strip_tac >>
      drule_all runtime_grouped_package_cut >> strip_tac >>
      qexistsl_tac [`mid`,`r`,`a`,`p`,`fin`,`data`] >> asm_simp_tac bool_ss []) >>
  drule runtime_ordinary_run_result >> strip_tac >>
  drule_all runtime_ordinary_package_cut >> strip_tac >>
  qexistsl_tac [`mid`,`r`,`a`,`p`,`fin`,`data`] >> asm_simp_tac bool_ss []
QED

Theorem lower_vyper_runtime_unit_dalloca_windows_for:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  lower_vyper_runtime_unit source_tops policy = SOME unit /\
  source_typing_ok source_tops am tx /\ (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==>
    function_dalloca_windows window fn
Proof
  rpt strip_tac >> irule runtime_run_package_windows >>
  asm_simp_tac bool_ss [] >>
  goal_assum (drule_at (Pat `source_typing_ok _ _ _`)) >>
  goal_assum (drule_at (Pat `MEM _ _`)) >>
  simp[] >>
  qexistsl_tac [
    `build_dense_entry_info (build_selectors (type_env source_tops) (FST (classify_functions source_tops)))
      (MAP (set_external_package_target policy.rpol_target o
            package_external_fn source_tops T (K global_nonreentrant_slot))
        (FST (classify_functions source_tops)))`,
    `K global_nonreentrant_slot`,
    `runtime_internal_order source_tops (FST (SND (classify_functions source_tops)))`,
    `policy`, `policy.rpol_target`, `T`] >>
  qpat_x_assum `lower_vyper_runtime_unit _ _ = _` mp_tac >>
  Cases_on `classify_functions source_tops` >> PairCases_on `r` >>
  simp[lower_vyper_runtime_unit_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem lower_vyper_runtime_unit_dalloca_windows:
  lower_vyper_runtime_unit source_tops policy = SOME unit /\
  runtime_extend_free source_tops /\
  source_typing_ok source_tops am tx /\ runtime_blueprint_free source_tops ==>
  !fn bb. MEM fn unit.cu_context.ctx_functions /\ MEM bb fn.fn_blocks ==>
    dalloca_windows (\chunk k. raw_call_dalloca_chunk chunk k \/
                                create_copy_dalloca_chunk chunk k) bb.bb_instructions
Proof
  strip_tac >>
  qmatch_goalsub_abbrev_tac `dalloca_windows window _` >>
  `!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1` by
    simp[Abbr `window`] >>
  `!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5` by
    simp[Abbr `window`] >>
  `!mut nr rr name args ds ret ss.
     MEM (FunctionDecl Internal mut nr rr name args ds ret ss) source_tops ==>
     ~EXISTS stmt_has_extend ss` by
    metis_tac[runtime_extend_free_def, function_visibility_distinct] >>
  fs[source_typing_ok_def] >>
  `(?chunk. create_blueprint_dalloca_chunk chunk 1 /\ ~window chunk 1) ==>
   !mut nr rr name args ds ret ss.
     MEM (FunctionDecl Internal mut nr rr name args ds ret ss) source_tops ==>
     ~supported_stmts_expr_exists blueprint_create_root ss /\
     EVERY (\d. ~supported_expr_exists blueprint_create_root d) ds` by
    (disch_tac >>
     drule runtime_blueprint_free_internal >> simp[]) >>
  qpat_x_assum `lower_vyper_runtime_unit _ _ = _` mp_tac >>
  simp[lower_vyper_runtime_unit_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  rpt strip_tac >>
  FIRST (map (drule o REWRITE_RULE [GSYM AND_IMP_INTRO])
    [run_grouped_lowering_dalloca_windows, run_lowering_dalloca_windows]) >>
  disch_then (qspecl_then [`window`, `fn`, `bb`] mp_tac) >>
  (impl_tac >-
    (simp[] >>
     FIRST [irule dalloca_windows_generate_grouped_runtime,
            irule dalloca_windows_generate_runtime] >>
     rpt conj_tac >>
     qpat_assum `classify_functions _ = _` (fn eq =>
       FIRST (map (irule o REWRITE_RULE
         [eq, pairTheory.FST, pairTheory.SND, runtime_external_package_windows_eq,
          NOT_FORALL_THM, NOT_IMP] o Q.INST_TYPE [`:'a` |-> `:160 word`])
         [dalloca_windows_packaged_groups, dalloca_windows_packaged_internals,
          dalloca_windows_packaged_fallback, dalloca_windows_packaged_externals])) >>
     simp[] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     rename1 `check_contract F _ _ _ = SOME checked` >>
     map_every qexists_tac [`tx.target`, `checked`, `am.layouts`] >> simp[])) >>
  simp[]
QED

val [runtime_decode_bind, runtime_decode_ignore] = CONJUNCTS peak_stmt_decode_binds;

fun runtime_decode_tac facts special =
  rpt (FIRST (special @ [
    CHANGED_TAC (simp ([LET_THM, SF ETA_ss, GSYM comp_bind_def, peak_stmt_decode_emit,
      peak_extend_window_targets_mk_inst, venomStateTheory.get_label_def, DELETE_INSERT] @ facts)),
    irule (cj 3 peak_stmt_decode_emit) >>
      simp[peak_extend_window_targets_mk_inst, venomStateTheory.get_label_def],
    conj_tac, gen_tac, DISCH_THEN strip_assume_tac,
    first_assum (fn th => irule th >> simp facts >> NO_TAC),
    irule peak_stmt_decode_fresh_label >> BETA_TAC,
    irule peak_stmt_decode_fresh_var >> BETA_TAC,
    irule peak_stmt_decode_block >> BETA_TAC, irule peak_stmt_decode_block_ignore,
    irule runtime_decode_bind >> BETA_TAC, irule runtime_decode_ignore,
    CHANGED_TAC pairarg_tac,
    (fn g as (_,w) => if boolSyntax.is_cond (rand w)
      then CHANGED_TAC IF_CASES_TAC g else NO_TAC g),
    (fn g as (_,w) => if can TypeBase.dest_case (rand w)
      then CHANGED_TAC BasicProvers.TOP_CASE_TAC g else NO_TAC g)]));

Theorem runtime_decode_stmt_body[local,simp]:
  env.ce_ctor_exit_label = NONE ==>
  peak_stmt_decode reserved t p (compile_stmts env NoLoop ty fbody)
Proof
  strip_tac >> irule peak_stmt_decode_lift >>
  qexists_tac `peak_stmt_targets env NoLoop` >>
  simp[peak_stmt_targets_def, peak_stmt_decode_stmts]
QED

Theorem runtime_decode_positional_args[local,simp]:
  !args ce off. peak_stmt_decode reserved t p (compile_register_positional_args ce args off)
Proof
  Induct >> simp[compile_register_positional_args_def] >>
  gen_tac >> PairCases_on `h` >> simp[compile_register_positional_args_def] >>
  runtime_decode_tac [] []
QED

Theorem runtime_decode_materialize_params[local,simp]:
  !params ce p. peak_stmt_decode reserved t p (materialize_internal_params ce params)
Proof
  Induct >> simp[materialize_internal_params_def] >>
  gen_tac >> PairCases_on `h` >> simp[materialize_internal_params_def] >>
  runtime_decode_tac [] []
QED

Theorem runtime_decode_internal_prologue[local,simp]:
  !params ce idx p. peak_stmt_decode reserved t p (compile_internal_prologue_args ce params idx)
Proof
  Induct >> simp[compile_internal_prologue_args_def] >>
  Cases >> simp[compile_internal_prologue_args_def] >> runtime_decode_tac [] []
QED

Theorem runtime_decode_guarded_body[local,simp]:
  ce.ce_ctor_exit_label = NONE ==>
  peak_stmt_decode reserved t p (compile_guarded_body ce nr key tr view fbody ret)
Proof
  strip_tac >> simp[compile_guarded_body_def] >> runtime_decode_tac [] []
QED

Theorem runtime_decode_external_body[local,simp]:
  ce.ce_ctor_exit_label = NONE ==>
  peak_stmt_decode reserved t p (compile_external_function_body ce args nr key tr view fbody ret)
Proof
  strip_tac >> simp[compile_external_function_body_def] >>
  irule peak_stmt_decode_bind_result >> simp[] >>
  qexists_tac `\env. env.ce_ctor_exit_label = NONE` >> simp[] >>
  gen_tac >> Cases_on `compile_register_positional_args ce args 4 a` >>
  drule (cj 1 entryStateRelTheory.compile_register_positional_args_cenv) >>
  disch_then (mp_tac o AP_TERM ``\env:compile_env. env.ce_ctor_exit_label``) >> simp[]
QED

Theorem runtime_decode_common_body[local,simp]:
  ce.ce_ctor_exit_label = NONE ==>
  peak_stmt_decode reserved t p (compile_common_function_body ce args kwvars nr key tr view fbody ret)
Proof
  simp[compile_common_function_body_def, GSYM compile_external_function_body_def,
       loweringRuntimeOpcodesTheory.register_kwarg_vars_defaults,
       cj 1 fragFuelRuntimeBodyTheory.compile_register_kwarg_vars_ptrs]
QED

Theorem runtime_decode_fallback_body[local,simp]:
  ce.ce_ctor_exit_label = NONE ==>
  peak_stmt_decode reserved t p (compile_fallback_body ce pay nr key tr view fbody ret)
Proof
  strip_tac >> simp[compile_fallback_body_def] >> runtime_decode_tac [] []
QED

Theorem runtime_decode_prologue_bind[local]:
  ce.ce_ctor_exit_label = NONE /\
  (!pr. (FST pr).ce_ctor_exit_label = NONE ==> peak_stmt_decode reserved t p (k pr)) ==>
  peak_stmt_decode reserved t p (comp_bind (compile_internal_prologue_args ce params idx) k)
Proof
  strip_tac >> irule peak_stmt_decode_bind_result >> simp[] >>
  qexists_tac `\pr. (FST pr).ce_ctor_exit_label = NONE` >>
  simp[] >> gen_tac >> Cases_on `compile_internal_prologue_args ce params idx a` >>
  drule compile_internal_prologue_args_ctor_exit >> simp[]
QED

Theorem runtime_decode_internal_body:
  ce.ce_ctor_exit_label = NONE ==>
  peak_stmt_decode reserved t p
    (compile_internal_function ce params buf nr key tr view ctor_mode ilen fbody ret)
Proof
  strip_tac >> simp[compile_internal_function_def, fragFuelTheory.comp_bind_return] >>
  runtime_decode_tac [] [irule runtime_decode_prologue_bind >> BETA_TAC >> simp[]]
QED

Theorem runtime_internal_scope_certificates:
  !ints.
  EVERY (internal_fn_shape_mode_ok F) ints /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) /\
  EVERY (\(_,ce,_,_,_,_,_,_,_,_,_,_). ce.ce_ctor_exit_label = NONE) ints ==>
  EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,ss,rt).
    !a. compile_state_ok a /\ shape_state a /\ a.cs_current_bb = lbl ==>
      peak_target_region_step (\chunk k. T) {} {} a
        (SND (compile_internal_function ce ps buf nr key tr vw ctor im ss rt a)) /\
      peak_scope_step {} a
        (SND (compile_internal_function ce ps buf nr key tr vw ctor im ss rt a)) /\
      shape_state (SND (compile_internal_function ce ps buf nr key tr vw ctor im ss rt a))) ints
Proof
  Induct >- simp[internal_fn_descriptors_def] >>
  qx_gen_tac `pkg` >> PairCases_on `pkg` >>
  simp[internal_fn_descriptors_def, internal_fn_shape_mode_ok_def] >>
  rpt strip_tac >>
  qabbrev_tac `m = compile_internal_function pkg1 pkg2 pkg3 pkg4 pkg5
                     pkg6 pkg7 pkg8 pkg9 pkg10 pkg11`
  >- (`peak_stmt_decode [] {} {} m` by
        simp[Abbr `m`, runtime_decode_internal_body] >>
      fs[peak_stmt_decode_closed])
  >- (qunabbrev_tac `m` >> irule peak_compile_internal_body_scope >>
      fs[shape_state_def, peak_stmt_targets_def]) >>
  `shape_mode_step F T compiler_label (\st. internal_label_ok st.cs_current_bb)
      m (\x st. T)` by simp[Abbr `m`, compile_internal_function_shape_mode] >>
  Cases_on `m a` >> fs[shape_mode_step_def] >> metis_tac[]
QED

Theorem runtime_scope_initial_slice:
  lbl NOTIN compiler_labels_future 0 /\
  peak_scope_step t (initial_compile_state lbl) mid /\
  (!k. k IN t ==> k NOTIN compiler_labels_future 0) /\
  fn.fn_blocks = order_abi_encode_blocks (all_blocks mid) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
  ?opening j mids root ready.
    extend_restore_ok fn.fn_blocks opening j mids closing r /\
    extend_decode_window_ok fn opening j mids closing r /\
    inl_restore_confined fn opening j mids closing r /\
    (EL j opening.bb_instructions).inst_outputs = [root] /\
    cs_extends (initial_compile_state lbl) ready /\ opening.bb_label = ready.cs_current_bb /\
    TAKE j opening.bb_instructions = ready.cs_current_insts /\
    shape_base_state ready /\
    (!v. v IN pointer_derived_vars fn {root} ==> ~not_fresh_at ready v) /\
    (ALL_DISTINCT (fn_labels fn) /\ fn_inst_ids_distinct fn ==>
      inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {root}))
Proof
  strip_tac >>
  `cs_extends (initial_compile_state lbl) mid` by
    fs[peak_scope_step_def, peak_target_emit_step_def] >>
  drule cs_extends_block_stream >> strip_tac >>
  irule runtime_scope_region_slice >>
  asm_rewrite_tac [] >>
  simp[initial_compile_state_def, compile_state_ok_def, bound_labels_def,
       DISJOINT_ALT, state_insts_def, all_blocks_def] >>
  qexistsl_tac [`t`,`mid`] >>
  fs[initial_compile_state_def, compile_state_ok_def, bound_labels_def,
     DISJOINT_ALT, state_insts_def, all_blocks_def]
QED

Theorem runtime_decode_entry_checks[local,simp]:
  peak_stmt_decode reserved t p (compile_entry_checks cds pay)
Proof
  simp[compile_entry_checks_def] >> runtime_decode_tac [] []
QED

Triviality runtime_decode_external_fn_body[simp]:
  ce.ce_ctor_exit_label = NONE ==>
  peak_stmt_decode reserved t p (compile_external_fn_body
    (ce,args,cds,pay,nr,key,tr,vw,ss,rt))
Proof
  simp[compile_external_fn_body_def] >> strip_tac >>
  irule runtime_decode_ignore >> simp[]
QED

Theorem runtime_decode_external_entries[local]:
  !exts t p. ALL_DISTINCT (MAP FST exts) /\ set (MAP FST exts) SUBSET t /\ set (MAP FST exts) SUBSET p /\
    EVERY (\(k,ce,args,cds,pay,nr,key,tr,vw,ss,rt). ce.ce_ctor_exit_label = NONE) exts ==>
    peak_stmt_decode reserved t p (compile_external_fn_bodies exts)
Proof
  Induct >> simp[compile_external_fn_bodies_def] >>
  gen_tac >> PairCases_on `h` >> simp[Once compile_external_fn_bodies_def, INSERT_SUBSET] >>
  runtime_decode_tac [INSERT_SUBSET, SUBSET_DEF, DELETE_NON_ELEMENT_RWT] []
QED

Theorem runtime_decode_fallback_case[local]:
  (case fb of NONE => T | SOME (ce,pay,nr,key,trans,view,fbody,rt) =>
    ce.ce_ctor_exit_label = NONE) ==>
  peak_stmt_decode reserved t p
    (case fb of NONE => compile_empty_revert
      | SOME (ce,pay,nr,key,trans,view,fbody,rt) =>
          compile_fallback_body ce pay nr key trans view fbody rt)
Proof
  Cases_on `fb` >> simp[]
  >- (simp[stmtLoweringTheory.compile_empty_revert_def] >> runtime_decode_tac [] []) >>
  PairCases_on `x` >> simp[]
QED

Theorem runtime_decode_fallback_after[local]:
  k IN t /\ k NOTIN p /\ peak_stmt_decode reserved t p m /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,trans,view,fbody,rt) =>
    ce.ce_ctor_exit_label = NONE) ==>
  peak_stmt_decode reserved t (k INSERT p)
    (comp_ignore_bind m
      (comp_ignore_bind (new_block k)
        (case fb of NONE => compile_empty_revert
         | SOME (ce,pay,nr,key,trans,view,fbody,rt) =>
              compile_fallback_body ce pay nr key trans view fbody rt)))
Proof
  strip_tac >> simp[Once comp_ignore_bind_def] >>
  once_rewrite_tac[INSERT_SING_UNION] >> once_rewrite_tac[UNION_COMM] >>
  irule peak_stmt_decode_partition >> simp[DISJOINT_ALT] >>
  qexists_tac `K T` >> simp[] >>
  irule peak_stmt_decode_block_ignore >> simp[runtime_decode_fallback_case]
QED

Theorem runtime_decode_initial_slice:
  lbl NOTIN compiler_labels_future 0 /\
  peak_decode_region_step [] t (initial_compile_state lbl) mid /\
  (!k. k IN t ==> k NOTIN compiler_labels_future 0) /\
  fn.fn_blocks = order_abi_encode_blocks (all_blocks mid) ==>
  function_decode_windows fn
Proof
  strip_tac >>
  `cs_extends (initial_compile_state lbl) mid` by
    fs[peak_decode_region_step_def, peak_target_emit_step_def] >>
  drule cs_extends_block_stream >> strip_tac >>
  irule runtime_decode_region_slice_windows >>
  qexistsl_tac [`initial_compile_state lbl`,`t`,`mid`,`all_blocks mid`] >>
  fs[initial_compile_state_def, compile_state_ok_def, bound_labels_def,
     DISJOINT_ALT, state_insts_def, all_blocks_def]
QED

Theorem runtime_decode_finish[local]:
  peak_target_region_step (\chunk k. T) a p (initial_compile_state "__entry") mid /\
  peak_decode_region_step [] a (initial_compile_state "__entry") mid /\
  (!k. k IN a ==> isPREFIX "fn_" k) /\ (!k. k IN p ==> isPREFIX "fn_" k) /\
  compile_internal_fn_bodies ints mid = (r,fin) /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  EVERY (\(k,ce,ps,buf,nr,key,tr,vw,ctor,im,ss,rt). ce.ce_ctor_exit_label = NONE) ints /\
  extract_context_with_internals "__entry" ints fin = SOME (ctx,data) /\
  lowering_context_ok ctx ==>
  !fn. MEM fn ctx.ctx_functions ==> function_decode_windows fn
Proof
  rpt strip_tac >>
  `ALL_DISTINCT (ctx_fn_names ctx)` by fs[lowering_context_ok_def] >>
  irule (SIMP_RULE bool_ss [EVAL ``isPREFIX "internal " "__entry"``]
    (Q.INST [`entry` |-> `"__entry"`, `property` |-> `function_decode_windows`,
    `P` |-> `\st. T`,
    `cert` |-> `peak_decode_region_step [] {}`] runtime_finish_certified_package)) >>
  conj_tac
  >- (rpt strip_tac >> irule runtime_decode_region_slice_windows >> metis_tac[NOT_IN_EMPTY]) >>
  qexistsl_tac [`a`,`ctx`,`data`,`fin`,`ints`,`mid`,`p`,`r`,`\chunk k. T`] >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> irule runtime_decode_initial_slice >>
      qexistsl_tac [`"__entry"`,`mid`,`a`] >>
      simp[runtime_initial_entry_fresh] >>
      metis_tac[runtime_entry_label_namespaces, runtime_future_label_prefix]) >>
  simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `pkg` >> PairCases_on `pkg` >>
  simp[] >> rpt strip_tac >>
  qpat_assum `EVERY (\(_,ce,_,_,_,_,_,_,_,_,_,_). _) ints`
    (mp_tac o SIMP_RULE bool_ss [EVERY_MEM]) >>
  disch_then (qspec_then `(pkg0,pkg1,pkg2,pkg3,pkg4,pkg5,pkg6,pkg7,pkg8,pkg9,pkg10,pkg11)` mp_tac) >>
  simp[] >>
  disch_then (mp_tac o MATCH_MP (Q.INST [
    `reserved` |-> `[]`,`t` |-> `{}`,`p` |-> `{}`,
    `params` |-> `pkg2`,`buf` |-> `pkg3`,`nr` |-> `pkg4`,`key` |-> `pkg5`,
    `tr` |-> `pkg6`,`view` |-> `pkg7`,`ctor_mode` |-> `pkg8`,`ilen` |-> `pkg9`,
    `fbody` |-> `pkg10`,`ret` |-> `pkg11`] runtime_decode_internal_body)) >>
  simp[peak_stmt_decode_closed]
QED

Theorem runtime_decode_create_kwargs[local,simp]:
  !specs ce p. peak_stmt_decode reserved t p (compile_create_kwarg_allocas ce specs)
Proof
  Induct >> simp[compile_create_kwarg_allocas_def] >>
  gen_tac >> PairCases_on `h` >> simp[compile_create_kwarg_allocas_def] >>
  runtime_decode_tac [] []
QED

Theorem runtime_decode_init_kwargs[local,simp]:
  !vars ce off n hi p. peak_stmt_decode reserved t p (compile_init_kwargs ce vars off n hi)
Proof
  Induct >> simp[compile_init_kwargs_def] >>
  gen_tac >> PairCases_on `h` >> simp[Once compile_init_kwargs_def] >>
  runtime_decode_tac [peak_stmt_decode_control_ops] []
QED

Theorem runtime_decode_entry_kwargs[local,simp]:
  k IN t ==> peak_stmt_decode reserved t p (compile_entry_point_kwargs ce vars off n k)
Proof
  simp[compile_entry_point_kwargs_def] >> runtime_decode_tac [] []
QED

Theorem runtime_decode_group_entries[local]:
  !entries t p. common.ec_common_label IN t /\
    ALL_DISTINCT (MAP (\(_,k,_,_). k) entries) /\
    set (MAP (\(_,k,_,_). k) entries) SUBSET t /\
    set (MAP (\(_,k,_,_). k) entries) SUBSET p ==>
    peak_stmt_decode reserved t p (compile_group_entries method entries common vars off)
Proof
  Induct >> simp[compile_group_entries_def] >>
  gen_tac >> PairCases_on `h` >>
  simp[Once compile_group_entries_def, compile_selector_case_def, INSERT_SUBSET,
       comp_ignore_bind_def, comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
  runtime_decode_tac [INSERT_SUBSET, SUBSET_DEF, DELETE_NON_ELEMENT_RWT] [] >> gvs[] >>
  first_x_assum irule >> simp[SUBSET_DEF, IN_DELETE] >> IF_CASES_TAC >> gvs[IN_DELETE] >> metis_tac[]
QED

Theorem runtime_decode_partition_ignore[local]:
  DISJOINT p q /\ peak_stmt_decode reserved t p m /\ peak_stmt_decode reserved t q n ==>
  peak_stmt_decode reserved t (p UNION q) (comp_ignore_bind m n)
Proof
  simp[comp_ignore_bind_def] >> strip_tac >>
  irule peak_stmt_decode_partition >> simp[] >> qexists_tac `K T` >> simp[]
QED

Theorem runtime_decode_return_post[local]:
  peak_stmt_decode reserved t p m ==>
  peak_stmt_decode reserved t p (comp_bind m (\x. comp_return (f x)))
Proof
  strip_tac >> irule (REWRITE_RULE [UNION_EMPTY]
    (Q.INST [`q` |-> `{}`] peak_stmt_decode_partition)) >>
  simp[] >> qexists_tac `K T` >> simp[]
QED

Triviality runtime_decode_selector_case:
  k IN t /\ peak_stmt_decode reserved t {} action ==>
  peak_stmt_decode reserved t {k} (compile_selector_case method sel k action)
Proof
  rpt strip_tac >>
  simp[compile_selector_case_def, comp_ignore_bind_def, comp_bind_assoc,
       fragFuelTheory.comp_bind_return] >>
  runtime_decode_tac [DELETE_NON_ELEMENT_RWT] [] >>
  irule peak_stmt_decode_mono >> qexistsl_tac [`{}`,`t`] >> simp[SUBSET_DEF]
QED

Theorem runtime_decode_external_groups[local]:
  !groups rows method t.
    LIST_REL (\g row. case g of
      ExternalSingle (sel,k,z) (lbl,ce,args,cds,pay,nr,key,tr,vw,ss,rt) =>
        FST row = [k] /\ ce.ce_ctor_exit_label = NONE
    | ExternalDefaults common entries specs off =>
        FST row = MAP (\(_,k,_,_). k) entries /\ common.ec_common_label IN t) groups rows /\
    ALL_DISTINCT (FLAT (MAP FST rows)) /\ set (FLAT (MAP FST rows)) SUBSET t ==>
    peak_stmt_decode reserved t (set (FLAT (MAP FST rows))) (compile_external_groups method groups)
Proof
  Induct >- (Cases >> simp[compile_external_groups_def]) >>
  gen_tac >> Cases >> simp[] >> Cases_on `h` >>
  simp[LIST_TO_SET_APPEND, ALL_DISTINCT_APPEND, UNION_SUBSET] >>
  rpt gen_tac >> strip_tac
  >- (rename1 `ExternalSingle sel pkg` >> PairCases_on `sel` >> PairCases_on `pkg` >>
      gvs[compile_external_groups_def, INSERT_SUBSET] >>
      ONCE_REWRITE_TAC [INSERT_SING_UNION] >>
      irule runtime_decode_partition_ignore >> simp[DISJOINT_ALT] >>
      irule runtime_decode_selector_case >> simp[]) >>
  simp[compile_external_groups_def] >>
  irule runtime_decode_bind >> simp[] >>
  gen_tac >> BETA_TAC >> irule runtime_decode_partition_ignore >>
  simp[DISJOINT_ALT] >>
  conj_tac >-
    (irule runtime_decode_group_entries >> qpat_assum `FST _ = _` (rewrite_tac o single o SYM) >> simp[]) >>
  irule runtime_decode_return_post >> first_x_assum irule >> simp[]
QED

Theorem runtime_decode_group_dispatch[local]:
  fb IN t /\
  (!method. peak_stmt_decode reserved t p (compile_external_groups method groups)) ==>
  peak_stmt_decode reserved t p (compile_group_dispatch_linear groups fb)
Proof
  strip_tac >>
  `!u q method. t SUBSET u /\ p SUBSET q ==>
    peak_stmt_decode reserved u q
      (comp_bind (compile_external_groups method groups) (\jobs.
        comp_ignore_bind (emit_inst JMP [Label fb] []) (comp_return jobs)))` by
    (rpt strip_tac >> irule (REWRITE_RULE [UNION_EMPTY]
       (Q.INST [`q` |-> `{}`] peak_stmt_decode_partition)) >>
     simp[] >> conj_tac
     >- (qexists_tac `K T` >> simp[] >>
         gen_tac >> irule runtime_decode_ignore >> simp[] >>
         irule (cj 3 peak_stmt_decode_emit) >> simp[peak_extend_window_targets_mk_inst] >>
         fs[SUBSET_DEF]) >>
     irule peak_stmt_decode_mono >> qexistsl_tac [`p`,`t`] >> simp[]) >>
  simp[compile_group_dispatch_linear_def] >>
  irule (REWRITE_RULE [UNION_EMPTY]
    (Q.INST [`p` |-> `{}`] peak_stmt_decode_partition)) >>
  simp[] >> conj_tac >- (qexists_tac `K T` >> simp[]) >>
  simp[compile_linear_dispatch_prefix_def] >> runtime_decode_tac [] []
QED

Definition runtime_decode_job_label_def[local]:
  runtime_decode_job_label job l <=>
    case job of
      ExternalLegacyJob (k,ce,args,cds,pay,nr,key,tr,vw,ss,rt) =>
        k = l /\ ce.ce_ctor_exit_label = NONE
    | ExternalCommonJob c vars =>
        c.ec_common_label = l /\ c.ec_env.ce_ctor_exit_label = NONE
End

Theorem runtime_decode_jobs[local]:
  !jobs ls t. ALL_DISTINCT ls /\ set ls SUBSET t /\
    LIST_REL runtime_decode_job_label jobs ls ==>
    peak_stmt_decode reserved t (set ls) (compile_external_jobs jobs)
Proof
  Induct >- (Cases >> simp[compile_external_jobs_def]) >>
  gen_tac >> Cases >> simp[] >> Cases_on `h`
  >- (rename1 `ExternalLegacyJob pkg` >> PairCases_on `pkg` >>
      simp[Once compile_external_jobs_def, INSERT_SUBSET, runtime_decode_job_label_def] >>
      rpt strip_tac >> once_rewrite_tac[INSERT_SING_UNION] >>
      irule runtime_decode_partition_ignore >> simp[DISJOINT_ALT] >>
      rename1 `pkg0 = label` >> gvs[] >>
      match_mp_tac (SIMP_RULE (srw_ss()) []
        (Q.SPEC `[(label,pkg1,pkg2,pkg3,pkg4,pkg5,pkg6,pkg7,pkg8,pkg9,pkg10)]`
          runtime_decode_external_entries)) >> simp[]) >>
  simp[Once compile_external_jobs_def, INSERT_SUBSET, runtime_decode_job_label_def] >>
  runtime_decode_tac [DELETE_NON_ELEMENT_RWT, SUBSET_DEF] []
QED

Theorem runtime_scope_new_block_frame[local]:
  compile_state_ok a /\ label_external a lbl /\ lbl IN t /\
  new_block lbl a = (old,b) ==>
  peak_target_emit_step t a b /\ a.cs_next_var <= b.cs_next_var /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b)
Proof
  strip_tac >>
  conj_tac >- metis_tac[cj 15 peak_target_emit_step_rules] >>
  drule added_insts_new_block >> strip_tac >> gvs[ci_mono_def]
QED

Triviality runtime_no_restore_emit_ops:
  opc <> SETFMP ==>
  (!a. ci_mono a (SND (emit_op opc ops a)) /\
       EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a (SND (emit_op opc ops a)))) /\
  (!a. ci_mono a (SND (emit_void opc ops a)) /\
       EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a (SND (emit_void opc ops a))))
Proof
  strip_tac >> conj_tac >> gen_tac
  >- (Cases_on `emit_op opc ops a` >> drule added_insts_emit_op >> strip_tac >>
      simp[mk_inst_def]) >>
  Cases_on `emit_void opc ops a` >> drule added_insts_emit_void >> simp[mk_inst_def]
QED

Theorem runtime_scope_entry_checks_frame[local]:
  compile_state_ok a /\ compile_entry_checks cds pay a = ((),b) ==>
  peak_target_emit_step t a b /\ a.cs_next_var <= b.cs_next_var /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b)
Proof
  strip_tac >>
  `peak_target_region_step (\chunk k. T) t {} a b` by
    metis_tac[runtime_region_entry_checks, pairTheory.SND] >>
  conj_tac >- fs[peak_target_region_step_def] >>
  `!s. ci_mono s (SND (compile_entry_checks cds pay s)) /\
    EVERY (\i. i.inst_opcode <> SETFMP) (added_insts s (SND (compile_entry_checks cds pay s)))` by
    (Cases_on `pay` >> Cases_on `cds > 4` >> simp[compile_entry_checks_def] >>
     rpt (FIRST [ho_match_mp_tac added_insts_bind_every >> conj_tac,
                 ho_match_mp_tac added_insts_ignore_every >> conj_tac,
                 CHANGED_TAC (simp[runtime_no_restore_emit_ops, added_insts_return_every]),
                 gen_tac])) >>
  first_x_assum (qspec_then `a` mp_tac) >> simp[ci_mono_def]
QED

Triviality runtime_scope_external_fn_body:
  compile_state_ok a /\ shape_base_state a /\
  cenv_static_mode_ok F ce /\ ce.ce_return_pc = NONE /\ ce.ce_ctor_exit_label = NONE ==>
  peak_scope_step t a
    (SND (compile_external_fn_body (ce,args,cds,pay,nr,key,tr,vw,ss,rt) a))
Proof
  strip_tac >> simp[compile_external_fn_body_def, comp_ignore_bind_def, comp_bind_def] >>
  Cases_on `compile_entry_checks cds pay a` >> simp[] >>
  rename1 `compile_entry_checks cds pay a = (x,b)` >> Cases_on `x` >>
  drule_all runtime_scope_entry_checks_frame >> disch_then (qspec_then `t` strip_assume_tac) >>
  irule peak_scope_step_prepend_no_restore >> qexists_tac `b` >> simp[] >>
  irule peak_compile_external_body_scope >>
  fs[peak_target_emit_step_def, peak_stmt_targets_def] >>
  `shape_state a` by fs[shape_state_def] >>
  `shape_base_state b` by
    (mp_tac (Q.INST [`static` |-> `F`] compile_entry_checks_shape_mode) >>
     simp[shape_mode_step_def, shape_state_def] >> metis_tac[]) >>
  simp[cenv_static_ok_shape_ok_mode]
QED

Theorem runtime_scope_legacy_job[local]:
  compile_state_ok a /\ shape_state a /\ label_external a lbl /\ lbl IN t /\
  cenv_static_mode_ok F ce /\ ce.ce_return_pc = NONE /\ ce.ce_ctor_exit_label = NONE ==>
  peak_scope_step t a
    (SND (compile_external_fn_bodies [(lbl,ce,args,cds,pay,nr,key,tr,vw,ss,rt)] a))
Proof
  strip_tac >>
  simp[compile_external_fn_bodies_def, comp_ignore_bind_def, comp_bind_def,
       comp_return_def, pairTheory.ELIM_UNCURRY] >>
  Cases_on `new_block lbl a` >> simp[] >>
  rename1 `new_block lbl a = (old,b)` >>
  drule_all (Q.INST [`t` |-> `t`] runtime_scope_new_block_frame) >> strip_tac >>
  irule peak_scope_step_prepend_no_restore >> qexists_tac `b` >> simp[] >>
  irule runtime_scope_external_fn_body >>
  `shape_state b` by metis_tac[shape_state_new_block] >>
  fs[peak_target_emit_step_def, shape_state_def]
QED

Theorem runtime_scope_common_job[local]:
  compile_state_ok a /\ shape_state a /\ label_external a co.ec_common_label /\
  co.ec_common_label IN t /\ external_common_shape_mode_ok F co /\
  kwarg_vars_shape_mode F a vars /\ co.ec_env.ce_ctor_exit_label = NONE ==>
  peak_scope_step t a (SND (compile_external_jobs [ExternalCommonJob co vars] a))
Proof
  strip_tac >>
  simp[compile_external_jobs_def, comp_ignore_bind_def, comp_bind_def,
       comp_return_def, pairTheory.ELIM_UNCURRY] >>
  Cases_on `new_block co.ec_common_label a` >> simp[] >>
  rename1 `new_block co.ec_common_label a = (old,b)` >>
  drule_all runtime_scope_new_block_frame >> strip_tac >>
  irule peak_scope_step_prepend_no_restore >> qexists_tac `b` >> simp[] >>
  simp[compile_common_function_body_def, GSYM compile_external_function_body_def] >>
  irule peak_compile_external_body_scope >>
  conj_tac >~ [`compile_state_ok b`] >- fs[peak_target_emit_step_def] >>
  conj_tac >~ [`shape_base_state b`] >- metis_tac[shape_state_new_block, shape_state_def] >>
  conj_tac >~ [`cenv_shape_mode_ok F b _`] >-
     (irule (cj 1 compile_register_kwarg_vars_shape_mode) >>
      conj_tac >-
        (irule cenv_static_ok_shape_ok_mode >> fs[external_common_shape_mode_ok_def]) >>
      gvs[new_block_def, kwarg_vars_shape_mode_def, EVERY_MEM, pairTheory.FORALL_PROD,
          plain_operand_def, state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND,
          not_fresh_at_def] >> asm_rewrite_tac[]) >>
  simp[peak_stmt_targets_def, cj 1 fragFuelRuntimeBodyTheory.compile_register_kwarg_vars_ptrs]
QED

Triviality runtime_external_jobs_cons:
  compile_external_jobs (job::jobs) =
  comp_ignore_bind (compile_external_jobs [job]) (compile_external_jobs jobs)
Proof
  Cases_on `job` >> simp[compile_external_jobs_def, comp_ignore_bind_def, comp_bind_def,
    comp_return_def, FUN_EQ_THM, pairTheory.ELIM_UNCURRY]
QED

Triviality runtime_external_jobs_avoid_env:
  !jobs. EVERY (external_job_avoids_operand v) jobs ==>
    emit_avoids_operand v (K T) (compile_external_jobs jobs)
Proof
  Induct >- simp[compile_external_jobs_def] >>
  simp_tac std_ss [Once runtime_external_jobs_cons, EVERY_DEF] >>
  rpt strip_tac >>
  irule (Q.INST [`P` |-> `K T`] emit_avoids_operand_ignore) >> simp[] >>
  Cases_on `h`
  >- (rename1 `ExternalLegacyJob pkg` >> PairCases_on `pkg` >>
      fs[external_job_avoids_operand_def] >>
      simp[compile_external_jobs_def, compile_external_fn_bodies_def,
           compile_external_fn_body_def] >>
      rpt (irule (Q.INST [`P` |-> `K T`] emit_avoids_operand_ignore) >>
           simp[emit_avoids_operand_entry_checks]) >>
      simp[emit_avoids_operand_external_body]) >>
  fs[external_job_avoids_operand_def] >>
  simp[compile_external_jobs_def, compile_common_function_body_def,
       GSYM compile_external_function_body_def] >>
  rpt (irule (Q.INST [`P` |-> `K T`] emit_avoids_operand_ignore) >> simp[]) >>
  simp[emit_avoids_operand_external_body]
QED

Triviality runtime_external_job_shape_avoids:
  external_job_shape_mode_ok F a job /\ ~not_fresh_at a v ==>
  external_job_avoids_operand v job
Proof
  Cases_on `job`
  >- (rename1 `ExternalLegacyJob pkg` >> PairCases_on `pkg` >>
      fs[external_job_shape_mode_ok_def, external_fn_shape_mode_ok_def,
         external_job_avoids_operand_def] >>
      metis_tac[cenv_shape_mode_avoids_operand, cenv_static_ok_shape_ok_mode]) >>
  fs[external_job_shape_mode_ok_def, external_common_shape_mode_ok_def,
     external_job_avoids_operand_def] >>
  strip_tac >>
  irule (Q.INST [`static` |-> `F`] cenv_shape_mode_avoids_operand) >>
  qexists_tac `a` >> simp[] >>
  irule (cj 1 compile_register_kwarg_vars_shape_mode) >>
  simp[cenv_static_ok_shape_ok_mode]
QED

Triviality runtime_external_jobs_avoids:
  EVERY (external_job_shape_mode_ok F a) jobs /\ ~not_fresh_at a v ==>
  emit_avoids_operand v (K T) (compile_external_jobs jobs)
Proof
  strip_tac >> irule runtime_external_jobs_avoid_env >>
  fs[EVERY_MEM] >> metis_tac[runtime_external_job_shape_avoids]
QED

Theorem runtime_external_jobs_scope[local]:
  !jobs ls a. compile_state_ok a /\ shape_state a /\
    ALL_DISTINCT ls /\ set ls SUBSET t /\ (!l. MEM l ls ==> label_external a l) /\
    LIST_REL runtime_decode_job_label jobs ls /\
    EVERY (external_job_shape_mode_ok F a) jobs ==>
    peak_scope_step t a (SND (compile_external_jobs jobs a))
Proof
  Induct >-
    simp[compile_external_jobs_def, comp_return_def, peak_scope_step_no_restore,
         cj 2 peak_target_emit_step_rules, added_insts_def] >>
  qx_gen_tac `job` >> Cases >>
  simp_tac std_ss [LIST_REL_CONS1, LIST_REL_CONS2, EVERY_DEF] >>
  simp[INSERT_SUBSET] >> rpt strip_tac >>
  rename1 `runtime_decode_job_label job lbl` >>
  rename1 `LIST_REL runtime_decode_job_label jobs ls` >>
  qabbrev_tac `m = compile_external_jobs [job]` >>
  Cases_on `m a` >> rename1 `m a = (res,b)` >>
  `peak_scope_step t a b` by
    (Cases_on `job`
     >- (rename1 `ExternalLegacyJob pkg` >> PairCases_on `pkg` >>
         gvs[runtime_decode_job_label_def, external_job_shape_mode_ok_def,
             external_fn_shape_mode_ok_def, Abbr `m`, compile_external_jobs_def,
             comp_ignore_bind_def, comp_bind_def, comp_return_def, pairTheory.ELIM_UNCURRY] >>
         irule runtime_scope_legacy_job >> simp[]) >>
     fs[Abbr `m`, runtime_decode_job_label_def, external_job_shape_mode_ok_def] >>
     rename1 `compile_external_jobs [ExternalCommonJob common vars] a = _` >>
     mp_tac (Q.INST [`co` |-> `common`,`vars` |-> `vars`] runtime_scope_common_job) >>
     simp[]) >>
  `peak_stmt_decode [] t {lbl} m` by
    (mp_tac (Q.SPECL [`[job]`,`[lbl]`,`t`] (Q.INST [`reserved` |-> `[]`] runtime_decode_jobs)) >>
     simp[Abbr `m`]) >>
  `peak_target_region_step (\chunk k. T) t {lbl} a b` by
    (drule peak_stmt_decode_apply >> disch_then (qspec_then `a` mp_tac) >>
     simp[]) >>
  `!l. MEM l ls ==> label_external b l` by
    (rpt strip_tac >> irule peak_stmt_step_external >>
     qexistsl_tac [`a`,`{lbl}`,`t`,`\chunk k. T`] >> simp[] >> metis_tac[]) >>
  `shape_mode_step F F jump_label_ok
      (\st. EVERY (external_job_shape_mode_ok F st) [job]) m (\u st. T)` by
    simp[Abbr `m`, compile_external_jobs_shape_mode] >>
  `shape_mode_extends F F jump_label_ok a b /\ shape_state b` by
    (qpat_x_assum `shape_mode_step _ _ _ _ m _`
       (mp_tac o Q.SPECL [`a`,`res`,`b`] o REWRITE_RULE [shape_mode_step_def]) >>
     simp[]) >>
  `EVERY (external_job_shape_mode_ok F b) jobs` by
    (mp_tac (Q.SPECL [`jobs`]
       (Q.INST [`static` |-> `F`] external_jobs_shape_stable_mode)) >>
     simp[shape_mode_stable_def] >> metis_tac[]) >>
  qpat_x_assum `!ls a. _ ==> _` (qspecl_then [`ls`,`b`] mp_tac) >>
  simp[] >> impl_tac >- fs[peak_scope_step_def, peak_target_emit_step_def] >>
  strip_tac >>
  qpat_assum `m a = (res,b)` (assume_tac o ONCE_REWRITE_RULE [Abbr `m`]) >>
  simp[Once runtime_external_jobs_cons, comp_ignore_bind_def, comp_bind_def,
       pairTheory.ELIM_UNCURRY] >>
  irule peak_scope_step_append_avoiding >> qexists_tac `b` >> simp[] >>
  rpt strip_tac >>
  `emit_avoids_operand v (K T) (compile_external_jobs jobs)` by
    (irule runtime_external_jobs_avoids >> qexists_tac `a` >> simp[]) >>
  Cases_on `compile_external_jobs jobs b` >>
  fs[emit_avoids_operand_def] >> metis_tac[]
QED

Triviality runtime_scope_fallback:
  compile_state_ok a /\ shape_state a /\ label_external a lbl /\ lbl IN t /\
  fallback_shape_mode_ok F fb /\
  (case fb of NONE => T | SOME (ce,_,_,_,_,_,_,_) => ce.ce_ctor_exit_label = NONE) ==>
  peak_scope_step t a
    (SND (comp_ignore_bind (new_block lbl)
      (case fb of NONE => compile_empty_revert
       | SOME (ce,pay,nr,key,tr,vw,ss,rt) =>
           compile_fallback_body ce pay nr key tr vw ss rt) a))
Proof
  strip_tac >> Cases_on `new_block lbl a` >>
  rename1 `new_block lbl a = (old,b)` >>
  drule_all runtime_scope_new_block_frame >> strip_tac >>
  `compile_state_ok b` by fs[peak_target_emit_step_def] >>
  `shape_state b` by metis_tac[shape_state_new_block] >>
  simp[comp_ignore_bind_def, comp_bind_def] >>
  irule peak_scope_step_prepend_no_restore >> qexists_tac `b` >> simp[] >>
  Cases_on `fb`
  >- simp[peak_empty_revert_scope] >>
  PairCases_on `x` >> fs[fallback_shape_mode_ok_def] >>
  irule peak_compile_fallback_body_scope >>
  fs[peak_stmt_targets_def, shape_state_def, cenv_static_ok_shape_ok_mode]
QED

Triviality runtime_scope_jobs_fallback:
  compile_state_ok a /\ shape_state a /\ ALL_DISTINCT ls /\ set ls SUBSET t /\
  (!l. MEM l ls ==> label_external a l) /\
  lbl IN t /\ ~MEM lbl ls /\ label_external a lbl /\
  LIST_REL runtime_decode_job_label jobs ls /\
  EVERY (external_job_shape_mode_ok F a) jobs /\
  fallback_shape_mode_ok F fb /\
  (case fb of NONE => T | SOME (ce,_,_,_,_,_,_,_) => ce.ce_ctor_exit_label = NONE) ==>
  peak_scope_step t a
    (SND (comp_ignore_bind (compile_external_jobs jobs)
      (comp_ignore_bind (new_block lbl)
        (case fb of NONE => compile_empty_revert
         | SOME (ce,pay,nr,key,tr,vw,ss,rt) =>
             compile_fallback_body ce pay nr key tr vw ss rt)) a))
Proof
  strip_tac >>
  Cases_on `compile_external_jobs jobs a` >>
  rename1 `compile_external_jobs jobs a = (x,b)` >>
  `peak_scope_step t a b` by
    (drule_all (SPEC_ALL runtime_external_jobs_scope) >> simp[]) >>
  `compile_state_ok b` by fs[peak_scope_step_def, peak_target_emit_step_def] >>
  `shape_state b` by
    (mp_tac (Q.SPECL [`a`,`x`,`b`] (REWRITE_RULE [shape_mode_step_def]
       (Q.SPEC `jobs` (Q.INST [`static` |-> `F`] compile_external_jobs_shape_mode)))) >>
     simp[]) >>
  `label_external b lbl` by
    (`peak_stmt_decode [] t (set ls) (compile_external_jobs jobs)` by
       (irule runtime_decode_jobs >> simp[]) >>
     drule peak_stmt_decode_apply >> disch_then (qspec_then `a` mp_tac) >> simp[] >>
     strip_tac >> irule peak_stmt_step_external >>
     qexistsl_tac [`a`,`set ls`,`t`,`\chunk k. T`] >> simp[]) >>
  simp[Once comp_ignore_bind_def, Once comp_bind_def] >>
  irule peak_scope_step_append_avoiding >> qexists_tac `b` >>
  simp[] >> reverse conj_tac >- (irule runtime_scope_fallback >> simp[]) >>
  rpt strip_tac >>
  qmatch_goalsub_abbrev_tac `SND (tail b)` >>
  `emit_avoids_operand v (K T) tail` by
    (simp[Abbr `tail`] >> irule (Q.INST [`P` |-> `K T`] emit_avoids_operand_ignore) >>
     Cases_on `fb` >> simp[mk_inst_def] >>
     PairCases_on `x'` >> fs[fallback_shape_mode_ok_def] >>
     irule emit_avoids_operand_fallback_body >>
     irule (Q.INST [`static` |-> `F`] cenv_shape_mode_avoids_operand) >>
     qexists_tac `a` >> simp[cenv_static_ok_shape_ok_mode]) >>
  Cases_on `tail b` >> fs[emit_avoids_operand_def] >> metis_tac[]
QED

Triviality runtime_external_groups_cons:
  compile_external_groups method (g::groups) =
    (do head <- compile_external_groups method [g];
        tail <- compile_external_groups method groups;
        comp_return (head ++ tail)
     od)
Proof
  Cases_on `g`
  >- (rename1 `ExternalSingle sel pkg` >> PairCases_on `sel` >> PairCases_on `pkg` >>
      simp[compile_external_groups_def, comp_ignore_bind_def, comp_bind_def, comp_return_def,
           FUN_EQ_THM, pairTheory.ELIM_UNCURRY]) >>
  simp[compile_external_groups_def, comp_ignore_bind_def, comp_bind_def, comp_return_def,
       FUN_EQ_THM, pairTheory.ELIM_UNCURRY]
QED

Triviality runtime_scope_group_piece:
  compile_state_ok a /\ shape_state a /\ plain_operand a method /\
  external_group_shape_mode_ok F g /\
  (case g of
     ExternalSingle (sel,k,z) (lbl,ce,args,cds,pay,nr,key,tr,vw,ss,rt) =>
       ks = [k] /\ ce.ce_ctor_exit_label = NONE
   | ExternalDefaults common entries specs off =>
       ks = MAP (\(_,k,_,_). k) entries /\ common.ec_common_label IN t) /\
  ALL_DISTINCT ks /\ set ks SUBSET t /\
  (!l. MEM l ks ==> label_external a l) /\
  compile_external_groups method [g] a = (jobs,b) ==>
  peak_scope_step t a b /\
  (case g of ExternalSingle sel pkg => jobs = []
   | ExternalDefaults common entries specs off =>
       EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b))
Proof
  Cases_on `g`
  >- (rename1 `ExternalSingle sel pkg` >> PairCases_on `sel` >> PairCases_on `pkg` >>
      simp[compile_external_groups_def, comp_ignore_bind_def, comp_bind_def,
           comp_return_def, pairTheory.ELIM_UNCURRY, external_group_shape_mode_ok_def,
           external_fn_shape_mode_ok_def, INSERT_SUBSET] >>
      strip_tac >> gvs[] >>
      irule peak_scope_selector_case >>
      fs[shape_state_def, jump_label_ok_def, runtime_decode_external_fn_body,
           runtime_scope_external_fn_body]) >>
  strip_tac >>
  rename1 `compile_external_groups method
    [ExternalDefaults common entries specs off] a = (jobs,b)` >>
  Cases_on `compile_create_kwarg_allocas common.ec_env specs a` >>
  rename1 `compile_create_kwarg_allocas common.ec_env specs a = (vars,m)` >>
  Cases_on `compile_group_entries method entries common vars off m` >>
  rename1 `compile_group_entries method entries common vars off m = (u,n)` >>
  gvs[compile_external_groups_def, comp_ignore_bind_def, comp_bind_def,
      comp_return_def, pairTheory.ELIM_UNCURRY] >>
  `peak_target_emit_step t a m /\
   EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a m)` by
    metis_tac[peak_create_kwargs_frame, pairTheory.SND] >>
  `compile_state_ok m` by fs[peak_target_emit_step_def] >>
  `!l. MEM l (MAP (\(_,k,_,_). k) entries) ==> label_external m l` by
    (`peak_target_region_step (\chunk k. T) t {} a m` by
       metis_tac[runtime_region_create_kwargs, pairTheory.SND] >>
     rpt strip_tac >> irule peak_stmt_step_external >>
     qexistsl_tac [`a`,`{}`,`t`,`\chunk k. T`] >> fs[pairTheory.LAMBDA_PROD]) >>
  `peak_target_emit_step t m b /\
   EVERY (\i. i.inst_opcode <> SETFMP) (added_insts m b)` by
    (mp_tac (Q.INST [`a` |-> `m`,`common` |-> `common`,`entries` |-> `entries`,
       `method` |-> `method`,`vars` |-> `vars`,`off` |-> `off`]
       (INST_TYPE [alpha |-> ``:string``] peak_group_entries_frame)) >>
     fs[pairTheory.LAMBDA_PROD]) >>
  `peak_target_emit_step t a b` by metis_tac[cj 3 peak_target_emit_step_rules] >>
  `added_insts a b = added_insts a m ++ added_insts m b` by
    (irule added_insts_append >> fs[peak_target_emit_step_def]) >>
  `a.cs_next_var <= b.cs_next_var` by
    (mp_tac (Q.SPECL [`[ExternalDefaults common entries specs off]`,`method`]
       (Q.INST [`static` |-> `F`] compile_external_groups_shape_mode)) >>
     simp[] >>
     disch_then (mp_tac o Q.SPECL [`a`,`[ExternalCommonJob common vars]`,`b`] o
       REWRITE_RULE [shape_mode_step_def]) >>
     fs[compile_external_groups_def, comp_ignore_bind_def, comp_bind_def,
          comp_return_def, shape_mode_extends_def]) >>
  simp[EVERY_APPEND, peak_scope_step_no_restore]
QED

Triviality runtime_groups_avoids:
  shape_state a /\ plain_operand a method /\ ~not_fresh_at a v /\
  EVERY (external_group_shape_mode_ok F) groups ==>
  emit_avoids_operand v (EVERY (external_job_avoids_operand v))
    (compile_external_groups method groups)
Proof
  strip_tac >> irule emit_avoids_operand_external_groups >>
  conj_tac >- (fs[plain_operand_def] >> metis_tac[]) >>
  fs[EVERY_MEM] >> qx_gen_tac `g` >> strip_tac >>
  first_x_assum drule >> Cases_on `g`
  >- (rename1 `ExternalSingle sel pkg` >> PairCases_on `sel` >> PairCases_on `pkg` >>
      simp[external_group_shape_mode_ok_def, external_fn_shape_mode_ok_def] >>
      metis_tac[cenv_shape_mode_avoids_operand, cenv_static_ok_shape_ok_mode, shape_state_def]) >>
  simp[external_group_shape_mode_ok_def, external_common_shape_mode_ok_def] >>
  metis_tac[cenv_shape_mode_avoids_operand, cenv_static_ok_shape_ok_mode, shape_state_def]
QED

Definition runtime_dispatch_tail_def[local]:
  runtime_dispatch_tail lbl fb jobs =
    (do emit_inst JMP [Label lbl] [];
        compile_external_jobs jobs;
        new_block lbl;
        case fb of NONE => compile_empty_revert
         | SOME (ce,pay,nr,key,tr,vw,ss,rt) =>
             compile_fallback_body ce pay nr key tr vw ss rt
     od)
End

Triviality runtime_dispatch_tail_avoids:
  shape_state a /\ ~not_fresh_at a v /\
  EVERY (external_job_avoids_operand v) jobs /\ fallback_shape_mode_ok F fb ==>
  emit_avoids_operand v (K T) (runtime_dispatch_tail lbl fb jobs)
Proof
  strip_tac >> simp[runtime_dispatch_tail_def] >>
  rpt (irule (Q.INST [`P` |-> `K T`] emit_avoids_operand_ignore) >>
       simp[mk_inst_def, runtime_external_jobs_avoid_env]) >>
  Cases_on `fb` >> simp[] >>
  PairCases_on `x` >> fs[fallback_shape_mode_ok_def] >>
  irule emit_avoids_operand_fallback_body >>
  irule (Q.INST [`static` |-> `F`] cenv_shape_mode_avoids_operand) >>
  qexists_tac `a` >> simp[cenv_static_ok_shape_ok_mode]
QED

Triviality runtime_scope_dispatch_tail:
  compile_state_ok a /\ shape_state a /\ jump_label_ok lbl /\
  ALL_DISTINCT ls /\ set ls SUBSET t /\
  (!l. MEM l ls \/ l = lbl ==> label_external a l) /\
  lbl IN t /\ ~MEM lbl ls /\
  LIST_REL runtime_decode_job_label jobs ls /\
  EVERY (external_job_shape_mode_ok F a) jobs /\
  fallback_shape_mode_ok F fb /\
  (case fb of NONE => T | SOME (ce,_,_,_,_,_,_,_) => ce.ce_ctor_exit_label = NONE) ==>
  peak_scope_step t a (SND (runtime_dispatch_tail lbl fb jobs a))
Proof
  strip_tac >> simp[runtime_dispatch_tail_def, Once comp_ignore_bind_def, Once comp_bind_def] >>
  Cases_on `emit_inst JMP [Label lbl] [] a` >> simp[] >>
  rename1 `emit_inst JMP [Label lbl] [] a = (u,b)` >>
  `peak_target_emit_step t a b` by
    (mp_tac (Q.INST [`st` |-> `a`,`allowed` |-> `t`,`opc` |-> `JMP`,
      `ops` |-> `[Label lbl]`,`outs` |-> `[]:string list`]
      (List.last (CONJUNCTS peak_target_emit_step_rules))) >>
     simp[peak_extend_window_targets_mk_inst]) >>
  drule added_insts_emit_inst >> strip_tac >>
  `shape_mode_extends F F jump_label_ok a b /\ shape_state b` by
    (`shape_mode_step F F jump_label_ok (K T) (emit_void JMP [Label lbl]) (\u st. T)` by
       (irule shape_step_emit_void_pre_mode >>
        simp[lowered_inst_mode_ok_def, mk_inst_def, unitShapeDefsTheory.raw_opcode_ok_def, unitShapeDefsTheory.inst_shape_ok_def,
             inst_jump_labels_ok_def, is_terminator_def, is_param_opcode_def, unitShapeDefsTheory.is_read0_opcode_def,
             unitShapeDefsTheory.label_positions_ok_def, label_or_plain_def, stackPlanTypesTheory.is_label_operand_def]) >>
     qpat_x_assum `shape_mode_step _ _ _ _ _ _`
       (mp_tac o Q.SPECL [`a`,`u`,`b`] o REWRITE_RULE [shape_mode_step_def]) >>
     simp[GSYM extbodies_emit_inst_void]) >>
  `EVERY (external_job_shape_mode_ok F b) jobs` by
    (mp_tac (Q.SPECL [`jobs`] (Q.INST [`static` |-> `F`] external_jobs_shape_stable_mode)) >>
     simp[shape_mode_stable_def] >> metis_tac[]) >>
  `!l. MEM l ls \/ l = lbl ==> label_external b l` by
    (gvs[loweringShapeRulesTheory.emit_inst_eq, bound_labels_def, label_external_def] >> metis_tac[]) >>
  irule peak_scope_step_prepend_no_restore >>
  qexists_tac `b` >> simp[mk_inst_def] >> fs[ci_mono_def, peak_target_emit_step_def] >>
  irule runtime_scope_jobs_fallback >> simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  qexists_tac `ls` >> fs[DISJ_IMP_THM, FORALL_AND_THM]
QED

(* Deferred jobs may read their own kwargs. Apply operand avoidance at
   each singleton, whose window cannot allocate any of those kwargs. *)
Triviality runtime_scope_groups_then_jobs:
  !groups phases prior ls a.
    compile_state_ok a /\ shape_state a /\ plain_operand a method /\
    lbl IN t /\ jump_label_ok lbl /\
    fallback_shape_mode_ok F fb /\
    (case fb of NONE => T | SOME (ce,_,_,_,_,_,_,_) => ce.ce_ctor_exit_label = NONE) /\
    LIST_REL
      (\g row. case g of
        ExternalSingle (sel,k,z) (k',ce,args,cds,pay,nr,key,tr,vw,ss,rt) =>
          row = ([k],[]) /\ ce.ce_ctor_exit_label = NONE
      | ExternalDefaults common entries specs off =>
          row = (MAP (\(_,k,_,_). k) entries, [common.ec_common_label]) /\
          common.ec_env.ce_ctor_exit_label = NONE) groups phases /\
    EVERY (external_group_shape_mode_ok F) groups /\
    ALL_DISTINCT (FLAT (MAP FST phases) ++ ls ++ FLAT (MAP SND phases) ++ [lbl]) /\
    set (FLAT (MAP FST phases) ++ ls ++ FLAT (MAP SND phases)) SUBSET t /\
    (!l. MEM l (FLAT (MAP FST phases) ++ ls ++ FLAT (MAP SND phases) ++ [lbl]) ==>
      label_external a l) /\
    LIST_REL runtime_decode_job_label prior ls /\
    EVERY (external_job_shape_mode_ok F a) prior ==>
    peak_scope_step t a
      (SND (comp_bind (compile_external_groups method groups)
        (\jobs. runtime_dispatch_tail lbl fb (prior ++ jobs)) a))
Proof
  Induct >- (Cases >> simp[compile_external_groups_def, fragFuelTheory.comp_bind_return] >>
             rpt strip_tac >> irule runtime_scope_dispatch_tail >>
             fs[ALL_DISTINCT_APPEND] >> qexists_tac `ls` >> fs[] >> metis_tac[]) >>
  qx_gen_tac `g` >> qx_gen_tac `rows` >>
  namedCases_on `rows` ["", "row phases"] >> simp[] >>
  PairCases_on `row` >>
  rpt gen_tac >> strip_tac >>
  suspend "rows"
QED

Resume runtime_scope_groups_then_jobs[rows]:
  Cases_on `compile_external_groups method [g] a` >>
  rename1 `compile_external_groups method [g] a = (head,b)` >>
  `shape_mode_extends F F jump_label_ok a b /\ shape_state b /\
   EVERY (external_job_shape_mode_ok F b) head` by
    (mp_tac (Q.SPECL [`[g]`,`method`]
       (Q.INST [`static` |-> `F`] compile_external_groups_shape_mode)) >>
     simp[] >>
     disch_then (mp_tac o Q.SPECL [`a`,`head`,`b`] o REWRITE_RULE [shape_mode_step_def]) >>
     simp[]) >>
  `EVERY (external_job_shape_mode_ok F b) prior /\ plain_operand b method` by
    (mp_tac (Q.SPECL [`prior`] (Q.INST [`static` |-> `F`] external_jobs_shape_stable_mode)) >>
     simp[shape_mode_stable_def] >> metis_tac[plain_operand_mono_mode]) >>
  `LIST_REL runtime_decode_job_label head row1` by
    (`LIST_REL runtime_decode_job_label
       (FST (compile_external_groups method [g] a)) (FLAT (MAP SND [(row0,row1)]))` suffices_by simp[] >>
     irule runtime_region_group_jobs_result >> Cases_on `g`
     >- (rename1 `ExternalSingle sel pkg` >> PairCases_on `sel` >> PairCases_on `pkg` >> gvs[]) >>
     fs[runtime_decode_job_label_def]) >>
  `peak_stmt_decode [] t (set row0) (compile_external_groups method [g])` by
    (`peak_stmt_decode [] t (set (FLAT (MAP FST [(row0,row1)])))
       (compile_external_groups method [g])` suffices_by simp[] >>
     irule runtime_decode_external_groups >>
     fs[ALL_DISTINCT_APPEND, LIST_TO_SET_APPEND, UNION_SUBSET] >>
     Cases_on `g`
     >- (rename1 `ExternalSingle sel pkg` >> PairCases_on `sel` >> PairCases_on `pkg` >> gvs[]) >>
     fs[SUBSET_DEF]) >>
  `peak_target_region_step (\chunk k. T) t (set row0) a b` by
    (drule peak_stmt_decode_apply >> disch_then (qspec_then `a` mp_tac) >>
     fs[MEM_APPEND]) >>
  `peak_scope_step t a b /\
    (case g of ExternalSingle sel pkg => head = []
     | ExternalDefaults common entries specs off =>
         EVERY (\i. i.inst_opcode <> SETFMP) (added_insts a b))` by
    (irule runtime_scope_group_piece >> simp[] >>
     conj_tac >- (qexists_tac `method` >> simp[]) >>
     qexists_tac `row0` >>
     fs[MEM_APPEND, ALL_DISTINCT_APPEND, LIST_TO_SET_APPEND, UNION_SUBSET] >>
     Cases_on `g`
     >- (rename1 `ExternalSingle sel pkg` >> PairCases_on `sel` >> PairCases_on `pkg` >> gvs[]) >>
     fs[SUBSET_DEF]) >>
  `!l. MEM l (FLAT (MAP FST phases) ++ (ls ++ row1) ++ FLAT (MAP SND phases) ++ [lbl]) ==>
     label_external b l` by
    (rpt strip_tac >> irule peak_stmt_step_external >>
     qexistsl_tac [`a`,`set row0`,`t`,`\chunk k. T`] >>
     fs[ALL_DISTINCT_APPEND, MEM_APPEND, DISJOINT_ALT] >> metis_tac[]) >>
  qabbrev_tac `tail = comp_bind (compile_external_groups method groups)
    (\jobs. runtime_dispatch_tail lbl fb ((prior ++ head) ++ jobs))` >>
  `peak_scope_step t b (SND (tail b))` by
    (first_x_assum (qspecl_then [`phases`,`prior ++ head`,`ls ++ row1`,`b`] mp_tac) >>
     fs[ALL_DISTINCT_APPEND, LIST_TO_SET_APPEND, UNION_SUBSET, MEM_APPEND,
        EVERY_APPEND, DISJOINT_ALT, peak_target_region_step_def,
        peak_target_emit_step_def, Abbr `tail`] >> metis_tac[LIST_REL_APPEND_suff]) >>
  `comp_bind (compile_external_groups method (g::groups))
      (\jobs. runtime_dispatch_tail lbl fb (prior ++ jobs)) a = tail b` by
    (simp[Once runtime_external_groups_cons, comp_bind_def, comp_return_def,
          pairTheory.ELIM_UNCURRY, Abbr `tail`, APPEND_ASSOC]) >>
  asm_rewrite_tac[] >>
  Cases_on `g`
  >- (gvs[] >>
      irule peak_scope_step_append_avoiding >> qexists_tac `b` >> simp[] >>
      qx_gen_tac `v` >> strip_tac >>
      `emit_avoids_operand v (EVERY (external_job_avoids_operand v))
         (compile_external_groups method groups)` by
        (mp_tac (Q.INST [`a` |-> `a`] runtime_groups_avoids) >> simp[]) >>
      `emit_avoids_operand v (K T) tail` by
        (simp[Abbr `tail`] >> irule emit_avoids_operand_bind >>
         qexists_tac `EVERY (external_job_avoids_operand v)` >>
         simp[] >> rpt strip_tac >>
         mp_tac (Q.INST [`a` |-> `a`,`v` |-> `v`,`lbl` |-> `lbl`,`fb` |-> `fb`,
             `jobs` |-> `prior ++ x`] runtime_dispatch_tail_avoids) >>
         simp[EVERY_APPEND] >> impl_tac >-
           (simp[EVERY_MEM] >> rpt strip_tac >>
            mp_tac (Q.INST [`a` |-> `a`,`v` |-> `v`,`job` |-> `e`]
              runtime_external_job_shape_avoids) >>
            fs[EVERY_MEM]) >>
         simp[]) >>
      Cases_on `tail b` >> fs[emit_avoids_operand_def] >> metis_tac[]) >>
  irule peak_scope_step_prepend_no_restore >> qexists_tac `b` >>
  fs[shape_mode_extends_def, peak_scope_step_def]
QED

Finalise runtime_scope_groups_then_jobs[local]

Triviality runtime_scope_fallback_label:
  compile_state_ok a /\ shape_state a /\ (!l. l IN t ==> label_external a l) /\
  fresh_label "fallback" a = (lbl,start) ==>
  compile_state_ok start /\ shape_state start /\ jump_label_ok lbl /\
  ~label_sfx "dispatch" lbl /\ (!l. l IN lbl INSERT t ==> label_external start l)
Proof
  strip_tac >>
  `peak_target_emit_step t a start /\ label_external start lbl` by
    metis_tac[cj 14 peak_target_emit_step_rules] >>
  `shape_state start /\ compiler_label lbl /\ label_sfx "fallback" lbl` by
    (mp_tac (Q.SPECL [`a`,`lbl`,`start`]
       (REWRITE_RULE [shape_mode_step_def] (SIMP_RULE (srw_ss()) [shape_mode_stable_def]
         (Q.SPECL [`F`,`jump_label_ok`,`K T`,`"fallback"`]
           (Q.INST [`static` |-> `F`] shape_step_fresh_label_sfx_mode))))) >>
     simp[]) >>
  `bound_labels a = bound_labels start` by gvs[fresh_label_def, bound_labels_def] >>
  fs[peak_target_emit_step_def, jump_label_ok_def] >>
  `"fallback" <> "dispatch"` by EVAL_TAC >>
  simp[] >> metis_tac[label_sfx_distinct, emitHelperPropsTheory.label_external_mono,
                      label_external_def, SUBSET_REFL]
QED

Definition function_scoped_restore_windows_def:
  function_scoped_restore_windows fn <=>
    !closing r. MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
        (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
      ?opening j mids root.
        extend_restore_ok fn.fn_blocks opening j mids closing r /\
        extend_decode_window_ok fn opening j mids closing r /\
        inl_restore_confined fn opening j mids closing r /\
        (EL j opening.bb_instructions).inst_outputs = [root] /\
        (ALL_DISTINCT (fn_labels fn) /\ fn_inst_ids_distinct fn ==>
          inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {root}))
End

Theorem package_scoped_restore_windows:
  peak_target_region_step (\chunk k. T) t t (initial_compile_state entry) mid /\
  peak_scope_step t (initial_compile_state entry) mid /\ shape_state mid /\
  (!k. k IN t ==> isPREFIX "fn_" k) /\
  entry NOTIN compiler_labels_future 0 /\ ~isPREFIX "internal " entry /\
  compile_internal_fn_bodies ints mid = (r,fin) /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) /\
  EVERY (internal_fn_shape_mode_ok F) ints /\
  EVERY (\(_,ce,_,_,_,_,_,_,_,_,_,_). ce.ce_ctor_exit_label = NONE) ints /\
  extract_context_with_internals entry ints fin = SOME (ctx,data) /\
  ALL_DISTINCT (ctx_fn_names ctx) ==>
  !fn. MEM fn ctx.ctx_functions ==> function_scoped_restore_windows fn
Proof
  rpt strip_tac >>
  `!a lbl old b. shape_state a /\ new_block lbl a = (old,b) ==> shape_state b` by
    metis_tac[shape_state_new_block] >>
  `!k. k IN t ==> k NOTIN compiler_labels_future 0` by
    metis_tac[runtime_entry_label_namespaces, runtime_future_label_prefix] >>
  `!entry_fn. entry_fn.fn_blocks = order_abi_encode_blocks (all_blocks mid) ==>
      function_scoped_restore_windows entry_fn` by
    (simp[function_scoped_restore_windows_def] >> rpt strip_tac >>
     rename1 `(EL pos closing.bb_instructions).inst_opcode = SETFMP` >>
     mp_tac (Q.INST [`lbl` |-> `entry`,`t` |-> `t`,`mid` |-> `mid`,
                     `fn` |-> `entry_fn`,`closing` |-> `closing`,`r` |-> `pos`]
       runtime_scope_initial_slice) >>
     simp[] >> metis_tac[]) >>
  `!a b seg. compile_state_ok a /\ a.cs_current_insts = [] /\
      EVERY (\i. EVERY (\k. k NOTIN compiler_labels_future a.cs_next_label)
        (extend_window_targets i)) (state_insts a) /\ peak_scope_step {} a b /\
      all_blocks b = REVERSE a.cs_blocks ++ seg /\ seg <> [] /\
      (HD seg).bb_label = a.cs_current_bb ==>
      !part_fn. part_fn.fn_blocks = order_abi_encode_blocks seg ==> function_scoped_restore_windows part_fn` by
    (simp[function_scoped_restore_windows_def] >> rpt strip_tac >>
     rename1 `(EL pos closing.bb_instructions).inst_opcode = SETFMP` >>
     mp_tac (Q.INST [`a` |-> `a`,`b` |-> `b`,`seg` |-> `seg`,`allowed` |-> `{}`,
                     `fn` |-> `part_fn`,`closing` |-> `closing`,`r` |-> `pos`]
       runtime_scope_region_slice) >>
     simp[] >> metis_tac[]) >>
  drule_all (SPEC_ALL runtime_internal_scope_certificates) >> strip_tac >>
  mp_tac (Q.INST [`entry` |-> `entry`, `property` |-> `function_scoped_restore_windows`,
    `P` |-> `shape_state`, `cert` |-> `peak_scope_step {}`,
    `w` |-> `\chunk k. T`, `a` |-> `t`, `p` |-> `t`, `mid` |-> `mid`,
    `ints` |-> `ints`, `r` |-> `r`, `fin` |-> `fin`, `ctx` |-> `ctx`, `data` |-> `data`]
    runtime_finish_certified_package) >>
  simp[GSYM internal_label_ok_def] >> metis_tac[]
QED

Theorem runtime_decode_grouped_prefix[local]:
  DISJOINT p q /\
  (!u k. t SUBSET u /\ k IN u ==>
    peak_stmt_decode reserved u p (compile_group_dispatch_linear groups k)) /\
  (!k a. LIST_REL runtime_decode_job_label
    (FST (compile_group_dispatch_linear groups k a)) ls) /\
  q = set ls /\ ALL_DISTINCT ls /\ q SUBSET t /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,ss,rt) => ce.ce_ctor_exit_label = NONE) ==>
  peak_stmt_decode reserved t (p UNION q)
    (comp_bind (fresh_label "fallback") (\k.
       comp_bind (compile_group_dispatch_linear groups k) (\jobs.
         comp_ignore_bind (compile_external_jobs jobs)
           (comp_ignore_bind (new_block k)
             (case fb of NONE => compile_empty_revert
              | SOME (ce,pay,nr,key,tr,vw,ss,rt) =>
                   compile_fallback_body ce pay nr key tr vw ss rt)))))
Proof
  strip_tac >> irule peak_stmt_decode_fresh_label >> rpt strip_tac >> BETA_TAC >>
  `l INSERT (p UNION q) = p UNION (l INSERT q)` by (simp[EXTENSION] >> metis_tac[]) >>
  pop_assum SUBST1_TAC >>
  irule peak_stmt_decode_partition >>
  simp[DISJOINT_ALT, SUBSET_DEF, DISJ_IMP_THM, FORALL_AND_THM] >>
  conj_tac >-
    (qexists_tac `\jobs. LIST_REL runtime_decode_job_label jobs ls` >>
     simp[] >> rpt strip_tac >> irule runtime_decode_fallback_after >> simp[] >>
     conj_tac >- gvs[IN_UNION] >>
     irule runtime_decode_jobs >> fs[SUBSET_DEF] >> metis_tac[]) >>
  fs[IN_UNION] >> first_x_assum irule >> simp[SUBSET_DEF]
QED

Triviality runtime_scope_grouped_prefix:
  compile_state_ok a /\ shape_state a /\
  (!l. l IN t ==> label_external a l /\ jump_label_ok l) /\
  LIST_REL
    (\g row. case g of
      ExternalSingle (sel,k,z) (k',ce,args,cds,pay,nr,key,tr,vw,ss,rt) =>
        row = ([k],[]) /\ ce.ce_ctor_exit_label = NONE
    | ExternalDefaults common entries specs off =>
        row = (MAP (\(_,k,_,_). k) entries, [common.ec_common_label]) /\
        common.ec_env.ce_ctor_exit_label = NONE) groups phases /\
  ALL_DISTINCT (FLAT (MAP FST phases) ++ FLAT (MAP SND phases)) /\
  set (FLAT (MAP FST phases) ++ FLAT (MAP SND phases)) SUBSET t /\
  EVERY (external_group_shape_mode_ok F) groups /\ fallback_shape_mode_ok F fb /\
  (case fb of NONE => T | SOME (ce,_,_,_,_,_,_,_) => ce.ce_ctor_exit_label = NONE) ==>
  peak_scope_step t a
    (SND ((do lbl <- fresh_label "fallback";
              jobs <- compile_group_dispatch_linear groups lbl;
              compile_external_jobs jobs;
              new_block lbl;
              case fb of NONE => compile_empty_revert
               | SOME (ce,pay,nr,key,tr,vw,ss,rt) =>
                   compile_fallback_body ce pay nr key tr vw ss rt
           od) a))
Proof
  strip_tac >>
  Cases_on `fresh_label "fallback" a` >>
  rename1 `fresh_label "fallback" a = (lbl,start)` >>
  `!l. l IN t ==> label_external a l` by simp[] >>
  drule_all runtime_scope_fallback_label >> strip_tac >>
  `lbl NOTIN t` by
    (`lbl IN compiler_labels_future a.cs_next_label DIFF
             compiler_labels_future start.cs_next_label` by
       metis_tac[cj 14 peak_target_emit_step_rules] >>
     fs[label_external_def, IN_DIFF] >> metis_tac[]) >>
  Cases_on `compile_linear_dispatch_prefix lbl start` >>
  rename1 `compile_linear_dispatch_prefix lbl start = (method,b)` >>
  `peak_target_emit_step (lbl INSERT t) start b /\
   EVERY (\i. i.inst_opcode <> SETFMP) (added_insts start b)` by
    (mp_tac (Q.INST [`a` |-> `start`,`fb` |-> `lbl`,`t` |-> `lbl INSERT t`]
       peak_linear_dispatch_prefix_frame) >> simp[]) >>
  `shape_state b /\ plain_operand b method /\ start.cs_next_var <= b.cs_next_var` by
    (mp_tac (Q.SPEC `lbl` (Q.INST [`static` |-> `F`]
        compile_linear_dispatch_prefix_shape_mode)) >>
     simp[] >> disch_then (mp_tac o Q.SPECL [`start`,`method`,`b`] o
       REWRITE_RULE [shape_mode_step_def]) >>
     simp[shape_mode_extends_def]) >>
  `!l. l IN lbl INSERT t ==> label_external b l` by
    (`peak_target_region_step (\chunk k. T) (lbl INSERT t) {} start b` by
       (`peak_stmt_decode [] (lbl INSERT t) {} (compile_linear_dispatch_prefix lbl)` by
          (simp[compile_linear_dispatch_prefix_def] >> runtime_decode_tac [] []) >>
        drule peak_stmt_decode_apply >> disch_then (qspec_then `start` mp_tac) >>
        simp[]) >>
     rpt strip_tac >> irule peak_stmt_step_external >>
     qexistsl_tac [`start`,`{}`,`lbl INSERT t`,`\chunk k. T`] >> simp[]) >>
  `(do jobs <- compile_group_dispatch_linear groups lbl;
       compile_external_jobs jobs;
       new_block lbl;
       case fb of NONE => compile_empty_revert
        | SOME (ce,pay,nr,key,tr,vw,ss,rt) =>
            compile_fallback_body ce pay nr key tr vw ss rt
    od) start =
    comp_bind (compile_external_groups method groups) (runtime_dispatch_tail lbl fb) b` by
    (simp[compile_group_dispatch_linear_def, runtime_dispatch_tail_def,
          comp_ignore_bind_def, comp_bind_def, comp_return_def, pairTheory.ELIM_UNCURRY]) >>
  simp[Once comp_bind_def] >>
  irule peak_scope_step_fresh_label >> simp[] >>
  qexistsl_tac [`start`,`lbl`,`"fallback"`] >> simp[] >>
  irule peak_scope_step_prepend_no_restore >> qexists_tac `b` >> simp[] >>
  mp_tac (Q.SPECL [`groups`,`phases`,`[]:external_job list`,`[]:string list`,`b`]
    (Q.INST [`t` |-> `lbl INSERT t`] runtime_scope_groups_then_jobs)) >>
  fs[LIST_TO_SET_APPEND, UNION_SUBSET, ALL_DISTINCT_APPEND, MEM_APPEND,
     SUBSET_DEF, peak_target_emit_step_def, DISJOINT_ALT, ETA_THM] >> metis_tac[]
QED

Theorem runtime_decode_grouped_cut[local]:
  compile_generate_grouped_runtime groups ints fb (initial_compile_state "__entry") = ((),fin) /\
  LIST_REL (\g row. case g of
    ExternalSingle (_,k,_) pkg => row = ([k],[])
    | ExternalDefaults common entries specs off =>
        row = (MAP (\(_,k,_,_). k) entries, [common.ec_common_label])) groups phases /\
  ALL_DISTINCT (FLAT (MAP FST phases) ++ FLAT (MAP SND phases)) /\
  EVERY (isPREFIX "fn_") (FLAT (MAP FST phases) ++ FLAT (MAP SND phases)) /\
  EVERY (\g. case g of
    ExternalSingle sel (k,ce,args,cds,pay,nr,key,tr,vw,ss,rt) => ce.ce_ctor_exit_label = NONE
    | ExternalDefaults common entries specs off => common.ec_env.ce_ctor_exit_label = NONE) groups /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,ss,rt) => ce.ce_ctor_exit_label = NONE) /\
  labels = set (FLAT (MAP FST phases) ++ FLAT (MAP SND phases)) ==>
  ?mid r. peak_target_region_step (\chunk k. T) labels labels
            (initial_compile_state "__entry") mid /\
          peak_decode_region_step [] labels (initial_compile_state "__entry") mid /\
          (EVERY (external_group_shape_mode_ok F) groups /\ fallback_shape_mode_ok F fb ==>
           shape_state mid /\ peak_scope_step labels (initial_compile_state "__entry") mid) /\
          compile_internal_fn_bodies ints mid = (r,fin)
Proof
  simp_tac bool_ss [fragFuelRuntimeTheory.compile_generate_grouped_runtime_split] >> strip_tac >>
  qpat_x_assum `comp_ignore_bind _ _ _ = _` mp_tac >>
  once_rewrite_tac[comp_ignore_bind_def] >> once_rewrite_tac[comp_bind_def] >>
  simp[pairTheory.UNCURRY] >> strip_tac >> qmatch_asmsub_abbrev_tac `comp_bind _ _ mid` >>
  `!k. k IN labels ==> isPREFIX "fn_" k` by
    (qpat_assum `EVERY (isPREFIX "fn_") _` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp_tac bool_ss [] >> metis_tac[]) >>
  `compile_state_ok (initial_compile_state "__entry") /\
    (!k. k IN labels ==> label_external (initial_compile_state "__entry") k /\ jump_label_ok k)` by
    (conj_tac >- simp[compile_state_ok_def, initial_compile_state_def, bound_labels_def,
        DISJOINT_ALT, runtime_initial_entry_fresh] >>
     rpt gen_tac >> strip_tac >>
     `isPREFIX "fn_" k` by metis_tac[] >>
     simp[jump_label_ok_def, runtime_initial_external]) >>
  `!k a. LIST_REL runtime_decode_job_label
      (FST (compile_group_dispatch_linear groups k a)) (FLAT (MAP SND phases))` by
    (rpt gen_tac >> irule runtime_region_dispatch_jobs_result >>
     drule (REWRITE_RULE [GSYM AND_IMP_INTRO] runtime_list_rel_every) >>
     disch_then drule >> disch_then (mp_tac o Q.SPEC `K T`) >> simp[] >>
     disch_then irule >> simp[EVERY_MEM] >> qx_gen_tac `g` >>
     namedCases_on `g` ["sel pkg", "common entries specs off"] >>
     simp[runtime_decode_job_label_def] >>
     PairCases_on `sel` >> PairCases_on `pkg` >> simp[]) >>
  `!u k. labels SUBSET u /\ k IN u ==> peak_stmt_decode [] u (set (FLAT (MAP FST phases)))
      (compile_group_dispatch_linear groups k)` by
    (rpt strip_tac >> irule runtime_decode_group_dispatch >> simp[] >>
     gen_tac >> irule runtime_decode_external_groups >>
     fs[ALL_DISTINCT_APPEND, LIST_TO_SET_APPEND, UNION_SUBSET] >>
     conj_tac >- gvs[UNION_SUBSET] >>
     irule runtime_list_rel_every >> goal_assum (drule_at Any) >>
     qexistsl_tac [`\g row. case g of
                     ExternalSingle (_,k,_) pkg => row = ([k],[])
                   | ExternalDefaults common entries specs off =>
                       row = (MAP (\(_,k,_,_). k) entries, [common.ec_common_label])`,
                   `\row. set (SND row) SUBSET u`] >> simp[] >>
     conj_tac >-
       (qx_gen_tac `g` >> namedCases_on `g` ["sel pkg","common entries specs off"]
        >- (PairCases_on `sel` >> PairCases_on `pkg` >> simp[]) >>
        rpt strip_tac >> gvs[INSERT_SUBSET]) >>
     gvs[SUBSET_DEF, EVERY_MEM, MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  `?prefix:compile_state -> unit # compile_state. mid = SND (prefix (initial_compile_state "__entry")) /\
     peak_stmt_decode [] labels labels prefix` by
    (qpat_x_assum `Abbrev (mid = _)` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     disch_then (fn th => EXISTS_TAC (rator (rand (rhs (concl th)))) >> assume_tac th) >>
     simp[LIST_TO_SET_APPEND] >> irule runtime_decode_grouped_prefix >>
     fs[ALL_DISTINCT_APPEND, LIST_TO_SET_APPEND, DISJOINT_ALT, SUBSET_DEF] >>
     conj_tac >- (rpt strip_tac >> first_x_assum irule >> simp[IN_UNION] >> metis_tac[]) >>
     qexists_tac `FLAT (MAP SND phases)` >> simp[]) >>
  `peak_target_region_step (\chunk k. T) labels labels (initial_compile_state "__entry") mid /\
   peak_decode_region_step [] labels (initial_compile_state "__entry") mid` by
    metis_tac[peak_stmt_decode_apply, EVERY_DEF] >>
  qpat_x_assum `mid = _` kall_tac >>
  `EVERY (external_group_shape_mode_ok F) groups /\ fallback_shape_mode_ok F fb ==>
    shape_state mid /\ peak_scope_step labels (initial_compile_state "__entry") mid` by
    (strip_tac >> conj_tac
     >- (`compile_generate_grouped_runtime groups [] fb (initial_compile_state "__entry") = ((),mid)` by
           simp[fragFuelRuntimeTheory.compile_generate_grouped_runtime_split, Abbr `mid`,
                compile_internal_fn_bodies_def, comp_ignore_bind_def, comp_bind_def,
                comp_return_def, pairTheory.ELIM_UNCURRY] >>
         mp_tac (Q.SPECL [`groups`,`[]`,`fb`,`mid`]
           (Q.INST [`static` |-> `F`] compile_generate_grouped_runtime_shape_mode)) >>
         simp[internal_fn_descriptors_def]) >>
     simp[Abbr `mid`] >> irule runtime_scope_grouped_prefix >>
     simp[shape_state_initial_compile_state] >> qexists_tac `phases` >>
     simp[] >> drule (REWRITE_RULE [GSYM AND_IMP_INTRO] runtime_list_rel_every) >>
     disch_then (qspecl_then [`K T: (string list # string list) -> bool`,
       `\g row. case g of
           ExternalSingle (sel,k,z) (k',ce,args,cds,pay,nr,key,tr,vw,ss,rt) =>
             row = ([k],[]) /\ ce.ce_ctor_exit_label = NONE
         | ExternalDefaults common entries specs off =>
             row = (MAP (\(_,k,_,_). k) entries, [common.ec_common_label]) /\
             common.ec_env.ce_ctor_exit_label = NONE`,
       `\g. case g of
           ExternalSingle sel (k,ce,args,cds,pay,nr,key,tr,vw,ss,rt) => ce.ce_ctor_exit_label = NONE
         | ExternalDefaults common entries specs off => common.ec_env.ce_ctor_exit_label = NONE`]
       mp_tac) >>
     simp[EVERY_MEM] >> impl_tac >> simp[] >>
     qx_gen_tac `g` >> namedCases_on `g` ["sel pkg","common entries specs off"] >>
     simp[] >> PairCases_on `sel` >> PairCases_on `pkg` >> simp[]) >>
  qexists_tac `mid` >> simp[] >> qpat_x_assum `comp_bind _ _ mid = _` mp_tac >>
  simp[comp_bind_def, comp_return_def, pairTheory.UNCURRY] >>
  Cases_on `compile_internal_fn_bodies ints mid` >>
  strip_tac >> gvs[LIST_TO_SET_APPEND]
QED

Theorem runtime_grouped_package_decode_windows:
  run_grouped_lowering groups ints fb policy "__entry" = SOME unit /\
  EVERY group_entry_labels_ok groups /\
  LIST_REL (\g row. case g of
    ExternalSingle (_,k,_) pkg => row = (FST pkg,[]) /\ k = FST pkg
    | ExternalDefaults common entries specs off =>
        row = (common.ec_common_label, MAP (\(_,k,_,_). k) entries)) groups rows /\
  EVERY (isPREFIX "fn_") (FLAT (MAP SND rows) ++ MAP FST rows) /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  EVERY (\g. case g of
    ExternalSingle sel (k,ce,args,cds,pay,nr,key,tr,vw,ss,rt) => ce.ce_ctor_exit_label = NONE
    | ExternalDefaults common entries specs off => common.ec_env.ce_ctor_exit_label = NONE) groups /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,ss,rt) => ce.ce_ctor_exit_label = NONE) /\
  EVERY (\(k,ce,ps,buf,nr,key,tr,vw,ctor,im,ss,rt). ce.ce_ctor_exit_label = NONE) ints ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==> function_decode_windows fn
Proof
  strip_tac >>
  `EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints)` by
    fs[internal_label_ok_def] >>
  drule_all runtime_group_phase_rows >> strip_tac >>
  drule_all runtime_group_rows_distinct >> strip_tac >>
  drule runtime_grouped_run_result >> strip_tac >>
  qabbrev_tac `labels = set (FLAT (MAP FST phases) ++ FLAT (MAP SND phases))` >>
  `!k. k IN labels ==> isPREFIX "fn_" k` by
    (qpat_assum `EVERY (isPREFIX "fn_") (FLAT (MAP FST phases) ++ FLAT (MAP SND phases))`
       (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[Abbr `labels`]) >>
  `?mid r. peak_target_region_step (\chunk k. T) labels labels (initial_compile_state "__entry") mid /\
            peak_decode_region_step [] labels (initial_compile_state "__entry") mid /\
            compile_internal_fn_bodies ints mid = (r,fin)` by
    (drule runtime_decode_grouped_cut >>
     disch_then (qspecl_then [`phases`,`labels`] mp_tac) >>
     simp[Abbr `labels`] >> metis_tac[]) >>
  rpt strip_tac >> irule runtime_decode_finish >>
  qexistsl_tac [`labels`,`unit.cu_context`,`data`,`fin`,`ints`,`mid`,`labels`,`r`] >>
  simp[]
QED

Theorem runtime_grouped_package_scoped_restore_windows:
  run_grouped_lowering groups ints fb policy "__entry" = SOME unit /\
  EVERY group_entry_labels_ok groups /\
  LIST_REL (\g row. case g of
    ExternalSingle (_,k,_) pkg => row = (FST pkg,[]) /\ k = FST pkg
    | ExternalDefaults common entries specs off =>
        row = (common.ec_common_label, MAP (\(_,k,_,_). k) entries)) groups rows /\
  EVERY (isPREFIX "fn_") (FLAT (MAP SND rows) ++ MAP FST rows) /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) /\
  EVERY (external_group_shape_mode_ok F) groups /\ EVERY (internal_fn_shape_mode_ok F) ints /\
  fallback_shape_mode_ok F fb /\
  EVERY (\g. case g of
    ExternalSingle sel (k,ce,args,cds,pay,nr,key,tr,vw,ss,rt) => ce.ce_ctor_exit_label = NONE
    | ExternalDefaults common entries specs off => common.ec_env.ce_ctor_exit_label = NONE) groups /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,ss,rt) => ce.ce_ctor_exit_label = NONE) /\
  EVERY (\(_,ce,_,_,_,_,_,_,_,_,_,_). ce.ce_ctor_exit_label = NONE) ints ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==> function_scoped_restore_windows fn
Proof
  strip_tac >>
  drule_all runtime_group_phase_rows >> strip_tac >>
  drule_all runtime_group_rows_distinct >> strip_tac >>
  drule runtime_grouped_run_result >> strip_tac >>
  qabbrev_tac `labels = set (FLAT (MAP FST phases) ++ FLAT (MAP SND phases))` >>
  `!k. k IN labels ==> isPREFIX "fn_" k` by
    (qpat_assum `EVERY (isPREFIX "fn_") (FLAT (MAP FST phases) ++ FLAT (MAP SND phases))`
       (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[Abbr `labels`]) >>
  drule runtime_decode_grouped_cut >>
  disch_then (qspecl_then [`phases`,`labels`] mp_tac) >>
  simp[Abbr `labels`] >> strip_tac >>
  `ALL_DISTINCT (ctx_fn_names unit.cu_context)` by fs[lowering_context_ok_def] >>
  rpt strip_tac >> irule (Q.INST [`entry` |-> `"__entry"`] package_scoped_restore_windows) >>
  simp_tac bool_ss [runtime_initial_entry_fresh, EVAL ``isPREFIX "internal " "__entry"``] >>
  qexistsl_tac [`unit.cu_context`,`data`,`fin`,`ints`,`mid`,`()`,
                `set (FLAT (MAP FST phases)) UNION set (FLAT (MAP SND phases))`] >>
  fs[MEM_APPEND, IN_UNION, DISJ_IMP_THM, FORALL_AND_THM, runtime_initial_entry_fresh]
QED

Triviality runtime_single_group_checks:
  !sels pkgs. MAP (FST o SND) sels = MAP FST pkgs /\
    ALL_DISTINCT (MAP FST exts) /\ (!pkg. MEM pkg pkgs ==> MEM pkg exts) ==>
    comp_ignore_bind (compile_external_groups method
      (MAP (UNCURRY ExternalSingle) (ZIP (sels,pkgs)))) (comp_return ()) =
    compile_linear_fn_checks method (MAP (\(sel,k,z). (sel,k)) sels) exts
Proof
  Induct >-
    (Cases >> simp[compile_linear_fn_checks_def, compile_external_groups_def,
      comp_ignore_bind_def, fragFuelTheory.comp_bind_return]) >>
  qx_gen_tac `sel` >> Cases >> simp[] >>
  PairCases_on `sel` >> PairCases_on `h` >>
  simp[compile_linear_fn_checks_def, compile_external_groups_def,
       comp_ignore_bind_def, comp_bind_assoc] >>
  rpt strip_tac >> gvs[] >>
  `ALOOKUP exts h0 = SOME (h1,h2,h3,h4,h5,h6,h7,h8,h9,h10)` by
    (irule alistTheory.ALOOKUP_ALL_DISTINCT_MEM >> simp[]) >>
  first_x_assum (qspec_then `t` mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  simp[comp_ignore_bind_def, comp_bind_assoc]
QED

Triviality runtime_single_no_jobs:
  !sels exts a. LENGTH sels = LENGTH exts ==>
    FST (compile_external_groups method (MAP (UNCURRY ExternalSingle) (ZIP (sels,exts))) a) = []
Proof
  Induct >- (Cases >> simp[compile_external_groups_def, comp_return_def]) >>
  qx_gen_tac `sel` >> Cases >> simp[] >>
  PairCases_on `sel` >> PairCases_on `h` >>
  simp[compile_external_groups_def, comp_ignore_bind_def, comp_bind_def,
       pairTheory.ELIM_UNCURRY] >>
  rpt strip_tac >> first_x_assum (qspec_then `t` mp_tac) >>
  simp[pairTheory.ELIM_UNCURRY]
QED

Triviality runtime_single_groups_generate:
  MAP (FST o SND) sels = MAP FST exts /\ ALL_DISTINCT (MAP FST exts) ==>
  compile_generate_grouped_runtime (MAP (UNCURRY ExternalSingle) (ZIP (sels,exts))) ints fb =
  compile_generate_runtime sels exts ints fb Linear 0 0 [] info
Proof
  strip_tac >>
  `LENGTH sels = LENGTH exts` by metis_tac[LENGTH_MAP] >>
  `!method a.
    SND (compile_external_groups method (MAP (UNCURRY ExternalSingle) (ZIP (sels,exts))) a) =
    SND (compile_linear_fn_checks method (MAP (\(sel,k,z). (sel,k)) sels) exts a)` by
    (rpt gen_tac >>
     mp_tac (Q.SPECL [`sels`,`exts`] runtime_single_group_checks) >>
     simp[comp_ignore_bind_def, FUN_EQ_THM, comp_bind_def, comp_return_def,
          pairTheory.ELIM_UNCURRY] >>
     disch_then (qspec_then `a`
       (mp_tac o AP_TERM “SND : unit # compile_state -> compile_state”)) >> simp[]) >>
  fs[pairTheory.ELIM_UNCURRY] >>
  simp[fragFuelRuntimeTheory.compile_generate_grouped_runtime_split,
       fragFuelRuntimeTheory.compile_generate_runtime_linear_split,
       compile_group_dispatch_linear_def, comp_ignore_bind_def,
       FUN_EQ_THM, comp_bind_def, comp_return_def, pairTheory.ELIM_UNCURRY,
       SIMP_RULE (srw_ss()) [pairTheory.ELIM_UNCURRY] runtime_single_no_jobs,
       compile_external_jobs_def]
QED

Triviality runtime_single_groups_rows:
  !sels exts. MAP (FST o SND) sels = MAP FST exts ==>
  LIST_REL (\g row. case g of ExternalSingle (_,k,_) pkg => row = ([k],[])
      | ExternalDefaults common entries specs off =>
          row = (MAP (\(_,k,_,_). k) entries, [common.ec_common_label]))
    (MAP (UNCURRY ExternalSingle) (ZIP (sels,exts))) (MAP (\k. ([k],[])) (MAP FST exts)) /\
  (EVERY (\(k,ce,args,cds,pay,nr,key,tr,vw,ss,rt). ce.ce_ctor_exit_label = NONE) exts ==>
   EVERY (\g. case g of
     ExternalSingle sel (k,ce,args,cds,pay,nr,key,tr,vw,ss,rt) => ce.ce_ctor_exit_label = NONE
     | ExternalDefaults common entries specs off => common.ec_env.ce_ctor_exit_label = NONE)
      (MAP (UNCURRY ExternalSingle) (ZIP (sels,exts)))) /\
  (EVERY (external_fn_shape_mode_ok F) exts /\ EVERY (\p. isPREFIX "fn_" (FST p)) exts ==>
   EVERY (external_group_shape_mode_ok F) (MAP (UNCURRY ExternalSingle) (ZIP (sels,exts))))
Proof
  Induct >- (Cases >> simp[]) >>
  qx_gen_tac `sel` >> Cases >> simp[] >>
  PairCases_on `sel` >> PairCases_on `h` >>
  simp[external_group_shape_mode_ok_def] >> metis_tac[]
QED

Triviality runtime_single_phase_labels[simp]:
  !ks:string list.
   FLAT (MAP FST (MAP (\k. ([k],[]:string list)) ks)) = ks /\
   FLAT (MAP SND (MAP (\k. ([k],[]:string list)) ks)) = []
Proof
  Induct >> simp[]
QED

Triviality runtime_ordinary_restore_cut:
  compile_generate_runtime sels exts ints fb Linear 0 0 [] info
    (initial_compile_state "__entry") = ((),fin) /\
  MAP (FST o SND) sels = MAP FST exts /\
  ALL_DISTINCT (MAP FST exts) /\
  EVERY (\p. isPREFIX "fn_" (FST p)) exts /\
  EVERY (\(k,ce,args,cds,pay,nr,key,tr,vw,ss,rt). ce.ce_ctor_exit_label = NONE) exts /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,ss,rt) => ce.ce_ctor_exit_label = NONE) ==>
  ?mid r. peak_target_region_step (\chunk k. T) (set (MAP FST exts)) (set (MAP FST exts))
            (initial_compile_state "__entry") mid /\
          peak_decode_region_step [] (set (MAP FST exts)) (initial_compile_state "__entry") mid /\
          (EVERY (external_fn_shape_mode_ok F) exts /\ fallback_shape_mode_ok F fb ==>
           shape_state mid /\ peak_scope_step (set (MAP FST exts))
                                    (initial_compile_state "__entry") mid) /\
          compile_internal_fn_bodies ints mid = (r,fin)
Proof
  strip_tac >> drule_all runtime_single_groups_generate >>
  disch_then (qspecl_then [`ints`,`info`,`fb`] assume_tac) >>
  drule runtime_single_groups_rows >> strip_tac >>
  `compile_generate_grouped_runtime (MAP (UNCURRY ExternalSingle) (ZIP (sels,exts)))
      ints fb (initial_compile_state "__entry") = ((),fin)` by simp[] >>
  drule runtime_decode_grouped_cut >>
  disch_then (qspecl_then [`MAP (\k. ([k],[]:string list)) (MAP FST exts)`,
    `set (MAP FST exts)`] mp_tac) >>
  fs[EVERY_MAP, combinTheory.o_DEF] >> metis_tac[]
QED

Theorem runtime_ordinary_package_decode_windows:
  run_lowering sels exts ints fb policy 0 0 [] info "__entry" = SOME unit /\
  MAP (FST o SND) sels = MAP FST exts /\
  EVERY (\p. isPREFIX "fn_" (FST p)) exts /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  EVERY (\(k,ce,args,cds,pay,nr,key,tr,vw,ss,rt). ce.ce_ctor_exit_label = NONE) exts /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,ss,rt) => ce.ce_ctor_exit_label = NONE) /\
  EVERY (\(k,ce,ps,buf,nr,key,tr,vw,ctor,im,ss,rt). ce.ce_ctor_exit_label = NONE) ints ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==> function_decode_windows fn
Proof
  strip_tac >>
  `EVERY (\(sel,k,z). isPREFIX "fn_" k) sels` by
    (qpat_assum `MAP _ sels = MAP _ exts` (mp_tac o AP_TERM ``EVERY (isPREFIX "fn_")``) >>
     simp[EVERY_MAP, combinTheory.o_DEF, pairTheory.LAMBDA_PROD]) >>
  `ALL_DISTINCT (MAP FST exts)` by
    (irule externalEntryChecksTheory.runtime_ordinary_package_labels_distinct >>
     fs[internal_label_ok_def] >> metis_tac[]) >>
  drule runtime_ordinary_run_result >> strip_tac >>
  `!k. MEM k (MAP FST exts) ==> isPREFIX "fn_" k` by
    (simp[MEM_MAP] >> fs[EVERY_MEM] >> metis_tac[]) >>
  drule runtime_ordinary_restore_cut >> simp[] >> strip_tac >>
  rpt strip_tac >> irule runtime_decode_finish >>
  qexistsl_tac [`set (MAP FST exts)`,`unit.cu_context`,`data`,`fin`,`ints`,`mid`,`set (MAP FST exts)`,`r`] >>
  simp[]
QED

Theorem runtime_ordinary_package_scoped_restore_windows:
  run_lowering sels exts ints fb policy 0 0 [] info "__entry" = SOME unit /\
  MAP (FST o SND) sels = MAP FST exts /\
  EVERY (\p. isPREFIX "fn_" (FST p)) exts /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) /\
  EVERY (external_fn_shape_mode_ok F) exts /\ EVERY (internal_fn_shape_mode_ok F) ints /\
  fallback_shape_mode_ok F fb /\
  EVERY (\(_,ce,_,_,_,_,_,_,_,_,_). ce.ce_ctor_exit_label = NONE) exts /\
  (case fb of NONE => T | SOME (ce,_,_,_,_,_,_,_) => ce.ce_ctor_exit_label = NONE) /\
  EVERY (\(_,ce,_,_,_,_,_,_,_,_,_,_). ce.ce_ctor_exit_label = NONE) ints ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==> function_scoped_restore_windows fn
Proof
  strip_tac >>
  `EVERY (\(sel,k,z). isPREFIX "fn_" k) sels` by
    (qpat_assum `MAP _ sels = MAP _ exts` (mp_tac o AP_TERM ``EVERY (isPREFIX "fn_")``) >>
     simp[EVERY_MAP, combinTheory.o_DEF, pairTheory.LAMBDA_PROD]) >>
  `ALL_DISTINCT (MAP FST exts)` by
    (irule externalEntryChecksTheory.runtime_ordinary_package_labels_distinct >>
     fs[internal_label_ok_def] >> metis_tac[]) >>
  drule runtime_ordinary_run_result >> strip_tac >>
  `!k. MEM k (MAP FST exts) ==> isPREFIX "fn_" k` by
    (simp[MEM_MAP] >> fs[EVERY_MEM] >> metis_tac[]) >>
  drule runtime_ordinary_restore_cut >> simp[] >> strip_tac >>
  `ALL_DISTINCT (ctx_fn_names unit.cu_context)` by fs[lowering_context_ok_def] >>
  rpt strip_tac >> irule (Q.INST [`entry` |-> `"__entry"`] package_scoped_restore_windows) >>
  simp_tac bool_ss [runtime_initial_entry_fresh, EVAL ``isPREFIX "internal " "__entry"``] >>
  qexistsl_tac [`unit.cu_context`,`data`,`fin`,`ints`,`mid`,`r`,`set (MAP FST exts)`] >>
  simp[runtime_initial_entry_fresh]
QED
