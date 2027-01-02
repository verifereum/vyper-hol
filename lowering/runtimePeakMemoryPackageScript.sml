(* Typed runtime packages satisfy the expression, statement and default gates. *)
Theory runtimePeakMemoryPackage
Ancestors
  runtimeInfReturnSource[ignore_grammar]
  runtimePeakMemoryRuntime runtimePeakMemoryStmt runtimePeakMemoryExprDispatch
  runtimePeakMemoryCode runtimePeakMemorySourceGate runtimePeakMemoryArity
  loweringShapeSource loweringShapeProps
  supportedExprTraverse supportedStmtTraverse compileVyper compileEnv
  vyperCompiler moduleLowering venomInst e2eDefs vyperTypeContract vyperAST list arithmetic
  loweringShapeDefs loweringStateRelDefs loweringCallBudgetHistory
  internalBlockPackagingProps pred_set abiEncoder context fragFuelRuntime[qualified]
  groupedInternalLabels[qualified] entryRejectCode[qualified]
  externalEntryChecks[qualified] externalEntryShape[qualified]
  groupedEntryCounters[qualified] entryCompileIntervals[qualified]
  fragExec exprLoweringProps loweringPackageInsts sorting alist
  bodyFullShadowInternalCode[qualified]
  intCallPrologueShape[qualified] compilerInstructionSuffix[qualified]
  ctorCallFreeRules[qualified] ctorCallFreeValues[qualified] loweringFunctionOpcodes[qualified]

Theorem runtime_packaged_stmt_target_step:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    compile_env_blueprint_free ce) /\ compile_env_builtin_arity ce /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    ~supported_stmts_expr_exists blueprint_create_root ss) /\
  ~supported_stmts_expr_exists short_builtin_args ss /\ compile_state_ok st /\
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type ty /\
     ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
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
  env.ce_func_defaults = ce.ce_func_defaults /\
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type rt /\
     ~env.ce_raw_return /\
     (case env.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) fbody /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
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
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\
       ~env.ce_raw_return /\
       (case env.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) fbody /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty fbody st))
Proof
  rpt strip_tac >>
  `peak_target_region_step window (peak_stmt_targets env NoLoop) {} st
     (SND (compile_stmts env NoLoop ty fbody st))` by
    (irule runtime_packaged_stmt_target_step >>
     fs[compile_env_blueprint_free_def, compile_env_builtin_arity_def]) >>
  gvs[peak_stmt_targets_def]
QED

fun singleton_classified_return_tac th =
  Cases_on `classify_functions source_tops` >>
  rename1 `classify_functions source_tops = rows` >> PairCases_on `rows` >> fs[] >>
  imp_res_tac check_contract_single_module_exports_ok >>
  drule (REWRITE_RULE [GSYM AND_IMP_INTRO] (Q.INST [
     `mods` |-> `[(NONE,source_tops)]`, `exps` |-> `[]`, `src` |-> `NONE`,
     `exts` |-> `MAP (\f. (NONE,f)) rows0`, `ints` |-> `MAP (\f. (NONE,f)) rows1`,
     `fb` |-> `OPTION_MAP (\f. (NONE,f)) rows2`, `ctor` |-> `rows3`, `ics` |-> `[]`] th)) >>
  simp[compileUnitTheory.classify_functions_unit_singleton, MEM_MAP] >>
  metis_tac[];

(* The source defaults cover every default used by a grouped adapter. *)
Theorem runtime_external_source_region_input[local]:
  (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  check_contract F layouts addr [(NONE,source_tops)] = SOME art /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) /\
  MEM (mut,nr,rr,name,args,ds,ret,fbody) (FST (classify_functions source_tops)) ==>
  !tr target keys.
  case set_external_package_target target
    (package_external_fn source_tops tr keys (mut,nr,rr,name,args,ds,ret,fbody)) of
    (_,ce,_,_,_,_,_,_,_,ss,rt) =>
  ce.ce_ctor_exit_label = NONE /\
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type (case rt of
          SOME t => t | NONE => BaseT BoolT) /\
     ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) /\
  (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\
       ~env.ce_raw_return /\
       (case env.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) ss /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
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
  `is_inf_bytestring_type ret ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) fbody` by
    (strip_tac >>
     `ce.ce_func_return_type = build_func_return_type_mods [(NONE,source_tops)]` by
       (Cases_on `ret = NoneT` >>
        simp[Abbr `ce`, package_external_fn_def, set_external_package_target_def,
          update_cenv_nonreentrant_def, update_cenv_ret_abi_def,
          compileUnitTheory.build_func_return_type_mods_singleton, build_compile_env_def] >>
        rpt (pairarg_tac >> simp[])) >>
     singleton_classified_return_tac
       (Q.INST [`ret` |-> `ret`, `mut` |-> `mut`, `nr` |-> `nr`, `rr` |-> `rr`,
         `name` |-> `name`, `args` |-> `args`, `ds` |-> `ds`, `ss` |-> `fbody`]
         classified_inf_return_lowered_types)) >>
  Cases_on `ret = NoneT` >>
  gvs[package_external_fn_def, set_external_package_target_def, LET_THM,
      update_cenv_nonreentrant_def, update_cenv_ret_abi_def, EVERY_MEM] >>
  (conj_tac >- simp[Abbr `ce`] >>
   TRY (conj_tac >- (rpt strip_tac >> gvs[Abbr `ce`])) >>
   conj_tac
   >- (rpt strip_tac >> irule runtime_packaged_body_target_step >> metis_tac[]) >>
   rpt strip_tac >>
   `preserves_dalloca_windows window (compile_expr ce ct e)` by
     (irule dalloca_windows_compile_expr >> metis_tac[]) >>
   Cases_on `compile_expr ce ct e st` >> simp[] >>
   metis_tac[peak_compile_expr_from_windows])
QED

Theorem runtime_external_source_region_inputs[local]:
  (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  source_typing_ok source_tops am tx /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) ==>
  EVERY (\(lbl,ce,args,cds,pay,nr,key,ut,vw,fbody,rt).
    ce.ce_ctor_exit_label = NONE /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type (case rt of
            SOME t => t | NONE => BaseT BoolT) /\
       ~ce.ce_raw_return /\
       (case ce.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) fbody /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) /\
    !env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
      env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
      ((!chunk k. window chunk k) \/
       ((is_inf_bytestring_type ty /\
         ~env.ce_raw_return /\
         (case env.ce_return_pc of
            SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
        return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) fbody /\
        (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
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
  (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  source_typing_ok source_tops am tx /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) ==>
  EVERY (\g. case g of
    ExternalSingle sel (lbl,ce,args,cds,pay,nr,key,ut,vw,fbody,rt) =>
      ce.ce_ctor_exit_label = NONE /\
      ((!chunk k. window chunk k) \/
       ((is_inf_bytestring_type (case rt of
              SOME t => t | NONE => BaseT BoolT) /\
         ~ce.ce_raw_return /\
         (case ce.ce_return_pc of
            SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
        return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) fbody /\
        (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) /\
      (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
        ((!chunk k. window chunk k) \/
         ((is_inf_bytestring_type ty /\
           ~env.ce_raw_return /\
           (case env.ce_return_pc of
              SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
          return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) fbody /\
          (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
        peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty fbody st)))
  | ExternalDefaults common entries specs offset =>
      common.ec_env.ce_ctor_exit_label = NONE /\
      ((!chunk k. window chunk k) \/
       ((is_inf_bytestring_type (case common.ec_return of
              SOME t => t | NONE => BaseT BoolT) /\
         ~common.ec_env.ce_raw_return /\
         (case common.ec_env.ce_return_pc of
            SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
        return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type common.ec_env e)) common.ec_body /\
        (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) /\
      (!env ty st. env.ce_func_defaults = common.ec_env.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
        ((!chunk k. window chunk k) \/
         ((is_inf_bytestring_type ty /\
           ~env.ce_raw_return /\
           (case env.ce_return_pc of
              SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
          return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) common.ec_body /\
          (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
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
      env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
      ((!chunk k. window chunk k) \/
       ((is_inf_bytestring_type ty /\
         ~env.ce_raw_return /\
         (case env.ce_return_pc of
            SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
        return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) fbody /\
        (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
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
  (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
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
       ((!chunk k. window chunk k) \/
        ((is_inf_bytestring_type (case rt of
               SOME t => t | NONE => BaseT BoolT) /\
          ~ce.ce_raw_return /\
          (case ce.ce_return_pc of
             SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
         return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) fbody /\
         (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) /\
       !env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
         env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
         ((!chunk k. window chunk k) \/
          ((is_inf_bytestring_type ty /\
            ~env.ce_raw_return /\
            (case env.ce_return_pc of
               SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
           return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) fbody /\
           (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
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
  qabbrev_tac `base_env = build_compile_env source_tops External src0 src3 src4 src6 src7 tr` >>
  `base_env.ce_ctor_exit_label = NONE` by simp[Abbr `base_env`] >>
  `is_inf_bytestring_type src6 ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type base_env e)) src7` by
    (strip_tac >>
     `base_env.ce_func_return_type = build_func_return_type_mods [(NONE,source_tops)]` by
       (simp[Abbr `base_env`, compileUnitTheory.build_func_return_type_mods_singleton,
             build_compile_env_def] >> rpt (pairarg_tac >> simp[])) >>
     singleton_classified_return_tac
       (Q.INST [`ret` |-> `src6`, `mut` |-> `src0`, `nr` |-> `src1`, `rr` |-> `src2`,
         `name` |-> `src3`, `args` |-> `src4`, `ds` |-> `src5`, `ss` |-> `src7`,
         `ce` |-> `base_env`] classified_inf_return_lowered_types)) >>
  Cases_on `src6 = NoneT` >>
  gvs[package_fallback_fn_def, set_fallback_package_target_def,
      update_cenv_nonreentrant_def, update_cenv_ret_abi_def] >>
  TRY (conj_tac >-
    (rpt strip_tac >>
     qmatch_goalsub_abbrev_tac `lowered_value_type packed_env _` >>
     `packed_env.ce_struct_fields = base_env.ce_struct_fields /\
       packed_env.ce_func_return_type = base_env.ce_func_return_type` by
       simp[Abbr `packed_env`, Abbr `base_env`] >>
     drule_then (fn th => simp[th]) return_stmts_satisfy_lowered_type_frame >> gvs[])) >>
  rpt strip_tac >> irule runtime_packaged_body_target_step >> simp[] >>
  qexists_tac `base_env` >> simp[Abbr `base_env`] >>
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
  (!mut nr rr name args ds ret ss.
    MEM (mut,nr,rr,name,args,ds,ret,ss) (FST (classify_functions source_tops)) ==>
    ~is_inf_bytestring_type ret) /\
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
  `~is_inf_bytestring_type e6` by metis_tac[] >>
  drule_all_then assume_tac classify_external_extend_free >>
  imp_res_tac classify_external_blueprint_free >>
  imp_res_tac classify_external_builtin_arity >>
  mp_tac (Q.INST [`mut` |-> `e0`, `nr` |-> `e1`, `rr` |-> `e2`,
    `name` |-> `e3`, `args` |-> `e4`, `ds` |-> `e5`, `ret` |-> `e6`,
    `fbody` |-> `e7`] dalloca_windows_external_env) >> (impl_tac >- simp[]) >> strip_tac >>
  simp[package_external_fn_def, set_external_package_target_def,
       runtime_external_package_windows_def] >>
  irule dalloca_windows_external_function_body >>
  rpt strip_tac >> irule dalloca_windows_packaged_stmts >>
  Cases_on `e6 = NoneT` >> fs[combinTheory.o_DEF] >>
  qexists_tac `FST (SND (set_external_package_target target
    (package_external_fn source_tops tr keys (e0,e1,e2,e3,e4,e5,e6,e7))))` >>
  gvs[package_external_fn_def, set_external_package_target_def])
QED

Theorem dalloca_windows_packaged_groups[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!mut nr rr name args ds ret ss.
    MEM (mut,nr,rr,name,args,ds,ret,ss) (FST (classify_functions source_tops)) ==>
    ~is_inf_bytestring_type ret) /\
  runtime_extend_free source_tops /\
  check_contract F layouts addr [(NONE, source_tops)] = SOME art /\ (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    runtime_blueprint_free source_tops) ==>
  EVERY (runtime_external_group_windows window)
    (MAP (package_external_group source_tops target tr keys) (FST (classify_functions source_tops)))
Proof
  strip_tac >>
  mp_tac (Q.INST [`target` |-> `target`, `tr` |-> `tr`, `keys` |-> `keys`]
    dalloca_windows_packaged_externals) >>
  (impl_tac >- (asm_simp_tac bool_ss [] >> metis_tac[])) >>
  disch_then (assume_tac o SIMP_RULE (srw_ss ())
    [EVERY_MAP, EVERY_MEM, combinTheory.o_DEF]) >>
  Cases_on `!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1` >>
  fs[] >>
  (simp[EVERY_MAP, EVERY_MEM] >>
  qx_gen_tac `e` >> PairCases_on `e` >> strip_tac >>
  `~is_inf_bytestring_type e6` by metis_tac[] >>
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
       set_external_package_target_def] >>
  `~is_inf_bytestring_type
    (case (if e6 = NoneT then NONE else SOME e6) of
       SOME t => t | NONE => BaseT BoolT)` by (COND_CASES_TAC >> simp[]) >>
  asm_simp_tac bool_ss [] >> conj_tac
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
  (!mut nr rr name args ds ret ss.
    MEM (FunctionDecl External mut nr rr name args ds ret ss) source_tops ==>
    ~is_inf_bytestring_type ret) /\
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
  `~is_inf_bytestring_type src6` by
    (drule classify_functions_fallback_mem >> strip_tac >>
     gvs[constSubstTheory.subst_consts_fn_def] >> metis_tac[]) >>
  imp_res_tac classify_fallback_blueprint_free >>
  imp_res_tac classify_fallback_builtin_arity >>
  imp_res_tac build_compile_env_blueprint_free >>
  imp_res_tac build_compile_env_builtin_arity >>
  simp[package_fallback_fn_def, set_fallback_package_target_def] >>
  irule dalloca_windows_fallback_body >>
  rpt strip_tac >> irule dalloca_windows_packaged_stmts >>
  Cases_on `src6 = NoneT` >> fs[combinTheory.o_DEF] >>
  qexists_tac `build_compile_env source_tops External src0 src3 src4 src6 src7 tr` >>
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

val runtime_entry_region = ``
  \track w a p s t.
    if track then peak_region_with_extend_runs w a p s t
    else peak_target_region_step w a p s t
``;

val runtime_entry_region_with_scope = ``
  \mods scope track w a p s t.
    if scope then peak_region_with_scoped_extend_runs mods w a p s t
    else ^runtime_entry_region track w a p s t
``;

Triviality runtime_entry_region_geometry_scope:
  ^runtime_entry_region_with_scope mods scope track w a p s t ==> peak_target_region_step w a p s t
Proof
  Cases_on `scope` >> Cases_on `track` >> simp[]
QED

val runtime_entry_region_geometry =
  SIMP_RULE bool_ss [] (Q.INST [`scope` |-> `F`] runtime_entry_region_geometry_scope);

Triviality runtime_entry_region_mono_scope:
  a SUBSET a' /\ p SUBSET p' /\ ^runtime_entry_region_with_scope mods scope track w a p s t ==>
  ^runtime_entry_region_with_scope mods scope track w a' p' s t
Proof
  Cases_on `scope` >> simp_tac bool_ss []
  >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] peak_target_region_mono_scoped_runs) >>
  Cases_on `track` >> simp_tac bool_ss []
  >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] peak_target_region_mono_extend_runs) >>
  MATCH_ACCEPT_TAC runtime_step_mono
QED

val runtime_entry_region_mono =
  SIMP_RULE bool_ss [] (Q.INST [`scope` |-> `F`] runtime_entry_region_mono_scope);

val runtime_entry_suffix_names = ``
  \a b c.
    !es es'. a.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= b.cs_next_var ==>
      EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
        (added_insts b c)
``;

Triviality runtime_entry_suffix_shape:
  shape_state b /\ m b = (x,c) /\ es'.cs_next_var <= b.cs_next_var /\
  P b /\ shape_mode_step (\v. not_fresh_at es v \/ ~not_fresh_at es' v)
    F internal LP P m Q ==>
  b.cs_next_var <= c.cs_next_var /\ shape_state c /\ Q x c /\
  EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v)) (added_insts b c)
Proof
  strip_tac >>
  `shape_fresh_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v) b` by
    (simp[shape_fresh_names_def] >> metis_tac[loweringShapeDefsTheory.not_fresh_at_mono]) >>
  fs[shape_mode_step_def] >> first_x_assum drule_all >>
  simp[shape_mode_extends_def]
QED

Triviality runtime_entry_region_compose_scope:
  ^runtime_entry_region_with_scope mods scope track window allowed binds a b /\
  ^runtime_entry_region_with_scope mods scope track window allowed binds b c /\
  (scope ==> a.cs_next_var <= b.cs_next_var /\ b.cs_next_var <= c.cs_next_var /\
    ^runtime_entry_suffix_names a b c) ==>
  ^runtime_entry_region_with_scope mods scope track window allowed binds a c
Proof
  Cases_on `scope` >> simp_tac bool_ss []
  >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] peak_target_region_step_compose_scoped_extend_runs) >>
  Cases_on `track` >> simp_tac bool_ss []
  >- (strip_tac >> mp_tac (SIMP_RULE bool_ss [] peak_target_region_step_compose_extend_runs) >>
      asm_simp_tac bool_ss []) >>
  MATCH_ACCEPT_TAC peak_target_region_step_compose
QED

val runtime_entry_region_compose =
  SIMP_RULE bool_ss [] (Q.INST [`scope` |-> `F`] runtime_entry_region_compose_scope);

fun runtime_geometry th = SIMP_RULE bool_ss [] (Q.INST [`track` |-> `F`] th);

Theorem runtime_entry_plain_scope:
  peak_target_region_step w a p s t /\ EVERY (\i. i.inst_opcode <> SETFMP) (added_insts s t) ==>
  ^runtime_entry_region_with_scope mods scope track w a p s t
Proof
  Cases_on `scope` >> simp_tac bool_ss []
  >- (strip_tac >> asm_rewrite_tac[] >>
      mp_tac (Q.INST [`window` |-> `w`, `allowed` |-> `a`, `binds` |-> `p`,
        `st` |-> `s`, `st'` |-> `t`] peak_target_region_step_no_restore_scoped_runs) >>
      asm_simp_tac bool_ss []) >>
  Cases_on `track` >> simp_tac bool_ss [] >> strip_tac >> asm_rewrite_tac[] >>
  mp_tac (Q.INST [`window` |-> `w`, `allowed` |-> `a`, `binds` |-> `p`,
    `st` |-> `s`, `st'` |-> `t`] peak_target_region_step_no_restore_runs) >>
  asm_simp_tac bool_ss []
QED

Theorem runtime_entry_plain =
  SIMP_RULE bool_ss [] (Q.INST [`scope` |-> `F`] runtime_entry_plain_scope)

Triviality runtime_entry_void_names:
  opc <> SETFMP /\ EVERY (\op. !v. op = Var v ==> P v) ops ==>
  ci_mono b (SND (emit_inst opc ops [] b)) /\
  EVERY (\i. i.inst_opcode <> SETFMP /\ shape_inst_names P i)
    (added_insts b (SND (emit_inst opc ops [] b)))
Proof
  strip_tac >> Cases_on `emit_inst opc ops [] b` >> simp[] >>
  drule compilerInstructionSuffixTheory.added_insts_emit_inst >>
  fs[shape_inst_names_def, mk_inst_def, EVERY_MEM]
QED

Triviality runtime_entry_guarded_suffix_names:
  EVERY (\i. i.inst_opcode <> SETFMP /\ shape_inst_names P i)
    (added_insts b (SND
      ((if block_is_terminated b then comp_return ()
        else comp_ignore_bind
          (if nr then compile_nonreentrant_unlock key transient view else comp_return ())
          (emit_inst (case ret_ty of NONE => STOP | SOME _ => INVALID) [] [])) b)))
Proof
  Cases_on `block_is_terminated b` >>
  simp[compilerInstructionSuffixTheory.added_insts_return_every] >>
  mp_tac (Q.ISPECL [`if nr then compile_nonreentrant_unlock key transient view
      else comp_return ()`,
    `emit_inst (case ret_ty of NONE => STOP | SOME _ => INVALID) [] []`,
    `\i. i.inst_opcode <> SETFMP /\ shape_inst_names P i`]
    (Q.GENL [`m`, `k`, `P`] compilerInstructionSuffixTheory.added_insts_ignore_every)) >>
  impl_tac >-
    (`!opc ops. emit_void opc ops = emit_inst opc ops []` by
       simp[emitHelperTheory.emit_void_def, emitHelperTheory.emit_inst_def] >>
     reverse conj_tac >- (Cases_on `ret_ty` >> simp[runtime_entry_void_names]) >>
     Cases_on `nr` >> Cases_on `view` >> Cases_on `transient` >>
     simp[compile_nonreentrant_unlock_def,
          compilerInstructionSuffixTheory.added_insts_return_every, runtime_entry_void_names]) >>
  simp[]
QED

Theorem runtime_entry_guarded_scope_cut:
  peak_region_with_scoped_extend_runs mods w targets p a b /\
  peak_target_region_step w targets p b c /\
  c = SND ((if block_is_terminated b then comp_return ()
    else comp_ignore_bind
      (if nr then compile_nonreentrant_unlock key transient view else comp_return ())
      (emit_inst (case ret_ty of NONE => STOP | SOME _ => INVALID) [] [])) b) /\
  a.cs_next_var <= b.cs_next_var /\ b.cs_next_var <= c.cs_next_var ==>
  peak_region_with_scoped_extend_runs mods w targets p a c
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> SETFMP) (added_insts b c)` by
    (qpat_x_assum `c = _` SUBST1_TAC >>
     mp_tac (Q.INST [`P` |-> `K T`] runtime_entry_guarded_suffix_names) >>
     simp[EVERY_MEM]) >>
  mp_tac (Q.INST [`scope` |-> `T`, `track` |-> `F`, `window` |-> `w`,
    `allowed` |-> `targets`, `binds` |-> `p`] runtime_entry_region_compose_scope) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> simp_tac bool_ss [] >>
  impl_tac >-
    (asm_simp_tac bool_ss [] >> conj_tac
     >- (mp_tac (Q.INST [`scope` |-> `T`, `track` |-> `F`, `w` |-> `w`,
          `a` |-> `targets`, `p` |-> `p`, `s` |-> `b`, `t` |-> `c`] runtime_entry_plain_scope) >>
         asm_simp_tac bool_ss []) >>
     rpt strip_tac >> qpat_x_assum `c = _` SUBST1_TAC >>
     mp_tac (Q.INST [`P` |-> `\v. not_fresh_at es v \/ ~not_fresh_at es' v`]
       runtime_entry_guarded_suffix_names) >> simp[EVERY_MEM]) >>
  asm_simp_tac bool_ss []
QED

Theorem runtime_entry_fresh_bind:
  compile_state_ok s /\ (!l. l IN p ==> label_external s l) /\
  (!k t. compile_state_ok t /\ k NOTIN p /\
        (!l. l IN k INSERT p ==> label_external t l) ==>
       ^runtime_entry_region track w (k INSERT a) (k INSERT p) t (SND (f k t))) ==>
  ^runtime_entry_region track w a p s (SND (comp_bind (fresh_label suffix) f s))
Proof
  simp_tac bool_ss [] >> strip_tac >> Cases_on `fresh_label suffix s` >>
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
  `^runtime_entry_region track w (k INSERT a) (k INSERT p) t (SND (f k t))` by
    (simp_tac bool_ss [] >> qpat_x_assum `!k t. _ ==> _`
       (qspecl_then [`k`, `t`] mp_tac) >> simp[]) >>
  simp[comp_bind_def] >> Cases_on `track` >> fs[]
  >- (mp_tac (Q.INST [`st` |-> `s`, `mid` |-> `t`, `lbl` |-> `k`,
        `allowed` |-> `a`, `binds` |-> `p`, `window` |-> `w`,
        `fin` |-> `SND (f (k:string) (t:compile_state))`] peak_target_region_fresh_label_extend_runs) >>
      gvs[] >> disch_then (fn th => first_assum (ACCEPT_TAC o MATCH_MP th))) >>
  irule peak_target_region_step_fresh_label_scope >>
  simp[] >> qexistsl_tac [`k`, `t`, `suffix`] >> metis_tac[]
QED

Theorem runtime_entry_open_block:
  compile_state_ok s /\ l IN a /\ l IN p /\
  (!k. k IN p ==> label_external s k) /\
  (!t. compile_state_ok t /\ (!k. k IN p DELETE l ==> label_external t k) ==>
       ^runtime_entry_region track w a (p DELETE l) t (SND (n t))) ==>
  ^runtime_entry_region track w a p s (SND (comp_ignore_bind (new_block l) n s))
Proof
  simp_tac bool_ss [] >> strip_tac >> Cases_on `new_block l s` >> rename1 `new_block l s = (old,t)` >>
  `label_external s l` by simp[] >>
  `peak_target_region_step w a {l} s t` by metis_tac[runtime_step_block, IN_SING] >>
  `added_insts s t = []` by metis_tac[compilerInstructionSuffixTheory.added_insts_new_block] >>
  `^runtime_entry_region track w a {l} s t` by
    (mp_tac (Q.INST [`p` |-> `{l}`] runtime_entry_plain) >>
     asm_simp_tac bool_ss [EVERY_DEF]) >>
  drule_all emitHelperPropsTheory.compile_state_ok_new_block >> strip_tac >>
  `!k. k IN p DELETE l ==> label_external t k` by
    (fs[label_external_def] >> metis_tac[]) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> simp[comp_ignore_bind_def, comp_bind_def] >>
  irule (SIMP_RULE bool_ss [] runtime_entry_region_compose) >> qexists_tac `t` >>
  conj_tac >- (irule (SIMP_RULE bool_ss [] runtime_entry_region_mono) >> qexistsl_tac [`a`, `{l}`] >> simp[SUBSET_DEF]) >>
  `^runtime_entry_region track w a (p DELETE l) t (SND (n t))` by (simp_tac bool_ss [] >> simp[]) >>
  irule (SIMP_RULE bool_ss [] runtime_entry_region_mono) >> qexistsl_tac [`a`, `p DELETE l`] >> simp[DELETE_SUBSET]
QED

Theorem runtime_step_fresh_bind = runtime_geometry runtime_entry_fresh_bind
Theorem runtime_step_open_block = runtime_geometry runtime_entry_open_block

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
       compile_getelemptr_abi_def, compile_abi_decode_dyn_elem_ptr_def, compile_abi_decode_ptr_bound_def] >>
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
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type (case ret of SOME t => t | NONE => BaseT BoolT) /\
     ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) fbody /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) /\
  (!ty s. compile_state_ok s /\
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type ty /\
     ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) fbody /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
     peak_target_region_step window {} {} s (SND (compile_stmts ce NoLoop ty fbody s))) ==>
  !st. compile_state_ok st ==>
    peak_target_region_step window {} {} st
      (SND (compile_guarded_body ce nr key tr view fbody ret st))
Proof
  strip_tac >> simp[compile_guarded_body_def] >> runtime_region_tac [runtime_region_locking]
QED

Theorem register_kwarg_vars_return_fields:
  ce' = compile_register_kwarg_vars ce kwvars ==>
  ce'.ce_struct_fields = ce.ce_struct_fields /\
  ce'.ce_func_return_type = ce.ce_func_return_type /\
  ce'.ce_raw_return = ce.ce_raw_return
Proof
  qid_spec_tac `ce'` >> qid_spec_tac `ce` >>
  Induct_on `kwvars` >> simp[compile_register_kwarg_vars_def] >>
  rpt gen_tac >> PairCases_on `h` >> simp[compile_register_kwarg_vars_def] >>
  first_x_assum (qspec_then `ce with ce_vars :=
    ce.ce_vars |+ (h0,PtrVar h1 (type_memory_bytes ce h2))` mp_tac) >> simp[]
QED

Theorem runtime_region_external_body:
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type (case ret of SOME t => t | NONE => BaseT BoolT) /\
     ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) fbody /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) /\
  ce.ce_ctor_exit_label = NONE /\
  (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\
       ~env.ce_raw_return /\
       (case env.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) fbody /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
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
  disch_then (fn th => once_rewrite_tac[th]) >> simp[] >>
  simp[Q.INST [`ce'` |-> `ce with ce_vars := q.ce_vars`, `ce` |-> `ce`]
    return_stmts_satisfy_lowered_type_frame] >> metis_tac[]
QED

Theorem runtime_region_fallback_body:
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type (case ret of SOME t => t | NONE => BaseT BoolT) /\
     ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) fbody /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) /\
  ce.ce_ctor_exit_label = NONE /\
  (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\
       ~env.ce_raw_return /\
       (case env.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) fbody /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty fbody st))) ==>
  !st. compile_state_ok st ==>
    peak_target_region_step window {} {} st
      (SND (compile_fallback_body ce pay nr key tr view fbody ret st))
Proof
  strip_tac >> simp[compile_fallback_body_def] >>
  runtime_region_tac [] >>
  irule runtime_region_guarded_body >> simp[] >> metis_tac[]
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
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\
       ~env.ce_raw_return /\
       (case env.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) fbody /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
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
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\
       ~env.ce_raw_return /\
       (case env.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) fbody /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty fbody st))) ==>
  !st. compile_state_ok st ==>
    peak_target_region_step window {} {} st
      (SND (compile_internal_function ce params buf nr key tr view F 0 fbody ret st))
Proof
  ACCEPT_TAC (Q.INST [`ctor_mode` |-> `F`, `ilen` |-> `0`] packaged_region_internal_body)
QED

Triviality runtime_step_extend_bind:
  peak_region_with_extend_runs w a {} s (SND (m s)) /\
  (compile_state_ok (SND (m s)) ==>
    peak_region_with_extend_runs w a {} (SND (m s))
      (SND (f (FST (m s)) (SND (m s))))) ==>
  peak_region_with_extend_runs w a {} s (SND (comp_bind m f s))
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `compile_state_ok (SND (m s))` by
    fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  simp[comp_bind_def, pairTheory.UNCURRY] >>
  irule (SIMP_RULE bool_ss [] peak_target_region_step_compose_extend_runs) >>
  qexists_tac `SND (m s)` >> fs[]
QED


val runtime_step_extend_ignore =
  REWRITE_RULE [GSYM comp_ignore_bind_def]
    (Q.INST [`f` |-> `\x. k`] runtime_step_extend_bind);

Triviality runtime_step_extend_no_restore:
  peak_target_region_step w a p s t /\
  EVERY (\i. i.inst_opcode <> SETFMP)
    (state_inst_suffix (LENGTH (state_insts s)) t) ==>
  peak_region_with_extend_runs w a p s t
Proof
  simp_tac bool_ss [] >> strip_tac >> simp[] >>
  mp_tac (Q.INST [`window` |-> `w`, `allowed` |-> `a`, `binds` |-> `p`,
    `st` |-> `s`, `st'` |-> `t`] peak_target_region_step_no_restore_runs) >>
  simp_tac bool_ss [] >>
  fs[ctorCallFreeRulesTheory.state_inst_suffix_def, GSYM added_insts_def]
QED

Triviality runtime_region_internal_prologue_runs:
  compile_state_ok st ==>
    peak_region_with_extend_runs w {} {} st
      (SND (compile_internal_prologue_args ce params idx st))
Proof
  strip_tac >> irule runtime_step_extend_no_restore >>
  reverse conj_tac >- simp[runtime_region_internal_prologue_args] >>
  Cases_on `compile_internal_prologue_args ce params idx st` >>
  drule intCallPrologueShapeTheory.compile_internal_prologue_args_shape >>
  strip_tac >>
  `state_insts r = state_insts st ++ new` by
    simp[state_insts_def, all_blocks_def, APPEND_ASSOC] >>
  simp[ctorCallFreeRulesTheory.state_inst_suffix_def, DROP_APPEND, EVERY_MEM] >>
  rpt strip_tac >> qpat_x_assum `EVERY _ new` (drule o REWRITE_RULE [EVERY_MEM]) >> simp[]
QED

Triviality runtime_region_internal_immutable_runs:
  compile_state_ok s ==>
    peak_region_with_extend_runs w {} {} s
    (SND ((if ctor_mode /\ ilen > 0 then
             do alloc_result <- compile_fixed_region_with_id ilen;
                return (SOME (SND alloc_result).buf_operand)
             od
           else return NONE) s))
Proof
  strip_tac >> irule runtime_step_extend_no_restore >>
  reverse conj_tac >- simp[runtime_region_internal_immutable_base] >>
  IF_CASES_TAC
  >- (simp[comp_bind_def, comp_return_def, pairTheory.UNCURRY] >>
      irule (SIMP_RULE (srw_ss()) [] (Q.INST [`P` |-> `\opc. opc <> SETFMP`]
        loweringFunctionOpcodesTheory.outcomes_free_fixed_region)) >>
      simp[ctorCallFreeRulesTheory.state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL]) >>
  simp[comp_return_def, ctorCallFreeRulesTheory.state_inst_suffix_def,
       rich_listTheory.DROP_LENGTH_NIL]
QED

fun runtime_no_setfmp_rule th =
  SIMP_RULE (srw_ss()) [ctorCallFreeRulesTheory.state_inst_suffix_def,
    DISJ_IMP_THM, FORALL_AND_THM] (Q.INST [`P` |-> `\opc. opc <> SETFMP`] th);

Triviality runtime_region_primitive_runs:
  (compile_state_ok s ==> peak_region_with_extend_runs w a {} s (SND (comp_return x s))) /\
  (compile_state_ok s ==> peak_region_with_extend_runs w a {} s (SND (comp_get s))) /\
  (compile_state_ok s ==> peak_region_with_extend_runs w a {} s
    (SND (compile_alloc_buffer n s))) /\
  (compile_state_ok s ==> peak_region_with_extend_runs w a {} s
    (SND (compile_nonreentrant_lock key tr view s))) /\
  (compile_state_ok s ==> peak_region_with_extend_runs w a {} s
    (SND (compile_nonreentrant_unlock key tr view s)))
Proof
  rpt conj_tac >> strip_tac >> irule runtime_step_extend_no_restore >>
  (reverse conj_tac >- simp[runtime_step_return, runtime_step_get, runtime_region_alloc_buffer,
    runtime_region_locking]) >>
  simp ([comp_return_def, comp_get_def, ctorCallFreeRulesTheory.state_inst_suffix_def,
    rich_listTheory.DROP_LENGTH_NIL] @ map runtime_no_setfmp_rule
    [cj 1 loweringFunctionOpcodesTheory.outcomes_free_nonreentrant,
     cj 2 loweringFunctionOpcodesTheory.outcomes_free_nonreentrant,
     ctorCallFreeValuesTheory.outcomes_free_alloc_buffer_suffix])
QED

Triviality runtime_region_emit_runs:
  compile_state_ok s /\ opc <> DALLOCA /\ opc <> SETFMP /\
  EVERY (\l. l IN a) (extend_window_targets (mk_inst 0 opc ops [])) ==>
  peak_region_with_extend_runs w a {} s (SND (emit_op opc ops s)) /\
  peak_region_with_extend_runs w a {} s (SND (emit_void opc ops s)) /\
  peak_region_with_extend_runs w a {} s (SND (emit_inst opc ops outs s))
Proof
  let
    val lift = irule runtime_step_extend_no_restore >>
      (reverse conj_tac >- simp[runtime_step_emit]) >>
      simp ([ctorCallFreeRulesTheory.state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL] @
        map runtime_no_setfmp_rule
          [ctorCallFreeRulesTheory.opcode_every_emit_op_suffix,
           ctorCallFreeRulesTheory.opcode_every_emit_void_suffix,
           ctorCallFreeRulesTheory.opcode_every_emit_inst_suffix])
  in
    strip_tac >> conj_tac >- lift >> conj_tac >> lift
  end
QED

val runtime_run_bind = SIMP_RULE bool_ss [] runtime_step_extend_bind;
val runtime_run_ignore = SIMP_RULE bool_ss [] runtime_step_extend_ignore;

Triviality runtime_region_guarded_body_with_runs:
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type (case ret of SOME t => t | NONE => BaseT BoolT) /\
     ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) fbody /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) /\
  (!ty s. compile_state_ok s /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\
       ~ce.ce_raw_return /\
       (case ce.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) fbody /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
     peak_region_with_extend_runs window {} {} s (SND (compile_stmts ce NoLoop ty fbody s))) ==>
  !st. compile_state_ok st ==>
    peak_region_with_extend_runs window {} {} st
      (SND (compile_guarded_body ce nr key tr view fbody ret st))
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  gen_tac >> disch_tac >> simp_tac bool_ss [compile_guarded_body_def] >>
  ho_match_mp_tac runtime_run_ignore >> conj_tac
  >- (Cases_on `nr` >> simp[comp_return_def, runtime_step_refl, peak_new_position_def] >>
      mp_tac (Q.INST [`w` |-> `window`, `s` |-> `st`, `a` |-> `{}`]
        (cj 4 runtime_region_primitive_runs)) >> simp[peak_new_position_def] >> metis_tac[]) >>
  disch_tac >> ho_match_mp_tac runtime_run_ignore >> conj_tac
  >- (qmatch_goalsub_abbrev_tac `compile_stmts ce NoLoop ty fbody body_state` >>
      qpat_x_assum `!ty s. _ ==> _` (qspecl_then [`ty`, `body_state`] mp_tac) >>
      impl_tac >- (conj_tac >- simp[] >> first_assum ACCEPT_TAC) >> simp[]) >>
  disch_tac >> ho_match_mp_tac runtime_run_bind >>
  qmatch_asmsub_abbrev_tac `compile_state_ok tail_state` >> conj_tac
  >- (mp_tac (Q.INST [`w` |-> `window`, `s` |-> `tail_state`, `a` |-> `{}`]
        (cj 2 runtime_region_primitive_runs)) >> simp[]) >>
  simp_tac bool_ss [comp_get_def, pairTheory.FST, pairTheory.SND] >> disch_tac >>
  Cases_on `block_is_terminated tail_state`
  >- (simp[comp_return_def, runtime_step_refl, peak_new_position_def] >> metis_tac[]) >>
  asm_rewrite_tac[] >> ho_match_mp_tac runtime_run_ignore >> conj_tac
  >- (Cases_on `nr` >> simp[comp_return_def, runtime_step_refl, peak_new_position_def] >>
      mp_tac (Q.INST [`w` |-> `window`, `s` |-> `tail_state`, `a` |-> `{}`]
        (cj 5 runtime_region_primitive_runs)) >> simp[peak_new_position_def] >> metis_tac[]) >>
  disch_tac >> qmatch_asmsub_abbrev_tac `compile_state_ok exit_state` >>
  Cases_on `ret` >> simp_tac bool_ss [optionTheory.option_case_def] >>
  qmatch_goalsub_abbrev_tac `emit_inst opc [] [] exit_state` >>
  mp_tac (Q.INST [`w` |-> `window`, `s` |-> `exit_state`, `a` |-> `{}`,
      `opc` |-> `opc`, `ops` |-> `[]`, `outs` |-> `[]`]
    (DISCH_ALL (CONJUNCT2 (CONJUNCT2 (UNDISCH runtime_region_emit_runs))))) >>
  simp[Abbr `opc`, peak_extend_window_targets_mk_inst]
QED

Triviality runtime_positional_args_no_setfmp:
  !args ce off s.
    EVERY (\i. i.inst_opcode <> SETFMP) (ctorCallFreeRules$state_inst_suffix prefix_len s) ==>
    EVERY (\i. i.inst_opcode <> SETFMP)
      (ctorCallFreeRules$state_inst_suffix prefix_len (SND (compile_register_positional_args ce args off s)))
Proof
  Induct >> simp[compile_register_positional_args_def, ctorCallFreeRulesTheory.every_state_insts_return_suffix] >>
  qx_gen_tac `arg` >> PairCases_on `arg` >> rpt gen_tac >>
  Cases_on `FLOOKUP ce.ce_vars arg0` >> simp[compile_register_positional_args_def] >>
  Cases_on `var_location_memory_size x` >> simp[] >>
  qid_spec_tac `s` >> ho_match_mp_tac ctorCallFreeRulesTheory.every_state_insts_bind_suffix >> simp[] >>
  rpt strip_tac >> irule (SIMP_RULE bool_ss []
    (Q.INST [`P` |-> `\opc. opc <> SETFMP`]
      loweringFunctionOpcodesTheory.outcomes_free_register_abi_arg_suffix)) >> simp[]
QED


Theorem runtime_positional_args_plain_prefix:
  compile_state_ok st ==>
  peak_target_region_step w {} {} st (SND (compile_register_positional_args ce args off st)) /\
  EVERY (\i. i.inst_opcode <> SETFMP)
    (added_insts st (SND (compile_register_positional_args ce args off st)))
Proof
  strip_tac >> simp[runtime_region_positional_args] >>
  simp[added_insts_def, GSYM ctorCallFreeRulesTheory.state_inst_suffix_def] >>
  irule runtime_positional_args_no_setfmp >>
  simp[ctorCallFreeRulesTheory.state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL]
QED

Theorem runtime_guarded_suffix_geometry:
  compile_state_ok b ==>
  peak_target_region_step w {} {} b (SND
    ((if block_is_terminated b then comp_return ()
      else comp_ignore_bind
        (if nr then compile_nonreentrant_unlock key transient view else comp_return ())
        (emit_inst (case ret_ty of NONE => STOP | SOME _ => INVALID) [] [])) b))
Proof
  strip_tac >> Cases_on `block_is_terminated b` >> Cases_on `nr` >> Cases_on `ret_ty` >>
  fs[] >> runtime_region_tac [runtime_region_locking]
QED

Theorem runtime_region_external_body_with_runs:
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type (case ret of SOME t => t | NONE => BaseT BoolT) /\
     ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) fbody /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) /\
  ce.ce_ctor_exit_label = NONE /\
  (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\
       ~env.ce_raw_return /\
       (case env.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) fbody /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    peak_region_with_extend_runs window {} {} st (SND (compile_stmts env NoLoop ty fbody st))) ==>
  !st. compile_state_ok st ==>
    peak_region_with_extend_runs window {} {} st
      (SND (compile_external_function_body ce args nr key tr view fbody ret st))
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  gen_tac >> disch_tac >> simp_tac bool_ss [compile_external_function_body_def] >>
  ho_match_mp_tac runtime_run_bind >>
  conj_tac
  >- (qabbrev_tac `args_end = SND (compile_register_positional_args ce args 4 st)` >>
      `peak_target_region_step window {} {} st args_end` by
        simp[Abbr `args_end`, runtime_region_positional_args] >>
      `EVERY (\i. i.inst_opcode <> SETFMP)
        (ctorCallFreeRules$state_inst_suffix (LENGTH (state_insts st)) args_end)` by
        (simp_tac bool_ss [Abbr `args_end`] >> irule runtime_positional_args_no_setfmp >>
         simp[ctorCallFreeRulesTheory.state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL]) >>
      mp_tac (Q.INST [`w` |-> `window`, `a` |-> `{}`, `p` |-> `{}`,
        `s` |-> `st`, `t` |-> `args_end`] runtime_step_extend_no_restore) >> simp[Abbr `args_end`]) >>
  disch_tac >> Cases_on `compile_register_positional_args ce args 4 st` >>
  rule_assum_tac (SIMP_RULE bool_ss [pairTheory.SND]) >>
  asm_simp_tac bool_ss [pairTheory.FST, pairTheory.SND] >>
  drule (cj 1 entryStateRelTheory.compile_register_positional_args_cenv) >>
  disch_then (fn th => map_every (fn field =>
      assume_tac (SIMP_RULE (srw_ss()) [] (AP_TERM field th)))
    [``\env:compile_env. env.ce_func_defaults``, ``\env:compile_env. env.ce_ctor_exit_label``,
     ``\env:compile_env. env.ce_struct_fields``, ``\env:compile_env. env.ce_func_return_type``,
     ``\env:compile_env. env.ce_return_pc``, ``\env:compile_env. env.ce_raw_return``]) >>
  `return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type q e)) fbody <=>
   return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) fbody` by
    (irule return_stmts_satisfy_lowered_type_frame >> asm_rewrite_tac[]) >>
  mp_tac (Q.INST [`ce` |-> `q`, `window` |-> `window`, `fbody` |-> `fbody`,
      `nr` |-> `nr`, `key` |-> `key`, `tr` |-> `tr`, `view` |-> `view`, `ret` |-> `ret`]
    runtime_region_guarded_body_with_runs) >>
  (impl_tac >-
    (conj_tac >- asm_simp_tac bool_ss [] >>
     rpt gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
     qpat_x_assum `!env ty st. _ ==> _`
       (qspecl_then [`q`, `ty`, `s`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, asm_rewrite_tac[] >> NO_TAC, fs[]]) >>
     simp_tac bool_ss [])) >>
  disch_then (qspec_then `r` mp_tac) >> simp[]
QED


Theorem runtime_region_common_body[local]:
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type (case ret of SOME t => t | NONE => BaseT BoolT) /\
     ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) fbody /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) /\
  ce.ce_ctor_exit_label = NONE /\
  (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\
       ~env.ce_raw_return /\
       (case env.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) fbody /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    ^runtime_entry_region track window {} {} st (SND (compile_stmts env NoLoop ty fbody st))) ==>
  !st. compile_state_ok st ==>
    ^runtime_entry_region track window {} {} st
      (SND (compile_common_function_body ce args kwvars nr key tr view fbody ret st))
Proof
  Cases_on `track` >> simp_tac bool_ss [] >>
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  gen_tac >> disch_tac >>
  simp_tac bool_ss [compile_common_function_body_def, GSYM compile_external_function_body_def, LET_THM] >>
  strip_assume_tac (SIMP_RULE bool_ss []
    (Q.INST [`ce'` |-> `compile_register_kwarg_vars ce kwvars`] register_kwarg_vars_return_fields)) >>
  `return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type (compile_register_kwarg_vars ce kwvars) e)) fbody <=>
   return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) fbody` by
    (irule return_stmts_satisfy_lowered_type_frame >> asm_rewrite_tac[]) >>
  FIRST [irule (SIMP_RULE bool_ss [] runtime_region_external_body_with_runs), irule runtime_region_external_body] >>
  asm_simp_tac bool_ss [loweringRuntimeOpcodesTheory.register_kwarg_vars_defaults,
       loweringShapePropsTheory.compile_register_kwarg_vars_return_pc,
       cj 1 fragFuelRuntimeBodyTheory.compile_register_kwarg_vars_ptrs]
QED

Theorem runtime_region_fallback_body_with_runs:
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type (case ret of SOME t => t | NONE => BaseT BoolT) /\
     ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) fbody /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) /\
  (!ty s. compile_state_ok s /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\
       ~ce.ce_raw_return /\
       (case ce.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) fbody /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    peak_region_with_extend_runs window {} {} s (SND (compile_stmts ce NoLoop ty fbody s))) ==>
  !st. compile_state_ok st ==>
    peak_region_with_extend_runs window {} {} st
      (SND (compile_fallback_body ce pay nr key tr view fbody ret st))
Proof
  disch_tac >> gen_tac >> disch_tac >> simp_tac bool_ss [compile_fallback_body_def] >>
  ho_match_mp_tac runtime_run_ignore >> conj_tac
  >- (Cases_on `pay`
      >- (simp[comp_return_def, runtime_step_refl, peak_new_position_def] >> metis_tac[]) >>
      simp_tac bool_ss [] >> ho_match_mp_tac runtime_run_bind >> conj_tac
      >- (mp_tac (Q.INST [`w` |-> `window`, `s` |-> `st`, `a` |-> `{}`,
           `opc` |-> `CALLVALUE`, `ops` |-> `[]`]
           (DISCH_ALL (CONJUNCT1 (UNDISCH runtime_region_emit_runs)))) >>
          simp[peak_extend_window_targets_mk_inst]) >>
      disch_tac >> ho_match_mp_tac runtime_run_bind >> conj_tac
      >- (qmatch_goalsub_abbrev_tac `emit_op ISZERO operands after_callvalue` >>
          mp_tac (Q.INST [`w` |-> `window`, `s` |-> `after_callvalue`, `a` |-> `{}`,
              `opc` |-> `ISZERO`, `ops` |-> `operands`]
            (DISCH_ALL (CONJUNCT1 (UNDISCH runtime_region_emit_runs)))) >>
          simp[peak_extend_window_targets_mk_inst]) >>
      disch_tac >>
      qmatch_goalsub_abbrev_tac `emit_void ASSERT operands after_iszero` >>
      mp_tac (Q.INST [`w` |-> `window`, `s` |-> `after_iszero`, `a` |-> `{}`,
          `opc` |-> `ASSERT`, `ops` |-> `operands`]
        (DISCH_ALL (CONJUNCT1 (CONJUNCT2 (UNDISCH runtime_region_emit_runs))))) >>
      simp[peak_extend_window_targets_mk_inst]) >>
  disch_tac >> rename1 `compile_state_ok guarded_start` >>
  mp_tac (Q.INST [`ce` |-> `ce`, `window` |-> `window`, `fbody` |-> `fbody`,
      `nr` |-> `nr`, `key` |-> `key`, `tr` |-> `tr`, `view` |-> `view`, `ret` |-> `ret`]
    runtime_region_guarded_body_with_runs) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `guarded_start` mp_tac) >> simp[]
QED

Theorem runtime_internal_scaffold_prefix:
  compile_state_ok s ==>
    (\t. peak_target_region_step w {} {} s t /\
         EVERY (\i. i.inst_opcode <> SETFMP) (added_insts s t))
      (SND ((do imm <- (if ctor /\ im > 0 then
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
             ce_imm_alloca := imm; ce_alloca_locals := T |>,pc) od) s))
Proof
  strip_tac >> simp_tac bool_ss [] >> conj_tac
  >- runtime_region_tac [runtime_region_internal_immutable_base,
       runtime_region_internal_prologue_args, runtime_region_alloc_buffer,
       runtime_region_locking] >>
  `!idx n st. EVERY (\i. i.inst_opcode <> SETFMP) (ctorCallFreeRules$state_inst_suffix n st) ==>
    EVERY (\i. i.inst_opcode <> SETFMP)
      (ctorCallFreeRules$state_inst_suffix n (SND (compile_internal_prologue_args ce params idx st)))` by
    (rpt strip_tac >> Cases_on `compile_internal_prologue_args ce params idx st` >>
     drule intCallPrologueShapeTheory.compile_internal_prologue_args_shape >> strip_tac >>
     `state_insts r = state_insts st ++ new` by
       simp[state_insts_def,all_blocks_def,APPEND_ASSOC] >>
     fs[ctorCallFreeRulesTheory.state_inst_suffix_def,DROP_APPEND,EVERY_APPEND] >>
     irule rich_listTheory.EVERY_DROP >> fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> fs[]) >>
  qmatch_goalsub_abbrev_tac `SND (m s)` >>
  `!n st. EVERY (\i. i.inst_opcode <> SETFMP) (ctorCallFreeRules$state_inst_suffix n st) ==>
    EVERY (\i. i.inst_opcode <> SETFMP) (ctorCallFreeRules$state_inst_suffix n (SND (m st)))` by
    (unabbrev_all_tac >>
     Cases_on `ret` >>
     rpt (FIRST [CHANGED_TAC (simp[ctorCallFreeRulesTheory.every_state_insts_return_suffix,
         ctorCallFreeRulesTheory.opcode_every_emit_op_suffix,
         loweringFunctionOpcodesTheory.outcomes_free_fixed_region,
         loweringFunctionOpcodesTheory.outcomes_free_nonreentrant,
         ctorCallFreeValuesTheory.outcomes_free_alloc_buffer_suffix]),
       ho_match_mp_tac ctorCallFreeRulesTheory.every_state_insts_bind_suffix >> conj_tac,
       ho_match_mp_tac ctorCallFreeRulesTheory.every_state_insts_ignore_bind_suffix >> conj_tac,
       gen_tac, COND_CASES_TAC]) >>
     simp[comp_ignore_bind_def, comp_bind_def, comp_return_def, pairTheory.UNCURRY,
       ctorCallFreeRulesTheory.opcode_every_emit_op_suffix,
       loweringFunctionOpcodesTheory.outcomes_free_fixed_region,
       ctorCallFreeValuesTheory.outcomes_free_alloc_buffer_suffix]) >>
  fs[added_insts_def,ctorCallFreeRulesTheory.state_inst_suffix_def,rich_listTheory.DROP_LENGTH_NIL]
QED

Theorem runtime_internal_scaffold_suffix:
  compile_state_ok s /\ retpc_operand (K T) b pc ==>
  (\t. peak_target_region_step w {} {} s t /\
       EVERY (\i. i.inst_opcode <> SETFMP) (added_insts s t) /\
       EVERY (shape_inst_names (not_fresh_at b)) (added_insts s t) /\
       t.cs_next_var = s.cs_next_var)
    (SND ((do cs <- comp_get;
      (if block_is_terminated cs then return () else
         do (if nr then compile_nonreentrant_unlock key tr vw else return ());
            (case ret of NONE => emit_inst RET [pc] [] | SOME _ => emit_inst INVALID [] []) od);
      return () od) s))
Proof
  strip_tac >> simp_tac bool_ss [] >> conj_tac
  >- runtime_region_tac [runtime_region_locking] >>
  fs[retpc_operand_def] >>
  Cases_on `block_is_terminated s` >>
  simp[comp_get_def,comp_bind_def,comp_ignore_bind_def,comp_return_def,
       pairTheory.UNCURRY,added_insts_def,rich_listTheory.DROP_LENGTH_NIL] >>
  Cases_on `nr` >> simp[compile_nonreentrant_unlock_def] >>
  rpt COND_CASES_TAC >> Cases_on `ret` >>
  simp[loweringShapeRulesTheory.emit_inst_eq,loweringShapeRulesTheory.emit_void_eq,
       comp_return_def,pairTheory.UNCURRY] >>
  simp[state_insts_def,all_blocks_def,APPEND_ASSOC,DROP_APPEND,
       DROP_LENGTH_TOO_LONG,
       DECIDE ``!x y:num. x + y - (x + (y + 1)) = 0``] >>
  simp[shape_inst_names_def,mk_inst_def]
QED

Theorem packaged_region_internal_body_with_runs:
  ce.ce_ctor_exit_label = NONE /\
  (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
    env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
    ((!chunk k. window chunk k) \/
     ((is_inf_bytestring_type ty /\
       ~env.ce_raw_return /\
       (case env.ce_return_pc of
          SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
      return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) fbody /\
      (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    peak_region_with_extend_runs window {} {} st (SND (compile_stmts env NoLoop ty fbody st))) ==>
  !st. compile_state_ok st ==>
    peak_region_with_extend_runs window {} {} st
      (SND (compile_internal_function ce params buf nr key tr view ctor_mode ilen fbody ret st))
Proof
  strip_tac >> gen_tac >> disch_tac >>
  simp_tac bool_ss [compile_internal_function_def, fragFuelTheory.comp_bind_return] >>
  ho_match_mp_tac runtime_run_bind >>
  (conj_tac >-
   (mp_tac (Q.INST [`w` |-> `window`, `s` |-> `st`]
      runtime_region_internal_immutable_runs) >> simp[])) >>
  disch_tac >> ho_match_mp_tac runtime_run_bind >>
  (conj_tac >-
    (qmatch_asmsub_abbrev_tac `compile_state_ok start` >>
     Cases_on `buf` >>
     simp_tac (srw_ss()) [comp_bind_def, comp_return_def, pairTheory.UNCURRY]
     >- (mp_tac (Q.INST [`s` |-> `start`, `w` |-> `window`, `opc` |-> `PARAM`,
           `a` |-> `{}`, `ops` |-> `[Lit 0w]`] (DISCH_ALL (CONJUNCT1 (UNDISCH runtime_region_emit_runs)))) >>
         Cases_on `emit_op PARAM [Lit 0w] start` >> simp[peak_extend_window_targets_mk_inst]) >>
     simp[runtime_step_refl, peak_new_position_def] >> metis_tac[])) >>
  disch_tac >> ho_match_mp_tac runtime_run_bind >>
  (conj_tac >-
    (qmatch_goalsub_abbrev_tac `compile_internal_prologue_args ce params idx start` >>
     mp_tac (Q.INST [`w` |-> `window`, `st` |-> `start`]
       runtime_region_internal_prologue_runs) >> simp[])) >> disch_tac >>
  qmatch_goalsub_abbrev_tac `compile_internal_prologue_args ce params idx start` >>
  Cases_on `compile_internal_prologue_args ce params idx start` >>
  asm_simp_tac bool_ss [pairTheory.FST, pairTheory.SND] >>
  drule intCallPrologueShapeTheory.compile_internal_prologue_args_shape >> strip_tac >>
  qpat_x_assum `FST q = _` (fn th => rewrite_tac[th]) >>
  rule_assum_tac (SIMP_RULE bool_ss [pairTheory.SND]) >>
  ho_match_mp_tac runtime_run_bind >>
  (conj_tac >-
    (mp_tac (Q.INST [`w` |-> `window`, `s` |-> `r`, `opc` |-> `RETPC_PARAM`,
        `a` |-> `{}`, `ops` |-> `[Lit (n2w (idx + LENGTH (params:(string # bool) list)))]`]
      (DISCH_ALL (CONJUNCT1 (UNDISCH runtime_region_emit_runs)))) >>
     fs[peak_extend_window_targets_mk_inst])) >>
  disch_tac >> ho_match_mp_tac runtime_run_ignore >>
  (conj_tac >-
    (qmatch_goalsub_abbrev_tac `SND (emit_op RETPC_PARAM [Lit _] r)` >>
     rename1 `compile_state_ok entry` >>
     Cases_on `ret` >>
     simp[comp_return_def, runtime_step_refl, peak_new_position_def]
     >- metis_tac[] >>
     IF_CASES_TAC >>
     simp[comp_ignore_bind_def, comp_bind_def, comp_return_def, pairTheory.ELIM_UNCURRY,
       runtime_step_refl]
     >- (mp_tac (Q.INST [`w` |-> `window`, `s` |-> `entry`,
          `n` |-> `type_memory_bytes ce (x:type)`, `a` |-> `{}`]
         (cj 3 runtime_region_primitive_runs)) >> simp[peak_new_position_def]) >>
     simp[peak_new_position_def] >> rpt strip_tac >> fs[])) >>
  disch_tac >> ho_match_mp_tac runtime_run_ignore >>
  (conj_tac >-
    (qmatch_goalsub_abbrev_tac `peak_target_region_step window {} {} lock_state _` >>
     Cases_on `nr` >>
     simp[comp_return_def, runtime_step_refl, peak_new_position_def]
     >- (mp_tac (Q.INST [`w` |-> `window`, `s` |-> `lock_state`, `a` |-> `{}`]
          (cj 4 runtime_region_primitive_runs)) >> simp[peak_new_position_def]) >>
     rpt strip_tac >> fs[])) >>
  disch_tac >> ho_match_mp_tac runtime_run_ignore >>
  (conj_tac >-
    (qmatch_goalsub_abbrev_tac `compile_stmts env NoLoop ty fbody body_start` >>
     qpat_x_assum `!env ty st. _ ==> _`
       (qspecl_then [`env`, `ty`, `body_start`] mp_tac) >>
     simp[Abbr `env`])) >>
  disch_tac >> ho_match_mp_tac runtime_run_bind >>
  (conj_tac >-
    (qmatch_goalsub_abbrev_tac `comp_get tail_state` >>
     mp_tac (Q.INST [`w` |-> `window`, `s` |-> `tail_state`, `a` |-> `{}`]
       (cj 2 runtime_region_primitive_runs)) >>
     simp[])) >>
  simp_tac bool_ss [comp_get_def, pairTheory.FST, pairTheory.SND] >>
  disch_tac >>
  qmatch_goalsub_abbrev_tac `block_is_terminated tail_state` >>
  simp_tac bool_ss [loweringFunctionOpcodesTheory.comp_ignore_bind_return_unit] >>
  IF_CASES_TAC
  >- (simp[comp_return_def, runtime_step_refl, peak_new_position_def] >>
      rpt strip_tac >> fs[]) >>
  ho_match_mp_tac runtime_run_ignore >>
  (conj_tac >-
    (Cases_on `nr` >>
     simp[comp_return_def, runtime_step_refl, peak_new_position_def]
     >- (mp_tac (Q.INST [`w` |-> `window`, `s` |-> `tail_state`, `a` |-> `{}`]
          (cj 5 runtime_region_primitive_runs)) >> simp[peak_new_position_def]) >>
     rpt strip_tac >> fs[])) >>
  disch_tac >>
  qmatch_goalsub_abbrev_tac `peak_target_region_step window {} {} epilogue _` >>
  let
    val rule = DISCH_ALL (CONJUNCT2 (CONJUNCT2 (UNDISCH runtime_region_emit_runs)))
  in
    Cases_on `ret` >> simp_tac (srw_ss()) []
    >- (qmatch_goalsub_abbrev_tac `emit_inst RET ops [] epilogue` >>
        mp_tac (Q.INST [`w` |-> `window`, `s` |-> `epilogue`, `a` |-> `{}`,
          `opc` |-> `RET`, `ops` |-> `ops`, `outs` |-> `[]`] rule) >>
        simp[peak_extend_window_targets_mk_inst]) >>
    mp_tac (Q.INST [`w` |-> `window`, `s` |-> `epilogue`, `a` |-> `{}`,
      `opc` |-> `INVALID`, `ops` |-> `[]`, `outs` |-> `[]`] rule) >>
    simp[peak_extend_window_targets_mk_inst]
  end
QED

Theorem runtime_region_no_reserved[local]:
  peak_target_region_step w {} {} s t ==>
  peak_target_region_step w a {} s t
Proof
  strip_tac >> irule runtime_step_mono >> qexistsl_tac [`{}`, `{}`] >> simp[]
QED

(* The two phases consume disjoint binding sets. Jumps may use any of
   the reserved labels in either phase. *)
Triviality runtime_region_partition_scope:
  ^runtime_entry_region_with_scope mods scope track w a p s t /\
  ^runtime_entry_region_with_scope mods scope track w a q t u /\
  (scope ==> s.cs_next_var <= t.cs_next_var /\ t.cs_next_var <= u.cs_next_var /\
    ^runtime_entry_suffix_names s t u) ==>
  ^runtime_entry_region_with_scope mods scope track w a (p UNION q) s u
Proof
  simp_tac bool_ss [] >> strip_tac >>
  irule (SIMP_RULE bool_ss [] runtime_entry_region_compose_scope) >>
  qexists_tac `t` >> asm_rewrite_tac[] >>
  conj_tac >> irule (SIMP_RULE bool_ss [] runtime_entry_region_mono_scope)
  >- (qexistsl_tac [`a`,`p`] >> simp[SUBSET_DEF]) >>
  qexistsl_tac [`a`,`q`] >> simp[SUBSET_DEF]
QED

val runtime_region_partition =
  SIMP_RULE bool_ss [] (Q.INST [`scope` |-> `F`] runtime_region_partition_scope);

Triviality runtime_region_partition_bind_scope:
  ^runtime_entry_region_with_scope mods scope track w a p s (SND (m s)) /\ DISJOINT p q /\
  (!l. l IN q ==> label_external s l) /\
  (compile_state_ok (SND (m s)) /\ (!l. l IN q ==> label_external (SND (m s)) l) ==>
   ^runtime_entry_region_with_scope mods scope track w a q (SND (m s))
     (SND (f (FST (m s)) (SND (m s))))) /\
  (scope ==> s.cs_next_var <= (SND (m s)).cs_next_var /\
    (SND (m s)).cs_next_var <= (SND (comp_bind m f s)).cs_next_var /\
    ^runtime_entry_suffix_names s (SND (m s)) (SND (comp_bind m f s))) ==>
  ^runtime_entry_region_with_scope mods scope track w a (p UNION q) s (SND (comp_bind m f s))
Proof
  simp_tac bool_ss [] >> strip_tac >> simp_tac bool_ss [comp_bind_def, LET_THM, pairTheory.UNCURRY] >>
  irule (SIMP_RULE bool_ss [] runtime_region_partition_scope) >> qexists_tac `SND (m s)` >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [comp_bind_def, LET_THM, pairTheory.UNCURRY]) >>
  asm_rewrite_tac[] >>
  qpat_assum `compile_state_ok _ /\ _ ==> _` match_mp_tac >>
  qmatch_goalsub_abbrev_tac `compile_state_ok t` >>
  drule (SIMP_RULE bool_ss [] runtime_entry_region_geometry_scope) >> strip_tac >>
  fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  rpt strip_tac >>
  drule block_labels_cs_extends >> disch_then (mp_tac o AP_TERM ``MEM (l:string)``) >>
  drule emitHelperPropsTheory.compiler_labels_future_antimono >>
  fs[label_external_def, bound_labels_def, all_blocks_def, MAP_APPEND,
     MAP_REVERSE, EVERY_MEM, SUBSET_DEF, DISJOINT_ALT] >> metis_tac[]
QED

val runtime_region_partition_bind =
  SIMP_RULE bool_ss [] (Q.INST [`scope` |-> `F`] runtime_region_partition_bind_scope);

Theorem runtime_entry_bind = SIMP_RULE (srw_ss()) []
  (Q.INST [`p` |-> `{}:string set`] runtime_region_partition_bind);
Theorem runtime_entry_ignore = REWRITE_RULE [GSYM comp_ignore_bind_def]
  (Q.INST [`f` |-> `\x. k`] runtime_entry_bind);

Theorem runtime_entry_scaffold:
  (compile_state_ok s ==> ^runtime_entry_region track w a p s (SND (comp_return x s))) /\
  (compile_state_ok s ==> ^runtime_entry_region track w a {} s (SND (compile_entry_checks cds pay s)))
Proof
  conj_tac >> disch_tac
  >- (mp_tac (Q.INST [`t` |-> `s`] runtime_entry_plain) >>
      simp[comp_return_def, runtime_step_refl, added_insts_def, rich_listTheory.DROP_LENGTH_NIL]) >>
  `peak_target_region_step w a {} s (SND (compile_entry_checks cds pay s))` by
    (simp[compile_entry_checks_def] >> runtime_region_tac []) >>
  mp_tac (Q.INST [`p` |-> `{}:string set`,
    `t` |-> `SND (compile_entry_checks cds pay s)`] runtime_entry_plain) >>
  simp[peak_runtime_entry_scaffold_no_setfmp]
QED

val runtime_entry_scaffold_rules = SIMP_RULE (srw_ss()) [] runtime_entry_scaffold;

fun runtime_entry_unreserve g =
  (qmatch_goalsub_abbrev_tac `peak_target_region_step w a {} entry_start entry_end` >>
   mp_tac (Q.INST [`a` |-> `{}`, `p` |-> `{}`, `a'` |-> `a`, `p'` |-> `{}`,
     `s` |-> `entry_start`, `t` |-> `entry_end`] runtime_entry_region_mono) >>
   fs[Abbr `entry_start`, Abbr `entry_end`]) g;

Theorem runtime_entry_emit_scope:
  compile_state_ok s /\ opc <> DALLOCA /\ opc <> SETFMP /\
  EVERY (\l. l IN a) (extend_window_targets (mk_inst 0 opc ops [])) ==>
  ^runtime_entry_region_with_scope mods scope track w a {} s (SND (emit_op opc ops s)) /\
  ^runtime_entry_region_with_scope mods scope track w a {} s (SND (emit_inst opc ops outs s))
Proof
  Cases_on `scope` >> simp_tac bool_ss []
  >- (strip_tac >>
      mp_tac (Q.INST [`window` |-> `w`, `allowed` |-> `a`, `binds` |-> `{}`, `st` |-> `s`]
        runtime_step_emit) >> impl_tac >- asm_rewrite_tac[] >>
      strip_tac >> conj_tac
      >- (Cases_on `emit_op opc ops s` >>
          rename1 `emit_op opc ops s = (out,fin)` >>
          drule compilerInstructionSuffixTheory.added_insts_emit_op >> strip_tac >>
          mp_tac (Q.INST [`scope` |-> `T`, `p` |-> `{}`, `t` |-> `fin`] runtime_entry_plain_scope) >>
          fs[mk_inst_def]) >>
      Cases_on `emit_inst opc ops outs s` >>
      rename1 `emit_inst opc ops outs s = (out,fin)` >>
      drule compilerInstructionSuffixTheory.added_insts_emit_inst >> strip_tac >>
      mp_tac (Q.INST [`scope` |-> `T`, `p` |-> `{}`, `t` |-> `fin`] runtime_entry_plain_scope) >>
      fs[mk_inst_def]) >>
  Cases_on `track` >> simp[runtime_step_emit] >> strip_tac >>
  drule_all runtime_region_emit_runs >> simp[]
QED

Theorem runtime_entry_emit =
  SIMP_RULE bool_ss [] (Q.INST [`scope` |-> `F`] runtime_entry_emit_scope)

fun runtime_selector_rule th =
  SIMP_RULE (srw_ss()) [DISJ_IMP_THM, FORALL_AND_THM]
    (Q.INST [`a` |-> `(next_lbl:string) INSERT a`] th);

Theorem runtime_region_selector_case[local]:
  compile_state_ok s /\ k IN a /\ label_external s k /\
  (!t. compile_state_ok t ==> ^runtime_entry_region track w a {} t (SND (body_code t))) ==>
  ^runtime_entry_region track w a {k} s
    (SND (compile_selector_case method sel k body_code s))
Proof
  simp[compile_selector_case_def] >> strip_tac >>
  irule runtime_entry_bind >> simp[DISJ_IMP_THM, SIMP_RULE (srw_ss()) [] runtime_entry_emit, peak_extend_window_targets_mk_inst] >>
  rpt strip_tac >> ho_match_mp_tac (SIMP_RULE (srw_ss()) [] runtime_entry_fresh_bind) >> simp[] >>
  rpt strip_tac >> simp[DISJ_IMP_THM, FORALL_AND_THM] >> irule (runtime_selector_rule runtime_entry_ignore) >>
  fs[DISJ_IMP_THM, FORALL_AND_THM] >> reverse conj_tac
  >- (mp_tac (Q.INST [`opc` |-> `JNZ`, `a` |-> `(next_lbl:string) INSERT a`,
        `ops` |-> `[FST (emit_op EQ [method; Lit (n2w sel)] s); Label k; Label next_lbl]`,
        `outs` |-> `[]`, `s` |-> `t`] (cj 2 (UNDISCH runtime_entry_emit) |> DISCH_ALL)) >>
      simp[DISJ_IMP_THM, FORALL_AND_THM, peak_extend_window_targets_mk_inst]) >>
  rpt strip_tac >> simp[DISJ_IMP_THM, FORALL_AND_THM] >> irule (runtime_selector_rule runtime_entry_open_block) >>
  fs[DELETE_INSERT, DELETE_NON_ELEMENT_RWT, DISJ_IMP_THM, FORALL_AND_THM] >>
  rpt strip_tac >> simp[DISJ_IMP_THM, FORALL_AND_THM] >> irule (runtime_selector_rule runtime_entry_ignore) >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> simp[DISJ_IMP_THM, FORALL_AND_THM] >> irule (runtime_selector_rule runtime_entry_open_block) >>
      simp[runtime_selector_rule runtime_entry_scaffold, DELETE_INSERT]) >>
  mp_tac (Q.INST [`p` |-> `{}:string set`, `p'` |-> `{}:string set`,
    `a'` |-> `(next_lbl:string) INSERT a`, `s` |-> `t'`,
    `t` |-> `SND (body_code (t':compile_state))`] runtime_entry_region_mono) >>
  qpat_x_assum `!t. compile_state_ok t ==> _` (qspec_then `t'` mp_tac) >>
  simp[SUBSET_DEF, DISJ_IMP_THM, FORALL_AND_THM]
QED

Theorem runtime_region_selector_case_scoped:
  compile_state_ok s /\ shape_state s /\ plain_operand s method /\
  isPREFIX "fn_" k /\ k IN a /\ label_external s k /\
  (!t. compile_state_ok t /\ shape_state t ==> peak_region_with_scoped_extend_runs mods w {} {} t (SND (body_code t))) /\
  (!t. t.cs_next_var <= (SND (body_code t)).cs_next_var) ==>
  peak_region_with_scoped_extend_runs mods w a {k} s (SND (compile_selector_case method sel k body_code s))
Proof
  strip_tac >>
  qmatch_goalsub_abbrev_tac `peak_region_with_scoped_extend_runs mods w a {k} s fin` >>
  qabbrev_tac `prefix = comp_bind (emit_op EQ [method; Lit (n2w sel)])
    (\op. comp_bind (fresh_label "next") (\next.
      comp_ignore_bind (emit_inst JNZ [op; Label k; Label next] [])
        (comp_ignore_bind (new_block k) (comp_return next))))` >>
  Cases_on `prefix s` >> rename1 `prefix s = (next,start)` >>
  qabbrev_tac `done = SND (body_code start)` >>
  `fin = SND (new_block next done)` by
    (fs[Abbr `fin`, Abbr `prefix`, Abbr `done`, compile_selector_case_def,
        comp_bind_def, comp_ignore_bind_def, comp_return_def, pairTheory.UNCURRY] >>
     rpt (pairarg_tac >> fs[]) >> gvs[]) >>
  `peak_target_region_step w a {k} s start` by
    (`peak_target_region_step w a {k} s (SND (prefix s))` by
       (qpat_x_assum `prefix s = _` kall_tac >> simp[Abbr `prefix`] >>
        runtime_region_tac [] >> fs[SUBSET_DEF]) >>
     qpat_x_assum `peak_target_region_step w a {k} s (SND (prefix s))` mp_tac >>
     asm_rewrite_tac[pairTheory.SND]) >>
  `~is_label_operand method` by fs[plain_operand_def] >>
  `shape_mode_step (K T) F F jump_label_ok (\st. plain_operand st method)
      prefix (\u st. T)` by
    (simp[Abbr `prefix`, comp_ignore_bind_def] >>
     irule loweringShapeRulesTheory.shape_step_bind_mode >>
     qexists_tac `\op st. plain_operand st method /\ plain_operand st op` >>
     reverse conj_tac
     >- (ho_match_mp_tac shape_step_emit_op_under_mode >>
         mp_tac (Q.INST [`static` |-> `F`, `VP` |-> `K T`]
           (Q.SPEC `[method]` loweringShapeRulesTheory.shape_stable_plain_operands_mode)) >>
         simp[lowered_inst_mode_ok_def, unitShapeDefsTheory.raw_opcode_ok_def,
           unitShapeDefsTheory.inst_shape_ok_def, unitShapeDefsTheory.label_positions_ok_def,
           unitShapeDefsTheory.is_read0_opcode_def, mk_inst_def, is_terminator_def,
           is_param_opcode_def, inst_jump_labels_ok_def, label_or_plain_def,
           plain_operand_def, stackPlanTypesTheory.is_label_operand_def, unitShapeDefsTheory.operand_case_not_label]) >>
     qx_gen_tac `op` >> BETA_TAC >>
     irule loweringShapeRulesTheory.shape_step_bind_mode >>
     qexists_tac `\lbl st. (plain_operand st method /\ plain_operand st op) /\
       compiler_label lbl /\ label_sfx "next" lbl` >>
     reverse conj_tac
     >- (ho_match_mp_tac loweringShapeRulesTheory.shape_step_fresh_label_sfx_mode >>
         mp_tac (Q.INST [`static` |-> `F`, `VP` |-> `K T`]
           (Q.SPEC `[method;op]` loweringShapeRulesTheory.shape_stable_plain_operands_mode)) >> simp[]) >>
     qx_gen_tac `nl` >> BETA_TAC >>
     irule shape_step_pre_fact_mode >>
     qexists_tac `~is_label_operand op /\ compiler_label nl /\ label_sfx "next" nl` >>
     conj_tac >- simp[plain_operand_def] >> strip_tac >>
     `k <> nl` by (Cases_on `k` >> fs[label_sfx_def, fresh_label_output_def]) >>
     irule loweringShapeRulesTheory.shape_step_bind_mode >>
     qexists_tac `\u st. (plain_operand st method /\ plain_operand st op) /\
       compiler_label nl /\ label_sfx "next" nl` >>
     reverse conj_tac
     >- (ho_match_mp_tac shape_step_emit_inst_under_mode >>
         mp_tac (Q.INST [`static` |-> `F`, `VP` |-> `K T`]
           (Q.SPEC `[method;op]` loweringShapeRulesTheory.shape_stable_plain_operands_mode)) >>
         simp[lowered_inst_mode_ok_def, unitShapeDefsTheory.raw_opcode_ok_def,
           unitShapeDefsTheory.inst_shape_ok_def, unitShapeDefsTheory.label_positions_ok_def,
           unitShapeDefsTheory.is_read0_opcode_def, mk_inst_def, is_terminator_def,
           is_param_opcode_def, inst_jump_labels_ok_def, label_or_plain_def,
           unitShapeDefsTheory.operand_case_not_label, jump_label_ok_def, stackPlanTypesTheory.is_label_operand_def] >>
         rpt strip_tac >> gvs[stackPlanTypesTheory.is_label_operand_def, jump_label_ok_def]) >>
     gen_tac >> BETA_TAC >>
     irule loweringShapeRulesTheory.shape_step_conseq_mode >>
     qexistsl_tac [`jump_label_ok`,`\st. T`,`\u st. T`] >>
     simp[] >> irule loweringShapeRulesTheory.shape_step_bind_mode >>
     qexists_tac `\u st. T` >> simp[loweringShapeRulesTheory.shape_step_return_mode] >>
     ho_match_mp_tac loweringShapeRulesTheory.shape_step_new_block_mode >>
     simp[shape_mode_stable_def, jump_label_ok_def, internal_label_ok_def] >>
     Cases_on `k` >> fs[]) >>
  `compile_state_ok start` by fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  `shape_state start` by
    (qpat_assum `shape_mode_step _ _ _ _ prefix _`
       (mp_tac o REWRITE_RULE [shape_mode_step_def]) >> disch_then drule >> simp[]) >>
  `peak_region_with_scoped_extend_runs mods w {} {} start done` by
    (qpat_assum `!t. compile_state_ok t /\ shape_state t ==> _` (qspec_then `start` mp_tac) >>
     asm_simp_tac bool_ss [Abbr `done`]) >>
  `peak_target_region_step w a {k} s fin` by
    (qabbrev_tac `action = \t. if t = start then body_code t else (FST (body_code start),t)` >>
     `fin = SND (compile_selector_case method sel k action s)` by
       (fs[Abbr `fin`, Abbr `prefix`, Abbr `done`, Abbr `action`,
           compile_selector_case_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
        rpt (pairarg_tac >> fs[]) >> gvs[]) >>
     pop_assum SUBST1_TAC >> irule (runtime_geometry runtime_region_selector_case) >>
     asm_simp_tac bool_ss [] >> rpt strip_tac >>
     irule runtime_region_no_reserved >> simp[Abbr `action`] >>
     Cases_on `t = start` >> fs[Abbr `done`, runtime_step_refl]) >>
  `label_external start next /\ next <> k /\
    s.cs_next_var <= start.cs_next_var /\
    EVERY (\i. i.inst_opcode <> SETFMP) (added_insts s start)` by
    (`fresh_label_output "next" s.cs_next_label IN compiler_labels_future s.cs_next_label` by
       simp[emitHelperPropsTheory.fresh_label_output_in_future] >>
     fs[Abbr `prefix`, comp_bind_def, comp_ignore_bind_def, comp_return_def, pairTheory.UNCURRY,
        fresh_label_def, emitHelperTheory.emit_inst_def, emitHelperTheory.emit_op_def,
        new_block_def, fresh_var_def, fresh_id_def, emit_def] >>
     gvs[label_external_def, compile_state_ok_def, bound_labels_def, all_blocks_def,
         added_insts_def, state_insts_def, mk_inst_def, DROP_APPEND, DISJOINT_ALT,
         emitHelperPropsTheory.fresh_label_output_in_future] >>
     `fresh_label_output "next" s.cs_next_label <> k` by
       (disch_then (SUBST_ALL_TAC o SYM) >> fs[emitHelperPropsTheory.fresh_label_output_in_future]) >>
     qpat_x_assum `!x. _ ==> x NOTIN compiler_labels_future s.cs_next_label`
       (qspec_then `fresh_label_output "next" s.cs_next_label` mp_tac) >>
     asm_rewrite_tac[] >>
     simp_tac (srw_ss()) [emitHelperPropsTheory.fresh_label_output_in_future,
       DROP_LENGTH_TOO_LONG, arithmeticTheory.ADD_ASSOC,
       DECIDE ``!x y:num. x + y - (x + (y + 1)) = 0``]) >>
  `label_external done next /\ compile_state_ok done` by
    (qpat_assum `label_external start next` mp_tac >>
     qpat_assum `peak_target_region_step w {} {} start done` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[peak_target_region_step_def, peak_target_emit_step_def] >> strip_tac >>
     drule block_labels_cs_extends >> disch_then (mp_tac o AP_TERM ``MEM (next:string)``) >>
     drule emitHelperPropsTheory.compiler_labels_future_antimono >>
     fs[label_external_def, bound_labels_def, all_blocks_def, MAP_APPEND,
        MAP_REVERSE, EVERY_MEM, SUBSET_DEF] >> metis_tac[]) >>
  `peak_region_with_scoped_extend_runs mods w (next INSERT a) {next} start done` by
    (simp_tac bool_ss [] >> irule (SIMP_RULE bool_ss [] peak_target_region_mono_scoped_runs) >>
     qexistsl_tac [`{}`,`{}`] >> RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
     asm_simp_tac bool_ss [EMPTY_SUBSET]) >>
  `added_insts done fin = [] /\ fin.cs_next_var = done.cs_next_var` by
    (Cases_on `new_block next done` >> fs[] >> drule compilerInstructionSuffixTheory.added_insts_new_block >>
     drule placeMemoryCodeLayoutTheory.new_block_next_var >> simp[]) >>
  `peak_region_with_scoped_extend_runs mods w (next INSERT a) {next} done fin` by
    (`peak_target_region_step w (next INSERT a) {next} done fin` by
       (Cases_on `new_block next done` >> fs[] >>
        metis_tac[runtime_step_block, IN_INSERT]) >>
     mp_tac (Q.INST [`window` |-> `w`, `allowed` |-> `next INSERT a`, `binds` |-> `{next}`,
       `st` |-> `done`, `st'` |-> `fin`] peak_target_region_step_no_restore_scoped_runs) >>
     asm_simp_tac bool_ss [EVERY_DEF]) >>
  `peak_region_with_scoped_extend_runs mods w (next INSERT a) {next} start fin` by
    (simp_tac bool_ss [] >> irule (SIMP_RULE bool_ss [] peak_target_region_step_compose_scoped_extend_runs) >>
     qexists_tac `done` >> RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
     qpat_assum `!t. t.cs_next_var <= _` (qspec_then `start` mp_tac) >>
     asm_simp_tac bool_ss [Abbr `done`, EVERY_DEF, LESS_EQ_REFL]) >>
  `peak_target_emit_step a s start` by fs[peak_target_region_step_def] >>
  `!lbl. lbl IN next INSERT a /\ lbl NOTIN a ==> lbl NOTIN compiler_labels_future start.cs_next_label`
    by (fs[label_external_def] >> metis_tac[]) >>
  qpat_x_assum `fin = _` kall_tac >> qpat_x_assum `fin.cs_next_var = _` kall_tac >>
  mp_tac (Q.SPECL [`a`,`{k}`,`s`,`start`,`fin`,`next INSERT a`,`{next}`]
    (Q.GENL [`t`,`p`,`a`,`b`,`c`,`more`,`binds`] peak_target_scoped_runs_after_plain_prefix)) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_simp_tac bool_ss []
QED

Theorem runtime_region_linear_fn_checks[local]:
  !sels a s. compile_state_ok s /\
    ALL_DISTINCT (MAP SND sels) /\ set (MAP SND sels) SUBSET a /\
    (!k. MEM k (MAP SND sels) ==> label_external s k) /\
    EVERY (\(k,ce,args,cds,pay,nr,key,tr,vw,fss,rt).
      !t. compile_state_ok t ==> ^runtime_entry_region track w {} {} t
        (SND (compile_external_function_body ce args nr key tr vw fss rt t))) exts ==>
    ^runtime_entry_region track w a (set (MAP SND sels)) s
      (SND (compile_linear_fn_checks mid sels exts s))
Proof
  simp_tac bool_ss [] >> Induct >- simp[compile_linear_fn_checks_def, runtime_entry_scaffold_rules] >>
  gen_tac >> PairCases_on `h` >>
  simp[compile_linear_fn_checks_def, INSERT_SUBSET, DISJ_IMP_THM, FORALL_AND_THM] >>
  rpt strip_tac >>
  once_rewrite_tac[comp_ignore_bind_def] >>
  once_rewrite_tac[INSERT_SING_UNION] >>
  irule (SIMP_RULE bool_ss [] runtime_region_partition_bind) >> simp[DISJOINT_ALT] >>
  Cases_on `ALOOKUP exts h1` >> simp[runtime_entry_scaffold_rules] >>
  irule (SIMP_RULE bool_ss [] runtime_region_selector_case) >> simp[] >>
  drule alistTheory.ALOOKUP_MEM >> strip_tac >>
  qpat_x_assum `EVERY _ exts` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then drule >> rename1 `ALOOKUP exts h1 = SOME pkg` >> PairCases_on `pkg` >>
  simp[compile_external_fn_body_def] >> rpt strip_tac >>
  irule runtime_entry_ignore >> simp[runtime_entry_scaffold_rules] >>
  rpt strip_tac >> runtime_entry_unreserve >> simp[EVERY_MEM]
QED

Theorem runtime_selector_package_scoped:
  compile_state_ok s /\ shape_state s /\
  (!t. compile_state_ok t /\ shape_state t ==> peak_region_with_scoped_extend_runs mods w {} {} t
    (SND (compile_external_function_body ce args nr key tr vw fss rt t)) /\
    shape_state (SND (compile_external_function_body ce args nr key tr vw fss rt t))) ==>
  peak_region_with_scoped_extend_runs mods w {} {} s
    (SND (compile_external_fn_body (ce,args,cds,pay,nr,key,tr,vw,fss,rt) s))
Proof
  strip_tac >> Cases_on `compile_entry_checks cds pay s` >>
  rename1 `compile_entry_checks cds pay s = (u,b)` >> Cases_on `u` >>
  drule externalEntryChecksTheory.compile_entry_checks_next_var >> strip_tac >>
  `peak_target_region_step w {} {} s b` by
    (mp_tac (Q.INST [`a` |-> `{}:string set`]
       (cj 2 (runtime_geometry runtime_entry_scaffold))) >> simp[]) >>
  qabbrev_tac `c = SND (compile_external_function_body ce args nr key tr vw fss rt b)` >>
  `compile_state_ok b /\ peak_target_emit_step {} s b` by
    fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  `shape_state b` by
    (mp_tac (Q.SPECL [`cds`,`pay`]
      (Q.INST [`VP` |-> `K T`, `static` |-> `F`] compile_entry_checks_shape_mode)) >>
     simp[shape_mode_step_def] >> disch_then drule >> simp[]) >>
  `peak_region_with_scoped_extend_runs mods w {} {} b c` by
    (simp[Abbr `c`] >> first_x_assum (qspec_then `b` mp_tac) >> simp[]) >>
  `peak_target_region_step w {} {} s c` by
    (irule peak_target_region_step_compose >> qexists_tac `b` >> fs[]) >>
  mp_tac (Q.SPECL [`{}`,`{}`,`s`,`b`,`c`,`{}`,`{}`]
    (Q.GENL [`t`,`p`,`a`,`b`,`c`,`more`,`binds`] peak_target_scoped_runs_after_plain_prefix)) >>
  `EVERY (\i. i.inst_opcode <> SETFMP) (added_insts s b)` by
    (mp_tac (Q.INST [`st` |-> `s`] peak_runtime_entry_scaffold_no_setfmp) >> simp[]) >>
  simp[Abbr `c`, compile_external_fn_body_def, comp_ignore_bind_def, comp_bind_def]
QED

Triviality runtime_region_linear_fn_checks_scoped:
  !sels a s. compile_state_ok s /\ shape_state s /\ plain_operand s mid /\
    ALL_DISTINCT (MAP SND sels) /\ set (MAP SND sels) SUBSET a /\
    (!k. MEM k (MAP SND sels) ==> label_external s k) /\
    EVERY (\(sel,k). isPREFIX "fn_" k) sels /\ EVERY (external_fn_shape_mode_ok F) exts /\
    EVERY (\(k,ce,args,cds,pay,nr,key,tr,vw,fss,rt).
      !t. compile_state_ok t /\ shape_state t ==> peak_region_with_scoped_extend_runs mods w {} {} t
        (SND (compile_external_function_body ce args nr key tr vw fss rt t)) /\
        shape_state (SND (compile_external_function_body ce args nr key tr vw fss rt t))) exts ==>
    peak_region_with_scoped_extend_runs mods w a (set (MAP SND sels)) s
      (SND (compile_linear_fn_checks mid sels exts s))
Proof
  simp_tac bool_ss [] >> Induct
  >- (rpt gen_tac >> disch_tac >> fs[] >> mp_tac (Q.INST [`scope` |-> `T`, `t` |-> `s`, `p` |-> `{}:string set`]
       runtime_entry_plain_scope) >> simp[compile_linear_fn_checks_def, comp_return_def,
         runtime_step_refl, added_insts_def, rich_listTheory.DROP_LENGTH_NIL]) >>
  gen_tac >> PairCases_on `h` >> simp[compile_linear_fn_checks_def, INSERT_SUBSET] >>
  rpt gen_tac >> disch_then strip_assume_tac >> Cases_on `ALOOKUP exts h1` >> fs[]
  >- (simp[comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
      mp_tac (Q.SPECL [`a`,`a`,`set (MAP SND (sels:(num # string) list))`,
        `h1 INSERT set (MAP SND (sels:(num # string) list))`,
        `s`,`SND (compile_linear_fn_checks mid sels exts s)`]
        (Q.GENL [`allowed`,`more`,`binds`,`pending`,`a`,`b`] peak_target_region_mono_scoped_runs)) >>
      first_x_assum (qspecl_then [`a`,`s`] mp_tac) >> simp[SUBSET_DEF]) >>
  rename1 `ALOOKUP exts k = SOME pkg` >>
  qabbrev_tac `m = compile_selector_case mid h0 k (compile_external_fn_body pkg)` >>
  Cases_on `m s` >> rename1 `m s = (u,b)` >>
  `shape_mode_step F F jump_label_ok (\st. plain_operand st mid)
    m (\u st. T)` by
    (mp_tac (Q.SPECL [`[(h0,k)]`,`mid`,`exts`] (Q.INST [`VP` |-> `K T`,`static` |-> `F`] compile_linear_fn_checks_shape_mode)) >>
     simp[Abbr `m`, compile_linear_fn_checks_def, loweringFunctionOpcodesTheory.comp_ignore_bind_return_unit]) >>
  `shape_state b /\ s.cs_next_var <= b.cs_next_var /\ plain_operand b mid` by
    (fs[shape_mode_step_def, shape_fresh_names_def] >> first_x_assum drule >> simp[] >>
     metis_tac[shape_mode_extends_def, plain_operand_mono_mode]) >>
  `peak_region_with_scoped_extend_runs mods w a {k} s (SND (m s))` by
    (qunabbrev_tac `m` >> simp_tac bool_ss [] >>
     MATCH_MP_TAC (SIMP_RULE bool_ss [] runtime_region_selector_case_scoped) >>
     simp[] >> drule alistTheory.ALOOKUP_MEM >> strip_tac >> PairCases_on `pkg` >>
     conj_tac
     >- (gen_tac >> strip_tac >> MATCH_MP_TAC (SIMP_RULE (srw_ss ()) [] runtime_selector_package_scoped) >>
         simp[] >> qpat_assum `EVERY (\(_,_,_,_,_,_,_,_,_,_,_). !t. _) exts`
           (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
         disch_then drule >> POP_ASSUM_LIST (K ALL_TAC) >>
         simp_tac (srw_ss ()) [EVERY_MEM] >> metis_tac[]) >>
     simp[compile_external_fn_body_def] >> REWRITE_TAC [GSYM abiDecoderCountersTheory.abi_decoder_vars_mono_def] >>
     MATCH_MP_TAC abiDecoderCountersTheory.abi_decoder_vars_mono_ignore_bind >>
     simp[
       externalEntryChecksTheory.compile_entry_checks_vars_mono,
       externalEntryChecksTheory.compile_external_function_body_vars_mono]) >>
  qabbrev_tac `tail = compile_linear_fn_checks mid sels exts` >>
  Cases_on `tail b` >> rename1 `tail b = (v,c)` >>
  `!es es'. s.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= b.cs_next_var ==>
      b.cs_next_var <= c.cs_next_var /\
      EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v)) (added_insts b c)` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`P` |-> `\t. loweringShapeDefs$plain_operand
       (\v. not_fresh_at es v \/ ~not_fresh_at es' v) t mid`,
       `m` |-> `tail`, `x` |-> `v`, `Q` |-> `\(u:unit) (t:compile_state). T`,
       `internal` |-> `F`, `LP` |-> `jump_label_ok`] (INST_TYPE [alpha |-> oneSyntax.one_ty] runtime_entry_suffix_shape)) >>
     impl_tac
     >- (simp[] >> conj_tac
         >- (fs[plain_operand_def] >> metis_tac[not_fresh_at_mono]) >>
         simp[Abbr `tail`] >> irule compile_linear_fn_checks_shape_mode >> simp[]) >>
     simp[]) >>
  `b.cs_next_var <= c.cs_next_var` by (first_x_assum (qspecl_then [`s`,`b`] mp_tac) >> simp[]) >>
  once_rewrite_tac[comp_ignore_bind_def, INSERT_SING_UNION] >>
  irule (SIMP_RULE bool_ss [] (Q.INST [`scope` |-> `T`,`track` |-> `F`] runtime_region_partition_bind_scope)) >>
  fs[DISJOINT_ALT, comp_bind_def, GSYM markerTheory.Abbrev_def] >>
  rpt strip_tac >> first_x_assum (qspecl_then [`a`,`b`] mp_tac) >> simp[]
QED

Theorem runtime_region_external_entries[local]:
  !exts a s. compile_state_ok s /\
    ALL_DISTINCT (MAP FST exts) /\ set (MAP FST exts) SUBSET a /\
    (!k. k IN set (MAP FST exts) ==> label_external s k) /\
    EVERY (\(k,ce,args,cds,pay,nr,key,tr,vw,body,rt).
      !t. compile_state_ok t ==> ^runtime_entry_region track w {} {} t
        (SND (compile_external_function_body ce args nr key tr vw body rt t))) exts ==>
    ^runtime_entry_region track w a (set (MAP FST exts)) s
      (SND (compile_external_fn_bodies exts s))
Proof
  simp_tac bool_ss [] >> Induct >- simp[compile_external_fn_bodies_def, runtime_entry_scaffold_rules] >>
  gen_tac >> PairCases_on `h` >>
  simp[compile_external_fn_bodies_def, compile_external_fn_body_def,
       INSERT_SUBSET, FORALL_AND_THM,
       DISJ_IMP_THM] >> rpt gen_tac >> strip_tac >>
  irule (SIMP_RULE bool_ss [] runtime_entry_open_block) >> simp[INSERT_SUBSET, DISJ_IMP_THM, FORALL_AND_THM] >>
  simp[DELETE_INSERT, DELETE_NON_ELEMENT_RWT] >> rpt strip_tac >>
  irule runtime_entry_ignore >> simp[] >>
  conj_tac >- metis_tac[] >>
  irule runtime_entry_ignore >> simp[runtime_entry_scaffold_rules] >>
  rpt strip_tac >> runtime_entry_unreserve
QED

Theorem runtime_region_fallback_case[local]:
  compile_state_ok s /\
  (case fb of NONE => T | SOME (ce,pay,nr,nkey,tr,vw,fss,rt) =>
    !t. compile_state_ok t ==> ^runtime_entry_region track w {} {} t
      (SND (compile_fallback_body ce pay nr nkey tr vw fss rt t))) ==>
  ^runtime_entry_region track w a {} s
    (SND ((case fb of NONE => compile_empty_revert
          | SOME (ce,pay,nr,nkey,tr,vw,fss,rt) =>
              compile_fallback_body ce pay nr nkey tr vw fss rt) s))
Proof
  Cases_on `fb`
  >- (strip_tac >>
      `peak_target_region_step w a {} s (SND (compile_empty_revert s))` by
        (simp[stmtLoweringTheory.compile_empty_revert_def] >>
         runtime_region_tac [runtime_region_alloc_buffer]) >>
      mp_tac (Q.INST [`p` |-> `{}`, `t` |-> `SND (compile_empty_revert s)`] runtime_entry_plain) >>
      simp[peak_runtime_entry_scaffold_no_setfmp]) >>
  PairCases_on `x` >> simp_tac bool_ss [] >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`a` |-> `{}`, `p` |-> `{}`, `a'` |-> `a`, `p'` |-> `{}`,
    `t` |-> `SND (compile_fallback_body x0 x1 x2 x3 x4 x5 x6 x7 s)`] runtime_entry_region_mono) >>
  simp[]
QED

Theorem runtime_region_fallback_after[local]:
  k IN a /\ k NOTIN p /\ label_external s k /\
  ^runtime_entry_region track w a p s (SND (m s)) /\
  (case fb of NONE => T | SOME (ce,pay,nr,nkey,tr,vw,fss,rt) =>
    !t. compile_state_ok t ==> ^runtime_entry_region track w {} {} t
      (SND (compile_fallback_body ce pay nr nkey tr vw fss rt t))) ==>
  ^runtime_entry_region track w a (k INSERT p) s
    (SND (comp_ignore_bind m
      (comp_ignore_bind (new_block k)
        (case fb of NONE => compile_empty_revert
         | SOME (ce,pay,nr,nkey,tr,vw,fss,rt) =>
              compile_fallback_body ce pay nr nkey tr vw fss rt)) s))
Proof
  simp_tac bool_ss [] >> strip_tac >>
  once_rewrite_tac[comp_ignore_bind_def] >>
  `k INSERT p = p UNION {k}` by simp[EXTENSION, DISJ_COMM] >>
  pop_assum SUBST1_TAC >> irule (SIMP_RULE bool_ss [] runtime_region_partition_bind) >>
  simp[DISJOINT_ALT] >> strip_tac >>
  irule (SIMP_RULE bool_ss [] runtime_entry_open_block) >> simp[] >>
  rpt strip_tac >> Cases_on `fb`
  >- (mp_tac (Q.INST [`s` |-> `t`, `fb` |-> `NONE`] runtime_region_fallback_case) >> simp[]) >>
  PairCases_on `x` >> gvs[] >>
  mp_tac (Q.INST [`s` |-> `t`, `fb` |-> `SOME (x0,x1,x2,x3,x4,x5,x6,x7)`]
    runtime_region_fallback_case) >> simp[]
QED

val runtime_fallback_action = ``
  \fb. case fb of NONE => compile_empty_revert
    | SOME (ce,pay,nr,key,tr,vw,fss,rt) => compile_fallback_body ce pay nr key tr vw fss rt
``;

Theorem runtime_fallback_action_shape:
  fallback_shape_mode_ok F fb ==>
  shape_mode_step VP F F compiler_label (\st. T) (^runtime_fallback_action fb) (\u st. T)
Proof
  Cases_on `fb` >> simp_tac bool_ss [optionTheory.option_case_def] >> strip_tac
  >- (PURE_REWRITE_TAC [stmtLoweringTheory.compile_empty_revert_def] >>
      irule loweringShapeRulesTheory.shape_step_bind_mode >>
      qexists_tac `\buf st. loweringShapeDefs$plain_operand VP st buf.buf_operand` >>
      reverse conj_tac >- simp_tac bool_ss [compile_alloc_buffer_shape_mode] >>
      gen_tac >> BETA_TAC >>
      PURE_REWRITE_TAC [emitHelperTheory.emit_inst_def, GSYM emitHelperTheory.emit_void_def] >>
      irule shape_step_emit_void_pre_mode >>
      simp[label_or_plain_def, lowered_inst_mode_ok_def, unitShapeDefsTheory.raw_opcode_ok_def,
        unitShapeDefsTheory.inst_shape_ok_def, unitShapeDefsTheory.label_positions_ok_def, inst_jump_labels_ok_def, mk_inst_def,
        unitShapeDefsTheory.is_read0_opcode_def, is_param_opcode_def] >>
      Cases_on `x.buf_operand` >> simp[plain_operand_def, stackPlanTypesTheory.is_label_operand_def]) >>
  PairCases_on `x` >> simp[compile_fallback_body_shape_mode]
QED

Triviality runtime_region_fallback_case_scoped:
  compile_state_ok s /\ shape_state s /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,fss,rt) =>
    !t. compile_state_ok t /\ shape_state t ==> peak_region_with_scoped_extend_runs mods w {} {} t
      (SND (compile_fallback_body ce pay nr key tr vw fss rt t)) /\
      shape_state (SND (compile_fallback_body ce pay nr key tr vw fss rt t))) ==>
  peak_region_with_scoped_extend_runs mods w a {} s (SND ((^runtime_fallback_action fb) s))
Proof
  Cases_on `fb` >> simp_tac bool_ss [optionTheory.option_case_def] >> strip_tac
  >- (mp_tac (Q.INST [`scope` |-> `T`, `p` |-> `{}:string set`,
        `t` |-> `SND (compile_empty_revert s)`] runtime_entry_plain_scope) >>
      impl_tac >- (simp[peak_runtime_entry_scaffold_no_setfmp, stmtLoweringTheory.compile_empty_revert_def] >>
        runtime_region_tac [runtime_region_alloc_buffer]) >>
      simp_tac bool_ss []) >>
  PairCases_on `x` >>
  mp_tac (Q.SPECL [`{}`,`a`,`{}`,`{}`,`s`,
    `SND (compile_fallback_body x0 x1 x2 x3 x4 x5 x6 x7 s)`]
    (Q.GENL [`allowed`,`more`,`binds`,`pending`,`a`,`b`] peak_target_region_mono_scoped_runs)) >> fs[]
QED

Theorem runtime_region_fallback_after_scoped:
  k IN a /\ k NOTIN p /\ label_external s k /\
  peak_region_with_scoped_extend_runs mods w a p s (SND (m s)) /\
  shape_state (SND (m s)) /\ s.cs_next_var <= (SND (m s)).cs_next_var /\
  fallback_shape_mode_ok F fb /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,fss,rt) =>
    !t. compile_state_ok t /\ shape_state t ==> peak_region_with_scoped_extend_runs mods w {} {} t
      (SND (compile_fallback_body ce pay nr key tr vw fss rt t)) /\
      shape_state (SND (compile_fallback_body ce pay nr key tr vw fss rt t))) ==>
  peak_region_with_scoped_extend_runs mods w a (k INSERT p) s
    (SND (comp_ignore_bind m (comp_ignore_bind (new_block k) (^runtime_fallback_action fb)) s))
Proof
  simp_tac bool_ss [] >> strip_tac >>
  Cases_on `m s` >> rename1 `m s = (u,b)` >>
  Cases_on `new_block k b` >> rename1 `new_block k b = (old,t)` >>
  qabbrev_tac `f = ^runtime_fallback_action fb` >>
  Cases_on `f t` >> rename1 `f t = (v,c)` >> Cases_on `v` >>
  `t.cs_next_var = b.cs_next_var /\ shape_state t /\ ci_mono b t /\ added_insts b t = []` by
    metis_tac[shape_state_new_block, placeMemoryCodeLayoutTheory.new_block_next_var,
      ci_mono_new_block, compilerInstructionSuffixTheory.added_insts_new_block, pairTheory.SND] >>
  `!es es'. es'.cs_next_var <= b.cs_next_var ==> b.cs_next_var <= c.cs_next_var /\
     EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v)) (added_insts b c)` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`VP` |-> `\v. not_fresh_at es v \/ ~not_fresh_at es' v`]
       runtime_fallback_action_shape) >>
     simp[GSYM markerTheory.Abbrev_def, shape_mode_step_def] >>
     disch_then (qspecl_then [`t`,`c`] mp_tac) >>
     `shape_fresh_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v) t`
       by (simp[shape_fresh_names_def] >> metis_tac[not_fresh_at_mono]) >>
     simp[shape_mode_extends_def] >> strip_tac >> fs[ci_mono_def] >>
     drule_all compilerInstructionSuffixTheory.added_insts_append >> simp[]) >>
  `b.cs_next_var <= c.cs_next_var` by (first_x_assum (qspecl_then [`s`,`b`] mp_tac) >> simp[]) >>
  `k INSERT p = p UNION {k}` by simp[EXTENSION, DISJ_COMM] >>
  pop_assum SUBST1_TAC >> once_rewrite_tac[comp_ignore_bind_def] >>
  irule (SIMP_RULE bool_ss [] (Q.INST [`scope` |-> `T`,`track` |-> `F`] runtime_region_partition_bind_scope)) >>
  fs[DISJOINT_ALT, comp_ignore_bind_def, comp_bind_def] >>
  strip_tac >>
  `!t'. compile_state_ok t' /\ shape_state t' ==>
      peak_region_with_scoped_extend_runs mods w a {} t' (SND (f t'))` by
    (simp_tac bool_ss [] >> rpt strip_tac >>
     mp_tac (Q.INST [`s` |-> `t'`] runtime_region_fallback_case_scoped) >>
     simp[GSYM markerTheory.Abbrev_def]) >>
  `peak_target_region_step w a {k} b t` by metis_tac[runtime_step_block, IN_SING] >>
  `peak_target_emit_step a b t /\ compile_state_ok t` by
    fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  `peak_region_with_scoped_extend_runs mods w a {} t c` by
    (qpat_assum `!t'. compile_state_ok t' /\ shape_state t' ==> peak_region_with_scoped_extend_runs _ _ _ _ _ _`
       (qspec_then `t` mp_tac) >>
     qpat_assum `f t = ((),c)` (fn th => ONCE_REWRITE_TAC [th]) >>
     simp_tac bool_ss [pairTheory.SND] >> disch_then (drule_all_then ACCEPT_TAC)) >>
  `peak_target_region_step w a {k} t c` by
    (irule runtime_step_mono >> qexistsl_tac [`a`,`{}:string set`] >> simp[]) >>
  `peak_target_region_step w a {k} b c` by
    (irule peak_target_region_step_compose >> qexists_tac `t` >> simp[]) >>
  mp_tac (Q.SPECL [`a`,`{k}`,`b`,`t`,`c`,`a`,`{}`]
    (Q.GENL [`t`,`p`,`a`,`b`,`c`,`more`,`binds`] peak_target_scoped_runs_after_plain_prefix)) >>
  simp[]
QED

Theorem runtime_ordinary_after_dispatch_scoped:
  compile_state_ok s /\ shape_state s /\ plain_operand s mid /\
  ALL_DISTINCT (k::MAP SND sels) /\ set (k::MAP SND sels) SUBSET a /\
  (!l. MEM l (k::MAP SND sels) ==> label_external s l) /\ jump_label_ok k /\
  EVERY (\(sel,l). isPREFIX "fn_" l) sels /\ EVERY (external_fn_shape_mode_ok F) exts /\
  EVERY (\(l,ce,args,cds,pay,nr,key,tr,vw,fss,rt).
    !t. compile_state_ok t /\ shape_state t ==> peak_region_with_scoped_extend_runs mods w {} {} t
      (SND (compile_external_function_body ce args nr key tr vw fss rt t)) /\
      shape_state (SND (compile_external_function_body ce args nr key tr vw fss rt t))) exts /\
  fallback_shape_mode_ok F fb /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,fss,rt) =>
    !t. compile_state_ok t /\ shape_state t ==> peak_region_with_scoped_extend_runs mods w {} {} t
      (SND (compile_fallback_body ce pay nr key tr vw fss rt t)) /\
      shape_state (SND (compile_fallback_body ce pay nr key tr vw fss rt t))) ==>
  peak_region_with_scoped_extend_runs mods w a (k INSERT set (MAP SND sels)) s
    (SND ((do compile_linear_fn_checks mid sels exts; emit_inst JMP [Label k] [];
              new_block k; (^runtime_fallback_action fb) od) s))
Proof
  simp_tac bool_ss [] >> strip_tac >> fs[] >>
  qabbrev_tac `m = compile_linear_fn_checks mid sels exts` >>
  qabbrev_tac `j = emit_inst JMP [Label k] []` >>
  Cases_on `m s` >> rename1 `m s = (u,b)` >>
  Cases_on `j b` >> rename1 `j b = (v,c)` >>
  mp_tac (Q.INST [`m` |-> `comp_ignore_bind m j`,`p` |-> `set (MAP SND (sels:(num # string) list))`]
    (INST_TYPE [alpha |-> oneSyntax.one_ty] runtime_region_fallback_after_scoped)) >>
  simp[comp_ignore_bind_def, comp_bind_def, pairTheory.UNCURRY] >>
  impl_tac >- (
  `peak_region_with_scoped_extend_runs mods w a (set (MAP SND sels)) s b` by
    (qspecl_then [`sels`,`a`,`s`] mp_tac runtime_region_linear_fn_checks_scoped >>
     simp[GSYM markerTheory.Abbrev_def]) >>
  `shape_state b /\ s.cs_next_var <= b.cs_next_var` by
    (qspecl_then [`sels`,`mid`,`exts`] mp_tac (Q.INST [`VP` |-> `K T`, `static` |-> `F`] compile_linear_fn_checks_shape_mode) >>
     simp[GSYM markerTheory.Abbrev_def, shape_mode_step_def] >>
     disch_then (qspecl_then [`s`,`b`] mp_tac) >> simp[shape_mode_extends_def]) >>
  `added_insts b c = [mk_inst b.cs_next_id JMP [Label k] []] /\ b.cs_next_var <= c.cs_next_var` by
    (qunabbrev_tac `j` >> drule compilerInstructionSuffixTheory.added_insts_emit_inst >> simp[ci_mono_def]) >>
  `shape_state c` by
    (qunabbrev_tac `j` >>
     mp_tac (Q.SPECL [`F`,`jump_label_ok`,`b`,`c`,`mk_inst b.cs_next_id JMP [Label k] []`]
       (Q.INST [`static` |-> `F`,`VP` |-> `K T`] loweringShapeRulesTheory.shape_append_inst_mode)) >>
     gvs[loweringShapeRulesTheory.emit_inst_eq, mk_inst_def, shape_inst_names_def, lowered_inst_mode_ok_def,
       unitShapeDefsTheory.raw_opcode_ok_def, unitShapeDefsTheory.inst_shape_ok_def,
       unitShapeDefsTheory.label_positions_ok_def, inst_jump_labels_ok_def,
       unitShapeDefsTheory.is_read0_opcode_def, is_param_opcode_def]) >>
  `compile_state_ok b` by fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  `peak_region_with_scoped_extend_runs mods w a (set (MAP SND sels)) b c` by
    (mp_tac (Q.INST [`scope` |-> `T`, `s` |-> `b`, `opc` |-> `JMP`,
       `ops` |-> `[Label k]`, `outs` |-> `[]`] runtime_entry_emit_scope) >>
     impl_tac >- simp[peak_extend_window_targets_mk_inst] >>
     disch_then (mp_tac o CONJUNCT2 o SIMP_RULE bool_ss []) >>
     asm_simp_tac bool_ss [GSYM markerTheory.Abbrev_def, pairTheory.SND] >>
     mp_tac (Q.SPECL [`a`,`a`,`{}`,`set (MAP SND (sels:(num # string) list))`,`b`,`c`]
       (Q.GENL [`allowed`,`more`,`binds`,`pending`,`a`,`b`] peak_target_region_mono_scoped_runs)) >>
     simp_tac bool_ss [EMPTY_SUBSET, SUBSET_REFL]) >>
  `s.cs_next_var <= c.cs_next_var` by decide_tac >>
  mp_tac (Q.SPECL [`a`,`set (MAP SND (sels:(num # string) list))`,`s`,`b`,`c`]
    (Q.GENL [`t`,`p`,`a`,`b`,`c`] peak_target_region_step_compose_scoped_extend_runs)) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
  simp[shape_inst_names_def, mk_inst_def]) >> simp[]
QED

Theorem runtime_plain_region_label_external:
  peak_target_region_step w a binds s t /\ label_external s l /\ l NOTIN binds ==>
  label_external t l
Proof
  simp_tac bool_ss [peak_target_region_step_def, peak_target_emit_step_def] >> strip_tac >>
  drule block_labels_cs_extends >> disch_then (mp_tac o AP_TERM ``MEM (l:string)``) >>
  drule emitHelperPropsTheory.compiler_labels_future_antimono >>
  fs[label_external_def, bound_labels_def, all_blocks_def, MAP_APPEND, MAP_REVERSE, EVERY_MEM, SUBSET_DEF] >>
  metis_tac[]
QED

Theorem runtime_linear_dispatch_prefix_region:
  compile_state_ok s /\ k IN a ==>
  peak_target_region_step w a {} s (SND (compile_linear_dispatch_prefix k s))
Proof
  simp[compile_linear_dispatch_prefix_def] >> strip_tac >>
  runtime_region_tac [DELETE_NON_ELEMENT_RWT, SUBSET_DEF] >> metis_tac[]
QED

Theorem runtime_ordinary_reserved_entry_scoped:
  compile_state_ok s /\ shape_state s /\ ALL_DISTINCT (k::MAP SND sels) /\
  set (k::MAP SND sels) SUBSET a /\ (!l. MEM l (k::MAP SND sels) ==> label_external s l) /\
  jump_label_ok k /\ ~label_sfx "dispatch" k /\
  EVERY (\(sel,l). isPREFIX "fn_" l) sels /\ EVERY (external_fn_shape_mode_ok F) exts /\
  EVERY (\(l,ce,args,cds,pay,nr,key,tr,vw,fss,rt).
    !t. compile_state_ok t /\ shape_state t ==> peak_region_with_scoped_extend_runs mods w {} {} t
      (SND (compile_external_function_body ce args nr key tr vw fss rt t)) /\
      shape_state (SND (compile_external_function_body ce args nr key tr vw fss rt t))) exts /\
  fallback_shape_mode_ok F fb /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,fss,rt) =>
    !t. compile_state_ok t /\ shape_state t ==> peak_region_with_scoped_extend_runs mods w {} {} t
      (SND (compile_fallback_body ce pay nr key tr vw fss rt t)) /\
      shape_state (SND (compile_fallback_body ce pay nr key tr vw fss rt t))) ==>
  peak_region_with_scoped_extend_runs mods w a (k INSERT set (MAP SND sels)) s
    (SND ((do mid <- compile_linear_dispatch_prefix k; compile_linear_fn_checks mid sels exts;
              emit_inst JMP [Label k] []; new_block k; (^runtime_fallback_action fb) od) s))
Proof
  simp_tac bool_ss [] >> strip_tac >> fs[] >>
  `peak_target_region_step w a {} s (SND (compile_linear_dispatch_prefix k s))` by
    simp[runtime_linear_dispatch_prefix_region] >>
  Cases_on `compile_linear_dispatch_prefix k s` >>
  rename1 `compile_linear_dispatch_prefix k s = (mid,b)` >>
  `shape_state b /\ plain_operand b mid /\ s.cs_next_var <= b.cs_next_var` by
    (qspec_then `k` mp_tac (Q.INST [`static` |-> `F`, `VP` |-> `K T`] compile_linear_dispatch_prefix_shape_mode) >>
     simp[shape_mode_step_def] >> disch_then (qspecl_then [`s`,`mid`,`b`] mp_tac) >> simp[shape_mode_extends_def]) >>
  `peak_target_region_step w a {} s b` by fs[] >>
  `!l. MEM l (k::MAP SND sels) ==> label_external b l` by
    (rpt strip_tac >> irule runtime_plain_region_label_external >>
     qexistsl_tac [`a`,`{}:string set`,`s`,`w`] >> fs[]) >>
  qabbrev_tac `fin = SND ((do compile_linear_fn_checks mid sels exts; emit_inst JMP [Label k] [];
                            new_block k; (^runtime_fallback_action fb) od) b)` >>
  `compile_state_ok b /\ peak_target_emit_step a s b` by fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  `peak_region_with_scoped_extend_runs mods w a (k INSERT set (MAP SND sels)) b fin` by
    (mp_tac (Q.INST [`s` |-> `b`] runtime_ordinary_after_dispatch_scoped) >> simp[Abbr `fin`]) >>
  `peak_target_region_step w a (k INSERT set (MAP SND sels)) s fin` by
    (irule peak_target_region_step_compose >> qexists_tac `b` >> fs[] >>
     irule runtime_step_mono >> qexistsl_tac [`a`,`{}`] >> simp[]) >>
  `EVERY (\i. i.inst_opcode <> SETFMP) (added_insts s b)` by
    (qpat_assum `compile_linear_dispatch_prefix k s = _`
       (fn eq => mp_tac (SIMP_RULE bool_ss [eq, pairTheory.SND]
          (Q.INST [`st` |-> `s`] (List.last (CONJUNCTS peak_runtime_entry_scaffold_no_setfmp))))) >> simp[]) >>
  `peak_region_with_scoped_extend_runs mods w a (k INSERT set (MAP SND sels)) s fin` by
    (irule peak_target_scoped_runs_after_plain_prefix >> conj_tac >- simp[] >>
     qexistsl_tac [`b`,`k INSERT set (MAP SND (sels:(num # string) list))`,`a`] >>
     simp[]) >>
  fs[Abbr `fin`, comp_bind_def, comp_ignore_bind_def]
QED

Theorem runtime_ordinary_fresh_entry_scoped:
  compile_state_ok s /\ shape_state s /\ ALL_DISTINCT (MAP SND sels) /\
  set (MAP SND sels) SUBSET a /\ (!l. MEM l (MAP SND sels) ==> label_external s l) /\
  EVERY (\(sel,l). isPREFIX "fn_" l) sels /\ EVERY (external_fn_shape_mode_ok F) exts /\
  EVERY (\(l,ce,args,cds,pay,nr,key,tr,vw,fss,rt).
    !t. compile_state_ok t /\ shape_state t ==> peak_region_with_scoped_extend_runs mods w {} {} t
      (SND (compile_external_function_body ce args nr key tr vw fss rt t)) /\
      shape_state (SND (compile_external_function_body ce args nr key tr vw fss rt t))) exts /\
  fallback_shape_mode_ok F fb /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,fss,rt) =>
    !t. compile_state_ok t /\ shape_state t ==> peak_region_with_scoped_extend_runs mods w {} {} t
      (SND (compile_fallback_body ce pay nr key tr vw fss rt t)) /\
      shape_state (SND (compile_fallback_body ce pay nr key tr vw fss rt t))) ==>
  peak_region_with_scoped_extend_runs mods w a (set (MAP SND sels)) s
    (SND ((do k <- fresh_label "fallback"; mid <- compile_linear_dispatch_prefix k;
              compile_linear_fn_checks mid sels exts; emit_inst JMP [Label k] [];
              new_block k; (^runtime_fallback_action fb) od) s))
Proof
  simp_tac bool_ss [] >> strip_tac >> Cases_on `fresh_label "fallback" s` >>
  rename1 `fresh_label "fallback" s = (k,b)` >>
  drule_all_then strip_assume_tac emitHelperPropsTheory.fresh_label_produces_external >>
  `peak_target_emit_step a s b /\ k IN compiler_labels_future s.cs_next_label` by
    (mp_tac (Q.INST [`st` |-> `s`, `mid` |-> `b`, `lbl` |-> `k`, `suffix` |-> `"fallback"`,
       `allowed` |-> `a`, `window` |-> `w`, `binds` |-> `{}:string set`] runtime_step_fresh) >>
     fs[peak_target_region_step_def]) >>
  `!l. MEM l (MAP SND sels) ==> label_external b l /\ l <> k` by
    (`compiler_labels_future b.cs_next_label SUBSET compiler_labels_future s.cs_next_label` by
       (irule emitHelperPropsTheory.compiler_labels_future_antimono >> simp[]) >>
     rpt strip_tac >> qpat_assum `!l. MEM l (MAP SND sels) ==> _` (drule_then mp_tac) >>
     fs[label_external_def, SUBSET_DEF] >> metis_tac[]) >>
  `shape_state b /\ s.cs_next_var = b.cs_next_var /\ added_insts s b = []` by
    (drule compilerInstructionSuffixTheory.added_insts_fresh_label >> simp[] >> strip_tac >>
     conj_tac >- (irule loweringShapeRulesTheory.shape_state_same_code >> qexists_tac `s` >> gvs[fresh_label_def]) >>
     gvs[fresh_label_def]) >>
  `jump_label_ok k /\ ~label_sfx "dispatch" k` by
    (simp[jump_label_ok_def, compiler_label_def, emitHelperPropsTheory.fresh_label_output_in_future] >>
     simp[label_sfx_def] >> rpt strip_tac >> drule emitHelperPropsTheory.fresh_label_output_inj >> simp[]) >>
  qabbrev_tac `fin = SND ((do mid <- compile_linear_dispatch_prefix k;
    compile_linear_fn_checks mid sels exts; emit_inst JMP [Label k] [];
    new_block k; (^runtime_fallback_action fb) od) b)` >>
  `peak_region_with_scoped_extend_runs mods w (k INSERT a) (k INSERT set (MAP SND sels)) b fin` by
    (mp_tac (Q.INST [`s` |-> `b`,`a` |-> `k INSERT a`] runtime_ordinary_reserved_entry_scoped) >>
     simp_tac bool_ss [Abbr `fin`] >> impl_tac
     >- (asm_simp_tac bool_ss [ALL_DISTINCT, LIST_TO_SET, INSERT_SUBSET, MEM] >>
         fs[SUBSET_DEF] >> rpt strip_tac >> res_tac >> fs[]) >>
     disch_then ACCEPT_TAC) >>
  `peak_target_region_step w a (set (MAP SND sels)) s fin` by
    (irule peak_target_region_step_fresh_label_scope >> conj_tac >- simp[] >> qexistsl_tac [`k`,`b`,`"fallback"`] >> fs[]) >>
  mp_tac (Q.SPECL [`a`,`set (MAP SND (sels:(num # string) list))`,`s`,`b`,`fin`,
    `k INSERT a`,`k INSERT set (MAP SND (sels:(num # string) list))`]
    (Q.GENL [`t`,`p`,`a`,`b`,`c`,`more`,`binds`] peak_target_scoped_runs_after_plain_prefix)) >>
  impl_tac >- (asm_simp_tac bool_ss [EVERY_DEF] >> fs[label_external_def] >> metis_tac[]) >>
  disch_then (fn th => ONCE_REWRITE_TAC [comp_bind_def] >>
    qpat_assum `fresh_label "fallback" s = _` (fn eq => simp_tac bool_ss [eq, LET_THM, pairTheory.UNCURRY]) >>
    qpat_assum `Abbrev (fin = _)` (fn ab => REWRITE_TAC [GSYM (SIMP_RULE bool_ss [markerTheory.Abbrev_def] ab)]) >> MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] th))
QED

Theorem runtime_region_ordinary_prefix[local]:
  compile_state_ok s /\
  ALL_DISTINCT (MAP FST exts) /\ set (MAP FST exts) SUBSET a /\
  (!k. MEM k (MAP FST exts) ==> label_external s k) /\
  MAP SND lsels = MAP FST exts /\
  EVERY (\(k,ce,args,cds,pay,nr,nkey,tr,vw,fss,rt).
    !t. compile_state_ok t ==> ^runtime_entry_region track w {} {} t
      (SND (compile_external_function_body ce args nr nkey tr vw fss rt t))) exts /\
  (case fb of NONE => T | SOME (ce,pay,nr,nkey,tr,vw,fss,rt) =>
    !t. compile_state_ok t ==> ^runtime_entry_region track w {} {} t
      (SND (compile_fallback_body ce pay nr nkey tr vw fss rt t))) ==>
  ^runtime_entry_region track w a (set (MAP FST exts)) s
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
  simp_tac bool_ss [] >> strip_tac >>
  irule (SIMP_RULE bool_ss [] runtime_entry_fresh_bind) >> simp[] >>
  rpt strip_tac >>
  qmatch_goalsub_abbrev_tac `comp_ignore_bind dispatch (comp_ignore_bind (new_block k) _)` >>
  qmatch_goalsub_abbrev_tac `peak_target_region_step w (k INSERT a) (k INSERT labels) t _` >>
  mp_tac (Q.ISPECL [`dispatch:compile_state -> unit # compile_state`, `t:compile_state`,
    `labels:string set`, `(k:string) INSERT a`]
    (Q.GENL [`m`, `s`, `p`, `a`] runtime_region_fallback_after)) >>
  simp[Abbr `dispatch`, DISJ_IMP_THM, FORALL_AND_THM] >>
  (impl_tac >- (fs[Abbr `labels`, DISJ_IMP_THM, FORALL_AND_THM] >>
  irule (runtime_selector_rule runtime_entry_bind) >> simp[] >>
  reverse conj_tac
  >- (`peak_target_region_step w (k INSERT a) {} t (SND (compile_linear_dispatch_prefix k t))` by
        (simp[compile_linear_dispatch_prefix_def] >>
         runtime_region_tac [DELETE_NON_ELEMENT_RWT, SUBSET_DEF] >> metis_tac[]) >>
      mp_tac (Q.INST [`p` |-> `{}:string set`, `s` |-> `t`, `a` |-> `(k:string) INSERT a`,
        `t` |-> `SND (compile_linear_dispatch_prefix k t)`] runtime_entry_plain) >>
      simp[peak_runtime_entry_scaffold_no_setfmp, DISJ_IMP_THM, FORALL_AND_THM]) >>
  rpt strip_tac >> once_rewrite_tac[comp_ignore_bind_def] >>
  irule (SIMP_RULE (srw_ss()) [DISJ_IMP_THM, FORALL_AND_THM]
    (Q.INST [`q` |-> `{}:string set`, `a` |-> `(k:string) INSERT a`] runtime_region_partition_bind)) >>
  simp[] >> conj_tac
  >- (strip_tac >> qmatch_goalsub_abbrev_tac `emit_inst JMP [Label k] [] dispatch_end` >>
      mp_tac (Q.INST [`s` |-> `dispatch_end`, `a` |-> `(k:string) INSERT a`,
        `opc` |-> `JMP`, `ops` |-> `[Label k]`, `outs` |-> `[]`]
        (DISCH_ALL (cj 2 (UNDISCH runtime_entry_emit)))) >>
      simp[peak_extend_window_targets_mk_inst, DISJ_IMP_THM, FORALL_AND_THM]) >>
  qpat_assum `MAP SND lsels = _` (SUBST1_TAC o SYM) >>
  mp_tac (Q.SPECL [`lsels`, `k INSERT a`, `SND (compile_linear_dispatch_prefix k t)`]
    (Q.INST [`mid` |-> `FST (compile_linear_dispatch_prefix k t)`] runtime_region_linear_fn_checks)) >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  fs[SUBSET_DEF] >> metis_tac[])) >> simp[]
QED

Theorem runtime_ordinary_entry_region_cut[local]:
  compile_generate_runtime sels exts ints fb Linear 0 0 [] info
    (initial_compile_state lbl) = ((),fin) /\
  lbl NOTIN compiler_labels_future 0 /\
  ALL_DISTINCT (MAP FST exts) /\ set (MAP FST exts) SUBSET a /\
  (!k. MEM k (MAP FST exts) ==> label_external (initial_compile_state lbl) k) /\
  MAP (FST o SND) sels = MAP FST exts /\
  EVERY (\(k,ce,args,cds,pay,nr,nkey,tr,vw,fss,rt).
    !t. compile_state_ok t ==> ^runtime_entry_region track w {} {} t
      (SND (compile_external_function_body ce args nr nkey tr vw fss rt t))) exts /\
  (case fb of NONE => T | SOME (ce,pay,nr,nkey,tr,vw,fss,rt) =>
    !t. compile_state_ok t ==> ^runtime_entry_region track w {} {} t
      (SND (compile_fallback_body ce pay nr nkey tr vw fss rt t))) ==>
  ?mid r. ^runtime_entry_region track w a (set (MAP FST exts)) (initial_compile_state lbl) mid /\
          compile_internal_fn_bodies ints mid = (r,fin)
Proof
  simp_tac bool_ss [] >>
  simp[fragFuelRuntimeTheory.compile_generate_runtime_linear_split] >> strip_tac >>
  qpat_x_assum `comp_ignore_bind _ _ _ = _` mp_tac >>
  once_rewrite_tac[comp_ignore_bind_def] >> once_rewrite_tac[comp_bind_def] >>
  simp[pairTheory.UNCURRY] >>
  strip_tac >> qmatch_asmsub_abbrev_tac `comp_bind _ _ mid` >>
  qexists_tac `mid` >> conj_tac
  >- (simp[Abbr `mid`] >> irule (SIMP_RULE bool_ss [] runtime_region_ordinary_prefix) >>
      `compile_state_ok (initial_compile_state lbl)` by
        simp[compile_state_ok_def, initial_compile_state_def, bound_labels_def, DISJOINT_ALT] >>
      `MAP (\(sel,k,z). k) sels = MAP FST exts` by
        (qpat_assum `MAP _ sels = _` (SUBST1_TAC o SYM) >>
         irule MAP_CONG >> simp[pairTheory.FORALL_PROD, combinTheory.o_DEF]) >>
      simp[MAP_MAP_o, combinTheory.o_DEF, pairTheory.LAMBDA_PROD] >>
      Cases_on `fb` >> fs[] >> PairCases_on `x` >> fs[]) >>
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
  simp[compile_store_bytestring_def, SIMP_RULE (srw_ss()) [compile_bytestring_rounded_len_def, comp_bind_assoc,
                         fragFuelTheory.comp_bind_return] compile_bytestring_copy_len_def] >>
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

Theorem runtime_region_group_entries:
  !entries a s. compile_state_ok s /\ common.ec_common_label IN a /\
    ALL_DISTINCT (MAP (\(_,k,_,_). k) entries) /\
    set (MAP (\(_,k,_,_). k) entries) SUBSET a /\
    (!k. MEM k (MAP (\(_,l,_,_). l) entries) ==> label_external s k) /\
    (!e ct t. MEM e (MAP (\(_,_,_,d). d) vars) /\ compile_state_ok t ==>
      peak_target_region_step w {} {} t (SND (compile_expr common.ec_env ct e t))) ==>
    ^runtime_entry_region track w a (set (MAP (\(_,k,_,_). k) entries)) s
      (SND (compile_group_entries method entries common vars off s))
Proof
  simp_tac bool_ss [] >> Induct >- simp[compile_group_entries_def, runtime_entry_scaffold_rules] >>
  gen_tac >> PairCases_on `h` >>
  simp[compile_group_entries_def, INSERT_SUBSET, DISJ_IMP_THM, FORALL_AND_THM] >>
  rpt strip_tac >> rewrite_tac[comp_ignore_bind_def] >>
  once_rewrite_tac[INSERT_SING_UNION] >>
  irule (SIMP_RULE bool_ss [] runtime_region_partition_bind) >> simp[DISJOINT_ALT] >>
  irule (SIMP_RULE bool_ss [] runtime_region_selector_case) >> simp[] >> rpt strip_tac >>
  irule runtime_entry_bind >> simp[runtime_entry_scaffold_rules] >> rpt strip_tac >>
  qmatch_goalsub_abbrev_tac `peak_target_region_step w a {} kwargs_start kwargs_end` >>
  mp_tac (Q.INST [`p` |-> `{}:string set`, `s` |-> `kwargs_start`,
    `t` |-> `kwargs_end`] runtime_entry_plain) >>
  simp[Abbr `kwargs_start`, Abbr `kwargs_end`, peak_runtime_entry_scaffold_no_setfmp,
       runtime_region_entry_kwargs]
QED

Theorem runtime_grouped_defaults_prefix:
  compile_state_ok s /\ common.ec_common_label IN a /\
  labels = MAP (\(_,k,_,_). k) entries /\
  ALL_DISTINCT labels /\ set labels SUBSET a /\
  (!k. MEM k labels ==> label_external s k) /\
  (!e ct st. MEM e (MAP (\(_,_,d). d) specs) /\ compile_state_ok st ==>
    peak_target_region_step w {} {} st
      (SND (compile_expr common.ec_env ct e st))) /\
  compile_create_kwarg_allocas common.ec_env specs s = (vars,cut) /\
  compile_group_entries mid entries common vars off cut = ((),done) ==>
  peak_target_region_step w a (set labels) s done /\
  EVERY (\i. i.inst_opcode <> SETFMP) (added_insts s done) /\
  s.cs_next_var <= done.cs_next_var /\
  (!k. label_external s k /\ ~MEM k labels ==> label_external done k)
Proof
  strip_tac >>
  `peak_target_region_step w a {} s cut` by
    (`peak_target_region_step w a {} s
        (SND (compile_create_kwarg_allocas common.ec_env specs s))` by
       (irule runtime_region_create_kwargs >> simp[]) >>
     qpat_x_assum `peak_target_region_step _ _ {} _ (SND _)` mp_tac >>
     asm_rewrite_tac[pairTheory.SND]) >>
  `compile_state_ok cut /\ (!k. label_external s k ==> label_external cut k)` by
    (conj_tac >- fs[peak_target_region_step_def, peak_target_emit_step_def] >>
     metis_tac[SIMP_RULE bool_ss [NOT_IN_EMPTY]
       (Q.INST [`binds` |-> `{}:string set`] runtime_plain_region_label_external)]) >>
  `MAP (\(_,_,_,e). e) vars = MAP (\(_,_,d). d) specs` by
    (`MAP (\(_,_,_,e). e) (FST (compile_create_kwarg_allocas common.ec_env specs s)) =
        MAP (\(_,_,d). d) specs` by
       simp[runtimePeakMemoryModuleTheory.dalloca_windows_kwarg_alloca_defaults] >>
     qpat_x_assum `MAP _ (FST _) = _` mp_tac >> asm_rewrite_tac[pairTheory.FST]) >>
  `peak_target_region_step w a (set labels) cut done` by
    (mp_tac (Q.SPECL [`entries`,`a`,`cut`]
       (Q.INST [`method` |-> `mid`,`track` |-> `F`] runtime_region_group_entries)) >>
     simp[GSYM markerTheory.Abbrev_def] >> metis_tac[]) >>
  `cs_extends s cut /\ cs_extends cut done` by
    fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  `ci_mono s cut /\ ci_mono cut done` by
    metis_tac[groupedKeywordAllocasTheory.compile_create_kwarg_allocas_mono,
      groupedEntryCountersTheory.compile_group_entries_ci_mono, pairTheory.SND] >>
  rpt conj_tac
  >- (irule peak_target_region_step_compose >> qexists_tac `cut` >> simp[] >>
      irule runtime_step_mono >> qexistsl_tac [`a`,`{}:string set`] >> simp[])
  >- (drule_all_then SUBST1_TAC compilerInstructionSuffixTheory.added_insts_append >>
      simp[EVERY_APPEND] >> conj_tac
      >- (qpat_assum `compile_create_kwarg_allocas _ _ _ = _` (fn th =>
           once_rewrite_tac [GSYM (REWRITE_CONV [th,pairTheory.SND]
             (pairSyntax.mk_snd (lhs (concl th))))]) >>
          simp[peak_runtime_entry_scaffold_no_setfmp]) >>
      mp_tac (Q.INST [`s` |-> `cut`,`t` |-> `a`] peak_group_entries_no_setfmp) >>
      simp[] >> metis_tac[])
  >- (fs[ci_mono_def] >> decide_tac) >>
  rpt strip_tac >> `label_external cut k` by metis_tac[] >>
  fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  qpat_assum `cs_extends cut done`
    (mp_tac o AP_TERM ``MEM (k:string)`` o MATCH_MP block_labels_cs_extends) >>
  drule emitHelperPropsTheory.compiler_labels_future_antimono >>
  fs[label_external_def, bound_labels_def, all_blocks_def, MAP_APPEND,
     MAP_REVERSE, EVERY_MEM, SUBSET_DEF] >> metis_tac[]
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
        (!t. compile_state_ok t ==> ^runtime_entry_region track w {} {} t
          (SND (compile_external_function_body ce args nr key tr vw fss rt t)))
    | ExternalDefaults common entries specs off =>
        FST row = MAP (\(_,k,_,_). k) entries /\ common.ec_common_label IN a /\
        (!e ct t. MEM e (MAP (\(_,_,d). d) specs) /\ compile_state_ok t ==>
          peak_target_region_step w {} {} t (SND (compile_expr common.ec_env ct e t)))) groups rows /\
    ALL_DISTINCT (FLAT (MAP FST rows)) /\ set (FLAT (MAP FST rows)) SUBSET a /\
    (!k. MEM k (FLAT (MAP FST rows)) ==> label_external s k) ==>
    ^runtime_entry_region track w a (set (FLAT (MAP FST rows))) s
      (SND (compile_external_groups method groups s))
Proof
  simp_tac bool_ss [] >> Induct >- (Cases >> simp[compile_external_groups_def, runtime_entry_scaffold_rules]) >>
  gen_tac >> Cases >> simp[] >>
  Cases_on `h` >> rename1 `LIST_REL _ groups rows` >>
  simp[LIST_TO_SET_APPEND, ALL_DISTINCT_APPEND, UNION_SUBSET] >>
  rpt gen_tac >> strip_tac
  >- (rename1 `ExternalSingle sel pkg` >> PairCases_on `sel` >> PairCases_on `pkg` >>
      gvs[compile_external_groups_def, INSERT_SUBSET, DISJ_IMP_THM, FORALL_AND_THM] >>
      rewrite_tac[comp_ignore_bind_def] >> once_rewrite_tac[INSERT_SING_UNION] >>
      irule (SIMP_RULE bool_ss [] runtime_region_partition_bind) >> simp[DISJOINT_ALT] >>
      irule (SIMP_RULE bool_ss [] runtime_region_selector_case) >> simp[compile_external_fn_body_def] >>
      rpt strip_tac >> irule runtime_entry_ignore >> simp[runtime_entry_scaffold_rules] >>
      rpt strip_tac >> runtime_entry_unreserve) >>
  simp[compile_external_groups_def] >>
  irule runtime_entry_bind >> fs[MEM_APPEND] >>
  conj_tac >- (rpt strip_tac >> first_x_assum irule >> fs[]) >> reverse conj_tac >- (mp_tac (Q.INST [`p` |-> `{}:string set`,
     `t` |-> `SND (compile_create_kwarg_allocas e.ec_env (l0:(string # type # expr) list) s)`] runtime_entry_plain) >>
     simp[runtime_region_create_kwargs, peak_runtime_entry_scaffold_no_setfmp]) >>
  strip_tac >> rewrite_tac[comp_ignore_bind_def] >>
  irule (SIMP_RULE bool_ss [] runtime_region_partition_bind) >>
  simp[MEM_APPEND, DISJOINT_ALT, runtime_snd_bind_return] >>
  irule (SIMP_RULE bool_ss [] runtime_region_group_entries) >>
  simp[runtimePeakMemoryModuleTheory.dalloca_windows_kwarg_alloca_defaults] >>
  metis_tac[]
QED

Theorem runtime_region_group_jobs_result:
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

Theorem runtime_region_dispatch_jobs_result:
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
    ^runtime_entry_region track w a' p t (SND (compile_external_groups method groups t))) ==>
  ^runtime_entry_region track w a p s (SND (compile_group_dispatch_linear groups fb s))
Proof
  simp_tac bool_ss [] >> strip_tac >> simp_tac bool_ss [compile_group_dispatch_linear_def] >>
  irule (SIMP_RULE (srw_ss()) []
    (Q.INST [`p` |-> `{}:string set`] runtime_region_partition_bind)) >>
  asm_simp_tac bool_ss [] >>
  reverse conj_tac
  >- (`peak_target_region_step w a {} s (SND (compile_linear_dispatch_prefix fb s))` by
        simp[runtime_linear_dispatch_prefix_region] >>
      mp_tac (Q.INST [`p` |-> `{}:string set`,
        `t` |-> `SND (compile_linear_dispatch_prefix fb s)`] runtime_entry_plain) >>
      simp[peak_runtime_entry_scaffold_no_setfmp]) >>
  rpt strip_tac >>
  irule (SIMP_RULE (srw_ss()) []
    (Q.INST [`q` |-> `{}:string set`] runtime_region_partition_bind)) >>
  simp[runtime_snd_bind_return, comp_ignore_bind_def] >>
  rpt strip_tac >> Cases_on `track` >> simp[runtime_step_emit, peak_extend_window_targets_mk_inst] >>
  let
    val emit = DISCH_ALL (CONJUNCT2 (CONJUNCT2 (UNDISCH runtime_region_emit_runs)))
  in
    qmatch_goalsub_abbrev_tac `emit_inst JMP [Label fb] [] dispatch_end` >>
    mp_tac (Q.INST [`s` |-> `dispatch_end`, `opc` |-> `JMP`,
      `ops` |-> `[Label fb]`, `outs` |-> `[]`] emit) >>
    fs[Abbr `dispatch_end`, peak_extend_window_targets_mk_inst]
  end
QED

Theorem runtime_grouped_closing_jump_shape:
  shape_state s /\ emit_inst JMP [Label k] [] s = (u,t) ==>
  shape_state t /\ t.cs_next_var = s.cs_next_var /\
  (!l. label_external s l ==> label_external t l) /\
  EVERY (shape_inst_names VP) (added_insts s t)
Proof
  strip_tac >>
  drule compilerInstructionSuffixTheory.added_insts_emit_inst >> strip_tac >>
  `t.cs_next_var = s.cs_next_var /\ t.cs_next_label = s.cs_next_label /\
    t.cs_blocks = s.cs_blocks /\ t.cs_current_bb = s.cs_current_bb /\
    all_blocks t = REVERSE s.cs_blocks ++
      [<|bb_label := s.cs_current_bb; bb_instructions :=
           s.cs_current_insts ++ [mk_inst s.cs_next_id JMP [Label k] []]|>]` by
    gvs[loweringShapeRulesTheory.emit_inst_eq, all_blocks_def] >>
  `state_insts t = state_insts s ++ [mk_inst s.cs_next_id JMP [Label k] []]` by
    fs[state_insts_def, all_blocks_def] >>
  `def_order_ok (state_insts t)` by
    (asm_rewrite_tac[] >> irule loweringShapeRulesTheory.def_order_ok_snoc >>
     simp[mk_inst_def] >> fs[shape_state_def, shape_base_state_def]) >>
  `shape_state t` by
   (fs[shape_state_def] >> REWRITE_TAC [shape_base_state_def] >>
    asm_rewrite_tac[] >>
  conj_tac
  >- (match_mp_tac (Q.SPECL [`s`,`t`] loweringShapeRulesTheory.opaque_insts_ok_snoc) >>
      fs[shape_base_state_def, mk_inst_def] >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (mp_tac (Q.SPECL [`REVERSE s.cs_blocks`,
         `<|bb_label := s.cs_current_bb; bb_instructions := s.cs_current_insts|>`,
         `mk_inst s.cs_next_id JMP [Label k] []`] loweringShapeRulesTheory.rets_scoped_append_inst) >>
      fs[shape_base_state_def, all_blocks_def, mk_inst_def]) >>
  fs[shape_base_state_def, loweringShapeRulesTheory.opaque_out_snoc, mk_inst_def, not_fresh_at_def] >>
    rpt strip_tac >> gvs[] >> metis_tac[]) >>
  simp[label_external_def, bound_labels_def, shape_inst_names_def, mk_inst_def]
QED

Theorem runtime_grouped_closing_jump:
  compile_state_ok s /\ shape_state s /\ k IN a /\ emit_inst JMP [Label k] [] s = (u,t) ==>
  peak_target_region_step w a {} s t /\ shape_state t /\ t.cs_next_var = s.cs_next_var /\
  (!l. label_external s l ==> label_external t l) /\
  EVERY (shape_inst_names VP) (added_insts s t)
Proof
  strip_tac >> conj_tac >-
    (mp_tac (Q.INST [`opc` |-> `JMP`, `ops` |-> `[Label k]`, `outs` |-> `[]`]
      (Q.INST [`st` |-> `s`, `allowed` |-> `a`, `binds` |-> `{}:string set`,
        `window` |-> `w`] runtime_step_emit)) >> simp[peak_extend_window_targets_mk_inst]) >>
  metis_tac[runtime_grouped_closing_jump_shape]
QED

Theorem runtime_scoped_open_block:
  compile_state_ok s /\ k IN a /\ label_external s k /\
  new_block k s = (u,t) /\ peak_region_with_scoped_extend_runs mods w {} {} t fin ==>
  peak_region_with_scoped_extend_runs mods w a {k} s fin
Proof
  strip_tac >>
  `peak_target_region_step w a {k} s t` by metis_tac[runtime_step_block, IN_SING] >>
  `peak_target_region_step w a {k} t fin` by
    (irule runtime_step_mono >> qexistsl_tac [`{}`,`{}`] >> simp[]) >>
  `peak_target_region_step w a {k} s fin` by metis_tac[peak_target_region_step_compose] >>
  `compile_state_ok t /\ peak_target_emit_step a s t` by fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  `added_insts s t = [] /\ t.cs_next_var = s.cs_next_var` by
    metis_tac[compilerInstructionSuffixTheory.added_insts_new_block, pairTheory.SND,
      placeMemoryCodeLayoutTheory.new_block_next_var] >>
  mp_tac (Q.SPECL [`a`,`{k}`,`s`,`t`,`fin`,`{}`,`{}`]
    (Q.GENL [`t`,`p`,`a`,`b`,`c`,`more`,`binds`] peak_target_scoped_runs_after_plain_prefix)) >>
  simp[]
QED

Theorem runtime_region_compile_jobs[local]:
  !jobs ls a s.
    compile_state_ok s /\ ALL_DISTINCT ls /\ set ls SUBSET a /\
    (!k. MEM k ls ==> label_external s k) /\
    LIST_REL (\job l. case job of
      ExternalLegacyJob (k,ce,args,cds,pay,nr,key,trans,view,fbody,rt) =>
        k = l /\ (!t. compile_state_ok t ==> ^runtime_entry_region track w {} {} t
          (SND (compile_external_function_body ce args nr key trans view fbody rt t)))
    | ExternalCommonJob c vars =>
        c.ec_common_label = l /\ (!t. compile_state_ok t ==>
          ^runtime_entry_region track w {} {} t (SND (compile_common_function_body
            c.ec_env c.ec_pos_args vars c.ec_nonreentrant c.ec_nkey
            c.ec_transient c.ec_view c.ec_body c.ec_return t)))) jobs ls ==>
    ^runtime_entry_region track w a (set ls) s (SND (compile_external_jobs jobs s))
Proof
  simp_tac bool_ss [] >> Induct >- (Cases >> simp[compile_external_jobs_def, runtime_entry_scaffold_rules]) >>
  gen_tac >> Cases >> simp[] >> Cases_on `h`
  >- (rename1 `ExternalLegacyJob pkg` >> PairCases_on `pkg` >>
      simp[compile_external_jobs_def, INSERT_SUBSET, DISJ_IMP_THM, FORALL_AND_THM] >>
      rpt strip_tac >> once_rewrite_tac[comp_ignore_bind_def] >>
      once_rewrite_tac[INSERT_SING_UNION] >>
      irule (SIMP_RULE bool_ss [] runtime_region_partition_bind) >> simp[DISJOINT_ALT] >>
      match_mp_tac (SIMP_RULE (srw_ss()) []
        (Q.SPEC `[(k,ce,args,cds,pay,nr,key,trans,view,fbody,rt)]`
          runtime_region_external_entries)) >> simp[]) >>
  simp[compile_external_jobs_def, INSERT_SUBSET, DISJ_IMP_THM, FORALL_AND_THM] >>
  rpt strip_tac >> irule (SIMP_RULE bool_ss [] runtime_entry_open_block) >>
  simp[INSERT_SUBSET, DISJ_IMP_THM, FORALL_AND_THM, DELETE_INSERT, DELETE_NON_ELEMENT_RWT] >>
  rpt strip_tac >> irule runtime_entry_ignore >> simp[] >>
  conj_tac >- (rpt strip_tac >> first_x_assum irule >> simp[] >> CCONTR_TAC >> gvs[]) >> runtime_entry_unreserve
QED

Theorem runtime_region_grouped_prefix[local]:
  compile_state_ok s /\ DISJOINT p q /\ q SUBSET a /\
  (!k. k IN p UNION q ==> label_external s k) /\
  (!b k t. a SUBSET b /\ k IN b /\ compile_state_ok t /\
    (!l. l IN p ==> label_external t l) ==>
    ^runtime_entry_region track w b p t (SND (compile_group_dispatch_linear groups k t))) /\
  (!b k t u. a SUBSET b /\ compile_state_ok u /\
    (!l. l IN q ==> label_external u l) ==>
    ^runtime_entry_region track w b q u
      (SND (compile_external_jobs (FST (compile_group_dispatch_linear groups k t)) u))) /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,trans,view,fbody,rt) =>
    !t. compile_state_ok t ==> ^runtime_entry_region track w {} {} t
      (SND (compile_fallback_body ce pay nr key trans view fbody rt t))) ==>
  ^runtime_entry_region track w a (p UNION q) s
    (SND (comp_bind (fresh_label "fallback") (\k.
       comp_bind (compile_group_dispatch_linear groups k) (\jobs.
         comp_ignore_bind (compile_external_jobs jobs)
           (comp_ignore_bind (new_block k)
             (case fb of NONE => compile_empty_revert
              | SOME (ce,pay,nr,key,trans,view,fbody,rt) =>
                   compile_fallback_body ce pay nr key trans view fbody rt)))) s))
Proof
  simp_tac bool_ss [] >> strip_tac >> irule (SIMP_RULE bool_ss [] runtime_entry_fresh_bind) >> simp[] >>
  rpt strip_tac >>
  `k INSERT (p UNION q) = p UNION (k INSERT q)` by (simp[EXTENSION] >> tautLib.TAUT_TAC) >>
  pop_assum SUBST1_TAC >>
  mp_tac (Q.ISPECL [`compile_group_dispatch_linear groups k`,
    `\jobs. comp_ignore_bind (compile_external_jobs jobs)
      (comp_ignore_bind (new_block k) (case fb of NONE => compile_empty_revert
       | SOME (ce,pay,nr,key,trans,view,fbody,rt) =>
         compile_fallback_body ce pay nr key trans view fbody rt))`,
     `t:compile_state`, `(k:string) INSERT q`, `(k:string) INSERT a`]
    (Q.GENL [`m`, `f`, `s`, `q`, `a`] runtime_region_partition_bind)) >>
  simp[DISJOINT_ALT, SUBSET_DEF, DISJ_IMP_THM, FORALL_AND_THM] >>
  disch_then irule >> rpt strip_tac
  >- (mp_tac (Q.ISPECL [`compile_external_jobs (FST (compile_group_dispatch_linear groups k t))`,
        `SND (compile_group_dispatch_linear groups k t)`, `q:string set`, `(k:string) INSERT a`]
        (Q.GENL [`m`, `s`, `p`, `a`] runtime_region_fallback_after)) >> simp[] >>
      qpat_x_assum `!b k t u. _ ==> _` (qspecl_then [`k INSERT a`, `k`, `t`,
        `SND (compile_group_dispatch_linear groups k t)`] mp_tac) >>
      simp[SUBSET_DEF] >>
      Cases_on `track` >> Cases_on `fb` >> gvs[DISJ_IMP_THM, FORALL_AND_THM]) >>
  qpat_x_assum `!b k t. _ ==> _` (qspecl_then [`k INSERT a`, `k`, `t`] mp_tac) >>
  fs[SUBSET_DEF, DISJ_IMP_THM, FORALL_AND_THM]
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
      ((!chunk k. w chunk k) \/
       ((is_inf_bytestring_type (case rt of
              SOME t => t | NONE => BaseT BoolT) /\
         ~ce.ce_raw_return /\
         (case ce.ce_return_pc of
            SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
        return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) fbody /\
        (!chunk k. inf_return_dalloca_chunk chunk k ==> w chunk k))) /\
      (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
        ((!chunk k. w chunk k) \/
         ((is_inf_bytestring_type ty /\
           ~env.ce_raw_return /\
           (case env.ce_return_pc of
              SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
          return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) fbody /\
          (!chunk k. inf_return_dalloca_chunk chunk k ==> w chunk k))) ==>
        ^runtime_entry_region track w {} {} st (SND (compile_stmts env NoLoop ty fbody st)))
  | ExternalDefaults common entries specs offset =>
      common.ec_env.ce_ctor_exit_label = NONE /\
      ((!chunk k. w chunk k) \/
       ((is_inf_bytestring_type (case common.ec_return of
              SOME t => t | NONE => BaseT BoolT) /\
         ~common.ec_env.ce_raw_return /\
         (case common.ec_env.ce_return_pc of
            SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
        return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type common.ec_env e)) common.ec_body /\
        (!chunk k. inf_return_dalloca_chunk chunk k ==> w chunk k))) /\
      (!env ty st. env.ce_func_defaults = common.ec_env.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
        ((!chunk k. w chunk k) \/
         ((is_inf_bytestring_type ty /\
           ~env.ce_raw_return /\
           (case env.ce_return_pc of
              SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
          return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) common.ec_body /\
          (!chunk k. inf_return_dalloca_chunk chunk k ==> w chunk k))) ==>
        ^runtime_entry_region track w {} {} st (SND (compile_stmts env NoLoop ty common.ec_body st))) /\
      (!e ct st. MEM e (MAP (\(_,_,d). d) specs) /\ compile_state_ok st ==>
        peak_target_region_step w {} {} st (SND (compile_expr common.ec_env ct e st)))) groups /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,trans,view,fbody,rt) =>
    !t. compile_state_ok t ==> ^runtime_entry_region track w {} {} t
      (SND (compile_fallback_body ce pay nr key trans view fbody rt t))) ==>
  ?mid r. ^runtime_entry_region track w a (set (FLAT (MAP FST rows) ++ FLAT (MAP SND rows)))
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
  simp[Abbr `mid`, LIST_TO_SET_APPEND] >> irule (SIMP_RULE bool_ss [] runtime_region_grouped_prefix) >>
  fs[ALL_DISTINCT_APPEND, UNION_SUBSET, DISJOINT_ALT, DISJ_IMP_THM, FORALL_AND_THM] >>
  `EVERY (\row. set (SND row) SUBSET a) rows` by
    (qpat_x_assum `set (FLAT (MAP SND rows)) SUBSET a` mp_tac >>
     simp[SUBSET_DEF, EVERY_MEM, MEM_MAP, MEM_FLAT] >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >> irule (SIMP_RULE bool_ss [] runtime_region_compile_jobs) >> simp[] >>
      conj_tac >- metis_tac[SUBSET_TRANS] >>
      irule runtime_region_dispatch_jobs_result >>
      drule (REWRITE_RULE [GSYM AND_IMP_INTRO] runtime_list_rel_every) >>
      disch_then drule >> disch_then drule >> disch_then irule >>
      qx_gen_tac `g` >> namedCases_on `g` ["sel pkg", "common entries specs off"] >> simp[]
      >- (PairCases_on `sel` >> simp[]) >>
      rpt strip_tac >> irule (SIMP_RULE (srw_ss()) [] runtime_region_common_body) >>
      asm_simp_tac bool_ss [DISJ_IMP_THM] >> metis_tac[]) >>
  rpt strip_tac >> irule (SIMP_RULE bool_ss [] runtime_region_group_dispatch) >> simp[] >>
  rpt strip_tac >> irule (SIMP_RULE bool_ss [] runtime_region_external_groups) >> simp[] >>
  conj_tac >- metis_tac[SUBSET_TRANS] >>
  drule (REWRITE_RULE [GSYM AND_IMP_INTRO] runtime_list_rel_every) >>
  disch_then drule >> disch_then drule >> disch_then irule >>
  qx_gen_tac `g` >> namedCases_on `g` ["sel pkg", "common entries specs off"] >> simp[]
  >- (PairCases_on `sel` >> PairCases_on `pkg` >> simp[] >>
      rpt strip_tac >> Cases_on `track` >> fs[] >>
      FIRST [irule (SIMP_RULE (srw_ss()) [] runtime_region_external_body_with_runs),
             irule runtime_region_external_body] >>
      asm_simp_tac bool_ss [DISJ_IMP_THM] >> metis_tac[]) >>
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

Theorem runtime_region_step_slice_windows_with_restore:
  compile_state_ok a /\ a.cs_current_insts = [] /\
  peak_target_region_step window allowed binds a b /\
  (!bk r. peak_new_position a b bk r /\
    (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
    ?b0 i mids. peak_restore_region a b b0 i mids bk r /\
      peak_new_position a b b0 i /\
      witness (EL i b0.bb_instructions)
        (extendRestoreGeometry$inl_restore_interior b0 i mids bk r) (EL r bk.bb_instructions)) /\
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
        (extendRestoreGeometry$inl_restore_interior b0 i mids bk r) (EL r bk.bb_instructions)
Proof
  strip_tac >> fs[peak_target_region_step_def] >>
  `compile_state_ok b` by fs[peak_target_emit_step_def] >>
  `!bk r. MEM bk seg /\ r < LENGTH bk.bb_instructions /\
      (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
      ?b0 i mids. extend_restore_ok seg b0 i mids bk r /\
        witness (EL i b0.bb_instructions)
        (extendRestoreGeometry$inl_restore_interior b0 i mids bk r) (EL r bk.bb_instructions)` by
    (qx_genl_tac [`bk`, `r`] >> strip_tac >>
     `peak_new_position a b bk r` by
       (mp_tac (Q.INST [`bb` |-> `bk`, `j` |-> `r`]
          runtime_region_slice_position) >> simp[]) >>
     qpat_x_assum `!x i. peak_new_position a b x i /\
                      (EL i x.bb_instructions).inst_opcode = SETFMP ==>
                      ?y j mids. _ /\ _ /\ witness _ _ _`
       (qspecl_then [`bk`, `r`] mp_tac) >> simp[] >> strip_tac >>
     `MEM b0 seg` by
       (qpat_assum `all_blocks b = _` (fn th => fs[peak_new_position_def, th]) >>
        metis_tac[all_blocks_def, MEM_APPEND, MEM_REVERSE]) >>
     metis_tac[runtime_region_slice_restore]) >>
  gen_tac >> strip_tac >> asm_simp_tac bool_ss [function_dalloca_windows_def] >>
  rpt conj_tac
  >- (qx_genl_tac [`bb`, `j`] >> strip_tac >>
      `peak_new_position a b bb j` by
        (mp_tac (Q.INST [`bb` |-> `bb`, `j` |-> `j`]
           runtime_region_slice_position) >> simp[]) >>
      qpat_x_assum `!x i. peak_new_position a b x i /\
                     (EL i x.bb_instructions).inst_opcode = DALLOCA ==> _`
        (qspecl_then [`bb`, `j`] mp_tac) >>
      simp[dalloca_region_at_def, peak_local_window_def] >>
      metis_tac[runtime_region_slice_restore])
  >- (rpt strip_tac >>
      qpat_x_assum `!bk r. MEM bk seg /\ _ ==> _` drule_all >> metis_tac[])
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
  mp_tac (Q.INST [`witness` |-> `\_ _ _. T`]
    runtime_region_step_slice_windows_with_restore) >>
  simp[peak_target_region_step_def] >> metis_tac[]
QED

Theorem runtime_region_slice_has_code[local]:
  cs_extends a b /\ all_blocks b = REVERSE a.cs_blocks ++ seg /\
  fn.fn_blocks = seg /\ ALL_DISTINCT (fn_labels fn) ==>
  fn_has_code a b fn
Proof
  strip_tac >>
  `?n. b.cs_blocks = n ++ a.cs_blocks` by fs[cs_extends_def] >>
  `seg = REVERSE n ++
    [<|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>]` by
    fs[all_blocks_def, REVERSE_APPEND, APPEND_ASSOC] >>
  `emitted_blocks a b = n` by simp[emitted_blocks_append] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (REVERSE n) ++ [b.cs_current_bb])` by
    (qpat_x_assum `ALL_DISTINCT (fn_labels fn)` mp_tac >>
     asm_simp_tac (srw_ss()) [fn_labels_def, MAP_APPEND]) >>
  simp[fn_has_code_def] >> conj_tac
  >- (rpt strip_tac >> irule venomExecProofsTheory.MEM_lookup_block >> simp[MAP_APPEND]) >>
  qexists_tac `<|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>` >>
  simp[] >> irule venomExecProofsTheory.MEM_lookup_block >> simp[MAP_APPEND]
QED

Theorem runtime_region_step_slice_extend_runs:
  compile_state_ok a /\ a.cs_current_insts = [] /\
  peak_region_with_extend_runs window allowed binds a b /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future a.cs_next_label)
          (extend_window_targets i)) (state_insts a) /\
  (!lbl. lbl IN allowed ==> lbl NOTIN compiler_labels_future a.cs_next_label) /\
  all_blocks b = REVERSE a.cs_blocks ++ seg /\ seg <> [] /\
  (HD seg).bb_label = a.cs_current_bb /\
  fn.fn_blocks = seg /\ ALL_DISTINCT (fn_labels fn) ==>
  function_dalloca_windows window fn /\
  !bk r. MEM bk fn.fn_blocks /\ r < LENGTH bk.bb_instructions /\
    (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
    ?b0 i mids ce dst loc elem cap sty vv st st'.
      extend_restore_ok fn.fn_blocks b0 i mids bk r /\
      compile_state_ok st /\
      compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
      fn_has_code st st' fn /\
      MEM (EL i b0.bb_instructions) (added_insts st st') /\
      MEM (EL r bk.bb_instructions) (added_insts st st') /\
      !inst. MEM inst (added_insts st st') ==> MEM inst (fn_insts fn)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `cs_extends a b` by fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  `fn_has_code a b fn` by metis_tac[runtime_region_slice_has_code] >>
  qpat_x_assum `(_ /\ _) ==> !bk r. _` mp_tac >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`witness` |-> `\ai (inside:instruction list) ri.
    ?ce dst loc elem cap sty vv st st'.
      cs_extends a st /\ cs_extends st st' /\ cs_extends st' b /\ compile_state_ok st /\
      compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
      MEM ai (added_insts st st') /\ MEM ri (added_insts st st')`]
    runtime_region_step_slice_windows_with_restore) >>
  simp[] >> disch_then (qspec_then `fn` mp_tac) >> simp[] >> strip_tac >>
  qx_genl_tac [`bk`, `r`] >> strip_tac >>
  qpat_x_assum `!bk r. MEM bk seg /\ _ ==> _` drule_all >> strip_tac >>
  rename1 `extend_restore_ok seg b0 i mids bk r` >>
  rename1 `compile_extend_array ce dst loc elem cap sty vv st = ((),st')` >>
  `fn_has_code st st' fn` by metis_tac[fn_has_code_mid] >>
  qexistsl_tac [`b0`, `i`, `mids`, `ce`, `dst`, `loc`, `elem`, `cap`,
    `sty`, `vv`, `st`, `st'`] >>
  simp[] >> metis_tac[compilerInstructionSuffixTheory.added_insts_function_member]
QED

Theorem runtime_future_label_prefix:
  k IN compiler_labels_future n ==> isPREFIX "@" k
Proof
  simp[compiler_labels_future_def] >> strip_tac >> gvs[fresh_label_output_def]
QED

(* Opening a delimiter seals the entire previous stream.  Certify the
   new segment at its own cut, before opening the next delimiter. *)
Theorem runtime_internal_region_segment_with_restore[local]:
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
        (extendRestoreGeometry$inl_restore_interior b0 i mids bk r) (EL r bk.bb_instructions)) ==>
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
        (extendRestoreGeometry$inl_restore_interior b0 i mids bk r) (EL r bk.bb_instructions)
Proof
  strip_tac >>
  drule_all emitHelperPropsTheory.compile_state_ok_new_block >> strip_tac >>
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
  `start.cs_current_bb = lbl /\ start.cs_current_insts = [] /\
   REVERSE start.cs_blocks = all_blocks mid` by gvs[new_block_def, all_blocks_def] >>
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
  mp_tac (Q.INST [`a` |-> `start`, `b` |-> `fin`,
    `allowed` |-> `{}`, `binds` |-> `{}`,
    `seg` |-> `<|bb_label := lbl; bb_instructions := insts|> :: tail`]
    runtime_region_step_slice_windows_with_restore) >> simp[] >> metis_tac[]
QED

Triviality runtime_internal_region_segments_with_code_ready:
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
        (extendRestoreGeometry$inl_restore_interior b0 i mids bk j) (EL j bk.bb_instructions)) ints ==>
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
        (extendRestoreGeometry$inl_restore_interior b0 i mids bk r) (EL r bk.bb_instructions) /\
              (ALL_DISTINCT (fn_labels fn) ==> fn_has_code start finish fn) /\
        (!inst. MEM inst (fn_insts fn) ==> MEM inst (state_insts finish))) segs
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
  drule_all emitHelperPropsTheory.compile_state_ok_new_block >> strip_tac >>
  `state_insts start = state_insts mid` by
    gvs[new_block_def, state_insts_def, all_blocks_def, MAP_APPEND] >>
  `body_ok start /\ entry_ok cut` by
    metis_tac[pairTheory.SND] >>
  `peak_target_region_step window {} {} start cut` by metis_tac[pairTheory.SND] >>
  mp_tac (Q.INST [`mid` |-> `mid`, `lbl` |-> `pkg0`, `old` |-> `old`,
    `start` |-> `start`, `fin` |-> `cut`,
    `witness` |-> `slice_witness (start:compile_state) (cut:compile_state)`]
    runtime_internal_region_segment_with_restore) >>
  simp[] >> strip_tac >>
  qpat_x_assum `!s t. compile_internal_fn_bodies ints s = ((),t) /\ _ ==> _`
    (qspecl_then [`cut`, `fin`] mp_tac) >>
  simp[] >>
  (impl_tac >- (fs[EVERY_MEM, MEM_MAP] >> metis_tac[])) >> strip_tac >>
  `cs_extends start cut` by fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  `REVERSE start.cs_blocks = all_blocks mid` by gvs[new_block_def, all_blocks_def] >>
  `!func. func.fn_blocks = seg /\ ALL_DISTINCT (fn_labels func) ==>
    fn_has_code start cut func` by metis_tac[runtime_region_slice_has_code] >>
  `!func inst. func.fn_blocks = seg /\ MEM inst (fn_insts func) ==>
    MEM inst (state_insts cut)` by
    (rpt strip_tac >> gvs[fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
      state_insts_def, MAP_APPEND, FLAT_APPEND]) >>
  qexists_tac `seg::segs` >> fs[APPEND_ASSOC] >>
  rpt strip_tac >> first_x_assum drule >> metis_tac[]
QED

Theorem runtime_internal_region_segments_with_code =
  SIMP_RULE bool_ss [] (Q.INST [`entry_ok` |-> `K T`, `body_ok` |-> `K T`]
    runtime_internal_region_segments_with_code_ready)

Theorem runtime_internal_region_segments_with_restore:
  !ints mid r fin.
    compile_internal_fn_bodies ints mid = (r,fin) /\
    compile_state_ok mid /\
    EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future mid.cs_next_label)
            (extend_window_targets i)) (state_insts mid) /\
    ALL_DISTINCT (MAP FST (internal_fn_descriptors ints)) /\
    EVERY (\d. label_external mid (FST d)) (internal_fn_descriptors ints) /\
    EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
      (!s. compile_state_ok s ==>
          peak_target_region_step window {} {} s
            (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s))) /\
      !s t r bk j. compile_state_ok s /\
        EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future s.cs_next_label)
          (extend_window_targets i)) (state_insts s) /\
        compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s = (r,t) /\
        peak_new_position s t bk j /\ (EL j bk.bb_instructions).inst_opcode = SETFMP ==>
        ?b0 i mids. peak_restore_region s t b0 i mids bk j /\
          peak_new_position s t b0 i /\
          witness (EL i b0.bb_instructions) (EL j bk.bb_instructions)) ints ==>
    ?segs. all_blocks fin = all_blocks mid ++ FLAT segs /\
           LIST_REL (\d seg. seg <> [] /\ (HD seg).bb_label = FST d /\
                         EVERY (\bb. isPREFIX "@" bb.bb_label) (TL seg))
             (internal_fn_descriptors ints) segs /\
           EVERY (\seg. !fn. fn.fn_blocks = seg ==> function_dalloca_windows window fn /\
          !bk r. MEM bk fn.fn_blocks /\ r < LENGTH bk.bb_instructions /\
            (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
            ?b0 i mids. extend_restore_ok fn.fn_blocks b0 i mids bk r /\
              witness (EL i b0.bb_instructions) (EL r bk.bb_instructions)) segs
Proof
  mp_tac (Q.INST [`slice_witness` |-> `\_ _ ai (inside:instruction list) ri. witness ai ri`] runtime_internal_region_segments_with_code) >>
  simp[] >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  qexists_tac `segs` >> fs[EVERY_MEM] >> metis_tac[]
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
  mp_tac (Q.INST [`witness` |-> `\_ _. T`]
    runtime_internal_region_segments_with_restore) >>
  disch_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!ints mid r fin. _ ==> _` (qspecl_then [`ints`, `mid`, `r`, `fin`] mp_tac) >>
  impl_tac
  >- (simp[] >>
      qpat_x_assum `EVERY _ ints` mp_tac >>
      simp[EVERY_MEM, pairTheory.FORALL_PROD] >>
      strip_tac >> rpt gen_tac >> disch_tac >> first_x_assum drule >>
      disch_then (fn th => simp[th] >> rpt strip_tac >>
        qspec_then `s` mp_tac th) >>
      simp[peak_target_region_step_def, EVERY_MEM] >> metis_tac[]) >>
  strip_tac >> qexists_tac `segs` >> fs[EVERY_MEM] >> metis_tac[]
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
  (isPREFIX "internal " k ==> k <> "__entry" /\ k <> "__deploy" /\ ~isPREFIX "@" k)
Proof
  Cases_on `k` >> simp[] >> Cases_on `t` >> simp[]
QED

Theorem runtime_initial_external:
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

Theorem runtime_order_region_with_code:
  function_dalloca_windows window (func with fn_blocks := blocks) /\
  (!bk r. MEM bk blocks /\ r < LENGTH bk.bb_instructions /\
     (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
     ?b0 i mids start finish. extend_restore_ok blocks b0 i mids bk r /\
       slice_witness start finish (EL i b0.bb_instructions)
        (extendRestoreGeometry$inl_restore_interior b0 i mids bk r) (EL r bk.bb_instructions) /\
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
        (extendRestoreGeometry$inl_restore_interior b0 i mids bk r) (EL r bk.bb_instructions) /\
      (ALL_DISTINCT (fn_labels func) ==> fn_has_code start finish func) /\
      (!inst. MEM inst (fn_insts func) ==> MEM inst (state_insts finish))
Proof
  strip_tac >>
  mp_tac (Q.INST [`witness` |-> `\ai inside ri.
    ?lo hi. slice_witness lo hi ai inside ri /\
      (ALL_DISTINCT (fn_labels (func with fn_blocks := blocks)) ==>
       fn_has_code lo hi (func with fn_blocks := blocks)) /\
      (!inst. MEM inst (fn_insts (func with fn_blocks := blocks)) ==>
        MEM inst (state_insts hi))`]
    function_dalloca_windows_order_abi_encode_blocks_with_restore) >>
  simp[] >> (impl_tac >- metis_tac[]) >> strip_tac >> simp[] >>
  `ALL_DISTINCT (fn_labels func) =
    ALL_DISTINCT (fn_labels (func with fn_blocks := blocks))` by
    (simp[fn_labels_def] >>
     irule ALL_DISTINCT_PERM >> irule PERM_MAP >> simp[order_abi_encode_blocks_perm]) >>
  rpt strip_tac >> first_x_assum drule_all >> strip_tac >>
  qexistsl_tac [`b0`, `i`, `mids`, `lo`, `hi`] >> simp[] >>
  conj_tac
  >- metis_tac[bodyFullShadowInternalCodeTheory.fn_has_code_ordered_blocks, fn_labels_def] >>
  fs[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff, order_abi_encode_blocks_mem]
QED

Triviality runtime_finish_region_package_with_code_ready:
  (lbl = "__entry" \/ lbl = "__deploy") /\
  peak_target_region_step w a p (initial_compile_state lbl) mid /\
  (!bk r. peak_new_position (initial_compile_state lbl) mid bk r /\
    (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
    ?b0 i mids. peak_restore_region (initial_compile_state lbl) mid b0 i mids bk r /\
      peak_new_position (initial_compile_state lbl) mid b0 i /\
      slice_witness (initial_compile_state lbl) mid
        (EL i b0.bb_instructions)
        (extendRestoreGeometry$inl_restore_interior b0 i mids bk r) (EL r bk.bb_instructions)) /\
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
        (extendRestoreGeometry$inl_restore_interior b0 i mids bk j) (EL j bk.bb_instructions)) ints /\
  extract_context_with_internals lbl ints fin = SOME (ctx,data) /\
  ALL_DISTINCT (ctx_fn_names ctx) /\
  EVERY (\fn. ALL_DISTINCT (fn_labels fn)) ctx.ctx_functions ==>
  !fn. MEM fn ctx.ctx_functions ==> function_dalloca_windows w fn /\
    !bk r. MEM bk fn.fn_blocks /\ r < LENGTH bk.bb_instructions /\
      (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
      ?b0 i mids start finish. extend_restore_ok fn.fn_blocks b0 i mids bk r /\
        slice_witness start finish (EL i b0.bb_instructions)
        (extendRestoreGeometry$inl_restore_interior b0 i mids bk r) (EL r bk.bb_instructions) /\
        (ALL_DISTINCT (fn_labels fn) ==> fn_has_code start finish fn) /\
        (!inst. MEM inst (fn_insts fn) ==> MEM inst (state_insts finish))
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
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
  `!k. k IN a ==> k NOTIN compiler_labels_future (initial_compile_state lbl).cs_next_label` by
    metis_tac[runtime_entry_label_namespaces, runtime_future_label_prefix] >>
  `EVERY (\i. EVERY (\k. k NOTIN compiler_labels_future mid.cs_next_label)
      (extend_window_targets i)) (state_insts mid)` by
    (qpat_assum `peak_target_region_step w a p _ mid`
       (strip_assume_tac o REWRITE_RULE [peak_target_region_step_def, peak_target_emit_step_def]) >>
     `state_insts (initial_compile_state lbl) = []` by
       simp[state_insts_def, all_blocks_def, initial_compile_state_def] >>
     drule state_insts_cs_extends >> disch_then SUBST1_TAC >> simp[] >>
     drule emitHelperPropsTheory.compiler_labels_future_antimono >>
     fs[SUBSET_DEF, EVERY_MEM] >> metis_tac[]) >>
  `lbl NOTIN compiler_labels_future 0` by
    (strip_tac >> qpat_x_assum `lbl = _ \/ _` strip_assume_tac >> drule runtime_future_label_prefix >> fs[]) >>
  `EVERY (\d. label_external mid (FST d)) (internal_fn_descriptors ints)` by
    (simp_tac bool_ss [EVERY_MEM] >> rpt strip_tac >>
     `isPREFIX "internal " (FST d)` by fs[EVERY_MEM] >>
     qmatch_goalsub_abbrev_tac `label_external mid k` >>
     `k <> lbl /\ k NOTIN p /\ !n. k NOTIN compiler_labels_future n` by
       metis_tac[runtime_entry_label_namespaces, runtime_future_label_prefix] >>
     qpat_assum `peak_target_region_step _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [peak_target_region_step_def, peak_target_emit_step_def]) >>
     `~MEM k (added_labels (initial_compile_state lbl) mid)` by
       (qpat_assum `EVERY _ (added_labels _ _)` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
        simp[] >> metis_tac[]) >>
     drule block_labels_cs_extends >> disch_then (mp_tac o AP_TERM ``MEM (k:string)``) >>
     fs[label_external_def, bound_labels_def, all_blocks_def,
          initial_compile_state_def, MAP_APPEND, MAP_REVERSE] >> metis_tac[]) >>
  `compile_state_ok mid` by fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  drule_all runtime_internal_region_segments_with_code_ready >> strip_tac >>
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
  gen_tac >> strip_tac >>
  qpat_assum `!fn. MEM fn ctx.ctx_functions ==> _` drule >> strip_tac
  >- (irule runtime_order_region_with_code >>
      qexists_tac `all_blocks mid` >> simp[] >>
      `cs_extends (initial_compile_state lbl) mid` by
        fs[peak_target_region_step_def, peak_target_emit_step_def] >>
      `!func. func.fn_blocks = all_blocks mid /\ ALL_DISTINCT (fn_labels func) ==>
        fn_has_code (initial_compile_state lbl) mid func` by
        (rpt strip_tac >> irule runtime_region_slice_has_code >> simp[initial_compile_state_def]) >>
      drule cs_extends_block_stream >> strip_tac >>
      mp_tac (Q.SPECL [`initial_compile_state lbl`, `mid`, `a`, `p`,
        `all_blocks mid`, `w`] (Q.GENL [`a`, `b`, `allowed`, `binds`, `seg`, `window`]
          (Q.INST [`witness` |-> `slice_witness (initial_compile_state lbl) (mid:compile_state)`]
            runtime_region_step_slice_windows_with_restore))) >>
      fs[initial_compile_state_def, compile_state_ok_def, bound_labels_def,
         DISJOINT_ALT, state_insts_def, all_blocks_def] >>
      (impl_tac >- gvs[]) >>
      disch_then (qspec_then
        `fn with fn_blocks := <|bb_label := lbl; bb_instructions := insts|> :: tail` mp_tac) >>
      simp[] >> strip_tac >> rpt strip_tac >>
      rename1 `(EL j bk.bb_instructions).inst_opcode = SETFMP` >>
      qpat_x_assum `!bb k. _ ==> ?b0 i mids. extend_restore_ok _ b0 i mids bb k /\ _`
        (qspecl_then [`bk`, `j`] mp_tac) >>
      (impl_tac >- simp[]) >> strip_tac >>
      qexistsl_tac [`b0`, `i`, `mids`, `initial_compile_state lbl`, `mid`] >>
      gvs[initial_compile_state_def] >> qx_gen_tac `xins` >> disch_tac >>
      `MEM xins (state_insts mid)` suffices_by
        simp[NoAsms, state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND] >>
      pure_rewrite_tac[state_insts_def, all_blocks_def] >>
      qpat_assum `REVERSE mid.cs_blocks ++ _ = _` SUBST1_TAC >>
      fs[fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]) >>
  irule runtime_order_region_with_code >>
  qexists_tac `seg` >> simp[] >>
  qpat_x_assum `EVERY _ segs` (mp_tac o SIMP_RULE bool_ss [EVERY_MEM]) >>
  disch_then drule >> disch_then (qspec_then `fn with fn_blocks := seg` mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem runtime_finish_region_package_with_code =
  SIMP_RULE bool_ss [] (Q.INST [`entry_ok` |-> `K T`, `body_ok` |-> `K T`]
    runtime_finish_region_package_with_code_ready)

Overload function_dalloca_windows_with_extend_runs =
  ``\w fn. function_dalloca_windows w fn /\
    !bk r. MEM bk fn.fn_blocks /\ r < LENGTH bk.bb_instructions /\
      (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
      ?b0 i mids ce dst loc elem cap sty vv st st'.
        extend_restore_ok fn.fn_blocks b0 i mids bk r /\
        compile_state_ok st /\
        compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
        fn_has_code st st' fn /\
        MEM (EL i b0.bb_instructions) (added_insts st st') /\
        MEM (EL r bk.bb_instructions) (added_insts st st')``

Theorem runtime_finish_region_package_with_scoped_code:
  (lbl = "__entry" \/ lbl = "__deploy") /\
  peak_region_with_scoped_extend_runs mods w a p (initial_compile_state lbl) mid /\
  (!k. k IN a ==> isPREFIX "fn_" k) /\
  (!k. k IN p ==> isPREFIX "fn_" k) /\
  compile_internal_fn_bodies ints mid = (r,fin) /\ shape_state mid /\
  EVERY (internal_fn_shape_mode_ok F) ints /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
    !st. compile_state_ok st /\ shape_state st /\ internal_label_ok st.cs_current_bb ==>
      peak_region_with_scoped_extend_runs mods w {} {} st
        (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt st))) ints /\
  extract_context_with_internals lbl ints fin = SOME (ctx,data) /\
  ALL_DISTINCT (ctx_fn_names ctx) /\
  EVERY (\fn. ALL_DISTINCT (fn_labels fn)) ctx.ctx_functions ==>
  !fn. MEM fn ctx.ctx_functions ==> function_dalloca_windows w fn /\
    !bk j. MEM bk fn.fn_blocks /\ j < LENGTH bk.bb_instructions /\
      (EL j bk.bb_instructions).inst_opcode = SETFMP ==>
      ?b0 i mids start finish. extend_restore_ok fn.fn_blocks b0 i mids bk j /\
        peak_scoped_extend_run mods start finish (EL i b0.bb_instructions)
        (extendRestoreGeometry$inl_restore_interior b0 i mids bk j) (EL j bk.bb_instructions) /\
        (ALL_DISTINCT (fn_labels fn) ==> fn_has_code start finish fn) /\
        (!inst. MEM inst (fn_insts fn) ==> MEM inst (state_insts finish))
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  mp_tac (Q.INST [`entry_ok` |-> `shape_state`,
    `body_ok` |-> `\st. shape_state st /\ internal_label_ok st.cs_current_bb`,
    `slice_witness` |-> `peak_scoped_extend_run mods`]
    runtime_finish_region_package_with_code_ready) >>
  RULE_ASSUM_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  simp_tac bool_ss [] >> impl_tac
  >- (asm_simp_tac bool_ss [] >> conj_tac
      >- (`!k. k IN a ==> k NOTIN compiler_labels_future 0` by
            (rpt strip_tac >> drule runtime_future_label_prefix >>
             qpat_assum `!k. k IN a ==> _` drule >> simp[runtime_entry_label_namespaces]) >>
          qpat_x_assum `EVERY _ (state_insts _) /\ _ ==> _` mp_tac >>
          simp[initial_compile_state_def, state_insts_def, all_blocks_def]) >>
      qpat_x_assum `lbl = "__entry" \/ lbl = "__deploy"` kall_tac >>
      `EVERY (\pkg. isPREFIX "internal " (FST pkg)) ints` by
        (qpat_assum `EVERY _ (internal_fn_descriptors ints)` mp_tac >>
         PURE_REWRITE_TAC [bodyFullShadowInternalCodeTheory.internal_fn_descriptors_map, EVERY_MAP] >>
         simp[EVERY_MEM, pairTheory.FORALL_PROD]) >>
      FULL_SIMP_TAC bool_ss [EVERY_MEM, pairTheory.FORALL_PROD, pairTheory.ELIM_UNCURRY,
         pairTheory.FST, pairTheory.SND, internal_fn_shape_mode_ok_def] >>
      rpt gen_tac >> disch_tac >>
      conj_tac
      >- (gen_tac >> disch_tac >>
          rename1 `MEM (name,_,_,_,_,_,_,_,_,_,_,_) ints` >>
          `isPREFIX "internal " name` by
            qpat_assum `!n a b c d e f g h i j k.
               MEM (n,a,b,c,d,e,f,g,h,i,j,k) ints ==> isPREFIX "internal " n`
              (drule_then ACCEPT_TAC) >>
          conj_tac
          >- (mp_tac (Q.SPECL [`name`,`s`,`FST (new_block name s)`,`SND (new_block name s)`]
                 shape_state_new_block) >> simp[pairTheory.PAIR]) >>
          `(SND (new_block name s)).cs_current_bb = name` by simp[new_block_def] >>
          asm_simp_tac bool_ss [internal_label_ok_def]) >>
      conj_tac
      >- (rpt strip_tac >>
          qpat_assum `!n a b c d e f g h i j k.
              MEM (n,a,b,c,d,e,f,g,h,i,j,k) ints ==> cenv_static_mode_ok F a /\ _`
            (drule_then strip_assume_tac) >>
          drule_all (SRULE [] (Q.INST [`VP` |-> `K T`,`static` |-> `F`]
            compile_internal_function_shape_mode)) >>
          rewrite_tac[shape_mode_step_def] >> disch_then drule >> simp[]) >>
      qpat_assum `!n a b c d e f g h i j k.
          MEM (n,a,b,c,d,e,f,g,h,i,j,k) ints ==> !st. _ ==> _`
        (drule_then assume_tac) >>
      conj_tac
      >- (gen_tac >> disch_tac >>
          first_x_assum (qspec_then `s` mp_tac) >> asm_simp_tac bool_ss []) >>
      rpt gen_tac >> strip_tac >>
      qpat_assum `!st. compile_state_ok st /\ _ ==> _` (qspec_then `s` mp_tac) >>
      asm_simp_tac bool_ss [pairTheory.SND,NOT_IN_EMPTY] >>
      disch_then (drule_then (qspecl_then [`bk`,`j`] mp_tac)) >> asm_simp_tac bool_ss []) >>
  simp[]
QED

Theorem runtime_finish_region_package_with_extend_runs:
  (lbl = "__entry" \/ lbl = "__deploy") /\
  peak_region_with_extend_runs w a p (initial_compile_state lbl) mid /\
  (!k. k IN a ==> isPREFIX "fn_" k) /\
  (!k. k IN p ==> isPREFIX "fn_" k) /\
  compile_internal_fn_bodies ints mid = (r,fin) /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
    !s. compile_state_ok s ==>
        peak_region_with_extend_runs w {} {} s
          (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s))) ints /\
  extract_context_with_internals lbl ints fin = SOME (ctx,data) /\
  ALL_DISTINCT (ctx_fn_names ctx) /\
  EVERY (\fn. ALL_DISTINCT (fn_labels fn)) ctx.ctx_functions ==>
  !fn. MEM fn ctx.ctx_functions ==> function_dalloca_windows_with_extend_runs w fn
Proof
  simp_tac bool_ss [] >> disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  mp_tac (Q.INST [`slice_witness` |-> `\s t ai (inside:instruction list) ri.
    ?ce dst loc elem cap sty vv st st'.
      cs_extends s st /\ cs_extends st st' /\ cs_extends st' t /\ compile_state_ok st /\
      compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
      MEM ai (added_insts st st') /\ MEM ri (added_insts st st')`]
    runtime_finish_region_package_with_code) >>
  simp_tac bool_ss [] >> simp[] >>
  impl_tac
  >- (conj_tac
      >- (`!lbl. lbl IN a ==> lbl NOTIN compiler_labels_future 0` by
            (rpt strip_tac >> drule runtime_future_label_prefix >>
             qpat_assum `!k. k IN a ==> _` drule >> simp[runtime_entry_label_namespaces]) >>
          qpat_x_assum `EVERY _ (state_insts _) /\ _ ==> _` mp_tac >>
          simp[initial_compile_state_def, state_insts_def, all_blocks_def]) >>
      qpat_x_assum `EVERY _ ints` mp_tac >>
      simp[EVERY_MEM, pairTheory.FORALL_PROD] >> rpt strip_tac >>
      first_x_assum drule >> strip_tac >> simp[] >> rpt strip_tac >>
      first_x_assum drule >> fs[] >> strip_tac >>
      qpat_x_assum `_ ==> !bk r. peak_new_position s t _ _ /\ _ ==> _` mp_tac >>
      (impl_tac >- first_assum ACCEPT_TAC) >>
      disch_then drule_all >> simp[]) >>
  disch_tac >> gen_tac >> disch_tac >>
  qpat_x_assum `!fn. MEM fn ctx.ctx_functions ==> _` drule >> strip_tac >>
  simp[] >> rpt strip_tac >> first_x_assum drule_all >> strip_tac >>
  qpat_x_assum `EVERY (\fn. ALL_DISTINCT (fn_labels fn)) _` mp_tac >>
  simp[EVERY_MEM] >> strip_tac >>
  qexistsl_tac [`b0`, `i`, `mids`, `ce`, `dst`, `loc`, `elem`, `cap`,
    `sty`, `vv`, `st`, `st'`] >>
  simp[] >> irule fn_has_code_mid >> simp[] >>
  qexistsl_tac [`finish'`, `start`] >> simp[]
QED

Theorem runtime_finish_region_package_with_restore:
  peak_target_region_step w a p (initial_compile_state "__entry") mid /\
  (!bk r. peak_new_position (initial_compile_state "__entry") mid bk r /\
    (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
    ?b0 i mids. peak_restore_region (initial_compile_state "__entry") mid b0 i mids bk r /\
      peak_new_position (initial_compile_state "__entry") mid b0 i /\
      witness (EL i b0.bb_instructions) (EL r bk.bb_instructions)) /\
  (!k. k IN a ==> isPREFIX "fn_" k) /\
  (!k. k IN p ==> isPREFIX "fn_" k) /\
  compile_internal_fn_bodies ints mid = (r,fin) /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
    EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
    (!s. compile_state_ok s ==>
        peak_target_region_step w {} {} s
          (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s))) /\
    !s t r bk j. compile_state_ok s /\
      EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future s.cs_next_label)
        (extend_window_targets i)) (state_insts s) /\
      compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s = (r,t) /\
      peak_new_position s t bk j /\ (EL j bk.bb_instructions).inst_opcode = SETFMP ==>
      ?b0 i mids. peak_restore_region s t b0 i mids bk j /\
        peak_new_position s t b0 i /\
        witness (EL i b0.bb_instructions) (EL j bk.bb_instructions)) ints /\
  extract_context_with_internals "__entry" ints fin = SOME (ctx,data) /\
  lowering_context_ok ctx ==>
  !fn. MEM fn ctx.ctx_functions ==> function_dalloca_windows w fn /\
    !bk r. MEM bk fn.fn_blocks /\ r < LENGTH bk.bb_instructions /\
      (EL r bk.bb_instructions).inst_opcode = SETFMP ==>
      ?b0 i mids. extend_restore_ok fn.fn_blocks b0 i mids bk r /\
        witness (EL i b0.bb_instructions) (EL r bk.bb_instructions)
Proof
  strip_tac >> mp_tac (Q.INST [`lbl` |-> `"__entry"`, `slice_witness` |-> `\_ _ ai (inside:instruction list) ri. witness ai ri`] runtime_finish_region_package_with_code) >>
  simp_tac bool_ss [] >> (impl_tac >- fs[lowering_context_ok_def, EVERY_MEM]) >>
  strip_tac >> rpt strip_tac >> first_x_assum drule >> metis_tac[]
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
  mp_tac (Q.INST [`witness` |-> `\_ _. T`] runtime_finish_region_package_with_restore) >>
  simp[] >> impl_tac
  >- (conj_tac
      >- (`!k. k IN a ==> k NOTIN compiler_labels_future 0` by
             metis_tac[runtime_entry_label_namespaces, runtime_future_label_prefix] >>
          fs[peak_target_region_step_def, initial_compile_state_def, all_blocks_def,
             state_insts_def]) >>
      qpat_x_assum `EVERY _ ints` mp_tac >>
      simp[EVERY_MEM, pairTheory.FORALL_PROD] >>
      strip_tac >> rpt gen_tac >> disch_tac >> first_x_assum drule >>
      disch_then (fn th => simp[th] >> rpt strip_tac >> qspec_then `s` mp_tac th) >>
      simp[peak_target_region_step_def, EVERY_MEM] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem runtime_external_body_regions:
  (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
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

Theorem runtime_fallback_body_regions:
  (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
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
  rpt strip_tac >> irule runtime_region_fallback_body >> simp[] >> metis_tac[]
QED

Theorem runtime_ordinary_package_cut[local]:
  (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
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
    (drule (runtime_geometry runtime_ordinary_entry_region_cut) >>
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

Theorem runtime_ordinary_package_cut_scoped:
  source_typing_ok source_tops am tx /\
  exts = MAP (set_external_package_target target o package_external_fn source_tops tr keys)
      (FST (classify_functions source_tops)) /\
  sels = build_selectors (type_env source_tops) (FST (classify_functions source_tops)) /\
  fb = set_fallback_package_target target
     (package_fallback_fn source_tops tr keys (FST (SND (SND (classify_functions source_tops))))) /\
  EVERY (\(k,ce,args,cds,pay,nr,key,tr,vw,fbody,rt).
    !t. compile_state_ok t /\ shape_state t ==> peak_region_with_scoped_extend_runs [(NONE,source_tops)] w {} {} t
      (SND (compile_external_function_body ce args nr key tr vw fbody rt t)) /\
      shape_state (SND (compile_external_function_body ce args nr key tr vw fbody rt t))) exts /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,fbody,rt) =>
    !t. compile_state_ok t /\ shape_state t ==> peak_region_with_scoped_extend_runs [(NONE,source_tops)] w {} {} t
      (SND (compile_fallback_body ce pay nr key tr vw fbody rt t)) /\
      shape_state (SND (compile_fallback_body ce pay nr key tr vw fbody rt t))) /\
  compile_generate_runtime sels exts ints fb Linear 0 0 [] info
    (initial_compile_state "__entry") = ((),fin) ==>
  ?mid r. peak_region_with_scoped_extend_runs [(NONE,source_tops)] w (set (MAP FST exts))
              (set (MAP FST exts)) (initial_compile_state "__entry") mid /\
          shape_state mid /\
          compile_internal_fn_bodies ints mid = (r,fin) /\
          (!k. k IN set (MAP FST exts) ==> isPREFIX "fn_" k)
Proof
  strip_tac >>
  `EVERY (\k. isPREFIX "fn_" k) (MAP FST exts) /\
   ALL_DISTINCT (MAP FST exts) /\
   MAP (FST o SND) sels = MAP FST exts` by
    (qpat_assum `exts = _` SUBST1_TAC >> qpat_assum `sels = _` SUBST1_TAC >>
     simp_tac bool_ss [externalEntryChecksTheory.runtime_external_selector_labels] >> conj_tac
     >- simp[EVERY_MAP, EVERY_MEM, pairTheory.FORALL_PROD, combinTheory.o_DEF] >>
     irule externalEntryChecksTheory.classified_external_labels_distinct >>
     fs[source_typing_ok_def] >> drule check_contract_external_names_distinct >>
     simp[contract_keys_def]) >>
  `runtime_bodies_shape_mode_ok F source_tops` by
    (fs[source_typing_ok_def] >>
     metis_tac[check_contract_runtime_bodies_shape_ok_mode, dynamic_raw_shape_free_program]) >>
  `EVERY (external_fn_shape_mode_ok F) exts /\ fallback_shape_mode_ok F fb` by
    (qpat_assum `exts = _` SUBST1_TAC >> qpat_assum `fb = _` SUBST1_TAC >>
     simp[EVERY_MAP, EVERY_MEM, combinTheory.o_DEF] >>
     metis_tac[package_external_fn_shape_ok_mode, package_fallback_fn_shape_ok_mode]) >>
  qabbrev_tac `lsels = MAP (\(sel,k,z). (sel,k)) sels` >>
  `MAP SND lsels = MAP FST exts` by
    (qpat_assum `MAP (FST o SND) sels = _` (SUBST1_TAC o SYM) >>
     simp_tac bool_ss [Abbr `lsels`, MAP_MAP_o] >>
     irule MAP_CONG >> simp[pairTheory.FORALL_PROD, combinTheory.o_DEF]) >>
  `compile_state_ok (initial_compile_state "__entry")` by
    simp[compile_state_ok_def, initial_compile_state_def, bound_labels_def,
         DISJOINT_ALT, runtime_initial_entry_fresh] >>
  `EVERY (\(sel,k). isPREFIX "fn_" k) lsels` by
    (qpat_assum `EVERY _ (MAP FST exts)` mp_tac >>
     qpat_assum `MAP SND lsels = _` (SUBST1_TAC o SYM) >>
     simp[EVERY_MAP, pairTheory.LAMBDA_PROD]) >>
  `!k. MEM k (MAP FST exts) ==> label_external (initial_compile_state "__entry") k` by
    (rpt strip_tac >> irule runtime_initial_external >> fs[EVERY_MEM]) >>
  qpat_x_assum `exts = _` (K ALL_TAC) >> qpat_x_assum `fb = _` (K ALL_TAC) >>
  qpat_x_assum `sels = _` (K ALL_TAC) >>
  qpat_x_assum `compile_generate_runtime _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp_tac bool_ss [fragFuelRuntimeTheory.compile_generate_runtime_linear_split] >>
  once_rewrite_tac[comp_ignore_bind_def] >> once_rewrite_tac[comp_bind_def] >>
  simp_tac bool_ss [LET_THM, pairTheory.UNCURRY] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `comp_bind _ _ mid` >>
  Cases_on `compile_internal_fn_bodies ints mid` >>
  rename1 `compile_internal_fn_bodies ints mid = (res,final)` >>
  `final = fin` by fs[comp_bind_def, comp_return_def] >>
  qexistsl_tac [`mid`,`res`] >>
  conj_tac
  >- (mp_tac (Q.INST [`mods` |-> `[(NONE,source_tops)]`, `s` |-> `initial_compile_state "__entry"`, `sels` |-> `lsels`,
        `a` |-> `set (MAP FST exts)`] runtime_ordinary_fresh_entry_scoped) >>
      impl_tac >- asm_simp_tac bool_ss [SUBSET_REFL, shape_state_initial_compile_state] >>
      simp_tac bool_ss [Abbr `mid`, comp_bind_def, comp_ignore_bind_def,
        LET_THM, pairTheory.UNCURRY] >>
      qpat_assum `Abbrev (lsels = _)` (fn ab =>
        REWRITE_TAC [GSYM (SIMP_RULE bool_ss [markerTheory.Abbrev_def] ab)]) >>
      asm_simp_tac bool_ss []) >>
  conj_tac
  >- (`EVERY (\(sel,k,z). isPREFIX "fn_" k) sels` by
        (`EVERY (\k. isPREFIX "fn_" k) (MAP (FST o SND) sels)` by
           asm_rewrite_tac[] >>
         simp_tac bool_ss [EVERY_MEM, pairTheory.FORALL_PROD] >>
         rpt strip_tac >> rename1 `MEM (sel,k,flag) sels` >>
         qpat_assum `EVERY _ (MAP (FST o SND) sels)`
           (mp_tac o SIMP_RULE bool_ss [EVERY_MAP, EVERY_MEM, combinTheory.o_DEF]) >>
         disch_then (qspec_then `(sel,k,flag)` mp_tac) >> simp[]) >>
      mp_tac (Q.SPECL [`sels`,`exts`,`fb`,`0`,`0`,`[]`,`info`]
        (Q.INST [`VP` |-> `K T`,`static` |-> `F`] compile_linear_runtime_entry_shape_mode)) >>
      asm_simp_tac bool_ss [shape_mode_step_def] >>
      disch_then (qspecl_then [`initial_compile_state "__entry"`,`()`,`mid`] mp_tac) >>
      simp[shape_fresh_names_def, shape_state_initial_compile_state,
        fragFuelRuntimeTheory.compile_generate_runtime_linear_split,
        compile_internal_fn_bodies_def, comp_bind_def, comp_ignore_bind_def,
        comp_return_def, Abbr `mid`, Abbr `lsels`, pairTheory.UNCURRY]) >>
  fs[EVERY_MEM]
QED

(* These occurrences are counted in compiler order, even when two source
   names would collide with a generated adapter name. Success rules out such
   collisions by checking the actual entry function's block labels. *)
Theorem runtime_label_occurrences_compose:
  cs_extends a b /\ cs_extends b c /\
  rich_list$sublist x (added_labels a b) /\ rich_list$sublist y (added_labels b c) ==>
  rich_list$sublist (x ++ y) (added_labels a c)
Proof
  strip_tac >> drule_all externalEntryShapeTheory.added_labels_trans >>
  disch_then SUBST1_TAC >> simp[rich_listTheory.sublist_append_pair]
QED

Theorem runtime_label_occurrence_open:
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

Theorem runtime_external_body_occurrences:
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

Theorem runtime_selector_case_occurrence:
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

Theorem runtime_group_entry_occurrences:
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

Theorem runtime_external_group_occurrences:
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

Theorem runtime_group_job_occurrences:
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

Theorem runtime_group_dispatch_occurrences:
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

Theorem runtime_grouped_run_result:
  run_grouped_lowering groups ints fb policy "__entry" = SOME unit ==>
  ?fin data.
    compile_generate_grouped_runtime groups ints fb (initial_compile_state "__entry") = ((),fin) /\
    extract_context_with_internals "__entry" ints fin = SOME (unit.cu_context,data) /\
    lowering_context_ok unit.cu_context
Proof
  simp[run_grouped_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
QED

Theorem runtime_group_phase_rows:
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

Theorem runtime_group_rows_distinct:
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
  (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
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
    (drule (runtime_geometry runtime_grouped_entry_region_cut) >>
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
      ((!chunk k. window chunk k) \/
       ((is_inf_bytestring_type (case rt of
              SOME t => t | NONE => BaseT BoolT) /\
         ~ce.ce_raw_return /\
         (case ce.ce_return_pc of
            SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
        return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
        (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) /\
      (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
        ((!chunk k. window chunk k) \/
         ((is_inf_bytestring_type ty /\
           ~env.ce_raw_return /\
           (case env.ce_return_pc of
              SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
          return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) ss /\
          (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
        ^runtime_entry_region track window {} {} st (SND (compile_stmts env NoLoop ty ss st)))
  | ExternalDefaults common entries specs offset =>
      common.ec_env.ce_ctor_exit_label = NONE /\
      ((!chunk k. window chunk k) \/
       ((is_inf_bytestring_type (case common.ec_return of
              SOME t => t | NONE => BaseT BoolT) /\
         ~common.ec_env.ce_raw_return /\
         (case common.ec_env.ce_return_pc of
            SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
        return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type common.ec_env e)) common.ec_body /\
        (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) /\
      (!env ty st. env.ce_func_defaults = common.ec_env.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
        ((!chunk k. window chunk k) \/
         ((is_inf_bytestring_type ty /\
           ~env.ce_raw_return /\
           (case env.ce_return_pc of
              SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
          return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) common.ec_body /\
          (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
        ^runtime_entry_region track window {} {} st (SND (compile_stmts env NoLoop ty common.ec_body st))) /\
      (!e ct st. MEM e (MAP (\(_,_,d). d) specs) /\ compile_state_ok st ==>
        peak_target_region_step window {} {} st (SND (compile_expr common.ec_env ct e st)))) groups /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,ss,rt) =>
    !st. compile_state_ok st ==> ^runtime_entry_region track window {} {} st
      (SND (compile_fallback_body ce pay nr key tr vw ss rt st))) /\
  EVERY (\(k,ce,ps,buf,nr,key,tr,vw,ctor,im,ss,rt).
    !st. compile_state_ok st ==> ^runtime_entry_region track window {} {} st
      (SND (compile_internal_function ce ps buf nr key tr vw ctor im ss rt st))) ints ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==>
    if track then function_dalloca_windows_with_extend_runs window fn
    else function_dalloca_windows window fn
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints)` by
    fs[internal_label_ok_def] >>
  drule_all runtime_group_phase_rows >> strip_tac >>
  drule_all runtime_group_rows_distinct >> strip_tac >>
  drule runtime_grouped_run_result >> strip_tac >>
  qabbrev_tac `labels = set (FLAT (MAP FST phases) ++ FLAT (MAP SND phases))` >>
  `!k. k IN labels ==> isPREFIX "fn_" k` by
    (qpat_assum `EVERY (isPREFIX "fn_") _` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[Abbr `labels`]) >>
  `?mid r. ^runtime_entry_region track window labels labels (initial_compile_state "__entry") mid /\
            compile_internal_fn_bodies ints mid = (r,fin)` by
    (drule (SIMP_RULE bool_ss [] runtime_grouped_entry_region_cut) >>
     disch_then (fn th => mp_tac
       (Q.INST [`w` |-> `window`, `rows` |-> `phases`, `a` |-> `labels`, `track` |-> `track`]
         (SPEC_ALL th))) >>
     `set (FLAT (MAP FST phases) ++ FLAT (MAP SND phases)) = labels` by simp[Abbr `labels`] >>
     asm_simp_tac bool_ss [runtime_initial_entry_fresh, SUBSET_REFL] >>
     impl_tac >-
       (rpt strip_tac >> irule runtime_initial_external >> fs[EVERY_MEM, Abbr `labels`]) >>
     simp[]) >>
  gen_tac >> disch_tac >>
  let
    fun finish th = mp_tac (Q.INST [`w` |-> `window`, `a` |-> `labels`,
       `p` |-> `labels`, `ctx` |-> `unit.cu_context`] th) >>
      gvs[] >> fs[lowering_context_ok_def, EVERY_MEM]
  in
    Cases_on `track` >> fs[]
    >- finish (Q.INST [`lbl` |-> `"__entry"`] runtime_finish_region_package_with_extend_runs) >>
    finish runtime_finish_region_package
  end
QED

Theorem runtime_ordinary_run_result:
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
    !st. compile_state_ok st ==> ^runtime_entry_region track window {} {} st
      (SND (compile_external_function_body ce args nr key tr vw ss rt st))) exts /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,ss,rt) =>
    !st. compile_state_ok st ==> ^runtime_entry_region track window {} {} st
      (SND (compile_fallback_body ce pay nr key tr vw ss rt st))) /\
  EVERY (\(k,ce,ps,buf,nr,key,tr,vw,ctor,im,ss,rt).
    !st. compile_state_ok st ==> ^runtime_entry_region track window {} {} st
      (SND (compile_internal_function ce ps buf nr key tr vw ctor im ss rt st))) ints ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==>
    if track then function_dalloca_windows_with_extend_runs window fn
    else function_dalloca_windows window fn
Proof
  simp_tac bool_ss [] >> strip_tac >>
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
  `?mid r. ^runtime_entry_region track window labels labels (initial_compile_state "__entry") mid /\
            compile_internal_fn_bodies ints mid = (r,fin)` by
    (drule (SIMP_RULE bool_ss [] runtime_ordinary_entry_region_cut) >>
     disch_then (fn th => mp_tac
       (Q.INST [`w` |-> `window`, `a` |-> `labels`, `track` |-> `track`] (SPEC_ALL th))) >>
     `set (MAP FST exts) = labels` by simp[Abbr `labels`] >>
     asm_simp_tac bool_ss [runtime_initial_entry_fresh, SUBSET_REFL] >>
     impl_tac >-
       (rpt strip_tac >> irule runtime_initial_external >>
        fs[Abbr `labels`, EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
     simp[]) >>
  gen_tac >> disch_tac >>
  let
    fun finish th = mp_tac (Q.INST [`w` |-> `window`, `a` |-> `labels`,
       `p` |-> `labels`, `ctx` |-> `unit.cu_context`] th) >>
      gvs[] >> fs[lowering_context_ok_def, EVERY_MEM]
  in
    Cases_on `track` >> fs[]
    >- finish (Q.INST [`lbl` |-> `"__entry"`] runtime_finish_region_package_with_extend_runs) >>
    finish runtime_finish_region_package
  end
QED

(* Invert the selected runner before using the shared internal-tail and
   extraction proof. The two cuts account for different entry scaffolding. *)
Theorem runtime_run_package_windows[local]:
  (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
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
  ntac 10 (disch_then (CONJUNCTS_THEN2 assume_tac mp_tac)) >>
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
  (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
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
  (!mut nr rr name args ds ret ss.
    MEM (FunctionDecl External mut nr rr name args ds ret ss) source_tops ==>
    ~is_inf_bytestring_type ret) /\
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
  `!mut nr rr name args ds ret ss.
    MEM (mut,nr,rr,name,args,ds,ret,ss) (FST (classify_functions source_tops)) ==>
    ~is_inf_bytestring_type ret` by
    (rpt strip_tac >>
     singleton_classified_return_tac
       (Q.INST [`ret` |-> `ret`, `ss` |-> `ss`, `mut` |-> `mut`, `nr` |-> `nr`,
         `rr` |-> `rr`, `name` |-> `name`, `args` |-> `args`, `ds` |-> `ds`]
         classified_inf_return_body_origin)) >>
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
