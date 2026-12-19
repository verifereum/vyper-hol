(* The deploy entry and its internal functions use the same raw recorder as
   the runtime unit. The deployment prefix and epilogue emit no DALLOCA. *)
Theory deployPeakMemoryBound
Ancestors
  loweringShapeProps loweringShapeDefs loweringStateRelDefs pred_set ctorGeneratorShape
  runtimePeakMemoryPackage runtimePeakMemoryRuntime runtimePeakMemoryModule
  runtimePeakMemoryProof runtimePeakMemoryCode runtimePeakMemorySourceGate
  runtimePeakMemoryArity runtimePeakMemoryStmt runtimePeakMemoryControl
  runtimePeakMemoryStmtOps stmtLowering immSectionDead lowerDloadDefs
  loweringBudgetAccountCodes loweringFunctionOpcodes deployUnitProducers
  ctorDeployDefs e2eDeployDefs compileVyper moduleLowering compileEnv
  ctorDeployEntryLabels[qualified] bodyFullShadowInternalCode[qualified]
  supportedExprTraverse supportedStmtTraverse constSubst context emitHelper
  vyperCompiler vyperTypeContract vyperAST contextCodegenRel contextRawReachable
  venomInst venomState venomLayout list words arithmetic finite_map

val _ = Parse.hide "tops";
val _ = Parse.hide "body";

fun windows_tac thms =
  rpt (FIRST [
    CHANGED_TAC (simp(thms @ [LET_THM, pairTheory.FORALL_PROD, pairTheory.UNCURRY_DEF,
      dalloca_windows_emit_helpers, dalloca_windows_new_block, dalloca_windows_get,
      dalloca_windows_fresh, dalloca_windows_return, dalloca_windows_alloc_buffer,
      dalloca_windows_nonreentrant])),
    gen_tac, irule dalloca_windows_bind >> conj_tac,
    irule dalloca_windows_ignore_bind >> conj_tac,
    COND_CASES_TAC, BasicProvers.TOP_CASE_TAC]);

Theorem dalloca_windows_register_constructor_args[local]:
  !args ce off size.
    preserves_dalloca_windows window
      (compile_register_constructor_args ce args off size)
Proof
  Induct >> simp[compile_register_constructor_args_def, dalloca_windows_return] >>
  rpt gen_tac >> PairCases_on `h` >>
  simp[compile_register_constructor_args_def] >>
  windows_tac [dalloca_windows_register_abi_arg]
QED

Theorem dalloca_windows_deploy_epilogues[local]:
  preserves_dalloca_windows window (compile_constructor_epilogue sz ilen imm_buf) /\
  preserves_dalloca_windows window (compile_simple_deploy sz ilen)
Proof
  simp[compile_constructor_epilogue_def, compile_simple_deploy_def] >>
  rpt conj_tac >> windows_tac []
QED

Theorem dalloca_windows_generate_deploy:
  (has ==>
    (!env. env.ce_func_defaults = ce.ce_func_defaults ==>
      preserves_dalloca_windows window (compile_stmts env NoLoop NoneT fbody)) /\
    EVERY (\(lbl,env,ps,buf,nr,key,tr,vw,ctor,im,ss,rt).
      preserves_dalloca_windows window
        (compile_internal_function env ps buf nr key tr vw ctor im ss rt)) ints) ==>
  preserves_dalloca_windows window
    (compile_generate_deploy has sz ilen args data_size ints ce fbody pay nr key tr)
Proof
  Cases_on `has` >>
  simp[compile_generate_deploy_def] >>
  all_tac >~ [`compile_simple_deploy sz ilen`]
  >- windows_tac [dalloca_windows_deploy_epilogues] >>
  strip_tac >>
  `?a b c v. ce.ce_nonreentrant = (a,b,c,v)` by metis_tac[pairTheory.ABS_PAIR_THM] >>
  irule dalloca_windows_ignore_bind >> conj_tac
  >- windows_tac [] >>
  irule dalloca_windows_bind >> reverse conj_tac
  >- windows_tac [compile_fixed_region_with_id_def, dalloca_windows_emit, mk_inst_def] >>
  gen_tac >> BETA_TAC >>
  match_mp_tac (Q.ISPEC `\env. env.ce_func_defaults = ce.ce_func_defaults`
    (Q.GEN `P` dalloca_windows_bind_result)) >>
  simp[register_constructor_args_defaults,
       dalloca_windows_register_constructor_args] >>
  rpt strip_tac >> windows_tac [dalloca_windows_deploy_epilogues,
       dalloca_windows_internal_fn_bodies, dalloca_windows_register_constructor_args] >>
  first_assum irule >> simp[]
QED

Theorem run_deploy_lowering_dalloca_windows:
  run_deploy_lowering has rpolicy bc ilen args data_size ints ce ss pay nr key tr lbl =
    SOME dunit /\
  preserves_dalloca_windows window
    (compile_generate_deploy has (LENGTH bc) ilen args data_size ints ce ss pay nr key tr) ==>
  !fn bb. MEM fn dunit.cu_context.ctx_functions /\ MEM bb fn.fn_blocks ==>
    dalloca_windows window bb.bb_instructions
Proof
  simp[run_deploy_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  rpt strip_tac >> gvs[install_immutable_reservation_def] >>
  metis_tac[extract_context_dalloca_windows, preserves_dalloca_windows_def,
            dalloca_windows_initial]
QED

Theorem run_deploy_lowering_without_constructor_windows:
  run_deploy_lowering F rpolicy bc ilen args data_size ints ce ss pay nr key tr lbl =
    SOME dunit /\ MEM fn dunit.cu_context.ctx_functions ==>
  function_dalloca_windows window fn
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
      outcomes_free_constructor_epilogue) >> simp[] >>
     disch_then (qspec_then `initial_compile_state lbl` mp_tac) >>
     fs[Abbr `st'`, loweringPackageInstsTheory.initial_compile_state_insts]) >>
  drule_all loweringPackageInstsTheory.extract_context_with_internals_every >>
  simp[fn_insts_def, EVERY_MEM, function_dalloca_windows_def] >>
  strip_tac >> conj_tac >> rpt strip_tac >>
  metis_tac[EL_MEM, unitShapeDefsTheory.MEM_fn_insts_blocks]
QED

Theorem dalloca_windows_packaged_constructor[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  check_contract T layouts (addr:160 word) [(NONE, source_tops)] = SOME deploy_art /\
  check_contract F layouts addr [(NONE, source_tops)] = SOME art /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    !vis mut nr rr name args ds ret ss.
    MEM (FunctionDecl vis mut nr rr name args ds ret ss) source_tops /\
    (vis = Deploy \/ vis = Internal) ==>
    ~supported_stmts_expr_exists blueprint_create_root ss /\
    EVERY (\d. ~supported_expr_exists blueprint_create_root d) ds) /\
  SND (SND (SND (classify_functions source_tops))) =
    SOME (mut,nr,rr,name,args,dflts,ret,ss) /\
  set_constructor_package_target target
    (package_constructor source_tops tr keys (mut,nr,rr,name,args,dflts,ret,ss)) =
    (ce,params,pay,nonreentrant,nkey,use_trans,fbody,ret_ty) /\
  ~EXISTS stmt_has_extend ss /\
  env.ce_func_defaults = ce.ce_func_defaults ==>
  preserves_dalloca_windows
    window
    (compile_stmts env NoLoop NoneT fbody)
Proof
  strip_tac >>
  drule classify_functions_ctor_mem >> strip_tac >>
  `~supported_stmts_expr_exists short_builtin_args raw_body /\
   EVERY (\e. ~supported_expr_exists short_builtin_args e) raw_defaults` by
    metis_tac[checked_source_builtin_arity] >>
  drule_all (Q.INST [`stmts` |-> `raw_body`, `dflts` |-> `raw_defaults`]
    subst_checked_fn_builtin_arity) >> strip_tac >>
  `compile_env_builtin_arity
    (build_compile_env source_tops Deploy mut (name:string) args ret ss tr)` by
    metis_tac[build_compile_env_builtin_arity] >>
  gvs[package_constructor_def, set_constructor_package_target_def,
      update_cenv_nonreentrant_def, subst_consts_fn_def] >>
  irule dalloca_windows_packaged_stmts >>
  fs[GSYM LEFT_EXISTS_AND_THM, combinTheory.o_DEF] >>
  qexists_tac `build_compile_env source_tops Deploy mut name args ret
    (subst_consts_stmts (module_consts_env source_tops []) raw_body) tr` >>
  simp[] >>
  conj_tac
  >- (disch_tac >>
      qpat_assum `(?chunk. create_blueprint_dalloca_chunk chunk 1 /\
                           ~window chunk 1) ==> _`
        (fn th => drule th >> strip_tac) >>
      metis_tac[build_compile_env_blueprint_free]) >>
  disch_tac >>
  `~supported_stmts_expr_exists blueprint_create_root raw_body /\
   EVERY (\e. ~supported_expr_exists blueprint_create_root e) raw_defaults` by
    metis_tac[] >>
  drule_all (Q.INST [`stmts` |-> `raw_body`, `dflts` |-> `raw_defaults`]
    subst_consts_fn_blueprint_free) >> simp[]
QED

Theorem deploy_packaged_constructor_body_region[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  check_contract T layouts (addr:160 word) [(NONE, source_tops)] = SOME deploy_art /\
  check_contract F layouts addr [(NONE, source_tops)] = SOME art /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    !vis mut nr rr name args ds ret ss.
    MEM (FunctionDecl vis mut nr rr name args ds ret ss) source_tops /\
    (vis = Deploy \/ vis = Internal) ==>
    ~supported_stmts_expr_exists blueprint_create_root ss /\
    EVERY (\d. ~supported_expr_exists blueprint_create_root d) ds) /\
  SND (SND (SND (classify_functions source_tops))) =
    SOME (mut,nr,rr,name,args,dflts,ret,ss) /\
  set_constructor_package_target target
    (package_constructor source_tops tr keys (mut,nr,rr,name,args,dflts,ret,ss)) =
    (ce,params,pay,nonreentrant,nkey,use_trans,fbody,ret_ty) ==>
  !env s. env.ce_func_defaults = ce.ce_func_defaults /\ compile_state_ok s ==>
    peak_target_region_step window (peak_stmt_targets env NoLoop) {} s
      (SND (compile_stmts env NoLoop NoneT fbody s))
Proof
  strip_tac >> drule_then strip_assume_tac classify_functions_ctor_mem >>
  `~supported_stmts_expr_exists short_builtin_args raw_body /\
   EVERY (\e. ~supported_expr_exists short_builtin_args e) raw_defaults` by
    metis_tac[checked_source_builtin_arity] >>
  drule_all_then strip_assume_tac
    (Q.INST [`stmts` |-> `raw_body`, `dflts` |-> `raw_defaults`]
      subst_checked_fn_builtin_arity) >>
  `~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    ~supported_stmts_expr_exists blueprint_create_root
       (subst_consts_stmts (module_consts_env source_tops []) raw_body)` by
    (strip_tac >>
     `~supported_stmts_expr_exists blueprint_create_root raw_body /\
      EVERY (\e. ~supported_expr_exists blueprint_create_root e) raw_defaults` by
       metis_tac[] >>
     drule_all (Q.INST [`stmts` |-> `raw_body`, `dflts` |-> `raw_defaults`]
       subst_consts_fn_blueprint_free) >> simp[]) >>
  `compile_env_builtin_arity
    (build_compile_env source_tops Deploy mut (name:string) args ret ss tr)` by
    metis_tac[build_compile_env_builtin_arity] >>
  `~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
   compile_env_blueprint_free
    (build_compile_env source_tops Deploy mut (name:string) args ret ss tr)` by
    (disch_tac >>
     `!m n r f a ds ty body.
       MEM (FunctionDecl Internal m n r f a ds ty body) source_tops ==>
       ~supported_stmts_expr_exists blueprint_create_root body /\
       EVERY (\d. ~supported_expr_exists blueprint_create_root d) ds` by
       (rpt strip_tac >> metis_tac[]) >>
     irule (INST_TYPE [alpha |-> ``:160 word``] build_compile_env_blueprint_free) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     map_every qexists_tac [`addr`, `art`, `layouts`] >> simp[]) >>
  rpt strip_tac >> irule runtime_packaged_stmt_target_step >>
  gvs[package_constructor_def, set_constructor_package_target_def,
      update_cenv_nonreentrant_def, subst_consts_fn_def,
      compile_env_builtin_arity_def, compile_env_blueprint_free_def]
QED

val [_, deploy_region_bind, deploy_region_ignore,
     _, _, deploy_region_return, deploy_region_get, deploy_region_var,
     deploy_region_id, _, _, deploy_region_emit, deploy_region_emit_helpers] =
  CONJUNCTS peak_target_region_step_rules;

Theorem deploy_region_register_constructor_args[local]:
  !args ce off sz s. compile_state_ok s ==>
    peak_target_region_step window {} {} s
      (SND (compile_register_constructor_args ce args off sz s))
Proof
  Induct >- simp[compile_register_constructor_args_def, deploy_region_return] >>
  qx_gen_tac `arg` >> PairCases_on `arg` >> rpt gen_tac >> strip_tac >>
  Cases_on `FLOOKUP ce.ce_vars arg0` >>
  simp[Once compile_register_constructor_args_def] >>
  rename1 `var_location_memory_size loc` >>
  Cases_on `var_location_memory_size loc` >>
  simp[fragFuelTheory.comp_bind_return] >>
  irule deploy_region_bind >> simp[runtime_region_register_abi_arg]
QED

Theorem deploy_region_payable[local]:
  compile_state_ok s ==>
  peak_target_region_step window a {} s
    (SND ((if ~pay then
             do cv <- emit_op CALLVALUE [];
                no_val <- emit_op ISZERO [cv];
                emit_void ASSERT [no_val]
             od
           else comp_return ()) s))
Proof
  Cases_on `pay` >> simp[deploy_region_return] >> strip_tac >>
  irule deploy_region_bind >>
  simp[deploy_region_emit_helpers, peak_extend_window_targets_mk_inst] >>
  rpt strip_tac >> irule deploy_region_bind >>
  simp[deploy_region_emit_helpers, peak_extend_window_targets_mk_inst]
QED

Theorem deploy_region_immutable_base[local]:
  compile_state_ok s ==>
  peak_target_region_step window a {} s
    (SND ((if cap > 0 then
             do alloc_result <- compile_fixed_region_with_id cap;
                comp_return (SND alloc_result).buf_operand
             od
           else comp_return (Lit 0w)) s))
Proof
  strip_tac >> IF_CASES_TAC >> simp[deploy_region_return, compile_fixed_region_with_id_def] >>
  irule deploy_region_bind >> simp[deploy_region_id, deploy_region_return] >>
  rpt strip_tac >> irule deploy_region_bind >> simp[deploy_region_id] >>
  rpt strip_tac >> irule deploy_region_bind >> simp[deploy_region_var] >>
  rpt strip_tac >> irule deploy_region_ignore >>
  simp[deploy_region_emit, deploy_region_return, emitHelperPropsTheory.mk_inst_opcode,
       peak_extend_window_targets_mk_inst]
QED

Theorem deploy_region_epilogue[local]:
  compile_state_ok s ==>
  peak_target_region_step window a {} s
    (SND (compile_constructor_epilogue runtime_size cap imm s))
Proof
  strip_tac >> simp[compile_constructor_epilogue_def, fragFuelTheory.comp_bind_return] >>
  IF_CASES_TAC >> simp[] >>
  irule deploy_region_bind >>
  simp[runtime_region_alloc_buffer, deploy_region_emit_helpers,
       peak_extend_window_targets_mk_inst] >>
  rpt strip_tac
  >- (irule deploy_region_bind >>
      simp[deploy_region_emit_helpers, peak_extend_window_targets_mk_inst] >>
      rpt strip_tac >> irule deploy_region_ignore >>
      simp[deploy_region_emit_helpers, peak_extend_window_targets_mk_inst] >>
      rpt strip_tac >> irule deploy_region_ignore >>
      simp[deploy_region_emit_helpers, peak_extend_window_targets_mk_inst]) >>
  irule deploy_region_ignore >>
  simp[deploy_region_emit_helpers, peak_extend_window_targets_mk_inst]
QED

(* The fallthrough jump uses the reserved exit label; only opening the
   exit block discharges the obligation to keep that label external. *)
Theorem deploy_region_constructor_exit[local]:
  compile_state_ok s /\ label_external s exit /\
  (!t. compile_state_ok t ==>
    peak_target_region_step window {exit} {} t (SND (n t))) ==>
  peak_target_region_step window {exit} {exit} s
    (SND ((do cs <- comp_get;
              (if block_is_terminated cs then comp_return ()
               else emit_inst JMP [Label exit] []);
              new_block exit;
              n
           od) s))
Proof
  strip_tac >> irule runtime_step_bind_result >>
  simp[deploy_region_get] >> strip_tac >>
  once_rewrite_tac[comp_ignore_bind_def] >> irule runtime_step_bind_result >>
  simp[] >> reverse conj_tac
  >- (IF_CASES_TAC >> simp[deploy_region_return, deploy_region_emit_helpers,
                           peak_extend_window_targets_mk_inst]) >>
  strip_tac >> irule runtime_step_open_block >> simp[]
QED

Theorem deploy_region_constructor_scope[local]:
  (!env' st. env'.ce_func_defaults = env.ce_func_defaults /\ compile_state_ok st ==>
    peak_target_region_step window (peak_stmt_targets env' NoLoop) {} st
      (SND (compile_stmts env' NoLoop NoneT body st))) /\
  (!exit t. compile_state_ok t ==>
    peak_target_region_step window {exit} {} t (SND (n t))) /\
  compile_state_ok s ==>
  peak_target_region_step window {} {} s
    (SND ((do exit <- fresh_label "ctor_exit";
              compile_stmts (env with ce_ctor_exit_label := SOME exit) NoLoop NoneT body;
              cs <- comp_get;
              (if block_is_terminated cs then comp_return ()
               else emit_inst JMP [Label exit] []);
              new_block exit;
              n
           od) s))
Proof
  strip_tac >> irule runtime_step_fresh_bind >> simp[] >>
  rpt strip_tac >> once_rewrite_tac[comp_ignore_bind_def] >>
  irule runtime_step_bind_result >> simp[] >> reverse conj_tac
  >- (`peak_stmt_targets (env with ce_ctor_exit_label := SOME k) NoLoop = {k}` by
        simp[peak_stmt_targets_def, pred_setTheory.EXTENSION] >>
      pop_assum (SUBST1_TAC o SYM) >>
      first_assum match_mp_tac >> simp[]) >>
  strip_tac >> irule deploy_region_constructor_exit >> simp[]
QED

Theorem deploy_constructor_entry_region:
  (!env st. env.ce_func_defaults = ce.ce_func_defaults /\ compile_state_ok st ==>
    peak_target_region_step window (peak_stmt_targets env NoLoop) {} st
      (SND (compile_stmts env NoLoop NoneT body st))) /\ compile_state_ok s ==>
  peak_target_region_step window {} {} s
    (SND (compile_generate_deploy T runtime_size cap args data_size [] ce body pay nr key tr s))
Proof
  strip_tac >>
  `?x y z view. ce.ce_nonreentrant = (x,y,z,view)` by metis_tac[pairTheory.ABS_PAIR_THM] >>
  simp[compile_generate_deploy_def, compile_internal_fn_bodies_def] >>
  irule deploy_region_ignore >> simp[deploy_region_payable] >>
  rpt strip_tac >> irule deploy_region_bind >> simp[deploy_region_immutable_base] >>
  rpt strip_tac >> irule runtime_step_bind_result >>
  simp[deploy_region_register_constructor_args] >> strip_tac >>
  Cases_on `nr` >> simp[] >>
  irule deploy_region_ignore >> simp[deploy_region_return, runtime_region_locking] >>
  rpt strip_tac >> irule deploy_region_constructor_scope >>
  simp[register_constructor_args_defaults] >>
  rpt strip_tac >> irule deploy_region_ignore >>
  simp[deploy_region_return, runtime_region_locking] >>
  rpt strip_tac >> irule deploy_region_ignore >>
  simp[deploy_region_epilogue, deploy_region_return]
QED

Theorem deploy_internal_body_regions[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  check_contract F layouts (addr:160 word) [(NONE,source_tops)] = SOME art /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    !mut nr rr name args ds ret ss.
    MEM (FunctionDecl Internal mut nr rr name args ds ret ss) source_tops ==>
    ~supported_stmts_expr_exists blueprint_create_root ss /\
    EVERY (\d. ~supported_expr_exists blueprint_create_root d) ds) ==>
  EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
    !s. compile_state_ok s ==> peak_target_region_step window {} {} s
      (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s)))
    (MAP (set_internal_package_target target o package_internal_fn source_tops tr keys T ilen)
      (order_internals order (FST (SND (classify_functions source_tops)))))
Proof
  strip_tac >> simp[EVERY_MAP, EVERY_MEM, combinTheory.o_DEF, MEM_order_internals] >>
  qx_gen_tac `e` >> PairCases_on `e` >> strip_tac >>
  drule_all_then strip_assume_tac classify_internal_builtin_arity >>
  `~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
     ~supported_stmts_expr_exists blueprint_create_root e7` by
    metis_tac[classify_internal_blueprint_free] >>
  simp[package_internal_fn_def, set_internal_package_target_def] >>
  rpt strip_tac >> irule packaged_region_internal_body >>
  simp[update_cenv_nonreentrant_def] >>
  rpt strip_tac >> irule runtime_packaged_body_target_step >> simp[] >>
  qexists_tac `build_compile_env source_tops Internal e0 e3 e4 e6 e7 tr` >> simp[] >>
  metis_tac[build_compile_env_builtin_arity, build_compile_env_blueprint_free]
QED

Theorem deploy_packaged_context_descriptors_distinct[local]:
  extract_context_with_internals lbl ints fin = SOME (ctx,data) /\
  lowering_context_ok (install_immutable_reservation ilen ctx) ==>
  ALL_DISTINCT (MAP FST (internal_fn_descriptors ints))
Proof
  strip_tac >>
  drule bodyFullShadowInternalCodeTheory.extract_context_internal_names >> strip_tac >>
  drule lowering_context_ok_integrity >>
  simp[venomWfTheory.ctx_distinct_fn_names_def, ctx_fn_names_def,
       install_immutable_reservation_def]
QED

Theorem deploy_entry_region_targets[local]:
  peak_target_region_step window {} {} (initial_compile_state "__deploy") mid ==>
  compile_state_ok mid /\
  EVERY (\i. EVERY (\k. k NOTIN compiler_labels_future mid.cs_next_label)
      (extend_window_targets i)) (state_insts mid)
Proof
  simp[peak_target_region_step_def, peak_target_emit_step_def] >> strip_tac >>
  drule state_insts_cs_extends >> disch_then SUBST1_TAC >>
  simp[loweringPackageInstsTheory.initial_compile_state_insts] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem deploy_entry_region_descriptor[local]:
  peak_target_region_step window {} {} (initial_compile_state "__deploy") mid /\
  isPREFIX "internal " k ==>
  label_external mid k /\ ~isPREFIX "@" k /\
  ~MEM k (MAP (\bb. bb.bb_label) (all_blocks mid))
Proof
  strip_tac >>
  `k <> "__deploy" /\ ~isPREFIX "@" k` by (Cases_on `k` >> gvs[]) >>
  `!n. k NOTIN compiler_labels_future n` by metis_tac[runtime_future_label_prefix] >>
  fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  `~MEM k (added_labels (initial_compile_state "__deploy") mid)` by
    (strip_tac >> fs[EVERY_MEM] >> metis_tac[]) >>
  drule block_labels_cs_extends >>
  disch_then (mp_tac o AP_TERM ``MEM (k:string)``) >>
  simp[initial_compile_state_def, all_blocks_def, MAP_APPEND] >>
  simp[label_external_def, bound_labels_def, MAP_REVERSE, DISJ_COMM]
QED

Theorem deploy_entry_region_windows[local]:
  peak_target_region_step window {} {} (initial_compile_state "__deploy") mid /\
  fn.fn_blocks = all_blocks mid ==>
  function_dalloca_windows window fn
Proof
  strip_tac >> irule runtime_region_step_slice_windows >>
  qexistsl_tac [`initial_compile_state "__deploy"`, `{}`, `mid`, `{}`] >>
  `cs_extends (initial_compile_state "__deploy") mid` by
    fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  drule cs_extends_block_stream >>
  `"__deploy" NOTIN compiler_labels_future 0` by
    (strip_tac >> drule runtime_future_label_prefix >> simp[]) >>
  simp[initial_compile_state_def, compile_state_ok_def, bound_labels_def,
       DISJOINT_ALT, state_insts_def, all_blocks_def] >>
  strip_tac >> simp[]
QED

Theorem deploy_extract_region_windows[local]:
  peak_target_region_step window {} {} (initial_compile_state "__deploy") mid /\
  compile_internal_fn_bodies ints mid = (r,fin) /\
  extract_context_with_internals "__deploy" ints fin = SOME (ctx,data) /\
  lowering_context_ok (install_immutable_reservation ilen ctx) /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
    !s. compile_state_ok s ==> peak_target_region_step window {} {} s
      (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s))) ints ==>
  !fn. MEM fn ctx.ctx_functions ==> function_dalloca_windows window fn
Proof
  strip_tac >>
  drule_all_then assume_tac deploy_packaged_context_descriptors_distinct >>
  drule_then strip_assume_tac deploy_entry_region_targets >>
  `EVERY (\d. label_external mid (FST d)) (internal_fn_descriptors ints) /\
   EVERY (\d. ~isPREFIX "@" (FST d) /\
            ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks mid)))
     (internal_fn_descriptors ints)` by
    (qpat_assum `EVERY (\d. isPREFIX "internal " (FST d)) _` mp_tac >>
     pure_rewrite_tac[EVERY_MEM] >> metis_tac[deploy_entry_region_descriptor]) >>
  drule_all_then strip_assume_tac runtime_internal_region_segments >>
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
      irule deploy_entry_region_windows >> qexists_tac `mid` >> simp[]) >>
  irule function_dalloca_windows_order_abi_encode_blocks >>
  qexists_tac `seg` >> fs[EVERY_MEM]
QED

Theorem run_deploy_lowering_region_windows:
  run_deploy_lowering T rpolicy bc ilen args data_size ints ce body pay nr key tr "__deploy" = SOME dunit /\
  peak_target_region_step window {} {} (initial_compile_state "__deploy")
    (SND (compile_generate_deploy T (LENGTH bc) ilen args data_size [] ce body pay nr key tr
      (initial_compile_state "__deploy"))) /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  EVERY (\(lbl,ce,ps,buf,nr,key,tr,vw,ctor,im,fbody,rt).
    !s. compile_state_ok s ==> peak_target_region_step window {} {} s
      (SND (compile_internal_function ce ps buf nr key tr vw ctor im fbody rt s))) ints ==>
  !fn. MEM fn dunit.cu_context.ctx_functions ==> function_dalloca_windows window fn
Proof
  strip_tac >>
  qpat_x_assum `run_deploy_lowering _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[run_deploy_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  qpat_x_assum `compile_generate_deploy _ _ _ _ _ _ _ _ _ _ _ _ _ = _`
    (assume_tac o ONCE_REWRITE_RULE [ctorDeployEntryLabelsTheory.compile_deploy_internal_suffix]) >>
  simp[install_immutable_reservation_def] >>
  rpt strip_tac >> irule deploy_extract_region_windows >>
  rpt (goal_assum (drule_at Any)) >> simp[]
QED

Theorem lower_vyper_deploy_unit_dalloca_windows_for:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  lower_vyper_deploy_unit source_tops rpolicy runtime_bc = SOME dunit /\
  deploy_typing_ok source_tops am tx /\
  (~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    !vis mut nr rr name args ds ret ss.
    MEM (FunctionDecl vis mut nr rr name args ds ret ss) source_tops /\
    (vis = Deploy \/ vis = Internal) ==>
    ~supported_stmts_expr_exists blueprint_create_root ss /\
    EVERY (\d. ~supported_expr_exists blueprint_create_root d) ds) ==>
  !fn. MEM fn dunit.cu_context.ctx_functions ==>
    function_dalloca_windows window fn
Proof
  strip_tac >>
  qpat_x_assum `lower_vyper_deploy_unit _ _ _ = _` mp_tac >>
  simp[lower_vyper_deploy_unit_def] >> pairarg_tac >> simp[] >>
  pairarg_tac >> simp[AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  Cases_on `ctor_fn` >> fs[]
  >- metis_tac[run_deploy_lowering_without_constructor_windows] >>
  PairCases_on `x` >>
  qpat_x_assum `deploy_typing_ok _ _ _` (strip_assume_tac o REWRITE_RULE [deploy_typing_ok_def]) >>
  drule_then strip_assume_tac vyperTypeContractModesTheory.check_contract_deploy_implies_runtime >>
  `~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    !mut nr rr name args ds ret ss.
      MEM (FunctionDecl Internal mut nr rr name args ds ret ss) source_tops ==>
      ~supported_stmts_expr_exists blueprint_create_root ss /\
      EVERY (\d. ~supported_expr_exists blueprint_create_root d) ds` by metis_tac[] >>
  drule (REWRITE_RULE [GSYM AND_IMP_INTRO] run_deploy_lowering_region_windows) >>
  disch_then (qspecl_then [`window`, `fn`] mp_tac) >>
  simp[runtime_internal_descriptor_labels] >> (impl_tac >- (
    conj_tac
    >- (`compile_state_ok (initial_compile_state "__deploy")` by
          (simp[compile_state_ok_def, initial_compile_state_def, bound_labels_def,
                DISJOINT_ALT] >> strip_tac >> drule runtime_future_label_prefix >> simp[]) >>
        irule deploy_constructor_entry_region >> simp[] >> rpt strip_tac >>
        drule_at (Pat `set_constructor_package_target _ _ = _`)
          deploy_packaged_constructor_body_region >>
        disch_then irule >>
        simp[] >> reverse conj_tac >- first_assum ACCEPT_TAC >>
        qexistsl_tac [`tx.target`, `runtime_art`, `deploy_art`, `am.layouts`] >> simp[]) >>
    qmatch_goalsub_abbrev_tac `order_internals order _` >>
    qpat_assum `classify_functions source_tops = _` (fn th =>
      irule (SIMP_RULE bool_ss [th, pairTheory.FST, pairTheory.SND]
        (Q.INST [`order` |-> `order`] deploy_internal_body_regions))) >>
    simp[] >> reverse conj_tac >- gvs[] >>
    qexistsl_tac [`tx.target`, `runtime_art`, `am.layouts`] >> simp[])) >> simp[]
QED

Theorem lower_vyper_deploy_unit_dalloca_windows[local]:
  lower_vyper_deploy_unit source_tops rpolicy runtime_bc = SOME dunit /\
  (!vis mut nr rr name args dflts ret body.
     MEM (FunctionDecl vis mut nr rr name args dflts ret body) source_tops /\
     (vis = Deploy \/ vis = Internal) ==> ~EXISTS stmt_has_extend body) /\
  deploy_typing_ok source_tops am tx /\
  (!vis mut nr rr name args ds ret ss.
    MEM (FunctionDecl vis mut nr rr name args ds ret ss) source_tops /\
    (vis = Deploy \/ vis = Internal) ==>
    ~supported_stmts_expr_exists blueprint_create_root ss /\
    EVERY (\d. ~supported_expr_exists blueprint_create_root d) ds) ==>
  !fn bb. MEM fn dunit.cu_context.ctx_functions /\ MEM bb fn.fn_blocks ==>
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
     ~EXISTS stmt_has_extend ss` by metis_tac[] >>
  `!mut nr rr name args ds ret ss.
     SND (SND (SND (classify_functions source_tops))) =
       SOME (mut,nr,rr,name,args,ds,ret,ss) ==>
     ~EXISTS stmt_has_extend ss` by
    (rpt strip_tac >> drule classify_functions_ctor_mem >> strip_tac >>
     gvs[subst_consts_fn_def, subst_consts_stmt_has_extend] >>
     fs[EVERY_MEM, EXISTS_MEM, combinTheory.o_DEF] >> metis_tac[]) >>
  fs[deploy_typing_ok_constants_ready] >>
  `~(!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
    !mut nr rr name args ds ret ss.
    MEM (FunctionDecl Internal mut nr rr name args ds ret ss) source_tops ==>
    ~supported_stmts_expr_exists blueprint_create_root ss /\
    EVERY (\d. ~supported_expr_exists blueprint_create_root d) ds` by
    metis_tac[] >>
  qpat_x_assum `lower_vyper_deploy_unit _ _ _ = _` mp_tac >>
  simp[lower_vyper_deploy_unit_def] >> pairarg_tac >> simp[] >>
  pairarg_tac >> simp[AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  drule (REWRITE_RULE [GSYM AND_IMP_INTRO] run_deploy_lowering_dalloca_windows) >>
  disch_then (qspecl_then [`window`, `fn`, `bb`] mp_tac) >>
  impl_tac >-
    (simp[] >> irule dalloca_windows_generate_deploy >>
     Cases_on `ctor_fn` >> fs[] >>
     rename1 `classify_functions source_tops = (exts,ints,fb,SOME ctor)` >>
     PairCases_on `ctor` >> simp[] >>
     conj_tac
     >- (rpt strip_tac >> irule dalloca_windows_packaged_constructor >>
         rpt (goal_assum (drule_at Any)) >> simp[] >> metis_tac[]) >>
     qpat_assum `check_contract F _ _ _ = _` (fn checked =>
       mp_tac (Q.INST [`tr` |-> `T`, `target` |-> `rpolicy.rpol_target`,
             `keys` |-> `K global_nonreentrant_slot`, `ctor_mode` |-> `T`,
             `ilen` |-> `compute_immutables_len
                (get_struct_fields (make_struct_fields_map source_tops)) source_tops`,
             `order` |-> `deploy_internal_order
               (SND (SND (SND (classify_functions source_tops))))
               (FST (SND (classify_functions source_tops)))`]
         (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
           dalloca_windows_packaged_internals) checked))) >>
     simp[] >> impl_tac >- (simp[] >> gvs[]) >>
     simp[] >> metis_tac[]) >>
  simp[]
QED

Theorem lower_vyper_deploy_unit_dynamic_peak_memory_from_unit:
  !tops rpolicy runtime_bc (dunit:compilation_unit) (cp_fmp:num) am tx
   (fmp:bytes32) vs vs0.
    lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit /\
    deploy_typing_ok tops am tx /\
    ~vs.vs_halted /\
    vs.vs_accounts = accounts_after_transfer tx am.accounts /\
    (!vis mut nr rr name args dflts ret body.
       MEM (FunctionDecl vis mut nr rr name args dflts ret body) tops /\
       (vis = Deploy \/ vis = Internal) ==>
       ~supported_stmts_expr_exists
         (\e. ?ty raw salted rof order es d.
            e = Call ty (CreateTarget (CreateFromBlueprint raw) salted rof order) es d)
         body /\
       EVERY (\d0. ~supported_expr_exists
         (\e. ?ty raw salted rof order es d.
            e = Call ty (CreateTarget (CreateFromBlueprint raw) salted rof order) es d)
         d0) dflts) /\
    (!vis mut nr rr name args dflts ret body.
       MEM (FunctionDecl vis mut nr rr name args dflts ret body) tops /\
       (vis = Deploy \/ vis = Internal) ==> ~EXISTS stmt_has_extend body) /\
    vs.vs_initial_fmp = n2w cp_fmp /\
    vs.vs_fmp = n2w cp_fmp /\
    cp_fmp <= w2n fmp /\
    w2n fmp < 2 ** 254 /\
    imm_len tops + unit_alloca_budget dunit.cu_context +
      32 * ctx_dload_count dunit.cu_context <= w2n fmp /\
    raw_variant fmp vs0 vs /\
    LENGTH vs0.vs_outcomes < 2 ** 64 /\
    outcomes_accounts_typed (SOME vs0.vs_outcomes) /\
    LENGTH vs0.vs_call_ctx.cc_calldata < 2 ** 64 ==>
    !fn i s.
      raw_reachable vs0 dunit.cu_context fn i s ==>
      s.vs_initial_fmp = fmp /\
      w2n s.vs_initial_fmp <= w2n s.vs_fmp /\
      fmp_frontier_rel cp_fmp (w2n fmp)
        (cp_fmp + (w2n s.vs_fmp - w2n fmp)) s.vs_fmp /\
      (i.inst_opcode = DALLOCA ==>
       w2n s.vs_fmp <= w2n fmp + 2 ** 64 * 2 ** 64 /\
       !sz_op sz.
         i.inst_operands = [sz_op] /\ eval_operand sz_op s = SOME sz ==>
         w2n s.vs_fmp + venomLayout$ceil32 (w2n sz) < dimword (:256))
Proof
  rpt gen_tac >> strip_tac >>
  `blueprint_create_root =
    (\e. ?ty raw salted rof order es d.
       e = Call ty (CreateTarget (CreateFromBlueprint raw) salted rof order) es d)` by
    simp[FUN_EQ_THM, blueprint_create_root_def] >>
  `lowering_context_ok dunit.cu_context` by
    metis_tac[lower_vyper_deploy_unit_context_ok] >>
  `account_code_lengths_ok vs.vs_accounts` by
    fs[deploy_typing_ok_def, initial_account_codes_after_transfer] >>
  mp_tac (Q.INST [`source_tops` |-> `tops`, `rpolicy` |-> `rpolicy`,
    `runtime_bc` |-> `runtime_bc`, `am` |-> `am`, `tx` |-> `tx`, `dunit` |-> `dunit`]
    lower_vyper_deploy_unit_dalloca_windows) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `!fn. MEM fn dunit.cu_context.ctx_functions ==> ALL_DISTINCT (fn_labels fn)` by
    fs[lowering_context_ok_def, EVERY_MEM] >>
  `!fn. MEM fn dunit.cu_context.ctx_functions ==>
    function_dalloca_windows (\chunk k. raw_call_dalloca_chunk chunk k \/
      create_copy_dalloca_chunk chunk k) fn` by
    (mp_tac (Q.INST [`source_tops` |-> `tops`, `runtime_bc` |-> `runtime_bc`,
       `window` |-> `\chunk k. raw_call_dalloca_chunk chunk k \/ create_copy_dalloca_chunk chunk k`]
       lower_vyper_deploy_unit_dalloca_windows_for) >> simp[] >> metis_tac[]) >>
  `!fn i. MEM fn dunit.cu_context.ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> SETFMP` by metis_tac[strict_chunks_exclude_restores] >>
  mp_tac (Q.INST [`ctx` |-> `dunit.cu_context`] raw_dynamic_peak_memory_from_windows) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[active_inst_dalloca_windows]) >>
  simp[]
QED

Theorem lower_vyper_deploy_unit_raw_headroom:
  lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit /\
  deploy_typing_ok tops am tx /\
  vi.vs_accounts = accounts_after_transfer tx am.accounts /\
  ~vi.vs_halted /\ vi.vs_fmp = vi.vs_initial_fmp /\
  w2n vi.vs_initial_fmp < 2 ** 254 /\
  LENGTH vi.vs_outcomes < 2 ** 64 /\
  outcomes_accounts_typed (SOME vi.vs_outcomes) /\
  LENGTH vi.vs_call_ctx.cc_calldata < 2 ** 64 ==>
  !fn i s. raw_reachable vi dunit.cu_context fn i s ==> dalloca_fmp_headroom i s
Proof
  strip_tac >>
  `lowering_context_ok dunit.cu_context` by
    metis_tac[lower_vyper_deploy_unit_context_ok] >>
  `account_code_lengths_ok vi.vs_accounts` by
    fs[deploy_typing_ok_def, initial_account_codes_after_transfer] >>
  mp_tac (Q.INST [`source_tops` |-> `tops`, `rpolicy` |-> `rpolicy`,
    `runtime_bc` |-> `runtime_bc`, `am` |-> `am`, `tx` |-> `tx`, `dunit` |-> `dunit`,
    `window` |-> `\chunk k. raw_call_dalloca_chunk chunk k \/
       create_copy_dalloca_chunk chunk k \/ create_blueprint_dalloca_chunk chunk k`]
    lower_vyper_deploy_unit_dalloca_windows_for) >>
  (impl_tac >- (strip_tac >> metis_tac[])) >> strip_tac >>
  `!fn. MEM fn dunit.cu_context.ctx_functions ==> ALL_DISTINCT (fn_labels fn)` by
    fs[lowering_context_ok_def, EVERY_MEM] >>
  mp_tac (Q.INST [`ctx` |-> `dunit.cu_context`] raw_headroom_from_dalloca_windows) >>
  simp[]
QED

val [deploy_decode_bind, deploy_decode_ignore] = CONJUNCTS peak_stmt_decode_binds;

fun deploy_decode_tac facts =
  rpt (FIRST [
    CHANGED_TAC (simp (facts @ [LET_THM, GSYM comp_bind_def, peak_stmt_decode_emit,
      peak_extend_window_targets_mk_inst, venomStateTheory.get_label_def, DELETE_INSERT])),
    irule (cj 3 peak_stmt_decode_emit) >> simp[peak_extend_window_targets_mk_inst],
    conj_tac, gen_tac, disch_tac, irule deploy_decode_bind >> BETA_TAC,
    irule peak_stmt_decode_block_ignore, irule deploy_decode_ignore,
    (fn g as (_,w) => if boolSyntax.is_cond (rand w) then IF_CASES_TAC g else NO_TAC g)]);

Theorem deploy_decode_register_args[local,simp]:
  !args ce off data_size p.
    peak_stmt_decode reserved t p (compile_register_constructor_args ce args off data_size)
Proof
  Induct >> simp[compile_register_constructor_args_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  Cases_on `FLOOKUP ce.ce_vars h0` >> simp[Once compile_register_constructor_args_def] >>
  rename1 `var_location_memory_size loc` >>
  Cases_on `var_location_memory_size loc` >>
  simp[fragFuelTheory.comp_bind_return] >> deploy_decode_tac []
QED

Theorem deploy_decode_epilogue[local,simp]:
  peak_stmt_decode reserved t p (compile_constructor_epilogue runtime_size cap imm)
Proof
  simp[compile_constructor_epilogue_def, fragFuelTheory.comp_bind_return] >>
  deploy_decode_tac []
QED

Theorem deploy_decode_constructor_scope[local]:
  (!exit. peak_stmt_decode reserved {exit} {} n) ==>
  peak_stmt_decode reserved {} {}
    (do exit <- fresh_label "ctor_exit";
        compile_stmts (env with ce_ctor_exit_label := SOME exit) NoLoop NoneT body;
        cs <- comp_get;
        (if block_is_terminated cs then comp_return ()
         else emit_inst JMP [Label exit] []);
        new_block exit;
        n
     od)
Proof
  strip_tac >> irule peak_stmt_decode_fresh_label >> simp[] >>
  gen_tac >> BETA_TAC >>
  irule deploy_decode_ignore >> conj_tac
  >- (qabbrev_tac `cenv = env with ce_ctor_exit_label := SOME l` >>
      `peak_stmt_targets cenv NoLoop = {l}` by
        simp[Abbr `cenv`, peak_stmt_targets_def, EXTENSION] >>
      pop_assum (SUBST1_TAC o SYM) >> simp[peak_stmt_decode_stmts]) >>
  deploy_decode_tac []
QED

Theorem deploy_decode_constructor_prefix[local]:
  peak_stmt_decode [] {} {}
    (compile_generate_deploy T runtime_size cap args data_size [] ce body pay nr key tr)
Proof
  `?x y z view. ce.ce_nonreentrant = (x,y,z,view)` by metis_tac[pairTheory.ABS_PAIR_THM] >>
  simp[compile_generate_deploy_def, compile_internal_fn_bodies_def] >>
  irule deploy_decode_ignore >> reverse conj_tac
  >- (irule deploy_decode_bind >> conj_tac
      >- (gen_tac >> BETA_TAC >> irule deploy_decode_bind >> simp[] >>
          gen_tac >> BETA_TAC >> irule deploy_decode_ignore >> reverse conj_tac
          >- (irule deploy_decode_constructor_scope >> simp[] >> deploy_decode_tac []) >>
          deploy_decode_tac []) >>
      deploy_decode_tac []) >>
  deploy_decode_tac []
QED

Triviality run_deploy_lowering_no_ctor_no_setfmp:
  run_deploy_lowering F rp bc ilen args data_size ints ce ss pay nr key tr lbl =
    SOME dunit /\ MEM fn dunit.cu_context.ctx_functions ==>
  EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts fn)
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
  `EVERY (\i. i.inst_opcode <> SETFMP) (state_insts st')` by
    (mp_tac (Q.INST [`P` |-> `\opc. opc <> SETFMP`,
        `sz` |-> `LENGTH (bc:byte list) + ilen`, `cap` |-> `0`, `imm` |-> `Lit 0w`]
      outcomes_free_constructor_epilogue) >> simp[] >>
     disch_then (qspec_then `initial_compile_state lbl` mp_tac) >>
     fs[Abbr `st'`, loweringPackageInstsTheory.initial_compile_state_insts]) >>
  drule_all loweringPackageInstsTheory.extract_context_with_internals_every >>
  simp[GSYM EVERY_fn_insts_blocks, EVERY_MEM] >> metis_tac[]
QED

Theorem run_deploy_lowering_no_ctor_decode_windows:
  run_deploy_lowering F rp bc ilen args data_size ints ce ss pay nr key tr lbl =
    SOME dunit /\ MEM fn dunit.cu_context.ctx_functions ==>
  function_decode_windows fn
Proof
  strip_tac >> drule_all run_deploy_lowering_no_ctor_no_setfmp >>
  simp[EVERY_MEM, function_decode_windows_def, fn_insts_def] >>
  metis_tac[EL_MEM, unitShapeDefsTheory.MEM_fn_insts_blocks]
QED

Theorem run_deploy_lowering_no_ctor_scoped_restore_windows:
  run_deploy_lowering F rp bc ilen args data_size ints ce ss pay nr key tr lbl =
    SOME dunit /\ MEM fn dunit.cu_context.ctx_functions ==>
  function_scoped_restore_windows fn
Proof
  strip_tac >> drule_all run_deploy_lowering_no_ctor_no_setfmp >>
  simp[EVERY_MEM, function_scoped_restore_windows_def, fn_insts_def] >>
  metis_tac[EL_MEM, unitShapeDefsTheory.MEM_fn_insts_blocks]
QED

Theorem deploy_decode_internal_segments[local]:
  compile_internal_fn_bodies ints mid = (r,fin) /\
  compile_state_ok mid /\
  EVERY (\i. EVERY (\lbl. lbl NOTIN compiler_labels_future mid.cs_next_label)
    (extend_window_targets i)) (state_insts mid) /\
  ALL_DISTINCT (MAP FST (internal_fn_descriptors ints)) /\
  EVERY (\d. label_external mid (FST d)) (internal_fn_descriptors ints) /\
  EVERY (\(k,ce,ps,buf,nr,key,tr,vw,ctor,im,ss,rt). ce.ce_ctor_exit_label = NONE) ints ==>
  ?segs. all_blocks fin = all_blocks mid ++ FLAT segs /\
    LIST_REL (\d seg. seg <> [] /\ (HD seg).bb_label = FST d /\
                  EVERY (\bb. isPREFIX "@" bb.bb_label) (TL seg))
      (internal_fn_descriptors ints) segs /\
    EVERY (\seg. !fn. fn.fn_blocks = order_abi_encode_blocks seg ==> function_decode_windows fn) segs
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST [`cert` |-> `peak_decode_region_step [] {}`,
    `window` |-> `\chunk k. T`] runtime_internal_certified_segments)) >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> irule runtime_decode_region_slice_windows >> metis_tac[NOT_IN_EMPTY]) >>
  simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `pkg` >> PairCases_on `pkg` >>
  simp[] >> rpt strip_tac >>
  `pkg1.ce_ctor_exit_label = NONE` by
    (qpat_assum `EVERY (\(_,ce,_,_,_,_,_,_,_,_,_,_). _) ints`
       (mp_tac o SIMP_RULE bool_ss [EVERY_MEM]) >>
     disch_then (qspec_then `(pkg0,pkg1,pkg2,pkg3,pkg4,pkg5,pkg6,pkg7,pkg8,pkg9,pkg10,pkg11)` mp_tac) >>
     simp[]) >>
  `peak_stmt_decode [] {} {}
     (compile_internal_function pkg1 pkg2 pkg3 pkg4 pkg5 pkg6 pkg7 pkg8 pkg9 pkg10 pkg11)` by
    metis_tac[runtime_decode_internal_body] >>
  fs[peak_stmt_decode_closed]
QED

Theorem deploy_extract_decode_windows[local]:
  peak_target_region_step (\chunk k. T) {} {} (initial_compile_state "__deploy") mid /\
  peak_decode_region_step [] {} (initial_compile_state "__deploy") mid /\
  compile_internal_fn_bodies ints mid = (r,fin) /\
  extract_context_with_internals "__deploy" ints fin = SOME (ctx,data) /\
  lowering_context_ok (install_immutable_reservation ilen ctx) /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  EVERY (\(k,ce,ps,buf,nr,key,tr,vw,ctor,im,ss,rt). ce.ce_ctor_exit_label = NONE) ints ==>
  !fn. MEM fn ctx.ctx_functions ==> function_decode_windows fn
Proof
  strip_tac >>
  drule_all_then assume_tac deploy_packaged_context_descriptors_distinct >>
  drule_then strip_assume_tac deploy_entry_region_targets >>
  `EVERY (\d. label_external mid (FST d)) (internal_fn_descriptors ints) /\
   EVERY (\d. ~isPREFIX "@" (FST d) /\
            ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks mid)))
     (internal_fn_descriptors ints)` by
    (qpat_assum `EVERY (\d. isPREFIX "internal " (FST d)) _` mp_tac >>
     pure_rewrite_tac[EVERY_MEM] >> metis_tac[deploy_entry_region_descriptor]) >>
  drule_all_then strip_assume_tac deploy_decode_internal_segments >>
  `!fn. MEM fn ctx.ctx_functions ==> fn.fn_blocks = order_abi_encode_blocks (all_blocks mid) \/
      ?seg. MEM seg segs /\ fn.fn_blocks = order_abi_encode_blocks seg` by
    (drule_at (Pat `extract_context_with_internals _ _ _ = SOME _`)
       (Q.INST [`tail_label_ok` |-> `isPREFIX "@"`] runtime_extract_region_segments) >>
     rpt gen_tac >> disch_then (qspecl_then [`segs`,`all_blocks mid`] mp_tac) >> simp[]) >>
  rpt strip_tac >>
  qpat_assum `!fn. MEM fn ctx.ctx_functions ==> _` drule >> strip_tac
  >- (irule runtime_decode_initial_slice >>
      qexistsl_tac [`"__deploy"`,`mid`,`{}`] >> simp[] >>
      strip_tac >> drule runtime_future_label_prefix >> simp[]) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem run_deploy_lowering_decode_windows:
  run_deploy_lowering T rp bc ilen args data_size ints ce ss pay nr key tr "__deploy" = SOME dunit /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  EVERY (\(k,env,ps,buf,nr,key,tr,vw,ctor,im,ss,rt). env.ce_ctor_exit_label = NONE) ints ==>
  !fn. MEM fn dunit.cu_context.ctx_functions ==> function_decode_windows fn
Proof
  strip_tac >>
  `"__deploy" NOTIN compiler_labels_future 0` by
    (strip_tac >> drule runtime_future_label_prefix >> simp[]) >>
  `compile_state_ok (initial_compile_state "__deploy")` by
    simp[compile_state_ok_def, initial_compile_state_def, bound_labels_def, DISJOINT_ALT] >>
  imp_res_tac (SIMP_RULE std_ss [peak_stmt_decode_closed] deploy_decode_constructor_prefix) >>
  qpat_x_assum `run_deploy_lowering _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[run_deploy_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  qpat_x_assum `compile_generate_deploy _ _ _ _ _ _ _ _ _ _ _ _ _ = _`
    (assume_tac o ONCE_REWRITE_RULE [ctorDeployEntryLabelsTheory.compile_deploy_internal_suffix]) >>
  simp[install_immutable_reservation_def] >>
  rpt strip_tac >> irule deploy_extract_decode_windows >>
  rpt (goal_assum (drule_at Any)) >> simp[]
QED

Theorem run_deploy_lowering_scoped_restore_windows:
  run_deploy_lowering T rp bc ilen args data_size ints ce ss pay nr key tr "__deploy" = SOME dunit /\
  cenv_static_mode_ok F ce /\ ce.ce_return_pc = NONE /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) /\
  EVERY (internal_fn_shape_mode_ok F) ints /\
  EVERY (\(_,env,_,_,_,_,_,_,_,_,_,_). env.ce_ctor_exit_label = NONE) ints ==>
  !fn. MEM fn dunit.cu_context.ctx_functions ==> function_scoped_restore_windows fn
Proof
  strip_tac >>
  `"__deploy" NOTIN compiler_labels_future 0` by
    (strip_tac >> drule runtime_future_label_prefix >> simp[]) >>
  `compile_state_ok (initial_compile_state "__deploy")` by
    simp[compile_state_ok_def, initial_compile_state_def, bound_labels_def, DISJOINT_ALT] >>
  imp_res_tac (SIMP_RULE std_ss [peak_stmt_decode_closed] deploy_decode_constructor_prefix) >>
  qpat_x_assum `run_deploy_lowering _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[run_deploy_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  qpat_x_assum `compile_generate_deploy _ _ _ _ _ _ _ _ _ _ _ _ _ = _`
    (assume_tac o ONCE_REWRITE_RULE [ctorDeployEntryLabelsTheory.compile_deploy_internal_suffix]) >>
  qmatch_asmsub_abbrev_tac `compile_internal_fn_bodies ints mid = _` >>
  `peak_scope_step {} (initial_compile_state "__deploy") mid` by
    (simp[Abbr `mid`] >> irule peak_compile_constructor_scope >>
     simp[GSYM shape_state_def, shape_state_initial_compile_state]) >>
  `shape_state mid` by
    (qpat_assum `Abbrev (mid = _)` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     disch_then (fn th => Cases_on [QUOTE "", ANTIQUOTE (rand (rhs (concl th))), QUOTE ""] >>
       assume_tac th) >>
     gvs[] >>
     drule (Q.INST [`static` |-> `F`] compile_generate_deploy_shape_mode) >>
     `expr_shape_root_mode F = (\x. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
     simp[peak_stmt_false_roots, internal_fn_descriptors_def]) >>
  `ALL_DISTINCT (ctx_fn_names ctx)` by
    fs[lowering_context_ok_def, ctx_fn_names_def, install_immutable_reservation_def] >>
  simp[install_immutable_reservation_def] >> rpt strip_tac >>
  irule (Q.INST [`entry` |-> `"__deploy"`] package_scoped_restore_windows) >>
  simp_tac bool_ss [EVAL ``isPREFIX "internal " "__deploy"``] >> simp[] >>
  qexistsl_tac [`ctx`,`data`,`st1`,`ints`,`mid`,`{}`] >>
  simp[Abbr `mid`]
QED
