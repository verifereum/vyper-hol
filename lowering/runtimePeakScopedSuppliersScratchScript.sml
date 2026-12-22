Theory runtimePeakScopedSuppliersScratch
Ancestors
  runtimePeakMemoryPackage linkedRuntimeDallocaWindows deployPeakMemoryBound
  loweringShapeProps loweringShapeDefs compileUnit compileVyper moduleLowering
  stmtLowering compileEnv venomInst list pair pred_set runtimeUnitShapeMods
  runtimePeakMemoryStmtAll runtimePeakMemoryStmt runtimePeakMemoryExprAll
  runtimePeakMemoryExpr supportedStmtTraverseFalse supportedTraverseFalse

(* Supplier lane. Obtain the scoped witness at the always-true window
   and the bare linked region at the actual window. *)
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
  cheat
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
  cheat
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
  cheat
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
  cheat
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
  cheat
QED

Theorem package_fallback_fn_unit_shape_dynamic:
  fallback_shape_mode_ok F
    (set_fallback_package_target target (package_fallback_fn_unit mods tr keys fallback))
Proof
  cheat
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
  cheat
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
  cheat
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
  cheat
QED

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
