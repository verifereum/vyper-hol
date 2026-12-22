Theory runtimePeakScopedSuppliersScratch
Ancestors
  runtimePeakMemoryPackage linkedRuntimeDallocaWindows deployPeakMemoryBound
  loweringShapeProps loweringShapeDefs compileUnit compileVyper moduleLowering
  stmtLowering compileEnv venomInst list pair pred_set runtimeUnitShapeMods
  loweringStateRelDefs externalEntryChecks defaultDispatchModsRun fragFuelRuntime vyperCompiler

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
  ("runtime_common_body_region_scoped", concl runtime_common_body_region_scoped),
  ("linked_runtime_group_regions_scoped", concl linked_runtime_group_regions_scoped),
  ("linked_internal_package_regions_scoped", concl linked_internal_package_regions_scoped),
  ("deploy_constructor_entry_region_scoped", concl deploy_constructor_entry_region_scoped),
  ("linked_runtime_ordinary_package_cut_scoped", concl linked_runtime_ordinary_package_cut_scoped),
  ("linked_runtime_grouped_package_cut_scoped", concl linked_runtime_grouped_package_cut_scoped),
  ("linked_deploy_constructor_package_cut_scoped", concl linked_deploy_constructor_package_cut_scoped),
  ("package_fallback_fn_unit_shape_dynamic", concl package_fallback_fn_unit_shape_dynamic),
  ("run_deploy_lowering_without_constructor_scoped", concl run_deploy_lowering_without_constructor_scoped)];
