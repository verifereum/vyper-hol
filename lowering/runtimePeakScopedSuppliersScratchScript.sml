Theory runtimePeakScopedSuppliersScratch
Ancestors
  runtimePeakMemoryPackage linkedRuntimeDallocaWindows deployPeakMemoryBound
  loweringShapeProps loweringShapeDefs compileUnit compileVyper moduleLowering
  stmtLowering compileEnv venomInst list pair pred_set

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
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\ shape_state st /\
        cenv_shape_mode_ok (K T) F st env ==>
        peak_region_with_scoped_extend_runs mods window {} {} st
          (SND (compile_stmts env NoLoop ty ss st)) /\
          shape_state (SND (compile_stmts env NoLoop ty ss st)))
  | ExternalDefaults common entries specs offset =>
      common.ec_env.ce_ctor_exit_label = NONE /\
      (!env ty st. env.ce_func_defaults = common.ec_env.ce_func_defaults /\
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
  (!env ty st. env.ce_func_defaults = common.ec_env.ce_func_defaults /\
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
  (!env st. env.ce_func_defaults = ce.ce_func_defaults /\ env.ce_return_pc = NONE /\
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
  ("run_deploy_lowering_without_constructor_scoped", concl run_deploy_lowering_without_constructor_scoped)];
