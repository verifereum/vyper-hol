(* Installed intervals for the ordinary runtime dispatcher's default entry. *)
Theory defaultDispatchPlacement
Ancestors entryRejectCode selectedEntryPrefixCode runtimeBodyStartDefs entryCheckIntervals
  externalEntryChecks supportedNames moduleLowering compileVyper
  compileEnv vyperCompiler supportedProgram list
  loweringShapeSource loweringShapeProps loweringShapeDefs
  vyperTypeContractSoundness fragExec entryLinearAppend
  entryCompileIntervals externalEntryShape

Theorem default_fallback_compile_placement:
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  ~EXISTS external_has_defaults (FST (classify_functions tops)) /\
  venomInst$lookup_function "__entry" unit.cu_context.ctx_functions = SOME func /\
  fn_entry_label func = SOME elbl /\
  set_fallback_package_target rpolicy.rpol_target
    (package_fallback_fn tops T (K global_nonreentrant_slot)
      (FST (SND (SND (classify_functions tops))))) =
    SOME (ce,pay,nr,key,ut,iv,fbody,rt) ==>
  ?fallback label_st mid dispatch_st checks st st'.
    runtime_fallback_body_start tops rpolicy
      (lbl,ce,[],4,pay,nr,key,ut,iv,fbody,rt) st /\
    linear_runtime_dispatch_prefix fallback label_st mid dispatch_st /\
    linear_runtime_fallback_open
      (MAP (\(sel,l,z). (sel,l))
        (build_selectors (type_env tops) (FST (classify_functions tops))))
      (MAP (set_external_package_target rpolicy.rpol_target o
        package_external_fn tops T (K global_nonreentrant_slot))
        (FST (classify_functions tops))) fallback mid dispatch_st checks /\
    compile_entry_checks 4 pay checks = ((),st) /\
    compile_register_positional_args ce [] 4 st = (ce,st) /\
    compile_guarded_body ce nr key ut iv fbody rt st = ((),st') /\
    cs_extends label_st dispatch_st /\ cs_extends dispatch_st checks /\
    cs_extends checks st /\ cs_extends st st' /\
    fn_has_code label_st dispatch_st func /\ fn_has_code dispatch_st checks func /\ fn_has_code checks st func /\
    fn_has_code st st func /\ fn_has_code st st' func /\ ~block_is_terminated st /\
    label_st.cs_current_bb = "__entry" /\ label_st.cs_current_bb = elbl /\
    label_st.cs_current_insts = [] /\ label_st.cs_next_var = 0
Proof
  strip_tac >>
  Cases_on `classify_functions tops` >> PairCases_on `r` >>
  rename1 `classify_functions tops = (exts,ints,fb,ctor)` >> fs[] >>
  `~EXISTS external_has_defaults exts` by fs[] >>
  drule_all lower_vyper_runtime_legacy_packages >>
  simp_tac std_ss [LET_THM] >> strip_tac >>
  `elbl = "__entry"` by
    (drule_all lower_vyper_runtime_unit_entry_label >> simp[]) >>
  qpat_assum `set_fallback_package_target _ _ = SOME _` (fn th =>
    qpat_x_assum `run_lowering _ _ _ _ _ _ _ _ _ _ = _`
      (assume_tac o REWRITE_RULE [th])) >>
  drule_all run_lowering_fallback_interval_code >> strip_tac >>
  `~block_is_terminated st` by
    (irule compile_entry_checks_open >>
     qexistsl [`4`, `pay`, `checks`, `()`] >> simp[block_is_terminated_def]) >>
  `fn_has_code st st func` by
    (qspecl_then [`st`, `st`, `se`, `func`] mp_tac fn_has_code_split >>
     simp[cs_extends_refl]) >>
  qexistsl [`fl`, `sf`, `mid`, `sd`, `checks`, `st`, `se`] >>
  simp[compile_register_positional_args_def, comp_return_def] >>
  Cases_on `fb` >- fs[package_fallback_fn_def, set_fallback_package_target_def] >>
  simp[runtime_fallback_body_start_def] >>
  qexistsl [`fl`, `sf`, `mid`, `sd`, `checks`] >> fs[]
QED

Theorem default_selected_compile_placement:
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  ~EXISTS external_has_defaults (FST (classify_functions tops)) /\
  venomInst$lookup_function "__entry" unit.cu_context.ctx_functions = SOME func /\
  fn_entry_label func = SOME elbl /\
  ALL_DISTINCT (FLAT (MAP (external_name_keys_toplevel (NONE:num option)) tops)) /\
  MEM (mut,F,rr,name,args,[],ret,fbody) (FST (classify_functions tops)) /\
  set_external_package_target rpolicy.rpol_target
    (package_external_fn tops T (K global_nonreentrant_slot)
      (mut,F,rr,name,args,([]:expr list),ret,fbody)) =
    (lbl,ce,pargs,mincd,pay,F,key,ut,iv,fbody,rt) ==>
  ?fallback label_st mid dispatch_st checks st ce' body_st st'.
    runtime_selected_body_start tops rpolicy
      (lbl,ce,pargs,mincd,pay,F,key,ut,iv,fbody,rt) st /\
    linear_runtime_dispatch_prefix fallback label_st mid dispatch_st /\
    linear_runtime_selected_open
      (MAP (\(sel,l,z). (sel,l))
        (build_selectors (type_env tops) (FST (classify_functions tops))))
      (MAP (set_external_package_target rpolicy.rpol_target o
        package_external_fn tops T (K global_nonreentrant_slot))
        (FST (classify_functions tops)))
      mid dispatch_st (lbl,ce,pargs,mincd,pay,F,key,ut,iv,fbody,rt) checks /\
    compile_entry_checks mincd pay checks = ((),st) /\
    compile_register_positional_args ce pargs 4 st = (ce',body_st) /\
    compile_guarded_body ce' F key ut iv fbody rt body_st = ((),st') /\
    cs_extends label_st dispatch_st /\ cs_extends dispatch_st checks /\
    cs_extends checks st /\ cs_extends st body_st /\ cs_extends body_st st' /\
    fn_has_code label_st dispatch_st func /\ fn_has_code dispatch_st checks func /\ fn_has_code checks st func /\
    fn_has_code st body_st func /\ fn_has_code body_st st' func /\
    label_st.cs_current_bb = elbl /\ label_st.cs_current_insts = [] /\
    label_st.cs_next_var = 0
Proof
  strip_tac >>
  Cases_on `classify_functions tops` >> PairCases_on `r` >>
  rename1 `classify_functions tops = (exts,ints,fb,ctor)` >> fs[] >>
  `~EXISTS external_has_defaults exts` by fs[] >>
  drule_all lower_vyper_runtime_legacy_packages >>
  simp_tac std_ss [LET_THM] >> strip_tac >>
  drule_all classified_external_package_lookup >> strip_tac >>
  drule_all run_lowering_selected_entry_code >> strip_tac >>
  `runtime_selected_body_start tops rpolicy
     (lbl,ce,pargs,mincd,pay,F,key,ut,iv,fbody,rt) sk` by
    (simp[runtime_selected_body_start_def] >>
     qexistsl_tac [`fl`,`sf`,`mid`,`sd`,`sc`] >> simp[]) >>
  `elbl = "__entry"` by
    (drule_all lower_vyper_runtime_unit_entry_label >> simp[]) >>
  `cs_extends sf sd` by
    (fs[linear_runtime_dispatch_prefix_def] >>
     metis_tac[compile_linear_dispatch_prefix_labels, pairTheory.SND]) >>
  qexistsl [`fl`, `sf`, `mid`, `sd`, `sc`, `sk`, `cenv`, `sa`, `sb`] >>
  simp[] >> drule (SRULE [cs_appends_def] cs_appends_guarded_body) >> simp[]
QED
