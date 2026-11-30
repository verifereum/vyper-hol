(* Raw deployment instruction checks allow the epilogue's runtime_begin copy. *)
Theory deployLabelReadiness
Ancestors linkedDeployLabelReadiness[qualified]
  deployLabelRunners runtimeLabelReadiness runtimeLabelInvariant
  compileVyper compileEnv venomInst list

Theorem constructor_package_env_checks[local]:
  !tops target keys cf.
    rb_env_ok_for checks (FST (set_constructor_package_target target
      (package_constructor tops T keys cf)))
Proof
  rpt gen_tac >> PairCases_on `cf` >>
  simp[package_constructor_def, set_constructor_package_target_def,
       rb_build_compile_env_for, rb_env_updates_for]
QED

Theorem internal_package_env_checks[local]:
  !tops target keys len f.
    rb_env_ok_for checks (FST (SND (set_internal_package_target target
      (package_internal_fn tops T keys T len f))))
Proof
  rpt gen_tac >> PairCases_on `f` >>
  simp[package_internal_fn_def, set_internal_package_target_def,
       rb_build_compile_env_for, rb_env_updates_for]
QED

Theorem lower_vyper_deploy_unit_label_checks:
  "runtime_begin" NOTIN FST checks /\
  lower_vyper_deploy_unit tops rpolicy bytes = SOME unit /\
  MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
  source_inst_ok checks inst
Proof
  strip_tac >>
  `lower_vyper_deploy_unit_mods [(NONE, tops)] [] rpolicy bytes = SOME unit`
    by simp[compileUnitTheory.lower_vyper_deploy_unit_mods_singleton] >>
  irule linkedDeployLabelReadinessTheory.lower_vyper_deploy_unit_label_checks_mods >>
  rpt (goal_assum (drule_at Any))
QED
