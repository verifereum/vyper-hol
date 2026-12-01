(* Raw deployment instruction checks allow the epilogue's runtime_begin copy. *)
Theory deployLabelReadiness
Ancestors linkedDeployLabelReadiness[qualified]
  deployLabelRunners runtimeLabelReadiness runtimeLabelInvariant
  compileVyper compileEnv venomInst list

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
