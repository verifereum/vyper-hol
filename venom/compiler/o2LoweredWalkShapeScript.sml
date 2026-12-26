Theory o2LoweredWalkShape
Ancestors
  o2UnitShapeDefs o2PassContract unitShapeDefs o1PassContract
  o1PipelineCompose runtimeUnitShapeMods ctorDeployShapeMods linkedRawUnitShape
  compileUnit vyperTypeContract venomCompilerWf list

Triviality fn_shape_ok_at_o2:
  fn_shape_ok fn ==> fn_shape_ok_at ShapeO2 fn
Proof
  simp[fn_shape_ok_def, fn_shape_ok_at_def, EVERY_MEM] >>
  metis_tac[REWRITE_RULE [inst_shape_ok_at_o1] inst_shape_ok_at_o2_from_o1]
QED

Triviality source_unit_shape_at_o2:
  o1_source_unit_ok unit ==> o1_source_unit_ok_at ShapeO2 unit
Proof
  simp[o1_source_unit_ok_def, o1_source_unit_ok_at_def,
       unit_shape_ok_def, unit_shape_ok_at_def, EVERY_MEM] >>
  metis_tac[fn_shape_ok_at_o2]
QED

Triviality ctx_shape_at_o2:
  o1_ctx_shape ctx ==> o1_ctx_shape_at ShapeO2 ctx
Proof
  simp[o1_ctx_shape_def, o1_ctx_shape_at_def, EVERY_MEM,
       o1_fn_shape_def, o1_fn_shape_at_def, fn_label_refs_ok_def,
       fn_label_refs_ok_at_def] >>
  metis_tac[fn_shape_ok_at_o2]
QED

Theorem o2_lowered_walk_shapes:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\ unit_wf unit ==>
  o1_source_unit_ok unit /\
  o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
  unit_fmp_unsealed unit /\ o1_ctx_shape_at ShapeO2 unit.cu_context
Proof
  strip_tac >>
  `o1_source_unit_ok unit /\ unit_entry_no_params unit /\
   unit_defs_reach_uses unit /\ unit_fmp_unsealed unit` by
    (Cases_on `deploy` >> gvs[] >>
     metis_tac[lower_vyper_runtime_unit_source_unit_ok_mods,
               checked_lower_vyper_deploy_unit_source_shape_mods,
               lower_vyper_runtime_unit_raw_shape_mods,
               lower_vyper_deploy_unit_raw_shape_mods]) >>
  imp_res_tac o1_source_unit_ok_ctx_shape >>
  simp[source_unit_shape_at_o2, ctx_shape_at_o2]
QED
