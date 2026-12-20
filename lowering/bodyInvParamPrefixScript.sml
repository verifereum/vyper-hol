Theory bodyInvParamPrefix
Ancestors
  bodyInvSplit loweringParamPrefix runtimeUnitShapeMods ctorDeployShapeMods
  linkedRawUnitShape callLayoutDefs unitShapeDefs venomWf vyperCompiler list

Theorem contract_inv_function_entry_prologue:
  contract_inv mods exps ctx ce cx /\ MEM fn ctx.ctx_functions ==>
  EVERY bb_well_formed fn.fn_blocks /\ first_block_no_preds fn /\
  params_in_entry_prologue fn
Proof
  strip_tac >>
  qpat_x_assum `contract_inv _ _ _ _ _`
    (mp_tac o REWRITE_RULE [bodyInvSplitTheory.contract_inv_def]) >>
  strip_tac >> rename1 `ctx = unit.cu_context` >>
  `lowering_context_ok unit.cu_context /\ o1_source_unit_ok unit /\
   EVERY params_in_entry_prologue unit.cu_context.ctx_functions` by
    (Cases_on `cx.in_deploy` >> gvs[]
     >- metis_tac[lower_vyper_deploy_unit_raw_shape_mods,
          lowered_deploy_unit_source_shape_mods,
          lower_vyper_deploy_unit_mods_param_prefix] >>
     metis_tac[lower_vyper_runtime_unit_raw_shape_mods,
       lowered_runtime_unit_source_shape_mods,
       lower_vyper_runtime_unit_mods_param_prefix]) >>
  fs[lowering_context_ok_def, ptr_ok_check_def, o1_source_unit_ok_def,
     wf_function_def, EVERY_MEM] >> metis_tac[]
QED
