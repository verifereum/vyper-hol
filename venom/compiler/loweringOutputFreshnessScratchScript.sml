Theory loweringOutputFreshnessScratch
Ancestors
  compileUnit venomExecSemantics list

val unique_nonassign_outputs = ``\unit.
  !func inst v.
    MEM func unit.cu_context.ctx_functions /\
    MEM inst (fn_insts func) /\ inst.inst_opcode <> ASSIGN /\
    MEM v inst.inst_outputs ==>
    FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [inst]``;

val lowering_runtime_unique_nonassign_outputs_statement = ``
  lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit ==>
  ^unique_nonassign_outputs unit``;

val lowering_deploy_unique_nonassign_outputs_statement = ``
  lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bytecode = SOME unit ==>
  ^unique_nonassign_outputs unit``;
