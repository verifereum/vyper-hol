Theory loweringDallocaSingleWriters
Ancestors
  loweringOutputFreshnessScratch icfOutputsSingle compileUnit venomCompilerWf
  venomInst venomWf simplifyCfgLabelProps list

Theorem lowered_unit_dalloca_single_writers:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\ unit_wf unit ==>
  EVERY (icf_outputs_single_def {DALLOCA}) unit.cu_context.ctx_functions
Proof
  strip_tac >>
  `!fn i v. MEM fn unit.cu_context.ctx_functions /\ MEM i (fn_insts fn) /\
            i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
            FILTER (\j. MEM v j.inst_outputs) (fn_insts fn) = [i]` by
    (Cases_on `deploy` >> fs[] >>
     metis_tac[lowering_runtime_unique_nonassign_outputs,
               lowering_deploy_unique_nonassign_outputs]) >>
  simp[EVERY_MEM] >> qx_gen_tac `fn` >> strip_tac >>
  irule icf_outputs_single_def_from_singletons >> simp[] >> rpt strip_tac >>
  `fn_inst_wf fn` by metis_tac[unit_wf_def, venom_wf_def] >>
  `inst_wf inst` by metis_tac[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_mem] >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute]
QED
