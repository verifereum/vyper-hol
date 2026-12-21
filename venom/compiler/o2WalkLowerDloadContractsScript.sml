Theory o2WalkLowerDloadContracts
Ancestors
  o2WalkFirstRepeat
  o2WalkLowerDload o2WalkCert o2WalkCertIntro o2WalkStepWrappers
  o2FnRowCheck o2RowSsa o2RowLabelAdd lowerDloadPtrStatic lowerDloadMakeSsaInput
  o1ContractLowerDload o1ContractLowerDloadStage o2PassContract o1PassContract fnScheduleRowContract
  o2UnitShapeDefs venomPassSchedule venomFnScheduleRunnerProps
  fmpStepBridge cfgReachability venomWf venomInst list

Triviality o2_walk_lower_dload_shared:
  rows_step_contract_with_shape ShapeO2 o2_fn_row 26 rp (CFP_Simple VP_LowerDload)
Proof
  simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  mp_tac (Q.SPECL [`26`, `rp`, `observed`, `s`, `fn`, `out`,
    `CFP_Simple VP_LowerDload`] o2_walk_first_repeat_facts) >>
  simp[o2_fn_passes_def] >> strip_tac >>
  drule_all o2_walk_cert_lower_dload >> strip_tac >>
  drule_all walk_cert_structural >> strip_tac >>
  `MEM (CFP_Simple VP_LowerDload) o2_fn_passes` by simp[o2_fn_passes_def] >>
  drule_all_then assume_tac o2_walk_step_memtop_absent >>
  drule_then strip_assume_tac lower_dload_step_supply >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, ir_supply_covers_unit_member, lookup_unique_function_member] >>
  `pre_fmp_syntax_ok fn /\ all_reachable fn /\ wf_ssa fn` by fs[o2_fn_row_def] >>
  `all_reachable out.fpo_function` by
    (drule lower_dload_function_supply_labels >> strip_tac >>
     drule_then assume_tac lower_dload_function_supply_cfg_edge >>
     irule cfg_preserves_all_reachable >> qexists_tac `fn` >> simp[]) >>
  drule_all_then assume_tac lower_dload_function_supply_pre_fmp_syntax_ok >>
  drule_all_then assume_tac (SPEC_ALL o2_lower_dload_wf_ssa) >>
  `EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn)` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  `EVERY (\i. i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l])
    (fn_insts fn)` by fs[o2_fn_row_def] >>
  `EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
    (fn_insts out.fpo_function)` by
    (simp[EVERY_MEM] >> qx_gen_tac `j` >> disch_tac >>
     drule_all lower_dload_function_supply_member >> strip_tac >>
     rename1 `lower_dload_inst_supply u src = (ys,v)` >>
     `inst_wf src` by
       (fs[o1_fn_shape_at_def, fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >>
        metis_tac[]) >>
     drule_all lower_dload_inst_supply_no_dload >> simp[EVERY_MEM]) >>
  drule_all_then mp_tac o2_lower_dload_no_label_second_add >>
  simp[o2_fn_row_def]
QED

Theorem o2_walk_lower_dload_linear:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 26 rp (CFP_Simple VP_LowerDload)
Proof
  irule o2_walk_step_linear >> simp[o2_fn_passes_def, o2_walk_lower_dload_shared]
QED
