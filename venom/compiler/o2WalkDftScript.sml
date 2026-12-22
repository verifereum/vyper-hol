Theory o2WalkDft
Ancestors
  o2WalkCert o2WalkCertIntro o2WalkSsaOutputs o2PassContract o1PassContract
  o2UnitShapeDefs unitShapeDefs o2UnitShapeProps o1DftStep
  dftDefs dftScheduleOrder dftCorrectness dftSsaPreserve dftShape dftStructural
  venomWf venomInst irSupply venomPassDispatcher icfOutputsSingle
  unitLabelMapIdentity rtaSupplyProofs list

Theorem walk_cert_dft:
  fn_pass_step rp (CFP_Simple VP_DFT) observed s fn out /\
  o1_ctx_shape_at sh observed.cu_context /\ ir_supply_inst_ok s /\
  wf_ssa fn /\ fn_pseudos_prefix fn ==>
  walk_cert sh "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  strip_tac >>
  `o1_fn_shape_at sh observed.cu_context fn` by metis_tac[walk_step_input_shape] >>
  `out.fpo_function = dft_fn fn /\ out.fpo_label_map = [] /\ out.fpo_supply = s` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_dft] >>
  `wf_function fn` by (Cases_on `sh` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  `o1_fn_shape_at sh observed.cu_context (dft_fn fn)` by
    metis_tac[dft_shape_o1_fn_at] >>
  `wf_function (dft_fn fn) /\ first_block_no_phi (dft_fn fn) /\
   retpc_shape_ok (dft_fn fn) /\ opaque_use_ok (dft_fn fn)` by
    (Cases_on `sh` >> fs[o1_fn_shape_at_def, o1_fn_shape_def,
      fn_shape_ok_at_def, fn_shape_ok_def]) >>
  `(dft_fn fn).fn_name = fn.fn_name /\ fn_cfg_edge (dft_fn fn) = fn_cfg_edge fn` by
    (drule_all dft_fn_block_rel >> strip_tac >>
     mp_tac (Q.SPECL [`fn`,`(dft_fn fn).fn_blocks`] dft_block_rel_cfg) >>
     asm_simp_tac bool_ss [] >> simp[FUN_EQ_THM, fn_cfg_edge_def]) >>
  `!i. MEM i (fn_insts (dft_fn fn)) ==>
    ?old. MEM old (fn_insts fn) /\
      i.inst_id = old.inst_id /\
      (!v. MEM v (inst_ir_vars i) ==> MEM v (inst_ir_vars old))` by
    (gen_tac >> strip_tac >> drule_all dft_shape_instruction_source_at >> strip_tac >>
     qexists_tac `j` >>
     gvs[flip_operands_inst_id, flip_operands_inst_outputs, inst_ir_vars_def,
         inst_uses_def, MEM_operand_vars_eq_Var, flip_operands_operand_mem]) >>
  `EVERY (walk_cert_inst sh observed.cu_context fn s) (fn_insts (dft_fn fn))` by
    (irule walk_cert_insts_from_shape >>
     simp[fn_labels_def, dft_fn_labels_map] >>
     simp[fn_ir_inst_ids_def, GSYM fn_insts_blocks_inst_ids, GSYM fn_insts_def, MEM_MAP] >>
     metis_tac[]) >>
  `!v. MEM v (fn_ir_vars (dft_fn fn)) ==> MEM v (fn_ir_vars fn)` by
    (simp_tac bool_ss [fn_ir_vars_member] >> rpt strip_tac >>
     `MEM inst (fn_insts (dft_fn fn))` by metis_tac[fn_insts_MEM] >>
     `MEM v (inst_ir_vars inst)` by simp[inst_ir_vars_def] >>
     res_tac >> fs[inst_ir_vars_def] >> metis_tac[fn_insts_MEM]) >>
  `EVERY bb_well_formed (dft_fn fn).fn_blocks /\ fn_inst_ids_distinct (dft_fn fn)` by
    fs[wf_function_def, EVERY_MEM] >>
  `LIST_REL dft_block_rel fn.fn_blocks (dft_fn fn).fn_blocks` by
    metis_tac[dft_fn_block_rel] >>
  `ssa_form (fn with fn_blocks := (dft_fn fn).fn_blocks)` by
    metis_tac[dft_block_rel_ssa_form, wf_ssa_def] >>
  `ssa_form (dft_fn fn)` by fs[ssa_form_def, fn_insts_def] >>
  simp[walk_cert_def, dft_fn_labels_map, ir_supply_inst_ok_def, EVERY_MEM,
       ssa_form_icf_outputs_single_def]
QED
