Theory o2WalkLowerDload
Ancestors
  o2WalkCert o2WalkCertIntro o2WalkSsaOutputs o2FnRowCheck
  o1ContractLowerDload lowerDloadDefs lowerDloadSupplyProofs
  o2PassContract o1PassContract venomPassDispatcher venomFnScheduleRunnerProps
  o2UnitShapeDefs o2UnitShapeProps unitShapeDefs venomWf venomInst
  irSupply dretDesugarDefs icfOutputsSingle unitLabelMapIdentity list rich_list
  fmpStepStructural fmpStepBridge rtaSupplyProofs venomFnScheduleRunner

Theorem lower_dload_inst_supply_var_prefix[local]:
  lower_dload_inst_supply s i = (xs,t) /\ MEM j xs /\ MEM v (inst_ir_vars j) ==>
  MEM v (inst_ir_vars i) \/ isPREFIX "formal_var_" v
Proof
  Cases_on `i.inst_opcode = DLOAD` >>
  Cases_on `i.inst_opcode = DLOADBYTES` >>
  simp_tac bool_ss [lower_dload_inst_supply_def, LET_THM] >>
  rpt CASE_TAC >> strip_tac >> gvs[inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var, Excl "isPREFIX"] >>
  imp_res_tac fresh_ir_var_contract >> gvs[IS_PREFIX_APPEND, Excl "isPREFIX"]
QED

Theorem lower_dload_supply_prefix[local]:
  lower_dload_function_supply s fn = (g,t) /\ MEM v (fn_ir_vars g) ==>
  MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v
Proof
  strip_tac >>
  `?j. MEM j (fn_insts g) /\ MEM v (inst_ir_vars j)` by
    (fs[fn_ir_vars_member] >> metis_tac[fn_insts_MEM, inst_ir_vars_def, MEM_APPEND]) >>
  drule_all lower_dload_function_supply_member >> strip_tac >>
  drule_all lower_dload_inst_supply_var_prefix >>
  simp_tac bool_ss [fn_ir_vars_member] >>
  metis_tac[fn_insts_MEM, inst_ir_vars_def, MEM_APPEND]
QED

Theorem lower_dload_walk_instructions[local]:
  lower_dload_function_supply s fn = (g,t) /\ o1_fn_shape_at sh ctx fn /\
  (!i. MEM i (fn_insts g) ==>
       MEM i.inst_id (fn_ir_inst_ids fn) \/ ~MEM i.inst_id s.irs_used_inst_ids) ==>
  EVERY (walk_cert_inst sh ctx fn s) (fn_insts g)
Proof
  strip_tac >>
  `fn_labels g = fn_labels fn` by metis_tac[lower_dload_function_supply_labels] >>
  `fn_inst_wf fn /\ fn_label_refs_ok_at sh fn /\ fn_invoke_ok (ctx_fn_names ctx) fn /\
   no_dret fn /\ (ctx.ctx_entry = SOME fn.fn_name ==>
     entry_fn_no_params fn /\ entry_fn_no_return fn) /\
   (ctx.ctx_entry <> SOME fn.fn_name ==> EVERY (\i. ~MEM i.inst_opcode [STOP; RETURN]) (fn_insts fn)) /\
   EVERY (inst_shape_ok_at sh) (fn_insts fn)` by
    (Cases_on `sh` >>
     fs[o1_fn_shape_at_def, o1_fn_shape_def, fn_shape_ok_at_def, fn_shape_ok_def] >>
     metis_tac[fn_label_refs_ok_at_o1, inst_shape_ok_at_o1]) >>
  `fn_inst_wf g /\ fn_label_refs_ok_at sh g /\ fn_invoke_ok (ctx_fn_names ctx) g` by
    metis_tac[lower_dload_function_supply_inst_wf, lower_dload_function_supply_label_refs_at,
              lower_dload_function_supply_invoke_ok] >>
  `EVERY (inst_shape_ok_at sh) (fn_insts g)` by
    (irule lower_dload_function_supply_every >>
     metis_tac[lower_dload_inst_supply_shape_at]) >>
  `ctx.ctx_entry = SOME fn.fn_name ==> entry_fn_no_params g /\ entry_fn_no_return g` by
    metis_tac[lower_dload_function_supply_entry_no_params,
              lower_dload_function_supply_entry_no_return] >>
  `ctx.ctx_entry <> SOME fn.fn_name ==> EVERY (\i. ~MEM i.inst_opcode [STOP; RETURN]) (fn_insts g)` by
    (strip_tac >> irule lower_dload_function_supply_no_returns >> simp[] >> qexistsl [`fn`,`s`,`t`] >> gvs[]) >>
  `no_dret g` by
    (fs[no_dret_def, EVERY_MEM] >>
     metis_tac[lower_dload_function_supply_control, is_terminator_def]) >>
  Cases_on `sh` >>
  fs[fn_inst_wf_fn_insts, fn_invoke_ok_def, fn_label_refs_ok_at_def, fn_label_refs_ok_def,
     no_dret_def, entry_fn_no_return_def, entry_fn_no_params_def, EVERY_MEM] >>
  simp[walk_cert_inst_def, inst_label_refs_ok_at_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem walk_cert_lower_dload_nonopaque:
  fn_pass_step rp (CFP_Simple VP_LowerDload) obs s fn out /\
  o1_ctx_shape_at sh obs.cu_context /\ ir_supply_inst_ok s ==>
  walk_cert sh "formal_var_" obs.cu_context s fn out /\
  (!i v. MEM i (fn_insts out.fpo_function) /\ i.inst_opcode = DALLOCA /\
         MEM v i.inst_outputs ==>
         ~gas_var out.fpo_function v /\ ~retpc_var out.fpo_function v)
Proof
  strip_tac >> drule_all_then assume_tac walk_step_input_shape >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, lookup_unique_function_member, ir_supply_covers_unit_member] >>
  `wf_function fn /\ first_block_no_phi fn` by
    (Cases_on `sh` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  `?t. lower_dload_function_supply s fn = (out.fpo_function,t) /\
       out.fpo_label_map = [] /\
       out.fpo_supply.irs_used_inst_ids = t.irs_used_inst_ids /\
       out.fpo_supply.irs_next_inst = t.irs_next_inst` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     simp[fn_pass_step_def, execute_configured_fn_pass_lower_dload, AllCaseEqs()] >>
     rpt strip_tac >> gvs[] >> Cases_on `MEM "code_end" s''.irs_used_labels` >> simp[]) >>
  `!i v. MEM i (fn_insts out.fpo_function) /\ i.inst_opcode = DALLOCA /\
         MEM v i.inst_outputs ==>
         ~gas_var out.fpo_function v /\ ~retpc_var out.fpo_function v` by
    (`!i v. MEM i (fn_insts fn) /\ i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs ==>
           ~gas_var fn v /\ ~retpc_var fn v` by
       (Cases_on `sh` >> fs[o1_fn_shape_at_def, o1_fn_shape_def] >> metis_tac[]) >>
     rpt gen_tac >> strip_tac >>
     drule_all lower_dload_function_supply_member >> strip_tac >>
     drule_all lower_dload_inst_supply_kept_dalloca >> strip_tac >> gvs[] >>
     `!x. gas_var out.fpo_function x ==> gas_var fn x` by
       (simp[gas_var_def] >> metis_tac[lower_dload_function_supply_copy_phi, MEM]) >>
     `!x. retpc_var out.fpo_function x ==> retpc_var fn x` by
       (simp[retpc_var_def] >> metis_tac[lower_dload_function_supply_copy_phi, MEM]) >>
     metis_tac[]) >>
  `ld_ids_supply_ok s (fn_ir_inst_ids fn) (fn_ir_inst_ids out.fpo_function) t` by
    (irule lower_dload_function_supply_contract >>
     fs[wf_function_def, fn_inst_ids_distinct_def, ir_supply_covers_fn_def,
        list_subset_def, fn_ir_inst_ids_def, lambdify block_ir_inst_ids_def]) >>
  `!i. MEM i (fn_insts out.fpo_function) ==>
       MEM i.inst_id (fn_ir_inst_ids fn) \/ ~MEM i.inst_id s.irs_used_inst_ids` by
    (fs[ld_ids_supply_ok_def, fn_ir_inst_ids_def, GSYM fn_insts_blocks_inst_ids,
        GSYM fn_insts_def, MEM_MAP] >> metis_tac[]) >>
  drule_all_then assume_tac lower_dload_walk_instructions >>
  `wf_function out.fpo_function /\ first_block_no_phi out.fpo_function` by
    metis_tac[lower_dload_function_supply_wf_function, lower_dload_function_supply_first_no_phi,
              wf_function_def, fn_has_entry_def] >>
  simp_tac bool_ss [walk_cert_def, LET_THM, GSYM fn_labels_def] >>
  fs[wf_function_def, ld_ids_supply_ok_def, ld_supply_extends_def, ir_supply_inst_ok_def,
     EVERY_MEM, Excl "isPREFIX"] >>
  metis_tac[lower_dload_function_supply_labels, lower_dload_function_supply_cfg_edge,
            lower_dload_function_supply_opaque_use, lower_dload_function_supply_retpc_shape_ok,
            lower_dload_supply_prefix]
QED

Theorem walk_cert_lower_dload:
  fn_pass_step rp (CFP_Simple VP_LowerDload) obs s fn out /\
  o1_ctx_shape_at sh obs.cu_context /\ ir_supply_inst_ok s ==>
  walk_cert sh "formal_var_" obs.cu_context s fn out
Proof
  metis_tac[walk_cert_lower_dload_nonopaque]
QED

Theorem o2_walk_cert_lower_dload:
  fn_pass_step rp (CFP_Simple VP_LowerDload) obs s fn out /\
  o1_ctx_shape_at ShapeO2 obs.cu_context /\ ir_supply_inst_ok s /\ o2_fn_row 26 fn ==>
  walk_cert ShapeO2 "formal_var_" obs.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  strip_tac >> conj_tac >- metis_tac[walk_cert_lower_dload] >>
  `ssa_form fn` by fs[o2_fn_row_def, wf_ssa_def] >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, lookup_unique_function_member, ir_supply_covers_unit_member] >>
  irule ssa_form_icf_outputs_single_def >>
  qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
  simp[fn_pass_step_def, execute_configured_fn_pass_lower_dload, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >> metis_tac[lower_dload_function_supply_ssa_form]
QED
