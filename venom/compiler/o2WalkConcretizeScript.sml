Theory o2WalkConcretize
Ancestors
  o2WalkCert o2WalkCertIntro o2WalkSsaOutputs o2PassContract o1PassContract
  concretizeStepStructure concretizeStepRetpc concretizeStepShape o2WalkSameBlocks
  concretizeStageShape concretizeMemLocDefs o2UnitShapeDefs unitShapeDefs
  venomWf venomInst venomPassDispatcher irSupply passSharedDefs rtaSupplyProofs
  unitLabelMapIdentity stackPlanTypes icfOutputsSingle list pred_set finite_map

Theorem concretize_positions_instruction[local]:
  walk_cert_inst sh ctx fn s i ==>
  walk_cert_inst sh ctx fn s (concretize_inst_with_positions p i)
Proof
  Cases_on `i.inst_opcode = ALLOCA` >-
    (simp_tac bool_ss [concretize_inst_with_positions_def] >>
     rpt CASE_TAC >> Cases_on `sh` >>
     simp_tac bool_ss [walk_cert_inst_def] >> strip_tac >>
     simp[mk_assign_inst_def, mk_nop_inst_def, inst_label_refs_ok_at_def,
          inst_wf_def, is_param_opcode_def, inst_shape_ok_at_def, inst_shape_ok_def,
          is_read0_opcode_def] >>
     simp[Once o2_label_positions_ok_def] >>
     simp[Once label_positions_ok_def, is_label_operand_def]) >>
  simp[concretize_positions_unchanged]
QED

Theorem concretize_positions_vars[local]:
  MEM v (inst_ir_vars (concretize_inst_with_positions p i)) ==> MEM v (inst_ir_vars i)
Proof
  simp[inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var] >>
  strip_tac
  >- (pop_assum mp_tac >> simp_tac bool_ss [concretize_inst_with_positions_def] >>
      rpt CASE_TAC >> gvs[mk_assign_inst_def, mk_nop_inst_def]) >>
  drule concretize_positions_var_operand >> strip_tac >> fs[]
QED

Theorem concretize_retpc_opaque_same_blocks[local]:
  h.fn_blocks = g.fn_blocks ==>
  (retpc_shape_ok h <=> retpc_shape_ok g) /\ (opaque_use_ok h <=> opaque_use_ok g)
Proof
  strip_tac >>
  `fn_insts h = fn_insts g` by simp[fn_insts_def] >>
  `fn_insts (reachable_fn h) = fn_insts (reachable_fn g)` by
    (drule reachable_fn_same_blocks >> simp[fn_insts_def]) >>
  `!x. retpc_var h x <=> retpc_var g x` by
    metis_tac[retpc_var_def, copy_phi_var_same_insts] >>
  `!x. retpc_var (reachable_fn h) x <=> retpc_var (reachable_fn g) x` by
    metis_tac[retpc_var_def, copy_phi_var_same_insts] >>
  asm_simp_tac bool_ss [retpc_shape_ok_def, opaque_use_ok_def]
QED

Theorem concretize_positions_walk_cert[local]:
  o1_fn_shape_at sh ctx fn /\ ir_supply_inst_ok s /\
  out.fpo_function.fn_blocks = (concretize_function_with_positions p fn).fn_blocks /\
  out.fpo_label_map = [] /\ out.fpo_supply = s ==>
  walk_cert sh "formal_var_" ctx s fn out /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts out.fpo_function) /\
  (!i v. MEM i (fn_insts out.fpo_function) /\ i.inst_opcode = DALLOCA /\
         MEM v i.inst_outputs ==>
         ~gas_var out.fpo_function v /\ ~retpc_var out.fpo_function v)
Proof
  strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\ first_block_no_phi fn` by
    (Cases_on `sh` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  qabbrev_tac `g = concretize_function_with_positions p fn` >>
  `wf_function g /\ first_block_no_phi g /\ fn_labels g = fn_labels fn` by
    metis_tac[concretize_positions_preserves_wf, concretize_positions_first_block,
              concretize_positions_labels] >>
  `!a b. fn_cfg_edge g a b ==> fn_cfg_edge fn a b` by
    (fs[wf_function_def] >> metis_tac[EVERY_MEM, concretize_positions_cfg_edge]) >>
  `(retpc_shape_ok fn /\ opaque_use_ok fn ==> retpc_shape_ok g /\ opaque_use_ok g)` by
    metis_tac[concretize_positions_retpc_shape, concretize_positions_opaque_use] >>
  `EVERY (walk_cert_inst sh ctx fn s) (fn_insts g)` by
    (qunabbrev_tac `g` >>
     irule concretize_positions_every >>
     simp[concretize_positions_instruction, walk_cert_insts_self]) >>
  `!v. MEM v (fn_ir_vars g) ==> MEM v (fn_ir_vars fn)` by
    (simp_tac bool_ss [fn_ir_vars_member] >> rpt strip_tac >>
     `?old. MEM old (fn_insts fn) /\ inst = concretize_inst_with_positions p old` by
       metis_tac[fn_insts_MEM, concretize_positions_fn_preimage] >>
     `MEM v (inst_ir_vars old)` by
       (irule concretize_positions_vars >> qexists_tac `p` >> fs[inst_ir_vars_def]) >>
     fs[inst_ir_vars_def] >> metis_tac[fn_insts_MEM]) >>
  `fn_insts out.fpo_function = fn_insts g` by simp[Abbr `g`, fn_insts_def] >>
  `EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts out.fpo_function)` by
    simp[Abbr `g`, concretize_positions_no_alloca] >>
  `!i v. MEM i (fn_insts out.fpo_function) /\ i.inst_opcode = DALLOCA /\
      MEM v i.inst_outputs ==> ~gas_var out.fpo_function v /\ ~retpc_var out.fpo_function v` by
    (`!i v. MEM i (fn_insts g) /\ i.inst_opcode = DALLOCA /\
       MEM v i.inst_outputs ==> ~gas_var g v /\ ~retpc_var g v` by
       (simp[Abbr `g`] >> match_mp_tac concretize_positions_dalloca >>
        Cases_on `sh` >> fs[o1_fn_shape_at_def, o1_fn_shape_def] >> metis_tac[]) >>
     metis_tac[copy_phi_var_same_insts, gas_var_def, retpc_var_def]) >>
  drule concretize_retpc_opaque_same_blocks >> strip_tac >>
  simp_tac bool_ss [walk_cert_def, LET_THM, GSYM fn_labels_def] >>
  fs[fn_labels_def, fn_cfg_edge_def, fn_inst_ids_distinct_def, first_block_no_phi_def,
     wf_function_def, fn_insts_def, fn_ir_vars_def, EVERY_MEM] >> metis_tac[]
QED

Theorem walk_cert_concretize_nonopaque:
  fn_pass_step rp (CFP_Simple VP_ConcretizeMemLoc) observed s fn out /\
  o1_ctx_shape_at sh observed.cu_context /\ ir_supply_inst_ok s ==>
  walk_cert sh "formal_var_" observed.cu_context s fn out /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts out.fpo_function) /\
  (!i v. MEM i (fn_insts out.fpo_function) /\ i.inst_opcode = DALLOCA /\
         MEM v i.inst_outputs ==>
         ~gas_var out.fpo_function v /\ ~retpc_var out.fpo_function v)
Proof
  strip_tac >>
  `o1_fn_shape_at sh observed.cu_context fn` by metis_tac[walk_step_input_shape] >>
  `concretize_function_fuel_in_context (concretize_memloc_fuel fn)
      observed.cu_context observed.cu_context.ctx_global_reserved fn =
    SOME out.fpo_function /\ out.fpo_label_map = [] /\ out.fpo_supply = s` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     simp[fn_pass_step_def, execute_configured_fn_pass_concretize] >>
     Cases_on `concretize_function_fuel_in_context (concretize_memloc_fuel fn)
       observed.cu_context observed.cu_context.ctx_global_reserved fn` >>
     simp[] >> strip_tac >> gvs[]) >>
  Cases_on `fn.fn_eom`
  >- (
    drule_all concretize_function_fresh_positions >> strip_tac >>
    irule concretize_positions_walk_cert >> asm_simp_tac bool_ss [] >>
    qexists_tac `layout.cl_positions` >>
    Cases_on `observed.cu_context.ctx_entry = SOME fn.fn_name` >>
    fs[apply_context_concretize_layout_def, apply_concretize_layout_def]) >>
  `out.fpo_function = fn` by
    (gvs[concretize_function_fuel_in_context_def, fn_has_static_layout_def, AllCaseEqs()]) >>
  `wf_function fn /\ first_block_no_phi fn` by
    (Cases_on `sh` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  `EVERY (walk_cert_inst sh observed.cu_context fn s) (fn_insts fn)` by
    metis_tac[walk_cert_insts_self] >>
  gvs[concretize_function_fuel_in_context_def, fn_has_static_layout_def, AllCaseEqs()] >>
  simp[walk_cert_def] >> Cases_on `sh` >>
  fs[o1_fn_shape_at_def, o1_fn_shape_def, wf_function_def, fn_has_alloca_def,
     EXISTS_MEM, EVERY_MEM] >>
  metis_tac[CONJUNCT1 is_alloca_op_def]
QED

Theorem walk_cert_concretize:
  fn_pass_step rp (CFP_Simple VP_ConcretizeMemLoc) observed s fn out /\
  o1_ctx_shape_at sh observed.cu_context /\ ir_supply_inst_ok s /\ ssa_form fn ==>
  walk_cert sh "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  strip_tac >> conj_tac
  >- metis_tac[walk_cert_concretize_nonopaque] >>
  metis_tac[concretize_step_ssa_form, ssa_form_icf_outputs_single_def]
QED
