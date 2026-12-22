Theory o2WalkFmpPrune
Ancestors
  o2WalkCert o2WalkCertIntro o2WalkSsaOutputs o2FnRowCheck o2PassContract o1PassContract
  fmpPruneDefs fmpPruneShape fmpLowerDefs o2UnitShapeDefs unitShapeDefs
  venomWf venomInst venomPassDispatcher irSupply icfOutputsSingle
  rtaSupplyProofs o2UnitShapeProps unitLabelMapIdentity list

Theorem prune_kept_instruction_certificate[local]:
  walk_cert_inst sh ctx fn s i ==>
  walk_cert_inst sh ctx fn s (fmp_prune_kept_inst first n i)
Proof
  strip_tac >> reverse (Cases_on `first /\ i.inst_opcode = RETPC_PARAM`) >>
  asm_simp_tac bool_ss [fmp_prune_kept_inst_def, set_param_index_def] >>
  fs[walk_cert_inst_def] >>
  `inst_shape_ok_at sh (i with inst_operands := [Lit (n2w n)])` by
    (mp_tac (Q.INST [`shape` |-> `sh`, `first` |-> `T`]
       (cj 2 fmp_prune_kept_inst_static_at)) >>
     simp[fmp_prune_kept_inst_def, set_param_index_def]) >>
  Cases_on `sh` >> simp[walk_cert_inst_def, inst_label_refs_ok_at_def, inst_wf_def] >>
  fs[inst_wf_def]
QED

Theorem o2_walk_cert_fmp_prune_row_facts:
  fn_pass_step rp (CFP_Simple VP_FmpPrune) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s /\
  o2_fn_row 55 fn ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function /\ wf_ssa out.fpo_function
Proof
  strip_tac >>
  `wf_ssa fn` by fs[o2_fn_row_def] >>
  `o1_fn_shape_at ShapeO2 observed.cu_context fn` by
    metis_tac[walk_step_input_shape] >>
  `out.fpo_label_map = [] /\ out.fpo_supply = s /\
    fmp_prune_function fn = SOME out.fpo_function` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_def] >>
     simp[fn_pass_output_def, AllCaseEqs()] >> strip_tac >> gvs[]) >>
  qabbrev_tac `dst = out.fpo_function` >>
  `wf_function fn /\ first_block_no_phi fn /\ fn_inst_wf fn /\
    retpc_shape_ok fn /\ opaque_use_ok fn /\
    (!inst x. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
              MEM x inst.inst_outputs ==> ~gas_var fn x /\ ~retpc_var fn x)`
    by (fs[o1_fn_shape_at_def, fn_shape_ok_at_components] >> metis_tac[]) >>
  `EVERY (walk_cert_inst ShapeO2 observed.cu_context fn s) (fn_insts fn)` by
    (irule walk_cert_insts_self >> simp[]) >>
  drule_then strip_assume_tac fmp_prune_function_cases
  >- (fs[walk_cert_def, wf_function_def, LET_THM, EVERY_MEM] >>
      metis_tac[wf_ssa_def, ssa_form_icf_outputs_single_def]) >>
  `dst.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks` by fs[] >>
  qpat_x_assum `dst = _` kall_tac >>
  drule_then (assume_tac o CONJUNCT1) fmp_prune_dead_outputs >>
  drule_all_then strip_assume_tac fmp_prune_delete_geometry >>
  `fn_inst_ids_distinct dst` by fs[wf_function_def] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `first_block_no_phi dst` by
    (Cases_on `fn.fn_blocks` >> gvs[fmp_prune_delete_blocks] >>
     fs[first_block_no_phi_def, fmp_prune_kept_block_def, EVERY_MAP, EVERY_MEM, MEM_MAP,
        MEM_FILTER] >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  mp_tac (Q.INST [`fn'` |-> `dst`] fmp_prune_delete_view_origin) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  `opaque_use_ok dst /\ retpc_shape_ok dst` by
    (mp_tac (Q.INST [`fn'` |-> `dst`] fmp_prune_delete_copy_phi_vars) >>
     asm_simp_tac bool_ss [] >> strip_tac >>
     mp_tac (Q.INST [`fn'` |-> `dst`, `dead_vars` |-> `fmp_prune_chain_vars fn root`,
                     `n` |-> `LENGTH (fn_user_param_insts fn)`] fmp_prune_delete_opaque_shape) >>
     asm_simp_tac bool_ss [] >> impl_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  `!j. MEM j (fn_insts dst) ==>
     ?i first. MEM i (fn_insts fn) /\
       j = fmp_prune_kept_inst first (LENGTH (fn_user_param_insts fn)) i` by
    (qpat_x_assum `!r j. _` (qspec_then `F` mp_tac) >> simp[] >> metis_tac[]) >>
  `EVERY (walk_cert_inst ShapeO2 observed.cu_context fn s) (fn_insts dst)` by
    (fs[EVERY_MEM] >> metis_tac[prune_kept_instruction_certificate]) >>
  `!v. MEM v (fn_ir_vars dst) ==> MEM v (fn_ir_vars fn)` by
    (simp_tac bool_ss [fn_ir_vars_member] >> gen_tac >>
     disch_then (qx_choosel_then [`bb`, `inst`] strip_assume_tac) >>
     `MEM inst (fn_insts dst)` by metis_tac[fn_insts_MEM] >>
     first_x_assum drule >> strip_tac >> gvs[] >>
     `inst_wf i` by metis_tac[fn_insts_MEM, fn_inst_wf_def] >>
     qpat_assum `MEM i (fn_insts fn)` (strip_assume_tac o REWRITE_RULE [fn_insts_MEM]) >>
     rename1 `MEM i src.bb_instructions` >> qexistsl_tac [`src`, `i`] >>
     fs[inst_uses_def, MEM_operand_vars_eq_Var]) >>
  `wf_ssa dst` by metis_tac[fmp_prune_delete_wf_ssa] >>
  `ssa_form dst` by fs[wf_ssa_def] >>
  simp_tac bool_ss [walk_cert_def, LET_THM, GSYM fn_labels_def,
    GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME ``Abbrev (dst = out.fpo_function)``))] >>
  fs[wf_function_def, EVERY_MEM] >>
  metis_tac[ssa_form_icf_outputs_single_def]
QED

Theorem o2_walk_cert_fmp_prune:
  fn_pass_step rp (CFP_Simple VP_FmpPrune) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s /\
  o2_fn_row 55 fn ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  metis_tac[o2_walk_cert_fmp_prune_row_facts]
QED
