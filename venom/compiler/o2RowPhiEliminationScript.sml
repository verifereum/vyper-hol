Theory o2RowPhiElimination
Ancestors
  o2WalkFirstRepeat
  o2FnRowCheck o2PassContract o1PassContract o2UnitShapeDefs
  venomPassSchedule venomPassDispatcher venomInst venomWf
  o2RowPreFmp o2RowPseudos o2ScfgDjumpSccpRow
  phiElimCorrectness phiElimReachability phiSsa phiCopyRegion
  phiTransform phiOrigins phiDefs unitShapeDefs irSupplyFreshProps irSupply list

Triviality phi_output_instruction:
  MEM i (fn_insts (phiTransform$transform_function f)) ==>
  MEM i (fn_insts f) \/
  ?src v. MEM src (fn_insts f) /\
    phi_single_origin (dfg_build_function f) src = SOME v /\
    i = src with <| inst_opcode := ASSIGN; inst_operands := [Var v] |>
Proof
  strip_tac >> drule phi_transform_function_inst_mem >> strip_tac >> gvs[] >>
  Cases_on `phi_single_origin (dfg_build_function f) src` >>
  simp[phiTransformTheory.transform_inst_def] >> metis_tac[]
QED

Theorem o2_phi_elim_preserves_no_alloca:
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> ALLOCA)
    (fn_insts (phiTransform$transform_function f))
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule phi_output_instruction >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem o2_phi_elim_preserves_no_label_second_add:
  EVERY (\i. i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l])
    (fn_insts f) ==>
  EVERY (\i. i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l])
    (fn_insts (phiTransform$transform_function f))
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule phi_output_instruction >> strip_tac >> gvs[] >> metis_tac[]
QED

Triviality phi_root_in_fn_vars:
  wf_function f /\ wf_ssa f /\ first_block_no_phi f /\
  MEM src (fn_insts f) /\ phi_single_origin (dfg_build_function f) src = SOME v ==>
  MEM v (fn_ir_vars f)
Proof
  simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> rpt strip_tac >>
  `src.inst_opcode = PHI` by metis_tac[phi_single_origin_is_phi, is_phi_inst_def] >>
  `fn_reachable f bb.bb_label` by metis_tac[phi_single_origin_reachable] >>
  drule_all_then strip_assume_tac
    (SIMP_RULE (srw_ss()) [GSYM first_block_no_phi_def]
      phi_single_origin_strict_dominance) >>
  simp[fn_ir_vars_def, blocks_ir_vars_flat, MEM_FLAT, MEM_MAP,
       MEM_fn_insts_blocks_iff, inst_ir_vars_def] >>
  qexists_tac `di.inst_outputs ++ inst_uses di` >> simp[] >> metis_tac[]
QED

Triviality phi_no_alloca_names:
  wf_function f /\ wf_ssa f /\ first_block_no_phi f /\
  EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars f) ==>
  EVERY (\v. ~isPREFIX "alloca_" v)
    (fn_ir_vars (phiTransform$transform_function f))
Proof
  simp[fn_ir_vars_def, blocks_ir_vars_flat, GSYM fn_insts_def,
       EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> drule phi_output_instruction >> strip_tac
  >- metis_tac[] >>
  gvs[inst_ir_vars_def, inst_uses_def, operand_vars_def, operand_var_def]
  >- metis_tac[] >>
  drule_all phi_root_in_fn_vars >>
  simp[fn_ir_vars_def, blocks_ir_vars_flat, GSYM fn_insts_def,
       MEM_FLAT, MEM_MAP, PULL_EXISTS, inst_ir_vars_def, inst_uses_def] >>
  metis_tac[]
QED

Theorem o2_phi_elimination_row_step:
  !k rp unit s f out.
    MEM k [2; 10; 17; 39; 50] /\
    fn_pass_step rp (CFP_Simple VP_PhiElimination) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    ir_supply_inst_ok s /\ o2_fn_row k f ==>
    o2_fn_row (SUC k) out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`k`, `rp`, `unit`, `s`, `f`, `out`,
    `CFP_Simple VP_PhiElimination`] o2_walk_first_repeat_facts) >>
  impl_tac >- (simp[] >> fs[o2_fn_passes_def] >> gvs[]) >> strip_tac >>
  `out.fpo_function = phiTransform$transform_function f` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
     strip_tac >> gvs[]) >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts out.fpo_function)` by
    (qspecl_then [`MEMTOP`, `CFP_Simple VP_PhiElimination`, `rp`, `unit`,
                 `s`, `f`, `out`] mp_tac o2_fn_pass_preserves_opcode_absence >>
     simp[o2_fn_passes_def] >>
     qpat_x_assum `o2_fn_row k f` mp_tac >> simp[o2_fn_row_def]) >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
   first_block_no_phi f` by fs[o1_fn_shape_at_def] >>
  `wf_ssa f /\ fn_pseudos_prefix f` by
    (fs[MEM, o2_fn_row_def] >> gvs[]) >>
  `wf_ssa out.fpo_function` by metis_tac[phi_elim_preserves_wf_ssa] >>
  `fn_pseudos_prefix out.fpo_function` by simp[phi_elim_preserves_fn_pseudos_prefix] >>
  fs[o2_fn_row_def, MEM] >>
  gvs[] >>
  rpt conj_tac >>
  let
    fun step th =
      qspecl_then [`rp`, `unit`, `s`, `f`, `out`] mp_tac th >> simp[] >> NO_TAC
  in
    FIRST
      [step o2_phi_elimination_pre_fmp_syntax_ok,
       step o2_phi_elimination_no_late_params,
       step o2_phi_elimination_canonical_params,
       drule_all_then ACCEPT_TAC phi_elim_preserves_all_reachable,
       drule_then ACCEPT_TAC o2_phi_elim_preserves_no_alloca,
       drule_then ACCEPT_TAC (SIMP_RULE (srw_ss()) [] o2_phi_elim_preserves_no_label_second_add),
       drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) [] phi_no_alloca_names)]
  end
QED
