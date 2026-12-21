Theory o2WalkCfgNorm
Ancestors
  o2FnRowCheck o2PassContract o1PassContract o1ContractCfgNormStep
  cfgNormSupplyCritical cfgNormSupplySim cfgNormSupplyProofs cfgNormDefs
  cfgTransform venomInst venomWf irSupply unitLabelMapIdentity
  unitShapeDefs venomPassDispatcher venomFnScheduleRunner
  venomFnScheduleRunnerProps fmpStepBridge dretDesugarDefs relation list

Theorem subst_terminator_o2_refs[local]:
  EVERY (\i. i.inst_opcode <> INVOKE ==>
    !l. MEM (Label l) i.inst_operands ==> P l \/ fn_data_label_operand i l)
    bb.bb_instructions /\ P new ==>
  EVERY (\i. i.inst_opcode <> INVOKE ==>
    !l. MEM (Label l) i.inst_operands ==> P l \/ fn_data_label_operand i l)
    (subst_label_terminator old new bb).bb_instructions
Proof
  simp[subst_label_terminator_def] >>
  pure_rewrite_tac[EVERY_MAP, EVERY_MEM] >>
  rpt strip_tac >> Cases_on `is_terminator e.inst_opcode`
  >- (gvs[subst_label_inst_def] >>
      disch_tac >> qx_gen_tac `l` >> disch_tac >> disj1_tac >>
      `~fn_data_label_operand e l` by
        (simp[fn_data_label_operand_def] >> metis_tac[is_terminator_def]) >>
      drule supply_subst_label_ops_label_origin >> metis_tac[]) >>
  gvs[] >> metis_tac[]
QED

Theorem update_phis_o2_refs[local]:
  EVERY (\i. i.inst_opcode <> INVOKE ==>
    !l. MEM (Label l) i.inst_operands ==> P l \/ fn_data_label_operand i l)
    bb.bb_instructions /\ P new ==>
  EVERY (\i. i.inst_opcode <> INVOKE ==>
    !l. MEM (Label l) i.inst_operands ==> P l \/ fn_data_label_operand i l)
    (update_phis_for_split old new repls bb).bb_instructions
Proof
  simp[update_phis_for_split_def] >>
  pure_rewrite_tac[EVERY_MAP, EVERY_MEM] >>
  rpt strip_tac >> Cases_on `e.inst_opcode = PHI`
  >- (first_x_assum (qspec_then `e` mp_tac) >>
      simp[fn_data_label_operand_def] >> rpt strip_tac >>
      drule supply_update_phi_ops_label_origin >> metis_tac[]) >>
  gvs[] >> metis_tac[]
QED

Theorem insert_split_supply_o2_refs[local]:
  wf_function f /\ ir_supply_covers_fn s f /\ ir_supply_inst_ok s /\
  MEM pred f.fn_blocks /\ MEM target f.fn_blocks /\
  fn_label_refs_ok_at ShapeO2 f /\
  insert_split_supply s f pred target = (g,t) ==>
  fn_label_refs_ok_at ShapeO2 g
Proof
  strip_tac >> drule insert_split_supply_labels >> strip_tac >>
  `MEM target.bb_label (fn_labels g)` by
    (simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `MEM split_bb.bb_label (fn_labels g)` by simp[] >>
  simp[fn_label_refs_ok_at_def, fn_insts_MEM] >> rpt strip_tac >>
  drule_all insert_split_supply_block_cases >> strip_tac
  >- (gvs[] >>
      mp_tac (Q.INST [`P` |-> `\l. MEM l (fn_labels g)`,
        `split` |-> `bb`, `s'` |-> `t`] supply_split_label_refs) >>
      simp[EVERY_MEM] >> metis_tac[]) >>
  gvs[] >>
  `MEM split_bb.bb_label (fn_labels g)` by simp[] >>
  `EVERY (\i. i.inst_opcode <> INVOKE ==>
     !l. MEM (Label l) i.inst_operands ==>
       (MEM l (fn_labels g) \/ reserved_label l) \/ fn_data_label_operand i l)
     bb'.bb_instructions` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     fs[fn_label_refs_ok_at_def, fn_insts_MEM] >> metis_tac[]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE ==>
      !l. MEM (Label l) i.inst_operands ==>
        (MEM l (fn_labels g) \/ reserved_label l) \/ fn_data_label_operand i l)
      (supply_block_image pred target split_bb repls bb').bb_instructions` by
    (simp_tac bool_ss [supply_block_image_def] >> rpt IF_CASES_TAC >>
     metis_tac[BETA_RULE (Q.INST [`P` |-> `\l. MEM l (fn_labels g) \/ reserved_label l`]
                 subst_terminator_o2_refs),
               BETA_RULE (Q.INST [`P` |-> `\l. MEM l (fn_labels g) \/ reserved_label l`]
                 update_phis_o2_refs)]) >>
  fs[EVERY_MEM] >>
  qpat_x_assum `!i. MEM i (supply_block_image _ _ _ _ _).bb_instructions ==> _`
    (qspec_then `inst` mp_tac) >> simp[] >>
  disch_then (qspec_then `l` mp_tac) >> simp[] >> metis_tac[]
QED

Theorem insert_split_supply_o2_fn_shape[local]:
  o1_fn_shape_at ShapeO2 ctx f /\ ir_supply_covers_fn s f /\ ir_supply_inst_ok s /\
  MEM pred f.fn_blocks /\ MEM target f.fn_blocks /\ 1 < num_succs pred /\
  fn_cfg_edge f pred.bb_label target.bb_label /\
  insert_split_supply s f pred target = (g,t) ==>
  o1_fn_shape_at ShapeO2 ctx g
Proof
  strip_tac >>
  `wf_function f /\ fn_inst_wf f` by fs[o1_fn_shape_at_def] >>
  `g.fn_name = f.fn_name` by metis_tac[insert_split_supply_name] >>
  `!P. P ASSIGN /\ P JMP /\ EVERY (\i. P i.inst_opcode) (fn_insts f) ==>
       EVERY (\i. P i.inst_opcode) (fn_insts g)` by
    (rpt strip_tac >> irule insert_split_supply_opcode_property >> metis_tac[]) >>
  gvs[o1_fn_shape_at_def] >> rpt conj_tac
  >- metis_tac[insert_split_supply_wf_function]
  >- metis_tac[insert_split_supply_fn_inst_wf]
  >- metis_tac[insert_split_supply_fn_shape_ok_at]
  >- metis_tac[insert_split_supply_first_block_no_preds]
  >- metis_tac[insert_split_supply_first_block_no_phi]
  >- metis_tac[insert_split_supply_fn_invoke_ok]
  >- metis_tac[insert_split_supply_o2_refs]
  >- (`EVERY (\i. i.inst_opcode <> DRET) (fn_insts g)` suffices_by
        simp[no_dret_def, EVERY_MEM] >>
      first_x_assum ho_match_mp_tac >> gvs[no_dret_def, EVERY_MEM])
  >- (match_mp_tac (Q.INST [`fn` |-> `f`, `s'` |-> `t`]
        insert_split_supply_dalloca_opaque) >> simp[] >> first_assum ACCEPT_TAC)
  >- (strip_tac >> gvs[entry_fn_no_return_def, entry_fn_no_params_def] >>
      first_x_assum ho_match_mp_tac >> simp[is_param_opcode_def]) >>
  strip_tac >> first_x_assum ho_match_mp_tac >> simp[]
QED

Theorem cfg_norm_supply_o2_shape_and_names[local]:
  o1_fn_shape_at ShapeO2 ctx f /\ wf_ssa f /\
  ir_supply_covers_fn s f /\ ir_supply_inst_ok s /\
  cfg_norm_function_supply s f = SOME (g,rels,t) ==>
  o1_fn_shape_at ShapeO2 ctx g /\ fresh_names_ok s f g /\ ir_supply_inst_ok t
Proof
  strip_tac >>
  `supply_norm_inv s f` by fs[supply_norm_inv_def, o1_fn_shape_at_def] >>
  `RTC cfg_norm_split_step (s,f) (t,g)` by
    (fs[cfg_norm_function_supply_def] >> metis_tac[cfg_norm_iter_supply_steps]) >>
  mp_tac (Q.INST [`P` |-> `\u h. o1_fn_shape_at ShapeO2 ctx h /\
    ir_supply_covers_fn u h /\ ir_supply_inst_ok u /\
    cfg_supply_extends s u /\ fresh_names_ok s f h`] cfg_norm_split_steps_invariant) >>
  BETA_TAC >> impl_tac
  >- (rpt gen_tac >> strip_tac >>
      rename1 `insert_split_supply u h pred target = (j,v)` >>
      `wf_function h` by fs[o1_fn_shape_at_def] >>
      drule_all insert_split_supply_o2_fn_shape >> strip_tac >>
      drule_all insert_split_supply_ir_covered >> strip_tac >>
      drule_all insert_split_supply_contract >> strip_tac >>
      fs[cfg_fn_supply_contract_def] >> simp[] >>
      metis_tac[insert_split_supply_fresh_names, cfg_supply_extends_trans,
                supply_fresh_names_trans]) >>
  disch_then (qspecl_then [`s`,`f`,`t`,`g`] mp_tac) >>
  simp[cfg_supply_extends_refl, fresh_names_ok_def]
QED

Theorem o2_cfg_norm_structural:
  fn_pass_step rpolicy (CFP_Simple VP_CFGNormalization) observed s f out /\
  o1_fn_shape_at ShapeO2 observed.cu_context f /\ ir_supply_inst_ok s /\
  o2_fn_row 59 f ==>
  o1_fn_shape_at ShapeO2 observed.cu_context out.fpo_function /\
  fresh_names_ok s f out.fpo_function /\
  label_map_sources_ok f out.fpo_function out.fpo_label_map /\
  ir_supply_inst_ok out.fpo_supply
Proof
  strip_tac >>
  `ir_supply_covers_fn s f` by
    metis_tac[fn_pass_step_def, lookup_unique_function_member, ir_supply_covers_unit_member] >>
  `cfg_norm_function_supply s f =
     SOME (out.fpo_function,out.fpo_data_relabels,out.fpo_supply) /\
   out.fpo_label_map = []` by
    (gvs[fn_pass_step_def, AllCaseEqs()] >> simp[]) >>
  `wf_ssa f` by fs[o2_fn_row_def] >>
  drule_all cfg_norm_supply_o2_shape_and_names >> simp[label_map_sources_ok_def]
QED
