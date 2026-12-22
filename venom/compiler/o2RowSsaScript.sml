Theory o2RowSsa
Ancestors
  o2PassContract o1PassContract venomFnScheduleRunner venomPassDispatcher
  venomWfProps venomWf venomInst concretizeStageShape concretizeStepStructure
  cfgReachability cfgWf list finite_map concretizeMemLocDefs
  lowerDloadMakeSsaInput o1ContractLowerDload irSupply

Triviality wf_ssa_from_preserved_phi_paths:
  wf_ssa f /\ wf_function g /\ ssa_form g /\
  all_reachable g /\ fn_defs_reach_uses g /\ fn_cfg_edge g = fn_cfg_edge f /\
  (!bb i. MEM bb g.fn_blocks /\ MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
    ?src. MEM src f.fn_blocks /\ src.bb_label = bb.bb_label /\
          MEM i src.bb_instructions) ==>
  wf_ssa g
Proof
  strip_tac >>
  `!bb. MEM bb g.fn_blocks ==> fn_reachable g bb.bb_label` by
    fs[all_reachable_def, EVERY_MEM] >>
  simp[wf_ssa_def, def_dominates_uses_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `inst.inst_opcode = PHI` >> simp[]
  >- (`?src. MEM src f.fn_blocks /\ src.bb_label = bb.bb_label /\
             MEM inst src.bb_instructions` by metis_tac[] >>
      `phi_edge_uses_wf f src inst` by
        (qpat_x_assum `wf_ssa f` mp_tac >>
         simp[wf_ssa_def, def_dominates_uses_def] >>
         strip_tac >> first_x_assum (qspecl_then [`src`, `inst`] mp_tac) >>
         simp[]) >>
      qpat_x_assum `phi_edge_uses_wf f src inst`
        (strip_assume_tac o REWRITE_RULE [phi_edge_uses_wf_def]) >>
      simp[phi_edge_uses_wf_def] >>
      conj_tac
      >- (qx_gen_tac `pred` >>
          qpat_x_assum `!pred. fn_cfg_edge f pred src.bb_label <=> _`
            (qspec_then `pred` mp_tac) >>
          simp[]) >>
      rpt gen_tac >> strip_tac >>
      `fn_cfg_edge g pred bb.bb_label` by
        (qpat_x_assum `!pred v. MEM (pred,v) _ ==> _`
           (qspecl_then [`pred`, `v`] mp_tac) >>
         simp[] >> metis_tac[]) >>
      qpat_x_assum `fn_cfg_edge g pred bb.bb_label`
        (strip_assume_tac o REWRITE_RULE [fn_cfg_edge_def]) >>
      rename1 `MEM pred_bb g.fn_blocks` >>
      `fn_cfg_edge f pred bb.bb_label` by
        (qpat_x_assum `fn_cfg_edge g = fn_cfg_edge f` (SUBST1_TAC o SYM) >>
         simp[fn_cfg_edge_def] >> qexists_tac `pred_bb` >> simp[]) >>
      qexists_tac `pred_bb` >> simp[] >>
      irule def_on_all_paths_available >> simp[] >>
      qpat_x_assum `fn_defs_reach_uses g` mp_tac >>
      simp[fn_defs_reach_uses_def] >>
      disch_then (qspecl_then [`bb`, `inst`] mp_tac) >>
      simp[] >> metis_tac[]) >>
  rpt strip_tac >> irule def_on_all_paths_available >> simp[] >>
  qpat_x_assum `fn_defs_reach_uses g` mp_tac >>
  simp[fn_defs_reach_uses_def] >>
  disch_then (qspecl_then [`bb`, `inst`] mp_tac) >> simp[]
QED

Triviality concretize_positions_wf_ssa:
  wf_function f /\ fn_inst_wf f /\ wf_ssa f /\ all_reachable f /\
  (!i. MEM i (fn_insts f) /\ i.inst_opcode = ALLOCA ==>
       IS_SOME (FLOOKUP p (Allocation i.inst_id))) ==>
  wf_ssa (concretize_function_with_positions p f)
Proof
  strip_tac >>
  `EVERY bb_well_formed f.fn_blocks` by fs[wf_function_def, EVERY_MEM] >>
  `fn_cfg_edge (concretize_function_with_positions p f) = fn_cfg_edge f` by
    simp[FUN_EQ_THM, concretize_positions_cfg_edge] >>
  `all_reachable (concretize_function_with_positions p f)` by
    (irule cfg_preserves_all_reachable >> qexists_tac `f` >>
     simp[concretize_positions_entry_label, concretize_positions_labels]) >>
  `fn_defs_reach_uses f` by metis_tac[wf_ssa_defs_reach_uses] >>
  irule wf_ssa_from_preserved_phi_paths >>
  simp[concretize_positions_preserves_wf, concretize_positions_ssa_form,
       REWRITE_RULE [wf_ssa_def] (ASSUME ``wf_ssa f``)] >>
  conj_tac >- (irule concretize_positions_defs_reach_uses >> simp[]) >>
  qexists_tac `f` >> simp[] >>
  simp[concretize_positions_block_provenance, concretize_positions_block_instruction] >>
  rpt strip_tac >>
  gvs[concretize_positions_block_instruction, concretize_positions_phi, concretize_positions_block_label] >>
  metis_tac[]
QED

Triviality wf_ssa_same_blocks:
  a.fn_blocks = b.fn_blocks ==> (wf_ssa a <=> wf_ssa b)
Proof
  strip_tac >>
  `fn_cfg_edge a = fn_cfg_edge b` by simp[FUN_EQ_THM, fn_cfg_edge_def] >>
  `!path. is_fn_path a path <=> is_fn_path b path` by
    (Induct >> simp[is_fn_path_def] >> Cases_on `path` >>
     simp[is_fn_path_def]) >>
  simp[wf_ssa_def, ssa_form_def, fn_insts_def, def_dominates_uses_def,
       phi_edge_uses_wf_def, def_available_at_def, fn_dominates_def,
       fn_reachable_def, fn_entry_label_def, entry_block_def]
QED

Theorem o2_concretize_mem_loc_wf_ssa:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_ConcretizeMemLoc) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    wf_ssa f /\ all_reachable f ==>
    wf_ssa out.fpo_function
Proof
  rpt strip_tac >>
  `concretize_function_fuel_in_context (concretize_memloc_fuel f)
     unit.cu_context unit.cu_context.ctx_global_reserved f = SOME out.fpo_function`
    by (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
        simp[fn_pass_step_def, execute_configured_fn_pass_concretize] >>
        Cases_on `concretize_function_fuel_in_context (concretize_memloc_fuel f)
          unit.cu_context unit.cu_context.ctx_global_reserved f` >>
        simp[] >> strip_tac >> gvs[]) >>
  Cases_on `f.fn_eom`
  >- (drule_all concretize_function_fresh_positions >> strip_tac >>
      `out.fpo_function.fn_blocks =
       (concretize_function_with_positions layout.cl_positions f).fn_blocks`
        by (Cases_on `unit.cu_context.ctx_entry = SOME f.fn_name` >>
            simp[apply_context_concretize_layout_def, apply_concretize_layout_def]) >>
      drule wf_ssa_same_blocks >> disch_then (fn th => simp[th]) >>
      irule concretize_positions_wf_ssa >> fs[o1_fn_shape_at_def]) >>
  qpat_x_assum `concretize_function_fuel_in_context _ _ _ _ = _` mp_tac >>
  simp[concretize_function_fuel_in_context_def, fn_has_static_layout_def] >>
  strip_tac >> gvs[]
QED
Theorem o2_lower_dload_wf_ssa:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_LowerDload) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    wf_ssa f /\ all_reachable f /\ ir_supply_inst_ok s ==>
    wf_ssa out.fpo_function
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac lower_dload_step_supply >>
  fs[o1_fn_shape_at_def] >>
  drule lower_dload_function_supply_labels >> strip_tac >>
  drule_then assume_tac lower_dload_function_supply_cfg_edge >>
  `all_reachable out.fpo_function` by
    (irule cfg_preserves_all_reachable >> qexists_tac `f` >> simp[]) >>
  `wf_function out.fpo_function` by metis_tac[lower_dload_function_supply_wf_function] >>
  `fn_inst_ids_distinct f` by fs[wf_function_def] >>
  `fn_defs_reach_uses f` by metis_tac[wf_ssa_defs_reach_uses] >>
  `fn_defs_reach_uses out.fpo_function` by metis_tac[lower_dload_defs_reach_uses] >>
  `ssa_form f` by fs[wf_ssa_def] >>
  `ssa_form out.fpo_function` by metis_tac[lower_dload_function_supply_ssa_form] >>
  irule wf_ssa_from_preserved_phi_paths >> simp[] >>
  qexists_tac `f` >> simp[] >>
  rpt strip_tac >>
  drule lower_dload_function_supply_retained_location >>
  disch_then (qspecl_then [`bb.bb_label`, `i`] mp_tac) >>
  simp[] >> metis_tac[]
QED
