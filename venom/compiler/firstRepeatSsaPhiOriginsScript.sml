Theory firstRepeatSsaPhiOrigins
Ancestors
  firstRepeatPhi firstRepeatSsaPhiRename firstRepeatPhiOrigins makeSsaOriginInvariant
  makeSsaOriginInsert makeSsaOriginCleanup makeSsaCurrentPlacementCut
  makeSsaCurrentProps makeSsaCurrentSingleNonphiDef makeSsaOrder makeSsaDefs irSupply o2UnitShapeDefs unitShapeDefs
  o1PassContract cfgWf venomWf venomInst list combin alist

Definition phi_operand_source_ok_def:
  phi_operand_source_ok func v <=>
    !inst. MEM inst (fn_insts func) /\ MEM v inst.inst_outputs ==>
      inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI
End

Triviality input_phi_var_classes:
  fn_phi_operand_defs_assign_or_phi fn /\ MEM i (fn_insts fn) ==>
  current_phi_var_classes (phi_operand_source_ok fn) I i
Proof
  simp[fn_phi_operand_defs_assign_or_phi_def, current_phi_var_classes_def,
       phi_operand_source_ok_def] >> metis_tac[]
QED

Triviality inserted_phi_operand_source_ok:
  wf_function fn /\ fn_inst_wf fn /\ all_reachable fn /\ fn_defs_reach_uses fn /\
  first_block_no_preds fn /\ fn_nonassign_outputs_single_def fn /\
  current_actual_inserted fn v l ==>
  phi_operand_source_ok fn v
Proof
  simp[phi_operand_source_ok_def] >> rpt strip_tac >>
  Cases_on `inst.inst_opcode = ASSIGN` >> simp[] >>
  `?bb. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions` by
    metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) <= 1` by
    (fs[fn_nonassign_outputs_single_def_def] >> metis_tac[]) >>
  `?entry. entry_block fn = SOME entry` by
    (Cases_on `fn.fn_blocks` >> fs[wf_function_def, fn_has_entry_def, entry_block_def]) >>
  metis_tac[current_single_nonphi_def_not_inserted]
QED

Triviality build_phi_operand:
  MEM (Var u) (build_phi_inst_supply id v incoming_labels).inst_operands ==> u = v
Proof
  simp[build_phi_inst_supply_def, MEM_FLAT, MEM_MAP] >> strip_tac >> gvs[]
QED

Triviality inserted_classes:
  wf_function fn /\ fn_inst_wf fn /\ all_reachable fn /\ fn_defs_reach_uses fn /\
  first_block_no_preds fn /\ fn_nonassign_outputs_single_def fn /\
  fn_phi_operand_defs_assign_or_phi fn /\
  add_phi_nodes_supply s (current_frontier_map fn) (current_pred_map fn)
    (select_current_live_in (blocks_have_leading_phi fn.fn_blocks)
      (liveness_analyze fn) fn) fn.fn_blocks
    (compute_defs (MAP THE (FILTER IS_SOME
      (MAP (\lbl. lookup_block lbl fn.fn_blocks) (current_dom_postorder fn)))))
    = (bbs',s') ==>
  EVERY (\bb. EVERY (current_phi_var_classes (phi_operand_source_ok fn) I)
    bb.bb_instructions) bbs'
Proof
  strip_tac >> drule current_actual_insertion_prefix >> strip_tac >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >> gvs[MEM_APPEND, EVERY_MEM]
  >- (rename1 `MEM old fn.fn_blocks` >> rename1 `MEM i pre` >>
      `?id v. i = build_phi_inst_supply id v
         (case ALOOKUP (current_pred_map fn) old.bb_label of SOME ps => ps | NONE => [])` by
        metis_tac[] >>
      `MEM v i.inst_outputs` by simp[build_phi_inst_supply_def] >>
      `current_actual_inserted fn v old.bb_label` by metis_tac[] >>
      `phi_operand_source_ok fn v` by (irule inserted_phi_operand_source_ok >> metis_tac[]) >>
      `i.inst_opcode = PHI` by simp[build_phi_inst_supply_def] >>
      simp[current_phi_var_classes_def] >> metis_tac[build_phi_operand]) >>
  irule input_phi_var_classes >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]
QED

Triviality simplify_current_phi_keeps_classes:
  current_phi_var_classes safe orig i ==>
  current_phi_var_classes safe orig (simplify_current_phi i)
Proof
  simp[simplify_current_phi_def, keep_current_phi_vars_def] >> IF_CASES_TAC >> simp[] >>
  simp[simplify_current_phi_raw_def] >>
  Cases_on `i.inst_opcode <> PHI` >> simp[] >>
  Cases_on `current_phi_output i.inst_outputs` >> simp[] >>
  Cases_on `current_phi_values (remove_current_phi_self x i.inst_operands)` >>
  simp[current_phi_var_classes_def] >> Cases_on `x'` >>
  simp[current_phi_var_classes_def] >> IF_CASES_TAC >> simp[]
QED

Triviality simplify_current_phi_parts_keep_classes:
  !insts phis ordinary.
    simplify_current_phi_prefix_parts insts = (phis,ordinary) /\
    EVERY (current_phi_var_classes safe orig) insts ==>
    EVERY (current_phi_var_classes safe orig) (phis ++ ordinary)
Proof
  Induct >> simp[simplify_current_phi_prefix_parts_def] >> rpt gen_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[]
  >- (Cases_on `simplify_current_phi_prefix_parts insts` >> simp[] >>
      Cases_on `(simplify_current_phi h).inst_opcode = PHI` >> simp[] >>
      rpt strip_tac >> gvs[] >>
      metis_tac[simplify_current_phi_keeps_classes, EVERY_APPEND]) >>
  rpt strip_tac >> gvs[]
QED

Triviality reassign_ids_keeps_classes:
  !ids insts. EVERY (current_phi_var_classes safe orig) insts ==>
    EVERY (current_phi_var_classes safe orig) (reassign_current_inst_ids ids insts)
Proof
  Induct >> Cases_on `insts` >> simp[reassign_current_inst_ids_def] >>
  simp[current_phi_var_classes_def]
QED

Triviality simplify_current_phi_prefix_keeps_classes:
  EVERY (current_phi_var_classes safe orig) insts ==>
  EVERY (current_phi_var_classes safe orig) (simplify_current_phi_prefix insts)
Proof
  simp[simplify_current_phi_prefix_def] >> pairarg_tac >> simp[] >>
  metis_tac[simplify_current_phi_parts_keep_classes, reassign_ids_keeps_classes]
QED

Triviality simplify_current_phi_block_keeps_classes:
  EVERY (current_phi_var_classes safe orig) bb.bb_instructions ==>
  EVERY (current_phi_var_classes safe orig)
    (simplify_current_phi_block bb).bb_instructions
Proof
  simp[simplify_current_phi_block_def] >>
  Cases_on `bb.bb_instructions` >> simp[] >>
  IF_CASES_TAC >> simp[simplify_current_phi_prefix_keeps_classes]
QED

Triviality simplify_current_phis_if_keeps_classes:
  EVERY (\bb. EVERY (current_phi_var_classes safe orig) bb.bb_instructions) bbs ==>
  EVERY (\bb. EVERY (current_phi_var_classes safe orig) bb.bb_instructions)
    (simplify_current_phis_if enabled bbs)
Proof
  rw[simplify_current_phis_if_def, simplify_current_phis_def, EVERY_MAP, EVERY_MEM, MEM_MAP] >>
  metis_tac[SRULE [EVERY_MEM] simplify_current_phi_block_keeps_classes]
QED

Triviality classes_give_phi_operand_defs:
  EVERY (current_phi_var_classes safe orig) (fn_insts fn) ==>
  fn_phi_operand_defs_assign_or_phi fn
Proof
  simp[EVERY_MEM, current_phi_var_classes_def, fn_phi_operand_defs_assign_or_phi_def] >>
  metis_tac[]
QED

Theorem make_ssa_phi_operand_defs_assign_or_phi:
  (wf_function func /\ fn_inst_wf func /\ all_reachable func /\
   fn_defs_reach_uses func /\ first_block_no_preds func /\ first_block_no_phi func /\
   fn_phi_operands_single_def func /\ fn_phi_outputs_single_def func /\
   fn_phis_cover_preds func /\ fn_shape_ok_at ShapeO2 func /\
   ir_supply_covers_fn supply func /\ ir_supply_inst_ok supply /\
   fn_nonassign_outputs_single_def func /\ fn_phi_operand_defs_assign_or_phi func /\
   make_ssa_current_fn supply func = (func',supply') ==>
   fn_phi_operand_defs_assign_or_phi func') : bool
Proof
  strip_tac >>
  qpat_x_assum `make_ssa_current_fn _ _ = _` mp_tac >>
  simp[make_ssa_current_fn_def] >> Cases_on `fn_entry_label func` >> simp[]
  >- (strip_tac >> gvs[]) >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  qmatch_asmsub_abbrev_tac `add_phi_nodes_supply supply _ _ _ func.fn_blocks defs = (bbs1,s1)` >>
  `current_dom_tree_aux (dom_analyze (cfg_analyze func) func) (LENGTH (fn_labels func)) x =
     current_dom_tree func` by simp[current_dom_tree_def] >>
  qabbrev_tac `ordered = MAP THE (FILTER IS_SOME
     (MAP (\lbl. lookup_block lbl func.fn_blocks) (current_dom_postorder func)))` >>
  `defs = compute_defs ordered` by simp[Abbr `defs`, Abbr `ordered`, current_dom_postorder_def] >>
  `EVERY (\bb. EVERY (current_phi_var_classes (phi_operand_source_ok func) I)
     bb.bb_instructions) bbs1` by
    (irule inserted_classes >>
     simp[current_frontier_map_def, current_pred_map_def] >>
     qexistsl_tac [`supply`,`s1`] >>
     qpat_x_assum `add_phi_nodes_supply _ _ _ _ _ _ = _` mp_tac >> simp[Abbr `ordered`]) >>
  `ssa_vars_covered supply (FLAT (MAP block_ir_vars func.fn_blocks))` by
    gvs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
        venomFnScheduleRunnerTheory.list_subset_def, ssa_vars_covered_def, fn_ir_vars_def, EVERY_MEM] >>
  `ssa_vars_covered supply (MAP FST defs)` by
    (simp[Abbr `ordered`] >> irule compute_defs_lookup_blocks_vars_covered >> simp[]) >>
  `ssa_ids_supply_ok supply (FLAT (MAP block_ir_inst_ids func.fn_blocks))
     (FLAT (MAP block_ir_inst_ids bbs1)) s1 /\
    MAP basic_block_bb_label bbs1 = MAP basic_block_bb_label func.fn_blocks /\
    ssa_vars_covered s1 (FLAT (MAP block_ir_vars bbs1))` by
    (irule add_phi_nodes_supply_ok >> goal_assum (drule_at Any) >>
     gvs[wf_function_def, fn_inst_ids_distinct_def, fn_labels_def,
         fn_ir_inst_ids_def, venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
         venomFnScheduleRunnerTheory.list_subset_def, EVERY_MEM,
         block_ir_inst_ids_def] >>
     once_rewrite_tac[GSYM bb_label_eta] >>
     gvs[GSYM (lambdify block_ir_inst_ids_def)] >> metis_tac[]) >>
  `ssa_supply_extends supply s1` by metis_tac[ssa_ids_supply_ok_extends] >>
  `origin_stacks_covered s1 (SND (init_current_rename_state defs))` by
    (irule origin_init_covered >>
     gvs[ssa_vars_covered_def, EVERY_MEM, MEM_MAP, ssa_supply_extends_def] >>
     metis_tac[]) >>
  drule (cj 1 current_rename_phi_var_classes) >>
  disch_then (qspecl_then [`phi_operand_source_ok func`, `I`] mp_tac) >>
  impl_tac >- simp[origin_blocks_covered_iff, origin_init_coherent] >>
  strip_tac >>
  drule simplify_current_phis_if_keeps_classes >>
  disch_then (qspec_then `blocks_have_leading_phi func.fn_blocks` strip_assume_tac) >>
  irule classes_give_phi_operand_defs >>
  qexistsl_tac [`orig'`,`phi_operand_source_ok func`] >>
  gvs[EVERY_MEM, fn_insts_def] >>
  metis_tac[MEM_fn_insts_blocks_iff]
QED
