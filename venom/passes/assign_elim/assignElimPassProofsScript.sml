Theory assignElimPassProofs
Ancestors
  assignElimDefs passSharedDefs venomInst venomWf o1PassLift
  assignElimStructure assignElimDataflow assignElimPreserve
  finite_map assignElimFunction passTransform passSimulationProps stateEquivProps
  assignElimMap venomFnInstsProofs o2UnitShapeDefs unitShapeDefs stackPlanTypes
  cfgWf venomWfProps venomWeakSsaDefs simplifyCfgWfssa[qualified,ignore_grammar]
  rich_list list

(* A copy resolved to a label never reaches a terminator operand, where
   bb_succs would count it as a successor. *)
Definition assign_elim_pin_label_safe_def:
  assign_elim_pin_label_safe fn <=>
    !bb inst v l.
      MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
      is_terminator inst.inst_opcode /\ MEM (Var v) inst.inst_operands ==>
      FLOOKUP (assign_elim_copies fn) v <> SOME (Label l)
End

Theorem assign_elim_pin_fn_bisim_fuel:
  ssa_form fn /\ fn_defs_reach_uses fn /\ wf_function fn /\ fn_inst_wf fn ==>
  fn_bisim_fuel I fn (assign_elim_function fn)
Proof
  strip_tac >> simp[fn_bisim_fuel_def] >> rpt conj_tac
  >- simp[assign_elim_function_def, function_map_transform_def]
  >- (simp[assign_elim_function_def] >> irule fmt_preserves_entry_label >> simp[]) >>
  rpt strip_tac >> irule assign_elim_run_blocks >> simp[state_equiv_refl] >>
  qexists_tac `s` >> simp[] >> metis_tac[frame_reach_rules]
QED

Theorem assign_elim_pin_preserves_wf_function:
  wf_function fn /\ fn_inst_wf fn /\ assign_elim_pin_label_safe fn ==>
  wf_function (assign_elim_function fn)
Proof
  strip_tac >> irule pin_wf_function >> fs[assign_elim_pin_label_safe_def] >> first_assum ACCEPT_TAC
QED

Theorem assign_elim_pin_preserves_fn_inst_wf:
  fn_inst_wf fn ==> fn_inst_wf (assign_elim_function fn)
Proof
  simp[fn_inst_wf_def, pin_block_mem] >> rpt strip_tac >> gvs[pin_list_mem] >>
  rename1 `MEM i bb.bb_instructions` >> Cases_on `i.inst_opcode = PHI` >>
  gvs[] >> metis_tac[pin_inst_wf]
QED

Theorem assign_elim_pin_preserves_ssa_form:
  ssa_form fn ==> ssa_form (assign_elim_function fn)
Proof
  strip_tac >>
  `sublist (FLAT (MAP (\i. i.inst_outputs) (fn_insts (assign_elim_function fn))))
           (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn)))` by
    (irule pin_project_fn >> simp[subst_operands_map_def]) >>
  fs[ssa_form_def] >> metis_tac[sublist_ALL_DISTINCT]
QED

Theorem assign_elim_pin_preserves_fn_defs_reach_uses:
  ssa_form fn /\ fn_defs_reach_uses fn /\ wf_function fn /\ fn_inst_wf fn /\
  assign_elim_pin_label_safe fn ==>
  fn_defs_reach_uses (assign_elim_function fn)
Proof
  strip_tac >> irule assign_elim_preserves_defs_reach_uses >> simp[] >>
  irule pin_cfg_edge >> fs[assign_elim_pin_label_safe_def] >> first_assum ACCEPT_TAC
QED

Theorem assign_elim_pin_preserves_ssa_weak:
  ssa_weak fn /\ wf_function fn /\ fn_inst_wf fn /\
  assign_elim_pin_label_safe fn ==>
  ssa_weak (assign_elim_function fn)
Proof
  strip_tac >>
  `fn_cfg_edge (assign_elim_function fn) = fn_cfg_edge fn` by
    (irule pin_cfg_edge >> fs[assign_elim_pin_label_safe_def] >> first_assum ACCEPT_TAC) >>
  fs[ssa_weak_def] >>
  simp[ssa_weak_def] >> conj_tac
  >- metis_tac[assign_elim_pin_preserves_ssa_form] >>
  conj_tac >- metis_tac[assign_elim_pin_preserves_fn_defs_reach_uses] >>
  simp[fn_phis_cover_preds_def, pin_block_mem, PULL_EXISTS] >>
  rpt conj_tac >> rpt strip_tac >> gvs[pin_list_mem] >>
  metis_tac[fn_phis_cover_preds_def]
QED

Triviality pin_o2_no_label_assign:
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) /\
  MEM i (fn_insts fn) /\ i.inst_opcode = ASSIGN ==>
  i.inst_operands <> [Label l]
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  res_tac >> fs[inst_shape_ok_at_def] >>
  qpat_x_assum `o2_label_positions_ok i` mp_tac >>
  PURE_ONCE_REWRITE_TAC[o2_label_positions_ok_def] >> simp[] >>
  PURE_ONCE_REWRITE_TAC[label_positions_ok_def] >>
  simp[is_label_operand_def]
QED

Triviality pin_copy_no_label:
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) ==>
  !v l. FLOOKUP (assign_elim_copy fn) v <> SOME (Label l)
Proof
  rpt strip_tac >> drule assign_elim_copy_lookup >> strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  `i.inst_opcode = ASSIGN` by metis_tac[assign_elim_forwardable_shape] >>
  metis_tac[pin_o2_no_label_assign]
QED

Triviality pin_resolve_no_label:
  !n op. (!v l. FLOOKUP m v <> SOME (Label l)) /\ (!l. op <> Label l) ==>
  !l. assign_elim_resolve m n op <> Label l
Proof
  Induct >> simp[assign_elim_resolve_def] >> Cases >> simp[] >> rpt strip_tac >>
  Cases_on `FLOOKUP m s` >> gvs[] >> metis_tac[]
QED

Theorem assign_elim_pin_shape_o2_label_safe:
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) ==> assign_elim_pin_label_safe fn
Proof
  strip_tac >> drule pin_copy_no_label >> strip_tac >>
  simp[assign_elim_pin_label_safe_def, assign_elim_copies_def, FLOOKUP_o_f] >>
  rpt strip_tac >> Cases_on `FLOOKUP (assign_elim_copy fn) v` >> gvs[] >>
  metis_tac[pin_resolve_no_label]
QED

Theorem assign_elim_pin_preserves_wf_ssa:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  assign_elim_pin_label_safe fn /\ all_reachable fn ==>
  wf_ssa (assign_elim_function fn)
Proof
  strip_tac >>
  `fn_cfg_edge (assign_elim_function fn) = fn_cfg_edge fn` by
    (irule pin_cfg_edge >> fs[assign_elim_pin_label_safe_def] >>
     first_assum ACCEPT_TAC) >>
  `all_reachable (assign_elim_function fn)` by
    (fs[all_reachable_def] >> rpt strip_tac >>
     gvs[pin_block_mem, fn_reachable_def, pin_entry_label]) >>
  `wf_function (assign_elim_function fn)` by
    metis_tac[assign_elim_pin_preserves_wf_function] >>
  `ssa_form (assign_elim_function fn)` by
    metis_tac[wf_ssa_def, assign_elim_pin_preserves_ssa_form] >>
  `fn_defs_reach_uses (assign_elim_function fn)` by
    metis_tac[wf_ssa_def, wf_ssa_defs_reach_uses,
              assign_elim_pin_preserves_fn_defs_reach_uses] >>
  irule simplifyCfgWfssaTheory.reachable_defs_reach_uses_wf_ssa >> simp[] >>
  rpt gen_tac >> strip_tac >> gvs[pin_block_mem, pin_list_mem] >>
  rename1 `MEM source_block fn.fn_blocks` >>
  rename1 `MEM source_phi source_block.bb_instructions` >>
  `source_phi.inst_opcode = PHI` by fs[] >>
  `phi_edge_uses_wf fn source_block source_phi` by
    (fs[wf_ssa_def, def_dominates_uses_def] >> metis_tac[]) >>
  fs[phi_edge_uses_wf_def]
QED
