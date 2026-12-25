Theory o2StaticWalkRelabel
Ancestors
  o2StaticWalkBudget cfgTransform unitLabelMap venomInst vyperCompiler
  list arithmetic

Triviality fn_insts_relabel:
  fn_insts (subst_label_map_fn labels fn) =
  MAP (subst_label_map_inst labels) (fn_insts fn)
Proof
  simp[fn_insts_def, subst_label_map_fn_def] >>
  qspec_tac (`fn.fn_blocks`, `blocks`) >> Induct >>
  simp[fn_insts_blocks_def, subst_label_map_block_def, MAP_APPEND]
QED

Triviality alloca_size_relabel:
  alloca_size (subst_label_map_inst labels i) = alloca_size i
Proof
  simp[alloca_size_def, subst_label_map_inst_def] >>
  Cases_on `i.inst_operands` >> simp[] >> rename1 `i.inst_operands = op::rest` >>
  Cases_on `rest` >> simp[] >>
  Cases_on `op` >> simp[subst_label_map_op_def, AllCaseEqs()] >>
  Cases_on `ALOOKUP labels s` >> simp[]
QED

Triviality filter_relabel_opcode:
  !insts. FILTER (\i. i.inst_opcode = tag)
    (MAP (subst_label_map_inst labels) insts) =
  MAP (subst_label_map_inst labels) (FILTER (\i. i.inst_opcode = tag) insts)
Proof
  Induct >> simp[subst_label_map_inst_def] >> rw[subst_label_map_inst_def]
QED

Triviality static_charge_relabel:
  o2_fn_static_charge (subst_label_map_fn labels fn) = o2_fn_static_charge fn
Proof
  simp[o2_fn_static_charge_def, fn_insts_relabel, filter_relabel_opcode,
       MAP_MAP_o, combinTheory.o_DEF, alloca_size_relabel, ETA_AX]
QED

Triviality static_relabel_fields:
  (subst_label_map_fn labels fn).fn_name = fn.fn_name /\
  (subst_label_map_fn labels fn).fn_eom = fn.fn_eom /\
  (subst_label_map_fn labels fn).fn_forced_alloc_positions = fn.fn_forced_alloc_positions /\
  (subst_label_map_fn labels fn).fn_mems_used = fn.fn_mems_used
Proof
  simp[subst_label_map_fn_def]
QED

Theorem o2_static_walk_budget_label_map:
  o2_static_walk_budget unit.cu_context pending reserved spent charge /\
  apply_unit_label_map labels unit = SOME out ==>
  o2_static_walk_budget out.cu_context pending reserved spent charge
Proof
  simp[apply_unit_label_map_def, AllCaseEqs()] >> rpt strip_tac >>
  gvs[apply_resolved_unit_label_map_def, o2_static_walk_budget_def] >>
  conj_tac
  >- (qmatch_goalsub_abbrev_tac `FILTER _ (MAP _ fns)` >>
      `!l. FILTER (\f. MEM f.fn_name pending) (MAP (subst_label_map_fn resolved) l) =
           MAP (subst_label_map_fn resolved) (FILTER (\f. MEM f.fn_name pending) l)` by
        (Induct >> simp[static_relabel_fields] >> rw[]) >>
      gvs[MAP_MAP_o, combinTheory.o_DEF, static_charge_relabel, ETA_AX]) >>
  simp[EVERY_MAP, EVERY_MEM] >> qx_gen_tac `f` >> strip_tac >>
  qpat_x_assum `EVERY _ _` mp_tac >> simp[EVERY_MEM] >>
  disch_then drule >> simp[static_relabel_fields] >>
  Cases_on `MEM f.fn_name pending` >> simp[] >>
  simp[fn_insts_relabel, MEM_MAP, PULL_EXISTS, subst_label_map_inst_def] >>
  rpt strip_tac >> res_tac >> gvs[subst_label_map_op_def]
QED
