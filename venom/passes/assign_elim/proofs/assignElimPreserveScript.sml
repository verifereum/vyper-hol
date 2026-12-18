Theory assignElimPreserve
Ancestors
  assignElimStructure assignElimMap assignElimDefs
  passSharedDefs passTransform venomInst venomState venomWf venomFnInstsProofs
  removeUnusedStructProofs dretShapeDefs finite_map list rich_list arithmetic

Triviality pin_list_filter:
  !xs. FLAT (MAP (assign_elim_inst pv m) xs) =
    MAP (\i. if i.inst_opcode = PHI then i else subst_operands_map m i)
      (FILTER (\i. ~is_forwardable_assign pv i) xs)
Proof
  Induct >> simp[assign_elim_inst_def] >>
  Cases_on `is_forwardable_assign pv h` >> simp[] >> Cases_on `h.inst_opcode = PHI` >> simp[]
QED

Triviality pin_list_order_back:
  a < b /\ b < LENGTH (FLAT (MAP (assign_elim_inst pv m) xs)) ==>
  ?j k. j < k /\ k < LENGTH xs /\
    (EL a (FLAT (MAP (assign_elim_inst pv m) xs))).inst_opcode = (EL j xs).inst_opcode /\
    (EL b (FLAT (MAP (assign_elim_inst pv m) xs))).inst_opcode = (EL k xs).inst_opcode
Proof
  simp[pin_list_filter] >> strip_tac >>
  drule_all filter_el_mono >> strip_tac >>
  qexistsl [`j1`,`j2`] >> simp[EL_MAP]
QED

Theorem pin_bb_wf:
  bb_well_formed bb ==>
  bb_well_formed (bb with bb_instructions := FLAT (MAP (assign_elim_inst pv m) bb.bb_instructions))
Proof
  strip_tac >> fs[bb_well_formed_def] >>
  `~is_forwardable_assign pv (LAST bb.bb_instructions)` by
    metis_tac[assign_elim_forwardable_shape, EVAL ``is_terminator ASSIGN``] >>
  drule_all pin_list_last >> disch_then (qspec_then `m` strip_assume_tac) >>
  simp[bb_well_formed_def] >> rpt conj_tac
  >- (rpt strip_tac >> spose_not_then assume_tac >>
      `i < PRE (LENGTH (FLAT (MAP (assign_elim_inst pv m) bb.bb_instructions)))` by decide_tac >>
      `PRE (LENGTH (FLAT (MAP (assign_elim_inst pv m) bb.bb_instructions))) <
        LENGTH (FLAT (MAP (assign_elim_inst pv m) bb.bb_instructions))` by (Cases_on `FLAT (MAP (assign_elim_inst pv m) bb.bb_instructions)` >> gvs[]) >>
      drule_all pin_list_order_back >> strip_tac >>
      `j < LENGTH bb.bb_instructions` by decide_tac >>
      `j = PRE (LENGTH bb.bb_instructions)` by metis_tac[] >> decide_tac) >>
  rpt strip_tac >> drule_all pin_list_order_back >> strip_tac >> metis_tac[]
QED

Triviality pin_project_list:
  !xs. (!i. f (subst_operands_map m i) = f i) ==>
  sublist (FLAT (MAP f (FLAT (MAP (assign_elim_inst pv m) xs)))) (FLAT (MAP f xs))
Proof
  Induct >- simp[sublist_refl] >> simp[assign_elim_inst_def] >> strip_tac >>
  Cases_on `is_forwardable_assign pv h` >> simp[]
  >- metis_tac[sublist_append_prefix, sublist_trans] >>
  Cases_on `h.inst_opcode = PHI` >> simp[GSYM sublist_prefix]
QED

Triviality pin_project_blocks:
  !bbs. (!i. f (subst_operands_map m i) = f i) ==>
  sublist (FLAT (MAP f (fn_insts_blocks (MAP (\bb. bb with bb_instructions :=
    FLAT (MAP (assign_elim_inst pv m) bb.bb_instructions)) bbs))))
    (FLAT (MAP f (fn_insts_blocks bbs)))
Proof
  Induct >- simp[fn_insts_blocks_def, sublist_refl] >> simp[fn_insts_blocks_def] >> rpt strip_tac >>
  irule sublist_append_pair >> simp[pin_project_list]
QED

Theorem pin_project_fn:
  (!i. f (subst_operands_map (assign_elim_copies fn) i) = f i) ==>
  sublist (FLAT (MAP f (fn_insts (assign_elim_function fn)))) (FLAT (MAP f (fn_insts fn)))
Proof
  simp[assign_elim_function_def, function_map_transform_def, fn_insts_def, pin_project_blocks]
QED

Triviality pin_project_ids:
  !xs. FLAT (MAP (\i:instruction. [i.inst_id]) xs) = MAP (\i. i.inst_id) xs
Proof
  Induct >> simp[]
QED

Theorem pin_inst_ids:
  fn_inst_ids_distinct fn ==> fn_inst_ids_distinct (assign_elim_function fn)
Proof
  strip_tac >>
  `sublist (MAP (\i. i.inst_id) (fn_insts (assign_elim_function fn))) (MAP (\i. i.inst_id) (fn_insts fn))` by
    (mp_tac (Q.ISPEC `\i:instruction. [i.inst_id]` (Q.GEN `f` pin_project_fn)) >>
     simp[subst_operands_map_def, pin_project_ids]) >>
  fs[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_flat, MAP_FLAT, MAP_MAP_o,
     combinTheory.o_DEF] >> metis_tac[sublist_ALL_DISTINCT]
QED

Theorem pin_labels:
  fn_labels (assign_elim_function fn) = fn_labels fn
Proof
  simp[assign_elim_function_def, function_map_transform_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF]
QED

Theorem pin_wf_function:
  wf_function fn /\
  (!bb inst v l. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
      is_terminator inst.inst_opcode /\ MEM (Var v) inst.inst_operands ==>
      FLOOKUP (assign_elim_copies fn) v <> SOME (Label l)) ==>
  wf_function (assign_elim_function fn)
Proof
  strip_tac >>
  `fn_cfg_edge (assign_elim_function fn) = fn_cfg_edge fn` by metis_tac[pin_cfg_edge] >>
  fs[wf_function_def] >> simp[wf_function_def, pin_labels, fn_has_entry_def, pin_inst_ids, pin_block_mem] >>
  rpt conj_tac
  >- gvs[fn_has_entry_def, assign_elim_function_def, function_map_transform_def]
  >- (rpt strip_tac >> gvs[] >> irule pin_bb_wf >> metis_tac[]) >>
  simp[fn_succs_closed_def, pin_labels] >> rpt strip_tac >>
  `fn_cfg_edge fn bb.bb_label succ` by metis_tac[fn_cfg_edge_def] >>
  fs[fn_succs_closed_def, fn_cfg_edge_def] >> metis_tac[]
QED

Triviality pin_dret_shape:
  IS_SOME (parse_dret_shape inst) ==>
  parse_dret_shape (subst_operands_map m inst) = parse_dret_shape inst
Proof
  strip_tac >> Cases_on `inst.inst_operands` >>
  gvs[parse_dret_shape_def, subst_operands_map_def] >> Cases_on `h` >>
  gvs[parse_dret_shape_def, subst_op_map_def]
QED

Theorem pin_inst_wf:
  inst_wf i /\ i.inst_opcode <> PHI ==> inst_wf (subst_operands_map m i)
Proof
  strip_tac >> Cases_on `i.inst_opcode = DRET`
  >- (fs[inst_wf_def] >> drule pin_dret_shape >> simp[inst_wf_def, subst_operands_map_def]) >>
  qpat_x_assum `inst_wf i` mp_tac >>
  simp[inst_wf_def, subst_operands_map_def] >>
  Cases_on `i.inst_opcode` >> simp[] >> rpt strip_tac >>
  gvs[subst_op_map_def] >>
  `MAP (subst_op_map m) label_ops = label_ops` by
    (qsuff_tac `MAP (subst_op_map m) label_ops = MAP I label_ops` >- simp[] >>
     simp[MAP_EQ_f] >> rpt strip_tac >>
     `IS_SOME (get_label e)` by fs[EVERY_MEM] >>
     Cases_on `e` >> gvs[get_label_def, subst_op_map_def]) >>
  metis_tac[]
QED
