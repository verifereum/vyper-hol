Theory o2WalkAssign
Ancestors
  o2WalkCert o2WalkCertIntro o2WalkAssignRetpc o2WalkLabelPositions o2WalkSsaOutputs
  o2FnRowCheck o2UnitShapeDefs o2UnitShapeProps o2PassContract o1PassContract unitShapeDefs
  assignElimDefs assignElimMap assignElimStructure assignElimPreserve
  assignElimPassProofs assignElimResolveProps[qualified, ignore_grammar]
  venomFnScheduleRunner venomPassDispatcher venomInst venomState venomWf venomWfProps
  venomFnInstsProofs venomWeakSsaDefs irSupply passSharedDefs passTransform
  o2AssignElimStop icfOutputsSingle stackPlanTypes finite_map list

Overload pin_operand[local] =
  ``\fn. subst_op_map (assign_elim_copies fn)``

Triviality pin_label_operand:
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) ==>
  !op l. pin_operand fn op = Label l <=> op = Label l
Proof
  strip_tac >>
  `!v l. FLOOKUP (assign_elim_copy fn) v <> SOME (Label l)` by
    (rpt strip_tac >> drule assign_elim_copy_lookup >> strip_tac >>
     `MEM i (fn_insts fn) /\ i.inst_opcode = ASSIGN` by
       metis_tac[MEM_fn_insts, assign_elim_forwardable_shape] >>
     fs[EVERY_MEM] >>
     qpat_x_assum `!e. MEM e (fn_insts fn) ==> _` (qspec_then `i` mp_tac) >>
     simp[inst_shape_ok_at_def] >>
     simp[Once o2_label_positions_ok_def] >>
     simp[Once label_positions_ok_def, is_label_operand_def]) >>
  Cases >> simp[subst_op_map_def, assign_elim_copies_def, FLOOKUP_o_f] >>
  rename1 `FLOOKUP (assign_elim_copy fn) v` >>
  Cases_on `FLOOKUP (assign_elim_copy fn) v` >> simp[] >>
  metis_tac[assignElimResolvePropsTheory.assign_elim_resolve_label_origin]
QED

Triviality pin_label_projection:
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) ==>
  !ops. MAP get_label (MAP (pin_operand fn) ops) = MAP get_label ops
Proof
  strip_tac >>
  `!op. get_label (pin_operand fn op) = get_label op` by
    (Cases >> TRY (simp[subst_op_map_def] >> NO_TAC) >>
     rename1 `get_label (Var v)` >>
     Cases_on `pin_operand fn (Var v)` >> simp[get_label_def] >>
     drule pin_label_operand >> disch_then (qspecl_then [`Var v`, `s`] mp_tac) >> simp[]) >>
  Induct >> simp[]
QED

Triviality pin_offset_operands:
  inst_shape_ok_at ShapeO2 i /\ i.inst_opcode = OFFSET ==>
  MAP (pin_operand fn) i.inst_operands = i.inst_operands
Proof
  simp[inst_shape_ok_at_def, Once o2_label_positions_ok_def] >>
  rpt strip_tac >>
  namedCases_on `i.inst_operands` ["", "head tail"] >> gvs[] >>
  Cases_on `head` >> gvs[] >>
  namedCases_on `tail` ["", "second rest"] >> gvs[] >>
  Cases_on `second` >> gvs[] >>
  Cases_on `rest` >> gvs[subst_op_map_def]
QED

Triviality pin_data_operand:
  fn_data_label_operand i l ==>
  fn_data_label_operand (subst_operands_map (assign_elim_copies fn) i) l
Proof
  simp[fn_data_label_operand_def, subst_operands_map_def] >>
  rpt strip_tac >> gvs[subst_op_map_def] >> metis_tac[]
QED

Triviality pin_walk_inst:
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) /\
  walk_cert_inst ShapeO2 ctx fn s i /\ i.inst_opcode <> PHI ==>
  walk_cert_inst ShapeO2 ctx fn s (subst_operands_map (assign_elim_copies fn) i)
Proof
  strip_tac >>
  `inst_wf (subst_operands_map (assign_elim_copies fn) i)` by
    metis_tac[walk_cert_inst_def, pin_inst_wf] >>
  `inst_shape_ok_at ShapeO2 (subst_operands_map (assign_elim_copies fn) i)` by
    (simp_tac bool_ss [subst_operands_map_def] >>
     irule inst_shape_ok_at_operand_projection >>
     metis_tac[walk_cert_inst_def, pin_offset_operands, pin_label_projection]) >>
  `inst_label_refs_ok_at ShapeO2 (fn_labels fn)
     (subst_operands_map (assign_elim_copies fn) i)` by
    (fs[walk_cert_inst_def, inst_label_refs_ok_at_def] >>
     simp[inst_label_refs_ok_at_def, subst_operands_map_def, MEM_MAP] >>
     rpt strip_tac >>
     `MEM (Label l) i.inst_operands` by metis_tac[pin_label_operand] >>
     res_tac >> gvs[] >> metis_tac[pin_data_operand, subst_operands_map_def]) >>
  fs[walk_cert_inst_def] >>
  asm_simp_tac (srw_ss()) [subst_operands_map_def] >>
  rpt strip_tac >> res_tac >>
  rename1 `MEM l (ctx_fn_names ctx)` >>
  qexistsl_tac [`l`, `MAP (pin_operand fn) rest`] >>
  simp[subst_op_map_def]
QED

Triviality pin_walk_first_block:
  first_block_no_phi fn ==> first_block_no_phi (assign_elim_function fn)
Proof
  simp[first_block_no_phi_def, assign_elim_function_def, function_map_transform_def] >>
  Cases_on `fn.fn_blocks` >> simp[] >>
  simp[EVERY_MEM, pin_list_mem, PULL_EXISTS] >>
  metis_tac[pin_kept_fields]
QED

Theorem o2_walk_cert_assign_elimination:
  fn_pass_step rp (CFP_Simple VP_AssignElimination) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s /\
  MEM k [7; 13; 18; 20; 31; 34; 51; 53] /\ o2_fn_row k fn ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `o1_fn_shape_at ShapeO2 observed.cu_context fn` by metis_tac[walk_step_input_shape] >>
  `out.fpo_function = assign_elim_function fn /\ out.fpo_label_map = [] /\
   out.fpo_supply = s` by
    (qpat_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_def] >>
     simp[fn_pass_output_def] >> strip_tac >> gvs[]) >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\
   retpc_shape_ok fn /\ opaque_use_ok fn /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn)` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_components] >>
  `ssa_weak fn` by
    (`wf_ssa fn \/ ssa_weak fn` suffices_by metis_tac[wf_ssa_ssa_weak] >>
     fs[o2_fn_row_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `assign_elim_pin_label_safe fn` by simp[assign_elim_pin_shape_o2_label_safe] >>
  `fn_cfg_edge (assign_elim_function fn) = fn_cfg_edge fn` by
    (irule pin_cfg_edge >> fs[assign_elim_pin_label_safe_def] >> first_assum ACCEPT_TAC) >>
  `wf_function (assign_elim_function fn) /\ fn_inst_wf (assign_elim_function fn) /\
   ssa_weak (assign_elim_function fn) /\ first_block_no_phi (assign_elim_function fn)` by
    metis_tac[assign_elim_pin_preserves_wf_function, assign_elim_pin_preserves_fn_inst_wf,
              assign_elim_pin_preserves_ssa_weak, pin_walk_first_block] >>
  drule_all assign_elim_retpc_shape_transport >> strip_tac >>
  `EVERY (walk_cert_inst ShapeO2 observed.cu_context fn s) (fn_insts fn)` by
    (irule walk_cert_insts_self >> simp[]) >>
  `EVERY (walk_cert_inst ShapeO2 observed.cu_context fn s)
          (fn_insts (assign_elim_function fn))` by
    (simp[EVERY_MEM] >> gen_tac >> disch_then (strip_assume_tac o MATCH_MP assign_elim_output_inst) >>
     qpat_assum `EVERY (walk_cert_inst _ _ _ _) _` (assume_tac o REWRITE_RULE [EVERY_MEM]) >>
     rename1 `MEM src (fn_insts fn)` >>
     Cases_on `src.inst_opcode = PHI` >> simp[] >>
     metis_tac[pin_walk_inst]) >>
  simp[walk_cert_def, GSYM fn_labels_def, pin_labels] >>
  fs[wf_function_def, ssa_weak_def, EVERY_MEM] >>
  metis_tac[ae_target_vars_source, ssa_form_icf_outputs_single_def]
QED
