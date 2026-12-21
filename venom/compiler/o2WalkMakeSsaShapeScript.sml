Theory o2WalkMakeSsaShape
Ancestors
  o2WalkLabelPositions o2UnitShapeDefs o1MakeSsaFormats
  makeSsaDefs makeSsaCurrentCfg unitShapeDefs venomInst list
  o2PassContract o2UnitShapeProps o1MakeSsaStructuralShape o1ContractMakeSsaPtrOk
  makeSsaCurrentPlacementDefs makeSsaCurrentNonDegenerate venomFnScheduleRunner
  venomWf cfgWf irSupply stackPlanTypes venomState makeSsaCurrentProps

Theorem rename_current_operands_lit_positions[local]:
  !ops. MAP (\op. ?w. op = Lit w) (rename_current_operands rs ops) =
        MAP (\op. ?w. op = Lit w) ops
Proof
  Induct >> simp[rename_current_operands_def] >>
  Cases_on `h` >> simp[rename_current_operands_def]
QED

Theorem inst_shape_ok_at_outputs[local,simp]:
  inst_shape_ok_at sh (inst with inst_outputs := outs) = inst_shape_ok_at sh inst
Proof
  Cases_on `sh` >- simp[] >>
  `label_positions_ok (inst with inst_outputs := outs) = label_positions_ok inst` by
    (rewrite_tac[label_positions_ok_def] >> simp[]) >>
  rewrite_tac[inst_shape_ok_at_def, o2_label_positions_ok_def] >> simp[]
QED

Theorem rename_current_inst_shape_at:
  rename_current_inst s rs inst = (rs',s',inst') /\ inst_shape_ok_at sh inst ==>
  inst_shape_ok_at sh inst'
Proof
  simp[rename_current_inst_def] >> IF_CASES_TAC >>
  pairarg_tac >> gvs[] >> strip_tac >> gvs[] >>
  rename1 `inst_shape_ok_at sh (inst with <|inst_operands := _;
                                           inst_outputs := outputs|>)` >>
  `inst with <|inst_operands := rename_current_operands rs inst.inst_operands;
               inst_outputs := outputs|> =
   (inst with inst_operands := rename_current_operands rs inst.inst_operands)
     with inst_outputs := outputs` by simp[] >>
  pop_assum SUBST1_TAC >> simp[] >> irule inst_shape_ok_at_operand_projection >>
  simp[rename_current_operands_labels, rename_current_operands_lit_positions]
QED

(* Ordinary operands differ only in variable spelling. *)
Theorem mssa_operand_positions[local]:
  !ops.
    MAP get_label (MAP (\op. case op of Var v => Var (orig v) | _ => op) ops) =
      MAP get_label ops /\
    MAP (\op. ?d. op = Lit d)
      (MAP (\op. case op of Var v => Var (orig v) | _ => op) ops) =
      MAP (\op. ?d. op = Lit d) ops
Proof
  Induct >> simp[] >> Cases_on `h` >> simp[get_label_def]
QED

Theorem mssa_ordinary_inst_shape[local]:
  inst_shape_ok_at sh i /\ i.inst_opcode <> PHI /\
  j.inst_opcode = i.inst_opcode /\
  MAP (\op. case op of Var v => Var (orig v) | _ => op) j.inst_operands =
    i.inst_operands ==> inst_shape_ok_at sh j
Proof
  strip_tac >>
  `MAP get_label j.inst_operands = MAP get_label i.inst_operands /\
   MAP (\op. ?d. op = Lit d) j.inst_operands =
     MAP (\op. ?d. op = Lit d) i.inst_operands` by
    metis_tac[mssa_operand_positions] >>
  `inst_shape_ok_at sh (i with inst_operands := j.inst_operands)` by
    (irule inst_shape_ok_at_operand_projection >> simp[]) >>
  `!k id. inst_shape_ok_at sh (k with inst_id := id) = inst_shape_ok_at sh k` by
    (Cases_on `sh` >- simp[] >>
     simp_tac bool_ss [inst_shape_ok_at_def, o2_label_positions_ok_def,
                      label_positions_ok_def, instruction_accfupds]) >>
  `j = ((i with inst_operands := j.inst_operands)
         with inst_outputs := j.inst_outputs) with inst_id := j.inst_id` by
    simp[instruction_component_equality] >>
  pop_assum SUBST1_TAC >>
  first_x_assum (fn th => PURE_REWRITE_TAC[th]) >>
  simp[]
QED

Theorem mssa_phi_shape[local]:
  wf_ssa fn /\ fn_phis_non_degenerate fn /\ inst_wf i /\
  MEM i (fn_insts fn) /\ i.inst_opcode = PHI ==> inst_shape_ok_at sh i
Proof
  strip_tac >> irule inst_shape_ok_at_from_o1 >>
  `?out. i.inst_outputs = [out]` by
    (fs[inst_wf_def] >> Cases_on `i.inst_outputs` >> gvs[LENGTH_EQ_NUM_compute]) >>
  `ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))` by
    (fs[wf_ssa_def, def_dominates_uses_def, mssa_mem_fn_insts] >>
     res_tac >> gvs[phi_edge_uses_wf_def]) >>
  `?l1 v1 l2 v2. MEM (l1,v1) (phi_pairs i.inst_operands) /\
     MEM (l2,v2) (phi_pairs i.inst_operands) /\ v1 <> v2` by
    metis_tac[fn_phis_non_degenerate_def] >>
  `2 <= LENGTH (phi_pairs i.inst_operands)` by
    (Cases_on `phi_pairs i.inst_operands` >> gvs[] >>
     Cases_on `t` >> gvs[]) >>
  simp[inst_shape_ok_def, label_positions_ok_def, is_read0_opcode_def]
QED

Theorem mssa_ordinary_data_label[local]:
  fn_data_label_operand i l /\ j.inst_opcode = i.inst_opcode /\
  MAP (\op. case op of Var v => Var (orig v) | _ => op) j.inst_operands =
    i.inst_operands ==> fn_data_label_operand j l
Proof
  strip_tac >> fs[fn_data_label_operand_def] >>
  gvs[MAP_EQ_CONS] >> rpt (CASE_TAC >> gvs[]) >>
  Cases_on `op` >> gvs[]
QED

Theorem make_ssa_walk_inst_syntax:
  make_ssa_precondition fn /\ fn_inst_wf fn /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (g,s') /\
  EVERY (inst_shape_ok_at sh) (fn_insts fn) /\ fn_label_refs_ok_at sh fn ==>
  EVERY (inst_shape_ok_at sh) (fn_insts g) /\ fn_label_refs_ok_at sh g
Proof
  strip_tac >>
  drule_all mssa_origin >> strip_tac >>
  drule_all mssa_wf_ssa >> strip_tac >>
  drule_all make_ssa_current_fn_phis_non_degenerate >> strip_tac >>
  drule_all make_ssa_current_fn_inst_wf >> strip_tac >>
  drule make_ssa_current_fn_labels >> strip_tac >>
  `fn_labels g = fn_labels fn` by simp[fn_labels_def] >>
  fs[EVERY_MEM, fn_label_refs_ok_at_cases] >> conj_tac
  >- (rpt gen_tac >> strip_tac >> rename1 `MEM i (fn_insts g)` >>
      Cases_on `i.inst_opcode = PHI`
      >- (irule mssa_phi_shape >> fs[fn_inst_wf_def, mssa_mem_fn_insts] >>
          metis_tac[]) >>
      `mssa_inst_origin orig fn i` by metis_tac[] >>
      pop_assum mp_tac >> pure_rewrite_tac[mssa_inst_origin_def] >> strip_tac
      >- metis_tac[mssa_ordinary_inst_shape] >>
      irule inst_shape_ok_at_from_o1 >>
      gvs[inst_shape_ok_def, label_positions_ok_def, is_read0_opcode_def,
          stackPlanTypesTheory.is_label_operand_def]) >>
  rpt strip_tac >> Cases_on `inst.inst_opcode = PHI`
  >- metis_tac[wf_ssa_phi_label_ref] >>
  `mssa_inst_origin orig fn inst` by metis_tac[] >>
  pop_assum mp_tac >> pure_rewrite_tac[mssa_inst_origin_def] >> strip_tac >> gvs[] >>
  `MEM (Label l) inst'.inst_operands` by metis_tac[mssa_map_label_member] >>
  metis_tac[mssa_ordinary_data_label]
QED
