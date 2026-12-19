Theory algebraicOptProofs
Ancestors
  algebraicOptDefs venomWf venomFnScheduleRunner unitShapeDefs
  algebraicOptOffsetProofs algebraicOptMainRunProofs algebraicOptCmpRunProofs
  algebraicOptMainShapeProofs o1PassLift
  algebraicOptShapeProofs algebraicOptComposeProofs venomInst venomExecSemantics
  venomExecProofs passTransform passTransformProofs passSimulationProofs passSharedDefs list

Theorem ao_post_flip_cmp_control[local]:
  ((ao_post_flip_cmp_inst inst).inst_opcode = INVOKE <=> inst.inst_opcode = INVOKE) /\
  ((inst.inst_opcode = INVOKE \/ inst.inst_opcode = PHI) ==>
   ao_post_flip_cmp_inst inst = inst)
Proof
  Cases_on `inst.inst_operands` >> simp[ao_post_flip_cmp_inst_def] >>
  Cases_on `t` >> simp[ao_post_flip_cmp_inst_def] >>
  Cases_on `t'` >> simp[ao_post_flip_cmp_inst_def] >>
  IF_CASES_TAC >> gvs[is_comparator_def] >> simp[flip_comparison_opcode_def]
QED

Theorem ao_post_flip_cmp_step[local]:
  step_inst fuel ctx (ao_post_flip_cmp_inst inst) s = step_inst fuel ctx inst s
Proof
  Cases_on `inst.inst_opcode = INVOKE` >>
  simp[ao_post_flip_cmp_control, step_inst_non_invoke, ao_post_flip_cmp_base]
QED

Theorem ao_post_flip_cmp_exec_block[local]:
  !fuel ctx bb s. exec_block fuel ctx (block_map_transform ao_post_flip_cmp_inst bb) s =
    exec_block fuel ctx bb s
Proof
  rpt gen_tac >> measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >> gvs[] >>
  once_rewrite_tac[exec_block_def] >> simp[get_instruction_block_map_transform] >>
  Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  simp[ao_post_flip_cmp_step, ao_post_flip_cmp_inst_shape] >>
  Cases_on `step_inst fuel ctx inst s` >> simp[] >>
  Cases_on `is_terminator inst.inst_opcode` >> simp[] >>
  first_x_assum irule >> gvs[get_instruction_def, AllCaseEqs()] >> decide_tac
QED

Theorem ao_post_flip_cmp_run_block[local]:
  run_block fuel ctx (block_map_transform ao_post_flip_cmp_inst bb) s =
  run_block fuel ctx bb s
Proof
  irule run_block_block_map_transform_phi_preserving >>
  simp[EVERY_MEM, ao_post_flip_cmp_control, ao_post_flip_cmp_inst_shape,
       ao_post_flip_cmp_exec_block]
QED

Theorem ao_post_flip_cmp_run_blocks:
  run_blocks fuel ctx (ao_post_flip_cmp_function fn) s = run_blocks fuel ctx fn s
Proof
  `block_map_transform ao_post_flip_cmp_inst =
   (\bb. bb with bb_instructions := MAP ao_post_flip_cmp_inst bb.bb_instructions)` by
    simp[FUN_EQ_THM, block_map_transform_def] >>
  `ao_post_flip_cmp_function fn =
   function_map_transform (block_map_transform ao_post_flip_cmp_inst) fn` by
    simp[ao_post_flip_cmp_function_def, function_map_transform_def] >>
  pop_assum (fn th => REWRITE_TAC[th]) >>
  qpat_x_assum `block_map_transform ao_post_flip_cmp_inst = _` kall_tac >>
  irule run_blocks_fmap_xform_eq >>
  conj_tac >> simp[ao_post_flip_cmp_run_block] >> simp[block_map_transform_def]
QED
