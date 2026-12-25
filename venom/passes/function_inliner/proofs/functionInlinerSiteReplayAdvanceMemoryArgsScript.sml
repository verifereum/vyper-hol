Theory functionInlinerSiteReplayAdvanceMemoryArgs
Ancestors
  functionInlinerSiteStep functionInlinerSiteRun functionInlinerSiteRel
  o1LowerDloadOccurrence o1LowerDloadJointScalar o1LowerDloadJointRelation ptrDiscipline
  unitShapeDefs contextCodegenRel venomExecSemantics venomInst venomWf venomState
  frameRelocationGuardedValues frameRelocationCleanOperands[qualified]
  finite_map list pred_set arithmetic

Theorem inl_advance_mload_ranges:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ i.inst_opcode = MLOAD /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\ occurrence_env_ok fl B owners f.if_occ f.if_prov /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo owners /\
  inl_dynamic_geometry fl dyn f.if_state t /\ step_inst_base i f.if_state = OK post ==>
  ?op v x y.
    i.inst_operands = [op] /\ i.inst_outputs = [v] /\
    j.inst_operands = [inl_map_operand f.if_var op] /\
    eval_operand op f.if_state = SOME x /\
    eval_operand (inl_map_operand f.if_var op) t = SOME y /\
    !k mask. k < 32 /\ w2n x + k NOTIN mask ==>
      inl_memory_demand sites dyn lo mask (w2n x + k) (w2n y + k)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?op v. i.inst_operands = [op] /\ i.inst_outputs = [v]` by
    fs[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS] >>
  `?x. eval_operand op f.if_state = SOME x` by
    (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
     simp[step_inst_base_opcode_eqs, exec_read1_def, AllCaseEqs()] >> metis_tac[]) >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET] /\ MEM op i.inst_operands` by simp[] >>
  drule_all inl_mapped_regular_operand >> strip_tac >>
  `op_taint tn op = {}` by
    (drule frameRelocationCleanOperandsTheory.taint_ok_operand_exclusion >> simp[]) >>
  `?io. mem_read_ops i = SOME io /\ io.iao_ofst = op` by simp[memLocDefsTheory.mem_read_ops_def] >>
  `MEM (w2n x,32) (source_memory_read_ranges i f.if_state)` by simp[source_memory_read_ranges_def] >>
  `inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) {} x y` by fs[] >>
  `!k mask. k < 32 /\ w2n x+k NOTIN mask ==>
     inl_memory_demand sites dyn lo mask (w2n x+k) (w2n y+k)` by
    (rpt strip_tac >> irule inl_fit_ordinary_range_demands >>
     (conj_tac >- first_assum ACCEPT_TAC) >>
     qexistsl_tac [`B`, `f.if_prov`, `f.if_occ`, `fl`, `f.if_fn`, `i`, `io`,
                   `32`, `op`, `owners`, `f.if_state`, `t`] >> fs[ld_joint_geometry_def] >> metis_tac[]) >>
  qexistsl_tac [`op`,`v`,`x`,`y`] >> fs[inl_operands_mapped_def]
QED

Theorem inl_advance_mload_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ i.inst_opcode = MLOAD /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\ occurrence_env_ok fl B owners f.if_occ f.if_prov /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo owners /\
  inl_dynamic_geometry fl dyn f.if_state t /\ step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (step_inst_base j t)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL inl_advance_mload_ranges) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`op`,`v`,`x`,`y`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  fs[inl_effect_outputs_def, inl_operands_mapped_def] >>
  `!k. k < 32 /\ w2n x+k NOTIN tn.t_mem ==>
     inl_memory_demand sites dyn lo tn.t_mem (w2n x+k) (w2n y+k)` by
    (ONCE_REWRITE_TAC[ADD_COMM] >> metis_tac[]) >>
  drule_all (SIMP_RULE bool_ss [LET_THM] inl_mload_step) >>
  simp[inl_effect_result_def, LET_THM]
QED
