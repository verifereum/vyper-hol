Theory functionInlinerSiteReplayAdvanceEffects
Ancestors
  functionInlinerSiteReplayAdvanceCode functionInlinerSiteRun functionInlinerSiteStep
  functionInlinerSiteInv functionInlinerContract unitShapeDefs unitTransformDefs
  o1PassContract contextCodegenRel o1LowerDloadOccurrence ptrDiscipline memLocDefs
  allocaFrontierBound stackPlanTypes pointerConfinedDefs
  frameRelocationCleanValueSteps frameRelocationScalarSteps frameRelocationGuardedValues
  o1LowerDloadJointIdentity functionInlinerSiteRel
  venomWf venomInst venomState venomExecSemantics venomExecProofs finite_map list

Theorem inl_advance_read0_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ inst_shape_ok i /\
  is_read0_opcode i.inst_opcode /\ i.inst_opcode <> MEMTOP /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `i.inst_operands = [] /\ j.inst_operands = []` by fs[inst_shape_ok_def, inl_operands_mapped_def] >>
  `?v. i.inst_outputs = [v]` by
    (qpat_x_assum `inst_wf i` mp_tac >>
     qpat_x_assum `is_read0_opcode i.inst_opcode` mp_tac >>
     Cases_on `i.inst_opcode` >> simp[is_read0_opcode_def, inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  fs[inl_effect_outputs_def] >> Cases_on `i.inst_opcode = GAS`
  >- (`j.inst_opcode = GAS` by simp[] >> drule_all inl_gas_step >>
      disch_then (qspecl_then [`PG`, `HP`] (strip_assume_tac o SIMP_RULE bool_ss [LET_THM])) >>
      simp[inl_effect_result_def, LET_THM]) >>
  drule_all inl_read0_step >>
  disch_then (qspecl_then [`PG`, `HP`] (strip_assume_tac o SIMP_RULE bool_ss [LET_THM])) >>
  simp[inl_effect_result_def, LET_THM]
QED

Theorem inl_advance_assign_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ i.inst_opcode = ASSIGN /\
  MEM i (fn_insts f.if_fn) /\ inl_available f.if_var f.if_state t /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?op v. i.inst_operands = [op] /\ i.inst_outputs = [v]` by
    fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  `?x. eval_operand op f.if_state = SOME x` by
    (Cases_on `eval_operand op f.if_state` >> simp[] >>
     qpat_x_assum `step_inst_base i f.if_state = OK post` mp_tac >>
     simp[Once step_inst_base_def]) >>
  `j.inst_opcode = ASSIGN /\ j.inst_outputs = [f.if_var v] /\
   j.inst_operands = [case op of Var u => Var (f.if_var u) | _ => op]` by
    (Cases_on `op` >> fs[inl_effect_outputs_def, inl_operands_mapped_def, inl_map_operand_def]) >>
  `!u w. lookup_var u f.if_state = SOME w /\ retpc_var f.if_fn u ==>
         ?y. lookup_var (f.if_var u) t = SOME y` by
    (qpat_x_assum `inl_available _ _ _` (strip_assume_tac o REWRITE_RULE [inl_available_def]) >>
     rpt strip_tac >> first_x_assum (qspec_then `u` mp_tac) >>
     Cases_on `lookup_var (f.if_var u) t` >> simp[]) >>
  fs[inl_effect_outputs_def] >> drule_all inl_assign_step >>
  disch_then (qspecl_then [`PG`, `HP`] (strip_assume_tac o SIMP_RULE bool_ss [LET_THM])) >>
  `s' = post` by fs[] >> gvs[inl_effect_result_def, LET_THM]
QED
