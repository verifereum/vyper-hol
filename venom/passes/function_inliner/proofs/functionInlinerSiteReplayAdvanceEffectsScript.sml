Theory functionInlinerSiteReplayAdvanceEffects
Ancestors
  functionInlinerSiteReplayAdvanceCode functionInlinerSiteRun functionInlinerSiteStep
  functionInlinerSiteInv functionInlinerContract unitShapeDefs unitTransformDefs
  o1PassContract contextCodegenRel o1LowerDloadOccurrence ptrDiscipline memLocDefs
  allocaFrontierBound stackPlanTypes pointerConfinedDefs
  frameRelocationCleanValueSteps frameRelocationScalarSteps frameRelocationGuardedValues
  o1LowerDloadJointIdentity functionInlinerSiteRel
  venomWf venomInst venomState venomExecSemantics venomExecProofs finite_map list

(* Away from PHI and the control-transfer instructions, renaming leaves
   instruction arity unchanged. *)
Triviality inl_replay_value_wf:
  inst_wf i /\ ~MEM i.inst_opcode [JMP; JNZ; DJMP; PHI; INVOKE; DRET; OFFSET] /\
  j.inst_opcode = i.inst_opcode /\ inl_operands_mapped ren i j /\
  j.inst_outputs = MAP ren i.inst_outputs ==> inst_wf j
Proof
  simp[inl_operands_mapped_def] >> strip_tac >>
  qpat_x_assum `inst_wf i` mp_tac >>
  simp[inst_wf_def] >> Cases_on `i.inst_opcode` >>
  pure_rewrite_tac[opcode_case_def] >> simp[] >>
  rpt strip_tac >> gvs[inl_map_operand_def]
QED

Theorem inl_advance_value_code:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f rest a suspended sites dyn /\
  active_inst fn i s /\
  ~MEM i.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\
  ~is_param_opcode i.inst_opcode /\ i.inst_opcode <> DRET ==>
  inst_wf i /\ inst_shape_ok i /\ inst_wf a.ia_inst /\
  a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
  inl_effect_outputs f rest i a.ia_inst
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_shape_ok C /\ mem_inv raw_mem_ok C vs /\ inliner_site_fresh C ist` by fs[inliner_site_inv_def] >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `!g u v. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v` by
    (rpt gen_tac >> disch_tac >> irule inl_site_replay_disjoint >> metis_tac[]) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all inl_advance_source_code >> strip_tac >>
  `wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\ i.inst_opcode <> PHI` by fs[] >>
  drule_all inl_site_replay_value_code >> strip_tac >>
  drule_all inl_site_position_wf >> strip_tac >>
  `~MEM i.inst_opcode [JMP; JNZ; DJMP; PHI; INVOKE; DRET; OFFSET]` by fs[inst_shape_ok_def] >>
  `inst_wf a.ia_inst` by metis_tac[inl_replay_value_wf] >>
  simp[inl_effect_outputs_def]
QED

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

Theorem inl_advance_read1_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\
  MEM i.inst_opcode [DLOAD;BLOCKHASH;BLOBHASH;BALANCE;EXTCODESIZE;EXTCODEHASH;CALLDATALOAD] /\
  (!op x. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
     eval_operand (inl_map_operand f.if_var op) t = SOME x) /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?op v. i.inst_operands = [op] /\ i.inst_outputs = [v]` by
    (qpat_x_assum `inst_wf i` mp_tac >> qpat_x_assum `MEM i.inst_opcode _` mp_tac >>
     simp[] >> strip_tac >> simp[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS]) >>
  `?x. eval_operand op f.if_state = SOME x` by
    (qpat_x_assum `step_inst_base i f.if_state = OK post` mp_tac >>
     qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
     simp[step_inst_base_opcode_eqs, exec_read1_def, AllCaseEqs()] >> metis_tac[]) >>
  `eval_operand (inl_map_operand f.if_var op) t = SOME x` by fs[] >>
  qpat_x_assum `inl_effect_outputs _ _ _ _` (strip_assume_tac o REWRITE_RULE [inl_effect_outputs_def]) >>
  `j.inst_outputs = [f.if_var v] /\ j.inst_operands = [inl_map_operand f.if_var op] /\
   (!g u. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v)` by
    (qpat_x_assum `inl_operands_mapped _ _ _` (assume_tac o REWRITE_RULE [inl_operands_mapped_def]) >> simp[]) >>
  drule_all inl_read1_step >>
  disch_then (qspecl_then [`PG`, `HP`] (strip_assume_tac o SIMP_RULE bool_ss [LET_THM])) >>
  simp[inl_effect_result_def, LET_THM]
QED

Theorem inl_advance_read1_arguments:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\ active_inst fn i s /\
  opaque_use_ok fn /\ f.if_fn = fn /\ f.if_state = s /\
  f.if_occ = H /\ f.if_prov = G /\ f.if_tvar = tn.t_var /\
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  MEM i.inst_opcode [DLOAD;BLOCKHASH;BLOBHASH;BALANCE;EXTCODESIZE;EXTCODEHASH;CALLDATALOAD] ==>
  !op x. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
    eval_operand (inl_map_operand f.if_var op) t = SOME x
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_advance_occurrence_env >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  `eval_operand op s = SOME x` by metis_tac[] >>
  `~is_pointer_preserving_op i.inst_opcode /\
   ~MEM i.inst_opcode [INVOKE; LT; GT; EQ; ASSIGN; PHI; RET; RETFMP; DRET;
                        MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE] /\
   (FILTER ($= op) i.inst_operands = [op] ==>
     !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> op)` by
    fs[is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def] >>
  metis_tac[inl_replay_scalar_exact]
QED

(* Exact evaluation of the pure scalar operands, restricted to the code
   families which do not use a pointer base or intentionally carry taint. *)
Theorem inl_advance_clean_arguments:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\ active_inst fn i s /\
  opaque_use_ok fn /\ f.if_fn = fn /\ f.if_state = s /\
  f.if_occ = H /\ f.if_prov = G /\ f.if_tvar = tn.t_var /\
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  (clean_value_shape i \/ MEM i.inst_opcode [DLOAD;BLOCKHASH;BLOBHASH;BALANCE;
       EXTCODESIZE;EXTCODEHASH;CALLDATALOAD;NOP;ASSERT;ASSERT_UNREACHABLE]) /\
  ~MEM i.inst_opcode [ADD;SUB;MUL;LT;GT;EQ] ==>
  !op x. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
    op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = NONE /\ op_taint tn op = {} /\
    eval_operand (inl_map_operand f.if_var op) t = SOME x
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_advance_occurrence_env >> strip_tac >>
  `~is_pointer_preserving_op i.inst_opcode /\
   ~MEM i.inst_opcode [INVOKE; LT; GT; EQ; ASSIGN; PHI; RET; RETFMP; DRET;
                        MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE] /\
   mem_read_ops i = NONE /\ mem_write_ops i = NONE` by
    fs[clean_value_shape_def, scalar_binary_opcode_def, is_pointer_preserving_op_def,
       mem_read_ops_def, mem_write_ops_def] >>
  rpt gen_tac >> strip_tac >>
  `eval_operand op s = SOME x /\
   (FILTER ($= op) i.inst_operands = [op] ==>
     !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> op)` by
    metis_tac[optionTheory.NOT_NONE_SOME] >>
  metis_tac[inl_replay_scalar_exact]
QED

Triviality inl_advance_clean_source_args:
  inst_wf i /\
  (clean_value_shape i \/ MEM i.inst_opcode [ASSERT;ASSERT_UNREACHABLE]) /\
  step_inst_base i s = OK post ==>
  EVERY (\op. IS_SOME (eval_operand op s)) i.inst_operands
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `clean_value_shape i \/ _` (DISJ_CASES_THEN assume_tac)
  >- (qpat_x_assum `inst_wf _` kall_tac >>
      qpat_x_assum `clean_value_shape i` mp_tac >>
      simp[clean_value_shape_def, scalar_binary_opcode_def, LENGTH_EQ_NUM_compute] >>
      strip_tac >> gvs[] >> qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
      simp[step_inst_base_opcode_eqs, exec_pure1_def, exec_pure2_def, exec_pure3_def,
           AllCaseEqs(), optionTheory.IS_SOME_EXISTS, PULL_EXISTS] >> rpt strip_tac >> simp[]) >>
  fs[MEM] >> fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
  simp[step_inst_base_opcode_eqs, AllCaseEqs(), optionTheory.IS_SOME_EXISTS, PULL_EXISTS] >>
  rpt strip_tac >> simp[]
QED

Theorem inl_advance_clean_value_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ clean_value_shape i /\ inst_wf i /\
  (!op x. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
    op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = NONE /\ op_taint tn op = {} /\
    eval_operand (inl_map_operand f.if_var op) t = SOME x) /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?v. i.inst_outputs = [v]` by
    (qpat_x_assum `inst_wf i` mp_tac >> qpat_x_assum `clean_value_shape i` mp_tac >>
     simp[clean_value_shape_def, scalar_binary_opcode_def] >> strip_tac >>
     simp[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  `EVERY (\op. IS_SOME (eval_operand op f.if_state)) i.inst_operands` by
    (irule inl_advance_clean_source_args >> metis_tac[]) >>
  `EVERY (\op. op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = NONE /\
                op_taint tn op = {}) i.inst_operands` by
    (fs[EVERY_MEM, optionTheory.IS_SOME_EXISTS] >> metis_tac[]) >>
  `LIST_REL (\a b. !x. eval_operand a f.if_state = SOME x ==> eval_operand b t = SOME x)
    i.inst_operands j.inst_operands` by
    (fs[inl_operands_mapped_def, LIST_REL_EL_EQN, EL_MAP] >>
     metis_tac[EL_MEM]) >>
  fs[inl_effect_outputs_def] >> drule_all inl_clean_value_step >>
  disch_then (qspecl_then [`PG`, `HP`] (strip_assume_tac o SIMP_RULE bool_ss [LET_THM])) >>
  simp[inl_effect_result_def, LET_THM]
QED

Theorem inl_advance_identity_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\ inst_wf i /\
  MEM i.inst_opcode [NOP; ASSERT; ASSERT_UNREACHABLE] /\
  (i.inst_opcode <> NOP ==> !op x. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
     eval_operand (inl_map_operand f.if_var op) t = SOME x) /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `post = f.if_state /\ step_inst_base j t = OK t` by
    (Cases_on `i.inst_opcode = NOP` >-
       fs[step_inst_base_opcode_eqs] >>
     `MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` by fs[] >>
     `EVERY (\op. IS_SOME (eval_operand op f.if_state)) i.inst_operands` by
       (irule inl_advance_clean_source_args >> metis_tac[]) >>
     `LIST_REL (\a b. eval_operand a f.if_state = eval_operand b t) i.inst_operands j.inst_operands` by
       (fs[inl_operands_mapped_def, LIST_REL_EL_EQN, EL_MAP, EVERY_EL, optionTheory.IS_SOME_EXISTS] >>
        metis_tac[EL_MEM]) >>
     `i.inst_opcode = j.inst_opcode` by metis_tac[] >>
     drule_all inl_identity_step >> simp[]) >>
  drule_all ld_joint_identity_annotations >>
  disch_then (qspecl_then [`tn`, `f.if_state`, `f.if_owner`, `PG`, `HP`, `f.if_occ`, `f.if_prov`] mp_tac) >>
  simp[inl_effect_result_def, LET_THM] >> strip_tac >>
  qmatch_goalsub_abbrev_tac `f1::rest` >>
  `f1 = f` by simp[Abbr `f1`, inl_frame_component_equality] >> simp[]
QED
