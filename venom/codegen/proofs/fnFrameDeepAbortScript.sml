(*
 * gen_inst_abort_frame_sim_deep: fnFrameTerminal's gen_inst_abort_frame_sim for an instruction whose step Aborts, with
 * operands at any stack depth, repeated dead_stack_marker slots
 * (generated_plan_state_wf_marked) and only an address bound on the
 * plan's spill and restore offsets.  fnFrameDeep collects it with the
 * other instruction frame lemmas the block induction composes.
 *
 * TOP-LEVEL:
 *   gen_inst_abort_frame_sim_deep
 *)

Theory fnFrameDeepAbort
Ancestors
  planEmissionProps arithmetic
  deepResidualSim fnPlanPrefix fnFrameTerminalAbort deepInstSim asmRunBounded venomRunBounded
  fnFrameTerminalPrep generatedPrefixSim planSpillBounds stackOpSim
  stackModel stackPlanOps asmFrame asmIR emitSim frameViewFacts
  frameViewMemory regularMemorySim venomWf venomEffects allocMono
  venomMemProps preparedPrefixSim opcodeClass list
  genFrameSim frameRel contextCodegenRel
  codegenRel blockSimHelpers unitShapeDefs genBlockSim mixedPrefixSim
  stackPlanGen stackPlanTypes planExec asmSem venomExecSemantics venomState
  venomInst fcgDefs livenessDefs dfgDefs cfgDefs

(* fnFrameTerminalAbort$frame_entry_selected_prefix_sim over
   generated_plan_state_wf_marked, with operands at any stack depth and an
   address bound on the plan's spill and restore offsets. *)
Theorem frame_entry_selected_prefix_sim_marked:
  !opc operands lo ps nl iops prepared dfg selected rops arranged spillbase
    fn ra vs cplan ops suffix ctx rest mem0 st prog r final o2pc.
  opc <> INVOKE /\
  (!l. MEM (Label l) operands ==> IS_SOME (FLOOKUP lo l)) /\
  (!op. MEM op operands /\ is_var_operand op ==>
    IS_SOME (stack_get_depth op ps.ps_stack) \/
    IS_SOME (FLOOKUP ps.ps_spilled op)) /\
  emit_input_plan opc operands nl ps = (iops,prepared) /\
  reorder_plan dfg selected prepared = (rops,arranged) /\
  PERM operands selected /\ LENGTH operands <= 16 /\
  LENGTH operands <= LENGTH prepared.ps_stack /\
  generated_plan_state_wf_marked spillbase ps /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) operands /\
  (!op at. MEM op operands /\
    (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at operands) /\
    operand_equiv dfg op at ==>
    operand_val (frame_view fn ra vs) lo op = operand_val (frame_view fn ra vs) lo at) /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  ops = iops ++ rops ++ suffix /\
  fn_frame_inv ctx cplan lo fn ra rest mem0 ps vs st /\
  asm_block_at prog st.as_pc (execute_plan cplan.cp_initial_fmp ops) /\
  MEM r cplan.cp_regions /\
  r.sr_spill_base <= final.ps_alloc.sa_spill_base /\
  final.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  arranged.ps_alloc.sa_spill_base = final.ps_alloc.sa_spill_base /\
  arranged.ps_alloc.sa_next_offset <= final.ps_alloc.sa_next_offset ==>
  plan_state_residual_wf_marked spillbase selected (LENGTH selected) arranged /\
  arranged.ps_stack = stack_pop (LENGTH selected) arranged.ps_stack ++ selected /\
  ?mid.
    asm_steps lo o2pc prog (LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops))) st =
      AsmOK (mid with as_stack := mid.as_stack ++ rest) /\
    venom_asm_rel lo arranged
      (frame_view fn ra vs with vs_memory := st.as_memory) mid /\
    context_memory_rel cplan vs.vs_memory mid.as_memory /\
    mid.as_pc = st.as_pc + LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops)) /\
    venom_asm_terminal_rel vs (mid with as_stack := mid.as_stack ++ rest)
Proof
  rpt gen_tac >> strip_tac >>
  `!op. MEM op operands /\ is_var_operand op ==>
    MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled` by
    (rpt strip_tac >>
     qpat_x_assum `!op. MEM op _ /\ is_var_operand op ==> _` drule >>
     simp[] >> strip_tac
     >- (fs[stack_get_depth_def, optionTheory.IS_SOME_EXISTS] >>
         drule stack_find_el >> drule planWfTheory.stack_find_bound >>
         metis_tac[MEM_EL, MEM_REVERSE]) >>
     Cases_on `op IN FDOM ps.ps_spilled` >> fs[finite_mapTheory.FLOOKUP_DEF]) >>
  `residual_budget_wf_marked spillbase [] ps` by
    metis_tac[generated_plan_state_wf_marked_residual_nil] >>
  `plan_slots_bounded spillbase ps /\ spill_alloc_layout_wf ps.ps_alloc ps.ps_spilled` by
    fs[generated_plan_state_wf_marked_def] >>
  `EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) (iops ++ rops)` by
    gvs[EVERY_APPEND] >>
  `asm_block_at prog st.as_pc (execute_plan cplan.cp_initial_fmp (iops ++ rops))` by
    (qpat_x_assum `asm_block_at prog st.as_pc _` mp_tac >>
     simp[execute_plan_append, asm_block_at_append]) >>
  drule fn_frame_inv_local_state >> strip_tac >>
  `context_memory_rel cplan vs.vs_memory st.as_memory` by
    fs[fn_frame_inv_def, context_venom_asm_rel_def, frame_view_def] >>
  `!op. operand_val (frame_view fn ra vs with vs_memory := st.as_memory) lo op =
        operand_val (frame_view fn ra vs) lo op` by
    (Cases >> simp[operand_val_def]) >>
  `!op at. MEM op operands /\
    (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at operands) /\
    operand_equiv dfg op at ==>
    operand_val (frame_view fn ra vs with vs_memory := st.as_memory) lo op =
    operand_val (frame_view fn ra vs with vs_memory := st.as_memory) lo at` by
    (simp[] >> metis_tac[]) >>
  `asm_block_at prog (st with as_stack := top).as_pc
     (execute_plan cplan.cp_initial_fmp (iops ++ rops))` by simp[] >>
  drule_all selected_prefix_prepared_sim_marked >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  simp[] >>
  drule_all prepared_local_run_frame_context >> strip_tac >>
  qexists `st'` >> gvs[] >>
  qpat_x_assum `venom_asm_rel lo arranged _ st'` mp_tac >>
  simp[venom_asm_rel_def, venom_asm_terminal_rel_def, frame_view_def]
QED


Theorem gen_inst_revert_frame_sim_deep:
  !inst cplan vs fn r final base ps nl lo ra dfg ops ctx rest mem0 st
    lv cfg halting term label prog fuel a vs' o2pc.
  inst.inst_opcode = REVERT /\
  source_memory_reads_disjoint cplan inst vs /\
  opaque_use_ok fn /\ MEM inst (fn_insts fn) /\ inst_wf inst /\
  MEM r cplan.cp_regions /\
  r.sr_spill_base <= final.ps_alloc.sa_spill_base /\
  final.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  generated_plan_state_wf_marked base ps /\
  LENGTH (compute_operands inst) <= 16 /\
  LENGTH (compute_operands inst) <= LENGTH (SND
    (emit_input_plan inst.inst_opcode (compute_operands inst) nl ps)).ps_stack /\
  (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
    IS_SOME (stack_get_depth op ps.ps_stack) \/
    IS_SOME (FLOOKUP ps.ps_spilled op)) /\
  (!l. MEM (Label l) (compute_operands inst) ==> IS_SOME (FLOOKUP lo l)) /\
  (!op. MEM op (compute_operands inst) ==>
    eval_operand op (frame_view fn ra vs) = operand_val (frame_view fn ra vs) lo op) /\
  (!op at. MEM op (compute_operands inst) /\
    (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at (compute_operands inst)) /\
    operand_equiv dfg op at ==>
    operand_val (frame_view fn ra vs) lo op = operand_val (frame_view fn ra vs) lo at) /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) (compute_operands inst) /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  fn_frame_inv ctx cplan lo fn ra rest mem0 ps vs st /\
  generate_inst_plan lv dfg cfg fn inst nl halting term label ps = SOME (ops, final) /\
  asm_block_at prog st.as_pc (execute_plan cplan.cp_initial_fmp ops) /\
  step_inst fuel ctx inst vs = Abort a vs' ==>
  ?n out. n <= LENGTH (execute_plan cplan.cp_initial_fmp ops) + 7 /\ a = Revert_abort /\ asm_steps lo o2pc prog n st = AsmRevert out /\
    venom_asm_terminal_rel vs' out /\ create_safe_prefix lo o2pc prog n st
Proof
  rpt gen_tac >> strip_tac >>
  drule_all step_inst_revert_abort >> strip_tac >>
  `inst.inst_outputs = []` by gvs[inst_wf_def] >>
  `generate_regular_inst_plan lv dfg cfg fn inst nl halting term label ps =
    (ops,final)` by
    gvs[generate_inst_plan_def, is_param_opcode_def] >>
  `venom_to_evm_name inst.inst_opcode = SOME "REVERT"` by
    simp[venom_to_evm_name_def] >>
  drule_all regular_plan_selected_prefix >>
  disch_then (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)) >>
  gvs[is_commutative_def] >>
  `r.sr_spill_base <= arranged.ps_alloc.sa_spill_base /\
   arranged.ps_alloc.sa_next_offset <= r.sr_spill_end` by
    gvs[release_dead_spills_spill_base, release_dead_spills_next_offset] >>
  suspend "decomposed"
QED

Resume gen_inst_revert_frame_sim_deep[decomposed]:
  `EVERY plan_admin_op (iops ++ rops)` by
    (simp[EVERY_APPEND] >> metis_tac[emit_input_plan_admin, reorder_plan_admin]) >>
  `create_safe_prefix lo o2pc prog
     (LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops))) st` by
    (irule plan_admin_create_safe_prefix >>
     qexistsl_tac [`cplan.cp_initial_fmp`, `iops ++ rops`] >>
     simp[] >> gvs[execute_plan_append, asm_block_at_append]) >>
  rename1 `generated_plan_state_wf_marked spillbase ps` >>
  `asm_block_at prog (st.as_pc + LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops)))
     [AsmOp "REVERT"]` by
    (qpat_x_assum `asm_block_at _ _ _` mp_tac >>
     simp[execute_plan_append, execute_plan_def, exec_stack_op_def, asm_block_at_append]) >>
  `plan_state_residual_wf_marked spillbase (compute_operands inst)
     (LENGTH (compute_operands inst)) arranged /\
   arranged.ps_stack = stack_pop (LENGTH (compute_operands inst)) arranged.ps_stack ++
     compute_operands inst /\
   ?mid. asm_steps lo o2pc prog
     (LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops))) st =
       AsmOK (mid with as_stack := mid.as_stack ++ rest) /\
     venom_asm_rel lo arranged
       (frame_view fn ra vs with vs_memory := st.as_memory) mid /\
     context_memory_rel cplan vs.vs_memory mid.as_memory /\
     mid.as_pc = st.as_pc + LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops)) /\
     venom_asm_terminal_rel vs (mid with as_stack := mid.as_stack ++ rest)` by
    (irule frame_entry_selected_prefix_sim_marked >>
     simp[] >> rpt conj_tac
     >- (qexistsl_tac [`arranged`, `r`] >> simp[])
     >~ [`asm_block_at`] >- (qexists `[SOEmit "REVERT"]` >> gvs[EVERY_APPEND]) >>
     goal_assum (drule_at (Pat `reorder_plan _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `emit_input_plan _ _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
     simp[sortingTheory.PERM_REFL] >> metis_tac[]) >>
  suspend "prepared"
QED

Resume gen_inst_revert_frame_sim_deep[prepared]:
  `create_safe_prefix lo o2pc prog 1
     (mid with as_stack := mid.as_stack ++ rest)` by
    (irule asm_block_create_safe_prefix >> qexists `[AsmOp "REVERT"]` >>
     simp[create_safe_def] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
  `!op. operand_val (frame_view fn ra vs with vs_memory := st.as_memory) lo op =
        operand_val (frame_view fn ra vs) lo op` by
    (Cases >> simp[operand_val_def]) >>
  `eval_operands inst.inst_operands (frame_view fn ra vs with vs_memory := st.as_memory) =
    SOME [off_val; sz_val]` by
    (drule abort_operands_frame_view >> simp[eval_operands_def]) >>
  `mid.as_stack = [off_val; sz_val] ++ DROP (LENGTH inst.inst_operands) mid.as_stack` by
    (irule arranged_eval_operands_stack >>
     conj_tac
     >- (gvs[compute_operands_def, EVERY_MEM, MEM_REVERSE] >> metis_tac[]) >>
     goal_assum (drule_at (Pat `venom_asm_rel _ _ _ _`)) >>
     qexists `stack_pop (LENGTH (compute_operands inst)) arranged.ps_stack` >>
     gvs[compute_operands_def, python_stack_operands_def, ir_specific_operand_order_def,
       eval_operand_with_memory] >>
     metis_tac[]) >>
  `TAKE (w2n sz_val) (DROP (w2n off_val) mid.as_memory ++ REPLICATE (w2n sz_val) 0w) =
   TAKE (w2n sz_val) (DROP (w2n off_val) vs.vs_memory ++ REPLICATE (w2n sz_val) 0w)` by
    (irule revert_context_payload_agree >> goal_assum (drule_at Any) >>
     simp[] >> metis_tac[]) >>
  `?out. asm_steps lo o2pc prog 1 (mid with as_stack := mid.as_stack ++ rest) = AsmRevert out /\
    venom_asm_terminal_rel
      (revert_state (set_returndata
        (TAKE (w2n sz_val) (DROP (w2n off_val) vs.vs_memory ++ REPLICATE (w2n sz_val) 0w)) vs)) out` by
    (irule terminal_revert_step_payload >>
     simp[] >> conj_tac
     >- (qexists `DROP (LENGTH inst.inst_operands) mid.as_stack ++ rest` >>
         metis_tac[APPEND_ASSOC, APPEND]) >>
     metis_tac[arithmeticTheory.ADD_COMM]) >>
  qexistsl_tac [`LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops)) + 1`, `out`] >>
  conj_tac >- simp[execute_plan_append, execute_plan_def, exec_stack_op_def] >>
  simp[] >> conj_tac
  >- (irule asm_steps_compose_revert >> goal_assum (drule_at Any) >> simp[]) >>
  irule create_safe_prefix_compose >> goal_assum (drule_at Any) >> simp[]
QED

Finalise gen_inst_revert_frame_sim_deep

Theorem gen_inst_assert_frame_sim_deep:
  !inst cplan vs fn r final base ps nl lo ra dfg ops ctx rest mem0 st
    lv cfg halting term label prog fuel a vs' o2pc.
  inst.inst_opcode = ASSERT /\
  opaque_use_ok fn /\ MEM inst (fn_insts fn) /\ inst_wf inst /\
  MEM r cplan.cp_regions /\
  r.sr_spill_base <= final.ps_alloc.sa_spill_base /\
  final.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  generated_plan_state_wf_marked base ps /\
  LENGTH (compute_operands inst) <= 16 /\
  LENGTH (compute_operands inst) <= LENGTH (SND
    (emit_input_plan inst.inst_opcode (compute_operands inst) nl ps)).ps_stack /\
  (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
    IS_SOME (stack_get_depth op ps.ps_stack) \/
    IS_SOME (FLOOKUP ps.ps_spilled op)) /\
  (!l. MEM (Label l) (compute_operands inst) ==> IS_SOME (FLOOKUP lo l)) /\
  (!op. MEM op (compute_operands inst) ==>
    eval_operand op (frame_view fn ra vs) = operand_val (frame_view fn ra vs) lo op) /\
  (!op at. MEM op (compute_operands inst) /\
    (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at (compute_operands inst)) /\
    operand_equiv dfg op at ==>
    operand_val (frame_view fn ra vs) lo op = operand_val (frame_view fn ra vs) lo at) /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) (compute_operands inst) /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  (?off pc. FLOOKUP lo "revert" = SOME off /\ off < dimword(:256) /\
    FLOOKUP o2pc off = SOME pc /\
    asm_block_at prog pc (execute_plan cplan.cp_initial_fmp revert_postamble)) /\
  fn_frame_inv ctx cplan lo fn ra rest mem0 ps vs st /\
  generate_inst_plan lv dfg cfg fn inst nl halting term label ps = SOME (ops, final) /\
  asm_block_at prog st.as_pc (execute_plan cplan.cp_initial_fmp ops) /\
  step_inst fuel ctx inst vs = Abort a vs' ==>
  ?n out. n <= LENGTH (execute_plan cplan.cp_initial_fmp ops) + 7 /\ a = Revert_abort /\ asm_steps lo o2pc prog n st = AsmRevert out /\
    venom_asm_terminal_rel vs' out /\
    create_safe_prefix lo o2pc prog n st
Proof
  rpt gen_tac >> strip_tac >>
  drule_all step_inst_assert_abort >> strip_tac >>
  drule_all assert_plan_decompose >> strip_tac >>
  rename1 `reorder_plan dfg [cond] prepared = (rops,arranged)` >>
  rename1 `emit_input_plan ASSERT [cond] nl ps = (iops,prepared)` >>
  suspend "decomposed"
QED

Resume gen_inst_assert_frame_sim_deep[decomposed]:
  rename1 `generated_plan_state_wf_marked spillbase ps` >>
  `asm_block_at prog (st.as_pc + LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops)))
     [AsmOp "ISZERO"; AsmPushLabel "revert"; AsmOp "JUMPI"]` by
    (qpat_x_assum `asm_block_at prog st.as_pc _` mp_tac >>
     once_rewrite_tac[GSYM APPEND_ASSOC] >>
     simp[execute_plan_append, execute_plan_def, exec_stack_op_def, asm_block_at_append]) >>
  `plan_state_residual_wf_marked spillbase [cond] (LENGTH [cond]) arranged /\
   arranged.ps_stack = stack_pop (LENGTH [cond]) arranged.ps_stack ++ [cond] /\
   ?mid. asm_steps lo o2pc prog
     (LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops))) st =
       AsmOK (mid with as_stack := mid.as_stack ++ rest) /\
     venom_asm_rel lo arranged
       (frame_view fn ra vs with vs_memory := st.as_memory) mid /\
     context_memory_rel cplan vs.vs_memory mid.as_memory /\
     mid.as_pc = st.as_pc + LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops)) /\
     venom_asm_terminal_rel vs (mid with as_stack := mid.as_stack ++ rest)` by
    (irule frame_entry_selected_prefix_sim_marked >>
     simp[] >> rpt conj_tac
     >- (qexistsl_tac [`final`, `r`] >>
         gvs[release_dead_spills_spill_base, release_dead_spills_next_offset])
     >~ [`asm_block_at`] >- (qexists `[SOEmit "ISZERO"; SOPushLabel "revert"; SOEmit "JUMPI"]` >> gvs[EVERY_APPEND]) >>
     goal_assum (drule_at (Pat `reorder_plan _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `emit_input_plan _ _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
     gvs[sortingTheory.PERM_REFL] >> metis_tac[]) >>
  suspend "prepared"
QED

Resume gen_inst_assert_frame_sim_deep[prepared]:
  `EVERY plan_admin_op (iops ++ rops)` by
    (simp[EVERY_APPEND] >> metis_tac[emit_input_plan_admin, reorder_plan_admin]) >>
  `asm_block_at prog st.as_pc
     (execute_plan cplan.cp_initial_fmp (iops ++ rops))` by
    (qpat_x_assum `asm_block_at prog st.as_pc _` mp_tac >>
     simp[execute_plan_append, asm_block_at_append]) >>
  `create_safe_prefix lo o2pc prog
     (LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops))) st` by
    (irule plan_admin_create_safe_prefix >> metis_tac[LESS_EQ_REFL]) >>
  qpat_x_assum `asm_block_at prog st.as_pc
    (execute_plan cplan.cp_initial_fmp (iops ++ rops))` kall_tac >>
  `!op. operand_val (frame_view fn ra vs with vs_memory := st.as_memory) lo op =
        operand_val (frame_view fn ra vs) lo op` by
    (Cases >> simp[operand_val_def]) >>
  `eval_operands inst.inst_operands (frame_view fn ra vs with vs_memory := st.as_memory) =
    SOME [0w]` by
    (drule abort_operands_frame_view >> simp[eval_operands_def]) >>
  `mid.as_stack = [0w] ++ DROP (LENGTH inst.inst_operands) mid.as_stack` by
    (irule arranged_eval_operands_stack >>
     conj_tac
     >- (gvs[compute_operands_def, EVERY_MEM, MEM_REVERSE] >> metis_tac[]) >>
     goal_assum (drule_at (Pat `venom_asm_rel _ _ _ _`)) >>
     qexists `stack_pop 1 arranged.ps_stack` >>
     gvs[compute_operands_def, python_stack_operands_def, ir_specific_operand_order_def,
       eval_operand_with_memory] >> metis_tac[]) >>
  `?out. asm_steps lo o2pc prog 7 (mid with as_stack := mid.as_stack ++ rest) = AsmRevert out /\
    venom_asm_terminal_rel (halt_state (set_returndata [] vs)) out /\
    create_safe_prefix lo o2pc prog 7 (mid with as_stack := mid.as_stack ++ rest)` by
    (irule asm_assert_zero_revert >>
     simp[] >> rpt conj_tac
     >- (qexists `DROP (LENGTH inst.inst_operands) mid.as_stack ++ rest` >>
         metis_tac[APPEND, APPEND_ASSOC])
     >- (qexists `cplan.cp_initial_fmp` >> simp[]) >>
     metis_tac[arithmeticTheory.ADD_COMM]) >>
  qexistsl_tac [`LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops)) + 7`, `out`] >>
  conj_tac >- simp[execute_plan_append, execute_plan_def, exec_stack_op_def] >>
  simp[] >> conj_tac
  >- (irule asm_steps_compose_revert >> goal_assum (drule_at Any) >> simp[]) >>
  irule create_safe_prefix_compose >> goal_assum (drule_at Any) >> simp[]
QED

Finalise gen_inst_assert_frame_sim_deep

Theorem gen_inst_assert_unreachable_frame_sim_deep:
  !inst cplan vs fn r final base ps nl lo ra dfg ops ctx rest mem0 st
    lv cfg halting term label prog fuel a vs' o2pc.
  inst.inst_opcode = ASSERT_UNREACHABLE /\
  opaque_use_ok fn /\ MEM inst (fn_insts fn) /\ inst_wf inst /\
  MEM r cplan.cp_regions /\
  r.sr_spill_base <= final.ps_alloc.sa_spill_base /\
  final.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  generated_plan_state_wf_marked base ps /\
  LENGTH (compute_operands inst) <= 16 /\
  LENGTH (compute_operands inst) <= LENGTH (SND
    (emit_input_plan inst.inst_opcode (compute_operands inst) nl ps)).ps_stack /\
  (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
    IS_SOME (stack_get_depth op ps.ps_stack) \/
    IS_SOME (FLOOKUP ps.ps_spilled op)) /\
  (!l. MEM (Label l) (compute_operands inst) ==> IS_SOME (FLOOKUP lo l)) /\
  (!op. MEM op (compute_operands inst) ==>
    eval_operand op (frame_view fn ra vs) = operand_val (frame_view fn ra vs) lo op) /\
  (!op at. MEM op (compute_operands inst) /\
    (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at (compute_operands inst)) /\
    operand_equiv dfg op at ==>
    operand_val (frame_view fn ra vs) lo op = operand_val (frame_view fn ra vs) lo at) /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) (compute_operands inst) /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  (!lbl i. i < LENGTH (execute_plan cplan.cp_initial_fmp ops) /\
    EL i (execute_plan cplan.cp_initial_fmp ops) = AsmLabel lbl ==>
    ?off. FLOOKUP lo lbl = SOME off /\ off < dimword(:256) /\
      FLOOKUP o2pc off = SOME (st.as_pc + i)) /\
  fn_frame_inv ctx cplan lo fn ra rest mem0 ps vs st /\
  generate_inst_plan lv dfg cfg fn inst nl halting term label ps = SOME (ops, final) /\
  asm_block_at prog st.as_pc (execute_plan cplan.cp_initial_fmp ops) /\
  step_inst fuel ctx inst vs = Abort a vs' ==>
  ?n out. n <= LENGTH (execute_plan cplan.cp_initial_fmp ops) + 7 /\ a = ExHalt_abort /\ asm_steps lo o2pc prog n st = AsmFault out /\
    venom_asm_terminal_rel vs' out /\ create_safe_prefix lo o2pc prog n st
Proof
  rpt gen_tac >> strip_tac >>
  drule_all step_inst_assert_unreachable_abort >> strip_tac >>
  drule_all assert_unreachable_plan_decompose >> strip_tac >>
  rename1 `reorder_plan dfg [cond] prepared = (rops,arranged)` >>
  rename1 `emit_input_plan ASSERT_UNREACHABLE [cond] nl ps = (iops,prepared)` >>
  rename1 `fresh_label "reachable" _ = (endlabel,after)` >>
  `after.ps_alloc = arranged.ps_alloc` by
    gvs[fresh_label_def, plan_state_component_equality] >>
  suspend "decomposed"
QED

Resume gen_inst_assert_unreachable_frame_sim_deep[decomposed]:
  rename1 `generated_plan_state_wf_marked spillbase ps` >>
  `asm_block_at prog (st.as_pc + LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops)))
     [AsmPushLabel endlabel; AsmOp "JUMPI"; AsmOp "INVALID"; AsmLabel endlabel]` by
    (qpat_x_assum `asm_block_at prog st.as_pc _` mp_tac >>
     once_rewrite_tac[GSYM APPEND_ASSOC] >>
     simp[execute_plan_append, execute_plan_def, exec_stack_op_def, asm_block_at_append]) >>
  `?off. FLOOKUP lo endlabel = SOME off` by
    (qpat_x_assum `!lbl i. _` (qspecl_then [`endlabel`,
       `LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops)) + 3`] mp_tac) >>
     simp[execute_plan_append, execute_plan_def, exec_stack_op_def, EL_APPEND_EQN,
       LENGTH_APPEND, APPEND_ASSOC] >> metis_tac[]) >>
  `plan_state_residual_wf_marked spillbase [cond] (LENGTH [cond]) arranged /\
   arranged.ps_stack = stack_pop (LENGTH [cond]) arranged.ps_stack ++ [cond] /\
   ?mid. asm_steps lo o2pc prog
     (LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops))) st =
       AsmOK (mid with as_stack := mid.as_stack ++ rest) /\
     venom_asm_rel lo arranged
       (frame_view fn ra vs with vs_memory := st.as_memory) mid /\
     context_memory_rel cplan vs.vs_memory mid.as_memory /\
     mid.as_pc = st.as_pc + LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops)) /\
     venom_asm_terminal_rel vs (mid with as_stack := mid.as_stack ++ rest)` by
    (irule frame_entry_selected_prefix_sim_marked >>
     simp[] >> rpt conj_tac
     >- (qexistsl_tac [`final`, `r`] >>
         gvs[release_dead_spills_spill_base, release_dead_spills_next_offset])
     >~ [`asm_block_at`] >- (qexists `[SOPushLabel endlabel; SOEmit "JUMPI"; SOEmit "INVALID"; SOLabel endlabel]` >> gvs[EVERY_APPEND]) >>
     goal_assum (drule_at (Pat `reorder_plan _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `emit_input_plan _ _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
     gvs[sortingTheory.PERM_REFL] >> metis_tac[]) >>
  suspend "prepared"
QED

Resume gen_inst_assert_unreachable_frame_sim_deep[prepared]:
  `EVERY plan_admin_op (iops ++ rops)` by
    (simp[EVERY_APPEND] >> metis_tac[emit_input_plan_admin, reorder_plan_admin]) >>
  `asm_block_at prog st.as_pc
     (execute_plan cplan.cp_initial_fmp (iops ++ rops))` by
    (qpat_x_assum `asm_block_at prog st.as_pc _` mp_tac >>
     simp[execute_plan_append, asm_block_at_append]) >>
  `create_safe_prefix lo o2pc prog
     (LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops))) st` by
    (irule plan_admin_create_safe_prefix >> metis_tac[LESS_EQ_REFL]) >>
  qpat_x_assum `asm_block_at prog st.as_pc
    (execute_plan cplan.cp_initial_fmp (iops ++ rops))` kall_tac >>
  `!op. operand_val (frame_view fn ra vs with vs_memory := st.as_memory) lo op =
        operand_val (frame_view fn ra vs) lo op` by
    (Cases >> simp[operand_val_def]) >>
  `eval_operands inst.inst_operands (frame_view fn ra vs with vs_memory := st.as_memory) =
    SOME [0w]` by
    (drule abort_operands_frame_view >> simp[eval_operands_def]) >>
  `mid.as_stack = [0w] ++ DROP (LENGTH inst.inst_operands) mid.as_stack` by
    (irule arranged_eval_operands_stack >>
     conj_tac
     >- (gvs[compute_operands_def, EVERY_MEM, MEM_REVERSE] >> metis_tac[]) >>
     goal_assum (drule_at (Pat `venom_asm_rel _ _ _ _`)) >>
     qexists `stack_pop 1 arranged.ps_stack` >>
     gvs[compute_operands_def, python_stack_operands_def, ir_specific_operand_order_def,
       eval_operand_with_memory] >> metis_tac[]) >>
  `?out. asm_steps lo o2pc prog 3 (mid with as_stack := mid.as_stack ++ rest) = AsmFault out /\
    venom_asm_terminal_rel (vs with <|vs_returndata := []; vs_halted := T|>) out /\
    create_safe_prefix lo o2pc prog 3 (mid with as_stack := mid.as_stack ++ rest)` by
    (irule terminal_pushlabel_jumpi_invalid >>
     simp[] >> conj_tac
     >- (qexists `DROP (LENGTH inst.inst_operands) mid.as_stack ++ rest` >>
         metis_tac[APPEND, APPEND_ASSOC]) >>
     qexistsl_tac [`endlabel`, `off`] >>
     simp[] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
  qexistsl_tac [`LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops)) + 3`, `out`] >>
  conj_tac >- simp[execute_plan_append, execute_plan_def, exec_stack_op_def] >>
  simp[halt_state_def, set_returndata_def] >> conj_tac
  >- (irule asm_steps_compose_fault >> goal_assum (drule_at Any) >> simp[]) >>
  irule create_safe_prefix_compose >> goal_assum (drule_at Any) >> simp[]
QED

Finalise gen_inst_assert_unreachable_frame_sim_deep

Theorem gen_inst_invalid_frame_sim_deep:
  !inst cplan vs fn r final base ps nl lo ra dfg ops ctx rest mem0 st
    lv cfg halting term label prog fuel a vs' o2pc.
  inst.inst_opcode = INVALID /\ inst_wf inst /\
  MEM r cplan.cp_regions /\
  r.sr_spill_base <= final.ps_alloc.sa_spill_base /\
  final.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  generated_plan_state_wf_marked base ps /\
  LENGTH (compute_operands inst) <= 16 /\
  LENGTH (compute_operands inst) <= LENGTH (SND
    (emit_input_plan inst.inst_opcode (compute_operands inst) nl ps)).ps_stack /\
  (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
    IS_SOME (stack_get_depth op ps.ps_stack) \/
    IS_SOME (FLOOKUP ps.ps_spilled op)) /\
  (!l. MEM (Label l) (compute_operands inst) ==> IS_SOME (FLOOKUP lo l)) /\
  (!op at. MEM op (compute_operands inst) /\
    (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at (compute_operands inst)) /\
    operand_equiv dfg op at ==>
    operand_val (frame_view fn ra vs) lo op = operand_val (frame_view fn ra vs) lo at) /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) (compute_operands inst) /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  fn_frame_inv ctx cplan lo fn ra rest mem0 ps vs st /\
  generate_inst_plan lv dfg cfg fn inst nl halting term label ps = SOME (ops, final) /\
  asm_block_at prog st.as_pc (execute_plan cplan.cp_initial_fmp ops) /\
  step_inst fuel ctx inst vs = Abort a vs' ==>
  ?n out. n <= LENGTH (execute_plan cplan.cp_initial_fmp ops) + 7 /\ a = ExHalt_abort /\ asm_steps lo o2pc prog n st = AsmFault out /\
    venom_asm_terminal_rel vs' out /\ create_safe_prefix lo o2pc prog n st
Proof
  rpt gen_tac >> strip_tac >>
  `generate_regular_inst_plan lv dfg cfg fn inst nl halting term label ps = (ops,final)` by
    (qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     simp[generate_inst_plan_def] >>
     `~is_pre_codegen_opcode INVALID /\ ~is_param_opcode INVALID` by EVAL_TAC >> simp[]) >>
  `inst.inst_outputs = []` by gvs[inst_wf_def] >>
  `a = ExHalt_abort /\ vs' = halt_state (set_returndata [] vs)` by
    (qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
     simp[Once venomExecSemanticsTheory.step_inst_def, is_terminator_def] >>
     simp[Once venomExecSemanticsTheory.step_inst_base_def]) >>
  `?iops prepared rops arranged.
    emit_input_plan inst.inst_opcode (compute_operands inst) nl ps = (iops,prepared) /\
    reorder_plan dfg (compute_operands inst) prepared = (rops,arranged) /\
    ops = iops ++ rops ++ [SOEmit "INVALID"] /\
    final = release_dead_spills nl
      (arranged with ps_stack := stack_pop (LENGTH (compute_operands inst)) arranged.ps_stack)` by
    (qpat_x_assum `generate_regular_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     simp[generate_regular_inst_plan_def, is_commutative_def,
       generate_emit_ops_def, venom_to_evm_name_def] >>
     rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >> metis_tac[]) >>
  suspend "decomposed"
QED

Resume gen_inst_invalid_frame_sim_deep[decomposed]:
  `EVERY plan_admin_op (iops ++ rops)` by
    (simp[EVERY_APPEND] >> metis_tac[emit_input_plan_admin, reorder_plan_admin]) >>
  `asm_block_at prog st.as_pc
     (execute_plan cplan.cp_initial_fmp (iops ++ rops))` by
    (qpat_assum `asm_block_at prog st.as_pc _` mp_tac >>
     simp[execute_plan_append, asm_block_at_append] >>
     gvs[execute_plan_append, asm_block_at_append]) >>
  `create_safe_prefix lo o2pc prog
     (LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops))) st` by
    (irule plan_admin_create_safe_prefix >> metis_tac[LESS_EQ_REFL]) >>
  qpat_x_assum `asm_block_at prog st.as_pc
    (execute_plan cplan.cp_initial_fmp (iops ++ rops))` kall_tac >>
  rename1 `generated_plan_state_wf_marked spillbase ps` >>
  `asm_block_at prog (st.as_pc + LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops)))
     [AsmOp "INVALID"]` by
    (qpat_x_assum `asm_block_at prog st.as_pc _` mp_tac >>
     once_rewrite_tac[GSYM APPEND_ASSOC] >>
     simp[execute_plan_append, execute_plan_def, exec_stack_op_def, asm_block_at_append]) >>
  `plan_state_residual_wf_marked spillbase (compute_operands inst)
       (LENGTH (compute_operands inst)) arranged /\
   arranged.ps_stack = stack_pop (LENGTH (compute_operands inst)) arranged.ps_stack ++
      compute_operands inst /\
   ?mid. asm_steps lo o2pc prog
     (LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops))) st =
       AsmOK (mid with as_stack := mid.as_stack ++ rest) /\
     venom_asm_rel lo arranged
       (frame_view fn ra vs with vs_memory := st.as_memory) mid /\
     context_memory_rel cplan vs.vs_memory mid.as_memory /\
     mid.as_pc = st.as_pc + LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops)) /\
     venom_asm_terminal_rel vs (mid with as_stack := mid.as_stack ++ rest)` by
    (irule frame_entry_selected_prefix_sim_marked >>
     simp[] >> rpt conj_tac
     >- (qexistsl_tac [`final`, `r`] >>
         gvs[release_dead_spills_spill_base, release_dead_spills_next_offset])
     >~ [`asm_block_at`] >- (qexists `[SOEmit "INVALID"]` >> gvs[EVERY_APPEND]) >>
     goal_assum (drule_at (Pat `reorder_plan _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `emit_input_plan _ _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
     gvs[sortingTheory.PERM_REFL] >> metis_tac[]) >>
  `?out. asm_steps lo o2pc prog 1 (mid with as_stack := mid.as_stack ++ rest) = AsmFault out /\
    venom_asm_terminal_rel (vs with <|vs_returndata := []; vs_halted := T|>) out /\
    create_safe_prefix lo o2pc prog 1 (mid with as_stack := mid.as_stack ++ rest)` by
    (irule terminal_invalid_step >> simp[] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
  qexistsl_tac [`LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops)) + 1`, `out`] >>
  conj_tac >- simp[execute_plan_append, execute_plan_def, exec_stack_op_def] >>
  simp[halt_state_def, set_returndata_def] >> conj_tac
  >- (irule asm_steps_compose_fault >> goal_assum (drule_at Any) >> simp[]) >>
  irule create_safe_prefix_compose >> goal_assum (drule_at Any) >> simp[]
QED

Finalise gen_inst_invalid_frame_sim_deep

(* Regular single-output fault opcodes share one preparation boundary. *)
Theorem regular_abort_frame_prefix_deep:
  !inst name lv dfg cfg fn nl halting term label ps ops final lo
    cplan r base ctx ra rest mem0 vs st prog o2pc.
  venom_to_evm_name inst.inst_opcode = SOME name /\
  inst.inst_opcode <> INVOKE /\ ~is_commutative inst.inst_opcode /\
  LENGTH inst.inst_outputs <= 1 /\
  generate_regular_inst_plan lv dfg cfg fn inst nl halting term label ps = (ops, final) /\
  MEM r cplan.cp_regions /\
  r.sr_spill_base <= final.ps_alloc.sa_spill_base /\
  final.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  generated_plan_state_wf_marked base ps /\
  LENGTH (compute_operands inst) <= 16 /\
  LENGTH (compute_operands inst) <= LENGTH (SND
    (emit_input_plan inst.inst_opcode (compute_operands inst) nl ps)).ps_stack /\
  (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
    IS_SOME (stack_get_depth op ps.ps_stack) \/
    IS_SOME (FLOOKUP ps.ps_spilled op)) /\
  (!l. MEM (Label l) (compute_operands inst) ==> IS_SOME (FLOOKUP lo l)) /\
  (!op at. MEM op (compute_operands inst) /\
    (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at (compute_operands inst)) /\
    operand_equiv dfg op at ==>
    operand_val (frame_view fn ra vs) lo op = operand_val (frame_view fn ra vs) lo at) /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) (compute_operands inst) /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  fn_frame_inv ctx cplan lo fn ra rest mem0 ps vs st /\
  asm_block_at prog st.as_pc (execute_plan cplan.cp_initial_fmp ops) ==>
  ?pre arranged mid.
    LENGTH (execute_plan cplan.cp_initial_fmp pre) <=
      LENGTH (execute_plan cplan.cp_initial_fmp ops) /\
    arranged.ps_stack = stack_pop (LENGTH (compute_operands inst)) arranged.ps_stack ++
      compute_operands inst /\
    asm_steps lo o2pc prog (LENGTH (execute_plan cplan.cp_initial_fmp pre)) st =
      AsmOK (mid with as_stack := mid.as_stack ++ rest) /\
    venom_asm_rel lo arranged (frame_view fn ra vs with vs_memory := st.as_memory) mid /\
    venom_asm_terminal_rel vs (mid with as_stack := mid.as_stack ++ rest) /\
    asm_block_at prog mid.as_pc [AsmOp name] /\
    create_safe_prefix lo o2pc prog
      (LENGTH (execute_plan cplan.cp_initial_fmp pre)) st
Proof
  rpt gen_tac >> strip_tac >>
  drule_all regular_plan_selected_prefix >> strip_tac >>
  `selected = compute_operands inst` by metis_tac[] >>
  `arranged.ps_alloc.sa_spill_base = final.ps_alloc.sa_spill_base /\
   arranged.ps_alloc.sa_next_offset <= final.ps_alloc.sa_next_offset` by
    (`emitted.ps_alloc = arranged.ps_alloc` by simp[emit_output_fold_alloc] >>
     `emitted.ps_alloc.sa_spill_base = final.ps_alloc.sa_spill_base /\
      emitted.ps_alloc.sa_next_offset <= final.ps_alloc.sa_next_offset` by
       (irule regular_postfix_alloc_frame >>
        goal_assum (drule_at (Pat `final = release_dead_spills _ _`)) >>
        goal_assum (drule_at (Pat `if _ then _ else optimistic_swap_plan _ _ _ _ _ = _`)) >>
        goal_assum (drule_at (Pat `if _ then _ else popmany_plan _ _ = _`)) >> gvs[]) >>
     metis_tac[]) >>
  suspend "decomposed"
QED

Resume regular_abort_frame_prefix_deep[decomposed]:
  qpat_x_assum `selected = _` SUBST_ALL_TAC >>
  rename1 `generated_plan_state_wf_marked spillbase ps` >>
  `plan_state_residual_wf_marked spillbase (compute_operands inst)
       (LENGTH (compute_operands inst)) arranged /\
   arranged.ps_stack = stack_pop (LENGTH (compute_operands inst)) arranged.ps_stack ++
      compute_operands inst /\
   ?mid. asm_steps lo o2pc prog
     (LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops))) st =
       AsmOK (mid with as_stack := mid.as_stack ++ rest) /\
     venom_asm_rel lo arranged
       (frame_view fn ra vs with vs_memory := st.as_memory) mid /\
     context_memory_rel cplan vs.vs_memory mid.as_memory /\
     mid.as_pc = st.as_pc + LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops)) /\
     venom_asm_terminal_rel vs (mid with as_stack := mid.as_stack ++ rest)` by
    (irule frame_entry_selected_prefix_sim_marked >>
     simp[] >> rpt conj_tac
     >- (qexistsl_tac [`final`, `r`] >> gvs[])
     >~ [`asm_block_at`] >- (qexists `[SOEmit name] ++ popops ++ optops` >> gvs[EVERY_APPEND]) >>
     goal_assum (drule_at (Pat `reorder_plan _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `emit_input_plan _ _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
     gvs[sortingTheory.PERM_REFL, APPEND_ASSOC] >> metis_tac[]) >>
  `EVERY plan_admin_op (iops ++ rops)` by
    (simp[EVERY_APPEND] >> metis_tac[emit_input_plan_admin, reorder_plan_admin]) >>
  `asm_block_at prog st.as_pc
     (execute_plan cplan.cp_initial_fmp (iops ++ rops))` by
    (qpat_x_assum `asm_block_at prog st.as_pc _` mp_tac >>
     simp[execute_plan_append, asm_block_at_append]) >>
  `create_safe_prefix lo o2pc prog
     (LENGTH (execute_plan cplan.cp_initial_fmp (iops ++ rops))) st` by
    (irule plan_admin_create_safe_prefix >> metis_tac[LESS_EQ_REFL]) >>
  qpat_x_assum `asm_block_at prog st.as_pc
    (execute_plan cplan.cp_initial_fmp (iops ++ rops))` kall_tac >>
  qexistsl_tac [`iops ++ rops`, `arranged`, `mid`] >>
  conj_tac >- simp[execute_plan_append] >> simp[] >>
  qpat_x_assum `ops = _` SUBST_ALL_TAC >>
  qpat_x_assum `asm_block_at prog st.as_pc _` mp_tac >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, execute_plan_append, asm_block_at_append] >>
  simp[execute_plan_def, exec_stack_op_def]
QED

Finalise regular_abort_frame_prefix_deep

(* In a static frame a state write Aborts only at the static check: its
   operands are defined, and a CALL's value is nonzero. *)
Theorem step_inst_static_abort:
  vs.vs_call_ctx.cc_static /\
  MEM inst.inst_opcode [SSTORE; TSTORE; SELFDESTRUCT; CALL; CREATE; CREATE2] /\
  step_inst fuel ctx inst vs = Abort a vs' ==>
  a = ExHalt_abort /\ vs' = halt_state (set_returndata [] vs) /\
  ?vals. eval_operands inst.inst_operands vs = SOME vals /\
    (inst.inst_opcode = CALL ==> EL 2 vals <> 0w \/ vs.vs_outcomes = [])
Proof
  rpt strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  Cases_on `eval_operands inst.inst_operands vs` >>
  qpat_x_assum `MEM inst.inst_opcode _` mp_tac >>
  simp_tac bool_ss [MEM] >> strip_tac >>
  gvs[step_inst_non_invoke] >>
  gvs[step_inst_base_opcode_eqs] >>
  gvs[exec_write2_def, exec_create_def, exec_ext_call_def] >>
  gvs[eval_operands_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[venomStateTheory.eval_operands_def]
QED

(* The asm instruction a static frame's state write is emitted as faults. *)
Theorem static_write_fault_step:
  !lo o2pc prog st name vals rest vs.
    asm_block_at prog st.as_pc [AsmOp name] /\
    st.as_stack = vals ++ rest /\ st.as_call_ctx.cc_static /\
    MEM (name, LENGTH vals)
      [("SSTORE",2); ("TSTORE",2); ("SELFDESTRUCT",1); ("CREATE",3);
       ("CREATE2",4); ("CALL",7)] /\
    (name = "CALL" ==> EL 2 vals <> 0w \/ st.as_outcomes = []) /\
    venom_asm_terminal_rel vs st ==>
    ?st'. asm_steps lo o2pc prog 1 st = AsmFault st' /\
      venom_asm_terminal_rel (halt_state (set_returndata [] vs)) st'
Proof
  rpt strip_tac >>
  fs[asm_block_at_def] >>
  gvs[LENGTH_EQ_NUM_compute] >>
  `1 = SUC 0` by simp[] >>
  pop_assum SUBST1_TAC >>
  simp[Once asm_steps_def, asm_step_def, asm_step_op_def,
       asm_step_arith_def, asm_step_compare_def,
       asm_step_bitwise_def, asm_step_memory_def,
       asm_step_control_def, asm_step_extcall_def,
       asm_sstore_def, asm_tstore_def, asm_selfdestruct_def,
       asm_exec_call_def, asm_exec_create_def, asm_exec_create2_def,
       asm_consume_call_outcome_def] >>
  rw[] >>
  gvs[venom_asm_terminal_rel_def, halt_state_def, set_returndata_def]
QED

(* Creation safety at the marked abort operand boundary. *)
Theorem abort_frame_creation_safe:
  inst_wf inst /\ opaque_use_ok fn /\ MEM inst (fn_insts fn) /\
  inst_create_size_ok inst vs /\
  ((inst.inst_opcode = CREATE /\ name = "CREATE") \/
   (inst.inst_opcode = CREATE2 /\ name = "CREATE2")) /\
  (!op. MEM op (compute_operands inst) ==>
    eval_operand op (frame_view fn ra vs) = operand_val (frame_view fn ra vs) lo op) /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) (compute_operands inst) /\
  arranged.ps_stack = stack_pop (LENGTH (compute_operands inst)) arranged.ps_stack ++
    compute_operands inst /\
  venom_asm_rel lo arranged (frame_view fn ra vs with vs_memory := m) mid /\
  eval_operands inst.inst_operands vs = SOME vals ==>
  create_safe (AsmOp name) (mid.as_stack ++ rest)
Proof
  strip_tac >>
  `mid.as_stack = vals ++ DROP (LENGTH inst.inst_operands) mid.as_stack` by
    (irule abort_frame_arranged_stack >> simp[] >>
     conj_tac >- (qexists `dfg` >> gvs[EVERY_MEM] >> metis_tac[]) >>
     goal_assum (drule_at (Pat `venom_asm_rel _ _ _ _`)) >> simp[]) >>
  qpat_x_assum `mid.as_stack = _` (fn th => once_rewrite_tac[th]) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC] >>
  irule evaluated_creation_safe >> metis_tac[]
QED

Theorem gen_inst_ext_fault_frame_sim_deep:
  !inst cplan vs fn r final base ps nl lo ra dfg ops ctx rest mem0 st
    lv cfg halting term label prog fuel a vs' o2pc.
  MEM inst.inst_opcode
    [CREATE; CREATE2; RETURNDATACOPY; SSTORE; TSTORE; SELFDESTRUCT; CALL;
     STATICCALL; DELEGATECALL] /\
  opaque_use_ok fn /\ MEM inst (fn_insts fn) /\ inst_wf inst /\
  MEM r cplan.cp_regions /\
  r.sr_spill_base <= final.ps_alloc.sa_spill_base /\
  final.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  generated_plan_state_wf_marked base ps /\
  LENGTH (compute_operands inst) <= 16 /\
  LENGTH (compute_operands inst) <= LENGTH (SND
    (emit_input_plan inst.inst_opcode (compute_operands inst) nl ps)).ps_stack /\
  (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
    IS_SOME (stack_get_depth op ps.ps_stack) \/
    IS_SOME (FLOOKUP ps.ps_spilled op)) /\
  (!l. MEM (Label l) (compute_operands inst) ==> IS_SOME (FLOOKUP lo l)) /\
  (!op. MEM op (compute_operands inst) ==>
    eval_operand op (frame_view fn ra vs) = operand_val (frame_view fn ra vs) lo op) /\
  (!op at. MEM op (compute_operands inst) /\
    (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at (compute_operands inst)) /\
    operand_equiv dfg op at ==>
    operand_val (frame_view fn ra vs) lo op = operand_val (frame_view fn ra vs) lo at) /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) (compute_operands inst) /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  fn_frame_inv ctx cplan lo fn ra rest mem0 ps vs st /\
  generate_inst_plan lv dfg cfg fn inst nl halting term label ps = SOME (ops, final) /\
  asm_block_at prog st.as_pc (execute_plan cplan.cp_initial_fmp ops) /\
  step_inst fuel ctx inst vs = Abort a vs' ==>
  ?n out. n <= LENGTH (execute_plan cplan.cp_initial_fmp ops) + 7 /\ a = ExHalt_abort /\ asm_steps lo o2pc prog n st = AsmFault out /\
    venom_asm_terminal_rel vs' out /\
    (inst_create_size_ok inst vs ==> create_safe_prefix lo o2pc prog n st)
Proof
  rpt gen_tac >> strip_tac >>
  `?name. venom_to_evm_name inst.inst_opcode = SOME name` by
    (gvs[MEM, venom_to_evm_name_def]) >>
  `inst.inst_opcode <> INVOKE /\ ~is_commutative inst.inst_opcode /\
   LENGTH inst.inst_outputs <= 1` by gvs[inst_wf_def, is_commutative_def] >>
  `generate_regular_inst_plan lv dfg cfg fn inst nl halting term label ps = (ops,final)` by
    (qpat_x_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     gvs[generate_inst_plan_def, is_pre_codegen_opcode_def, is_param_opcode_def,
       is_unlowered_fmp_opcode_def, is_raw_fmp_opcode_def,
       is_unlowered_internal_call_opcode_def]) >>
  drule_all regular_abort_frame_prefix_deep >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  `?out. a = ExHalt_abort /\
    asm_steps lo o2pc prog 1 (mid with as_stack := mid.as_stack ++ rest) = AsmFault out /\
    venom_asm_terminal_rel vs' out` by
    (Cases_on `vs.vs_outcomes = [] /\
       MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]`
     >- suspend "exhausted_call" >>
     Cases_on `vs.vs_call_ctx.cc_static /\
       MEM inst.inst_opcode [SSTORE; TSTORE; SELFDESTRUCT; CALL; CREATE; CREATE2]`
     >- suspend "static" >>
     (* outside the static case only CREATE/CREATE2 (oversize, non-static)
        and RETURNDATACOPY abort *)
     Cases_on `inst.inst_opcode = CREATE` >- (gvs[] >> suspend "create") >>
     Cases_on `inst.inst_opcode = CREATE2` >- (gvs[] >> suspend "create2") >>
     `inst.inst_opcode = RETURNDATACOPY` by
       (qpat_x_assum `step_inst _ _ _ _ = Abort _ _`
          (strip_assume_tac o MATCH_MP step_inst_abort_opcodes) >> gvs[]) >>
     suspend "returndatacopy") >>
  qexistsl_tac [`LENGTH (execute_plan cplan.cp_initial_fmp pre) + 1`, `out`] >>
  conj_tac >- simp[] >>
  simp[] >> conj_tac
  >- (irule asm_steps_compose_fault >> goal_assum (drule_at Any) >> simp[]) >>
  strip_tac >> irule create_safe_prefix_compose >> conj_tac >- asm_rewrite_tac[] >>
  qexists `mid with as_stack := mid.as_stack ++ rest` >> asm_rewrite_tac[] >>
  rewrite_tac[ONE, ADD_CLAUSES, create_safe_prefix_suc] >>
  conj_tac >- suspend "safe_opcode" >>
  simp[asm_result_distinct]
QED

Resume gen_inst_ext_fault_frame_sim_deep[exhausted_call]:
  qpat_x_assum `vs.vs_outcomes = [] /\ _` strip_assume_tac >>
  drule_all step_inst_exhausted_call_abort >> strip_tac >> gvs[] >>
  `mid.as_stack = vals ++ DROP (LENGTH inst.inst_operands) mid.as_stack` by
    (irule abort_frame_arranged_stack >> simp[] >> conj_tac
     >- (qexists `dfg` >> gvs[]) >>
     goal_assum (drule_at (Pat `venom_asm_rel _ _ _ _`)) >>
     gvs[MEM] >> metis_tac[]) >>
  `LENGTH vals = LENGTH inst.inst_operands` by
    metis_tac[logEmitSimTheory.eval_operands_length] >>
  `MEM (name,LENGTH vals)
    [("CALL",7); ("STATICCALL",6); ("DELEGATECALL",6);
     ("CREATE",3); ("CREATE2",4)]` by
    gvs[MEM, venom_to_evm_name_def, inst_wf_def] >>
  `mid.as_outcomes = []` by fs[venom_asm_rel_def, frame_view_def] >>
  irule terminal_exhausted_call_fault_step >> simp[] >>
  qexistsl_tac [`name`, `DROP (LENGTH inst.inst_operands) mid.as_stack ++ rest`, `vals`] >>
  gvs[APPEND_ASSOC]
QED

Resume gen_inst_ext_fault_frame_sim_deep[safe_opcode]:
  `EL mid.as_pc prog = AsmOp name` by gvs[asm_block_at_def] >>
  simp[] >> Cases_on `name = "CREATE" \/ name = "CREATE2"`
  >- ( `((inst.inst_opcode = CREATE /\ name = "CREATE") \/
         (inst.inst_opcode = CREATE2 /\ name = "CREATE2"))` by
         (qpat_x_assum `venom_to_evm_name _ = _` mp_tac >>
          qpat_x_assum `name = "CREATE" \/ _` mp_tac >>
          POP_ASSUM_LIST (K all_tac) >>
          Cases_on `inst.inst_opcode` >> simp[venom_to_evm_name_def] >>
          rpt strip_tac >> gvs[]) >>
       `?vals. eval_operands inst.inst_operands vs = SOME vals` by
         (qpat_x_assum `step_inst _ _ _ _ = Abort _ _` mp_tac >>
          qpat_x_assum `inst.inst_opcode = _` mp_tac >>
          qpat_x_assum `inst_wf inst` mp_tac >>
          POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
          gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
          gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_create_def,
              eval_operands_def, AllCaseEqs(), venomStateTheory.eval_operands_def] >>
          gvs[optionTheory.IS_SOME_EXISTS, AllCaseEqs()]) >>
       irule abort_frame_creation_safe >> gvs[EVERY_MEM] >> metis_tac[]) >>
  simp[create_safe_def]
QED

Resume gen_inst_ext_fault_frame_sim_deep[static]:
  drule_at (Pat `step_inst _ _ _ _ = Abort _ _`) step_inst_static_abort >>
  impl_tac >- simp[] >> strip_tac >>
  `MEM inst.inst_opcode [REVERT; INVALID; ASSERT; ASSERT_UNREACHABLE; CREATE;
     CREATE2; RETURNDATACOPY; SSTORE; TSTORE; SELFDESTRUCT; CALL]` by fs[] >>
  `mid.as_stack = vals ++ DROP (LENGTH inst.inst_operands) mid.as_stack` by
    (irule abort_frame_arranged_stack >> simp[] >> conj_tac
     >- (qexists `dfg` >> gvs[]) >>
     goal_assum (drule_at (Pat `venom_asm_rel _ _ _ _`)) >>
     gvs[MEM] >> metis_tac[]) >>
  `LENGTH vals = LENGTH inst.inst_operands` by metis_tac[logEmitSimTheory.eval_operands_length] >>
  `mid.as_call_ctx = vs.vs_call_ctx /\ mid.as_outcomes = vs.vs_outcomes` by
    fs[venom_asm_rel_def, frame_view_def] >>
  qspecl_then [`lo`, `o2pc`, `prog`, `mid with as_stack := mid.as_stack ++ rest`,
    `name`, `vals`, `DROP (LENGTH inst.inst_operands) mid.as_stack ++ rest`, `vs`]
    mp_tac static_write_fault_step >>
  impl_tac
  >- (rpt conj_tac
      >- fs[]
      >- (simp[] >>
          qpat_assum `mid.as_stack = _`
            (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >>
          simp[])
      >- fs[]
      >- gvs[venom_to_evm_name_def, inst_wf_def]
      >- (strip_tac >>
          qpat_x_assum `vs.vs_call_ctx.cc_static /\ _` strip_assume_tac >>
          gvs[MEM, venom_to_evm_name_def]) >>
      fs[]) >>
  strip_tac >> gvs[]
QED

Resume gen_inst_ext_fault_frame_sim_deep[create]:
  drule_all step_inst_create_abort >> strip_tac >>
  `mid.as_stack = [value; offset; sz] ++ DROP (LENGTH inst.inst_operands) mid.as_stack` by
    (irule abort_frame_arranged_stack >> simp[] >> conj_tac
     >- (qexists `dfg` >> gvs[]) >>
     goal_assum (drule_at (Pat `venom_asm_rel _ _ _ _`)) >>
     gvs[eval_operands_def] >> metis_tac[]) >>
  `name = "CREATE"` by gvs[venom_to_evm_name_def] >>
  simp[] >> irule terminal_create_fault_step >> simp[] >>
  conj_tac
  >- (qpat_x_assum `mid.as_stack = _` (fn th => once_rewrite_tac[th]) >>
      simp[APPEND_ASSOC]) >> gvs[]
QED

Resume gen_inst_ext_fault_frame_sim_deep[create2]:
  drule_all step_inst_create2_abort >> strip_tac >>
  `mid.as_stack = [value; offset; sz; salt] ++ DROP (LENGTH inst.inst_operands) mid.as_stack` by
    (irule abort_frame_arranged_stack >> simp[] >> conj_tac
     >- (qexists `dfg` >> gvs[]) >>
     goal_assum (drule_at (Pat `venom_asm_rel _ _ _ _`)) >>
     gvs[eval_operands_def] >> metis_tac[]) >>
  `name = "CREATE2"` by gvs[venom_to_evm_name_def] >>
  simp[] >> irule terminal_create2_fault_step >> simp[] >>
  conj_tac
  >- (qpat_x_assum `mid.as_stack = _` (fn th => once_rewrite_tac[th]) >>
      simp[APPEND_ASSOC]) >> gvs[]
QED

Resume gen_inst_ext_fault_frame_sim_deep[returndatacopy]:
  drule_all step_inst_returndatacopy_abort >> strip_tac >>
  `mid.as_stack = [dest_val; src_val; sz_val] ++ DROP (LENGTH inst.inst_operands) mid.as_stack` by
    (irule abort_frame_arranged_stack >> simp[] >> conj_tac
     >- (qexists `dfg` >> gvs[]) >>
     goal_assum (drule_at (Pat `venom_asm_rel _ _ _ _`)) >>
     gvs[eval_operands_def] >> metis_tac[]) >>
  `name = "RETURNDATACOPY"` by gvs[venom_to_evm_name_def] >>
  simp[] >> irule terminal_returndatacopy_fault_step >> simp[] >>
  conj_tac
  >- (qpat_x_assum `mid.as_stack = _` (fn th => once_rewrite_tac[th]) >>
      simp[APPEND_ASSOC]) >> gvs[]
QED

Finalise gen_inst_ext_fault_frame_sim_deep

(* A LOG step Aborts only at the static check. *)
Theorem step_inst_log_abort:
  inst.inst_opcode = LOG /\ inst_wf inst /\
  step_inst fuel ctx inst vs = Abort a vs' ==>
  a = ExHalt_abort /\ vs' = halt_state (set_returndata [] vs) /\
  vs.vs_call_ctx.cc_static
Proof
  strip_tac >> gvs[inst_wf_def] >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke] >>
  ONCE_REWRITE_TAC[step_inst_base_def] >>
  qpat_assum `inst.inst_opcode = LOG` (fn th => PURE_REWRITE_TAC[th]) >>
  simp[LET_THM] >> rw[] >> gvs[AllCaseEqs()]
QED

(* The LOGn a static frame's LOG is emitted as faults. *)
Theorem static_log_fault_step:
  !lo o2pc prog st n vs.
    asm_block_at prog st.as_pc [AsmOp ("LOG" ++ num_to_dec_string n)] /\
    n <= 4 /\ n + 2 <= LENGTH st.as_stack /\ st.as_call_ctx.cc_static /\
    venom_asm_terminal_rel vs st ==>
    ?st'. asm_steps lo o2pc prog 1 st = AsmFault st' /\
      venom_asm_terminal_rel (halt_state (set_returndata [] vs)) st' /\
      create_safe_prefix lo o2pc prog 1 st
Proof
  rpt gen_tac >> strip_tac >>
  `create_safe_prefix lo o2pc prog 1 st` by
    (irule asm_block_create_safe_prefix >> goal_assum (drule_at Any) >>
     simp[create_safe_def]) >>
  qexists_tac `st with as_returndata := []` >>
  conj_tac
  >- (rewrite_tac [DECIDE ``1 = SUC 0``] >> simp[asm_steps_def] >>
      fs[asm_block_at_def] >>
      simp[SIMP_RULE (srw_ss()) [] logEmitSimTheory.asm_step_log, asm_log_def]) >>
  fs[venom_asm_terminal_rel_def, halt_state_def, set_returndata_def]
QED

Theorem codegen_ready_fn_inst:
  !fn inst.
    codegen_ready_fn fn /\ MEM inst (fn_insts fn) ==> codegen_ready_inst inst
Proof
  simp[stackPlanGenTheory.codegen_ready_fn_def, venomInstTheory.fn_insts_def] >>
  rpt strip_tac >>
  qpat_x_assum `EVERY _ fn.fn_blocks` mp_tac >>
  qpat_x_assum `MEM _ _` mp_tac >>
  qspec_tac (`fn.fn_blocks`, `bbs`) >>
  Induct >> simp[venomInstTheory.fn_insts_blocks_def] >>
  rpt strip_tac >> gvs[listTheory.EVERY_MEM]
QED

(* A LOG in a static frame: the operand prefix runs, then LOGn faults. *)
Theorem gen_inst_log_static_frame_sim_deep[local]:
  !inst cplan vs fn r final base ps nl lo ra dfg ops ctx rest mem0 st
    lv cfg halting term label prog fuel a vs' o2pc.
  inst.inst_opcode = LOG /\ codegen_ready_inst inst /\
  opaque_use_ok fn /\ MEM inst (fn_insts fn) /\ inst_wf inst /\
  MEM r cplan.cp_regions /\
  r.sr_spill_base <= final.ps_alloc.sa_spill_base /\
  final.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  generated_plan_state_wf_marked base ps /\
  LENGTH (compute_operands inst) <= 16 /\
  LENGTH (compute_operands inst) <= LENGTH (SND
    (emit_input_plan inst.inst_opcode (compute_operands inst) nl ps)).ps_stack /\
  (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
    IS_SOME (stack_get_depth op ps.ps_stack) \/
    IS_SOME (FLOOKUP ps.ps_spilled op)) /\
  (!l. MEM (Label l) (compute_operands inst) ==> IS_SOME (FLOOKUP lo l)) /\
  (!op at. MEM op (compute_operands inst) /\
    (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at (compute_operands inst)) /\
    operand_equiv dfg op at ==>
    operand_val (frame_view fn ra vs) lo op = operand_val (frame_view fn ra vs) lo at) /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) (compute_operands inst) /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  fn_frame_inv ctx cplan lo fn ra rest mem0 ps vs st /\
  generate_inst_plan lv dfg cfg fn inst nl halting term label ps = SOME (ops, final) /\
  asm_block_at prog st.as_pc (execute_plan cplan.cp_initial_fmp ops) /\
  step_inst fuel ctx inst vs = Abort a vs' ==>
  ?n out. n <= LENGTH (execute_plan cplan.cp_initial_fmp ops) + 7 /\
    a = ExHalt_abort /\ asm_steps lo o2pc prog n st = AsmFault out /\
    venom_asm_terminal_rel vs' out /\ create_safe_prefix lo o2pc prog n st
Proof
  rpt gen_tac >> strip_tac >>
  drule_all step_inst_log_abort >> strip_tac >>
  qpat_x_assum `a = _` SUBST_ALL_TAC >>
  qpat_x_assum `vs' = _` SUBST_ALL_TAC >>
  `?tc lops. inst.inst_operands = Lit tc :: lops /\ LENGTH lops = w2n tc + 2` by
    gvs[inst_wf_def] >>
  `w2n tc <= 4` by gvs[codegen_ready_inst_def] >>
  `compute_operands inst = lops` by simp[compute_operands_def] >>
  drule_all log_inst_plan_decompose >> strip_tac >>
  qpat_x_assum `compute_operands inst = lops` (fn th => fs[th]) >>
  `r.sr_spill_base <= ps4.ps_alloc.sa_spill_base /\
   ps4.ps_alloc.sa_next_offset <= r.sr_spill_end` by
    gvs[release_dead_spills_spill_base, release_dead_spills_next_offset] >>
  suspend "decomposed"
QED

Resume gen_inst_log_static_frame_sim_deep[decomposed]:
  `EVERY plan_admin_op (input_ops ++ reorder_ops)` by
    (simp[EVERY_APPEND] >> metis_tac[emit_input_plan_admin, reorder_plan_admin]) >>
  `create_safe_prefix lo o2pc prog
     (LENGTH (execute_plan cplan.cp_initial_fmp (input_ops ++ reorder_ops))) st` by
    (irule plan_admin_create_safe_prefix >>
     qexistsl_tac [`cplan.cp_initial_fmp`, `input_ops ++ reorder_ops`] >>
     simp[] >> gvs[execute_plan_append, asm_block_at_append]) >>
  rename1 `generated_plan_state_wf_marked spillbase ps` >>
  `plan_state_residual_wf_marked spillbase lops (LENGTH lops) ps4 /\
   ps4.ps_stack = stack_pop (LENGTH lops) ps4.ps_stack ++ lops /\
   ?mid. asm_steps lo o2pc prog
     (LENGTH (execute_plan cplan.cp_initial_fmp (input_ops ++ reorder_ops))) st =
       AsmOK (mid with as_stack := mid.as_stack ++ rest) /\
     venom_asm_rel lo ps4
       (frame_view fn ra vs with vs_memory := st.as_memory) mid /\
     context_memory_rel cplan vs.vs_memory mid.as_memory /\
     mid.as_pc = st.as_pc +
       LENGTH (execute_plan cplan.cp_initial_fmp (input_ops ++ reorder_ops)) /\
     venom_asm_terminal_rel vs (mid with as_stack := mid.as_stack ++ rest)` by
    (irule frame_entry_selected_prefix_sim_marked >>
     simp[] >> rpt conj_tac
     >- (qexistsl_tac [`ps4`, `r`] >> simp[])
     >~ [`asm_block_at`]
     >- (qexists `[SOEmit ("LOG" ++ num_to_dec_string (w2n tc))]` >>
         gvs[EVERY_APPEND]) >>
     goal_assum (drule_at (Pat `reorder_plan _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `emit_input_plan _ _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)) >>
     simp[sortingTheory.PERM_REFL] >> gvs[] >> metis_tac[]) >>
  suspend "prepared"
QED

Resume gen_inst_log_static_frame_sim_deep[prepared]:
  `LENGTH mid.as_stack = LENGTH ps4.ps_stack` by
    (fs[venom_asm_rel_def] >> imp_res_tac plan_stack_rel_length >> simp[]) >>
  `LENGTH lops <= LENGTH ps4.ps_stack` by
    (qpat_x_assum `ps4.ps_stack = _` (fn th => mp_tac (Q.AP_TERM `LENGTH` th)) >>
     rewrite_tac[LENGTH_APPEND] >> decide_tac) >>
  (* ps4.ps_stack = stack_pop _ ps4.ps_stack ++ _ would make fs loop *)
  qpat_x_assum `ps4.ps_stack = _` kall_tac >>
  `w2n tc + 2 <= LENGTH (mid.as_stack ++ rest)` by
    (simp[LENGTH_APPEND] >>
     qpat_x_assum `LENGTH lops <= _` mp_tac >>
     qpat_x_assum `LENGTH mid.as_stack = _` mp_tac >>
     qpat_x_assum `LENGTH lops = _` mp_tac >>
     simp_tac arith_ss []) >>
  `mid.as_call_ctx = vs.vs_call_ctx /\ mid.as_outcomes = vs.vs_outcomes` by
    fs[venom_asm_rel_def, frame_view_def] >>
  `asm_block_at prog mid.as_pc [AsmOp ("LOG" ++ num_to_dec_string (w2n tc))]` by
    (qpat_x_assum `mid.as_pc = _` (fn th => rewrite_tac[th]) >>
     qpat_x_assum `asm_block_at prog st.as_pc _` mp_tac >>
     gvs[execute_plan_append, execute_plan_def, exec_stack_op_def,
         asm_block_at_append]) >>
  qspecl_then [`lo`, `o2pc`, `prog`, `mid with as_stack := mid.as_stack ++ rest`,
    `w2n tc`, `vs`] mp_tac static_log_fault_step >>
  qpat_x_assum `mid.as_pc = _` kall_tac >>
  impl_tac >- fs[] >>
  strip_tac >>
  qexistsl_tac [`LENGTH (execute_plan cplan.cp_initial_fmp (input_ops ++ reorder_ops)) + 1`,
    `st'`] >>
  conj_tac
  >- simp[execute_plan_append, execute_plan_def, exec_stack_op_def] >>
  simp[] >> conj_tac
  >- (irule asm_steps_compose_fault >> goal_assum (drule_at Any) >> simp[]) >>
  irule create_safe_prefix_compose >> goal_assum (drule_at Any) >> simp[]
QED

Finalise gen_inst_log_static_frame_sim_deep[local]

(* gen_inst_abort_frame_sim with any-depth ownership, generated_plan_state_wf_marked and an
   address bound on spill and restore offsets. *)
Theorem gen_inst_abort_frame_sim_deep_at:
  !fuel ctx cp lo o2pc prog liveness dfg cfg fn inst next_liveness
   is_halting next_is_term bb_label base ps vs as ops ps' r ra rest mem0.
    inst.inst_opcode <> INVOKE /\
    source_memory_reads_disjoint cp inst vs /\
    opaque_use_ok fn /\
    ~is_param_opcode inst.inst_opcode /\
    (* The invariant's region clause for the output planner state, as in
       gen_inst_frame_sim: the prefix's transient spills lie below
       ps'.ps_alloc.sa_next_offset, so this keeps them inside the region
       whose bytes source_memory_reads_disjoint keeps the payload out of.
       fn_frame_inv bounds only ps at entry, which isn't enough
       (fnFrameTerminalPrep$terminal_escape_halt_counterexample). *)
    MEM r cp.cp_regions /\ r.sr_fn_name = fn.fn_name /\
    r.sr_spill_base <= ps'.ps_alloc.sa_spill_base /\
    ps'.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    generated_plan_state_wf_marked base ps /\
    codegen_ready_fn fn /\
    MEM inst (fn_insts fn) /\
    inst_wf inst /\
    (inst.inst_opcode = ASSERT ==>
     ?off pc. FLOOKUP lo "revert" = SOME off /\ off < dimword (:256) /\
              FLOOKUP o2pc off = SOME pc /\
              asm_block_at prog pc
                (execute_plan cp.cp_initial_fmp revert_postamble)) /\
    LENGTH (compute_operands inst) <= 16 /\
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
      IS_SOME (stack_get_depth op ps.ps_stack) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP lo l)) /\
    (!lbl i. i < LENGTH (execute_plan cp.cp_initial_fmp ops) /\
             EL i (execute_plan cp.cp_initial_fmp ops) = AsmLabel lbl ==>
             ?off. FLOOKUP lo lbl = SOME off /\ off < dimword (:256) /\
                   FLOOKUP o2pc off = SOME (as.as_pc + i)) /\
    (!op. MEM op (compute_operands inst) ==>
          eval_operand op (frame_view fn ra vs) =
          operand_val (frame_view fn ra vs) lo op) /\
    (!op at. MEM op (compute_operands inst) /\
             (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/
              MEM at (compute_operands inst)) /\
             operand_equiv dfg op at ==>
             operand_val (frame_view fn ra vs) lo op =
             operand_val (frame_view fn ra vs) lo at) /\
    EVERY (\op. op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker)
      (compute_operands inst) /\
    EVERY (\s. case s of SOSpill off => off < dimword(:256)
      | SORestore off => off < dimword(:256) | _ => T) ops /\
    (!off. MEM (SORestore off) ops ==> off < dimword(:256)) /\
    fn_frame_inv ctx cp lo fn ra rest mem0 ps vs as /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp ops) ==>
    !a vs'. step_inst fuel ctx inst vs = Abort a vs' ==>
      ?n as'.
        n <= LENGTH (execute_plan cp.cp_initial_fmp ops) + 7 /\
        ((a = Revert_abort /\ asm_steps lo o2pc prog n as = AsmRevert as') \/
         (a = ExHalt_abort /\ asm_steps lo o2pc prog n as = AsmFault as')) /\
        venom_asm_terminal_rel vs' as' /\
        (inst_create_size_ok inst vs ==> create_safe_prefix lo o2pc prog n as)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `inst.inst_opcode = REVERT`
  >- (drule_all gen_inst_revert_frame_sim_deep >>
      disch_then (qspec_then `o2pc` strip_assume_tac) >>
      qexistsl_tac [`n`, `out`] >> simp[]) >>
  Cases_on `inst.inst_opcode = ASSERT`
  >- (qpat_x_assum `inst.inst_opcode = ASSERT ==> _` drule >> disch_tac >>
      drule_all gen_inst_assert_frame_sim_deep >> strip_tac >>
      qexistsl_tac [`n`, `out`] >> simp[]) >>
  Cases_on `inst.inst_opcode = ASSERT_UNREACHABLE`
  >- (drule_all gen_inst_assert_unreachable_frame_sim_deep >> strip_tac >>
      qexistsl_tac [`n`, `out`] >> simp[]) >>
  Cases_on `inst.inst_opcode = INVALID`
  >- (drule_all gen_inst_invalid_frame_sim_deep >>
      disch_then (qspec_then `o2pc` strip_assume_tac) >>
      qexistsl_tac [`n`, `out`] >> simp[]) >>
  Cases_on `inst.inst_opcode = LOG`
  >- (`codegen_ready_inst inst` by metis_tac[codegen_ready_fn_inst] >>
      drule_all gen_inst_log_static_frame_sim_deep >>
      disch_then (qspec_then `o2pc` strip_assume_tac) >>
      qexistsl_tac [`n`, `out`] >> simp[]) >>
  `MEM inst.inst_opcode
     [CREATE; CREATE2; RETURNDATACOPY; SSTORE; TSTORE; SELFDESTRUCT; CALL;
      STATICCALL; DELEGATECALL]` by
    (drule step_inst_abort_opcodes >> simp[] >> metis_tac[]) >>
  drule_all gen_inst_ext_fault_frame_sim_deep >>
  disch_then (qspec_then `o2pc` strip_assume_tac) >>
  qexistsl_tac [`n`, `out`] >> simp[]
QED


Theorem gen_inst_abort_frame_sim_deep_reloc:
  !fuel ctx cp lo o2pc prog liveness dfg cfg fn inst next_liveness
   is_halting next_is_term bb_label base ps vs as ops ps' r ra rest mem0.
    o2pc = build_offset_to_pc prog /\
    inst.inst_opcode <> INVOKE /\
    source_memory_reads_disjoint cp inst vs /\
    opaque_use_ok fn /\
    ~is_param_opcode inst.inst_opcode /\
    (* The invariant's region clause for the output planner state, as in
       gen_inst_frame_sim: the prefix's transient spills lie below
       ps'.ps_alloc.sa_next_offset, so this keeps them inside the region
       whose bytes source_memory_reads_disjoint keeps the payload out of.
       fn_frame_inv bounds only ps at entry, which isn't enough
       (fnFrameTerminalPrep$terminal_escape_halt_counterexample). *)
    MEM r cp.cp_regions /\ r.sr_fn_name = fn.fn_name /\
    r.sr_spill_base <= ps'.ps_alloc.sa_spill_base /\
    ps'.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    generated_plan_state_wf_marked base ps /\
    codegen_ready_fn fn /\
    MEM inst (fn_insts fn) /\
    inst_wf inst /\
    (inst.inst_opcode = ASSERT ==>
     ?off pc. FLOOKUP lo "revert" = SOME off /\ off < dimword (:256) /\
              FLOOKUP o2pc off = SOME pc /\
              asm_block_at prog pc
                (execute_plan cp.cp_initial_fmp revert_postamble)) /\
    LENGTH (compute_operands inst) <= 16 /\
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
      IS_SOME (stack_get_depth op ps.ps_stack) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP lo l)) /\
    (!lbl i. i < LENGTH (execute_plan cp.cp_initial_fmp ops) /\
             EL i (execute_plan cp.cp_initial_fmp ops) = AsmLabel lbl ==>
             ?off. FLOOKUP lo lbl = SOME off /\ off < dimword (:256) /\
                   FLOOKUP o2pc off = SOME (as.as_pc + i)) /\
    (!op. MEM op (compute_operands inst) ==>
          eval_operand op (frame_view fn ra vs) =
          operand_val (frame_view fn ra vs) lo op) /\
    (!op at. MEM op (compute_operands inst) /\
             (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/
              MEM at (compute_operands inst)) /\
             operand_equiv dfg op at ==>
             operand_val (frame_view fn ra vs) lo op =
             operand_val (frame_view fn ra vs) lo at) /\
    EVERY (\op. op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker)
      (compute_operands inst) /\
    EVERY (\s. case s of SOSpill off => off < dimword(:256)
      | SORestore off => off < dimword(:256) | _ => T) ops /\
    (!off. MEM (SORestore off) ops ==> off < dimword(:256)) /\
    fn_frame_inv ctx cp lo fn ra rest mem0 ps vs as /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp ops) ==>
    !a vs'. step_inst fuel ctx inst vs = Abort a vs' ==>
      ?n as'.
        n <= LENGTH (execute_plan cp.cp_initial_fmp ops) + 7 /\
        ((a = Revert_abort /\ asm_steps lo o2pc prog n as = AsmRevert as') \/
         (a = ExHalt_abort /\ asm_steps lo o2pc prog n as = AsmFault as')) /\
        venom_asm_terminal_rel vs' as' /\
        (inst_create_size_ok inst vs ==> create_safe_prefix lo o2pc prog n as)
Proof
  rpt gen_tac >>
  disch_then (fn th => MATCH_ACCEPT_TAC
    (MATCH_MP (SPEC_ALL gen_inst_abort_frame_sim_deep_at) (CONJUNCT2 th)))
QED

Theorem gen_inst_abort_frame_sim_deep:
  !fuel ctx cp lo o2pc prog liveness dfg cfg fn inst next_liveness
   is_halting next_is_term bb_label base ps vs as ops ps' r ra rest mem0.
    lo = SND (compute_label_offsets prog) /\
    o2pc = build_offset_to_pc prog /\
    inst.inst_opcode <> INVOKE /\
    source_memory_reads_disjoint cp inst vs /\
    opaque_use_ok fn /\
    ~is_param_opcode inst.inst_opcode /\
    (* The invariant's region clause for the output planner state, as in
       gen_inst_frame_sim: the prefix's transient spills lie below
       ps'.ps_alloc.sa_next_offset, so this keeps them inside the region
       whose bytes source_memory_reads_disjoint keeps the payload out of.
       fn_frame_inv bounds only ps at entry, which isn't enough
       (fnFrameTerminalPrep$terminal_escape_halt_counterexample). *)
    MEM r cp.cp_regions /\ r.sr_fn_name = fn.fn_name /\
    r.sr_spill_base <= ps'.ps_alloc.sa_spill_base /\
    ps'.ps_alloc.sa_next_offset <= r.sr_spill_end /\
    generated_plan_state_wf_marked base ps /\
    codegen_ready_fn fn /\
    MEM inst (fn_insts fn) /\
    inst_wf inst /\
    (inst.inst_opcode = ASSERT ==>
     ?off pc. FLOOKUP lo "revert" = SOME off /\ off < dimword (:256) /\
              FLOOKUP o2pc off = SOME pc /\
              asm_block_at prog pc
                (execute_plan cp.cp_initial_fmp revert_postamble)) /\
    LENGTH (compute_operands inst) <= 16 /\
    LENGTH (compute_operands inst) <=
      LENGTH (SND (emit_input_plan inst.inst_opcode
        (compute_operands inst) next_liveness ps)).ps_stack /\
    (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
      IS_SOME (stack_get_depth op ps.ps_stack) \/
      IS_SOME (FLOOKUP ps.ps_spilled op)) /\
    (!l. MEM (Label l) (compute_operands inst) ==>
         IS_SOME (FLOOKUP lo l)) /\
    (!lbl i. i < LENGTH (execute_plan cp.cp_initial_fmp ops) /\
             EL i (execute_plan cp.cp_initial_fmp ops) = AsmLabel lbl ==>
             ?off. FLOOKUP lo lbl = SOME off /\ off < dimword (:256) /\
                   FLOOKUP o2pc off = SOME (as.as_pc + i)) /\
    (!op. MEM op (compute_operands inst) ==>
          eval_operand op (frame_view fn ra vs) =
          operand_val (frame_view fn ra vs) lo op) /\
    (!op at. MEM op (compute_operands inst) /\
             (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/
              MEM at (compute_operands inst)) /\
             operand_equiv dfg op at ==>
             operand_val (frame_view fn ra vs) lo op =
             operand_val (frame_view fn ra vs) lo at) /\
    EVERY (\op. op <> dead_stack_marker /\
      !at. operand_equiv dfg op at ==> at <> dead_stack_marker)
      (compute_operands inst) /\
    EVERY (\s. case s of SOSpill off => off < dimword(:256)
      | SORestore off => off < dimword(:256) | _ => T) ops /\
    (!off. MEM (SORestore off) ops ==> off < dimword(:256)) /\
    fn_frame_inv ctx cp lo fn ra rest mem0 ps vs as /\
    generate_inst_plan liveness dfg cfg fn inst
      next_liveness is_halting next_is_term bb_label ps =
      SOME (ops, ps') /\
    asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp ops) ==>
    !a vs'. step_inst fuel ctx inst vs = Abort a vs' ==>
      ?n as'.
        n <= LENGTH (execute_plan cp.cp_initial_fmp ops) + 7 /\
        ((a = Revert_abort /\ asm_steps lo o2pc prog n as = AsmRevert as') \/
         (a = ExHalt_abort /\ asm_steps lo o2pc prog n as = AsmFault as')) /\
        venom_asm_terminal_rel vs' as' /\
        (inst_create_size_ok inst vs ==> create_safe_prefix lo o2pc prog n as)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all gen_inst_abort_frame_sim_deep_at >> simp[]
QED

(* Executable abort probe: a static creation still inspects the prepared
   operands.  Safety and the fault step hold at that same assembly state. *)
Theorem static_creation_abort_safe:
  inst_wf inst /\ inst_create_size_ok inst vs /\
  ((inst.inst_opcode = CREATE /\ name = "CREATE") \/
   (inst.inst_opcode = CREATE2 /\ name = "CREATE2")) /\
  eval_operands inst.inst_operands vs = SOME vals /\
  st.as_stack = vals ++ rest /\ st.as_call_ctx.cc_static /\
  asm_block_at prog st.as_pc [AsmOp name] /\
  venom_asm_terminal_rel vs st ==>
  create_safe (EL st.as_pc prog) st.as_stack /\
  ?out. asm_steps lo o2pc prog 1 st = AsmFault out /\
    venom_asm_terminal_rel (halt_state (set_returndata [] vs)) out
Proof
  strip_tac >> (conj_tac
  >- ( `EL st.as_pc prog = AsmOp name` by gvs[asm_block_at_def] >>
       asm_rewrite_tac[] >> irule evaluated_creation_safe >> metis_tac[]) >>
  `LENGTH vals = LENGTH inst.inst_operands` by
    metis_tac[logEmitSimTheory.eval_operands_length] >>
  `MEM (name, LENGTH vals)
    [("SSTORE",2); ("TSTORE",2); ("SELFDESTRUCT",1); ("CREATE",3);
     ("CREATE2",4); ("CALL",7)]` by gvs[inst_wf_def] >>
  `(name = "CALL" ==> EL 2 vals <> 0w \/ st.as_outcomes = [])` by gvs[] >>
  drule_all static_write_fault_step >> simp[])
QED
