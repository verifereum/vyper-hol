Theory decodeSuffixOrdinary
Ancestors
  decodeAbortDefs decodeJointNonforward fnFrameSymbolicPrefix contextCodegenRel codegenRel
  stepWriteFootprintBase oracleExecProps venomInstProofs1 venomExecProofs
  venomExecSemantics venomState venomInst venomEffects venomWf finite_map pred_set list

Theorem decode_prefix_noncall:
  decode_prefix_opcode op ==>
  ~is_terminator op /\ op <> INVOKE /\ op <> CALL /\ op <> STATICCALL /\
  op <> DELEGATECALL /\ op <> CREATE /\ op <> CREATE2
Proof
  simp[decode_prefix_opcode_def] >> strip_tac >>
  rpt conj_tac >> CCONTR_TAC >> gvs[write_effects_def, all_effects_def]
QED

Theorem decode_prefix_step_control:
  decode_prefix_opcode i.inst_opcode /\ step_inst_base i s = OK v ==>
  v.vs_current_bb = s.vs_current_bb /\ v.vs_requests = s.vs_requests
Proof
  strip_tac >> drule decode_prefix_noncall >> strip_tac >>
  drule_all step_inst_base_preserves_all >> strip_tac >>
  drule_all step_inst_base_oracle >> simp[]
QED

Triviality update_var_same_value:
  ?prior. update_var out prior (update_var out value st) = update_var out value st
Proof
  qexists_tac `value` >> simp[update_var_def, FUPDATE_EQ]
QED

Theorem decode_prefix_result_id:
  inst_wf inst /\ decode_prefix_opcode inst.inst_opcode /\
  ~operand_only_opcode inst.inst_opcode /\ inst.inst_outputs = [out] /\
  step_inst_base inst st = OK next ==>
  ?value. update_var out value next = next
Proof
  Cases_on `inst.inst_opcode` >>
  simp[operand_only_opcode_def] >>
  simp[decode_prefix_opcode_def, is_terminator_def, is_alloca_op_def,
       is_raw_fmp_opcode_def, is_pseudo_def, write_effects_def, all_effects_def,
       empty_effects_def] >>
  simp[inst_wf_def, step_inst_base_opcode_eqs] >>
  simp[exec_read0_def, exec_read1_def, exec_gas_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  metis_tac[update_var_same_value]
QED

Triviality decode_ordinary_guard:
  decode_prefix_opcode i.inst_opcode /\
  i.inst_opcode <> MLOAD /\ i.inst_opcode <> ILOAD /\ i.inst_opcode <> SHA3 ==>
  focus_s7_symbolic_guard_own lo cpl fn i s
Proof
  Cases_on `i.inst_opcode` >>
  simp[decode_prefix_opcode_def, is_terminator_def, is_alloca_op_def,
       is_raw_fmp_opcode_def, is_pseudo_def, write_effects_def, all_effects_def,
       empty_effects_def] >>
  simp[focus_s7_symbolic_guard_own_def, source_memory_reads_disjoint_def,
       source_memory_read_ranges_def, context_source_memory_writes_disjoint_def,
       source_memory_write_ranges_def]
QED

Theorem decode_ordinary_active_step:
  focus_s7_symbolic_context_own allow_own unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  active_frame_symbolic_plan_own lo env own rp unit cpl p fn s a ra rest mem0
    ret srest labs ss /\ active_inst fn i s /\ in_decode_abort_prefix fn s /\
  decode_prefix_opcode i.inst_opcode /\ step_inst_base i s = OK v /\
  i.inst_opcode <> MLOAD /\ i.inst_opcode <> ILOAD /\ i.inst_opcode <> SHA3 ==>
  ?n b bs. sym_steps_mode allow_own p env own n ss = SymOK bs /\
    active_frame_symbolic_plan_own lo env own rp unit cpl p fn
      (v with vs_inst_idx := SUC s.vs_inst_idx) b ra rest mem0 ret srest labs bs
Proof
  strip_tac >>
  drule decode_prefix_noncall >> strip_tac >>
  `step_inst 0 unit.cu_context i s = OK v` by simp[step_inst_non_invoke] >>
  `focus_s7_symbolic_guard_own lo cpl fn i s` by
    (irule decode_ordinary_guard >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `~in_revert_forward fn s` by metis_tac[decode_abort_prefix_not_forwarding] >>
  drule_all active_frame_symbolic_ordinary_own >> simp[]
QED
