Theory concretizeLayoutLocalConditionalJump
Ancestors concretizeLayoutCutSafe o1SafeUpto concretizeLayoutLocalJump concretizeLayoutLocalOffset
  frameRelocationValues frameRelocationLocal frameRelocationDemand
  frameRelocationTaintOrder frameRelocationCopyTaint frameRelocationMemory concretizeLayoutReaderContext
  frameRelocationEnvironment frameRelocationBinding frameJointDemand frameJointTrace
  frameJointTransition frameResolvedTrace frameJointTaint frameOriginUpdates
  frameRelocationCleanOperands frameRelocationReachableSupport frameRelocationGuardedValues
  concretizeLayoutOperandCleanliness concretizeLayoutLoadProduction
  pointerConfinedDefs memLocDefs frameOriginReachable frameOriginHistory
  ptrDiscipline venomExecSemantics venomState venomWf codegenRel finite_map pred_set list

Theorem conditional_jump_execution:
  MEM inst.inst_opcode [JNZ; DJMP] /\
  s.vs_labels = t.vs_labels /\
  (!op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t) /\
  step_inst_base inst s = OK post ==>
  ?lbl. post = jump_to lbl s /\ step_inst_base inst t = OK (jump_to lbl t)
Proof
  simp[MEM] >> strip_tac >>
  qpat_x_assum `step_inst_base inst s = OK post` mp_tac >>
  simp[step_inst_base_opcode_eqs]
  >- (disch_then
        (strip_assume_tac o SIMP_RULE (srw_ss ()) [AllCaseEqs()]) >>
      gvs[] >> metis_tac[]) >>
  strip_tac >>
  Cases_on `inst.inst_operands` >> fs[] >>
  rename1 `inst.inst_operands = selector::label_ops` >>
  `eval_operand selector t = eval_operand selector s` by metis_tac[] >>
  Cases_on `eval_operand selector s` >> fs[] >>
  Cases_on `extract_labels label_ops` >> fs[] >>
  rename1 `eval_operand selector s = SOME addr` >>
  Cases_on `resolve_label_addr t.vs_labels addr` >> fs[] >>
  rename1 `resolve_label_addr t.vs_labels addr = SOME lbl` >>
  rename1 `extract_labels label_ops = SOME labels` >>
  Cases_on `MEM lbl labels` >> gvs[] >>
  qexists_tac `lbl` >> simp[]
QED

Theorem conditional_jump_operands:
  vs0.vs_allocas = FEMPTY /\ ptr_discipline_upto lo ncut C vs0 /\ gas_cut ncut vs0 s /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  frame_reachable vs0 C stk PG G tn fn inst s /\
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  o1_fn_shape C fn /\ fn_ptr_ok P fn /\
  MEM inst (fn_insts fn) /\ MEM inst.inst_opcode [JNZ; DJMP] /\
  relocation_env s t /\
  local_rel (\u. F)
    (guarded_ptr (retpc_var fn)
      (activation_lookup (0:num) (concretize_positions C')
        (birth::ids) (fn::MAP (\f. f.cf_fn) stk)) rv)
    (guarded_bytes (retpc_var fn) rv tn) R Obs s t ==>
  !op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t
Proof
  strip_tac >>
  `taint_ok fn tn inst s` by (drule_all ptr_discipline_upto_at >> simp[]) >>
  `!u. FLOOKUP rv u <> NONE ==> u IN fn_pv P fn` by
    (drule resolved_config_current >> simp[] >> strip_tac >>
     rpt strip_tac >> drule_all reachable_resolved_support >> simp[]) >>
  `!w. MEM (Var w) inst.inst_operands ==> clean_scalar (retpc_var fn) rv tn w` by
    (rpt strip_tac >>
     `~is_pointer_preserving_op inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
      ~MEM inst.inst_opcode [EQ; LT; GT; ASSIGN; PHI; RET; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE] /\
      mem_write_ops inst = NONE /\ mem_read_ops inst = NONE` by
       (gvs[MEM] >> simp[is_pointer_preserving_op_def, mem_write_ops_def, mem_read_ops_def]) >>
     drule_all nonpointer_operand_clean >> simp[]) >>
  rpt strip_tac >>
  drule_at (Pat `local_rel _ _ _ _ _ _ _`) guarded_scalar_operand >>
  disch_then (qspec_then `op` mp_tac) >>
  gvs[relocation_env_def] >> metis_tac[]
QED

Theorem concretize_conditional_jump_local_complete:
  vs0.vs_allocas = FEMPTY /\ layout_cut_safe D lo ncut vs0 C q /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  joint_trace vs0 C q0 es qs q /\ c < LENGTH es /\
  EL c (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
  EL c es = SOME (OriginOrdinary fuel post) /\
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  o1_fn_shape C fn /\ fn_ptr_ok P fn /\
  MEM inst (fn_insts fn) /\ MEM inst.inst_opcode [JNZ; DJMP] /\
  step_inst_base inst s = OK post /\ s.vs_current_bb = t.vs_current_bb /\
  relocation_env s t /\ relocation_reader_context s t /\
  local_rel (\u. F)
    (guarded_ptr (retpc_var fn)
      (activation_lookup (0:num) (concretize_positions C')
        (birth::ids) (fn::MAP (\f. f.cf_fn) stk)) rv)
    (guarded_bytes (retpc_var fn) rv tn)
    (joint_relocation_demand lo (concretize_positions C') q0 es qs c)
    (\s t. dead_result_rel D (Halt s) (Halt t)) s t /\
  relocation_taint_le
    (joint_relocation_demand lo (concretize_positions C') q0 es qs c) tn un ==>
  ?t'. step_inst_base inst t = OK t' /\
    local_rel (\u. F)
      (guarded_ptr (retpc_var fn)
        (activation_lookup (0:num) (concretize_positions C')
          (birth::ids) (fn::MAP (\f. f.cf_fn) stk)) rv)
      (guarded_bytes (retpc_var fn) rv (step_taint inst s post tn))
      (joint_relocation_demand lo (concretize_positions C') q0 es qs (SUC c))
      (\s t. dead_result_rel D (Halt s) (Halt t)) post t' /\
    step_prov PG (SND o_f rv) inst post = SND o_f rv /\
    relocation_taint_le
      (joint_relocation_demand lo (concretize_positions C') q0 es qs (SUC c))
      (step_taint inst s post tn) (step_taint inst t t' un) /\
    relocation_env post t' /\ relocation_reader_context post t' /\
    post.vs_current_bb = t'.vs_current_bb /\
    post.vs_prev_bb = t'.vs_prev_bb /\ post.vs_inst_idx = t'.vs_inst_idx /\
    step_taint inst s post tn = tn /\ step_taint inst t t' un = un
Proof
  (* JNZ and DJMP are terminators, so neither has an OriginOrdinary edge. *)
  strip_tac >>
  drule_all joint_trace_edge_at >> simp[joint_transition_ordinary] >>
  strip_tac >> fs[MEM] >> gvs[venomInstTheory.is_terminator_def]
QED

val _ = export_theory();
