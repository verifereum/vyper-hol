Theory concretizeLayoutLocalConditionalJump
Ancestors concretizeLayoutCutSafe o1SafeUpto concretizeLayoutLocalOffset
  frameRelocationValues frameRelocationLocal frameRelocationDemand
  frameRelocationTaintOrder frameRelocationCopyTaint frameRelocationMemory concretizeLayoutReaderContext
  frameRelocationEnvironment frameRelocationBinding frameJointDemand frameJointTrace
  frameJointTransition frameResolvedTrace frameJointTaint frameOriginUpdates
  frameRelocationCleanOperands frameRelocationReachableSupport frameRelocationGuardedValues
  concretizeLayoutOperandCleanliness concretizeLayoutLoadProduction
  pointerConfinedDefs memLocDefs frameOriginReachable frameOriginHistory
  ptrDiscipline venomExecSemantics venomState venomWf codegenRel finite_map pred_set list
  o1SafeUptoOf concretizePtrRow

Theorem conditional_jump_operands:
  vs0.vs_allocas = FEMPTY /\ ptr_discipline_upto F lo ncut C vs0 /\ gas_cut ncut vs0 s /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions /\
  frame_reachable F vs0 C stk PG G tn fn inst s /\
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  o1_fn_shape_at ShapeO2 C fn /\ fn_ptr_ok P fn /\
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
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs0 C stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
    (irule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
     gvs[MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def] >> metis_tac[]) >>
  imp_res_tac ptr_discipline_upto_implies_of >>
  imp_res_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] ptr_discipline_upto_of_mono)
    (Q.GENL [`P`,`fn`] fn_ptr_ok_concretize_ptr_ok)) >>
  `taint_ok fn tn inst s` by (drule_all ptr_discipline_upto_at >> simp[]) >>
  `!u. FLOOKUP rv u <> NONE ==> u IN fn_pv P fn` by
    (drule resolved_config_current >> simp[] >> strip_tac >>
     rpt strip_tac >> drule_all reachable_resolved_support >> simp[]) >>
  `!w. MEM (Var w) inst.inst_operands ==> clean_scalar (retpc_var fn) rv tn w` by
    (rpt strip_tac >>
     `~is_pointer_preserving_op inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
      ~MEM inst.inst_opcode [EQ; LT; GT; ASSIGN; PHI; RET; SETFMP; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE] /\
      mem_write_ops inst = NONE /\ mem_read_ops inst = NONE` by
       (gvs[MEM] >> simp[is_pointer_preserving_op_def, mem_write_ops_def, mem_read_ops_def]) >>
     drule_all nonpointer_operand_clean >> simp[]) >>
  rpt strip_tac >>
  drule_at (Pat `local_rel _ _ _ _ _ _ _`) guarded_scalar_operand >>
  disch_then (qspec_then `op` mp_tac) >>
  gvs[relocation_env_def] >> metis_tac[]
QED

val _ = export_theory();
