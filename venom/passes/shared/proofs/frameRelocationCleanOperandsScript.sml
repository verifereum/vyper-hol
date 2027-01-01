Theory frameRelocationCleanOperands
Ancestors o2PassContract[qualified] frameRelocationGuardedValues frameRelocationOpaque
  frameRelocationReachableSupport frameRelocationArithmeticClassification
  concretizePtrParamSupport ptrDiscipline finite_map list concretizePtrRow

Theorem taint_ok_operand_exclusion:
  taint_ok fn tn inst s /\ MEM op inst.inst_operands /\
  ~MEM inst.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE] ==>
  op_taint tn op = {}
Proof
  simp[taint_ok_def] >> metis_tac[]
QED

Theorem disciplined_clean_scalar:
  o1_fn_shape_at ShapeO2 C fn /\ fn_concretize_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  taint_ok fn tn inst s /\
  ~MEM inst.inst_opcode [ASSIGN; PHI; RET; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE] /\
  MEM (Var v) inst.inst_operands /\ FLOOKUP rv v = NONE ==>
  clean_scalar (retpc_var fn) rv tn v
Proof
  strip_tac >> simp[clean_scalar_def] >> conj_tac
  >- (strip_tac >> drule_all disciplined_retpc_operand_use >> gvs[MEM]) >>
  `~MEM inst.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE]`
    by fs[MEM, DE_MORGAN_THM] >>
  drule_all taint_ok_operand_exclusion >> simp[]
QED

Theorem disciplined_scalar_operand:
  o1_fn_shape_at ShapeO2 C fn /\ fn_concretize_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  taint_ok fn tn inst s /\
  ~MEM inst.inst_opcode [ASSIGN; PHI; RET; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE] /\
  MEM op inst.inst_operands /\
  (!v. op = Var v ==> FLOOKUP rv v = NONE) /\
  s.vs_labels = t.vs_labels /\
  local_rel (\u. F) (guarded_ptr (retpc_var fn) L rv)
    (guarded_bytes (retpc_var fn) rv tn) R Obs s t ==>
  eval_operand op s = eval_operand op t
Proof
  strip_tac >> irule guarded_scalar_operand >>
  simp[] >> goal_assum (drule_at Any) >>
  rpt strip_tac >> irule disciplined_clean_scalar >> metis_tac[]
QED
