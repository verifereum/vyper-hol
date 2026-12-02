(* Instruction boundaries for the shared revert encoder. *)
Theory revertReasonPtr
Ancestors
  reasonRepresentationPtr fragExecPtr fragGasSeqPtr stmtAbortPtr
  bodyPtrDefs ptrSafeRun ptrDiscipline venomInst venomState
  venomExecSemantics words codegenRel contextCodegenRel memLocDefs

Theorem ptr_inst_ok_revert:
  ptr_covers G tn p s (w2n n) /\
  eval_operand len s = SOME n /\ op_taint tn len = {} /\
  DISJOINT (range_bytes (memory_range_of_operands (Var p) len s)) tn.t_mem /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  !fuel. ptr_inst_ok D 0 fuel ctx fn G tn
    (mk_inst id REVERT [Var p; len] []) s
Proof
  rpt strip_tac >> gvs[ptr_covers_def] >>
  simp[ptr_inst_ok_def, allocas_from_def, mk_inst_def] >>
  conj_tac >-
    (simp[access_ok_def, source_memory_write_ranges_def,
          source_memory_read_ranges_def, memory_range_of_operands_def,
          mk_inst_def, eval_operand_def] >>
     rpt strip_tac >> gvs[mem_read_ops_def] >> metis_tac[]) >>
  conj_tac >-
    (simp[taint_ok_def, source_memory_read_ranges_def, mk_inst_def] >>
     conj_tac >- (gen_tac >> metis_tac[]) >>
     map_every qx_gen_tac [`off`, `k`, `i`] >> CCONTR_TAC >> fs[] >>
     `i IN range_bytes (memory_range_of_operands (Var p) len s)` by
       (simp[range_bytes_def] >> metis_tac[]) >>
     metis_tac[pred_setTheory.IN_DISJOINT]) >>
  simp[step_inst_non_invoke] >>
  simp[step_inst_base_opcode_eqs, mk_inst_def, eval_operand_def]
QED
