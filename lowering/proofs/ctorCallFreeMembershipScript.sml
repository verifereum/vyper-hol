(* Opcode exclusion for membership CFG construction. *)
Theory ctorCallFreeMembership
Ancestors
  list pair vyperAST venomInst loweringShapeDefs exprLowering
  ctorCallFreeRules ctorCallFreeValues

Theorem outcomes_free_emit_membership_eqs:
  !elems s. P EQ /\ EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len s) ==>
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (emit_membership_eqs needle elems s)))
Proof
  Induct_on `elems` >> rpt strip_tac >> simp[emit_membership_eqs_def] >>
  rpt (FIRST [CHANGED_TAC (simp[every_state_insts_return_suffix, opcode_every_emit_op_suffix,
      opcode_every_emit_void_suffix, opcode_every_emit_inst_suffix]),
    gen_tac, strip_tac, irule every_state_insts_bind_suffix, conj_tac, first_assum irule])
QED

Theorem outcomes_free_fold_membership_or:
  !cs acc s. P OR /\ EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len s) ==>
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (fold_membership_or acc cs s)))
Proof
  Induct_on `cs` >> rpt strip_tac >> simp[fold_membership_or_def] >>
  rpt (FIRST [CHANGED_TAC (simp[every_state_insts_return_suffix, opcode_every_emit_op_suffix,
      opcode_every_emit_void_suffix, opcode_every_emit_inst_suffix]),
    gen_tac, strip_tac, irule every_state_insts_bind_suffix, conj_tac, first_assum irule])
QED

Theorem outcomes_free_fold_membership_and:
  !cs acc s. P ISZERO /\ P AND /\ EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len s) ==>
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (fold_membership_and acc cs s)))
Proof
  Induct_on `cs` >> rpt strip_tac >> simp[fold_membership_and_def] >>
  rpt (FIRST [CHANGED_TAC (simp[every_state_insts_return_suffix, opcode_every_emit_op_suffix,
      opcode_every_emit_void_suffix, opcode_every_emit_inst_suffix]),
    gen_tac, strip_tac, irule every_state_insts_bind_suffix, conj_tac, first_assum irule])
QED

Theorem outcomes_free_compile_list_membership_in_suffix:
  P EQ /\ P OR /\ EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len s) ==>
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_list_membership_in needle elems s)))
Proof
  strip_tac >> simp[compile_list_membership_in_def] >> irule every_state_insts_bind_suffix >>
  simp[outcomes_free_emit_membership_eqs] >> Cases >> rpt strip_tac >>
  simp[every_state_insts_return_suffix, outcomes_free_fold_membership_or]
QED

Theorem outcomes_free_compile_list_membership_in =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] outcomes_free_compile_list_membership_in_suffix)


Theorem outcomes_free_compile_list_membership_notin_suffix:
  P EQ /\ P ISZERO /\ P AND /\ EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len s) ==>
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_list_membership_notin needle elems s)))
Proof
  strip_tac >> simp[compile_list_membership_notin_def] >> irule every_state_insts_bind_suffix >>
  simp[outcomes_free_emit_membership_eqs] >> Cases >> rpt strip_tac >>
  simp[every_state_insts_return_suffix] >> irule every_state_insts_bind_suffix >>
  simp[opcode_every_emit_op_suffix, opcode_every_emit_void_suffix, opcode_every_emit_inst_suffix,
      outcomes_free_fold_membership_and]
QED

Theorem outcomes_free_compile_list_membership_notin =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] outcomes_free_compile_list_membership_notin_suffix)


Theorem outcomes_free_compile_array_membership_loop:
  (!opc. MEM opc [JMP; ASSIGN; GT; ISZERO; ASSERT; EQ; JNZ; MUL; ADD] ==> P opc) /\
  (!addr st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (loader addr st)))) /\
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len s) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_array_membership_loop needle arr len sz off loader bound is_in s)))
Proof
  strip_tac >> fs[DISJ_IMP_THM, FORALL_AND_THM] >>
  Cases_on `bound` >> simp[compile_array_membership_loop_def] >>
  rpt (FIRST [CHANGED_TAC (simp[every_state_insts_return_suffix, opcode_every_emit_op_suffix,
      opcode_every_emit_void_suffix, opcode_every_emit_inst_suffix,
      every_state_insts_fresh_id_suffix, every_state_insts_fresh_var_suffix, every_state_insts_fresh_label_suffix,
          every_state_insts_new_block_suffix]),
    gen_tac, strip_tac, irule every_state_insts_bind_suffix, irule every_state_insts_ignore_bind_suffix,
    conj_tac, IF_CASES_TAC, first_assum irule])
QED

Theorem outcomes_free_compile_var_array_membership_suffix:
  (!opc. MEM opc [JMP; ASSIGN; GT; ISZERO; ASSERT; EQ; JNZ; MUL; ADD;
    ILOAD; DLOAD; MLOAD; SLOAD; TLOAD; CALLDATALOAD] ==> P opc) /\
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len s) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_var_array_membership ce needle arr ty is_in s)))
Proof
  strip_tac >> fs[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp[compile_var_array_membership_def] >> irule every_state_insts_bind_suffix >>
  conj_tac
  >- (rpt strip_tac >> BETA_TAC >> irule (SRULE [DISJ_IMP_THM, FORALL_AND_THM]
        outcomes_free_compile_array_membership_loop) >> simp[outcomes_free_ptr_load_suffix]) >>
  rpt CASE_TAC >> simp[every_state_insts_return_suffix, outcomes_free_ptr_load_suffix]
QED

Theorem outcomes_free_compile_var_array_membership =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] outcomes_free_compile_var_array_membership_suffix)


Theorem opcode_every_list_membership_in:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_list_membership_in v xs st)))
  )
Proof
  rpt strip_tac >> irule outcomes_free_compile_list_membership_in_suffix >> simp[DISJ_IMP_THM, FORALL_AND_THM]
QED

Theorem opcode_every_list_membership_notin:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_list_membership_notin v xs st)))
  )
Proof
  rpt strip_tac >> irule outcomes_free_compile_list_membership_notin_suffix >> simp[DISJ_IMP_THM, FORALL_AND_THM]
QED

Theorem opcode_every_var_array_membership:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_var_array_membership ce v vv t isin st)))
  )
Proof
  rpt strip_tac >> irule outcomes_free_compile_var_array_membership_suffix >> simp[DISJ_IMP_THM, FORALL_AND_THM]
QED
