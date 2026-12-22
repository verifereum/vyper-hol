Theory loweringFunctionOpcodes
Ancestors
  moduleLowering compileEnv context emitHelper loweringShapeDefs venomInst
  ctorCallFreeRules ctorCallFreeValues ctorCallFreeABIDecode list pair

Theorem comp_ignore_bind_return_unit:
  comp_ignore_bind (m:unit compiler) (comp_return ()) = m
Proof
  simp[FUN_EQ_THM, comp_ignore_bind_def, comp_bind_def, comp_return_def,
       pairTheory.ELIM_UNCURRY, pairTheory.PAIR_FST_SND_EQ, oneTheory.one]
QED

Theorem outcomes_free_nonreentrant:
  ((!opc. MEM opc [TLOAD; SLOAD; TSTORE; SSTORE; EQ; ISZERO; ASSERT] ==> P opc) /\
   EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len s) ==>
   EVERY (\i. P i.inst_opcode)
     (state_inst_suffix prefix_len (SND (compile_nonreentrant_lock key trans view s)))) /\
  (P TSTORE /\ P SSTORE /\ EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len s) ==>
   EVERY (\i. P i.inst_opcode)
     (state_inst_suffix prefix_len (SND (compile_nonreentrant_unlock key trans view s))))
Proof
  rpt strip_tac >> fs[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp[compile_nonreentrant_lock_def, compile_nonreentrant_unlock_def] >>
  rpt (FIRST [CHANGED_TAC (simp[every_state_insts_return_suffix, opcode_every_emit_op_suffix,
      opcode_every_emit_void_suffix, opcode_every_emit_inst_suffix]),
    gen_tac, strip_tac, irule ctorCallFreeRulesTheory.every_state_insts_bind_suffix,
        irule ctorCallFreeRulesTheory.every_state_insts_ignore_bind_suffix,
    conj_tac, IF_CASES_TAC])
QED

Theorem outcomes_free_fixed_region:
  P ASSIGN ==>
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_fixed_region_with_id sz st)))
Proof
  strip_tac >>
  simp[compile_fixed_region_with_id_def, comp_bind_def, comp_ignore_bind_def,
    comp_return_def, fresh_id_def, fresh_var_def, emit_def,
    state_inst_suffix_def, state_insts_def, all_blocks_def, mk_inst_def,
    DROP_APPEND, EVERY_APPEND, rich_listTheory.EVERY_DROP]
QED

Theorem outcomes_free_constructor_epilogue_suffix:
  P ALLOCA /\ P ADD /\ P MCOPY /\ P CODECOPY /\ P RETURN ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_constructor_epilogue sz cap imm st)))
Proof
  strip_tac >> simp[compile_constructor_epilogue_def] >>
  rpt (FIRST [IF_CASES_TAC,
    ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
    gen_tac, CHANGED_TAC (simp[opcode_every_emit_op_suffix, opcode_every_emit_void_suffix,
      opcode_every_emit_inst_suffix, outcomes_free_alloc_buffer_suffix,
      every_state_insts_return_suffix])])
QED

Theorem outcomes_free_constructor_epilogue =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] outcomes_free_constructor_epilogue_suffix)


Theorem opcode_every_fixed_region:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_fixed_region_with_id sz st)))
Proof
  strip_tac >> match_mp_tac outcomes_free_fixed_region >> simp[]
QED

Theorem opcode_every_nonreentrant_lock:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_nonreentrant_lock key trans view st)))
Proof
  rpt strip_tac >> irule (cj 1 outcomes_free_nonreentrant) >>
  simp[DISJ_IMP_THM, FORALL_AND_THM]
QED

Theorem outcomes_free_abi_arg_ptr_guard_suffix:
  P LT /\ P ISZERO /\ P ASSERT /\
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_abi_arg_ptr_guard opc src parent st)))
Proof
  strip_tac >> simp[compile_abi_arg_ptr_guard_def] >> IF_CASES_TAC >>
  simp[every_state_insts_return_suffix] >>
  rpt (FIRST [CHANGED_TAC (simp[opcode_every_emit_op_suffix, opcode_every_emit_void_suffix]),
    gen_tac, strip_tac, irule every_state_insts_bind_suffix])
QED

Theorem outcomes_free_abi_arg_ptr_guard =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] outcomes_free_abi_arg_ptr_guard_suffix)


Theorem opcode_every_abi_arg_ptr_guard:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_abi_arg_ptr_guard opc src parent st)))
Proof
  rpt strip_tac >> irule outcomes_free_abi_arg_ptr_guard_suffix >> simp[]
QED

Theorem outcomes_free_decode_args_suffix:
  (!opc. MEM opc [ADD; MUL; LT; GT; EQ; AND; OR; NOT; ISZERO; SHR; SHL;
     SIGNEXTEND; ASSERT; MLOAD; MSTORE; MCOPY; ALLOCA; JMP; JNZ] ==> P opc) ==>
  !args ce off opc hi base.
  P opc /\ (opc = CALLDATALOAD ==> P CALLDATACOPY) /\
  (opc = DLOAD ==> P DLOADBYTES) ==> !st.
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_decode_args ce args off opc hi base st)))
Proof
  strip_tac >> mp_tac outcomes_free_abi_decode_suffix >>
  impl_tac >- simp[DISJ_IMP_THM] >> strip_tac >>
  fs[DISJ_IMP_THM, FORALL_AND_THM] >>
  Induct >> simp[compile_decode_args_def, every_state_insts_return_suffix] >>
  qx_gen_tac `arg` >> PairCases_on `arg` >> rpt gen_tac >> strip_tac >>
  simp[compile_decode_args_def] >>
  rpt (FIRST [IF_CASES_TAC >> gvs[],
    ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
    gen_tac, CHANGED_TAC (simp[opcode_every_emit_op_suffix, opcode_every_emit_void_suffix,
      outcomes_free_abi_clamp, every_state_insts_return_suffix])]) >>
  BasicProvers.TOP_CASE_TAC >>
  gvs[every_state_insts_return_suffix, opcode_every_emit_void_suffix] >>
  BasicProvers.TOP_CASE_TAC >>
  gvs[every_state_insts_return_suffix, opcode_every_emit_void_suffix] >>
  qid_spec_tac `st` >>
  rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
    gen_tac, CHANGED_TAC (simp[opcode_every_emit_op_suffix,
      outcomes_free_abi_arg_ptr_guard_suffix, every_state_insts_return_suffix])])
QED

Theorem outcomes_free_decode_args =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] outcomes_free_decode_args_suffix)


Theorem opcode_every_decode_args:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !args ce off opc hi base. P opc ==> !st.
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_decode_args ce args off opc hi base st)))
Proof
  strip_tac >> mp_tac outcomes_free_decode_args_suffix >>
  impl_tac >- simp[DISJ_IMP_THM] >> simp[]
QED

Theorem outcomes_free_register_abi_arg_suffix:
  (!opc. MEM opc [ADD; MUL; LT; GT; EQ; AND; OR; NOT; ISZERO; SHR; SHL;
     SIGNEXTEND; ASSERT; MLOAD; MSTORE; MCOPY; ALLOCA; JMP; JNZ] ==> P opc) /\
  P opc /\ (opc = CALLDATALOAD ==> P CALLDATACOPY) /\
  (opc = DLOAD ==> P DLOADBYTES) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_register_abi_arg ce name prim dyn info n off
                         opc hi base_adj st)))
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `P`, `prefix_len` |-> `prefix_len`] outcomes_free_abi_decode_suffix) >>
  impl_tac >- simp[DISJ_IMP_THM] >> strip_tac >>
  fs[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp[compile_register_abi_arg_def] >>
  rpt (FIRST [CHANGED_TAC (simp[opcode_every_emit_op_suffix, outcomes_free_abi_arg_ptr_guard_suffix,
      outcomes_free_alloc_buffer_suffix, every_state_insts_return_suffix]),
    IF_CASES_TAC, ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac, gen_tac]) >>
  first_x_assum irule >> simp[]
QED

Theorem outcomes_free_register_abi_arg =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] outcomes_free_register_abi_arg_suffix)

Theorem outcomes_free_register_constructor_args:
  (!opc. MEM opc [ADD; MUL; LT; GT; EQ; AND; OR; NOT; ISZERO; SHR; SHL;
     SIGNEXTEND; ASSERT; MLOAD; MSTORE; MCOPY; ALLOCA; JMP; JNZ] ==> P opc) /\
  P DLOAD /\ P DLOADBYTES ==>
  !args ce off sz st.
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_register_constructor_args ce args off sz st)))
Proof
  strip_tac >>
  Induct >- simp[compile_register_constructor_args_def, every_state_insts_return_suffix] >>
  qx_gen_tac `arg` >> PairCases_on `arg` >> rpt gen_tac >>
  qmatch_goalsub_rename_tac `compile_register_constructor_args env ((nm,_)::_)` >>
  Cases_on `FLOOKUP env.ce_vars nm` >> simp[compile_register_constructor_args_def] >>
  Cases_on `var_location_memory_size x` >> simp[] >>
  qid_spec_tac `st` >> ho_match_mp_tac every_state_insts_bind_suffix >> simp[] >>
  rpt strip_tac >> irule outcomes_free_register_abi_arg_suffix >> simp[DISJ_IMP_THM]
QED

Theorem register_constructor_args_defaults:
  !args cenv off sz st.
    (FST (compile_register_constructor_args cenv args off sz st)).ce_func_defaults =
    cenv.ce_func_defaults
Proof
  Induct >- simp[compile_register_constructor_args_def, comp_return_def] >>
  PairCases >> rpt gen_tac >>
  Cases_on `FLOOKUP cenv.ce_vars h0` >>
  simp[Once compile_register_constructor_args_def] >>
  qmatch_goalsub_rename_tac `var_location_memory_size loc` >>
  Cases_on `var_location_memory_size loc` >> simp[] >>
  simp[comp_bind_def, comp_return_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  qpat_x_assum `compile_register_abi_arg _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[compile_register_abi_arg_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[]
QED

Theorem register_constructor_args_struct_fields:
  !args cenv off sz st.
    (FST (compile_register_constructor_args cenv args off sz st)).ce_struct_fields =
    cenv.ce_struct_fields
Proof
  Induct >- simp[compile_register_constructor_args_def, comp_return_def] >>
  PairCases >> rpt gen_tac >>
  Cases_on `FLOOKUP cenv.ce_vars h0` >>
  simp[Once compile_register_constructor_args_def] >>
  qmatch_goalsub_rename_tac `var_location_memory_size loc` >>
  Cases_on `var_location_memory_size loc` >> simp[] >>
  simp[comp_bind_def, comp_return_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  qpat_x_assum `compile_register_abi_arg _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[compile_register_abi_arg_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[]
QED

Theorem every_state_insts_constructor_args_bind[local]:
  (!st. EVERY P (state_inst_suffix prefix_len st) ==>
    EVERY P (state_inst_suffix prefix_len
      (SND (compile_register_constructor_args ce args off sz st)))) /\
  (!env. env.ce_func_defaults = ce.ce_func_defaults ==>
    !st. EVERY P (state_inst_suffix prefix_len st) ==> EVERY P (state_inst_suffix prefix_len (SND (f env st)))) ==>
  !st. EVERY P (state_inst_suffix prefix_len st) ==>
    EVERY P (state_inst_suffix prefix_len
      (SND (comp_bind (compile_register_constructor_args ce args off sz) f st)))
Proof
  rpt strip_tac >>
  qspecl_then [`args`, `ce`, `off`, `sz`, `st`] mp_tac
    register_constructor_args_defaults >>
  Cases_on `compile_register_constructor_args ce args off sz st` >>
  gvs[comp_bind_def] >> metis_tac[pairTheory.SND]
QED

Theorem constructor_prefix_opcode_every_suffix:
  (!opc. MEM opc [CALLVALUE; ASSIGN; TLOAD; SLOAD; TSTORE; SSTORE; CODECOPY;
     RETURN; DLOAD; ADD; MUL; LT; GT; EQ; AND; OR; NOT; ISZERO; SHR; SHL;
     SIGNEXTEND; ASSERT; MLOAD; MSTORE; MCOPY; DLOADBYTES; ALLOCA; JMP; JNZ]
     ==> P opc) /\
  (!ce st. ce.ce_func_defaults = cenv.ce_func_defaults /\
     EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
     EVERY (\i. P i.inst_opcode)
       (state_inst_suffix prefix_len (SND (compile_stmts ce NoLoop NoneT fbody st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND
      (do (if ~pay then
             do cv <- emit_op CALLVALUE [];
                no_val <- emit_op ISZERO [cv]; emit_void ASSERT [no_val] od
           else return ());
          imm <- (if cap > 0 then
                    do p <- compile_fixed_region_with_id cap;
                       return (SND p).buf_operand od
                  else return (Lit 0w));
          ce <- compile_register_constructor_args
            (cenv with ce_imm_alloca := (if cap > 0 then SOME imm else NONE)) args 0 sz;
          (if nr then compile_nonreentrant_lock key trans view else return ());
          lbl <- fresh_label "ctor_exit";
          compile_stmts (ce with ce_ctor_exit_label := SOME lbl) NoLoop NoneT fbody;
          cs <- comp_get;
          (if block_is_terminated cs then return () else emit_inst JMP [Label lbl] []);
          new_block lbl;
          (if nr then compile_nonreentrant_unlock key trans view else return ());
          compile_constructor_epilogue runtime_size cap imm od st)))
Proof
  strip_tac >>
  `!args ce off sz st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
     EVERY (\i. P i.inst_opcode)
       (state_inst_suffix prefix_len (SND (compile_register_constructor_args ce args off sz st)))` by
    (rpt strip_tac >> irule outcomes_free_register_constructor_args >>
     fs[DISJ_IMP_THM, FORALL_AND_THM]) >>
  `!st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
     EVERY (\i. P i.inst_opcode)
       (state_inst_suffix prefix_len (SND (compile_nonreentrant_lock key trans view st))) /\
     EVERY (\i. P i.inst_opcode)
       (state_inst_suffix prefix_len (SND (compile_nonreentrant_unlock key trans view st)))` by
    (gen_tac >> strip_tac >> conj_tac >|
       [irule (cj 1 outcomes_free_nonreentrant),
        irule (cj 2 outcomes_free_nonreentrant)] >>
     fs[DISJ_IMP_THM, FORALL_AND_THM]) >>
  fs[DISJ_IMP_THM, FORALL_AND_THM] >>
  rpt (FIRST [IF_CASES_TAC,
    (ho_match_mp_tac every_state_insts_constructor_args_bind >> conj_tac
      >- simp[] >> gen_tac >> disch_tac),
    ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
    gen_tac, CHANGED_TAC (fs[opcode_every_emit_op_suffix, opcode_every_emit_void_suffix,
      opcode_every_emit_inst_suffix, every_state_insts_return_suffix, every_state_insts_get_suffix,
      every_state_insts_new_block_suffix, every_state_insts_fresh_label_suffix,
      outcomes_free_fixed_region, outcomes_free_constructor_epilogue_suffix])]) >>
  rpt strip_tac >> first_x_assum irule >> simp[]
QED

Theorem constructor_prefix_opcode_every =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] constructor_prefix_opcode_every_suffix)


Theorem outcomes_free_constructor_prefix:
  (!opc. MEM opc [CALLVALUE; ASSIGN; TLOAD; SLOAD; TSTORE; SSTORE; CODECOPY;
     RETURN; DLOAD; ADD; MUL; LT; GT; EQ; AND; OR; NOT; ISZERO; SHR; SHL;
     SIGNEXTEND; ASSERT; MLOAD; MSTORE; MCOPY; DLOADBYTES; ALLOCA; JMP; JNZ]
     ==> P opc) /\
  (!ce st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
     EVERY (\i. P i.inst_opcode)
       (state_inst_suffix prefix_len (SND (compile_stmts ce NoLoop NoneT fbody st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND
      (do (if ~pay then
             do cv <- emit_op CALLVALUE [];
                no_val <- emit_op ISZERO [cv]; emit_void ASSERT [no_val] od
           else return ());
          imm <- (if cap > 0 then
                    do p <- compile_fixed_region_with_id cap;
                       return (SND p).buf_operand od
                  else return (Lit 0w));
          ce <- compile_register_constructor_args
            (cenv with ce_imm_alloca := (if cap > 0 then SOME imm else NONE)) args 0 sz;
          (if nr then compile_nonreentrant_lock key trans view else return ());
          lbl <- fresh_label "ctor_exit";
          compile_stmts (ce with ce_ctor_exit_label := SOME lbl) NoLoop NoneT fbody;
          cs <- comp_get;
          (if block_is_terminated cs then return () else emit_inst JMP [Label lbl] []);
          new_block lbl;
          (if nr then compile_nonreentrant_unlock key trans view else return ());
          compile_constructor_epilogue runtime_size cap imm od st)))
Proof
  rpt strip_tac >> irule constructor_prefix_opcode_every_suffix >> simp[]
QED
