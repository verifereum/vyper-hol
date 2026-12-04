Theory functionInlinerSiteReplayAdvanceDispatch
Ancestors
  functionInlinerSiteReplayAdvanceEffects functionInlinerSiteReplayAdvanceBinary
  functionInlinerSiteReplayAdvanceMemoryArgs functionInlinerSiteReplayAdvanceMemoryWrites
  functionInlinerSiteReplayAdvanceStorage functionInlinerSiteReplayAdvanceObserve functionInlinerSiteReplayAdvanceExternal
  functionInlinerSiteStep functionInlinerSiteRun functionInlinerSiteRel o1PassContract
  frameRelocationScalarSteps frameRelocationCleanValueSteps o1LowerDloadOccurrence
  unitShapeDefs ptrDiscipline venomInst venomWf venomState venomExecSemantics allocaFrontierBound
  finite_map list arithmetic

Theorem inl_advance_value_opcode_cases[local]:
  ~is_terminator op /\ pre_fmp_opcode op /\ ~is_param_opcode op /\
  ~MEM op [INVOKE;PHI;ALLOCA;DALLOCA;MEMTOP;OFFSET] ==>
  is_read0_opcode op \/ op = ASSIGN \/ MEM op [ADD;SUB] \/ MEM op [SHL;SHR;SAR;MUL] \/
  MEM op [EQ;LT;GT] \/ MEM op [NOP;ASSERT;ASSERT_UNREACHABLE] \/
  MEM op [DLOAD;BLOCKHASH;BLOBHASH;BALANCE;EXTCODESIZE;EXTCODEHASH;CALLDATALOAD] \/
  MEM op [MLOAD;MSTORE;MCOPY] \/ MEM op [MSTORE8;CALLDATACOPY;CODECOPY;RETURNDATACOPY;DLOADBYTES;EXTCODECOPY] \/
  MEM op [SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] \/
  MEM op [SHA3;CREATE;CREATE2] \/ op = LOG \/ MEM op [CALL;STATICCALL;DELEGATECALL] \/
  (scalar_binary_opcode op /\ ~MEM op [ADD;SUB;MUL;LT;GT;EQ]) \/ MEM op [ISZERO;NOT;ADDMOD;MULMOD]
Proof
  Cases_on `op` >> simp[is_terminator_def, pre_fmp_opcode_def, is_param_opcode_def,
                        is_read0_opcode_def, scalar_binary_opcode_def]
QED

Theorem inl_advance_clean_shape[local]:
  inst_wf i /\ (scalar_binary_opcode i.inst_opcode \/ MEM i.inst_opcode [ISZERO;NOT;ADDMOD;MULMOD]) ==>
  clean_value_shape i
Proof
  simp[clean_value_shape_def, scalar_binary_opcode_def] >> strip_tac >>
  gvs[inst_wf_def, scalar_binary_opcode_def]
QED

Theorem inl_advance_value_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\
  inst_wf i /\ inst_shape_ok i /\ ~is_terminator i.inst_opcode /\ pre_fmp_opcode i.inst_opcode /\
  ~is_param_opcode i.inst_opcode /\ ~MEM i.inst_opcode [INVOKE;PHI;ALLOCA;DALLOCA;MEMTOP;OFFSET] /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\ taint_ok f.if_fn tn i f.if_state /\
  inl_available f.if_var f.if_state t /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state n owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\ o1_run_state_ok vs /\ ptr_discipline lo C vs /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo (owner::MAP (\u. u.of_owner) U) /\ lo <= dimword (:256) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  inl_effect_request_scope D tn f.if_state (OK sp) /\ step_inst_base i f.if_state = OK sp ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK sp) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  `i.inst_opcode <> MEMTOP` by fs[] >>
  drule_all inl_advance_value_opcode_cases >> rpt (disch_then (DISJ_CASES_THEN2 assume_tac mp_tac))
  >- (drule_all inl_advance_read0_effect >> simp[])
  >- (`MEM i (fn_insts f.if_fn)` by metis_tac[active_inst_mem_fn_insts] >>
      drule_all inl_advance_assign_effect >> simp[])
  >- (qpat_assum `?P. EVERY _ _` strip_assume_tac >> drule_all inl_advance_affine_effect >> simp[])
  >- (qpat_assum `?P. EVERY _ _` strip_assume_tac >> drule_all inl_advance_masked_binary_effect >> simp[])
  >- (qpat_assum `?P. EVERY _ _` strip_assume_tac >> drule_all inl_advance_compare_effect >> simp[])
  >- (`~MEM i.inst_opcode [ADD;SUB;MUL;LT;GT;EQ]` by fs[] >>
      `i.inst_opcode <> NOP ==> !op x. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
        eval_operand (inl_map_operand f.if_var op) t = SOME x` by
        (`clean_value_shape i \/ MEM i.inst_opcode
           [DLOAD;BLOCKHASH;BLOBHASH;BALANCE;EXTCODESIZE;EXTCODEHASH;CALLDATALOAD;NOP;ASSERT;ASSERT_UNREACHABLE]` suffices_by
           (disch_then assume_tac >> rpt strip_tac >>
            drule_all (SIMP_RULE bool_ss [] (Q.INST [`fn` |-> `f.if_fn`, `s` |-> `f.if_state`,
              `G` |-> `f.if_prov`, `H` |-> `f.if_occ`] inl_advance_clean_arguments)) >> simp[]) >> fs[]) >>
      drule_all inl_advance_identity_effect >> simp[])
  >- (`!op x. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
         eval_operand (inl_map_operand f.if_var op) t = SOME x` by
        (rpt strip_tac >>
         drule_all (SIMP_RULE bool_ss [] (Q.INST [`fn` |-> `f.if_fn`, `s` |-> `f.if_state`,
           `G` |-> `f.if_prov`, `H` |-> `f.if_occ`] inl_advance_read1_arguments)) >> simp[]) >>
      drule_all inl_advance_read1_effect >> simp[])
  >- (qpat_x_assum `MEM i.inst_opcode [MLOAD;MSTORE;MCOPY]` mp_tac >> pure_rewrite_tac[MEM] >> strip_tac >>
      TRY (drule_all inl_advance_mload_effect >> simp[] >> NO_TAC) >>
      TRY (drule_all inl_advance_mstore_effect >> simp[] >> NO_TAC) >>
      drule_all inl_advance_mcopy_effect >> simp[])
  >- (drule_all inl_advance_clean_write_effect >> simp[])
  >- (drule_all inl_advance_storage_effect >> simp[])
  >- (drule_all inl_advance_single_read_effect >> simp[])
  >- (drule_all inl_advance_log_effect >> simp[])
  >- (drule_all inl_advance_external_effect >> simp[]) >>
  TRY disch_tac >>
  `clean_value_shape i /\ ~MEM i.inst_opcode [ADD;SUB;MUL;LT;GT;EQ]` by
    (conj_tac >- metis_tac[inl_advance_clean_shape] >> fs[]) >>
  `!op x. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
     op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = NONE /\ op_taint tn op = {} /\
     eval_operand (inl_map_operand f.if_var op) t = SOME x` by
    (`clean_value_shape i \/ MEM i.inst_opcode
        [DLOAD;BLOCKHASH;BLOBHASH;BALANCE;EXTCODESIZE;EXTCODEHASH;CALLDATALOAD;NOP;ASSERT;ASSERT_UNREACHABLE]` suffices_by
       (disch_then assume_tac >> rpt strip_tac >>
        drule_all (SIMP_RULE bool_ss [] (Q.INST [`fn` |-> `f.if_fn`, `s` |-> `f.if_state`,
          `G` |-> `f.if_prov`, `H` |-> `f.if_occ`] inl_advance_clean_arguments)) >> simp[]) >> simp[]) >>
  drule_all inl_advance_clean_value_effect >> simp[]
QED
