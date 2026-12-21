Theory functionInlinerSiteFitScalarEffects
Ancestors
  functionInlinerSiteFitDynamic functionInlinerSiteFitOrdinarySupport contextActiveInstProps
  functionInlinerSiteRun functionInlinerSiteStep
  frameRelocationScalarSteps frameRelocationCleanValueSteps
  o1LowerDloadOccurrence ptrDiscipline pointerConfinedDefs memLocDefs
  unitShapeDefs venomInst venomWf venomState contextCodegenRel allocaFrontierBound
  finite_map list
  functionInlinerSiteReplayAdvanceEffects

(* After dispatching affine operations, comparisons, NOP and ASSIGN,
   the remaining scalar operations neither preserve pointers nor take
   memory addresses. This does not imply that their operands are untainted. *)
Theorem inl_fit_scalar_operand_syntax:
  (scalar_binary_opcode i.inst_opcode \/
   MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE; ISZERO; NOT;
                      ADDMOD; MULMOD; SHL; SHR; SAR] \/
   MEM i.inst_opcode [DLOAD; BLOCKHASH; BLOBHASH; BALANCE;
                      EXTCODESIZE; EXTCODEHASH; CALLDATALOAD]) /\
  ~MEM i.inst_opcode [ASSIGN; NOP; ADD; SUB; EQ; LT; GT] ==>
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> LT /\ i.inst_opcode <> GT /\
  i.inst_opcode <> EQ /\ i.inst_opcode <> ASSIGN /\ i.inst_opcode <> PHI /\
  i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP /\ i.inst_opcode <> DRET /\
  ~is_pointer_preserving_op i.inst_opcode /\
  mem_read_ops i = NONE /\ mem_write_ops i = NONE /\
  ~MEM i.inst_opcode [MSTORE;SSTORE;TSTORE;ISTORE]
Proof
  simp[scalar_binary_opcode_def, MEM] >> strip_tac >>
  simp[is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def]
QED

Theorem inl_fit_scalar_clean_shape:
  inst_wf i /\
  (scalar_binary_opcode i.inst_opcode \/ MEM i.inst_opcode [ISZERO;NOT;ADDMOD;MULMOD]) ==>
  clean_value_shape i
Proof
  simp[clean_value_shape_def, scalar_binary_opcode_def, MEM] >> strip_tac >>
  fs[inst_wf_def]
QED

Theorem inl_fit_scalar_plain_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ inst_shape_ok i /\
  (scalar_binary_opcode i.inst_opcode \/
   MEM i.inst_opcode [ASSERT;ASSERT_UNREACHABLE;ISZERO;NOT;ADDMOD;MULMOD;SHL;SHR;SAR] \/
   MEM i.inst_opcode [DLOAD;BLOCKHASH;BLOBHASH;BALANCE;EXTCODESIZE;EXTCODEHASH;CALLDATALOAD]) /\
  (!op. MEM op i.inst_operands ==> op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = NONE) /\
  (~MEM i.inst_opcode [SHL;SHR;SAR;MUL] ==>
   !op. MEM op i.inst_operands ==>
     op_taint tn op = {} /\ (!v. op = Var v ==> ~retpc_var f.if_fn v)) /\
  taint_ok f.if_fn tn i f.if_state /\ active_inst f.if_fn i f.if_state /\
  opaque_use_ok f.if_fn /\ step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (step_inst_base j t)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then assume_tac active_inst_mem_fn_insts >>
  Cases_on `MEM i.inst_opcode [SHL;SHR;SAR;MUL]`
  >- (irule inl_fit_masked_binary_effect >> simp[] >> metis_tac[]) >>
  Cases_on `MEM i.inst_opcode [NOP;ASSERT;ASSERT_UNREACHABLE]`
  >- (irule inl_fit_identity_effect >> simp[] >> metis_tac[]) >>
  Cases_on `MEM i.inst_opcode [DLOAD;BLOCKHASH;BLOBHASH;BALANCE;EXTCODESIZE;EXTCODEHASH;CALLDATALOAD]`
  >- (irule inl_fit_read1_effect >> simp[] >> metis_tac[]) >>
  `clean_value_shape i` by (irule inl_fit_scalar_clean_shape >> fs[MEM] >> metis_tac[]) >>
  irule inl_fit_clean_value_effect >> simp[] >> metis_tac[]
QED

Theorem inl_fit_scalar_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ inst_shape_ok i /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\ inl_available f.if_var f.if_state t /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state
    n f.if_owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_annotation_ok (dyn_floor C vs) n f.if_owner U B HP f.if_occ stk PG f.if_prov f.if_state /\
  ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo (f.if_owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  i.inst_opcode <> MEMTOP /\
  (is_read0_opcode i.inst_opcode \/ scalar_binary_opcode i.inst_opcode \/
   MEM i.inst_opcode [ASSIGN; NOP; ASSERT; ASSERT_UNREACHABLE; ISZERO; NOT;
                      ADDMOD; MULMOD; SHL; SHR; SAR] \/
   MEM i.inst_opcode [DLOAD; BLOCKHASH; BLOBHASH; BALANCE;
                      EXTCODESIZE; EXTCODEHASH; CALLDATALOAD]) /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (OK post) (step_inst_base j t)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_assum `?P. EVERY (fn_ptr_ok P) C.ctx_functions` (qx_choose_then `P` assume_tac) >>
  Cases_on `is_read0_opcode i.inst_opcode`
  >- (irule inl_advance_read0_effect >> simp[]) >>
  `MEM i (fn_insts f.if_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (irule inl_advance_assign_effect >> simp[]) >>
  Cases_on `i.inst_opcode = NOP`
  >- (irule inl_fit_identity_effect >> simp[]) >>
  `frame_reachable F vs C stk PG f.if_prov tn f.if_fn i f.if_state` by
    metis_tac[occ_frame_reachable_projection] >>
  `occurrence_env_ok (dyn_floor C vs) B (f.if_owner::MAP (\u. u.of_owner) U)
     f.if_occ f.if_prov` by fs[occurrence_annotation_ok_def] >>
  Cases_on `MEM i.inst_opcode [ADD;SUB]`
  >- (irule inl_fit_affine_effect >> simp[] >>
      qexistsl_tac [`B`,`C`,`P`,`f.if_owner::MAP (\u. u.of_owner) U`,`stk`,`vs`] >>
      simp[]) >>
  Cases_on `MEM i.inst_opcode [EQ;LT;GT]`
  >- (irule inl_fit_compare_effect >> simp[] >>
      conj_tac >- (qexists_tac `f.if_fn with fn_blocks := []` >> simp[]) >>
      qexistsl_tac [`B`,`C`,`P`,`f.if_owner::MAP (\u. u.of_owner) U`,`stk`,`vs`] >>
      simp[]) >>
  `~MEM i.inst_opcode [ASSIGN; NOP; ADD; SUB; EQ; LT; GT]` by fs[MEM] >>
  `i.inst_opcode <> SETFMP` by
    (Cases_on `i.inst_opcode = SETFMP` >> fs[MEM, scalar_binary_opcode_def, is_read0_opcode_def]) >>
  qspec_then `i` mp_tac (GEN_ALL inl_fit_scalar_operand_syntax) >>
  (impl_tac >- fs[]) >> strip_tac >>
  `!op. MEM op i.inst_operands ==> op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = NONE` by
    (gen_tac >> disch_tac >>
     drule inl_annotated_scalar_operand_provenance >> disch_then (qspec_then `op` mp_tac) >>
     (impl_tac >- (simp[] >> qexists_tac `P` >> simp[])) >> simp[]) >>
  `~MEM i.inst_opcode [SHL;SHR;SAR;MUL] ==>
   !op. MEM op i.inst_operands ==>
     op_taint tn op = {} /\ (!v. op = Var v ==> ~retpc_var f.if_fn v)` by
    (disch_tac >> gen_tac >> disch_tac >>
     `~MEM i.inst_opcode [MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by
       (qpat_assum `~MEM i.inst_opcode [SHL;SHR;SAR;MUL]` mp_tac >>
        qpat_assum `~MEM i.inst_opcode [MSTORE;SSTORE;TSTORE;ISTORE]` mp_tac >>
        simp_tac (srw_ss()) [MEM] >> metis_tac[]) >>
     drule inl_fit_ordinary_scalar_operand >>
     disch_then (qspec_then `op` mp_tac) >>
     (impl_tac >- (simp[] >> qexists_tac `P` >> simp[])) >> simp[]) >>
  mp_tac (SPEC_ALL inl_fit_scalar_plain_effect) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      fs[MEM] >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED
