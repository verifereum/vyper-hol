(* RET transports returned values, not the opaque final return token. *)
Theory o1LowerDloadJointReturn
Ancestors
  o1SafeUpto
  o1LowerDloadJointScalar o1LowerDloadOpaque o1LowerDloadGhost
  o1LowerDloadJointRelation o1LowerDloadEnvironment o1LowerDloadJointAssign
  o1LowerDloadOccurrence ptrDiscipline o1PassContract contextCodegenRel
  memLocDefs pointerConfinedDefs venomExecSemantics venomExecProps
  venomInst venomState list rich_list

Theorem ld_joint_ret_front:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  ptr_state_ok lo G tn fn inst s /\ inst.inst_opcode = RET /\
  inst.inst_operands <> [] /\
  (!op. MEM op inst.inst_operands ==> op_prov H op = NONE) /\
  (!v. MEM (Var v) (FRONT inst.inst_operands) ==>
    MEM v (fn_ir_vars func) /\ ~retpc_var func v) ==>
  !op. MEM op (FRONT inst.inst_operands) ==>
    eval_operand op s = eval_operand op t
Proof
  rpt strip_tac >> drule ld_core_operand_clean >> disch_then irule >>
  fs[ptr_state_ok_def] >> metis_tac[MEM_FRONT_NOT_NIL, ret_operand_untainted]
QED

Theorem ld_core_ret_step:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  ptr_state_ok lo G tn fn inst s /\ inst.inst_opcode = RET /\
  (!op. MEM op inst.inst_operands ==> op_prov H op = NONE) /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars func)) /\
  (!v. MEM (Var v) (FRONT inst.inst_operands) ==> ~retpc_var func v) /\
  step_inst fuel C inst s = IntRet ir s1 ==>
  ?jr. step_inst fuel C' inst t = IntRet jr t /\
    jr.iret_values = ir.iret_values /\ ir.iret_adopt_fmp = NONE /\
    jr.iret_adopt_fmp = NONE /\ s1 = s
Proof
  strip_tac >>
  `!op. MEM op inst.inst_operands ==>
      (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))` by
    (rpt strip_tac >> drule ld_core_operand_defined >> disch_then irule >> metis_tac[]) >>
  `step_inst_base inst s = IntRet ir s1` by
    gvs[step_inst_non_invoke] >>
  `inst.inst_operands <> []` by
    (strip_tac >>
     qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
     asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
     simp[eval_operands_def]) >>
  `!op. MEM op (FRONT inst.inst_operands) ==>
       eval_operand op s = eval_operand op t` by
    (drule ld_joint_ret_front >> disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >>
     simp[] >> metis_tac[MEM_FRONT_NOT_NIL]) >>
  drule_all ret_front_transfer >> strip_tac >>
  qexists_tac `jr` >> simp[step_inst_non_invoke]
QED

Theorem ld_joint_ret_step:
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\ ptr_discipline_upto F lo ncut C vs /\ gas_cut ncut vs s /\
  opaque_use_ok fn /\ active_inst fn inst s /\ inst.inst_opcode = RET /\
  step_inst fuel C inst s = IntRet ir s1 ==>
  ?jr. step_inst fuel C' inst t = IntRet jr t /\
    jr.iret_values = ir.iret_values /\ ir.iret_adopt_fmp = NONE /\
    jr.iret_adopt_fmp = NONE /\ s1 = s
Proof
  strip_tac >> drule ld_joint_boundary_core >> strip_tac >>
  `frame_reachable F vs C stk PG G tn fn inst s` by
    metis_tac[ld_joint_source, occ_frame_reachable_projection] >>
  `ptr_state_ok lo G tn fn inst s` by
    (`~MEM inst.inst_opcode [MLOAD;ILOAD;SHA3] /\
      ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT /\
      inst.inst_opcode <> NOP` by
       fs[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def] >>
     drule_all_then strip_assume_tac o1LowerDloadPtrDisciplineTheory.ptr_discipline_upto_nonwindow >>
     simp[ptr_state_ok_def]) >>
  `!op. MEM op inst.inst_operands ==> op_prov H op = NONE` by
    (drule ld_joint_scalar_no_provenance >> disch_then (qspec_then `ncut` mp_tac) >>
     fs[is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def]) >>
  `inst.inst_operands <> []` by
    (strip_tac >> qpat_x_assum `step_inst fuel C inst s = _` mp_tac >>
     simp[step_inst_non_invoke, step_inst_base_opcode_eqs, eval_operands_def]) >>
  `MEM inst (fn_insts fn)` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  drule ld_core_ret_step >> disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `step_inst fuel C inst s = _`)) >>
  disch_then (qspec_then `C'` mp_tac) >>
  simp[] >> metis_tac[ld_active_operand_ir_var, ret_front_non_retpc]
QED
