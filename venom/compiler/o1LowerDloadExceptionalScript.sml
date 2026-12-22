(* Exceptional branches depend on guards and availability, not payload memory. *)
Theory o1LowerDloadExceptional
Ancestors
  o1SafeUpto
  o1LowerDloadJointRangeCopy o1LowerDloadJointExternal o1LowerDloadJointCleanWrite
  o1LowerDloadJointMemoryWrite pointerConfinedDefs
  o1LowerDloadJointInternalEffects
  o1LowerDloadJointScalar o1LowerDloadJointRelation
  venomExecSemantics venomExecProps venomInst memLocDefs
  ptrDiscipline o1PassContract o1LowerDloadOpaque unitShapeDefs list finite_map o2PtrRow

Theorem ld_joint_copy_abort:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  ptr_state_ok lo G tn fn inst s /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars func) /\ ~retpc_var func v) /\
  (!v. MEM (Var v) inst.inst_operands /\ v IN FDOM G ==> ptr_addr_only v inst) /\
  inst.inst_opcode = RETURNDATACOPY /\
  step_inst fuel C inst s = Abort reason s1 ==>
  ?t1. step_inst fuel C' inst t = Abort reason t1 /\ reason <> Revert_abort
Proof
  strip_tac >>
  qpat_x_assum `step_inst fuel C inst s = _` mp_tac >>
  simp[step_inst_non_invoke] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  simp[AllCaseEqs()] >> strip_tac >>
  gvs[] >>
  `eval_operand op_offset s = eval_operand op_offset t` by
    (drule ld_joint_clean_write_scalar >> disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >>
     disch_then irule >> simp[] >> conj_tac >> first_assum ACCEPT_TAC) >>
  `eval_operand op_size s = eval_operand op_size t` by
    (drule ld_joint_clean_write_scalar >> disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >>
     disch_then irule >> simp[] >> conj_tac >> first_assum ACCEPT_TAC) >>
  `IS_SOME (eval_operand op_destOffset s) <=>
   IS_SOME (eval_operand op_destOffset t)` by
    (drule ld_core_operand_defined >> disch_then irule >> metis_tac[]) >>
  `s.vs_returndata = t.vs_returndata` by
    fs[ld_joint_core_def] >>
  Cases_on `eval_operand op_destOffset t` >> gvs[] >> metis_tac[]
QED

Theorem ld_joint_create_size:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  ptr_state_ok lo G tn fn inst s /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars func) /\ ~retpc_var func v) /\
  (!v. MEM (Var v) inst.inst_operands /\ v IN FDOM G ==>
     FILTER ($= (Var v)) inst.inst_operands = [Var v] /\
     ?ops. mem_read_ops inst = SOME ops /\ ops.iao_ofst = Var v) /\
  ((inst.inst_opcode = CREATE /\ inst.inst_operands = [value;off;sz]) \/
   (inst.inst_opcode = CREATE2 /\ inst.inst_operands = [value;off;sz;salt])) ==>
  eval_operand sz s = eval_operand sz t
Proof
  strip_tac >> drule ld_joint_external_scalar_operand >>
  disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >> disch_then irule >>
  gvs[Excl "FILTER", MEM, mem_read_ops_def] >> rpt strip_tac >>
  qpat_x_assum `!v. _ /\ v IN FDOM G ==> _` (qspec_then `v` mp_tac) >>
  gvs[FILTER, SF boolSimps.COND_elim_ss]
QED

Theorem ld_joint_create_abort:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  ptr_state_ok lo G tn fn inst s /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars func) /\ ~retpc_var func v) /\
  (!v. MEM (Var v) inst.inst_operands /\ v IN FDOM G ==>
     FILTER ($= (Var v)) inst.inst_operands = [Var v] /\
     ?ops. mem_read_ops inst = SOME ops /\ ops.iao_ofst = Var v) /\
  MEM inst.inst_opcode [CREATE;CREATE2] /\
  step_inst fuel C inst s = Abort reason s1 ==>
  ?t1. step_inst fuel C' inst t = Abort reason t1 /\ reason <> Revert_abort
Proof
  strip_tac >>
  `s.vs_outcomes = t.vs_outcomes` by
    fs[ld_joint_core_def, o1LowerDloadSharedTheory.ld_shared_agree_def] >>
  `!op. MEM op inst.inst_operands ==>
      (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))` by
    (rpt strip_tac >> drule ld_core_operand_defined >> disch_then irule >>
     metis_tac[]) >>
  `s.vs_call_ctx = t.vs_call_ctx` by
    fs[ld_joint_core_def, ld_joint_local_fields_def] >>
  `IS_SOME (eval_operands inst.inst_operands s) <=>
   IS_SOME (eval_operands inst.inst_operands t)` by
    (simp[ld_eval_operands_defined, EVERY_MEM] >> metis_tac[]) >>
  Cases_on `s.vs_call_ctx.cc_static /\ IS_SOME (eval_operands inst.inst_operands s)`
  >- (qpat_x_assum `step_inst fuel C inst s = _` mp_tac >>
      gvs[MEM] >> simp[step_inst_non_invoke] >>
      asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
      gvs[] >> metis_tac[]) >>
  qpat_x_assum `step_inst fuel C inst s = _` mp_tac >>
  gvs[MEM] >> (
  simp[step_inst_non_invoke] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  simp[AllCaseEqs(), exec_create_abort_iff] >> strip_tac >>
  gvs[] >>
  `eval_operand sz_op s = eval_operand sz_op t` by
    (drule ld_joint_create_size >> disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >> disch_then irule >> simp[] >> metis_tac[]) >>
  `IS_SOME (eval_operand val_op t)` by
    (first_x_assum (qspec_then `val_op` mp_tac) >> simp[]) >>
  `IS_SOME (eval_operand off_op t)` by
    (first_x_assum (qspec_then `off_op` mp_tac) >> simp[]) >>
  Cases_on `eval_operand val_op t` >> gvs[] >>
  Cases_on `eval_operand off_op t` >> gvs[] >>
  first_x_assum (qspec_then `salt_op` mp_tac) >>
  simp[optionTheory.IS_SOME_EXISTS])
QED

Theorem ld_joint_ordinary_abort:
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\ ptr_discipline_upto F lo ncut C vs /\ gas_cut ncut vs s /\
  opaque_use_ok fn /\ active_inst fn inst s /\
  MEM inst.inst_opcode [RETURNDATACOPY;CREATE;CREATE2] /\
  step_inst fuel C inst s = Abort reason s1 ==>
  ?t1. step_inst fuel C' inst t = Abort reason t1
Proof
  strip_tac >> Cases_on `inst.inst_opcode = RETURNDATACOPY`
  >- (drule ld_joint_address_operand_premises >>
      disch_then (drule_at (Pat `ptr_discipline_upto _ _ _ _ _`)) >>
      (impl_tac >- gvs[retpc_use_ok_def, decodeAbortDefsTheory.pure_decode_opcode_def,
                       decodeAbortDefsTheory.operand_only_opcode_def, is_pointer_preserving_op_def]) >>
      strip_tac >> drule_all ld_joint_copy_abort >>
      disch_then (qspec_then `C'` strip_assume_tac) >> metis_tac[]) >>
  `MEM inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by fs[MEM] >>
  drule_all_then strip_assume_tac ld_joint_external_operand_premises >>
  drule ld_joint_create_abort >> disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >>
  disch_then (qspecl_then [`s1`,`reason`,`fuel`,`C'`,`C`] mp_tac) >>
  impl_tac >- (gvs[MEM, mem_write_ops_def] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem ld_core_static_abort:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  (inst.inst_opcode = CALL ==> ptr_state_ok lo G tn fn inst s) /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars func) /\
        (inst.inst_opcode = CALL ==> ~retpc_var func v)) /\
  (inst.inst_opcode = CALL ==>
   !v. MEM (Var v) inst.inst_operands /\ v IN FDOM G ==>
    (FILTER ($= (Var v)) inst.inst_operands = [Var v] /\
     ?ops. (mem_write_ops inst = SOME ops \/ mem_read_ops inst = SOME ops) /\
           ops.iao_ofst = Var v) \/
    (?w r. mem_write_ops inst = SOME w /\ mem_read_ops inst = SOME r /\
           w.iao_ofst = Var v /\ r.iao_ofst = Var v /\
           LENGTH (FILTER ($= (Var v)) inst.inst_operands) = 2)) /\
  MEM inst.inst_opcode [SSTORE; TSTORE; LOG; SELFDESTRUCT; CALL; STATICCALL; DELEGATECALL] /\
  step_inst fuel C inst s = Abort reason s1 ==>
  ?t1. step_inst fuel C' inst t = Abort reason t1 /\ reason <> Revert_abort
Proof
  strip_tac >>
  `!op. MEM op inst.inst_operands ==>
      (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))` by
    (rpt strip_tac >> drule ld_core_operand_defined >> disch_then irule >>
     metis_tac[]) >>
  `s.vs_call_ctx = t.vs_call_ctx` by
    fs[ld_joint_core_def, ld_joint_local_fields_def] >>
  `IS_SOME (eval_operands inst.inst_operands s) <=>
   IS_SOME (eval_operands inst.inst_operands t)` by
    (simp[ld_eval_operands_defined, EVERY_MEM] >> metis_tac[]) >>
  Cases_on `inst.inst_opcode = CALL`
  >- suspend "call" >>
  Cases_on `MEM inst.inst_opcode [STATICCALL; DELEGATECALL]`
  >- suspend "exhausted_call" >>
  qpat_x_assum `step_inst fuel C inst s = _` mp_tac >>
  gvs[MEM] >> simp[step_inst_non_invoke] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  simp[AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  gvs[exec_write2_def, AllCaseEqs()] >> metis_tac[]
QED

Resume ld_core_static_abort[call]:
  `s.vs_outcomes = t.vs_outcomes` by
    fs[ld_joint_core_def, o1LowerDloadSharedTheory.ld_shared_agree_def] >>
  qpat_x_assum `step_inst fuel C inst s = _` mp_tac >>
  simp[step_inst_non_invoke] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  simp[exec_ext_call_def, AllCaseEqs(), Excl "FILTER"] >> rpt strip_tac >> gvs[Excl "FILTER"] >>
  `eval_operand val_op s = eval_operand val_op t` by
    (drule ld_joint_external_scalar_operand >>
     disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >> disch_then irule >>
     gvs[Excl "FILTER", MEM, mem_read_ops_def, mem_write_ops_def] >>
     rpt strip_tac >>
     qpat_x_assum `!v. _ /\ v IN FDOM G ==> _` (qspec_then `v` mp_tac) >>
     gvs[Excl "FILTER"] >> rpt strip_tac >> gvs[Excl "FILTER"] >>
     FIRST [qpat_x_assum `FILTER _ _ = [_]` (mp_tac o AP_TERM ``LENGTH:operand list -> num``),
            qpat_x_assum `LENGTH (FILTER _ _) = 2` mp_tac] >>
     simp[FILTER, ISPEC ``LENGTH:operand list -> num`` COND_RAND] >> rpt (COND_CASES_TAC >> simp[])) >>
  qpat_x_assum `!v. _ /\ v IN FDOM G ==> _` kall_tac >>
  qpat_x_assum `!v. _ ==> MEM v (fn_ir_vars _) /\ _` kall_tac >>
  qpat_x_assum `ptr_state_ok _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `ld_joint_core _ _ _ _ _ _ _ _ _ _ _ _` kall_tac >>
  gvs[] >>
  fs[optionTheory.IS_SOME_EXISTS] >> metis_tac[]
QED
Resume ld_core_static_abort[exhausted_call]:
  `s.vs_outcomes = t.vs_outcomes` by
    fs[ld_joint_core_def, o1LowerDloadSharedTheory.ld_shared_agree_def] >>
  qpat_x_assum `step_inst fuel C inst s = _` mp_tac >>
  gvs[MEM] >> simp[step_inst_non_invoke] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  simp[exec_ext_call_abort_iff, exec_delegatecall_abort_iff, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  fs[optionTheory.IS_SOME_EXISTS] >> metis_tac[]
QED
Finalise ld_core_static_abort

Theorem ld_joint_static_abort:
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\ ptr_discipline_upto F lo ncut C vs /\ gas_cut ncut vs s /\
  opaque_use_ok fn /\ active_inst fn inst s /\
  MEM inst.inst_opcode [SSTORE; TSTORE; LOG; SELFDESTRUCT; CALL; STATICCALL; DELEGATECALL] /\
  step_inst fuel C inst s = Abort reason s1 ==>
  ?t1. step_inst fuel C' inst t = Abort reason t1
Proof
  strip_tac >>
  drule ld_joint_boundary_core >> strip_tac >>
  `(inst.inst_opcode = CALL ==> ptr_state_ok lo G tn fn inst s) /\
    (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars fn) /\
          (inst.inst_opcode = CALL ==> ~retpc_var fn v)) /\
    (inst.inst_opcode = CALL ==>
      !v. MEM (Var v) inst.inst_operands /\ v IN FDOM G ==>
        FILTER ($= (Var v)) inst.inst_operands = [Var v] /\
        ?ops. (mem_write_ops inst = SOME ops \/ mem_read_ops inst = SOME ops) /\
              ops.iao_ofst = Var v)` by
    (Cases_on `inst.inst_opcode = CALL`
     >- (`MEM inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by simp[] >>
         drule_all_then strip_assume_tac ld_joint_external_operand_premises >> simp[]) >>
     simp[] >> metis_tac[ld_active_operand_ir_var]) >>
  drule ld_core_static_abort >>
  disch_then (qspecl_then [`s1`,`reason`,`inst`,`fuel`,`fn`,`C'`,`C`] mp_tac) >>
  metis_tac[]
QED
