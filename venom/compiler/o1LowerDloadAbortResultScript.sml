(* Terminal abort observations do not compare payload states. *)
Theory o1LowerDloadAbortResult
Ancestors
  o1SafeUpto
  o1LowerDloadForwardAbort o1LowerDloadJointScalar o1LowerDloadJointRelation
  ptrDiscipline o1PassContract venomExecSemantics venomState venomInst
  list option gasEvents

Theorem ld_joint_forward_abort_result:
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\ o1_ctx_shape C /\
  ptr_discipline_upto lo ncut C vs /\ gas_cut ncut vs s /\ opaque_use_ok fn /\ active_inst fn inst s /\
  inst.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  exec_block fuel C bb s = Abort reason s1 ==>
  ?fn' bb' t1. lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    exec_block fuel C' bb' t = Abort reason t1 /\
    gas_events_block fuel C fn.fn_name bb s = [] /\
    gas_events_block fuel C' fn'.fn_name bb' t = [] /\
    dead_result_rel D (Abort reason s1) (Abort reason t1)
Proof
  strip_tac >> drule_all ld_joint_forward_abort >>
  simp[dead_result_rel_def]
QED

(* Relocation may change revert bytes, but a clean scalar length of zero
   stays zero. This is the observation needed by the NONE-dispatch path. *)
Theorem ld_joint_revert_empty:
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\ ptr_discipline lo C vs /\
  opaque_use_ok fn /\ active_inst fn inst s /\
  inst.inst_opcode = REVERT /\
  step_inst fuel C inst s = Abort reason s1 /\ s1.vs_returndata = [] ==>
  ?t1. step_inst fuel C' inst t = Abort reason t1 /\ t1.vs_returndata = []
Proof
  strip_tac >>
  `frame_reachable vs C stk PG G tn fn inst s` by
    metis_tac[ld_joint_source,
      o1LowerDloadOccurrenceTheory.occ_frame_reachable_projection] >>
  `taint_ok fn tn inst s` by metis_tac[ptr_discipline_def] >>
  qpat_x_assum `step_inst fuel C inst s = _` mp_tac >>
  simp[step_inst_non_invoke] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  rename1 `inst.inst_operands = [off_op; sz_op]` >>
  `op_taint tn sz_op = {}` by
    (fs[taint_ok_def] >>
     first_x_assum (qspec_then `sz_op` mp_tac) >> simp[]) >>
  `ptr_discipline_upto lo (SUC (LENGTH vs.vs_gas_readings)) C vs` by
    metis_tac[ptr_discipline_upto_whole] >>
  `gas_cut (SUC (LENGTH vs.vs_gas_readings)) vs s` by
    simp[gas_cut_whole] >>
  `eval_operand sz_op s = eval_operand sz_op t` by
    (drule ld_joint_nonaddress_operand >>
     disch_then (qspecl_then [`sz_op`, `SUC (LENGTH vs.vs_gas_readings)`] mp_tac) >>
     impl_tac
     >- (simp[pointerConfinedDefsTheory.is_pointer_preserving_op_def,
              unitShapeDefsTheory.retpc_use_ok_def,
              memLocDefsTheory.mem_read_ops_def,
              memLocDefsTheory.mem_write_ops_def] >>
         Cases_on `off_op = sz_op` >> simp[]) >>
     simp[]) >>
  `IS_SOME (eval_operand off_op t)` by
    metis_tac[ld_joint_operand_defined, ld_active_operand_ir_var,
              MEM, IS_SOME_DEF] >>
  fs[revert_state_def, set_returndata_def] >>
  gvs[] >> Cases_on `eval_operand off_op t` >> gvs[] >>
  simp[step_inst_non_invoke] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  simp[revert_state_def, set_returndata_def]
QED


(* TEMPORARILY CHEATED - new statement for exact revert bytes; proof to do *)
Theorem ld_joint_revert_payload:
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\ ptr_discipline lo C vs /\
  opaque_use_ok fn /\ active_inst fn inst s /\
  inst.inst_opcode = REVERT /\ ~in_revert_forward fn s /\
  step_inst fuel C inst s = Abort reason s1 ==>
  ?t1. step_inst fuel C' inst t = Abort reason t1 /\ t1.vs_returndata = s1.vs_returndata
Proof
  strip_tac >>
  `frame_reachable vs C stk PG G tn fn inst s` by
    metis_tac[ld_joint_source,
      o1LowerDloadOccurrenceTheory.occ_frame_reachable_projection] >>
  `taint_ok fn tn inst s` by metis_tac[ptr_discipline_def] >>
  qpat_x_assum `step_inst fuel C inst s = _` mp_tac >>
  simp[step_inst_non_invoke] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  rename1 `inst.inst_operands = [off_op; sz_op]` >>
  rename1 `eval_operand off_op s = SOME off` >>
  rename1 `eval_operand sz_op s = SOME sz` >>
  `op_taint tn off_op = {} /\ op_taint tn sz_op = {}` by
    ((qpat_assum `taint_ok _ _ _ _` mp_tac >> fs[taint_ok_def] >> (metisTools.METIS_TAC []))) >>
  `ptr_discipline_upto lo (SUC (LENGTH vs.vs_gas_readings)) C vs` by
    metis_tac[ptr_discipline_upto_whole] >>
  `gas_cut (SUC (LENGTH vs.vs_gas_readings)) vs s` by simp[gas_cut_whole] >>
  `eval_operand sz_op s = eval_operand sz_op t` by
    (drule ld_joint_nonaddress_operand >>
     disch_then (qspecl_then [`sz_op`, `SUC (LENGTH vs.vs_gas_readings)`] mp_tac) >>
     impl_tac
     >- (simp[pointerConfinedDefsTheory.is_pointer_preserving_op_def,
              unitShapeDefsTheory.retpc_use_ok_def,
              memLocDefsTheory.mem_read_ops_def,
              memLocDefsTheory.mem_write_ops_def] >>
         Cases_on `off_op = sz_op` >> simp[]) >> simp[]) >>
  `eval_operand sz_op t = SOME sz` by metis_tac[] >>
  qpat_x_assum `eval_operand sz_op s = eval_operand sz_op t` kall_tac >>
  `MEM (w2n off,w2n sz) (source_memory_read_ranges inst s)` by
    simp[contextCodegenRelTheory.source_memory_read_ranges_def,
         contextCodegenRelTheory.memory_range_of_operands_def] >>
  `!k. k < w2n sz ==> w2n off + k NOTIN tn.t_mem` by
    (rpt strip_tac >>
     `w2n off <= w2n off + k /\ w2n off + k < w2n off + w2n sz` by decide_tac >>
     qpat_x_assum `taint_ok _ _ _ _` mp_tac >> fs[taint_ok_def] >>
     disj2_tac >> qexistsl_tac [`w2n off`, `w2n sz`, `w2n off+k`] >>
     simp[arithmeticTheory.ADD_COMM]) >>
  `ld_memory_agree sites lo tn.t_mem s.vs_memory t.vs_memory /\
   ld_dyn_agree (dyn_floor C vs) tn.t_mem s.vs_memory t.vs_memory` by
    fs[ld_joint_boundary_def] >>
  `?y. eval_operand off_op t = SOME y /\
    (w2n sz=0 \/ (w2n off=w2n y /\ (w2n off+w2n sz<=lo \/
       dyn_floor C vs<=w2n off /\ w2n off+w2n sz<=dimword (:256))) \/
     (?id b c z j. FLOOKUP sites id = SOME (b,c,z) /\ j+w2n sz<=z /\
                    w2n off=b+j /\ w2n y=c+j))` suffices_by
    (disch_then (qx_choose_then `y` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
     `read_memory (w2n off) (w2n sz) s = read_memory (w2n y) (w2n sz) t` by
       (irule o1LowerDloadRangeTransportTheory.read_memory_eq_from_bytes >>
        qx_gen_tac `k` >> disch_tac >>
        `w2n off + k NOTIN tn.t_mem` by metis_tac[] >>
        qpat_x_assum `w2n sz = 0 \/ _` strip_assume_tac
        >- fs[]
        >- (gvs[] >> irule o1LowerDloadRelocationKernelTheory.ld_memory_agree_fixed_byte >>
            qexistsl_tac [`lo`, `tn.t_mem`, `sites`] >> simp[] >> decide_tac)
        >- (gvs[] >>
            qpat_x_assum `ld_dyn_agree _ _ _ _` (irule o REWRITE_RULE [ld_dyn_agree_def]) >>
            simp[] >> decide_tac) >>
        rename1 `FLOOKUP sites id = SOME (b,c,z)` >>
        rename1 `w2n off = b + j` >>
        fs[GSYM arithmeticTheory.ADD_ASSOC] >>
        irule o1LowerDloadRelocationKernelTheory.ld_memory_agree_site_byte >>
        qexistsl_tac [`id`, `lo`, `tn.t_mem`, `sites`, `z`] >> simp[] >> decide_tac) >>
     fs[revert_state_def, set_returndata_def, read_memory_def]) >>
  drule o1LowerDloadJointRangeCopyTheory.ld_joint_read_operand_range >>
  disch_then (drule_at (Pat `gas_cut _ _ _`)) >>
  disch_then (qspecl_then
    [`off`, `<|iao_ofst := off_op; iao_size := SOME sz_op; iao_max_size := SOME sz_op|>`,
     `off_op`, `w2n sz`] mp_tac) >>
  simp[memLocDefsTheory.mem_read_ops_def] >> disch_then irule >>
  simp[unitShapeDefsTheory.retpc_use_ok_def]
QED

Theorem ld_joint_revert_result:
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\ active_inst fn inst s /\
  inst.inst_opcode = REVERT /\ step_inst fuel C inst s = Abort reason s1 ==>
  ?t1. step_inst fuel C' inst t = Abort reason t1 /\
    dead_result_rel D (Abort reason s1) (Abort reason t1)
Proof
  strip_tac >>
  `!op. MEM op inst.inst_operands ==>
    (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))` by
    (rpt strip_tac >> irule ld_joint_operand_defined >>
     metis_tac[ld_active_operand_ir_var]) >>
  qpat_x_assum `step_inst fuel C inst s = _` mp_tac >>
  simp[step_inst_non_invoke] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  simp[AllCaseEqs()] >> strip_tac >> gvs[dead_result_rel_def] >>
  `IS_SOME (eval_operand off_op t) /\ IS_SOME (eval_operand sz_op t)` by
    metis_tac[MEM, IS_SOME_DEF] >>
  Cases_on `eval_operand off_op t` >> Cases_on `eval_operand sz_op t` >> gvs[] >>
  metis_tac[]
QED
