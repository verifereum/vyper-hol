Theory o2RemoveUnusedDropMemory
Ancestors
  o2RemoveUnusedDropRelation o1LowerDloadJointRelation
  o1LowerDloadJointMemoryWrite o1LowerDloadMemoryConsumer o1LowerDloadAddressArithmetic
  o1LowerDloadRelocationKernel o1LowerDloadOccurrence ptrDiscipline
  venomState venomInst venomExecSemantics words finite_map list pred_set

Theorem ld_core_mstore_relocated_step:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [p;vop] /\
  (!op v. MEM op [p;vop] /\ op = Var v ==>
      MEM v (fn_ir_vars func) /\ ~retpc_var func v) /\
  eval_operand p s = SOME x /\ eval_operand vop s = SOME v /\
  op_prov H p <> NONE /\ op_prov G p = SOME (b,z) /\ op_prov G vop = NONE /\
  b <= w2n x /\ w2n x+32 <= b+z ==>
  ?s1 t1. step_inst fuel C inst s = OK s1 /\ step_inst fuel C' inst t = OK t1 /\
    ld_memory_agree sites lo (mem_taint tn inst s s1) s1.vs_memory t1.vs_memory /\
    ld_dyn_agree fl (mem_taint tn inst s s1) s1.vs_memory t1.vs_memory
Proof
  strip_tac >>
  `?y. eval_operand p t = SOME y /\
       ld_value_agree sites (op_prov H p) (op_taint tn p) x y` by
    (irule (Q.INST [`op` |-> `p`] ld_core_operand_value) >>
     metis_tac[MEM]) >>
  `?w. eval_operand vop t = SOME w /\
       ld_value_agree sites (op_prov H vop) (op_taint tn vop) v w` by
    (irule (Q.INST [`op` |-> `vop`] ld_core_operand_value) >>
     metis_tac[MEM]) >>
  fs[ld_joint_core_def] >>
  `op_prov H vop = NONE` by
    (drule occurrence_op_erasure >>
     disch_then (qspec_then `vop` mp_tac) >>
     simp[occurrence_param_ok_def]) >>
  `?id c. FLOOKUP sites id = SOME (b,c,z) /\ y = x + n2w c - n2w b` by
    (drule occurrence_op_erasure >>
     disch_then (qspec_then `p` mp_tac) >>
     Cases_on `op_prov H p` >> fs[occurrence_param_ok_def, ld_value_agree_pointer] >>
     metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ]) >>
  `b+z < dimword (:256) /\ c+z < dimword (:256)` by
    metis_tac[ld_joint_geometry_def] >>
  `w2n y = c+(w2n x-b)` by
    (qpat_assum `y = _` SUBST1_TAC >> irule lower_dload_translate_endpoint >> simp[] >>
     qexists_tac `z` >> simp[] >> decide_tac) >>
  qpat_x_assum `y = _` kall_tac >>
  qexistsl_tac [`mstore (w2n x) v s`, `mstore (w2n y) w t`] >>
  conj_tac >- simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_write2_def] >>
  conj_tac >- simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_write2_def] >>
  `mem_taint tn inst s (mstore (w2n x) v s) =
      (tn.t_mem DIFF {i | w2n x <= i /\ i < w2n x+32}) UNION
      {w2n x+k | k IN op_taint tn vop}` by
    (irule ld_mem_taint_mstore >> simp[] >> metis_tac[w2n_lt]) >>
  asm_rewrite_tac[] >> conj_tac
  >- (irule ld_memory_agree_mstore_geometry >>
      rpt conj_tac
      >- (disj2_tac >>
          qexistsl_tac [`id`, `b`, `c`, `z`, `w2n x-b`] >> simp[] >> decide_tac)
      >- fs[ld_value_agree_scalar]
      >- (qexistsl_tac [`FEMPTY`, `owners`] >> fs[ld_joint_geometry_def] >> metis_tac[])
      >> first_assum ACCEPT_TAC) >>
  `b+z <= fl /\ c+z <= fl` by (fs[ld_dyn_floor_ok_def] >> metis_tac[]) >>
  irule ld_dyn_agree_mstore_below >> simp[] >> decide_tac
QED
