Theory o2RemoveUnusedDropCompare
Ancestors
  o2RemoveUnusedDropRelation o1LowerDloadJointCompare o1LowerDloadJointRelation
  o1LowerDloadRelocationKernel o1LowerDloadOccurrence o1LowerDloadAddressArithmetic
  ptrDiscipline venomInst venomExecSemantics words finite_map list pred_set

Theorem ld_core_compare_pointer:
  ld_joint_geometry sites X lo owners /\ ld_dyn_floor_ok fl lo sites X /\
  (!id b c z. FLOOKUP sites id = SOME (b,c,z) ==> FLOOKUP B id = SOME (b,z)) /\
  occurrence_param_ok fl B owners h (SOME (b,z)) /\
  occurrence_param_ok fl B owners k (SOME (b,z)) /\
  h <> NONE /\
  ld_value_agree sites h {} x x' /\ ld_value_agree sites k {} y y' /\
  0 < z /\ b <= w2n x /\ w2n x <= b+z /\ b <= w2n y /\ w2n y <= b+z ==>
  (x = y <=> x' = y') /\ (w2n x < w2n y <=> w2n x' < w2n y') /\
  (w2n y < w2n x <=> w2n y' < w2n x')
Proof
  strip_tac >> namedCases_on `h` ["", "id"] >- gvs[] >>
  `FLOOKUP B id = SOME (b,z)` by
    fs[occurrence_param_ok_def] >>
  `?c. FLOOKUP sites id = SOME (b,c,z) /\ x' = x + n2w c - n2w b` by
    (fs[ld_value_agree_pointer] >> metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ]) >>
  `b+z <= fl` by (fs[ld_dyn_floor_ok_def] >> metis_tac[]) >>
  namedCases_on `k` ["", "jd"]
  >- (fs[occurrence_param_ok_def] >> decide_tac) >>
  `FLOOKUP B jd = SOME (b,z)` by fs[occurrence_param_ok_def] >>
  `?d. FLOOKUP sites jd = SOME (b,d,z) /\ y' = y + n2w d - n2w b` by
    (fs[ld_value_agree_pointer] >> metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ]) >>
  `id = jd /\ c = d` by metis_tac[ld_joint_geometry_positive_source_unique] >>
  `b+z < dimword (:256) /\ c+z < dimword (:256)` by
    metis_tac[ld_joint_geometry_def] >>
  gvs[] >> metis_tac[lower_dload_translate_comparisons]
QED

Theorem ld_core_lt_step:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  inst.inst_opcode = LT /\ inst.inst_operands = [p;q] /\ inst.inst_outputs = [out] /\
  (!op v. MEM op [p;q] /\ op = Var v ==>
      MEM v (fn_ir_vars func) /\ ~retpc_var func v) /\
  op_taint tn p = {} /\ op_taint tn q = {} /\
  eval_operand p s = SOME x /\ eval_operand q s = SOME y /\
  op_prov G p = SOME (b,z) /\ op_prov G q = SOME (b,z) /\ op_prov H p <> NONE /\
  0 < z /\ b <= w2n x /\ w2n x <= b+z /\ b <= w2n y /\ w2n y <= b+z ==>
  ?r. step_inst fuel C inst s = OK (update_var out r s) /\
      step_inst fuel C' inst t = OK (update_var out r t)
Proof
  strip_tac >>
  `?x'. eval_operand p t = SOME x' /\
        ld_value_agree sites (op_prov H p) (op_taint tn p) x x'` by
    (irule (Q.INST [`op` |-> `p`] ld_core_operand_value) >>
     metis_tac[MEM]) >>
  `?y'. eval_operand q t = SOME y' /\
        ld_value_agree sites (op_prov H q) (op_taint tn q) y y'` by
    (irule (Q.INST [`op` |-> `q`] ld_core_operand_value) >>
     metis_tac[MEM]) >>
  fs[ld_joint_core_def] >>
  `occurrence_param_ok fl B owners (op_prov H p) (SOME (b,z)) /\
   occurrence_param_ok fl B owners (op_prov H q) (SOME (b,z))` by
     metis_tac[occurrence_op_erasure] >>
  `ld_value_agree sites (op_prov H p) {} x x' /\
   ld_value_agree sites (op_prov H q) {} y y'` by metis_tac[] >>
  `w2n x < w2n y <=> w2n x' < w2n y'` by
    (drule_all ld_core_compare_pointer >> simp[]) >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_pure2_def] >> metis_tac[]
QED
