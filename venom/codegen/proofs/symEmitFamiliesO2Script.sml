Theory symEmitFamiliesO2
Ancestors symEmitSim unitShapeDefs o2UnitShapeDefs list

Theorem sym_shaped_prepared_emission_families_o2:
  ~is_pre_codegen_opcode inst.inst_opcode /\
  ~is_terminator inst.inst_opcode /\
  ~is_param_opcode inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
  fn_shape_ok_at ShapeO2 fn /\ MEM inst (fn_insts fn) /\
  step_inst fuel ctx inst vs = OK vs' ==>
  IS_SOME (venom_to_evm_name inst.inst_opcode) \/
  MEM inst.inst_opcode
    [ASSIGN; PHI; NOP; OFFSET; INITIAL_FMP; BUMP; ISTORE;
     ASSERT; ASSERT_UNREACHABLE; LOG]
Proof
  strip_tac >> drule_all sym_prepared_emission_families >>
  gvs[unitShapeDefsTheory.fn_shape_ok_def, EVERY_MEM, MEM] >>
  metis_tac[unitShapeDefsTheory.inst_shape_ok_def, MEM]
QED
