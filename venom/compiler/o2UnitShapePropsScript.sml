Theory o2UnitShapeProps
Ancestors
  o2UnitShapeDefs unitShapeDefs venomInst stackPlanTypes list

Theorem inst_shape_ok_at_regular_opcode:
  ~MEM inst.inst_opcode [DJMP; OFFSET; CODECOPY; ADD] ==>
  (inst_shape_ok_at shape inst <=> inst_shape_ok inst)
Proof
  Cases_on `shape` >> simp[] >>
  Cases_on `inst.inst_opcode` >>
  simp[inst_shape_ok_at_def, inst_shape_ok_def, o2_label_positions_ok_def]
QED

Theorem inst_shape_ok_at_invoke_args:
  inst_shape_ok_at shape inst /\ inst.inst_opcode = INVOKE /\
  inst.inst_operands = Label name :: args ==>
  EVERY (\op. ~is_label_operand op) args
Proof
  strip_tac >> gvs[inst_shape_ok_at_regular_opcode] >>
  fs[inst_shape_ok_def, label_positions_ok_def]
QED

Theorem fn_shape_ok_at_components:
  fn_shape_ok_at shape fn <=>
    fn_entry_label fn = SOME fn.fn_name /\ opaque_use_ok fn /\
    retpc_shape_ok fn /\ EVERY (\bb. ~reserved_label bb.bb_label) fn.fn_blocks /\
    EVERY (inst_shape_ok_at shape) (fn_insts fn)
Proof
  Cases_on `shape` >> simp[fn_shape_ok_at_def, fn_shape_ok_def]
QED

Theorem inst_shape_ok_at_from_o1:
  inst_shape_ok inst ==> inst_shape_ok_at shape inst
Proof
  Cases_on `shape` >> simp[inst_shape_ok_at_o2_from_o1]
QED

Theorem fn_shape_ok_at_dalloca_label_free:
  fn_shape_ok_at shape fn ==>
  !i l. MEM i (fn_insts fn) /\ i.inst_opcode = DALLOCA ==>
    ~MEM (Label l) i.inst_operands
Proof
  rpt strip_tac >>
  `inst_shape_ok_at shape i` by
    (Cases_on `shape` >> fs[fn_shape_ok_at_def, fn_shape_ok_def, EVERY_MEM]) >>
  `inst_shape_ok_at ShapeO2 i` by
    (Cases_on `shape` >> metis_tac[inst_shape_ok_at_o2_from_o1]) >>
  qpat_x_assum `inst_shape_ok_at ShapeO2 i` mp_tac >>
  simp[inst_shape_ok_at_def, is_read0_opcode_def] >>
  simp[Once o2_label_positions_ok_def] >>
  simp[Once label_positions_ok_def] >>
  rpt (CASE_TAC >> gvs[]) >>
  simp[EXISTS_MEM, combinTheory.o_DEF] >>
  qexists_tac `Label l` >> simp[stackPlanTypesTheory.is_label_operand_def]
QED
