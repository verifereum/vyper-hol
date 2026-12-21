Theory codegenSymStaticAt
Ancestors
  codegenSymRel asmSymTable o2UnitShapeDefs asmSymSem
  venomCompilerTypes venomInst venomWf list

Definition sym_unit_static_ok_at_def:
  sym_unit_static_ok_at ShapeO1 unit = sym_unit_static_ok unit /\
  sym_unit_static_ok_at ShapeO2 unit =
    (((?fn inst. MEM fn unit.cu_context.ctx_functions /\
                 MEM inst (fn_insts fn) /\
                 MEM (Label "runtime_begin") inst.inst_operands) ==>
      EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment) /\
     wf_invoke_targets unit.cu_context)
End

Theorem sym_unit_static_ok_at_o1[simp]:
  sym_unit_static_ok_at ShapeO1 = sym_unit_static_ok
Proof
  simp[FUN_EQ_THM, sym_unit_static_ok_at_def]
QED

Theorem asm_static_wf_iff_tbl:
  asm_static_wf p <=> asm_static_wf_tbl p /\ !l. ~MEM (AsmDataLabel l) p
Proof
  simp[asm_static_wf_def, asm_static_wf_tbl_def] >> metis_tac[]
QED
