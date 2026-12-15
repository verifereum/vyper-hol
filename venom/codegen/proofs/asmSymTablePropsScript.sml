Theory asmSymTableProps
Ancestors
  asmSymTable codegenSymO2Mode asmSymOwnCode asmSymOwnStep asmSymSem asmSpliceOwn o2UnitShapeDefs
  asmIR asmWf asmSem codegenSymRel list

Theorem sym_step_own_tbl_lift:
  (!m. sym_step_own p env own inst ss <> SymBad m) ==>
  sym_step_own_tbl p env own inst ss = sym_step_own p env own inst ss
Proof
  rw[sym_step_own_tbl_def] >>
  fs[sym_step_own_def, sym_step_op_own_def, sym_step_op_def] >>
  Cases_on `ss.sym_stack` >> simp[sym_jump_tbl_def, sym_jump_def] >>
  rename1 `ss.sym_stack = top :: rest` >>
  Cases_on `top` >> gvs[sym_jump_tbl_def, sym_jump_def, sym_jump_dest_def]
QED

Theorem sym_steps_own_tbl_lift:
  (!m. sym_steps_own p env own n ss <> SymBad m) ==>
  sym_steps_own_tbl p env own n ss = sym_steps_own p env own n ss
Proof
  qid_spec_tac `ss` >> Induct_on `n`
  >- simp[sym_steps_own_tbl_def, sym_steps_own_def] >>
  gen_tac >> Cases_on `ss.sym_base.as_pc >= LENGTH p` >>
  simp[sym_steps_own_def, sym_steps_own_tbl_def] >>
  Cases_on `sym_step_own p env own (EL ss.sym_base.as_pc p) ss` >>
  simp[] >> rpt strip_tac >>
  `sym_step_own_tbl p env own (EL ss.sym_base.as_pc p) ss =
   sym_step_own p env own (EL ss.sym_base.as_pc p) ss` by
    (irule sym_step_own_tbl_lift >> simp[]) >> fs[]
QED

Theorem sym_steps_mode_at_o2_lift:
  (!m. sym_steps_mode T p env own n ss <> SymBad m) ==>
  sym_steps_mode_at ShapeO2 T p env own n ss = sym_steps_mode T p env own n ss
Proof
  simp[sym_steps_mode_at_def, sym_steps_mode_def, sym_steps_own_tbl_lift]
QED

Theorem asm_static_wf_tbl_of_wf:
  asm_static_wf p ==> asm_static_wf_tbl p
Proof
  simp[asm_static_wf_tbl_def, asm_static_wf_def] >> metis_tac[]
QED
