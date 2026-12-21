Theory o2WalkMmOperands
Ancestors
  o2WalkCert o2WalkLabelPositions o2PassContract o2UnitShapeDefs unitShapeDefs
  venomInst venomState venomWf stackPlanTypes irSupply list pair

Overload mm_rename_ops[local] =
  ``\old new. MAP (\op. if op = Var old then Var new else op)``

Theorem mm_rename_labels[local]:
  MAP get_label (mm_rename_ops old new ops) = MAP get_label ops
Proof
  Induct_on `ops` >> simp[] >> Cases_on `h` >> simp[get_label_def] >>
  IF_CASES_TAC >> simp[get_label_def]
QED

Theorem mm_rename_literals[local]:
  MAP (\op. ?w. op = Lit w) (mm_rename_ops old new ops) =
  MAP (\op. ?w. op = Lit w) ops
Proof
  Induct_on `ops` >> simp[] >> Cases_on `h` >> simp[] >>
  IF_CASES_TAC >> simp[]
QED

Theorem mm_rename_phi_labels:
  !ops. MAP FST (phi_pairs (mm_rename_ops old new ops)) = MAP FST (phi_pairs ops)
Proof
  ho_match_mp_tac phi_pairs_ind >>
  simp[phi_pairs_def] >> rpt strip_tac >>
  rpt IF_CASES_TAC >> gvs[phi_pairs_def]
QED

Theorem mm_rename_label_member[local]:
  MEM (Label l) (mm_rename_ops old new ops) <=> MEM (Label l) ops
Proof
  Induct_on `ops` >> simp[] >> gen_tac >> IF_CASES_TAC >> simp[]
QED

Theorem mm_rename_data_label[local]:
  fn_data_label_operand (i with inst_operands := mm_rename_ops old new i.inst_operands) l <=>
  fn_data_label_operand i l
Proof
  simp[fn_data_label_operand_def] >> eq_tac >> strip_tac >>
  gvs[MAP_EQ_CONS, AllCaseEqs()] >> rpt IF_CASES_TAC >> gvs[] >>
  metis_tac[]
QED

Theorem mm_rename_shape[local]:
  inst_shape_ok_at ShapeO2 i ==>
  inst_shape_ok_at ShapeO2
    (i with inst_operands := mm_rename_ops old new i.inst_operands)
Proof
  strip_tac >>
  `o2_label_positions_ok (i with inst_operands := mm_rename_ops old new i.inst_operands) <=>
   o2_label_positions_ok i` by metis_tac[o2_label_positions_projection, BETA_RULE mm_rename_labels,
                                       BETA_RULE mm_rename_literals] >>
  `LENGTH (phi_pairs (mm_rename_ops old new i.inst_operands)) =
    LENGTH (phi_pairs i.inst_operands)` by metis_tac[BETA_RULE mm_rename_phi_labels, LENGTH_MAP] >>
  fs[inst_shape_ok_at_def, BETA_RULE mm_rename_phi_labels]
QED

Theorem mm_rename_inst_cert:
  walk_cert_inst ShapeO2 ctx fn s i /\ inst_wf (i with inst_operands := mm_rename_ops old new i.inst_operands) ==>
  walk_cert_inst ShapeO2 ctx fn s (i with inst_operands := mm_rename_ops old new i.inst_operands)
Proof
  simp_tac bool_ss [walk_cert_inst_def, inst_label_refs_ok_at_def] >>
  strip_tac >>
  (`i.inst_opcode = INVOKE ==>
     ?l rest. mm_rename_ops old new i.inst_operands = Label l::rest /\ MEM l (ctx_fn_names ctx)` by
    (disch_tac >> res_tac >>
     qexistsl [`l`, `mm_rename_ops old new rest`] >> simp[])) >>
  (`inst_shape_ok_at ShapeO2 (i with inst_operands := mm_rename_ops old new i.inst_operands)` by
    (match_mp_tac (BETA_RULE mm_rename_shape) >> FIRST_ASSUM ACCEPT_TAC)) >>
  fs[BETA_RULE mm_rename_label_member, BETA_RULE mm_rename_data_label]
QED

Theorem mm_rename_inst_vars:
  MEM v (inst_ir_vars (i with inst_operands := mm_rename_ops old new i.inst_operands)) ==>
  MEM v (inst_ir_vars i) \/ v = new
Proof
  simp[inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var, MEM_MAP] >>
  strip_tac >> simp[] >> rpt IF_CASES_TAC >> gvs[]
QED
