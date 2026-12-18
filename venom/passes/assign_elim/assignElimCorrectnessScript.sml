Theory assignElimCorrectness
Ancestors
  assignElimDefs assignElimMap assignElimStructure passSharedDefs venomInst
  venomFnInstsProofs finite_map list

Triviality assign_elim_resolve_label_origin:
  !n op. assign_elim_resolve m n op = Label name ==>
    op = Label name \/ ?v. FLOOKUP m v = SOME (Label name)
Proof
  Induct >> simp[assign_elim_resolve_def] >>
  Cases >> simp[] >>
  Cases_on `FLOOKUP m s` >> simp[] >> metis_tac[]
QED

Triviality assign_elim_copies_label_origin:
  FLOOKUP (assign_elim_copies fn) v = SOME (Label name) ==>
  ?i. MEM i (fn_insts fn) /\ MEM (Label name) i.inst_operands
Proof
  simp[assign_elim_copies_def, FLOOKUP_o_f] >>
  Cases_on `FLOOKUP (assign_elim_copy fn) v` >> simp[] >>
  strip_tac >> drule assign_elim_resolve_label_origin >> strip_tac >> gvs[] >>
  qpat_x_assum `FLOOKUP _ _ = SOME (Label name)`
    (strip_assume_tac o MATCH_MP assign_elim_copy_lookup) >>
  qexists_tac `i` >> simp[] >> metis_tac[MEM_fn_insts]
QED

Theorem assign_elim_function_label_origin:
  MEM out (fn_insts (assign_elim_function fn)) /\
  MEM (Label name) out.inst_operands ==>
  ?inst. MEM inst (fn_insts fn) /\ MEM (Label name) inst.inst_operands
Proof
  strip_tac >> drule assign_elim_output_inst >> strip_tac >>
  Cases_on `i.inst_opcode = PHI` >> gvs[subst_operands_map_def, MEM_MAP]
  >- metis_tac[] >>
  rename1 `MEM op i.inst_operands` >>
  Cases_on `op` >> gvs[subst_op_map_def, AllCaseEqs()] >>
  metis_tac[assign_elim_copies_label_origin]
QED
