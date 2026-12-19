Theory assignElimResolveProps
Ancestors
  assignElimDefs venomInst finite_map

Theorem assign_elim_resolve_label_origin:
  !n op. assign_elim_resolve m n op = Label name ==>
    op = Label name \/ ?v. FLOOKUP m v = SOME (Label name)
Proof
  Induct >> simp[assign_elim_resolve_def] >>
  Cases >> simp[] >>
  Cases_on `FLOOKUP m s` >> simp[] >> metis_tac[]
QED
