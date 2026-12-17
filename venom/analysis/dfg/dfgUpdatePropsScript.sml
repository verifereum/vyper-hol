Theory dfgUpdateProps
Ancestors
  dfgDefs list finite_map

Theorem dfg_add_use_mem:
  MEM i (dfg_get_uses (dfg_add_use dfg u j) v) <=>
  MEM i (dfg_get_uses dfg v) \/ (v = u /\ i = j)
Proof
  simp[dfg_add_use_def] >> IF_CASES_TAC >- metis_tac[] >>
  Cases_on `v = u` >> gvs[dfg_get_uses_def, FLOOKUP_UPDATE, DISJ_COMM]
QED
