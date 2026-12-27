Theory dfgUpdateProps
Ancestors
  dfgDefs list finite_map

Theorem dfg_get_uses_add_use:
  dfg_get_uses (dfg_add_use g u i) v =
    if u = v /\ ~MEM i (dfg_get_uses g v) then i::dfg_get_uses g v
    else dfg_get_uses g v
Proof
  simp[dfg_add_use_def] >>
  Cases_on `MEM i (dfg_get_uses g u)` >> Cases_on `u = v` >>
  gvs[] >> simp[dfg_get_uses_def, FLOOKUP_UPDATE]
QED

Theorem dfg_add_use_mem:
  MEM i (dfg_get_uses (dfg_add_use dfg u j) v) <=>
  MEM i (dfg_get_uses dfg v) \/ (v = u /\ i = j)
Proof
  Cases_on `u = v` >> simp[dfg_get_uses_add_use] >>
  Cases_on `MEM j (dfg_get_uses dfg v)` >> simp[] >> metis_tac[]
QED
