Theory makeSsaCurrentPrefixOwner
Ancestors
  makeSsaCurrentPrefixMaps list

Theorem current_prefix_back_owner:
  !xs M owner.
  (!z x. FLOOKUP M z = SOME x ==> owner z x) ==>
  !z x. current_prefix_back owner xs M z x ==> owner z x
Proof
  Induct >> simp[current_prefix_back_def, current_prefix_pull_def] >>
  metis_tac[]
QED

Theorem current_prefix_back_owner_functional:
  current_prefix_functional owner /\
  (!z x. FLOOKUP M z = SOME x ==> owner z x) ==>
  current_prefix_functional (current_prefix_back owner xs M)
Proof
  simp[current_prefix_functional_def] >>
  metis_tac[current_prefix_back_owner]
QED
