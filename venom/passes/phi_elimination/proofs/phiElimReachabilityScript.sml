Theory phiElimReachability
Ancestors
  phiTransform phiSsa cfgWf list

Theorem phi_elim_preserves_all_reachable:
  wf_function fn /\ all_reachable fn ==>
  all_reachable (phiTransform$transform_function fn)
Proof
  strip_tac >>
  simp[all_reachable_def, phi_transform_reachable] >>
  simp[transform_function_def, MEM_MAP, PULL_EXISTS, phi_guarded_block_label] >>
  fs[all_reachable_def]
QED
