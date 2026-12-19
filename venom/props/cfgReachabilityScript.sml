Theory cfgReachability
Ancestors
  cfgWf venomWf venomInst list pred_set

Theorem cfg_preserves_all_reachable:
  all_reachable fn /\
  fn_entry_label fn' = fn_entry_label fn /\
  fn_cfg_edge fn' = fn_cfg_edge fn /\
  set (fn_labels fn') SUBSET set (fn_labels fn) ==>
  all_reachable fn'
Proof
  simp[all_reachable_def, fn_reachable_def, fn_labels_def,
       SUBSET_DEF, MEM_MAP] >>
  metis_tac[]
QED
