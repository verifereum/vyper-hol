(* The qualified state root of an augmented assignment is a write access. *)
Theory augAssignRootAccess
Ancestors targetPlaceSimCasesBase targetPlaceSim vyperSubscriptOverlap

Theorem augassign_root_write_access:
  target_root t = TopLevelNameTarget key ==>
  MEM (WriteAcc (StateRef key)) (accesses_stmt (AugAssign ty t bop e))
Proof
  simp[accesses_stmt_def] >>
  `!t. target_root t = TopLevelNameTarget key ==>
       MEM (WriteAcc (StateRef key)) (accesses_target t)` suffices_by simp[] >>
  recInduct base_assignment_target_induct >>
  simp[target_root_def, accesses_expr_def]
QED
