Theory tupleTargetWriteAccess
Ancestors targetPlaceSim vyperSubscriptOverlap list

Theorem tuple_target_root_write_access:
  MEM (BaseTarget bt) gs /\ target_root bt = TopLevelNameTarget key ==>
  MEM (WriteAcc (StateRef key)) (accesses_stmt (Assign (TupleTarget gs) e))
Proof
  `!bt. target_root bt = TopLevelNameTarget key ==>
         MEM (WriteAcc (StateRef key)) (accesses_target bt)` by
        (gen_tac >> completeInduct_on `base_assignment_target_size bt` >>
     Cases_on `bt` >> simp[target_root_def,accesses_expr_def,MEM_APPEND] >>
     rpt strip_tac >> (TRY (CHANGED_TAC disj1_tac)) >>
     first_x_assum irule >> simp[vyperASTTheory.expr_size_def]) >>
  `!gs. MEM (BaseTarget bt) gs /\ target_root bt = TopLevelNameTarget key ==>
         MEM (WriteAcc (StateRef key)) (accesses_atargets gs)` by
    (Induct >> simp[accesses_atarget_def,MEM_APPEND] >>
     rpt strip_tac >> gvs[accesses_atarget_def]) >>
  simp[accesses_stmt_def,accesses_atarget_def,MEM_APPEND]
QED
