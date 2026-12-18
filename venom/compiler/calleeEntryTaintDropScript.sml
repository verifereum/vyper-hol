Theory calleeEntryTaintDrop
Ancestors
  ptrDiscipline ptrSafeRun o2DseStepTaintMonoScratch pred_set finite_map

val callee_entry_taint_drop_statement = ``
  !ctx vs lo D.
    (ptr_discipline T lo ctx vs ==> ptr_discipline F lo ctx vs) /\
    (taint_within T D ctx vs ==> taint_within F D ctx vs) /\
    (!fuel func PG G tn bb s.
       ptr_safe_block T D lo fuel ctx func PG G tn bb s ==>
       ptr_safe_block F D lo fuel ctx func PG G tn bb s) /\
    (!fuel func PG G tn s.
       ptr_safe_blocks T D lo fuel ctx func PG G tn s ==>
       ptr_safe_blocks F D lo fuel ctx func PG G tn s)
``;
