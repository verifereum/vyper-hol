Theory calleeEntryTaintDrop
Ancestors
  ptrDiscipline ptrSafeRun ptrDisciplineCut decodeStopReach
  o2DseStepTaintMonoScratch pred_set finite_map list

val frame_reachable_taint_lift_statement = ``
  !root ctx stk PG G small func inst s.
    frame_reachable F root ctx stk PG G small func inst s ==>
    ?stk' large.
      frame_reachable T root ctx stk' PG G large func inst s /\
      taint_le $SUBSET small large /\
      LIST_REL
        (\f f'. f' = f with cf_tvar := f'.cf_tvar /\ vars_below f.cf_tvar f'.cf_tvar)
        stk stk'
``;

val callee_entry_taint_drop_statement = ``
  !ctx vs lo D.
    (ptr_discipline T lo ctx vs ==> ptr_discipline F lo ctx vs) /\
    (taint_within T D ctx vs ==> taint_within F D ctx vs) /\
    (!n. ptr_discipline_upto T lo n ctx vs ==>
         ptr_discipline_upto F lo n ctx vs) /\
    (!n. taint_within_upto T D n ctx vs ==> taint_within_upto F D n ctx vs) /\
    (!k. ptr_discipline_rq_upto T lo k ctx vs ==>
         ptr_discipline_rq_upto F lo k ctx vs) /\
    (!k. taint_within_rq_upto T D k ctx vs ==> taint_within_rq_upto F D k ctx vs) /\
    (!fuel func PG G tn bb s.
       ptr_safe_block T D lo fuel ctx func PG G tn bb s ==>
       ptr_safe_block F D lo fuel ctx func PG G tn bb s) /\
    (!fuel func PG G tn s.
       ptr_safe_blocks T D lo fuel ctx func PG G tn s ==>
       ptr_safe_blocks F D lo fuel ctx func PG G tn s) /\
    (!fuel func PG G tn s.
       ptr_safe_run T D lo fuel ctx func PG G tn s ==>
       ptr_safe_run F D lo fuel ctx func PG G tn s) /\
    (!fuel func PG G small large s.
       taint_le $SUBSET small large ==>
       FST (ghost_blocks F fuel ctx func PG G small s) =
       FST (ghost_blocks T fuel ctx func PG G large s) /\
       taint_le $SUBSET (SND (ghost_blocks F fuel ctx func PG G small s))
                        (SND (ghost_blocks T fuel ctx func PG G large s)))
``;
