(*
 * Scratch statements: what a stage's clause before the n-th reading takes from
 * its whole-run texts and the readings relation of its paired states.  Every
 * Theorem here is a statement only, its proof is `cheat`.
 *
 * Each statement speaks of one readings list and carries no slots.
 *)
Theory o2GasCutRowsScratch
Ancestors
  o2PtrRunDriver o1SafeUpto ptrDiscipline decodeStopReach gasEventPadding
  gasEvents venomExecSemantics venomInst venomState rich_list list

(* ptr_run_ok's per-state clause before the n-th reading. *)
fun run_upto n ctx vs = ``
  !stk PG G tn fn inst s.
    frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
      ^vs ^ctx stk PG G tn fn inst s /\ gas_cut ^n ^vs s ==>
    (ptr_state_ok lo G tn fn inst s \/ decode_stop G tn fn s) /\
    allocas_from lo s /\
    (ctx_has_dalloca ^ctx ==> allocas_below_fmp s)``;

(* The pointer clause.  Both boundary texts are the whole-run ones.  The last
   antecedent is the pair's readings relation: at equal remaining readings it
   holds with k = n, at a stage that deletes readings it is gas_cut_of_kept. *)
Theorem cut_ptr_run_of_pull_back:
  !retaint lo n k C C' vs vs' B.
    ^(run_upto ``n:num`` ``C:venom_context`` ``vs:venom_state``) /\
    (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
    boundary_union_ok retaint lo vs C B /\
    pulls_back_plain retaint vs vs' C C' B /\
    (!stk PG G tn fn i s stk' PG' G' tn' fn' j t.
       B stk PG G tn fn i s stk' PG' G' tn' fn' j t /\ gas_cut k vs' t ==>
       gas_cut n vs s) ==>
    ^(run_upto ``k:num`` ``C':venom_context`` ``vs':venom_state``)
Proof
  cheat
QED

(* The same over pulls_back.  Its stopped arm relates the two states by
   alloc_bound_ok, which says nothing of their readings, so the last
   antecedent asks for the partner before the cut as well.  No text gives it
   yet: it is the readings relation the stopped arm does not export. *)
Theorem cut_ptr_run_of_pull_back_or_stopped:
  !retaint lo n k C C' vs vs' B.
    ^(run_upto ``n:num`` ``C:venom_context`` ``vs:venom_state``) /\
    (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
    boundary_run_ok retaint lo vs C B /\ pulls_back retaint vs vs' C C' B /\
    (!stk PG G tn fn i s stk' PG' G' tn' fn' j t.
       B stk PG G tn fn i s stk' PG' G' tn' fn' j t /\ gas_cut k vs' t ==>
       gas_cut n vs s) /\
    (!stk' PG' G' tn' fn' j t.
       frame_reachable_while retaint (\G tn fn i s. ~decode_stop G tn fn s)
         vs' C' stk' PG' G' tn' fn' j t /\
       decode_stop G' tn' fn' t /\ gas_cut k vs' t ==>
       ?stk PG G tn fn i s.
         frame_reachable_while retaint (\G tn fn i s. ~decode_stop G tn fn s)
           vs C stk PG G tn fn i s /\ alloc_bound_ok s t /\ gas_cut n vs s) ==>
    ^(run_upto ``k:num`` ``C':venom_context`` ``vs':venom_state``)
Proof
  cheat
QED

(* The events clause.  The antecedent is a stage's every-fuel clause at this
   readings list. *)
Theorem cut_events_of_every_fuel:
  !kept C C' fn fn' s t.
    (!fuel. ?fuel' extra.
       gas_events_blocks fuel' C' fn' t =
         FILTER kept (gas_events_blocks fuel C fn s) ++ extra) ==>
    !fuel n. ?fuel' extra.
      gas_events_blocks fuel' C' fn' t =
        FILTER kept (TAKE n (gas_events_blocks fuel C fn s)) ++ extra
Proof
  cheat
QED

(* The agreement of the readings on given events.  The source's list is
   given and the target's is its kept readings with any tail.  At
   es = TAKE n of the source's events this is o2_gas_chain_upto's last
   antecedent, and the events never depend on the list being built. *)
Theorem gas_event_pad_of_source:
  !del es src tail.
    LENGTH es <= LENGTH src ==>
    gas_event_pad del es src
      (MAP SND (FILTER (\(e,w). ~del e) (ZIP (es, TAKE (LENGTH es) src))) ++
       tail)
Proof
  gen_tac >> Induct >> simp[gas_event_pad_def] >>
  gen_tac >> Cases >> simp[] >> rpt strip_tac >>
  Cases_on `del h` >> simp[gas_event_pad_def, gasOracleReplayTheory.gas_prefix_def]
QED
