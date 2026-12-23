(* Scratch: free variables of the fixed-lo boundary texts, and the check
   that the allocation half closes its share of boundary_union_ok. *)
Theory o2DropBoundPrint
Ancestors
  o2RunRemoveUnusedDrop o2RunAssignElimCarry o2PtrRunDriver o2PtrRow
  ptrDiscipline venomState

Theorem drop_bound_composes:
  (!stk PG G tn fn i s stk' PG' G' tn' fn' j t.
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       vs Ck stk PG G tn fn i s /\
     ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
     (ptr_state_ok lo G tn fn i s \/ decode_stop G tn fn s) ==>
     ptr_state_ok lo G' tn' fn' j t \/ decode_stop G' tn' fn' t) ==>
  boundary_union_ok F lo vs Ck (ru_drop_inv vs Ck C' lo D)
Proof
  strip_tac >> rewrite_tac[boundary_union_ok_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule ru_drop_alloc_bound >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ptr_state_ok lo G' tn' fn' j t \/ decode_stop G' tn' fn' t` by
    (first_x_assum (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`stk'`,`PG'`,`G'`,
                                `tn'`,`fn'`,`j`,`t`] mp_tac) >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[]
QED

fun show (n,th) =
  print ("FREEVARS " ^ n ^ ": " ^ String.concatWith ", "
    (map (fn v => fst (dest_var v) ^ " : " ^ type_to_string (type_of v))
       (free_vars (concl th))) ^ "\n");
val () = app show
  [("boundary_union_ok_def", SPEC_ALL boundary_union_ok_def),
   ("driver_ptr_run_carry_plain", driver_ptr_run_carry_plain),
   ("decode_prefix_mem_frontier", decode_prefix_mem_frontier),
   ("decode_prefix_mem_carry", decode_prefix_mem_carry),
   ("pullback_plain_coverage", pullback_plain_coverage),
   ("ru_drop_alloc_bound", ru_drop_alloc_bound),
   ("ru_drop_ptr_run", ru_drop_ptr_run),
   ("ru_drop_taint_mem", ru_drop_taint_mem)];
