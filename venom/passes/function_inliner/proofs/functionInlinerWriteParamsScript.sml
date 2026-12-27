(*
 * The write-reaching parameter positions of functionInlinerPtrCheck reach
 * their fixed point after one round per function when calls fall along a
 * rank, at any map pm of parameter positions.  Every Theorem whose proof is
 * `cheat` is a statement only, not a result.
 *)
Theory functionInlinerWriteParams
Ancestors
  functionInlinerPtrCheck ptrOkCheck fcgDefs venomWf venomInst

(* The rank of a name counted among the names of C: how many rank below it.
   A callee outside C is left out, the count need not fall there. *)
Theorem call_rank_bounded:
  !C (rank : string -> num).
    (!caller callee. fn_directly_calls C caller callee ==>
                     rank callee < rank caller) ==>
    ?r : string -> num.
      (!caller callee. fn_directly_calls C caller callee /\
                       MEM callee (ctx_fn_names C) ==> r callee < r caller) /\
      (!nm. MEM nm (ctx_fn_names C) ==> r nm < LENGTH C.ctx_functions)
Proof
  cheat
QED

(* One more round changes no lookup.  From call_rank_bounded: after n rounds
   the names of count below n are settled. *)
Theorem write_params_rounds_stable:
  !pm C (rank : string -> num) nm.
    (!caller callee. fn_directly_calls C caller callee ==>
                     rank callee < rank caller) ==>
    ALOOKUP (write_params_step pm C
              (FUNPOW (write_params_step pm C) (LENGTH C.ctx_functions) [])) nm =
    ALOOKUP (FUNPOW (write_params_step pm C) (LENGTH C.ctx_functions) []) nm
Proof
  cheat
QED

(* The write clauses of inline_ptr_ok_def, at the map pm and the positions
   its rounds reach. *)
Theorem ctx_write_params_with_closed:
  !pm C (rank : string -> num) fn inst.
    ctx_distinct_fn_names C /\
    (!caller callee. fn_directly_calls C caller callee ==>
                     rank callee < rank caller) /\
    MEM fn C.ctx_functions /\ MEM inst (fn_insts fn) ==>
    (!ops. mem_write_ops inst = SOME ops ==>
       inline_param_reach_ok (\nm. set (pm nm))
         (\nm. set (ctx_write_params_with pm C nm)) fn ops.iao_ofst) /\
    !nm args k.
      inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,args) /\
      k < LENGTH args /\ MEM k (ctx_write_params_with pm C nm) ==>
      inline_param_reach_ok (\nm. set (pm nm))
        (\nm. set (ctx_write_params_with pm C nm)) fn (EL k args)
Proof
  cheat
QED
