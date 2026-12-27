(*
 * Scratch: what the comparator flip of one visit does to the instructions whose
 * operand count and first operand the arity row reads.  STATED, NOT PROVED.
 *)
Theory algebraicOptFlipOriginScratch
Ancestors
  algebraicOptDefs algebraicOptWfProofs venomInst venomWf list pred_set

(* g is the function with the visit's output out put in.  Consumer:
   ao_arity_main; the second part is its arity_origin with g as the source. *)
Theorem ao_cmp_flip_function_protected_origin:
  fn_inst_ids_distinct g /\ set out SUBSET set (fn_insts g) /\
  EVERY inst_wf (fn_insts g) /\
  ao_cmp_flip_function_supply (dfg_build_function g) s out g = (g',s') ==>
  EVERY inst_wf (fn_insts g') /\
  EVERY (\j.
    MEM j.inst_opcode [INVOKE; PARAM; FMP_PARAM] ==>
    ?i. MEM i (fn_insts g) /\ i.inst_opcode = j.inst_opcode /\
        TAKE 1 i.inst_operands = TAKE 1 j.inst_operands /\
        LENGTH i.inst_operands = LENGTH j.inst_operands) (fn_insts g')
Proof
  cheat
QED
