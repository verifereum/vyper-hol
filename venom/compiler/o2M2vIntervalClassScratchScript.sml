(* Scratch: no old instruction reads a member of the address class of a slot
   minted after the cut.  Statement only. *)
Theory o2M2vIntervalClassScratch
Ancestors
  o2M2vStoreLineScratch loweringShapeDefs

Theorem prefix_addr_class_not_operand:
  !sb sf func ao.
    cs_extends sb sf /\
    (!i. MEM i (fn_insts func) ==> MEM i (state_insts sf)) /\
    EVERY (\i. ~MEM (Var ao) i.inst_operands) (state_insts sb) /\
    (!d u v. MEM d (added_insts sb sf) /\ d.inst_outputs = [v] /\
             MEM (Var u) d.inst_operands /\ m2v_addr_member 0 func ao u ==>
             EVERY (\i. ~MEM (Var v) i.inst_operands) (state_insts sb)) ==>
    !v i. m2v_addr_member 0 func ao v /\ MEM i (state_insts sb) ==>
          ~MEM (Var v) i.inst_operands
Proof
  cheat (* statement only *)
QED
