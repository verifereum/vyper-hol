(* Scratch: no old instruction reads a member of the address class of a slot
   minted after the cut.  Statement only. *)
Theory o2M2vIntervalClassScratch
Ancestors
  o2M2vStoreLineScratch loweringShapeDefs

(* An output v computed from a variable is new to the list so far, or is
   written back: v := u, where u was computed earlier from no variable but v
   that m2v_addr_member's phi and fold rules follow at row 0. *)
Definition prefix_def_order_ok_def:
  prefix_def_order_ok insts <=>
    !pre d post v u.
      insts = pre ++ [d] ++ post /\ d.inst_outputs = [v] /\
      MEM (Var u) d.inst_operands ==>
      EVERY (\i. ~MEM (Var v) i.inst_operands) pre \/
      d.inst_opcode = ASSIGN /\ d.inst_operands = [Var u] /\
      ?inc. MEM inc pre /\ inc.inst_opcode <> ASSIGN /\
            inc.inst_opcode <> ALLOCA /\ inc.inst_outputs = [u] /\
            !w. MEM (Var w) inc.inst_operands /\
                (inc.inst_opcode = PHI \/
                 is_sccp_foldable inc.inst_opcode /\
                 (inc.inst_opcode = ADD \/ inc.inst_opcode = SUB ==>
                  ?c. MEM (Lit c) inc.inst_operands)) ==>
                w = v
End

Theorem prefix_addr_class_not_operand:
  !sb sf func ao.
    cs_extends sb sf /\
    (!i. MEM i (fn_insts func) ==> MEM i (state_insts sf)) /\
    EVERY (\i. ~MEM (Var ao) i.inst_operands) (state_insts sb) /\
    prefix_def_order_ok (state_insts sf) /\
    (!i j v. MEM i (state_insts sf) /\ MEM j (state_insts sf) /\
             i.inst_opcode <> ASSIGN /\
             MEM v i.inst_outputs /\ MEM v j.inst_outputs ==> j = i) /\
    (?a. MEM a (state_insts sf) /\ a.inst_opcode = ALLOCA /\
         MEM ao a.inst_outputs) ==>
    !v i. m2v_addr_member 0 func ao v /\ MEM i (state_insts sb) ==>
          ~MEM (Var v) i.inst_operands
Proof
  cheat (* statement only *)
QED
