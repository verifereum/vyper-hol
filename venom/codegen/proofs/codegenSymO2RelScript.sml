Theory codegenSymO2Rel
Ancestors
  codegenO2Vars codegenSymOwnRel o2UnitShapeDefs codegenSymRel venomState finite_map words arithmetic

(* Label flow, by shape level.  O1: today's own-code predicate.  O2: a
   pointer is only copied, read by CODECOPY as its source, or, with a zero
   delta, added to a non-pointer; CODECOPY reads a label, a pointer, or a
   word that is not a return PC.  No CODESIZE ban at either level. *)
Definition label_flow_own_ok_at_def:
  label_flow_own_ok_at ShapeO1 ctx = label_flow_own_ok ctx /\
  label_flow_own_ok_at ShapeO2 ctx =
    !fn inst.
      MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) ==>
      (!x l z. MEM (Var x) inst.inst_operands /\ data_ptr_var fn l z x ==>
         (inst.inst_opcode = ASSIGN /\ inst.inst_operands = [Var x]) \/
         (inst.inst_opcode = CODECOPY /\
          ?dst sz. inst.inst_operands = [dst; Var x; sz] /\
                   dst <> Var x /\ sz <> Var x) \/
         (z /\ inst.inst_opcode = ADD /\
          ?op. (inst.inst_operands = [Var x; op] \/
                inst.inst_operands = [op; Var x]) /\
               ~is_label_operand op /\ op <> Var x /\
               !y l' z'. op = Var y ==> ~data_ptr_var fn l' z' y)) /\
      (inst.inst_opcode = CODECOPY ==>
       ?dst src sz.
         inst.inst_operands = [dst; src; sz] /\
         ((?l. src = Label l) \/
          (?x l z. src = Var x /\ data_ptr_var fn l z x) \/
          (~is_label_operand src /\
           !x. src = Var x ==>
               (!l z. ~data_ptr_var fn l z x) /\ ~retpc_var fn x)))
End

(* The copy bound, by shape level: at a reached CODECOPY from a pointer to
   label l, the pointer's offset from l's address is below 2^255. *)
Definition code_end_offset_ok_at_def:
  code_end_offset_ok_at ShapeO1 Inv ctx = code_end_offset_ok Inv ctx /\
  code_end_offset_ok_at ShapeO2 Inv ctx =
    !fn inst vs dst x sz w base l z.
      Inv ctx fn inst vs /\ inst.inst_opcode = CODECOPY /\
      inst.inst_operands = [dst; Var x; sz] /\ data_ptr_var fn l z x /\
      eval_operand (Var x) vs = SOME w /\
      FLOOKUP vs.vs_labels l = SOME base ==>
      w2n (w - base) < dimword (:256) DIV 2
End

Theorem label_flow_own_ok_at_o1[simp]:
  label_flow_own_ok_at ShapeO1 = label_flow_own_ok
Proof
  simp[FUN_EQ_THM, label_flow_own_ok_at_def]
QED

Theorem code_end_offset_ok_at_o1[simp]:
  code_end_offset_ok_at ShapeO1 = code_end_offset_ok
Proof
  simp[FUN_EQ_THM, code_end_offset_ok_at_def]
QED
