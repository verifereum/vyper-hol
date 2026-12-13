Theory codegenSymO2Rel
Ancestors
  stackPlanGen
  codegenSymOwnRel o2UnitShapeDefs codegenSymRel venomState finite_map words arithmetic

(* The variables holding label l's address plus a delta, at O2: an OFFSET's
   output (z: its delta is 0w), an ADD of label l and a non-label operand in
   either order, an ADD of a zero-delta pointer and another operand, and
   ASSIGN copies.  Unlike code_end_var there is no PHI case. *)
Inductive data_ptr_var:
[~offset:]
  (!fn inst d l x.
    MEM inst (fn_insts fn) /\ inst.inst_opcode = OFFSET /\
    inst.inst_operands = [Lit d; Label l] /\ MEM x inst.inst_outputs ==>
    data_ptr_var fn l (d = 0w) x)
[~add_label:]
  (!fn inst op l x.
    MEM inst (fn_insts fn) /\ inst.inst_opcode = ADD /\
    (inst.inst_operands = [Label l; op] \/ inst.inst_operands = [op; Label l]) /\
    ~is_label_operand op /\ MEM x inst.inst_outputs ==>
    data_ptr_var fn l F x)
[~add_base:]
  (!fn inst op l y x.
    MEM inst (fn_insts fn) /\ inst.inst_opcode = ADD /\
    (inst.inst_operands = [Var y; op] \/ inst.inst_operands = [op; Var y]) /\
    data_ptr_var fn l T y /\ MEM x inst.inst_outputs ==>
    data_ptr_var fn l F x)
[~assign:]
  (!fn inst l z y x.
    MEM inst (fn_insts fn) /\ inst.inst_opcode = ASSIGN /\
    inst.inst_operands = [Var y] /\ MEM x inst.inst_outputs /\
    data_ptr_var fn l z y ==> data_ptr_var fn l z x)
End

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

Definition op_kind_ok_at_def:
  op_kind_ok_at ShapeO1 fn ret op sv = op_kind_ok fn ret op sv /\
  op_kind_ok_at ShapeO2 fn ret op sv =
    (op = dead_stack_marker \/
    case op of
      Lit _ => (?w. sv = Val w)
    | Label l => sv = Lab l 0
    | Var x =>
        if retpc_var fn x then sv = Lab ret 0
        else if (?l z. data_ptr_var fn l z x) then
          (?l z d. data_ptr_var fn l z x /\ (z ==> d = 0) /\
                   d < dimword (:256) /\ sv = Lab l d)
        else (?w. sv = Val w))
End

Definition sym_kinds_ok_at_def:
  sym_kinds_ok_at lvl cp fn ret srest ps ss <=>
    sym_kinds_ok_for (op_kind_ok_at lvl fn ret) cp srest ps ss
End
