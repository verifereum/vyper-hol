(*
 * Scratch, statements only: AlgebraicOptimization's LT and GT arms with a
 * pointer operand, at list indices 4 and 15.  Every Theorem here is admitted.
 *
 * The main phase, ao_transform_inst, turns one instruction into a list; the
 * flip phase flips comparisons with a literal around an ISZERO.  The main
 * arms conclude arm_ok over fn_pv P fn, the pointer variables of the input.
 *)
Theory o2AoWalkCarryScratch
Ancestors
  algebraicOptDefs irSupply dfgDefs o2PtrRow ptrDiscipline pointerConfinedDefs
  memLocDefs venomWf venomInst pred_set list

(* ===== Clause templates ===== *)

val pv = ``fn_pv P fn``;

(* An instruction list outs replacing inst:
   - each member satisfies the instruction clauses of o2_ptr_ok over pv; a
     SETFMP or a PHI only replaces a SETFMP or a PHI;
   - each member satisfies affine_pointer_ops's instruction clause;
   - pointer edges into inst's outputs, root definitions, and the pointer
     variables addressing a memory write are those of inst. *)
fun arm_ok outs = ``
  (!out. MEM out ^outs ==>
     out.inst_opcode <> BUMP /\
     (out.inst_opcode = SETFMP /\ inst.inst_opcode = SETFMP \/
      out.inst_opcode <> MEMTOP /\ out.inst_opcode <> DRET /\
      out.inst_opcode <> GETFMP /\ out.inst_opcode <> SETFMP /\
      out.inst_opcode <> RETFMP /\ out.inst_opcode <> FMP_PARAM /\
      ((out.inst_opcode = ISTORE \/ out.inst_opcode = ILOAD) ==>
       !v. MEM (Var v) out.inst_operands ==> v NOTIN ^pv) /\
      ptr_use_o2_ok P ^pv out) /\
     (out.inst_opcode = PHI ==> inst.inst_opcode = PHI) /\
     (!op1 op2.
        (out.inst_opcode = ADD \/ out.inst_opcode = SUB) /\
        out.inst_operands = [op1; op2] ==>
        ~(?v1 v2. op1 = Var v1 /\ op2 = Var v2 /\ v1 IN ^pv /\ v2 IN ^pv) /\
        (out.inst_opcode = SUB ==> !v. op2 = Var v ==> v NOTIN ^pv)) /\
     (!u. is_pointer_preserving_op out.inst_opcode /\
          MEM (Var u) out.inst_operands /\ u IN ^pv ==>
          is_pointer_preserving_op inst.inst_opcode /\
          MEM (Var u) inst.inst_operands /\
          out.inst_outputs = inst.inst_outputs) /\
     (MEM out.inst_opcode [ALLOCA; DALLOCA; PARAM] ==>
        inst.inst_opcode = out.inst_opcode /\
        inst.inst_outputs = out.inst_outputs /\
        !w. inst.inst_operands = [Lit w] <=> out.inst_operands = [Lit w]) /\
     (!ops v. mem_write_ops out = SOME ops /\ ops.iao_ofst = Var v /\
              v IN ^pv ==>
              ?ops0. mem_write_ops inst = SOME ops0 /\ ops0.iao_ofst = Var v)) /\
  (!u. is_pointer_preserving_op inst.inst_opcode /\
       MEM (Var u) inst.inst_operands /\ u IN ^pv ==>
       ?out. MEM out ^outs /\ is_pointer_preserving_op out.inst_opcode /\
             MEM (Var u) out.inst_operands /\
             out.inst_outputs = inst.inst_outputs) /\
  (MEM inst.inst_opcode [ALLOCA; DALLOCA; PARAM] ==>
     ?out. MEM out ^outs /\ out.inst_opcode = inst.inst_opcode /\
           out.inst_outputs = inst.inst_outputs /\
           !w. inst.inst_operands = [Lit w] <=> out.inst_operands = [Lit w])``;

val main_outs =
  ``ao_transform_inst dfg ra lbl idx (ao_compute_fn_iszero_targets fn) fr inst``;

(* The main rewrite of one instruction of fn.  The names it may insert are
   not pointers of fn: they are fresh from a supply covering fn. *)
fun main_arm case_hyp concl = ``
  o2_ptr_ok P fn /\ ssa_form fn /\ MEM inst (fn_insts fn) /\
  (!tag. SND (fr tag) NOTIN ^pv) /\ ^case_hyp ==>
  ^concl``;

(* The flip phase on one instruction of fn, the final literal flip of a
   comparison included. *)
val flip_outs = ``
  MAP ao_post_flip_cmp_inst (ao_cmp_flip_apply_inst flips removes named inst)``;

fun flip_arm case_hyp concl = ``
  o2_ptr_ok P fn /\ ssa_form fn /\
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  set (fn_ir_vars fn) SUBSET set s.irs_used_vars /\
  ao_cmp_flip_scan (dfg_build_function fn) (fn_insts fn) =
    (flips,removes,inserts) /\
  ao_name_inserts_supply s inserts = (named,s') /\
  MEM inst (fn_insts fn) /\ ^case_hyp ==>
  ^concl``;

(* An operand of inst is a pointer variable. *)
val ptr_operand = ``?v. MEM (Var v) inst.inst_operands /\ v IN ^pv``;

(* ===== Static half: LT and GT with a pointer operand ===== *)

Theorem ao_walk_lt_ptr_arm:
  ^(main_arm ``inst.inst_opcode = LT /\ ^ptr_operand`` (arm_ok main_outs))
Proof
  cheat
QED

Theorem ao_walk_gt_ptr_arm:
  ^(main_arm ``inst.inst_opcode = GT /\ ^ptr_operand`` (arm_ok main_outs))
Proof
  cheat
QED

(* The flip phase leaves a pointer comparison alone: the row gives it two
   variable operands. *)
Theorem ao_walk_lt_ptr_flip_arm:
  ^(flip_arm ``inst.inst_opcode = LT /\ ^ptr_operand`` ``^flip_outs = [inst]``)
Proof
  cheat
QED

Theorem ao_walk_gt_ptr_flip_arm:
  ^(flip_arm ``inst.inst_opcode = GT /\ ^ptr_operand`` ``^flip_outs = [inst]``)
Proof
  cheat
QED
