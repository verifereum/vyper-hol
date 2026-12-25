(*
 * Scratch, statements only: one late pointer row for the inputs of
 * LoadElimination (position 44) and AlgebraicOptimization (position 48).
 * Every Theorem whose proof is `cheat` is a statement, not a result.
 * Positions count from 1: position p takes form (p - 1) to form p by
 * EL (p - 1) o2_fn_passes.
 *
 * The row is affine_pointer_ops, as in the landed o2_late_ptr_row, and the
 * use clause below, both over o2_roots.  The use clause gives the row's other
 * two landed conjuncts.
 *)
Theory o2LatePtrUseScratch
Ancestors
  o2LateRow o2DynRootsDefs o2PtrRow o2MiddleStretchDefs
  o2ScfgDjumpInvariantDefs o1PassContract o2FnRowCheck fmpRestoreCheck
  pointerConfinedDefs venomPassSchedule venomInst list

(* ===== The row, spelt over landed definitions ===== *)

val fn0 = ``fn : ir_function``;
val fn1 = ``fn' : ir_function``;
val form = ``form : num -> string -> ir_function``;
fun at q = ``^form ^q (g:string)``;

(* A pointer is an operand only of a pointer-preserving operation, a call, a
   comparison, the frame pointer's own operations (SETFMP before
   FmpLowering, BUMP after it), or at the address of a memory access. *)
fun use f = ``
  !inst v.
    MEM inst (fn_insts ^f) /\ MEM (Var v) inst.inst_operands /\
    v IN pointer_derived_vars ^f (o2_roots P ^f) ==>
    is_pointer_preserving_op inst.inst_opcode \/
    MEM inst.inst_opcode [INVOKE; SETFMP; BUMP; LT; GT; EQ] \/
    ptr_addr_only v inst``;

fun row f = ``affine_pointer_ops ^f (o2_roots P ^f) /\ ^(use f)``;

(* Candidate text beside the landed non_ptr_store_ok, which asks MSTORE
   only. *)
fun store_all f = ``
  !inst a v.
    MEM inst (fn_insts ^f) /\
    MEM inst.inst_opcode [MSTORE; SSTORE; TSTORE] /\
    inst.inst_operands = [a; Var v] ==>
    v NOTIN pointer_derived_vars ^f (o2_roots P ^f)``;

(* ===== What the use clause gives ===== *)

Theorem late_ptr_use_clauses:
  ^(use fn0) ==>
  non_mem_addr_ok fn (o2_roots P fn) /\
  non_ptr_store_ok fn (o2_roots P fn) /\
  ^(store_all fn0)
Proof
  cheat
QED

(* ===== Form 37 ===== *)

(* From the static invariant that FmpLowering reads. *)
Theorem static_inv_late_ptr_use:
  o1_static_inv D C vs ==>
  ?P. EVERY (\fn. ^(row fn0)) C.ctx_functions
Proof
  cheat
QED

(* From the pointer row at form 36, across ConcretizeMemLoc. *)
Theorem concretize_late_ptr_use:
  fn_pass_step rpolicy (CFP_Simple VP_ConcretizeMemLoc) observed s fn out /\
  o2_ptr_ok P fn /\ out.fpo_function = fn' ==>
  ^(row fn1)
Proof
  cheat
QED

(* ===== Positions 38 to 47 ===== *)

Theorem fmp_lowering_late_ptr_use:
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed s fn out /\
  pre_fmp_syntax_ok fn /\ ^(row fn0) /\ out.fpo_function = fn' ==>
  ^(row fn1)
Proof
  cheat
QED

(* MakeSSA, PhiElimination, SCCP, SimplifyCFG, MemMerge, LoadElimination,
   RemoveUnused, BranchOptimization and AffineFolding. *)
Theorem mid_late_ptr_use:
  39 <= p /\ p <= 47 /\
  fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed s fn out /\
  o2_fn_row_djmp_inv (p - 1) fn /\ ^(row fn0) /\ out.fpo_function = fn' ==>
  ^(row fn1)
Proof
  cheat
QED

(* ===== The whole row: one P for every form from 37 to 47 ===== *)

(* No row at 37: the syntax fact FmpLowering's input needs is in
   o1_static_inv, by fmp_free_ctx. *)

Theorem o2_late_ptr_use_37_47:
  o1_static_inv D (all_at C form 37) vs /\
  (!g. MEM g (ctx_fn_names C) ==> (^(at ``37n``)).fn_name = g) /\
  (!p g. 38 <= p /\ p <= 47 /\ MEM g (ctx_fn_names C) ==>
     (p <> 38 ==> o2_fn_row_djmp_inv (p - 1) ^(at ``p - 1n``)) /\
     ?observed s out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed s
         ^(at ``p - 1n``) out /\
       out.fpo_function = ^(at ``p:num``)) ==>
  ?P. !p g. 37 <= p /\ p <= 47 /\ MEM g (ctx_fn_names C) ==>
    ^(row (at ``p:num``))
Proof
  cheat
QED
