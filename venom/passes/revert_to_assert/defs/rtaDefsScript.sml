(*
 * Revert-to-Assert Definitions
 *
 * This theory defines the predicates and types for the revert-to-assert pass
 * correctness proof. The pass transforms conditional jumps to revert blocks
 * into assert instructions.
 *
 * ============================================================================
 * STRUCTURE OVERVIEW
 * ============================================================================
 *
 * TOP-LEVEL DEFINITIONS:
 *   - is_simple_revert_block    : Predicate for blocks that just revert(0,0)
 *   - is_revert_label           : Check if label points to simple revert block
 *   - transform_jnz             : Transform JNZ to assert pattern if applicable
 *
 * ============================================================================
 * TRANSFORMATION PATTERNS
 * ============================================================================
 *
 * Pattern 1 (revert on true):
 *   BEFORE:
 *     jnz %cond, @revert_block, @else_block
 *     revert_block: revert 0, 0
 *   AFTER:
 *     %tmp = iszero %cond
 *     assert %tmp
 *     jmp @else_block
 *
 * Pattern 2 (revert on false):
 *   BEFORE:
 *     jnz %cond, @then_block, @revert_block
 *     revert_block: revert 0, 0
 *   AFTER:
 *     assert %cond
 *     jmp @then_block
 *
 * WHY THIS IS CORRECT:
 *   - Pattern 1: If cond is nonzero, we would jump to revert. Instead, we
 *     compute iszero(cond)=0, then assert(0) reverts. Same behavior.
 *     If cond is zero, we would jump to else. iszero(0)=1, assert(1) passes,
 *     we jump to else. Same behavior.
 *   - Pattern 2: If cond is nonzero, we would jump to then. assert(cond!=0)
 *     passes, we jump to then. Same behavior. If cond is zero, we would
 *     jump to revert. assert(0) reverts. Same behavior.
 *
 * ============================================================================
 *)

Theory rtaDefs
Ancestors
  passTransform venomExecSemantics venomInst venomState irSupply
  finite_map pred_set
Libs
  finite_mapTheory venomStateTheory

(* ==========================================================================
   Simple Revert Block Detection
   ========================================================================== *)

(*
 * PURPOSE: Detect blocks that consist solely of a revert(0, 0) instruction.
 * These blocks are candidates for elimination by the revert-to-assert pass.
 *
 * WHY THIS FORM: The Vyper compiler generates these blocks for failed
 * assertions and conditions. The (0, 0) arguments mean no error data is
 * returned (offset=0, length=0).
 *)
Definition is_simple_revert_block_def:
  is_simple_revert_block bb <=>
    LENGTH bb.bb_instructions = 1 /\
    (HD bb.bb_instructions).inst_opcode = REVERT /\
    (HD bb.bb_instructions).inst_operands = [Lit 0w; Lit 0w]
End

(* ==========================================================================
   Fresh Variable Generation
   ========================================================================== *)

(*
 * Fresh variable name for ISZERO output.
 * Simple naming scheme: "rta_tmp_<id>"
 *
 * Correctness relies on precondition that these names aren't used in the
 * original function. This is verified at the compiler level.
 *)
Definition fresh_iszero_var_def:
  fresh_iszero_var (id:num) = STRCAT "rta_tmp_" (toString id)
End

(* ==========================================================================
   Instruction Builders
   ========================================================================== *)

(* ISZERO instruction: %out = iszero %cond *)
Definition mk_iszero_inst_def:
  mk_iszero_inst id cond_op out = <|
    inst_id := id;
    inst_opcode := ISZERO;
    inst_operands := [cond_op];
    inst_outputs := [out]
  |>
End

(* ASSERT instruction: assert %cond *)
Definition mk_assert_inst_def:
  mk_assert_inst id cond_op = <|
    inst_id := id;
    inst_opcode := ASSERT;
    inst_operands := [cond_op];
    inst_outputs := []
  |>
End

(* JMP instruction: jmp @label *)
Definition mk_jmp_inst_def:
  mk_jmp_inst id label = <|
    inst_id := id;
    inst_opcode := JMP;
    inst_operands := [Label label];
    inst_outputs := []
  |>
End

(* ==========================================================================
   Revert Block Detection
   ========================================================================== *)

(* Check if a label points to a simple revert block in the function *)
Definition is_revert_label_def:
  is_revert_label fn lbl =
    case lookup_block lbl fn.fn_blocks of
      NONE => F
    | SOME bb => is_simple_revert_block bb
End

Definition rta_revert_blocks_def:
  rta_revert_blocks fn =
    FILTER (\bb. is_simple_revert_block bb /\
                  lookup_block bb.bb_label fn.fn_blocks = SOME bb)
      fn.fn_blocks
End

Definition rta_first_revert_target_def:
  rta_first_revert_target fn if_nonzero if_zero =
    OPTION_MAP (\bb. bb.bb_label)
      (FIND (\bb. bb.bb_label = if_nonzero \/ bb.bb_label = if_zero)
        (rta_revert_blocks fn))
End

(* ==========================================================================
   Pattern Transformers
   ========================================================================== *)

(*
 * Pattern 1: jnz %cond @revert @else => iszero; assert; jmp @else
 *
 * WHY THIS IS CORRECT:
 *   - If cond != 0w: Original jumps to revert, transformed asserts 0w (reverts)
 *   - If cond = 0w: Original jumps to else, transformed asserts 1w (passes), jumps to else
 *)
Definition transform_pattern1_def:
  transform_pattern1 jnz_inst cond_op else_label =
    let id = jnz_inst.inst_id in
    let tmp = fresh_iszero_var id in
    [mk_iszero_inst id cond_op tmp;
     mk_assert_inst (id + 1) (Var tmp);
     mk_jmp_inst (id + 2) else_label]
End

(*
 * Pattern 2: jnz %cond @then @revert => assert %cond; jmp @then
 *
 * WHY THIS IS CORRECT:
 *   - If cond != 0w: Original jumps to then, transformed asserts (passes), jumps to then
 *   - If cond = 0w: Original jumps to revert, transformed asserts 0w (reverts)
 *)
Definition transform_pattern2_def:
  transform_pattern2 jnz_inst cond_op then_label =
    let id = jnz_inst.inst_id in
    [mk_assert_inst id cond_op;
     mk_jmp_inst (id + 1) then_label]
End

(* ==========================================================================
   Instruction Transformation
   ========================================================================== *)

(* Try to transform a JNZ instruction. Returns SOME new_insts if applicable. *)
Definition transform_jnz_def:
  transform_jnz fn inst =
    if inst.inst_opcode <> JNZ then NONE
    else case inst.inst_operands of
      [cond_op; Label if_nonzero; Label if_zero] =>
        (case rta_first_revert_target fn if_nonzero if_zero of
           NONE => NONE
         | SOME target =>
             SOME (if target = if_nonzero
                   then transform_pattern1 inst cond_op if_zero
                   else transform_pattern2 inst cond_op if_nonzero))
    | _ => NONE
End

(* ==========================================================================
   Block Transformation
   ========================================================================== *)

(* Transform all instructions in a block *)
Definition transform_block_insts_def:
  transform_block_insts fn [] = [] /\
  transform_block_insts fn (inst::rest) =
    case transform_jnz fn inst of
      SOME new_insts => new_insts ++ transform_block_insts fn rest
    | NONE => inst :: transform_block_insts fn rest
End

(* Transform a single block *)
Definition transform_block_def:
  transform_block fn bb =
    bb with bb_instructions := transform_block_insts fn bb.bb_instructions
End

(* ==========================================================================
   Function and Context Transformation
   ========================================================================== *)

(* Transform all blocks in a function *)
Definition transform_function_def:
  transform_function fn =
    fn with fn_blocks := MAP (transform_block fn) fn.fn_blocks
End

(* Transform all functions in a context *)
Definition transform_context_def:
  transform_context ctx =
    ctx with ctx_functions := MAP transform_function ctx.ctx_functions
End

(* ==========================================================================
   Supply-Threaded Transformation
   ========================================================================== *)

(*
 * The id- and name-based transform above is the model rta_pass_correct is
 * proved for. The variant below matches the compiler's allocation: like
 * Python's fn.get_next_variable(), it draws the ISZERO output and the ids
 * of the inserted ISZERO/ASSERT from the unit-wide supply, and the JNZ
 * keeps its id as it becomes the JMP (Python rewrites it in place).
 *)
Definition rta_transform_inst_supply_def:
  rta_transform_inst_supply fn s inst =
    if inst.inst_opcode <> JNZ then ([inst],s)
    else case inst.inst_operands of
      [cond_op; Label if_nonzero; Label if_zero] =>
        (case rta_first_revert_target fn if_nonzero if_zero of
           NONE => ([inst],s)
         | SOME target =>
             if target = if_nonzero then
               (case fresh_ir_var s of (tmp,s1) =>
                case fresh_inst_id s1 of (iz_id,s2) =>
                case fresh_inst_id s2 of (as_id,s3) =>
                  ([mk_iszero_inst iz_id cond_op tmp;
                    mk_assert_inst as_id (Var tmp);
                    mk_jmp_inst inst.inst_id if_zero],s3))
             else
               (case fresh_inst_id s of (as_id,s1) =>
                  ([mk_assert_inst as_id cond_op;
                    mk_jmp_inst inst.inst_id if_nonzero],s1)))
    | _ => ([inst],s)
End

Definition rta_transform_insts_supply_def:
  rta_transform_insts_supply fn s insts =
    if insts = [] then ([],s)
    else
      case rta_transform_inst_supply fn s (LAST insts) of (out,s1) =>
        (FRONT insts ++ out,s1)
End

Definition rta_transform_blocks_supply_def:
  rta_transform_blocks_supply fn s [] = ([],s) /\
  rta_transform_blocks_supply fn s (bb::bbs) =
    case rta_transform_insts_supply fn s bb.bb_instructions of (insts,s1) =>
    case rta_transform_blocks_supply fn s1 bbs of (bbs',s2) =>
      ((bb with bb_instructions := insts)::bbs',s2)
End

Definition rta_transform_function_supply_def:
  rta_transform_function_supply s fn =
    let (bbs,s1) =
      FOLDL (\(blocks,sup) revert_bb.
        rta_transform_blocks_supply (fn with fn_blocks := [revert_bb]) sup blocks)
        (fn.fn_blocks,s) (rta_revert_blocks fn)
    in (fn with fn_blocks := bbs,s1)
End

(* ==========================================================================
   Fresh Variables Tracking
   ========================================================================== *)

(*
 * All fresh variables that may be introduced by transforming a block.
 * Only pattern 1 introduces fresh vars (for ISZERO output).
 *)
Definition fresh_vars_in_block_def:
  fresh_vars_in_block fn bb =
    { fresh_iszero_var inst.inst_id |
      inst | MEM inst bb.bb_instructions /\
             transform_jnz fn inst <> NONE /\
             ?cond_op if_nonzero if_zero.
               inst.inst_operands = [cond_op; Label if_nonzero; Label if_zero] /\
               rta_first_revert_target fn if_nonzero if_zero = SOME if_nonzero }
End

(*
 * All fresh variables in a function.
 *)
Definition fresh_vars_in_function_def:
  fresh_vars_in_function fn =
    BIGUNION { fresh_vars_in_block fn bb | bb | MEM bb fn.fn_blocks }
End

(*
 * All fresh variables in a context.
 *)
Definition fresh_vars_in_context_def:
  fresh_vars_in_context ctx =
    BIGUNION { fresh_vars_in_function fn | fn | MEM fn ctx.ctx_functions }
End

(* ==========================================================================
   Static Analysis: Fresh Vars Not In Original Code
   ========================================================================== *)

(*
 * Static property: No instruction in the block uses fresh vars as operands.
 * This is true for original code because fresh vars are only introduced by transform.
 *)
Definition fresh_vars_not_in_block_def:
  fresh_vars_not_in_block fn bb <=>
    !inst x. MEM inst bb.bb_instructions /\ MEM (Var x) inst.inst_operands ==>
      !id. x <> fresh_iszero_var id
End

(*
 * Static property for entire function.
 *)
Definition fresh_vars_not_in_function_def:
  fresh_vars_not_in_function fn <=>
    !bb. MEM bb fn.fn_blocks ==> fresh_vars_not_in_block fn bb
End

(*
 * Static property for entire context.
 *)
Definition fresh_vars_not_in_context_def:
  fresh_vars_not_in_context ctx <=>
    !fn. MEM fn ctx.ctx_functions ==> fresh_vars_not_in_function fn
End

(* ==========================================================================
   No-INVOKE Constraint
   ========================================================================== *)

(*
 * no_invoke_in_function: all blocks in fn have no INVOKE instructions.
 * Needed for fuel independence (exec_block doesn't consume fuel without INVOKE).
 *)
Definition no_invoke_in_function_def:
  no_invoke_in_function fn <=>
    EVERY (\bb. EVERY (\inst. inst.inst_opcode <> INVOKE) bb.bb_instructions)
      fn.fn_blocks
End

Definition no_invoke_in_context_def:
  no_invoke_in_context ctx <=>
    EVERY no_invoke_in_function ctx.ctx_functions
End

