(*
 * Single Use Expansion Pass — Definitions
 *
 * Upstream: vyperlang/vyper@a620900c
 *
 * Ports vyper/venom/passes/single_use_expansion.py to HOL4.
 *
 * Transforms Venom IR to "single use" form:
 *   - Each variable is used at most once (by non-ASSIGN opcodes)
 *   - All operands to non-ASSIGN instructions must be variables
 *
 * For ordinary instructions:
 *   - For each operand that is a literal: insert ASSIGN before
 *   - For each operand that is a variable used more than once: insert ASSIGN
 *   - Skip: first operand of LOG (magic topic count)
 * PHI copies go before the source block's terminator.
 *
 * This is the inverse of AssignElimination.
 * Required by venom_to_assembly.py and helpful for DFT pass.
 *
 * Uses DFG analysis (use counts).
 *
 * TOP-LEVEL:
 *   sue_should_skip            — opcodes excluded from expansion
 *   sue_needs_assign           — check if operand needs ASSIGN wrapper
 *   sue_expand_inst_supply     — per-instruction supply-threaded expansion
 *   sue_expand_block_supply    — block-level supply-threaded transform
 *   sue_expand_function_supply — function-level supply-threaded transform
 *   sue_configured             — unit-level configured entry point
 *
 * Source: vyper/venom/passes/single_use_expansion.py
 *)

Theory singleUseExpansionDefs
Ancestors
  list finite_map passTransform dfgDefs livenessDefs
  venomExecSemantics venomInst irSupply

(* ===== Opcodes to skip ===== *)

(* The function traversal handles PHI (single_use_expansion.py:37-46). *)
Definition sue_should_skip_def:
  sue_should_skip opc <=>
    opc = ASSIGN \/ opc = OFFSET \/ opc = INITIAL_FMP \/ opc = PHI \/
    is_param_opcode opc
End

(* ===== Operand Needs Expansion ===== *)

(*
 * Check if an operand needs an ASSIGN wrapper.
 *
 * A variable operand needs wrapping if:
 *   - It appears more than once in the instruction's operands, OR
 *   - It has more than one use in the whole function (DFG use count > 1)
 *
 * A literal operand always needs wrapping (moved to a variable).
 * A label operand is never wrapped.
 *)
Definition sue_needs_assign_def:
  sue_needs_assign dfg (inst : instruction) (op_idx : num) =
    if op_idx >= LENGTH inst.inst_operands then F
    else
      let op = EL op_idx inst.inst_operands in
      (* Preserve parser-significant structural counts at operand 0. *)
      if (inst.inst_opcode = LOG \/ inst.inst_opcode = DRET) /\ op_idx = 0 then F
      else
        case op of
          Var v =>
            let uses = dfg_get_uses dfg v in
            let self_count = LENGTH (FILTER (\op'. op' = Var v)
                                            inst.inst_operands) in
            (* Multi-use: either used >1 times in this inst, or used elsewhere *)
            if LENGTH uses <> 1 \/ self_count <> 1 then T
            else F
        | Lit _ => T
        | Label _ => F
End

Theorem sue_needs_assign_DRET_head:
  inst.inst_opcode = DRET /\ inst.inst_operands <> [] ==>
  ~sue_needs_assign dfg inst 0
Proof
  Cases_on `inst.inst_operands` >>
  gvs[sue_needs_assign_def]
QED

(* Count remaining occurrences of op in a list *)
Definition sue_count_remaining_def:
  sue_count_remaining op [] = 0n /\
  sue_count_remaining op (x :: rest) =
    if x = op then 1 + sue_count_remaining op rest
    else sue_count_remaining op rest
End

(* sue_operands_wf: opcodes that ignore their operands must have no
   operands.  This includes NOP/STOP/SINK/INVALID and all exec_read0
   opcodes (CALLER, MEMTOP, etc.) whose step_inst_base ignores operands.
   Without this, SUE expansion could introduce assign errors for operands
   the original instruction never evaluates, breaking semantic equivalence.
   Trivially satisfied by the Vyper pipeline. *)
Definition sue_operands_wf_def:
  sue_operands_wf inst <=>
    (inst.inst_opcode = NOP \/ inst.inst_opcode = STOP \/
     inst.inst_opcode = SINK \/ inst.inst_opcode = INVALID \/
     inst.inst_opcode = CALLER \/ inst.inst_opcode = CALLVALUE \/
     inst.inst_opcode = CALLDATASIZE \/ inst.inst_opcode = ADDRESS \/
     inst.inst_opcode = ORIGIN \/ inst.inst_opcode = GASPRICE \/
     inst.inst_opcode = GAS \/ inst.inst_opcode = GASLIMIT \/
     inst.inst_opcode = COINBASE \/ inst.inst_opcode = TIMESTAMP \/
     inst.inst_opcode = NUMBER \/ inst.inst_opcode = PREVRANDAO \/
     inst.inst_opcode = CHAINID \/ inst.inst_opcode = SELFBALANCE \/
     inst.inst_opcode = BASEFEE \/ inst.inst_opcode = CODESIZE \/
     inst.inst_opcode = RETURNDATASIZE \/ inst.inst_opcode = BLOBBASEFEE \/
     inst.inst_opcode = MEMTOP ==>
     inst.inst_operands = [])
End

(* ===== Supply-aware configured transform ===== *)

(* Configured callers thread a unit-wide IR supply through every operand,
   instruction, block, and function. *)
Definition sue_alloc_assign_supply_def:
  sue_alloc_assign_supply s op =
    case fresh_ir_var s of (vn,s1) =>
    case fresh_inst_id s1 of (id,s2) =>
      (<| inst_id := id; inst_opcode := ASSIGN;
          inst_operands := [op]; inst_outputs := [vn]; inst_error_msg := NONE; inst_alloc_pin := NONE |>, Var vn, s2)
End

(* single_use_expansion.py:48-69 allocates in stored operand order.
   Every occurrence of a repeated variable gets a copy: the first
   occurrence triggers a copy, and that copy itself is another use. *)
Definition sue_expand_ops_supply_def:
  sue_expand_ops_supply dfg inst s [] op_idx = ([],[],s) /\
  sue_expand_ops_supply dfg inst s (op::rest) op_idx =
    if sue_needs_assign dfg inst op_idx then
      let (assign_inst,new_op,s1) = sue_alloc_assign_supply s op in
      let (more_assigns,more_ops,s2) =
        sue_expand_ops_supply dfg inst s1 rest (op_idx + 1) in
      (assign_inst::more_assigns,new_op::more_ops,s2)
    else
      let (more_assigns,more_ops,s1) =
        sue_expand_ops_supply dfg inst s rest (op_idx + 1) in
      (more_assigns,op::more_ops,s1)
End

Definition sue_expand_inst_supply_def:
  sue_expand_inst_supply dfg s inst =
    if sue_should_skip inst.inst_opcode then ([inst],s)
    else
      let stored = python_stack_operands inst.inst_opcode inst.inst_operands in
      let (assigns,new_ops,s1) = sue_expand_ops_supply dfg
        (inst with inst_operands := stored) s stored 0 in
      (assigns ++ [inst with inst_operands :=
         python_stack_operands inst.inst_opcode new_ops],s1)
End

Definition sue_expand_insts_supply_def:
  sue_expand_insts_supply dfg s [] = ([],s) /\
  sue_expand_insts_supply dfg s (inst::insts) =
    case sue_expand_inst_supply dfg s inst of (out,s1) =>
    case sue_expand_insts_supply dfg s1 insts of (outs,s2) =>
      (out ++ outs,s2)
End

Definition sue_expand_block_supply_def:
  sue_expand_block_supply dfg s bb =
    case sue_expand_insts_supply dfg s bb.bb_instructions of (insts,s1) =>
      (bb with bb_instructions := insts,s1)
End

Definition sue_expand_blocks_supply_def:
  sue_expand_blocks_supply dfg s [] = ([],s) /\
  sue_expand_blocks_supply dfg s (bb::bbs) =
    case sue_expand_block_supply dfg s bb of (bb',s1) =>
    case sue_expand_blocks_supply dfg s1 bbs of (bbs',s2) =>
      (bb'::bbs',s2)
End

(* single_use_expansion.py:73-102 uses the original liveness and
   updates the PHI's recorded uses after each copied edge. *)
Definition sue_expand_phi_edge_supply_def:
  sue_expand_phi_edge_supply bbs block_ids live (phi,dfg,edits,s) (idx,(src,v)) =
    let uses = FILTER (\inst. inst.inst_opcode <> ASSIGN /\
      MEM inst.inst_id block_ids) (dfg_get_uses dfg v) in
    if LENGTH uses = 1 /\ ~MEM v live then (phi,dfg,edits,s)
    else
      case lookup_block src bbs of
        NONE => (phi,dfg,edits,s)
      | SOME pred =>
          case REVERSE pred.bb_instructions of
            [] => (phi,dfg,edits,s)
          | term::_ =>
              let (assign_inst,new_op,s1) = sue_alloc_assign_supply s (Var v) in
              let phi' = phi with inst_operands :=
                LUPDATE new_op (2 * idx + 1) phi.inst_operands in
              let dfg1 = FOLDL (\g u. dfg_remove_use g u phi.inst_id)
                (dfg_add_inst dfg assign_inst) (inst_uses phi) in
              let dfg2 = dfg_add_inst dfg1 phi' in
              let out = case FLOOKUP edits term.inst_id of
                NONE => [term] | SOME insts => insts in
              (phi',dfg2,edits |+ (term.inst_id, FRONT out ++ [assign_inst; LAST out]),s1)
End

(* Ordinary operand rewrites leave the old uses in Python's DFG.
   InstUpdater.add_before records the new copies as additional uses. *)
Definition sue_expand_join_inst_supply_def:
  sue_expand_join_inst_supply bbs block_ids live (dfg,edits,s) inst =
    if inst.inst_opcode = PHI then
      let (phi,dfg1,edits1,s1) =
        FOLDL (sue_expand_phi_edge_supply bbs block_ids live)
          (inst,dfg,edits,s)
          (MAPi (\i edge. (i,edge)) (phi_pairs inst.inst_operands)) in
      (dfg1,edits1 |+ (inst.inst_id,[phi]),s1)
    else if sue_should_skip inst.inst_opcode then (dfg,edits,s)
    else
      let (out,s1) = sue_expand_inst_supply dfg s inst in
      let earlier = case FLOOKUP edits inst.inst_id of
        NONE => [] | SOME insts => FRONT insts in
      let dfg1 = FOLDL dfg_add_inst dfg (FRONT out) in
      (dfg1,edits |+ (inst.inst_id,earlier ++ out),s1)
End

Definition sue_expand_function_supply_def:
  sue_expand_function_supply s fn =
    let dfg = dfg_build_function fn in
    let bbs = fn.fn_blocks in
    if EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) then
      let (bbs',s1) = sue_expand_blocks_supply dfg s bbs in
      (fn with fn_blocks := bbs',s1)
    else
      let lv = liveness_analyze fn in
      let (_,edits,s1) = FOLDL (\state bb.
        let instrs = bb.bb_instructions in
        let live = live_vars_at lv bb.bb_label (phi_prefix_length instrs) in
        FOLDL (sue_expand_join_inst_supply bbs (block_ir_inst_ids bb) live) state instrs)
        (dfg,FEMPTY,s) bbs in
      let bbs' = MAP (\bb. bb with bb_instructions := FLAT
        (MAP (\inst. case FLOOKUP edits inst.inst_id of
          NONE => [inst] | SOME insts => insts) bb.bb_instructions))
        bbs in
      (fn with fn_blocks := bbs',s1)
End

Definition sue_expand_functions_supply_def:
  sue_expand_functions_supply s [] = ([],s) /\
  sue_expand_functions_supply s (fn::fns) =
    case sue_expand_function_supply s fn of (fn',s1) =>
    case sue_expand_functions_supply s1 fns of (fns',s2) =>
      (fn'::fns',s2)
End

Definition sue_expand_context_supply_def:
  sue_expand_context_supply s ctx =
    case sue_expand_functions_supply s ctx.ctx_functions of (fns,s1) =>
      (ctx with ctx_functions := fns,s1)
End

Definition sue_unit_supply_def:
  sue_unit_supply s unit =
    case sue_expand_context_supply s unit.cu_context of (ctx,s1) =>
      (unit with cu_context := ctx,s1)
End

Definition sue_configured_with_supply_def:
  sue_configured_with_supply unit =
    sue_unit_supply (init_ir_supply unit) unit
End

Definition sue_configured_def:
  sue_configured unit = FST (sue_configured_with_supply unit)
End
