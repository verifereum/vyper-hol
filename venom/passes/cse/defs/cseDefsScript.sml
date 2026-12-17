(*
 * Common Subexpression Elimination — Definitions
 *
 * Upstream: vyperlang/vyper@b7db6bb9f (sunset MSIZE, add MEMTOP, #4909)
 *
 * Ports vyper/venom/passes/common_subexpression_elimination.py to HOL4.
 *
 * Replaces instructions whose expression is already available with
 * ASSIGN from the existing result variable.
 *
 * Availability keys record the producers of expression operands.
 *
 * TOP-LEVEL:
 *   cse_inst              — per-instruction transform
 *   cse_function          — function-level transform
 *
 * Helper (lookup):
 *   cse_lookup            — find the first source for the availability key
 *   cse_lookup_same_bb    — same-block variant
 *   cse_skip_opcode       — opcodes excluded from CSE
 *   cse_expr_cost         — expression gas estimate for cross-block CSE
 *)

Theory cseDefs
Ancestors
  passTransform availExprDefs dfgDefs passSharedDefs venomEffects While

(* ===== Opcodes excluded from CSE ===== *)

(* Allocation instructions are excluded from substitution as in Python. *)
Definition cse_skip_opcode_def:
  cse_skip_opcode ASSIGN = T /\
  cse_skip_opcode PHI = T /\
  cse_skip_opcode PARAM = T /\
  cse_skip_opcode NOP = T /\
  cse_skip_opcode GAS = T /\
  cse_skip_opcode MEMTOP = T /\
  cse_skip_opcode CALLDATASIZE = T /\
  cse_skip_opcode GASLIMIT = T /\
  cse_skip_opcode ADDRESS = T /\
  cse_skip_opcode CODESIZE = T /\
  cse_skip_opcode RETURNDATASIZE = T /\
  cse_skip_opcode GASPRICE = T /\
  cse_skip_opcode ORIGIN = T /\
  cse_skip_opcode COINBASE = T /\
  cse_skip_opcode TIMESTAMP = T /\
  cse_skip_opcode NUMBER = T /\
  cse_skip_opcode PREVRANDAO = T /\
  cse_skip_opcode CHAINID = T /\
  cse_skip_opcode BASEFEE = T /\
  cse_skip_opcode BLOBBASEFEE = T /\
  cse_skip_opcode OFFSET = T /\
  cse_skip_opcode ALLOCA = T /\
  cse_skip_opcode DALLOCA = T /\
  cse_skip_opcode _ = F
End

(* ===== CSE Lookup ===== *)

Definition cse_lookup_def:
  cse_lookup (dfg : dfg_analysis) (st : avail_state) inst =
    case avail_get_source st.as_exprs (avail_key dfg st.as_reps inst) of
      NONE => NONE
    | SOME src => if src.inst_id = inst.inst_id then NONE else SOME src
End

(* Same-block variant: additionally filter for same-block sources. *)
Definition cse_lookup_same_bb_def:
  cse_lookup_same_bb (dfg : dfg_analysis) (st : avail_state)
                     (bb_inst_ids : num set) inst =
    case FLOOKUP st.as_exprs (avail_key dfg st.as_reps inst) of
      NONE => NONE
    | SOME srcs =>
        case FILTER (\s. s.inst_id <> inst.inst_id /\
                         s.inst_id IN bb_inst_ids) srcs of
          [] => NONE
        | first :: _ => SOME first
End

(* ===== Per-instruction transform ===== *)

(* IRInstruction.gas_cost at VYPER_PIN. Fork overrides add opcodes
   without repricing them. BYTE and MSTORE8 use the base EVM costs. *)
Definition cse_opcode_cost_def:
  cse_opcode_cost op args =
    case op of
      ADDRESS => 2
    | ORIGIN => 2
    | CALLER => 2
    | CALLVALUE => 2
    | CALLDATASIZE => 2
    | CODESIZE => 2
    | GASPRICE => 2
    | RETURNDATASIZE => 2
    | COINBASE => 2
    | TIMESTAMP => 2
    | NUMBER => 2
    | PREVRANDAO => 2
    | GASLIMIT => 2
    | CHAINID => 2
    | BASEFEE => 2
    | BLOBBASEFEE => 2
    | GAS => 2
    | ADD => 3
    | SUB => 3
    | LT => 3
    | GT => 3
    | SLT => 3
    | SGT => 3
    | EQ => 3
    | ISZERO => 3
    | AND => 3
    | OR => 3
    | XOR => 3
    | NOT => 3
    | BYTE => 3
    | SHL => 3
    | SHR => 3
    | SAR => 3
    | CALLDATALOAD => 3
    | CALLDATACOPY => 3
    | CODECOPY => 3
    | RETURNDATACOPY => 3
    | MLOAD => 3
    | MSTORE => 3
    | MSTORE8 => 3
    | MCOPY => 3
    | BLOBHASH => 3
    | ALLOCA => 3
    | INITIAL_FMP => 3
    | ASSIGN => 3
    | OFFSET => 3
    | ILOAD => 3
    | MUL => 5
    | Div => 5
    | SDIV => 5
    | Mod => 5
    | SMOD => 5
    | SIGNEXTEND => 5
    | SELFBALANCE => 5
    | BUMP => 6
    | ISTORE => 6
    | DLOADBYTES => 6
    | ADDMOD => 8
    | MULMOD => 8
    | DRET => 8
    | DJMP => 8
    | RET => 8
    | RETFMP => 8
    | DLOAD => 9
    | Exp => 10
    | JMP => 11
    | ASSERT_UNREACHABLE => 14
    | INVOKE => 15
    | ASSERT => 16
    | BLOCKHASH => 20
    | DALLOCA => 21
    | JNZ => 24
    | SHA3 => 30
    | TLOAD => 100
    | TSTORE => 100
    | BALANCE => 700
    | SLOAD => 2100
    | CALL => 2100
    | DELEGATECALL => 2100
    | STATICCALL => 2100
    | EXTCODESIZE => 2600
    | EXTCODECOPY => 2600
    | EXTCODEHASH => 2600
    | SSTORE => 20000
    | SELFDESTRUCT => 25000
    | CREATE => 32000
    | CREATE2 => 32000
    | LOG =>
        (case args of ExprLit topics :: _ => 375 * (w2n topics + 1) | _ => 0)
    | _ => 0n
End

Definition cse_expr_cost_def:
  (cse_expr_cost (ExprOp op args) =
    cse_opcode_cost op args + SUM (MAP cse_expr_cost args)) /\
  (cse_expr_cost _ = 0)
Termination
  WF_REL_TAC `measure avail_expr_size` >>
  rpt strip_tac >>
  Induct_on `args` >> rw[avail_expr_size_def] >>
  res_tac >> simp[]
End

Definition cse_inst_def:
  cse_inst cutoff (bb_inst_ids : num set)
           (dst : dfg_analysis # avail_state option) inst =
    case dst of (dfg, st_opt) =>
    let st = avail_unwrap st_opt in
    if cse_skip_opcode inst.inst_opcode then inst
    else if is_terminator inst.inst_opcode then inst
    else if inst.inst_opcode = INVOKE then inst
    else if avail_nonidempotent inst.inst_opcode then inst
    else
    let try_replace = \make_replacement.
      case cse_lookup dfg st inst of
        NONE => inst
      | SOME src_inst =>
          if cutoff < cse_expr_cost (mk_expr dfg inst)
          then make_replacement src_inst
          else
            case cse_lookup_same_bb dfg st bb_inst_ids inst of
              SOME bb_src => make_replacement bb_src
            | NONE => inst
    in
    case inst.inst_outputs of
      [out] =>
        try_replace (\src_inst.
          case src_inst.inst_outputs of
            [src_var] => mk_assign_inst inst (Var src_var)
          | _ => inst)
    | [] =>
        try_replace (\src_inst. mk_nop_inst inst)
    | _ => inst
End

(* ===== Function-level transform ===== *)

(* Use the analysis value at each instruction in the block. *)
Definition cse_block_transform_def:
  cse_block_transform cutoff (dfg : dfg_analysis)
                      (result : avail_state option df_state) bb =
    let bb_ids = set (MAP (\inst. inst.inst_id) bb.bb_instructions) in
    bb with bb_instructions :=
      MAPi (\idx inst.
        cse_inst cutoff bb_ids
          (dfg, df_at NONE result bb.bb_label idx) inst)
        bb.bb_instructions
End

(* Transform the function only when its analysis returns a result. *)
Definition cse_single_pass_def:
  cse_single_pass cutoff fn =
    case avail_analyze fn of
      NONE => fn
    | SOME result =>
        function_map_transform
          (cse_block_transform cutoff (dfg_build_function fn) result) fn
End

(* Python runs CSE in a loop until fixpoint.
   OWHILE returns SOME when the iteration terminates, NONE otherwise.
   Termination holds because each changed pass replaces at least one
   non-ASSIGN instruction with ASSIGN, strictly decreasing the count. *)
Definition cse_iterate_def:
  cse_iterate cutoff fn =
    OWHILE (\fn. (cse_single_pass cutoff fn).fn_blocks <> fn.fn_blocks)
           (cse_single_pass cutoff) fn
End

Definition cse_function_def:
  cse_function cutoff fn =
    case cse_iterate cutoff fn of
      SOME fn' => clear_nops_function fn'
    | NONE => clear_nops_function fn
End
