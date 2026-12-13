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
 * Uses the available expression analysis (availExprDefs) as a candidate
 * pool with root-only effect removal (overapproximation). Correctness
 * is ensured by a canon map + operand identity check that models
 * Python's object identity (`is`) in same_ops.
 *
 * TOP-LEVEL:
 *   cse_inst              — per-instruction transform (given avail + canon)
 *   cse_function          — function-level transform
 *
 * Helper (canon map):
 *   operand_producer      — follow ASSIGN chains to ultimate producer id
 *   canonical_id          — transitive canon lookup with identity fallback
 *   canonical_operand_ids — list of canonical producer ids for operands
 *   compute_canon_block   — build canon entries for one block
 *   compute_canon         — build canon map for entire function
 *
 * Helper (lookup):
 *   cse_lookup            — find ae match with operand identity check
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

(* ===== Canon Map: Operand Identity ===== *)

(* Models Python's inst_to_expr cache + object identity in same_ops.
   canon : num |-> num maps instruction IDs to their canonical
   representative — the earliest instruction computing the same
   expression with provably identical operand sources. *)

Type canon_map = ``:(num, num) fmap``

(* Follow ASSIGN chains in the DFG to find the ultimate non-ASSIGN
   producing instruction's ID. Returns NONE for literals/labels or
   if the variable has no DFG entry. visited set for termination. *)
Definition operand_producer_def:
  operand_producer (dfg : dfg_analysis) visited (Var v) =
    (if v IN visited then NONE
     else case FLOOKUP dfg.dfg_defs v of
       NONE => NONE
     | SOME inst =>
         if inst.inst_opcode = ASSIGN then
           (case inst.inst_operands of
              [op] => operand_producer dfg (v INSERT visited) op
            | _ => SOME inst.inst_id)
         else SOME inst.inst_id) /\
  operand_producer dfg visited (Lit _) = NONE /\
  operand_producer dfg visited (Label _) = NONE
Termination
  WF_REL_TAC `measure (λ(dfg, visited, op).
    CARD (FDOM dfg.dfg_defs DIFF visited))` >>
  rw[] >>
  irule pred_setTheory.CARD_PSUBSET >> conj_tac
  >- simp[pred_setTheory.FINITE_DIFF, finite_mapTheory.FDOM_FINITE]
  >> simp[pred_setTheory.PSUBSET_DEF, pred_setTheory.SUBSET_DEF,
          pred_setTheory.EXTENSION]
  >> qexists_tac `v` >> fs[finite_mapTheory.FLOOKUP_DEF]
End

(* Transitive canon lookup. If id is in the map, return its
   representative; otherwise id is its own representative. *)
Definition canonical_id_def:
  canonical_id (canon : canon_map) id =
    case FLOOKUP canon id of
      SOME rep => rep
    | NONE => id
End

(* Canonical operand producer IDs for an instruction's operands.
   Each operand is resolved to its ultimate producer via the DFG,
   then mapped through the canon map for transitive canonicalization. *)
Definition canonical_operand_ids_def:
  canonical_operand_ids (canon : canon_map) (dfg : dfg_analysis)
                        (inst : instruction) =
    MAP (\op. OPTION_MAP (canonical_id canon)
                         (operand_producer dfg {} op))
        inst.inst_operands
End

(* Check that two instructions have matching canonical operand IDs.
   This models Python's same_ops `is` check: two expressions match
   only if their sub-expression operands come from the same canonical
   producing instructions. *)
Definition operand_ids_match_def:
  operand_ids_match canon dfg inst src =
    (canonical_operand_ids canon dfg inst =
     canonical_operand_ids canon dfg src)
End

(* ===== Compute Canon Map ===== *)

(* Process one instruction: if its expression is in ae and the operand
   producers match the source's, record canon[inst.id] = canonical source.
   inst_ae is the ae state BEFORE this instruction (from df_at). *)
Definition compute_canon_inst_def:
  compute_canon_inst (dfg : dfg_analysis) (canon : canon_map)
                     (inst_ae : avail_exprs) (inst : instruction) =
    if is_pseudo inst.inst_opcode ∨
       inst.inst_opcode = ASSIGN ∨
       is_terminator inst.inst_opcode then canon
    else if LENGTH inst.inst_outputs > 1 then canon
    else
      let expr = mk_expr dfg inst in
      case avail_get_source inst_ae expr of
        NONE => canon
      | SOME src =>
          if src.inst_id = inst.inst_id then canon
          else if operand_ids_match canon dfg inst src then
            canon |+ (inst.inst_id, canonical_id canon src.inst_id)
          else canon
End

(* Process one block: fold compute_canon_inst over instructions,
   using df_at for each instruction's ae state. *)
Definition compute_canon_block_def:
  compute_canon_block (dfg : dfg_analysis)
                      (result : avail_exprs option df_state)
                      (canon : canon_map) (bb : basic_block) =
    let lbl = bb.bb_label in
    FST (FOLDL
      (\(c, idx) inst.
        let ae = avail_unwrap (df_at NONE result lbl idx) in
        (compute_canon_inst dfg c ae inst, idx + 1n))
      (canon, 0n)
      bb.bb_instructions)
End

(* Compute canon map for entire function: fold over blocks. *)
Definition compute_canon_def:
  compute_canon (dfg : dfg_analysis)
                (result : avail_exprs option df_state)
                (fn : ir_function) =
    FOLDL (compute_canon_block dfg result) FEMPTY fn.fn_blocks
End

(* ===== CSE Lookup with Operand Identity ===== *)

(* Find an ae source for inst's expression, filtered by operand identity.
   After structural ae match, verify canonical operand IDs agree. *)
Definition cse_lookup_def:
  cse_lookup (canon : canon_map) (dfg : dfg_analysis)
             (av : avail_exprs) inst =
    let expr = mk_expr dfg inst in
    case FLOOKUP av expr of
      NONE => NONE
    | SOME srcs =>
        let valid = FILTER (\s. s.inst_id <> inst.inst_id /\
                                operand_ids_match canon dfg inst s) srcs in
        case valid of
          [] => NONE
        | first :: _ => SOME (first, expr)
End

(* Same-block variant: additionally filter for same-block sources. *)
Definition cse_lookup_same_bb_def:
  cse_lookup_same_bb (canon : canon_map) (dfg : dfg_analysis)
                     (av : avail_exprs) (bb_inst_ids : num set) inst =
    let expr = mk_expr dfg inst in
    case FLOOKUP av expr of
      NONE => NONE
    | SOME srcs =>
        let same_bb = FILTER (\s. s.inst_id <> inst.inst_id /\
                                  s.inst_id IN bb_inst_ids /\
                                  operand_ids_match canon dfg inst s)
                             srcs in
        case same_bb of
          [] => NONE
        | first :: _ => SOME (first, expr)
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
  (cse_expr_cost (ExprOrigin _ e) = cse_expr_cost e) /\
  (cse_expr_cost _ = 0)
Termination
  WF_REL_TAC `measure avail_expr_size` >>
  rpt strip_tac >>
  Induct_on `args` >> rw[avail_expr_size_def] >>
  res_tac >> simp[]
End

Definition cse_inst_def:
  cse_inst cutoff (bb_inst_ids : num set) (canon : canon_map)
           (dav : dfg_analysis # avail_exprs option) inst =
    case dav of (dfg, av_opt) =>
    let av = avail_unwrap av_opt in
    if cse_skip_opcode inst.inst_opcode then inst
    else if is_terminator inst.inst_opcode then inst
    else if inst.inst_opcode = INVOKE then inst
    else if avail_nonidempotent inst.inst_opcode then inst
    else
    let try_replace = \make_replacement.
      case cse_lookup canon dfg av inst of
        NONE => inst
      | SOME (src_inst, expr) =>
          if cutoff < cse_expr_cost expr then make_replacement src_inst
          else
            case cse_lookup_same_bb canon dfg av bb_inst_ids inst of
              SOME (bb_src, _) => make_replacement bb_src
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

(* CSE block transform: MAPi + df_at with per-block bb_inst_ids context
   and the canon map for operand identity checks. *)
Definition cse_block_transform_def:
  cse_block_transform cutoff (canon : canon_map) (dfg : dfg_analysis)
                      (result : avail_exprs option df_state) bb =
    let bb_ids = set (MAP (\inst. inst.inst_id) bb.bb_instructions) in
    bb with bb_instructions :=
      MAPi (\idx inst.
        cse_inst cutoff bb_ids canon
          (dfg, df_at NONE result bb.bb_label idx) inst)
        bb.bb_instructions
End

(* Single CSE pass: analyze, compute canon, transform. *)
Definition cse_single_pass_def:
  cse_single_pass cutoff fn =
    let dfg = dfg_build_function fn in
    let result = avail_analyze fn in
    let canon = compute_canon dfg result fn in
    function_map_transform (cse_block_transform cutoff canon dfg result) fn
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
