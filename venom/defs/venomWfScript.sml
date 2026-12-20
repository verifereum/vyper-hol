(*
 * Venom Well-Formedness Predicates
 *
 * Upstream: vyperlang/vyper@b7db6bb9f (sunset MSIZE, add MEMTOP, #4909)
 *
 * This theory defines structural well-formedness for Venom IR functions
 * and contexts: entry blocks, block structure, successor closure, and
 * context-level invariants.
 *)

Theory venomWf
Ancestors
  dretShapeDefs venomState

(* ==========================================================================
   PHI operand well-formedness: alternating (Label, Var) pairs.
   ========================================================================== *)

Definition phi_well_formed_def:
  phi_well_formed [] = T /\
  phi_well_formed [_] = F /\
  phi_well_formed (Label lbl :: Var v :: rest) = phi_well_formed rest /\
  phi_well_formed (_ :: _ :: rest) = F
End

Theorem phi_well_formed_var_pair:
  !ops v.
    phi_well_formed ops /\ MEM (Var v) ops ==>
    ?lbl. MEM (lbl,v) (phi_pairs ops)
Proof
  ho_match_mp_tac venomInstTheory.phi_pairs_ind >>
  rw[venomInstTheory.phi_pairs_def, phi_well_formed_def] >> gvs[] >> metis_tac[]
QED

(* ==========================================================================
   Per-instruction well-formedness (inst_wf)

   Captures the structural shape (operand count/type, output count) that
   step_inst_base requires for each opcode.  Eliminates ~60 Error branches
   due to wrong operand counts, missing outputs, or wrong operand types.

   Runtime errors (undefined operand, phi predecessor mismatch, param OOB,
   non-terminating ext_call) are NOT eliminated — those require state info.
   ========================================================================== *)

Definition inst_wf_def:
  inst_wf inst ⇔
    case inst.inst_opcode of
    (* ---- exec_pure2: 2 operands, 1 output ---- *)
    | ADD => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SUB => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | MUL => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | Div => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | Mod => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SDIV => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SMOD => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | Exp => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | EQ => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | LT => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | GT => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SLT => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SGT => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | AND => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | OR => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | XOR => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SHL => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SHR => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SAR => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SIGNEXTEND => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | BYTE => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    (* ---- exec_pure1: 1 operand, 1 output ---- *)
    | ISZERO => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | NOT => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    (* ---- exec_pure3: 3 operands, 1 output ---- *)
    | ADDMOD => LENGTH inst.inst_operands = 3 ∧ LENGTH inst.inst_outputs = 1
    | MULMOD => LENGTH inst.inst_operands = 3 ∧ LENGTH inst.inst_outputs = 1
    (* ---- exec_read0: 0 operands, 1 output ---- *)
    | CALLER => LENGTH inst.inst_outputs = 1
    | ADDRESS => LENGTH inst.inst_outputs = 1
    | CALLVALUE => LENGTH inst.inst_outputs = 1
    | GAS => LENGTH inst.inst_outputs = 1
    | ORIGIN => LENGTH inst.inst_outputs = 1
    | GASPRICE => LENGTH inst.inst_outputs = 1
    | CHAINID => LENGTH inst.inst_outputs = 1
    | COINBASE => LENGTH inst.inst_outputs = 1
    | TIMESTAMP => LENGTH inst.inst_outputs = 1
    | NUMBER => LENGTH inst.inst_outputs = 1
    | PREVRANDAO => LENGTH inst.inst_outputs = 1
    | GASLIMIT => LENGTH inst.inst_outputs = 1
    | BASEFEE => LENGTH inst.inst_outputs = 1
    | BLOBBASEFEE => LENGTH inst.inst_outputs = 1
    | CALLDATASIZE => LENGTH inst.inst_outputs = 1
    | RETURNDATASIZE => LENGTH inst.inst_outputs = 1
    | MEMTOP => LENGTH inst.inst_outputs = 1
    | CODESIZE => LENGTH inst.inst_outputs = 1
    | SELFBALANCE => LENGTH inst.inst_outputs = 1
    (* ---- exec_read1: 1 operand, 1 output ---- *)
    | MLOAD => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | SLOAD => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | TLOAD => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | ILOAD => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | DLOAD => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | BLOCKHASH => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | BLOBHASH => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | BALANCE => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | CALLDATALOAD => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | EXTCODESIZE => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | EXTCODEHASH => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    (* ---- exec_write2: 2 operands, no output ---- *)
    | MSTORE => LENGTH inst.inst_operands = 2 /\ inst.inst_outputs = []
    | MSTORE8 => LENGTH inst.inst_operands = 2 /\ inst.inst_outputs = []
    | SSTORE => LENGTH inst.inst_operands = 2 /\ inst.inst_outputs = []
    | TSTORE => LENGTH inst.inst_operands = 2 /\ inst.inst_outputs = []
    | ISTORE => LENGTH inst.inst_operands = 2 /\ inst.inst_outputs = []
    (* ---- copy/bulk ops: no output ---- *)
    | MCOPY => LENGTH inst.inst_operands = 3 /\ inst.inst_outputs = []
    | CALLDATACOPY => LENGTH inst.inst_operands = 3 /\ inst.inst_outputs = []
    | RETURNDATACOPY => LENGTH inst.inst_operands = 3 /\ inst.inst_outputs = []
    | DLOADBYTES => LENGTH inst.inst_operands = 3 /\ inst.inst_outputs = []
    | CODECOPY => LENGTH inst.inst_operands = 3 /\ inst.inst_outputs = []
    (* ---- 4 operands, no output ---- *)
    | EXTCODECOPY => LENGTH inst.inst_operands = 4 /\ inst.inst_outputs = []
    (* ---- SHA3: 2 operands, 1 output ---- *)
    | SHA3 => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    (* ---- Control flow ---- *)
    | JMP => ∃lbl. inst.inst_operands = [Label lbl] /\ inst.inst_outputs = []
    | JNZ => ∃c l1 l2. inst.inst_operands = [c; Label l1; Label l2] /\
                        inst.inst_outputs = []
    | DJMP => ∃sel label_ops.
               inst.inst_operands = sel :: label_ops ∧
               EVERY (λop. IS_SOME (get_label op)) label_ops /\
               inst.inst_outputs = []
    | RET => inst.inst_outputs = []
    | RETURN => LENGTH inst.inst_operands = 2 /\ inst.inst_outputs = []
    | REVERT => LENGTH inst.inst_operands = 2 /\ inst.inst_outputs = []
    | STOP => inst.inst_outputs = []
    | SINK => inst.inst_outputs = []
    (* ---- SSA ---- *)
    | PHI => LENGTH inst.inst_outputs = 1 ∧
             phi_well_formed inst.inst_operands
    | ASSIGN => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | NOP => inst.inst_outputs = []
    | PARAM => ∃idx. inst.inst_operands = [Lit idx] ∧
                     LENGTH inst.inst_outputs = 1
    | FMP_PARAM => (∃idx. inst.inst_operands = [Lit idx]) ∧
                         LENGTH inst.inst_outputs = 1
    | RETPC_PARAM => (∃idx. inst.inst_operands = [Lit idx]) ∧
                           LENGTH inst.inst_outputs = 1
    (* ---- Allocation and frame-memory-pointer operations ---- *)
    | ALLOCA => ∃sz. inst.inst_operands = [Lit sz] ∧
                     LENGTH inst.inst_outputs = 1
    | DALLOCA => LENGTH inst.inst_operands = 1 ∧
                 LENGTH inst.inst_outputs = 1
    | DRET => inst.inst_outputs = [] ∧ IS_SOME (parse_dret_shape inst)
    | GETFMP => inst.inst_operands = [] ∧ LENGTH inst.inst_outputs = 1
    | SETFMP => LENGTH inst.inst_operands = 1 ∧ inst.inst_outputs = []
    | RETFMP => inst.inst_operands <> [] ∧ inst.inst_outputs = []
    | INITIAL_FMP => (∃bound. inst.inst_operands = [Lit bound]) ∧
                     LENGTH inst.inst_outputs = 1
    | BUMP => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 2
    (* ---- External calls ---- *)
    | CALL => LENGTH inst.inst_operands = 7 ∧ LENGTH inst.inst_outputs = 1
    | STATICCALL => LENGTH inst.inst_operands = 6 ∧ LENGTH inst.inst_outputs = 1
    | DELEGATECALL => LENGTH inst.inst_operands = 6 ∧ LENGTH inst.inst_outputs = 1
    | CREATE => LENGTH inst.inst_operands = 3 ∧ LENGTH inst.inst_outputs = 1
    | CREATE2 => LENGTH inst.inst_operands = 4 ∧ LENGTH inst.inst_outputs = 1
    (* ---- Special ---- *)
    | OFFSET => ∃v lbl. inst.inst_operands = [Lit v; Label lbl] ∧
                        LENGTH inst.inst_outputs = 1
    | LOG => ∃tc rest. inst.inst_operands = Lit tc :: rest ∧
                       LENGTH rest = w2n tc + 2 /\ inst.inst_outputs = []
    | SELFDESTRUCT => LENGTH inst.inst_operands = 1 /\ inst.inst_outputs = []
    | INVALID => inst.inst_outputs = []
    (* ---- Assertions ---- *)
    | ASSERT => LENGTH inst.inst_operands = 1 /\ inst.inst_outputs = []
    | ASSERT_UNREACHABLE => LENGTH inst.inst_operands = 1 /\ inst.inst_outputs = []
    (* ---- INVOKE: Label + args, outputs unconstrained (matches callee return
       arity which can be 0, 1, or more - see check_venom._collect_ret_arities) ---- *)
    | INVOKE => ∃lbl args. inst.inst_operands = Label lbl :: args
End

(* Executable operand projection used by finite literal-shape checks. *)
Definition operand_lit_value_def:
  operand_lit_value (Lit w) = SOME w /\
  operand_lit_value (Var v) = NONE /\
  operand_lit_value (Label lbl) = NONE
End

(* Executable view of inst_wf.  The specification deliberately uses
 * existential witnesses for operand shapes; this equivalent view makes
 * those shapes decidable by computeLib. *)
Definition inst_wf_exec_def:
  inst_wf_exec inst ⇔
    case inst.inst_opcode of
    | ADD => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SUB => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | MUL => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | Div => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | Mod => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SDIV => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SMOD => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | Exp => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | EQ => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | LT => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | GT => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SLT => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SGT => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | AND => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | OR => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | XOR => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SHL => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SHR => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SAR => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | SIGNEXTEND => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | BYTE => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | ISZERO => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | NOT => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | ADDMOD => LENGTH inst.inst_operands = 3 ∧ LENGTH inst.inst_outputs = 1
    | MULMOD => LENGTH inst.inst_operands = 3 ∧ LENGTH inst.inst_outputs = 1
    | CALLER => LENGTH inst.inst_outputs = 1
    | ADDRESS => LENGTH inst.inst_outputs = 1
    | CALLVALUE => LENGTH inst.inst_outputs = 1
    | GAS => LENGTH inst.inst_outputs = 1
    | ORIGIN => LENGTH inst.inst_outputs = 1
    | GASPRICE => LENGTH inst.inst_outputs = 1
    | CHAINID => LENGTH inst.inst_outputs = 1
    | COINBASE => LENGTH inst.inst_outputs = 1
    | TIMESTAMP => LENGTH inst.inst_outputs = 1
    | NUMBER => LENGTH inst.inst_outputs = 1
    | PREVRANDAO => LENGTH inst.inst_outputs = 1
    | GASLIMIT => LENGTH inst.inst_outputs = 1
    | BASEFEE => LENGTH inst.inst_outputs = 1
    | BLOBBASEFEE => LENGTH inst.inst_outputs = 1
    | CALLDATASIZE => LENGTH inst.inst_outputs = 1
    | RETURNDATASIZE => LENGTH inst.inst_outputs = 1
    | MEMTOP => LENGTH inst.inst_outputs = 1
    | CODESIZE => LENGTH inst.inst_outputs = 1
    | SELFBALANCE => LENGTH inst.inst_outputs = 1
    | MLOAD => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | SLOAD => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | TLOAD => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | ILOAD => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | DLOAD => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | BLOCKHASH => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | BLOBHASH => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | BALANCE => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | CALLDATALOAD => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | EXTCODESIZE => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | EXTCODEHASH => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | MSTORE => LENGTH inst.inst_operands = 2 ∧ inst.inst_outputs = []
    | MSTORE8 => LENGTH inst.inst_operands = 2 ∧ inst.inst_outputs = []
    | SSTORE => LENGTH inst.inst_operands = 2 ∧ inst.inst_outputs = []
    | TSTORE => LENGTH inst.inst_operands = 2 ∧ inst.inst_outputs = []
    | ISTORE => LENGTH inst.inst_operands = 2 ∧ inst.inst_outputs = []
    | MCOPY => LENGTH inst.inst_operands = 3 ∧ inst.inst_outputs = []
    | CALLDATACOPY => LENGTH inst.inst_operands = 3 ∧ inst.inst_outputs = []
    | RETURNDATACOPY => LENGTH inst.inst_operands = 3 ∧ inst.inst_outputs = []
    | DLOADBYTES => LENGTH inst.inst_operands = 3 ∧ inst.inst_outputs = []
    | CODECOPY => LENGTH inst.inst_operands = 3 ∧ inst.inst_outputs = []
    | EXTCODECOPY => LENGTH inst.inst_operands = 4 ∧ inst.inst_outputs = []
    | SHA3 => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 1
    | JMP =>
        LENGTH inst.inst_operands = 1 /\
        IS_SOME (get_label (HD inst.inst_operands)) /\
        inst.inst_outputs = []
    | JNZ =>
        LENGTH inst.inst_operands = 3 /\
        IS_SOME (get_label (EL 1 inst.inst_operands)) /\
        IS_SOME (get_label (EL 2 inst.inst_operands)) /\
        inst.inst_outputs = []
    | DJMP =>
        inst.inst_operands <> [] /\
        EVERY (λop. IS_SOME (get_label op))
          (TL inst.inst_operands) /\
        inst.inst_outputs = []
    | RET => inst.inst_outputs = []
    | RETURN => LENGTH inst.inst_operands = 2 ∧ inst.inst_outputs = []
    | REVERT => LENGTH inst.inst_operands = 2 ∧ inst.inst_outputs = []
    | STOP => inst.inst_outputs = []
    | SINK => inst.inst_outputs = []
    | PHI => LENGTH inst.inst_outputs = 1 ∧ phi_well_formed inst.inst_operands
    | ASSIGN => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | NOP => inst.inst_outputs = []
    | PARAM =>
        LENGTH inst.inst_operands = 1 /\
        IS_SOME (operand_lit_value (HD inst.inst_operands)) /\
        LENGTH inst.inst_outputs = 1
    | FMP_PARAM =>
        LENGTH inst.inst_operands = 1 /\
        IS_SOME (operand_lit_value (HD inst.inst_operands)) /\
        LENGTH inst.inst_outputs = 1
    | RETPC_PARAM =>
        LENGTH inst.inst_operands = 1 /\
        IS_SOME (operand_lit_value (HD inst.inst_operands)) /\
        LENGTH inst.inst_outputs = 1
    | ALLOCA =>
        LENGTH inst.inst_operands = 1 /\
        IS_SOME (operand_lit_value (HD inst.inst_operands)) /\
        LENGTH inst.inst_outputs = 1
    | DALLOCA => LENGTH inst.inst_operands = 1 ∧ LENGTH inst.inst_outputs = 1
    | DRET => inst.inst_outputs = [] ∧ IS_SOME (parse_dret_shape inst)
    | GETFMP => inst.inst_operands = [] ∧ LENGTH inst.inst_outputs = 1
    | SETFMP => LENGTH inst.inst_operands = 1 ∧ inst.inst_outputs = []
    | RETFMP => inst.inst_operands <> [] ∧ inst.inst_outputs = []
    | INITIAL_FMP =>
        LENGTH inst.inst_operands = 1 /\
        IS_SOME (operand_lit_value (HD inst.inst_operands)) /\
        LENGTH inst.inst_outputs = 1
    | BUMP => LENGTH inst.inst_operands = 2 ∧ LENGTH inst.inst_outputs = 2
    | CALL => LENGTH inst.inst_operands = 7 ∧ LENGTH inst.inst_outputs = 1
    | STATICCALL => LENGTH inst.inst_operands = 6 ∧ LENGTH inst.inst_outputs = 1
    | DELEGATECALL => LENGTH inst.inst_operands = 6 ∧ LENGTH inst.inst_outputs = 1
    | CREATE => LENGTH inst.inst_operands = 3 ∧ LENGTH inst.inst_outputs = 1
    | CREATE2 => LENGTH inst.inst_operands = 4 ∧ LENGTH inst.inst_outputs = 1
    | OFFSET =>
        LENGTH inst.inst_operands = 2 /\
        IS_SOME (operand_lit_value (HD inst.inst_operands)) /\
        IS_SOME (get_label (EL 1 inst.inst_operands)) /\
        LENGTH inst.inst_outputs = 1
    | LOG =>
        inst.inst_operands <> [] /\
        (case operand_lit_value (HD inst.inst_operands) of
           NONE => F
         | SOME tc =>
             LENGTH (TL inst.inst_operands) = w2n tc + 2 /\
             inst.inst_outputs = [])
    | SELFDESTRUCT => LENGTH inst.inst_operands = 1 ∧ inst.inst_outputs = []
    | INVALID => inst.inst_outputs = []
    | ASSERT => LENGTH inst.inst_operands = 1 ∧ inst.inst_outputs = []
    | ASSERT_UNREACHABLE => LENGTH inst.inst_operands = 1 ∧ inst.inst_outputs = []
    | INVOKE =>
        inst.inst_operands <> [] /\
        IS_SOME (get_label (HD inst.inst_operands))
End

(* Cache the two projections for each opcode.  In particular, do not run
 * the guarded opcode-case congruence over both 101-branch definitions in
 * every case.  None of these simpsets consults the ambient simpset. *)
val inst_wf_compute_ss =
  pure_ss ++ boolSimps.BOOL_ss ++
  simpLib.rewrites [TypeBase.case_def_of ``:opcode``];

val inst_wf_opcode_projections =
  map (fn opc =>
    let
      val eq = mk_eq (``inst.inst_opcode``, opc)
      fun project def =
        DISCH eq (CONV_RULE
          (RAND_CONV (SIMP_CONV inst_wf_compute_ss [ASSUME eq]))
          (SPEC_ALL def))
    in (fst (dest_const opc), map project [inst_wf_def, inst_wf_exec_def]) end)
    (TypeBase.constructors_of ``:opcode``);

(* Only the fixed arities used by the nontrivial shape cases are needed.
 * Avoid list_ss's general length/equality search and case congruences. *)
val inst_wf_list_arity =
  map (fn tm => prove (tm,
    SIMP_TAC arith_ss [listTheory.LENGTH, listTheory.LENGTH_NIL]))
    [``(LENGTH (h::t) = 1) <=> t = []``,
     ``(LENGTH (h::t) = 2) <=> LENGTH t = 1``,
     ``(LENGTH (h::t) = 3) <=> LENGTH t = 2``,
     ``(LENGTH ([]:'a list) = 1) <=> F``,
     ``(LENGTH ([]:'a list) = 2) <=> F``,
     ``(LENGTH ([]:'a list) = 3) <=> F``];

val inst_wf_list_index =
  map (fn tm => prove (tm, SIMP_TAC list_ss []))
    [``EL 1 (h::t) = HD t``, ``EL 2 (h::t) = EL 1 t``];

val inst_wf_shape_ss =
  pure_ss ++ boolSimps.BOOL_ss ++ boolSimps.UNWIND_ss ++
  simpLib.rewrites
    (inst_wf_list_arity @ inst_wf_list_index @
     [listTheory.HD, listTheory.TL,
      listTheory.NOT_CONS_NIL, listTheory.NOT_NIL_CONS, listTheory.CONS_11,
      get_label_def, operand_lit_value_def, optionTheory.IS_SOME_DEF,
      TypeBase.case_def_of ``:'a option``,
      TypeBase.distinct_of ``:'a option``,
      TypeBase.distinct_of ``:operand``, TypeBase.one_one_of ``:operand``]);

fun inst_wf_project_tac (asl, goal) =
  let
    val eq = hd asl
    val projections =
      assoc (fst (dest_const (rhs eq))) inst_wf_opcode_projections
    val ths = map (fn th => MATCH_MP th (ASSUME eq)) projections
  in
    (CONV_TAC (LAND_CONV (REWR_CONV (hd ths)) THENC
               RAND_CONV (REWR_CONV (hd (tl ths)))) >>
     TRY REFL_TAC) (asl, goal)
  end;

val inst_wf_compute_case_tac =
  inst_wf_project_tac >>
  pop_assum kall_tac >>
  Cases_on `inst.inst_operands` >>
  ASM_SIMP_TAC inst_wf_shape_ss [] >>
  Cases_on `h` >>
  ASM_SIMP_TAC inst_wf_shape_ss [] >>
  Cases_on `t` >>
  ASM_SIMP_TAC inst_wf_shape_ss [] >>
  Cases_on `h` >>
  ASM_SIMP_TAC inst_wf_shape_ss [] >>
  Cases_on `t'` >>
  ASM_SIMP_TAC inst_wf_shape_ss [] >>
  Cases_on `h` >>
  ASM_SIMP_TAC inst_wf_shape_ss [] >>
  Cases_on `t` >>
  ASM_SIMP_TAC inst_wf_shape_ss [];

Theorem inst_wf_compute[compute]:
  inst_wf inst <=> inst_wf_exec inst
Proof
  Cases_on `inst.inst_opcode` >|
    [(* 1-5 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 6-10 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 11-15 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 16-20 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 21-25 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 26-30 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 31-35 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 36-40 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 41-45 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 46-50 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 51-55 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 56-60 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 61-65 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 66-70 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 71-75 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 76-80 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 81-85 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 86-90 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 91-95 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     (* 96-100 *) inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac, inst_wf_compute_case_tac, inst_wf_compute_case_tac,
     inst_wf_compute_case_tac] (* 101 *)
QED

Theorem inst_wf_offset_shape:
  inst_wf inst /\ inst.inst_opcode = OFFSET ==>
  ?v lbl out.
    inst.inst_operands = [Lit v; Label lbl] /\
    inst.inst_outputs = [out]
Proof
  rpt strip_tac >>
  gvs[inst_wf_def] >>
  Cases_on `inst.inst_outputs` >> gvs[] >>
  Cases_on `t` >> gvs[]
QED

(* inst_wf + inst_output = SOME out ⇒ inst_outputs = [out] *)
Theorem inst_wf_outputs_some:
  ∀inst out. inst_wf inst ∧ inst_output inst = SOME out ⇒
    inst.inst_outputs = [out]
Proof
  rw[venomInstTheory.inst_output_def] >>
  Cases_on `inst.inst_outputs` >> gvs[] >>
  Cases_on `t` >> gvs[]
QED

(* The function has an entry block (fn_blocks is non-empty). *)
Definition fn_has_entry_def:
  fn_has_entry fn <=> fn.fn_blocks <> []
End

(* A basic block is well-formed: non-empty and ends with a terminator. *)
Definition bb_well_formed_def:
  bb_well_formed bb <=>
    bb.bb_instructions <> [] /\
    is_terminator (LAST bb.bb_instructions).inst_opcode /\
    (* Terminator only at end *)
    (!i. i < LENGTH bb.bb_instructions /\
         is_terminator (EL i bb.bb_instructions).inst_opcode ==>
         i = PRE (LENGTH bb.bb_instructions)) /\
    (* PHI instructions form a prefix of the block *)
    (!i j. i < j /\ j < LENGTH bb.bb_instructions /\
           (EL j bb.bb_instructions).inst_opcode = PHI ==>
           (EL i bb.bb_instructions).inst_opcode = PHI)
End

(* bb_well_formed is preserved by mapping an opcode-preserving function
   over the instructions. *)
Theorem bb_well_formed_map_opcode_preserving:
  !f bb. (!inst. (f inst).inst_opcode = inst.inst_opcode) ==>
    bb_well_formed bb ==>
    bb_well_formed (bb with bb_instructions := MAP f bb.bb_instructions)
Proof
  rw[bb_well_formed_def] >>
  `!n. n < LENGTH bb.bb_instructions ==>
    (EL n (MAP f bb.bb_instructions)).inst_opcode =
    (EL n bb.bb_instructions).inst_opcode` by
    simp[listTheory.EL_MAP] >>
  res_tac >> fs[listTheory.LAST_MAP]
QED

(* All pseudo instructions (PHI, PARAM) form a prefix of the block.
 * Matches Vyper compiler output where PHIs and PARAMs are always emitted
 * first. Stronger than bb_well_formed's PHI-only prefix constraint.
 * Defined separately to avoid modifying bb_well_formed (which would cause
 * a 30+ minute rebuild of execEquivProofs). *)
Definition pseudos_prefix_def:
  pseudos_prefix bb <=>
    !i j. i < j /\ j < LENGTH bb.bb_instructions /\
          is_pseudo (EL j bb.bb_instructions).inst_opcode ==>
          is_pseudo (EL i bb.bb_instructions).inst_opcode
End

(* All blocks in a function have pseudos as a prefix. *)
Definition fn_pseudos_prefix_def:
  fn_pseudos_prefix fn <=>
    !bb. MEM bb fn.fn_blocks ==> pseudos_prefix bb
End

(* All successor labels of every block exist as block labels in the function. *)
Definition fn_succs_closed_def:
  fn_succs_closed fn <=>
    !bb succ.
      MEM bb fn.fn_blocks /\ MEM succ (bb_succs bb) ==>
      MEM succ (fn_labels fn)
End

(* All instruction ids across all blocks are distinct. *)
Definition fn_inst_ids_distinct_def:
  fn_inst_ids_distinct fn <=>
    ALL_DISTINCT
      (FLAT (MAP (\bb. MAP (\i. i.inst_id) bb.bb_instructions) fn.fn_blocks))
End

(* Structural well-formedness for IR functions:
 * unique labels, has entry, blocks well-formed, successor labels exist,
 * instruction ids are globally unique. *)
Definition wf_function_def:
  wf_function fn <=>
    ALL_DISTINCT (fn_labels fn) /\
    fn_has_entry fn /\
    (!bb. MEM bb fn.fn_blocks ==> bb_well_formed bb) /\
    fn_succs_closed fn /\
    fn_inst_ids_distinct fn
End

(* ==========================================================================
   SSA and instruction predicates (general IR concepts)
   ========================================================================== *)

(* SSA form: each variable is defined at most once across all instructions.
   Every output variable name appears at most once across all instruction
   output lists. This is the textbook definition: every variable has exactly
   one definition point, including multi-output instructions like INVOKE. *)
Definition ssa_form_def:
  ssa_form fn <=>
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn)))
End

(* CFG edge relation on block labels within a function. *)
Definition fn_cfg_edge_def:
  fn_cfg_edge fn a b <=>
    ?bb. MEM bb fn.fn_blocks /\ bb.bb_label = a /\ MEM b (bb_succs bb)
End

(* A block label is reachable from the entry block via CFG edges.
   Uses RTC (reflexive-transitive closure). *)
Definition fn_reachable_def:
  fn_reachable fn lbl <=>
    ?entry. fn_entry_label fn = SOME entry /\ RTC (fn_cfg_edge fn) entry lbl
End

(* A path through the function's CFG.
   Every consecutive pair (a,b) in the path is a CFG edge. *)
Definition is_fn_path_def:
  is_fn_path fn [] = T /\
  is_fn_path fn [l] = T /\
  is_fn_path fn (l1 :: l2 :: rest) =
    (fn_cfg_edge fn l1 l2 /\ is_fn_path fn (l2 :: rest))
End

(* Block d dominates block n in function fn: d is on every CFG path from
   the entry to n. *)
Definition fn_dominates_def:
  fn_dominates fn d n <=>
    fn_reachable fn n /\
    !path. is_fn_path fn path /\
           path <> [] /\
           (?entry. fn_entry_label fn = SOME entry /\ HD path = entry) /\
           LAST path = n ==>
           MEM d path
End

(* A definition available at a block endpoint.  NONE denotes the outgoing
   edge after the whole target block; SOME use_inst denotes the point just
   before an ordinary instruction.  This one helper is shared by PHI edge
   uses and ordinary uses, so the two rules cannot drift apart. *)
Definition def_available_at_def:
  def_available_at fn target_bb use_inst_opt v <=>
    ?def_bb def_inst.
      MEM def_bb fn.fn_blocks /\
      MEM def_inst def_bb.bb_instructions /\
      MEM v def_inst.inst_outputs /\
      fn_dominates fn def_bb.bb_label target_bb.bb_label /\
      (def_bb = target_bb ==>
        case use_inst_opt of
          NONE => T
        | SOME use_inst =>
            ?i j. i < j /\ j < LENGTH target_bb.bb_instructions /\
                  EL i target_bb.bb_instructions = def_inst /\
                  EL j target_bb.bb_instructions = use_inst)
End
(* PHI uses occur on named predecessor edges, unlike ordinary uses which
   occur at the instruction.  Every incoming value, including a loop-carried
   self input, must be available at its edge endpoint.  Besides availability,
   reject malformed pair shapes, duplicate edge names, and missing or extra
   predecessors. *)
Definition phi_edge_uses_wf_def:
  phi_edge_uses_wf fn bb inst <=>
    phi_well_formed inst.inst_operands /\
    ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands)) /\
    (!pred.
       fn_cfg_edge fn pred bb.bb_label <=>
       ?p. MEM p (phi_pairs inst.inst_operands) /\ FST p = pred) /\
    (!pred v.
       MEM (pred,v) (phi_pairs inst.inst_operands) ==>
       ?pred_bb.
         MEM pred_bb fn.fn_blocks /\
         pred_bb.bb_label = pred /\
         fn_cfg_edge fn pred bb.bb_label /\
         def_available_at fn pred_bb NONE v)
End
(* Every ordinary use is available immediately before its instruction; every
   PHI incoming value is available at the end of its named predecessor. *)
Definition def_dominates_uses_def:
  def_dominates_uses fn <=>
    !bb inst.
      MEM bb fn.fn_blocks /\
      MEM inst bb.bb_instructions ==>
      if inst.inst_opcode = PHI then
        phi_edge_uses_wf fn bb inst
      else
        !v. MEM (Var v) inst.inst_operands ==>
            def_available_at fn bb (SOME inst) v
End
(* Well-formed SSA: unique definitions AND definitions dominate uses.
   PHI definitions are checked on predecessor edges; ordinary same-block uses
   retain strict instruction ordering. *)
Definition wf_ssa_def:
  wf_ssa fn <=> ssa_form fn /\ def_dominates_uses fn
End

Definition writes_on_all_paths_def:
  writes_on_all_paths P fn bb use_inst_opt <=>
    !path.
      is_fn_path fn path /\ path <> [] /\
      (?entry. fn_entry_label fn = SOME entry /\ HD path = entry) /\
      LAST path = bb.bb_label ==>
      (?k w_bb w_inst.
         k < LENGTH path - 1 /\
         MEM w_bb fn.fn_blocks /\ w_bb.bb_label = EL k path /\
         MEM w_inst w_bb.bb_instructions /\
         P w_inst) \/
      (?i. i < LENGTH bb.bb_instructions /\
           P (EL i bb.bb_instructions) /\
           case use_inst_opt of
             NONE => T
           | SOME use_inst =>
               ?j. i < j /\ j < LENGTH bb.bb_instructions /\
                   EL j bb.bb_instructions = use_inst)
End

(* v is written on every CFG path from the entry to a point of bb: in an
   earlier block of the path, or in bb before the point.  The point is as in
   def_available_at: NONE is the end of bb, SOME use_inst just before
   use_inst.  Unlike def_available_at, different paths may use different
   definitions, so this holds of code that is not in SSA form.
   This is the instance of writes_on_all_paths for writes to v. *)
Definition def_on_all_paths_writes_def:
  def_on_all_paths fn bb use_inst_opt v <=>
    writes_on_all_paths (\i. MEM v i.inst_outputs) fn bb use_inst_opt
End

Theorem def_on_all_paths_def:
  def_on_all_paths fn bb use_inst_opt v <=>
    !path.
      is_fn_path fn path /\ path <> [] /\
      (?entry. fn_entry_label fn = SOME entry /\ HD path = entry) /\
      LAST path = bb.bb_label ==>
      (?k def_bb def_inst.
         k < LENGTH path - 1 /\
         MEM def_bb fn.fn_blocks /\ def_bb.bb_label = EL k path /\
         MEM def_inst def_bb.bb_instructions /\
         MEM v def_inst.inst_outputs) \/
      (?i. i < LENGTH bb.bb_instructions /\
           MEM v (EL i bb.bb_instructions).inst_outputs /\
           case use_inst_opt of
             NONE => T
           | SOME use_inst =>
               ?j. i < j /\ j < LENGTH bb.bb_instructions /\
                   EL j bb.bb_instructions = use_inst)
Proof
  simp[def_on_all_paths_writes_def, writes_on_all_paths_def]
QED

(* Definite assignment: every ordinary use, and every PHI value at the end
   of its predecessor, is written on every path from the entry.  Uses in
   unreachable blocks hold vacuously. *)
Definition fn_defs_reach_uses_def:
  fn_defs_reach_uses fn <=>
    !bb inst.
      MEM bb fn.fn_blocks /\
      MEM inst bb.bb_instructions ==>
      if inst.inst_opcode = PHI then
        !pred v pred_bb.
          MEM (pred,v) (phi_pairs inst.inst_operands) /\
          MEM pred_bb fn.fn_blocks /\ pred_bb.bb_label = pred /\
          fn_cfg_edge fn pred bb.bb_label ==>
          def_on_all_paths fn pred_bb NONE v
      else
        !v. MEM (Var v) inst.inst_operands ==>
            def_on_all_paths fn bb (SOME inst) v
End

(* Every variable a PHI reads is written by at most one instruction. *)
Definition fn_phi_operands_single_def_def:
  fn_phi_operands_single_def fn <=>
    !bb inst pred v.
      MEM bb fn.fn_blocks /\
      MEM inst bb.bb_instructions /\
      inst.inst_opcode = PHI /\
      MEM (pred,v) (phi_pairs inst.inst_operands) ==>
      LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) <= 1
End

(* Every PHI has an operand for every CFG edge into its block, so entering
   the block never fails to resolve it. *)
Definition fn_phis_cover_preds_def:
  fn_phis_cover_preds fn <=>
    !bb inst pred.
      MEM bb fn.fn_blocks /\
      MEM inst bb.bb_instructions /\
      inst.inst_opcode = PHI /\
      fn_cfg_edge fn pred bb.bb_label ==>
      ?v. MEM (pred,v) (phi_pairs inst.inst_operands)
End

(* A PHI's output has no other definition anywhere in the function, so
   re-running SSA construction never adds a second PHI for it outside its
   own block. *)
Definition fn_phi_outputs_single_def_def:
  fn_phi_outputs_single_def fn <=>
    !bb inst v.
      MEM bb fn.fn_blocks /\
      MEM inst bb.bb_instructions /\
      inst.inst_opcode = PHI /\
      MEM v inst.inst_outputs ==>
      LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) <= 1
End

(* Every PHI merges two distinct values, neither of them its own output,
   so PHI cleanup never collapses it to a copy. *)
Definition fn_phis_non_degenerate_def:
  fn_phis_non_degenerate fn <=>
    !inst out.
      MEM inst (fn_insts fn) /\
      inst.inst_opcode = PHI /\
      inst.inst_outputs = [out] ==>
      ?l1 v1 l2 v2.
        MEM (l1,v1) (phi_pairs inst.inst_operands) /\
        MEM (l2,v2) (phi_pairs inst.inst_operands) /\
        v1 <> out /\ v2 <> out /\ v1 <> v2
End

(* Check if instruction is a PHI. *)
Definition is_phi_inst_def:
  is_phi_inst inst <=> inst.inst_opcode = PHI
End

(* No generated split-block label collides with existing labels. *)
Definition split_labels_fresh_def:
  split_labels_fresh name_fn func ⇔
    ∀p t. ¬MEM (name_fn p t) (fn_labels func)
End

(* ==========================================================================
   Context well-formedness
   ========================================================================== *)

(* Function names in the context are distinct. *)
Definition ctx_distinct_fn_names_def:
  ctx_distinct_fn_names ctx <=> ALL_DISTINCT (ctx_fn_names ctx)
End

(* The context has an entry function that names a real function. *)
Definition ctx_has_entry_def:
  ctx_has_entry ctx <=>
    ?entry_name. ctx.ctx_entry = SOME entry_name /\
       MEM entry_name (ctx_fn_names ctx)
End

(* Well-formed context. *)
Definition ctx_wf_def:
  ctx_wf ctx <=> ctx_distinct_fn_names ctx /\ ctx_has_entry ctx
End

(* All instruction ids across all functions in the context are distinct.
   Matches Python: inst_id is a global counter across the whole module. *)
Definition ctx_inst_ids_distinct_def:
  ctx_inst_ids_distinct ctx ⇔
    ALL_DISTINCT
      (FLAT (MAP (λfn.
        FLAT (MAP (λbb. MAP (λi. i.inst_id) bb.bb_instructions)
          fn.fn_blocks)) ctx.ctx_functions))
End

(* Every INVOKE instruction's first operand is a Label naming a
 * function in the context. *)
Definition wf_invoke_targets_def:
  wf_invoke_targets ctx <=>
    (!func inst.
       MEM func ctx.ctx_functions /\
       MEM inst (fn_insts func) /\
       inst.inst_opcode = INVOKE ==>
       ?lbl rest. inst.inst_operands = Label lbl :: rest /\
                  MEM lbl (ctx_fn_names ctx))
End

(* ==========================================================================
   Whole-function inst_wf: every instruction in the function is well-formed.
   ========================================================================== *)

Definition fn_inst_wf_def:
  fn_inst_wf fn ⇔
    ∀bb inst.
      MEM bb fn.fn_blocks ∧
      MEM inst bb.bb_instructions ==>
      inst_wf inst
End

(* ==========================================================================
   Composed venom_wf — single precondition for high-level theorems.

   Level 1 (syntactic/structural): eliminates ~60 structural Error branches
   from step_inst_base.  No analysis required.
   ========================================================================== *)

Definition venom_wf_def:
  venom_wf ctx ⇔
    ctx_wf ctx ∧
    wf_invoke_targets ctx ∧
    ctx_inst_ids_distinct ctx ∧
    (∀fn. MEM fn ctx.ctx_functions ==>
          wf_function fn ∧ fn_inst_wf fn)
End

(* ==========================================================================
   Executable views of finite well-formedness quantifiers.
   ========================================================================== *)

Theorem bb_well_formed_compute[compute]:
  bb_well_formed bb <=>
    bb.bb_instructions <> [] /\
    is_terminator (LAST bb.bb_instructions).inst_opcode /\
    EVERY
      (λi. is_terminator (EL i bb.bb_instructions).inst_opcode ==>
           i = PRE (LENGTH bb.bb_instructions))
      (GENLIST I (LENGTH bb.bb_instructions)) /\
    EVERY
      (λj. (EL j bb.bb_instructions).inst_opcode = PHI ==>
           EVERY
             (λi. (EL i bb.bb_instructions).inst_opcode = PHI)
             (GENLIST I j))
      (GENLIST I (LENGTH bb.bb_instructions))
Proof
  simp[bb_well_formed_def, listTheory.EVERY_GENLIST] >>
  metis_tac[]
QED

Theorem fn_succs_closed_compute[compute]:
  fn_succs_closed fn <=>
    EVERY (λbb. EVERY (λsucc. MEM succ (fn_labels fn)) (bb_succs bb))
      fn.fn_blocks
Proof
  simp[fn_succs_closed_def, listTheory.EVERY_MEM] >>
  metis_tac[]
QED

Theorem wf_function_compute[compute]:
  wf_function fn <=>
    ALL_DISTINCT (fn_labels fn) /\
    fn_has_entry fn /\
    EVERY bb_well_formed fn.fn_blocks /\
    fn_succs_closed fn /\
    fn_inst_ids_distinct fn
Proof
  simp[wf_function_def, listTheory.EVERY_MEM]
QED

Theorem ctx_has_entry_compute[compute]:
  ctx_has_entry ctx <=>
    case ctx.ctx_entry of
      NONE => F
    | SOME entry_name => MEM entry_name (ctx_fn_names ctx)
Proof
  Cases_on `ctx.ctx_entry` >> simp[ctx_has_entry_def]
QED

Triviality invoke_target_shape_case:
  ((?lbl rest. ops = Label lbl::rest /\ MEM lbl labels) <=>
   ops <> [] /\
   case get_label (HD ops) of
     NONE => F
   | SOME lbl => MEM lbl labels)
Proof
  Cases_on `ops` >> simp[] >>
  Cases_on `h` >> simp[get_label_def]
QED

Theorem wf_invoke_targets_compute[compute]:
  wf_invoke_targets ctx <=>
    EVERY
      (λfunc.
        EVERY
          (λinst. inst.inst_opcode = INVOKE ==>
             inst.inst_operands <> [] /\
             case get_label (HD inst.inst_operands) of
               NONE => F
             | SOME lbl => MEM lbl (ctx_fn_names ctx))
          (fn_insts func))
      ctx.ctx_functions
Proof
  simp[wf_invoke_targets_def, listTheory.EVERY_MEM,
       invoke_target_shape_case] >>
  metis_tac[]
QED

Theorem fn_inst_wf_compute[compute]:
  fn_inst_wf fn <=>
    EVERY (λbb. EVERY inst_wf bb.bb_instructions) fn.fn_blocks
Proof
  simp[fn_inst_wf_def, listTheory.EVERY_MEM] >>
  metis_tac[]
QED

Theorem venom_wf_compute[compute]:
  venom_wf ctx <=>
    ctx_wf ctx /\
    wf_invoke_targets ctx /\
    ctx_inst_ids_distinct ctx /\
    EVERY (λfn. wf_function fn /\ fn_inst_wf fn) ctx.ctx_functions
Proof
  simp[venom_wf_def, listTheory.EVERY_MEM]
QED
