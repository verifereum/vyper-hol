(*
 * Sparse Conditional Constant Propagation — Definitions
 *
 * Follows vyper/venom/passes/sccp/ at VYPER_PIN.
 *
 * Implements the Wegman-Zadeck SCCP algorithm with worklist iteration:
 *   - Edge executability encoded in lattice (sl_targets)
 *   - PHI evaluation in edge_transfer (per-predecessor filtering)
 *   - Constant folding for 25 arithmetic operations
 *   - Branch folding (JNZ → JMP when condition known)
 *   - Assert elimination (ASSERT of nonzero → NOP)
 *
 * TOP-LEVEL:
 *   sccp_lattice              — lattice type (const vals + exec targets)
 *   sccp_df_analyze           — forward dataflow analysis
 *   sccp_inst                 — per-instruction transform
 *   sccp_function             — function-level transform (uses df_at)
 *)

Theory sccpDefs
Ancestors
  cfgDefs dfAnalyzeDefs finite_map passTransform passSharedDefs
  venomExecSemantics worklistDefs

(* ===== Constant lattice ===== *)

Datatype:
  const_val = CL_Top | CL_Const (256 word) | CL_Label string | CL_Bottom
End

Type const_lattice = ``:(string, const_val) fmap``

Definition const_meet_def:
  const_meet CL_Top y = y /\
  const_meet x CL_Top = x /\
  const_meet (CL_Const c1) (CL_Const c2) =
    (if c1 = c2 then CL_Const c1 else CL_Bottom) /\
  const_meet (CL_Label l1) (CL_Label l2) =
    (if l1 = l2 then CL_Label l1 else CL_Bottom) /\
  const_meet _ _ = CL_Bottom
End

Definition const_lookup_def:
  const_lookup (st : const_lattice) v =
    case FLOOKUP st v of NONE => CL_Top | SOME cv => cv
End

(* ===== Constant folding ===== *)

Definition const_eval_operand_def:
  const_eval_operand st (Lit w) = CL_Const w /\
  const_eval_operand st (Var v) = const_lookup st v /\
  const_eval_operand st (Label l) = CL_Label l
End

Datatype:
  eval_ops_result =
    EvalTop
  | EvalBottom
  | EvalConsts ((256 word) list)
End

Definition const_eval_ops_def:
  const_eval_ops st [] = EvalConsts [] /\
  const_eval_ops st (op::ops) =
    case const_eval_operand st op of
      CL_Bottom => EvalBottom
    | CL_Top => EvalTop
    | CL_Label _ => EvalBottom
    | CL_Const c =>
        case const_eval_ops st ops of
          EvalBottom => EvalBottom
        | EvalTop => EvalTop
        | EvalConsts cs => EvalConsts (c :: cs)
End

(* 25 arithmetic operations matching Python's ARITHMETIC_OPS (eval.py) *)
Definition const_eval_arith_def:
  const_eval_arith ADD [a; b] = SOME (word_add a b) /\
  const_eval_arith SUB [a; b] = SOME (word_sub a b) /\
  const_eval_arith MUL [a; b] = SOME (word_mul a b) /\
  const_eval_arith Div [a; b] = SOME (safe_div a b) /\
  const_eval_arith SDIV [a; b] = SOME (safe_sdiv a b) /\
  const_eval_arith Mod [a; b] = SOME (safe_mod a b) /\
  const_eval_arith SMOD [a; b] = SOME (safe_smod a b) /\
  const_eval_arith Exp [a; b] = SOME (word_exp a b) /\
  const_eval_arith EQ [a; b] = SOME (bool_to_word (a = b)) /\
  const_eval_arith LT [a; b] = SOME (bool_to_word (w2n a < w2n b)) /\
  const_eval_arith GT [a; b] = SOME (bool_to_word (w2n a > w2n b)) /\
  const_eval_arith SLT [a; b] = SOME (bool_to_word (word_lt a b)) /\
  const_eval_arith SGT [a; b] = SOME (bool_to_word (word_gt a b)) /\
  const_eval_arith OR [a; b] = SOME (word_or a b) /\
  const_eval_arith AND [a; b] = SOME (word_and a b) /\
  const_eval_arith XOR [a; b] = SOME (word_xor a b) /\
  const_eval_arith NOT [a] = SOME (word_1comp a) /\
  const_eval_arith ISZERO [a] = SOME (bool_to_word (a = 0w)) /\
  const_eval_arith SHL [n; w] = SOME (word_lsl w (w2n n)) /\
  const_eval_arith SHR [n; w] = SOME (word_lsr w (w2n n)) /\
  const_eval_arith SAR [n; w] = SOME (word_asr w (w2n n)) /\
  const_eval_arith SIGNEXTEND [n; w] = SOME (sign_extend n w) /\
  const_eval_arith ADDMOD [a; b; n] = SOME (addmod a b n) /\
  const_eval_arith MULMOD [a; b; n] = SOME (mulmod a b n) /\
  const_eval_arith BYTE [n; x] = SOME (evm_byte n x) /\
  const_eval_arith _ _ = NONE
End

Definition const_try_fold_def:
  const_try_fold op st operands =
    case const_eval_ops st operands of
      EvalBottom => CL_Bottom
    | EvalTop => CL_Top
    | EvalConsts ws =>
        case const_eval_arith op ws of
          SOME r => CL_Const r
        | NONE => CL_Bottom
End

(* Opcodes whose outputs can be constant-folded.
   Non-foldable opcodes (MLOAD, SLOAD, CALL, etc.) get BOTTOM. *)
Definition is_sccp_foldable_def:
  is_sccp_foldable ADD = T /\
  is_sccp_foldable SUB = T /\
  is_sccp_foldable MUL = T /\
  is_sccp_foldable Div = T /\
  is_sccp_foldable SDIV = T /\
  is_sccp_foldable Mod = T /\
  is_sccp_foldable SMOD = T /\
  is_sccp_foldable Exp = T /\
  is_sccp_foldable EQ = T /\
  is_sccp_foldable LT = T /\
  is_sccp_foldable GT = T /\
  is_sccp_foldable SLT = T /\
  is_sccp_foldable SGT = T /\
  is_sccp_foldable OR = T /\
  is_sccp_foldable AND = T /\
  is_sccp_foldable XOR = T /\
  is_sccp_foldable NOT = T /\
  is_sccp_foldable ISZERO = T /\
  is_sccp_foldable SHL = T /\
  is_sccp_foldable SHR = T /\
  is_sccp_foldable SAR = T /\
  is_sccp_foldable SIGNEXTEND = T /\
  is_sccp_foldable ADDMOD = T /\
  is_sccp_foldable MULMOD = T /\
  is_sccp_foldable BYTE = T /\
  is_sccp_foldable _ = F
End

(* ===== SCCP Lattice ===== *)

(* sl_executable records that an incoming edge has been taken.
   sl_targets records the outgoing edges found executable so far. *)
Datatype:
  sccp_lattice = <|
    sl_vals       : const_lattice;
    sl_executable : bool;
    sl_targets    : (string, unit) fmap
  |>
End

Definition sccp_bottom_def:
  sccp_bottom : sccp_lattice =
    <| sl_vals := FEMPTY; sl_executable := F; sl_targets := FEMPTY |>
End

Definition sccp_join_def:
  sccp_join (a : sccp_lattice) (b : sccp_lattice) =
    <| sl_vals :=
         FMAP_MAP2 (\(v,_). const_meet (const_lookup a.sl_vals v)
                                       (const_lookup b.sl_vals v))
                   (FUNION a.sl_vals b.sl_vals);
       sl_executable := (a.sl_executable \/ b.sl_executable);
       sl_targets := FUNION a.sl_targets b.sl_targets |>
End

(* ===== Per-instruction transfer ===== *)

Definition sccp_transfer_inst_def:
  sccp_transfer_inst (fn : ir_function) inst (lat : sccp_lattice) =
    if ~lat.sl_executable \/ inst.inst_opcode = PHI then lat
    else if is_terminator inst.inst_opcode then
      let targets =
        case (inst.inst_opcode, inst.inst_operands) of
          (JMP, [Label dst]) => [dst]
        | (JNZ, [cond; Label t_lbl; Label f_lbl]) =>
            (case const_eval_operand lat.sl_vals cond of
               CL_Const c => [if c <> 0w then t_lbl else f_lbl]
             | _ => [t_lbl; f_lbl])
        | (DJMP, selector :: dsts) =>
            (case const_eval_operand lat.sl_vals selector of
               CL_Label dst => [dst]
             | _ => MAP THE (FILTER IS_SOME (MAP get_label dsts)))
        | _ => [] in
      lat with sl_targets := lat.sl_targets |++ MAP (\dst. (dst, ())) targets
    else if inst.inst_outputs = [] then lat
    else if inst.inst_opcode = ASSIGN then
      (case (inst.inst_operands, inst.inst_outputs) of
         ([op], [out]) =>
           lat with sl_vals :=
             lat.sl_vals |+ (out, const_eval_operand lat.sl_vals op)
       | (_, outs) =>
           lat with sl_vals :=
             FOLDL (\l v. l |+ (v, CL_Bottom)) lat.sl_vals outs)
    else
      (case inst.inst_outputs of
         [out] =>
           if is_sccp_foldable inst.inst_opcode then
             let folded = const_try_fold inst.inst_opcode
                            lat.sl_vals inst.inst_operands in
             lat with sl_vals := lat.sl_vals |+ (out, folded)
           else
             lat with sl_vals := lat.sl_vals |+ (out, CL_Bottom)
       | outs =>
           lat with sl_vals :=
             FOLDL (\l v. l |+ (v, CL_Bottom)) lat.sl_vals outs)
End

(* ===== Edge transfer: executability filter + PHI evaluation ===== *)

(* Extract (label, operand) pairs from PHI operands:
   [Label l1, Var v1, Label l2, Var v2, ...] → [(l1, Var v1), ...] *)
Definition sccp_phi_pairs_def:
  sccp_phi_pairs [] = [] /\
  sccp_phi_pairs [_] = [] /\
  sccp_phi_pairs (Label lbl :: val_op :: rest) =
    (lbl, val_op) :: sccp_phi_pairs rest /\
  sccp_phi_pairs (_ :: _ :: rest) = sccp_phi_pairs rest
End

(* Evaluate one PHI instruction for a specific predecessor edge.
   Returns SOME (out_var, value) if this PHI has an operand from src. *)
Definition sccp_eval_phi_for_edge_def:
  sccp_eval_phi_for_edge src_lbl src_vals inst =
    case inst.inst_outputs of
      [out] =>
        let pairs = sccp_phi_pairs inst.inst_operands in
        (case FIND (\(lbl, _). lbl = src_lbl) pairs of
           SOME (_, val_op) =>
             SOME (out, const_eval_operand src_vals val_op)
         | NONE => NONE)
    | _ => NONE
End

(* Evaluate all PHIs in destination block for a specific edge.
   Updates lattice with PHI output values from src's perspective. *)
Definition sccp_eval_phis_for_edge_def:
  sccp_eval_phis_for_edge src_lbl src_vals dst_instrs lat =
    FOLDL (\lat' inst.
      if inst.inst_opcode = PHI then
        (case sccp_eval_phi_for_edge src_lbl src_vals inst of
           SOME (out, v) => lat' with sl_vals :=
             lat'.sl_vals |+ (out, v)
         | NONE => lat')
      else lat')
    lat dst_instrs
End

(* Edge transfer: if edge (src → dst) is executable, evaluate dst's
   PHIs using src's lattice values; otherwise return bottom (all TOP).
   The fn context provides access to dst's block instructions. *)
Definition sccp_edge_transfer_def:
  sccp_edge_transfer (fn : ir_function) src dst
                     (lat : sccp_lattice) =
    if FLOOKUP lat.sl_targets dst = NONE then sccp_bottom
    else
      let dst_instrs =
        case lookup_block dst fn.fn_blocks of
          NONE => []
        | SOME bb => bb.bb_instructions in
      sccp_eval_phis_for_edge src lat.sl_vals dst_instrs
        (lat with sl_targets := FEMPTY)
End

(* ===== Forward SCCP analysis ===== *)

(* Compare the finite maps extensionally at the worklist boundary. *)
Definition sccp_df_analyze_def:
  sccp_df_analyze fn =
    let entry = fn_entry_label fn in
    let entry_val = OPTION_MAP
          (\lbl. (lbl, sccp_bottom with sl_executable := T)) entry in
    let cfg = cfg_analyze fn in
    let bbs = fn.fn_blocks in
    let lbls = MAP (\bb. bb.bb_label) bbs in
    let boundary = df_boundary sccp_bottom in
    let process = \lbl st.
      let incoming = df_joined_val Forward sccp_bottom sccp_join
                       sccp_edge_transfer fn entry_val cfg st lbl in
      let instrs = case lookup_block lbl bbs of
                     NONE => []
                   | SOME bb => bb.bb_instructions in
      let (outgoing, _) = df_fold_forward (sccp_transfer_inst fn)
                            lbl instrs 0 incoming FEMPTY in
      st with ds_boundary :=
        st.ds_boundary |+ (lbl, sccp_join (boundary st lbl) outgoing) in
    let changed = \lbl old new.
      let a = boundary old lbl in
      let b = boundary new lbl in
      a.sl_executable <> b.sl_executable \/ a.sl_vals <> b.sl_vals \/
      a.sl_targets <> b.sl_targets in
    let initial = init_df_state sccp_bottom lbls in
    let queue = case entry of NONE => [] | SOME lbl => [lbl] in
    let result = SND (wl_iterate changed process (cfg_succs_of cfg)
                       queue initial) in
    df_populate_inst Forward sccp_bottom sccp_join sccp_transfer_inst
      sccp_edge_transfer fn entry_val cfg bbs lbls result
End

(* ===== Per-instruction transform ===== *)

Definition const_subst_op_def:
  const_subst_op (st : const_lattice) (Var v) =
    (case const_lookup st v of
       CL_Const c => Lit c
     | _ => Var v) /\
  const_subst_op st (Lit w) = Lit w /\
  const_subst_op st (Label l) = Label l
End

(* Python _replace_constants: substitute constants, fold branches *)
Definition sccp_inst_def:
  sccp_inst (st : const_lattice) inst =
    if inst.inst_opcode = PHI then inst
    else
    let inst' = inst with inst_operands :=
      MAP (const_subst_op st) inst.inst_operands in
    if inst'.inst_opcode = JNZ then
      (case inst'.inst_operands of
         [Lit cond; Label t_lbl; Label f_lbl] =>
           if cond <> 0w then
             inst' with <| inst_opcode := JMP;
                           inst_operands := [Label t_lbl] |>
           else
             inst' with <| inst_opcode := JMP;
                           inst_operands := [Label f_lbl] |>
       | _ => inst')
    else if inst'.inst_opcode = ASSERT \/
            inst'.inst_opcode = ASSERT_UNREACHABLE then
      (case inst'.inst_operands of
         [Lit w] => if w <> 0w then mk_nop_inst inst' else inst'
       | _ => inst')
    else inst'
End

(* Check for provably-failing assertions (compile-time error).
   Python: raises StaticAssertionException.
   Uses df_at to get per-instruction lattice values. *)
Definition sccp_has_static_assertion_failure_def:
  sccp_has_static_assertion_failure (result : sccp_lattice df_state) fn <=>
    EXISTS (\bb.
      EXISTS (\idx.
        let inst = EL idx bb.bb_instructions in
        let lat = df_at sccp_bottom result bb.bb_label idx in
        lat.sl_executable /\
        (inst.inst_opcode = ASSERT \/ inst.inst_opcode = ASSERT_UNREACHABLE) /\
        (case inst.inst_operands of
           [op] => const_eval_operand lat.sl_vals op = CL_Const 0w
         | _ => F))
        (GENLIST I (LENGTH bb.bb_instructions))) fn.fn_blocks
End

(* ===== Function-level transform ===== *)

(* Returns NONE if static assertion failure (compile error).
   Returns SOME fn' with the optimized function otherwise.
   Uses df_at per instruction: each sccp_inst gets the lattice
   value just before that instruction (pre-instruction fixpoint). *)
(* Soundness: every constant in the lattice matches the concrete state.
   Proof predicate for simulation proofs. *)
Definition const_sound_def:
  const_sound (st : const_lattice) (s : venom_state) <=>
    !v c. FLOOKUP st v = SOME (CL_Const c) ==>
      FLOOKUP s.vs_vars v = SOME c
End

Definition sccp_function_def:
  sccp_function fn =
    let result = sccp_df_analyze fn in
    if sccp_has_static_assertion_failure result fn then NONE
    else SOME
      (analysis_function_transform sccp_bottom result
        (\lat inst. [if lat.sl_executable then sccp_inst lat.sl_vals inst else inst])
        fn)
End

Definition sccp_context_def:
  sccp_context ctx =
    ctx with ctx_functions :=
      MAP (\fn. case sccp_function fn of NONE => fn | SOME fn' => fn') ctx.ctx_functions
End
