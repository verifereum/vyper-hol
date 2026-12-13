Theory o2DecodeAnchor
Ancestors
  decodeAbortDefs venomWf venomInst venomExecSemantics venomEffects
  arithmetic list option relation pred_set

(* A path fixes the incoming operand of each PHI. *)
Definition decode_path_inst_def:
  decode_path_inst pred inst =
    if inst.inst_opcode = PHI then
      inst with inst_operands :=
        (case OPTION_BIND pred (\l. resolve_phi l inst.inst_operands) of
           NONE => []
         | SOME op => [op])
    else inst
End

Definition decode_path_prefix_def:
  decode_path_prefix fn pred [] = [] /\
  decode_path_prefix fn pred (l::ls) =
    (case lookup_block l fn.fn_blocks of
       NONE => []
     | SOME bb => MAP (decode_path_inst pred) (FRONT bb.bb_instructions)) ++
    decode_path_prefix fn (SOME l) ls
End

Definition o2_anchor_read_opcode_def:
  o2_anchor_read_opcode op <=>
    MEM op [MLOAD; ILOAD; CALLDATALOAD; CALLDATASIZE; CODESIZE; INITIAL_FMP;
            CALLER; CALLVALUE; ADDRESS; ORIGIN; GASPRICE; GASLIMIT; COINBASE;
            TIMESTAMP; NUMBER; PREVRANDAO; CHAINID; BASEFEE; BLOBBASEFEE;
            BLOCKHASH; BLOBHASH; SELFBALANCE; RETURNDATASIZE]
End

Definition decode_read_writers_pinned_def:
  decode_read_writers_pinned code k d <=>
    ((EL d code).inst_opcode = SELFBALANCE \/
     (EL d code).inst_opcode = RETURNDATASIZE) ==>
    !i. i < d /\
        ~DISJOINT (write_effects (EL i code).inst_opcode)
                  (read_effects (EL d code).inst_opcode) ==>
        ?j u v. i < u /\ u <= j /\ j < k /\
          (EL j code).inst_opcode = ASSERT /\
          RTC (pure_dda_step code) j u /\
          MEM v (EL i code).inst_outputs /\
          MEM (Var v) (EL u code).inst_operands /\
          ~writes_between code v (SUC i) u
End

Inductive decode_path_anchored_before:
[~use:]
  (!code k p v u j.
    u <= j /\ j <= k /\ k < LENGTH code /\
    (j = k \/ (EL j code).inst_opcode = ASSERT) /\
    RTC (pure_dda_step code) j u /\
    MEM (Var v) (EL u code).inst_operands /\
    ~writes_between code v (MIN u p) (MAX u p) ==>
    decode_path_anchored_before code k p v)
[~pure:]
  (!code k p v d.
    d < MIN k p /\ d < LENGTH code /\
    pure_decode_opcode (EL d code).inst_opcode /\
    MEM v (EL d code).inst_outputs /\
    ~writes_between code v (SUC d) p /\
    (!w. MEM (Var w) (EL d code).inst_operands ==>
         decode_path_anchored_before code k d w) ==>
    decode_path_anchored_before code k p v)
[~phi:]
  (!code k p v d op.
    d < MIN k p /\ d < LENGTH code /\
    (EL d code).inst_opcode = PHI /\ (EL d code).inst_operands = [op] /\
    MEM v (EL d code).inst_outputs /\
    ~writes_between code v (SUC d) p /\
    (!w. op = Var w ==> decode_path_anchored_before code k d w) ==>
    decode_path_anchored_before code k p v)
[~read:]
  (!code k p v d.
    d < MIN k p /\ d < LENGTH code /\
    o2_anchor_read_opcode (EL d code).inst_opcode /\
    decode_read_writers_pinned code k d /\
    MEM v (EL d code).inst_outputs /\
    ~writes_between code v (SUC d) p /\
    (!w. MEM (Var w) (EL d code).inst_operands ==>
         decode_path_anchored_before code k d w) ==>
    decode_path_anchored_before code k p v)
End

Definition decode_path_window_def:
  decode_path_window code k m <=>
    k < m /\ m < LENGTH code /\
    MEM (EL k code).inst_opcode [MLOAD; ILOAD; SHA3] /\
    (EL m code).inst_opcode = ASSERT /\
    !p. k < p /\ p <= m ==>
      (pure_decode_opcode (EL p code).inst_opcode \/
       (EL p code).inst_opcode = ASSERT) /\
      !v. MEM (Var v) (EL p code).inst_operands ==>
        writes_between code v k p \/
        decode_path_anchored_before code k p v
End

Definition cse_decode_read_guard_def:
  cse_decode_read_guard code <=>
    !k m d p u v.
      read_window_anchored code k m /\
      k < p /\ p <= m /\ d < u /\ u <= p /\
      ((EL d code).inst_opcode = SELFBALANCE \/
       (EL d code).inst_opcode = RETURNDATASIZE) /\
      RTC (pure_dda_step code) p u /\
      MEM v (EL d code).inst_outputs /\
      MEM (Var v) (EL u code).inst_operands /\
      ~writes_between code v (SUC d) u ==>
      (!i. i < d ==>
        DISJOINT (write_effects (EL i code).inst_opcode)
                 (read_effects (EL d code).inst_opcode)) \/
      (?j w x. d < w /\ w <= j /\ j <= k /\
        (EL j code).inst_opcode = ASSERT /\
        RTC (pure_dda_step code) j w /\
        MEM x (EL d code).inst_outputs /\
        MEM (Var x) (EL w code).inst_operands /\
        ~writes_between code x (SUC d) w)
End

Definition decode_entry_path_to_def:
  decode_entry_path_to fn prefix lbl <=>
    fn_entry_label fn = SOME (HD (prefix ++ [lbl])) /\
    is_fn_path fn (prefix ++ [lbl])
End

Definition o2_read_window_anchored_def:
  o2_read_window_anchored fn bb k m <=>
    (?pre. decode_entry_path_to fn pre bb.bb_label) /\
    !pre. decode_entry_path_to fn pre bb.bb_label ==>
      let code = decode_path_prefix fn NONE pre in
      let pred = if pre = [] then NONE else SOME (LAST pre) in
        decode_path_window (code ++ MAP (decode_path_inst pred) bb.bb_instructions)
          (LENGTH code + k) (LENGTH code + m)
End

Definition decode_abort_prefix_at_with_def:
  decode_abort_prefix_at_with anchor fn bb (s:venom_state) <=>
    if s.vs_inst_idx < LENGTH bb.bb_instructions /\
       MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]
    then
      ?m s' out.
        anchor fn bb s.vs_inst_idx m /\
        step_inst_base (EL s.vs_inst_idx bb.bb_instructions) s = OK s' /\
        (EL s.vs_inst_idx bb.bb_instructions).inst_outputs = [out] /\
        !v. pure_decode_run
              (TAKE (m - s.vs_inst_idx)
                 (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
              (update_var out v s' with vs_inst_idx := SUC s.vs_inst_idx)
    else pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s
End

Definition in_decode_abort_prefix_with_def:
  in_decode_abort_prefix_with anchor (fn:ir_function) (s:venom_state) <=>
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
         decode_abort_prefix_at_with anchor fn bb s
End

Definition decode_read_at_with_def:
  decode_read_at_with anchor (fn:ir_function) inst (s:venom_state) <=>
    MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
         get_instruction bb s.vs_inst_idx = SOME inst /\
         decode_abort_prefix_at_with anchor fn bb s
End
