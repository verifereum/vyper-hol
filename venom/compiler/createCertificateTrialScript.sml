Theory createCertificateTrial
Ancestors
  dftDefs venomInst venomState venomEffects finite_map words list rich_list
  venomExecSemantics venomCallOracleDefs extCallOracle callTrace e2eRequestCutDefs
  asmSem asmOptimizer vfmConstants

(* Vyper's write effects: a creation writes all but memory and
   immutables. *)
Definition window_write_effects_def:
  window_write_effects op =
    if MEM op [CREATE; CREATE2] then all_effects DIFF {Eff_MEMORY; Eff_IMMUTABLES}
    else write_effects op
End

(* DFT's block scheduler with the trial CREATE effect table. *)
Definition trial_compute_effect_deps_def:
  trial_compute_effect_deps et inst =
    let w_effs = effects_to_list (window_write_effects inst.inst_opcode) in
    let r_effs = effects_to_list (read_effects inst.inst_opcode) in
    (* Python interleaves WAR + WAW per write effect (not all WAR then all WAW).
       First-occurrence order propagates through EDA and stable child sorting. *)
    let write_deps = FLAT (MAP (\weff.
      let war = et_get_reads et weff in
      let waw = case FLOOKUP et.et_last_write weff of
                      SOME w => [w] | NONE => [] in
      war ++ waw) w_effs) in
    (* RAW from reads *)
    let raw_deps = MAP THE (FILTER IS_SOME (MAP (\reff.
      (* Python has already installed this instruction as the writer for
         write effects, so those read effects cannot add another RAW edge. *)
      if MEM reff w_effs then NONE
      else case FLOOKUP et.et_last_write reff of
        SOME writer => if writer.inst_id <> inst.inst_id
                       then SOME writer else NONE
      | NONE => NONE) r_effs)) in
    (* OrderedSet retains the first occurrence; HOL nub retains the last. *)
    let deps = nub_first (write_deps ++ raw_deps) in
    (* Update tracking state *)
    let et' = FOLDL (\acc weff.
      acc with <|
        et_last_write := acc.et_last_write |+ (weff, inst);
        (* Clear reads after write *)
        et_all_reads := acc.et_all_reads |+ (weff, [])
      |>) et w_effs in
    let et'' = FOLDL (\acc reff.
      acc with et_all_reads :=
        acc.et_all_reads |+ (reff, et_get_reads acc reff ++ [inst]))
      et' r_effs in
    (deps, et'')
End

Definition trial_build_eda_def:
  trial_build_eda block_insts =
    let non_phis = FILTER (\i. ~is_pseudo i.inst_opcode) block_insts in
    FST (FOLDL (\(acc_map, et) inst.
      let (deps, et') = trial_compute_effect_deps et inst in
      (acc_map |+ (inst.inst_id, deps), et'))
    (FEMPTY, empty_effect_track) non_phis)
End

Definition trial_dft_eda_def:
  trial_dft_eda block_insts = add_abort_run_deps block_insts (trial_build_eda block_insts)
End

Definition trial_dft_block_def:
  trial_dft_block order bb =
    let phis = FILTER (λi. is_pseudo i.inst_opcode) bb.bb_instructions in
    let eda = trial_dft_eda bb.bb_instructions in
    let offspring_map = build_offspring_map bb.bb_instructions order in
    let entries = entry_instructions bb.bb_instructions order eda in
    let scheduled = schedule_from_entries bb.bb_instructions order
                      eda offspring_map entries in
    bb with bb_instructions := phis ++ scheduled
End

Definition decode_create_block_def:
  decode_create_block op = <| bb_label := "entry"; bb_instructions :=
    [mk_inst 0 ASSIGN [Lit 64w] ["1"];
     mk_inst 1 CALLDATALOAD [Var "1"] ["t"];
     mk_inst 2 ASSIGN [Lit 96w] ["2"];
     mk_inst 3 CALLDATALOAD [Var "2"] ["o"];
     mk_inst 4 ASSIGN [Lit 0w] ["3"];
     mk_inst 5 CREATE [Var "3"; Var "o"; Var "t"] ["w"];
     mk_inst 6 op [] ["x"];
     mk_inst 7 ASSIGN [Lit 4w] ["4"];
     mk_inst 8 CALLDATALOAD [Var "4"] ["q"];
     mk_inst 9 MLOAD [Var "q"] ["v"];
     mk_inst 10 ASSIGN [Lit 1w] ["5"];
     mk_inst 11 XOR [Var "5"; Var "x"] ["z"];
     mk_inst 12 MUL [Var "z"; Var "v"] ["g"];
     mk_inst 13 ASSERT [Var "g"] [];
     mk_inst 14 ASSIGN [Lit 0w] ["6"];
     mk_inst 15 SSTORE [Var "6"; Var "w"] [];
     mk_inst 16 STOP [] []] |>
End

Theorem trial_decoder_schedule:
  MAP (λi. i.inst_id)
    (trial_dft_block [] (decode_create_block RETURNDATASIZE)).bb_instructions =
    [7; 8; 9; 0; 1; 2; 3; 4; 5; 6; 10; 11; 12; 13; 14; 15; 16]
Proof
  EVAL_TAC
QED

Definition trial_three_creates_def:
  trial_three_creates =
    let bb = decode_create_block RETURNDATASIZE in
    bb with bb_instructions :=
      TAKE 16 bb.bb_instructions ++
        [mk_inst 16 XOR [Var "v"; Lit 1w] ["value"];
         mk_inst 17 CREATE [Var "value"; Lit 0w; Lit 0w] ["b"];
         mk_inst 18 CREATE [Var "x"; Lit 0w; Lit 49153w] ["c"];
         mk_inst 19 STOP [] []]
End

Theorem trial_three_create_schedule:
  MAP (λi. i.inst_id)
    (trial_dft_block [] trial_three_creates).bb_instructions =
    [7; 8; 9; 0; 1; 2; 3; 4; 5; 6; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19]
Proof
  EVAL_TAC
QED

Theorem trial_stack_window_rewrites:
  stack_peephole_opts [AsmOp "SWAP1"; AsmOp "XOR"; AsmOp "CREATE"] =
    SOME ([AsmOp "XOR"; AsmOp "CREATE"], T)
Proof
  EVAL_TAC
QED

Theorem trial_recorded_full_create_not_exhausted:
  LENGTH s.vs_requests = k /\
  s.vs_outcomes = DROP k (MAP SND (call_trace es)) /\
  k < LENGTH (call_requests es) ==>
  request_cut k s /\ s.vs_outcomes <> []
Proof
  simp[request_cut_def, call_requests_def]
QED

(* The disjunction is supplied by a concrete certificate at the cut. *)
Theorem trial_full_outcome_selects_certificate_branch:
  s.vs_outcomes = DROP k (MAP SND (call_trace es)) /\
  ((LENGTH (call_requests es) <= k /\ terminal) \/
   (k < LENGTH (call_requests es) /\
    request_agree_except D rq (EL k (call_requests es)))) ==>
  (s.vs_outcomes = [] ==> terminal) /\
  (s.vs_outcomes <> [] ==>
    k < LENGTH (call_requests es) /\
    request_agree_except D rq (EL k (call_requests es)))
Proof
  Cases_on `k < LENGTH (call_trace es)` >>
  fs[call_requests_def, GSYM arithmeticTheory.NOT_LESS]
QED

Triviality trial_create_consumes:
  s.vs_outcomes = oc::rest /\
  inst.inst_outputs = [out] /\ w2n sz <= 2 * max_code_size ==>
  ?u. exec_create inst s v off sz salt = OK u /\
      u.vs_requests = s.vs_requests ++ [venom_create_request s v off sz salt] /\
      u.vs_outcomes = rest
Proof
  Cases_on `salt` >>
  simp[exec_create_def, consume_create_outcome_def, take_outcome_def,
       venom_create_request_def, computed_precompile_def, update_var_def,
       record_request_def, adopt_outcome_def]
QED

Theorem trial_create_request_depends_on_read:
  inst.inst_outputs = [out] /\
  s.vs_outcomes = oc::rest /\ v1 <> v2 ==>
  ?u1 u2.
    exec_create inst s v1 0w 0w NONE = OK u1 /\
    exec_create inst s v2 0w 0w NONE = OK u2 /\
    request_cut (LENGTH s.vs_requests) s /\
    EL (LENGTH s.vs_requests) u1.vs_requests <>
    EL (LENGTH s.vs_requests) u2.vs_requests
Proof
  strip_tac >>
  mp_tac (Q.INST [`v` |-> `v1`, `off` |-> `0w`, `sz` |-> `0w`,
                    `salt` |-> `NONE`] trial_create_consumes) >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`v` |-> `v2`, `off` |-> `0w`, `sz` |-> `0w`,
                    `salt` |-> `NONE`] trial_create_consumes) >> simp[] >> strip_tac >>
  simp[request_cut_def, EL_APPEND2, venom_create_request_def]
QED

Theorem trial_exhausted_create_has_no_request:
  s.vs_outcomes = [] /\ inst.inst_outputs = [out] ==>
  ?u. exec_create inst s v off sz salt = Abort ExHalt_abort u /\
      u.vs_requests = s.vs_requests
Proof
  simp[exec_create_def, halt_state_def, set_returndata_def]
QED
