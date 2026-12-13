Theory createWindowDftScheduleTrial
Ancestors
  createWindowDftTrial dftDefs venomInst venomState gasEvents venomExecSemantics
  o1SafeUpto words finite_map dftScheduleOrder
  list pred_set venomEffects ptrDiscipline decodeAbortDefs o1PassContract unitMemInv contextCodegenRel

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

Definition cut_block_def:
  cut_block = <| bb_label := "cut"; bb_instructions :=
    [mk_inst 0 CREATE [Lit 0w; Lit 0w; Lit 0w] ["c"];
     mk_inst 1 GAS [] ["g"];
     mk_inst 2 MLOAD [Lit 64w] ["v"];
     mk_inst 3 ADD [Var "c"; Var "g"] ["r"];
     mk_inst 4 STOP [] []] |>
End

Theorem cut_block_schedule:
  MAP (\i. i.inst_id) (trial_dft_block [] cut_block).bb_instructions =
    [2; 1; 0; 3; 4]
Proof
  EVAL_TAC
QED

Theorem stopped_cut_block_has_no_source_gas:
  s.vs_inst_idx = 0 /\ s.vs_outcomes = [] ==>
  gas_events_block fuel C name cut_block s = []
Proof
  strip_tac >>
  simp[Once gas_events_block_def, cut_block_def, get_instruction_def] >>
  simp[gas_events_step_def, step_inst_non_invoke, mk_inst_def] >>
  simp[step_inst_base_def, eval_operands_def, eval_operand_def, exec_create_def]
QED

Definition guarded_block_def:
  guarded_block = <| bb_label := "guarded"; bb_instructions :=
    [mk_inst 0 CREATE [Lit 0w; Lit 0w; Lit 0w] ["c"];
     mk_inst 1 GAS [] ["late"];
     mk_inst 2 GAS [] ["addr"];
     mk_inst 3 LT [Var "addr"; Lit 33w] ["ok"];
     mk_inst 4 ASSERT [Var "ok"] [];
     mk_inst 5 MLOAD [Var "addr"] ["v"];
     mk_inst 6 ADD [Var "late"; Var "c"] ["sum"];
     mk_inst 7 STOP [] []] |>
End

Theorem guarded_block_scheduled_gas_keys:
  MAP (\i. i.inst_id) (trial_dft_block [] guarded_block).bb_instructions =
    [2; 3; 4; 5; 0; 1; 6; 7] /\
  MAP (\i. (p,d,i.inst_id))
    (FILTER (\i. i.inst_opcode = GAS) (TAKE 5 guarded_block.bb_instructions)) =
    [(p,d,1); (p,d,2)] /\
  MAP (\i. (p,d,i.inst_id))
    (FILTER (\i. i.inst_opcode = GAS)
      (TAKE 3 (trial_dft_block [] guarded_block).bb_instructions)) =
    [(p,d,2)]
Proof
  EVAL_TAC
QED

val cut_gas_step =
  simp[Once gas_events_block_def, get_instruction_def] >>
  simp[gas_events_step_def, step_inst_non_invoke, mk_inst_def] >>
  simp[Once step_inst_base_def];

Theorem guarded_scheduled_missing_gas:
  s.vs_inst_idx = 0 /\ s.vs_outcomes = [] /\ s.vs_gas_readings = [1w] ==>
  gas_events_block fuel C name (trial_dft_block [] guarded_block) s = [(name,2)]
Proof
  strip_tac >>
  qabbrev_tac `bb = trial_dft_block [] guarded_block` >>
  `bb.bb_instructions =
      [mk_inst 2 GAS [] ["addr"];
       mk_inst 3 LT [Var "addr"; Lit 33w] ["ok"];
       mk_inst 4 ASSERT [Var "ok"] [];
       mk_inst 5 MLOAD [Var "addr"] ["v"];
       mk_inst 0 CREATE [Lit 0w; Lit 0w; Lit 0w] ["c"];
       mk_inst 1 GAS [] ["late"];
       mk_inst 6 ADD [Var "late"; Var "c"] ["sum"];
       mk_inst 7 STOP [] []]` by
    (simp[Abbr `bb`] >> EVAL_TAC) >>
  cut_gas_step >> simp[exec_gas_def, update_var_def, is_terminator_def] >>
  cut_gas_step >> simp[exec_pure2_def, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE,
                       bool_to_word_def, dimword_def, update_var_def, is_terminator_def] >>
  cut_gas_step >> simp[eval_operand_def, lookup_var_def, FLOOKUP_UPDATE, is_terminator_def] >>
  cut_gas_step >> simp[exec_read1_def, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE,
                       update_var_def, is_terminator_def] >>
  cut_gas_step >> simp[exec_create_def, eval_operands_def, eval_operand_def]
QED

Theorem old_order_blocks_cut_read_crossing:
  dft_must_order (EL 0 cut_block.bb_instructions) (EL 2 cut_block.bb_instructions) /\
  (EL 0 (trial_dft_block [] cut_block).bb_instructions).inst_id = 2 /\
  (EL 2 (trial_dft_block [] cut_block).bb_instructions).inst_id = 0
Proof
  EVAL_TAC
QED

(* O2 pass 58 in ao48 and bal48 (SELFBALANCE), and in sccp41
   (RETURNDATASIZE). The instructions use HOL's semantic operand order. *)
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

Definition decode_create_fn_def:
  decode_create_fn op =
    (mk_raw_function "entry" [decode_create_block op]) with fn_eom := SOME 32
End

Definition decode_create_state_def:
  decode_create_state j =
    let s = init_venom_state "entry" in
    s with <|
      vs_inst_idx := j;
      vs_vars := FEMPTY |+ ("1",64w) |+ ("t",0w) |+ ("2",96w) |+
        ("o",0w) |+ ("3",0w);
      vs_initial_fmp := 128w;
      vs_fmp := 128w;
      vs_alloca_next := 32;
      vs_call_ctx := s.vs_call_ctx with cc_calldata := REPLICATE 35 0w ++ [64w]
    |>
End

Theorem decode_create_schedule:
  MAP (λi. i.inst_id)
    (trial_dft_block [] (decode_create_block SELFBALANCE)).bb_instructions =
    [7; 8; 9; 0; 1; 2; 3; 4; 5; 6; 10; 11; 12; 13; 14; 15; 16] /\
  MAP (λi. i.inst_id)
    (trial_dft_block [] (decode_create_block RETURNDATASIZE)).bb_instructions =
    [7; 8; 9; 0; 1; 2; 3; 4; 5; 6; 10; 11; 12; 13; 14; 15; 16]
Proof
  EVAL_TAC
QED

val decode_trial_simps =
  [decode_create_state_def, decode_create_fn_def, decode_create_block_def,
   mk_raw_function_def, mk_inst_def, lookup_block_def, listTheory.FIND_thm, get_instruction_def,
   init_venom_state_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE];

Triviality pure_decode_run_take:
  pure_decode_run (TAKE n xs) s ==> pure_decode_run xs s
Proof
  metis_tac[pure_decode_run_append, TAKE_DROP]
QED

val decode_window_read = ``mk_inst 9 MLOAD [Var "q"] ["v"]``;

Definition decode_create_read_state_def:
  decode_create_read_state =
    update_var "q" 64w (update_var "4" 4w (decode_create_state 9))
End

Triviality decode_window_no_revert_forward:
  ~in_revert_forward (decode_create_fn op) decode_create_read_state
Proof
  simp ([decode_create_read_state_def, in_revert_forward_def, revert_forward_at_def,
         revert_forward_pair_def] @ decode_trial_simps)
QED

Triviality no_decode_with_unbound_x:
  lookup_var "x" s = NONE ==>
  ~pure_decode_run
    (mk_inst 10 ASSIGN [Lit 1w] ["5"] ::
     mk_inst 11 XOR [Var "5"; Var "x"] ["z"] :: rest) s
Proof
  simp[Once pure_decode_run_def, mk_inst_def, decode_fault_at_def,
       pure_decode_opcode_def, operand_only_opcode_def] >>
  simp[Once step_inst_base_def, eval_operand_def] >>
  simp[Once pure_decode_run_def, decode_fault_at_def,
       pure_decode_opcode_def, operand_only_opcode_def] >>
  simp[Once step_inst_base_def, exec_pure2_def, eval_operand_def,
       update_var_def, lookup_var_def, FLOOKUP_UPDATE]
QED

Triviality decode_window_no_decode_prefix:
  ~in_decode_abort_prefix (decode_create_fn op) decode_create_read_state
Proof
  simp ([decode_create_read_state_def, in_decode_abort_prefix_def,
         decode_abort_prefix_at_def] @ decode_trial_simps) >>
  rpt gen_tac >> disch_then mp_tac >>
  simp[step_inst_base_def, exec_read1_def, eval_operand_def, lookup_var_def,
       FLOOKUP_UPDATE] >> strip_tac >>
  qpat_x_assum `s' = _` SUBST_ALL_TAC >>
  disj2_tac >> qexists_tac `0w` >>
  strip_tac >> drule_then mp_tac pure_decode_run_take >>
  simp[GSYM mk_inst_def] >> irule no_decode_with_unbound_x >>
  simp[update_var_def, lookup_var_def, FLOOKUP_UPDATE]
QED

Triviality decode_create_read_fields:
  inst_mem_ranges ^decode_window_read decode_create_read_state = [(64,32)] /\
  source_memory_read_ranges ^decode_window_read decode_create_read_state = [(64,32)] /\
  source_memory_write_ranges ^decode_window_read decode_create_read_state = [] /\
  decode_create_read_state.vs_alloca_next = 32 /\
  w2n decode_create_read_state.vs_initial_fmp = 128
Proof
  EVAL_TAC >> simp[dimword_def]
QED

Theorem decode_create_read_row_fails:
  ~lowered_mem_fact 32 C (decode_create_fn op)
    ^decode_window_read decode_create_read_state /\
  ~raw_mem_ok C (decode_create_fn op) ^decode_window_read decode_create_read_state /\
  ~decode_stop G tn (decode_create_fn op) decode_create_read_state
Proof
  `~decode_read_at (decode_create_fn op)
     ^decode_window_read decode_create_read_state` by
    (simp[decode_read_at_def, mk_inst_def] >>
     metis_tac[decode_window_no_decode_prefix, in_decode_abort_prefix_def]) >>
  simp[lowered_mem_fact_def, lowered_mem_ok_def, raw_mem_ok_def,
       unitTransformDefsTheory.inst_mem_ok_in_fn_def,
       unitTransformDefsTheory.inst_mem_below_frontiers_def,
       GSYM inst_mem_ranges_def, GSYM in_revert_forward_def,
       decode_create_read_fields, decode_window_no_revert_forward,
       decode_stop_def, decode_window_no_decode_prefix]
QED

val decode_create_write = ``window_write_effects CREATE``;
val decode_create_effects =
  [window_dependent_def, window_write_effects_def,
   venomEffectsTheory.read_effects_def, venomEffectsTheory.write_effects_def,
   venomEffectsTheory.empty_effects_def, venomEffectsTheory.all_effects_def,
   inst_uses_def, operand_vars_def, operand_var_def, DISJOINT_DEF, EXTENSION,
   mk_inst_def];

Triviality decode_window_skip_leaf:
  MEM op [SELFBALANCE; RETURNDATASIZE] ==>
  window_dependent {"w"} all_effects ^decode_create_write (mk_inst 6 op [] ["x"]) /\
  all_effects UNION read_effects op = all_effects /\
  ^decode_create_write UNION window_write_effects op = ^decode_create_write
Proof
  simp[] >> strip_tac >> gvs decode_create_effects >> metis_tac[]
QED

Triviality decode_window_zero_slice:
  byte$word_slice_alt h l (0w:bytes32) = 0w
Proof
  srw_tac[wordsLib.WORD_BIT_EQ_ss][byteTheory.word_slice_alt_def]
QED

Triviality decode_window_zero_bytes:
  word_of_bytes T (a:bytes32) (REPLICATE n 0w) = 0w
Proof
  qid_spec_tac `a` >> Induct_on `n` >>
  simp[byteTheory.word_of_bytes_def, byteTheory.set_byte_def, rich_listTheory.REPLICATE,
       decode_window_zero_slice, ZERO_SHIFT]
QED

Triviality decode_window_calldata_word:
  word_of_bytes T (0w:bytes32) (REPLICATE 31 0w ++ [64w]) = 64w
Proof
  simp[GSYM SNOC_APPEND, byteTheory.word_of_bytes_SNOC, dimword_def] >>
  simp[decode_window_zero_bytes, byteTheory.set_byte_def,
       byteTheory.byte_index_def, decode_window_zero_slice, dimword_def]
QED

Triviality decode_window_cursor_steps:
  step_inst_base (mk_inst 7 ASSIGN [Lit 4w] ["4"]) (decode_create_state 7) =
    OK (update_var "4" 4w (decode_create_state 7)) /\
  step_inst_base (mk_inst 8 CALLDATALOAD [Var "4"] ["q"])
    (update_var "4" 4w (decode_create_state 8)) =
    OK (update_var "q" 64w (update_var "4" 4w (decode_create_state 8)))
Proof
  CONV_TAC (computeLib.RESTR_EVAL_CONV [``word_of_bytes``]) >>
  simp[GSYM (EVAL ``REPLICATE 31 (0w:word8) ++ [64w]``),
       decode_window_calldata_word, dimword_def]
QED

Triviality decode_create_window_path:
  MEM op [SELFBALANCE; RETURNDATASIZE] /\
  (!G tn. cont G tn (decode_create_fn op) (decode_create_state 6) /\
          cont G tn (decode_create_fn op) (decode_create_state 7) /\
          cont G tn (decode_create_fn op)
            (update_var "4" 4w (decode_create_state 8))) ==>
  ?G tn. create_window cont (decode_create_fn op) PG (decode_create_state 5)
    G0 tn0 {"w"; "x"} all_effects ^decode_create_write G tn decode_create_read_state
Proof
  strip_tac >>
  drule_then strip_assume_tac decode_window_skip_leaf >>
  `?G tn. create_window cont (decode_create_fn op) PG (decode_create_state 5)
     G0 tn0 {"w"} all_effects ^decode_create_write G tn (decode_create_state 6)` by
    (mp_tac (Q.SPECL [`cont`, `decode_create_fn op`, `PG`, `decode_create_state 5`,
      `G0`, `tn0`, `decode_create_block op`, `mk_inst 5 CREATE
        [Var "3"; Var "o"; Var "t"] ["w"]`] (cj 1 create_window_rules)) >>
     simp (read_effects_def :: decode_trial_simps) >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `?G tn. create_window cont (decode_create_fn op) PG (decode_create_state 5)
     G0 tn0 {"w"; "x"} all_effects ^decode_create_write G tn (decode_create_state 7)` by
    (drule (cj 2 create_window_rules) >>
     disch_then (qspecl_then [`decode_create_block op`, `mk_inst 6 op [] ["x"]`] mp_tac) >>
     fs[] >>
     `~is_pseudo op /\ ~is_terminator op` by (fs[] >> gvs[is_pseudo_def, is_terminator_def]) >>
     simp ([is_pseudo_def, is_terminator_def] @ decode_trial_simps) >>
     fs[INSERT_COMM, INSERT_UNION] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `create_window _ _ _ _ _ _ _ _ _ _ _ (decode_create_state 6)` (K ALL_TAC) >>
  `?G tn. create_window cont (decode_create_fn op) PG (decode_create_state 5)
     G0 tn0 {"w"; "x"} all_effects ^decode_create_write G tn
       (update_var "4" 4w (decode_create_state 8))` by
    (drule (cj 3 create_window_rules) >>
     disch_then (qspecl_then [`decode_create_block op`, `mk_inst 7 ASSIGN [Lit 4w] ["4"]`,
       `update_var "4" 4w (decode_create_state 7)`] mp_tac) >>
     simp[decode_window_cursor_steps] >>
     simp ([is_pseudo_def, is_terminator_def, pred_setTheory.DIFF_INSERT] @
       decode_create_effects @ decode_trial_simps) >>
     fs decode_trial_simps >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `create_window _ _ _ _ _ _ _ _ _ _ _ (decode_create_state 7)` (K ALL_TAC) >>
  drule (cj 3 create_window_rules) >>
  disch_then (qspecl_then [`decode_create_block op`, `mk_inst 8 CALLDATALOAD [Var "4"] ["q"]`,
    `update_var "q" 64w (update_var "4" 4w (decode_create_state 8))`] mp_tac) >>
  simp[decode_window_cursor_steps] >>
  simp ([is_pseudo_def, is_terminator_def, pred_setTheory.DIFF_INSERT,
    decode_create_read_state_def] @ decode_create_effects @ decode_trial_simps) >>
  fs decode_trial_simps >> metis_tac[]
QED

Triviality no_decode_prefix_no_stop:
  ~in_decode_abort_prefix fn w ==> ~decode_stop G tn fn w
Proof
  simp[decode_stop_def]
QED

Triviality decode_trial_path_continues:
  MEM op [SELFBALANCE; RETURNDATASIZE] ==>
  ~decode_stop G tn (decode_create_fn op) (decode_create_state 6) /\
  ~decode_stop G tn (decode_create_fn op) (decode_create_state 7) /\
  ~decode_stop G tn (decode_create_fn op) (update_var "4" 4w (decode_create_state 8))
Proof
  simp[] >> strip_tac >> rpt conj_tac >>
  irule no_decode_prefix_no_stop >>
  fs (in_decode_abort_prefix_def :: decode_trial_simps) >>
  simp[decode_abort_prefix_at_def] >>
  simp[Once pure_decode_run_def, decode_fault_at_def, pure_decode_opcode_def,
       operand_only_opcode_def] >>
  simp[Once pure_decode_run_def, decode_fault_at_def, pure_decode_opcode_def,
       operand_only_opcode_def]
QED

Triviality decode_trial_read_site:
  lookup_block decode_create_read_state.vs_current_bb
    (decode_create_fn op).fn_blocks = SOME (decode_create_block op) /\
  get_instruction (decode_create_block op) decode_create_read_state.vs_inst_idx =
    SOME ^decode_window_read /\
  ~is_terminator (^decode_window_read).inst_opcode /\
  ~is_pseudo (^decode_window_read).inst_opcode /\
  ~window_dependent {"w"; "x"} all_effects ^decode_create_write ^decode_window_read
Proof
  simp ([decode_create_read_state_def, is_terminator_def, is_pseudo_def] @
        decode_create_effects @ decode_trial_simps)
QED

Triviality decode_create_empty_gas:
  (decode_create_state 5 with vs_gas_readings := []) = decode_create_state 5
Proof
  EVAL_TAC
QED

Theorem decode_create_window_rows_fail:
  MEM op [SELFBALANCE; RETURNDATASIZE] ==>
  ~create_window_ok
    (λG tn fn i w. lowered_mem_fact 32 C fn i w)
    (λG tn fn w. T) (decode_create_fn op) PG G0 tn0 (decode_create_state 5) /\
  ~create_window_ok
    (λG tn fn i w. raw_mem_ok C fn i w /\
      (ptr_state_ok lo G tn fn i w \/ decode_stop G tn fn w))
    (λG tn fn w. ~decode_stop G tn fn w) (decode_create_fn op) PG G0 tn0
    (decode_create_state 5)
Proof
  strip_tac >> conj_tac
  >- (
    mp_tac (Q.INST [`cont` |-> `λG tn fn w. T`] decode_create_window_path) >>
    simp[] >> strip_tac >>
    strip_tac >> fs[create_window_ok_def] >>
    first_x_assum (qspecl_then [`[]`, `{"w"; "x"}`, `all_effects`,
      `^decode_create_write`, `G`, `tn`, `decode_create_read_state`,
      `decode_create_block op`, `^decode_window_read`] mp_tac) >>
    gvs[decode_trial_read_site, decode_create_read_row_fails, decode_create_empty_gas]) >>
  mp_tac (Q.INST [`cont` |-> `λG tn fn w. ~decode_stop G tn fn w`]
    decode_create_window_path) >>
  simp[decode_trial_path_continues] >> strip_tac >>
  strip_tac >> fs[create_window_ok_def] >>
  first_x_assum (qspecl_then [`[]`, `{"w"; "x"}`, `all_effects`,
    `^decode_create_write`, `G`, `tn`, `decode_create_read_state`,
    `decode_create_block op`, `^decode_window_read`] mp_tac) >>
  gvs[decode_trial_read_site, decode_create_read_row_fails, decode_create_empty_gas]
QED
