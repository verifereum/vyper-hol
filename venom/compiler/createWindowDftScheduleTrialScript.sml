Theory createWindowDftScheduleTrial
Ancestors
  createWindowDftTrial dftDefs venomInst venomState gasEvents venomExecSemantics
  o1SafeUpto words finite_map dftScheduleOrder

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
