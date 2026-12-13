Theory createWindowForgetTrial
Ancestors
  createWindowTrial createWindowBranchTrial createWindowMakeSsaGuardTrial
  ptrDiscipline decodeAbortDefs venomEffects venomInst venomState venomExecSemantics
  finite_map pred_set list

Definition forget_window_vars_def:
  forget_window_vars skipped w = w with vs_vars := DRESTRICT w.vs_vars (COMPL skipped)
End

Theorem forget_window_vars_lookup:
  lookup_var v (forget_window_vars skipped w) =
    if v IN skipped then NONE else lookup_var v w
Proof
  Cases_on `v IN skipped` >> simp[forget_window_vars_def, lookup_var_def, FLOOKUP_DRESTRICT]
QED

val erase = `forget_window_vars`;
val decoder_guard = `\G tn f w. ~decode_stop G tn f w`;
val stale_shape = [create_guard_trial_fn_def, mk_raw_function_def,
  lookup_block_def, FIND_thm, get_instruction_def, mk_inst_def];

val decoder_simps = [decode_stop_def, in_decode_abort_prefix_def, decode_abort_prefix_at_def,
  pure_decode_run_def, pure_decode_opcode_def, operand_only_opcode_def, decode_fault_at_def,
  step_inst_base_opcode_eqs, eval_operand_def, update_var_def, lookup_var_def,
  FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, forget_window_vars_def, mk_inst_def];

val effects_simps = [window_dependent_def, read_effects_def, window_write_effects_def,
  write_effects_def, empty_effects_def, all_effects_def, DISJOINT_ALT,
  inst_uses_def, operand_vars_def, operand_var_def, is_terminator_def, is_pseudo_def];

Triviality erase_stale_seed:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 1 ==>
  create_window_with_forget forget_window_vars advance
    (\G tn f w. ~decode_stop G tn f w) (create_guard_trial_fn dest) PG s G0 tn0
    {dest} (read_effects CREATE) (window_write_effects CREATE)
    (DRESTRICT G0 (COMPL {dest}))
    (tn0 with t_var := DRESTRICT tn0.t_var (COMPL {dest}))
    (forget_window_vars {dest} (s with vs_inst_idx := 2))
Proof
  strip_tac >>
  mp_tac (Q.SPECL [erase, `advance`, decoder_guard, `create_guard_trial_fn dest`,
    `PG`, `s`, `G0`, `tn0`, `HD (create_guard_trial_fn dest).fn_blocks`,
    `mk_inst 2 CREATE [Lit 0w; Lit 0w; Lit 0w] [dest]`]
    create_window_with_forget_start) >>
  simp stale_shape
QED

Triviality erase_stale_decoder:
  w.vs_current_bb = "entry" /\ lookup_var dest w = NONE /\
  dest <> "a" /\ dest <> "b" ==>
  (w.vs_inst_idx = 2 \/ w.vs_inst_idx = 3) ==>
  ~decode_stop G tn (create_guard_trial_fn dest) w
Proof
  strip_tac >> strip_tac >> fs (stale_shape @ decoder_simps)
QED

Theorem forget_stale_window_steps:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 1 /\
  dest <> "a" /\ dest <> "b" ==>
  ?G tn w.
    create_window_with_forget forget_window_vars advance
      (\G tn f w. ~decode_stop G tn f w) (create_guard_trial_fn dest) PG s G0 tn0
      {dest} (read_effects CREATE) (window_write_effects CREATE) G tn w /\
    w = (update_var "a" 1w (forget_window_vars {dest} s) with vs_inst_idx := 3) /\
    lookup_var dest w = NONE /\
    ~decode_stop G tn (create_guard_trial_fn dest) w /\
    ?bb.
      lookup_block w.vs_current_bb (create_guard_trial_fn dest).fn_blocks = SOME bb /\
      get_instruction bb w.vs_inst_idx = SOME (mk_inst 4 ASSIGN [Lit 2w] ["b"]) /\
      ~window_dependent {dest} (read_effects CREATE) (window_write_effects CREATE)
        (mk_inst 4 ASSIGN [Lit 2w] ["b"])
Proof
  strip_tac >>
  qabbrev_tac `f = create_guard_trial_fn dest` >>
  qabbrev_tac `w0 = forget_window_vars {dest} (s with vs_inst_idx := 2)` >>
  qabbrev_tac `w1 = update_var "a" 1w w0` >>
  qabbrev_tac `i = mk_inst 3 ASSIGN [Lit 1w] ["a"]` >>
  qabbrev_tac `g = DRESTRICT G0 (COMPL {dest})` >>
  qabbrev_tac `t = tn0 with t_var := DRESTRICT tn0.t_var (COMPL {dest})` >>
  `lookup_var dest w0 = NONE /\ w0.vs_inst_idx = 2 /\ w0.vs_current_bb = "entry"` by
    simp[Abbr `w0`, forget_window_vars_lookup, forget_window_vars_def] >>
  `~decode_stop g t f w0` by
    (simp[Abbr `f`] >> irule erase_stale_decoder >> simp[]) >>
  qexistsl_tac [`step_prov PG g i w1`, `step_taint i w0 w1 t`,
    `w1 with vs_inst_idx := 3`] >>
  conj_tac
  >- (mp_tac (Q.SPECL [erase, `advance`, decoder_guard, `f`, `PG`, `s`, `G0`, `tn0`,
        `{dest}`, `read_effects CREATE`, `window_write_effects CREATE`, `g`, `t`, `w0`,
        `HD f.fn_blocks`, `i`, `w1`] create_window_with_forget_step) >>
      `create_window_with_forget forget_window_vars advance (\G tn f w. ~decode_stop G tn f w)
          f PG s G0 tn0 {dest} (read_effects CREATE) (window_write_effects CREATE) g t w0` by
        simp[Abbr `f`, Abbr `g`, Abbr `t`, Abbr `w0`, erase_stale_seed] >>
      asm_simp_tac bool_ss [] >>
      simp (stale_shape @ effects_simps @ [Abbr `f`, Abbr `w1`, Abbr `i`,
        step_inst_base_opcode_eqs, eval_operand_def])) >>
  `lookup_var dest (w1 with vs_inst_idx := 3) = NONE` by
    fs[Abbr `w1`, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  `w1.vs_current_bb = "entry"` by simp[Abbr `w1`, update_var_def] >>
  asm_simp_tac bool_ss [] >>
  rpt conj_tac
  >- simp[Abbr `w1`, Abbr `w0`, update_var_def, forget_window_vars_def, venom_state_component_equality]
  >- (simp[Abbr `f`] >> irule erase_stale_decoder >> simp[]) >>
  simp (stale_shape @ effects_simps @ [Abbr `f`])
QED

Theorem forget_make_ssa_stale_witness:
  u = vs with <| vs_prev_bb := NONE; vs_current_bb := "entry"; vs_inst_idx := 0 |> /\
  s = update_var "r" 0w u with vs_inst_idx := 1 /\
  tn0 = entry_taint with t_var := FEMPTY |+ ("r",{}) ==>
  !dest. MEM dest ["r"; "formal_var_0"] ==>
    frame_reachable_while (\G tn f i w. ~decode_stop G tn f w) vs
      (mk_venom_context [create_guard_trial_fn dest] (SOME "entry"))
      [] [] FEMPTY tn0 (create_guard_trial_fn dest)
      (mk_inst 2 CREATE [Lit 0w; Lit 0w; Lit 0w] [dest]) s /\
    ?G tn w.
      create_window_with_forget forget_window_vars advance
        (\G tn f w. ~decode_stop G tn f w) (create_guard_trial_fn dest) [] s FEMPTY tn0
        {dest} (read_effects CREATE) (window_write_effects CREATE) G tn w /\
      w.vs_current_bb = "entry" /\ w.vs_inst_idx = 3 /\ lookup_var dest w = NONE /\
      ~decode_stop G tn (create_guard_trial_fn dest) w
Proof
  strip_tac >> gen_tac >> strip_tac >> conj_tac
  >- (irule create_guard_trial_reachable_seed >> simp[]) >>
  mp_tac (Q.INST [`dest` |-> `dest`, `PG` |-> `[]`, `G0` |-> `FEMPTY`]
    forget_stale_window_steps) >>
  impl_tac
  >- fs[update_var_def] >>
  rpt strip_tac >> qexistsl_tac [`G`, `tn`, `w`] >>
  simp[forget_window_vars_def, update_var_def]
QED

Definition forget_trial_loop_def:
  forget_trial_loop =
    mk_raw_function "entry"
      [<|bb_label := "entry"; bb_instructions :=
           [mk_inst 1 CREATE [Lit 0w; Lit 0w; Lit 0w] ["r"];
            mk_inst 2 JMP [Label "join"] []] |>;
       <|bb_label := "join"; bb_instructions :=
           [mk_inst 3 PHI [Label "entry"; Lit 7w; Label "back"; Var "r"] ["p"];
            mk_inst 4 JMP [Label "back"] []] |>;
       <|bb_label := "back"; bb_instructions := [mk_inst 5 JMP [Label "join"] []] |>]
End

Definition forget_loop_window_def:
  forget_loop_window PG s G0 tn0 tv w <=>
    ?G tn.
      create_window_with_forget forget_window_vars branch_window_successor
        (\G tn f w. ~decode_stop G tn f w) forget_trial_loop PG s G0 tn0
        tv (read_effects CREATE) (window_write_effects CREATE) G tn w
End

val loop_shape = [forget_trial_loop_def, mk_raw_function_def, lookup_block_def,
  FIND_thm, get_instruction_def, mk_inst_def];

Triviality forget_loop_start:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
  forget_loop_window PG s G0 tn0 {"r"} (forget_window_vars {"r"} (s with vs_inst_idx := 1))
Proof
  strip_tac >> rw[forget_loop_window_def] >>
  qexistsl_tac [`DRESTRICT G0 (COMPL {"r"})`, `tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"})`] >>
  mp_tac (Q.SPECL [erase, `branch_window_successor`, decoder_guard, `forget_trial_loop`,
    `PG`, `s`, `G0`, `tn0`, `HD forget_trial_loop.fn_blocks`,
    `mk_inst 1 CREATE [Lit 0w; Lit 0w; Lit 0w] ["r"]`]
    create_window_with_forget_start) >>
  simp loop_shape
QED

Triviality forget_loop_edge:
  !PG s G0 tn0 tv w bb x l next w1 skipped.
  forget_loop_window PG s G0 tn0 tv w /\
  lookup_block w.vs_current_bb forget_trial_loop.fn_blocks = SOME bb /\
  get_instruction bb w.vs_inst_idx = SOME x /\
  x.inst_opcode = JMP /\ branch_window_successor tv x w l /\
  lookup_block l forget_trial_loop.fn_blocks = SOME next /\
  window_eval_phis tv w.vs_current_bb (jump_to l w) next.bb_instructions = OK w1 /\
  skipped = window_phi_skipped tv w.vs_current_bb next.bb_instructions ==>
  forget_loop_window PG s G0 tn0
    ((tv DIFF phi_outputs next.bb_instructions) UNION skipped)
    (forget_window_vars skipped (w1 with vs_inst_idx := phi_prefix_length next.bb_instructions))
Proof
  rpt gen_tac >> simp[forget_loop_window_def, PULL_EXISTS] >> rpt strip_tac >>
  `~decode_stop G tn forget_trial_loop w` by
    (irule branch_trial_jump_guard >> qexistsl_tac [`bb`, `x`] >> simp[]) >>
  qexistsl_tac [
    `DRESTRICT (entry_prov forget_trial_loop (jump_to l w) G) (COMPL skipped)`,
    `(entry_taint_vars forget_trial_loop (jump_to l w) tn) with
       t_var := DRESTRICT (entry_taint_vars forget_trial_loop (jump_to l w) tn).t_var
                          (COMPL skipped)`] >>
  mp_tac (Q.SPECL [erase, `branch_window_successor`, decoder_guard, `forget_trial_loop`,
    `PG`, `s`, `G0`, `tn0`, `tv`, `read_effects CREATE`, `window_write_effects CREATE`,
    `G`, `tn`, `w`, `bb`, `x`, `l`, `next`, `w1`, `skipped`,
    `entry_taint_vars forget_trial_loop (jump_to l w) tn`] create_window_with_forget_succ) >>
  asm_simp_tac bool_ss []
QED

Triviality forget_window_vars_empty:
  forget_window_vars {} w = w
Proof
  simp[forget_window_vars_def, DRESTRICT_UNIV, venom_state_component_equality]
QED

val loop_edge_simps = [branch_window_successor_def, step_inst_base_opcode_eqs,
  is_terminator_def, inst_uses_def, operand_vars_def, operand_var_def, jump_to_def,
  window_eval_phis_def, eval_one_phi_def, eval_operand_def, window_phi_dependent_def,
  resolve_phi_def, phi_outputs_def, phi_prefix_length_def, window_phi_skipped_def,
  forget_window_vars_empty, update_var_def];

fun loop_edge w bb inst l next value skipped =
  mp_tac (Q.SPECL [`PG`, `s`, `G0`, `tn0`, `{"r"}`, w,
     bb, inst, l, next, value, skipped] forget_loop_edge);

Theorem forget_trial_loop_second_phi:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
  ?first second.
    forget_loop_window PG s G0 tn0 {"r"} first /\
    first.vs_current_bb = "join" /\ first.vs_inst_idx = 1 /\
    lookup_var "p" first = SOME 7w /\ lookup_var "r" first = NONE /\
    forget_loop_window PG s G0 tn0 {"r";"p"} second /\
    second.vs_current_bb = "join" /\ second.vs_inst_idx = 1 /\
    second.vs_prev_bb = SOME "back" /\
    (!v. v IN {"r";"p"} ==> lookup_var v second = NONE)
Proof
  strip_tac >>
  qabbrev_tac `w0 = forget_window_vars {"r"} (s with vs_inst_idx := 1)` >>
  qabbrev_tac `w1 = update_var "p" 7w (jump_to "join" w0) with vs_inst_idx := 1` >>
  qabbrev_tac `w2 = jump_to "back" w1` >>
  qabbrev_tac `w3 = forget_window_vars {"p"} (jump_to "join" w2 with vs_inst_idx := 1)` >>
  `forget_loop_window PG s G0 tn0 {"r"} w0` by simp[Abbr `w0`, forget_loop_start] >>
  `w0.vs_current_bb = "entry" /\ w0.vs_inst_idx = 1` by simp[Abbr `w0`, forget_window_vars_def] >>
  `forget_loop_window PG s G0 tn0 {"r"} w1` by
    (loop_edge `w0` `EL 0 forget_trial_loop.fn_blocks` `mk_inst 2 JMP [Label "join"] []`
       `"join"` `EL 1 forget_trial_loop.fn_blocks`
       `update_var "p" 7w (jump_to "join" w0)` `{}` >>
     asm_simp_tac bool_ss [] >>
     simp (loop_shape @ loop_edge_simps @ [Abbr `w1`, INSERT_DIFF])) >>
  `w1.vs_current_bb = "join" /\ w1.vs_inst_idx = 1` by
    simp[Abbr `w1`, jump_to_def, update_var_def] >>
  `forget_loop_window PG s G0 tn0 {"r"} w2` by
    (loop_edge `w1` `EL 1 forget_trial_loop.fn_blocks` `mk_inst 4 JMP [Label "back"] []`
       `"back"` `EL 2 forget_trial_loop.fn_blocks`
       `jump_to "back" w1` `{}` >>
     asm_simp_tac bool_ss [] >>
     simp (loop_shape @ loop_edge_simps @ [Abbr `w2`, INSERT_DIFF])) >>
  `w2.vs_current_bb = "back" /\ w2.vs_inst_idx = 0` by simp[Abbr `w2`, jump_to_def] >>
  `forget_loop_window PG s G0 tn0 {"r";"p"} w3` by
    (loop_edge `w2` `EL 2 forget_trial_loop.fn_blocks` `mk_inst 5 JMP [Label "join"] []`
       `"join"` `EL 1 forget_trial_loop.fn_blocks`
       `jump_to "join" w2` `{"p"}` >>
     asm_simp_tac bool_ss [] >>
     simp (loop_shape @ loop_edge_simps @ [Abbr `w3`, INSERT_DIFF, INSERT_UNION])) >>
  qexistsl_tac [`w1`, `w3`] >>
  asm_simp_tac bool_ss [] >>
  simp[Abbr `w3`, Abbr `w2`, Abbr `w1`, Abbr `w0`, forget_window_vars_def, jump_to_def,
    lookup_var_def, update_var_def, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >>
  metis_tac[]
QED
