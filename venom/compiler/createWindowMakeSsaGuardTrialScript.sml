Theory createWindowMakeSsaGuardTrial
Ancestors
  createWindowTrial makeSsaDefs irSupply venomInst venomState
  venomExecSemantics venomEffects ptrDiscipline decodeAbortDefs unitShapeDefs
  contextCodegenRel o1FrameLockstep finite_map pred_set list

Definition create_guard_trial_fn_def:
  create_guard_trial_fn dest =
    mk_raw_function "entry"
      [<| bb_label := "entry";
          bb_instructions :=
            [mk_inst 1 ASSIGN [Lit 0w] ["r"];
             mk_inst 2 CREATE [Lit 0w; Lit 0w; Lit 0w] [dest];
             mk_inst 3 ASSIGN [Lit 1w] ["a"];
             mk_inst 4 ASSIGN [Lit 2w] ["b"];
             mk_inst 5 ASSERT [Var dest] [];
             mk_inst 6 STOP [] []] |>]
End

Theorem create_guard_trial_make_ssa:
  FST (make_ssa_current_fn
    <| irs_next_inst := 7; irs_next_var := 0; irs_next_label := 0;
       irs_used_inst_ids := [1;2;3;4;5;6]; irs_used_vars := ["r";"a";"b"];
       irs_used_labels := ["entry"] |>
    (create_guard_trial_fn "r")) =
  create_guard_trial_fn "formal_var_0"
Proof
  EVAL_TAC
QED

Triviality no_retpc:
  ~retpc_var (create_guard_trial_fn dest) v
Proof
  simp[retpc_var_def] >> strip_tac >>
  drule copy_phi_var_has_seed >> strip_tac >>
  gvs[create_guard_trial_fn_def, mk_raw_function_def, fn_insts_def, fn_insts_blocks_def, mk_inst_def]
QED

val code_simps = [create_guard_trial_fn_def, mk_raw_function_def,
  lookup_block_def, FIND_thm, get_instruction_def, mk_inst_def];

val decoder_simps = [pure_decode_run_def, pure_decode_opcode_def,
  operand_only_opcode_def, decode_fault_at_def, step_inst_base_opcode_eqs,
  eval_operand_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE, mk_inst_def];

Triviality trial_source_stop:
  w.vs_current_bb = "entry" /\ w.vs_inst_idx = 2 /\ lookup_var "r" w = SOME 0w ==>
  decode_stop FEMPTY entry_taint (create_guard_trial_fn "r") w
Proof
  strip_tac >>
  simp (code_simps @ [decode_stop_def, in_decode_abort_prefix_def,
    decode_abort_prefix_at_def, decode_prefix_reloc_ok_def]) >>
  conj_tac >- fs decoder_simps >>
  rpt strip_tac >>
  `lookup_var "r" t = SOME 0w` by
    (qpat_x_assum `!v. _ ==> lookup_var v t = _` (qspec_then `"r"` mp_tac) >>
     simp[SIMP_RULE bool_ss code_simps no_retpc, entry_taint_def, op_taint_def, reloc_var_val_def]) >>
  fs decoder_simps
QED

Triviality trial_target_continue:
  w.vs_current_bb = "entry" /\ w.vs_inst_idx = 2 /\
  lookup_var "formal_var_0" w = NONE ==>
  ~decode_stop G tn (create_guard_trial_fn "formal_var_0") w
Proof
  strip_tac >>
  simp (code_simps @ [decode_stop_def, in_decode_abort_prefix_def,
    decode_abort_prefix_at_def]) >>
  fs decoder_simps
QED

Triviality stopped_window_is_start:
  !advance cont fn PG s G0 tn0 tv tr tw G tn w.
    create_window_with advance cont fn PG s G0 tn0 tv tr tw G tn w ==>
    (!bb c.
       lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       get_instruction bb s.vs_inst_idx = SOME c /\
       MEM c.inst_opcode [CREATE; CREATE2] ==>
       ~cont (DRESTRICT G0 (COMPL (set c.inst_outputs)))
         (tn0 with t_var := DRESTRICT tn0.t_var (COMPL (set c.inst_outputs)))
         fn (s with vs_inst_idx := SUC s.vs_inst_idx)) ==>
    w.vs_inst_idx = SUC s.vs_inst_idx /\ ~cont G tn fn w
Proof
  ho_match_mp_tac create_window_with_ind >>
  rpt conj_tac >> rpt gen_tac >> simp[] >> metis_tac[]
QED

Triviality trial_seed_window:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 1 ==>
  create_window_with advance (\G tn fn w. ~decode_stop G tn fn w)
    (create_guard_trial_fn dest) PG s FEMPTY T0
    {dest} (read_effects CREATE) (window_write_effects CREATE) FEMPTY
    (T0 with t_var := DRESTRICT T0.t_var (COMPL {dest}))
    (s with vs_inst_idx := 2)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`advance`, `\G tn fn w. ~decode_stop G tn fn w`,
    `create_guard_trial_fn dest`, `PG`, `s`, `FEMPTY`, `T0`,
    `HD (create_guard_trial_fn dest).fn_blocks`,
    `mk_inst 2 CREATE [Lit 0w; Lit 0w; Lit 0w] [dest]`] create_window_with_start) >>
  simp code_simps
QED

Triviality trial_target_step:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 1 /\
  lookup_var "formal_var_0" s = NONE ==>
  ?G tn.
    create_window_with advance (\G tn fn w. ~decode_stop G tn fn w)
      (create_guard_trial_fn "formal_var_0") PG s FEMPTY T0
      {"formal_var_0"} (read_effects CREATE) (window_write_effects CREATE)
      G tn (update_var "a" 1w s with vs_inst_idx := 3)
Proof
  strip_tac >>
  qabbrev_tac `w = s with vs_inst_idx := 2` >>
  qabbrev_tac `t = T0 with t_var := DRESTRICT T0.t_var (COMPL {"formal_var_0"})` >>
  qabbrev_tac `fn = create_guard_trial_fn "formal_var_0"` >>
  qabbrev_tac `x = mk_inst 3 ASSIGN [Lit 1w] ["a"]` >>
  `create_window_with advance (\G tn fn w. ~decode_stop G tn fn w)
      fn PG s FEMPTY T0 {"formal_var_0"} (read_effects CREATE)
      (window_write_effects CREATE) FEMPTY t w` by
    (simp[Abbr `fn`, Abbr `w`, Abbr `t`, trial_seed_window]) >>
  `~decode_stop FEMPTY t fn w` by
    (simp[Abbr `fn`] >> irule trial_target_continue >>
     simp[Abbr `w`, lookup_var_def] >> fs[lookup_var_def]) >>
  mp_tac (Q.SPECL [`advance`, `\G tn fn w. ~decode_stop G tn fn w`,
    `fn`, `PG`, `s`, `FEMPTY`, `T0`, `{"formal_var_0"}`,
    `read_effects CREATE`, `window_write_effects CREATE`, `FEMPTY`, `t`,
    `w`, `HD fn.fn_blocks`, `x`, `update_var "a" 1w w`] create_window_with_step) >>
  impl_tac
  >- fs (code_simps @ decoder_simps @ [Abbr `fn`, Abbr `w`, Abbr `x`,
     window_dependent_def, window_write_effects_def, read_effects_def,
     write_effects_def, is_pseudo_def, is_terminator_def,
     inst_uses_def, operand_vars_def, operand_var_def, empty_effects_def]) >>
  simp[Abbr `w`, Abbr `x`, mk_inst_def, update_var_def, venom_state_component_equality] >>
  metis_tac[]
QED

Theorem make_ssa_window_continue_gap:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 1 /\
  lookup_var "r" s = SOME 0w /\ lookup_var "formal_var_0" s = NONE /\
  T0.t_var = FEMPTY |+ ("r",{}) /\
  T0.t_mem = {} /\ T0.t_stor = {} /\ T0.t_trans = {} /\ T0.t_imm = {} ==>
  (!tv tr tw G tn w.
    create_window_with advance (\G tn fn w. ~decode_stop G tn fn w)
      (create_guard_trial_fn "r") PG s FEMPTY T0 tv tr tw G tn w ==>
    w.vs_inst_idx = 2) /\
  ?G tn.
    create_window_with advance (\G tn fn w. ~decode_stop G tn fn w)
      (create_guard_trial_fn "formal_var_0") PG s FEMPTY T0
      {"formal_var_0"} (read_effects CREATE) (window_write_effects CREATE)
      G tn (update_var "a" 1w s with vs_inst_idx := 3)
Proof
  strip_tac >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `T0 with t_var := FEMPTY = entry_taint` by
        simp[entry_taint_def, taint_component_equality] >>
      `decode_stop FEMPTY entry_taint (create_guard_trial_fn "r")
          (s with vs_inst_idx := 2)` by
        (irule trial_source_stop >> fs[lookup_var_def]) >>
      drule stopped_window_is_start >>
      fs (code_simps @ [DRESTRICT_FUPDATE])) >>
  irule trial_target_step >> simp[]
QED

Triviality trial_start_reachable:
  u = vs with <| vs_prev_bb := NONE; vs_current_bb := "entry"; vs_inst_idx := 0 |> ==>
  frame_reachable_while (\G tn fn i w. ~decode_stop G tn fn w) vs
    (mk_venom_context [create_guard_trial_fn dest] (SOME "entry"))
    [] [] FEMPTY entry_taint (create_guard_trial_fn dest)
    (mk_inst 1 ASSIGN [Lit 0w] ["r"]) u
Proof
  strip_tac >> irule frame_reachable_while_entry >>
  fs (code_simps @ [mk_venom_context_def, lookup_function_def, fn_entry_label_def,
    entry_block_def, enters_block_def, eval_phis_def, phi_prefix_length_def,
    active_inst_def])
QED

Theorem create_guard_trial_reachable_seed:
  u = vs with <| vs_prev_bb := NONE; vs_current_bb := "entry"; vs_inst_idx := 0 |> /\
  s = update_var "r" 0w u with vs_inst_idx := 1 /\
  T0 = entry_taint with t_var := FEMPTY |+ ("r",{}) ==>
  frame_reachable_while (\G tn fn i w. ~decode_stop G tn fn w) vs
    (mk_venom_context [create_guard_trial_fn dest] (SOME "entry"))
    [] [] FEMPTY T0 (create_guard_trial_fn dest)
    (mk_inst 2 CREATE [Lit 0w; Lit 0w; Lit 0w] [dest]) s
Proof
  strip_tac >>
  qabbrev_tac `i = mk_inst 1 ASSIGN [Lit 0w] ["r"]` >>
  qabbrev_tac `j = mk_inst 2 CREATE [Lit 0w; Lit 0w; Lit 0w] [dest]` >>
  qabbrev_tac `f = create_guard_trial_fn dest` >>
  qabbrev_tac `ctx = mk_venom_context [f] (SOME "entry")` >>
  qabbrev_tac `t = update_var "r" 0w u` >>
  `frame_reachable_while (\G tn fn i w. ~decode_stop G tn fn w)
       vs ctx [] [] FEMPTY entry_taint f i u` by
    (simp[Abbr `ctx`, Abbr `f`, Abbr `i`, trial_start_reachable]) >>
  `~decode_stop FEMPTY entry_taint f u` by
    (simp (code_simps @ decoder_simps @ [Abbr `f`, Abbr `i`, Abbr `j`, decode_stop_def,
      in_decode_abort_prefix_def, decode_abort_prefix_at_def])) >>
  `step_prov [] FEMPTY i t = FEMPTY /\
   step_taint i u t entry_taint = T0` by
    (simp[Abbr `i`, Abbr `t`, mk_inst_def, step_prov_def, out_prov_def,
      first_prov_def, op_prov_def, set_prov_def, step_taint_def,
      mem_taint_def, new_site_bytes_def, range_bytes_def, step_writes_def,
      codegenRelTheory.source_memory_write_ranges_def, written_taint_def,
      set_var_taint_def, out_taint_def, op_taint_def, eval_operand_def,
      adopt_reset_def, imm_taint_def, store_taint_def, entry_taint_def,
      update_var_def, EXTENSION, FLOOKUP_DEF] >> metis_tac[]) >>
  mp_tac (Q.SPECL [`\G tn fn i w. ~decode_stop G tn fn w`, `vs`, `ctx`,
    `[]`, `[]`, `FEMPTY`, `entry_taint`, `f`, `i`, `j`, `u`, `t`, `0`]
    frame_reachable_while_next) >>
  impl_tac
  >- (asm_simp_tac bool_ss [] >> fs (code_simps @ decoder_simps @ [Abbr `i`, Abbr `j`, Abbr `f`, Abbr `t`,
      active_inst_def, is_terminator_def, step_inst_non_invoke, decode_stop_def,
      in_decode_abort_prefix_def, decode_abort_prefix_at_def])) >>
  `s = t with vs_inst_idx := SUC u.vs_inst_idx` by simp[] >>
  simp[]
QED

Theorem make_ssa_window_reachable_coverage_gap:
  vs.vs_vars = FEMPTY ==>
  ?s T0.
    (!dest. MEM dest ["r"; "formal_var_0"] ==>
      frame_reachable_while (\G tn fn i w. ~decode_stop G tn fn w) vs
        (mk_venom_context [create_guard_trial_fn dest] (SOME "entry"))
        [] [] FEMPTY T0 (create_guard_trial_fn dest)
        (mk_inst 2 CREATE [Lit 0w; Lit 0w; Lit 0w] [dest]) s) /\
    inst_pair FEMPTY (mk_inst 2 CREATE [Lit 0w; Lit 0w; Lit 0w] ["r"])
      (mk_inst 2 CREATE [Lit 0w; Lit 0w; Lit 0w] ["formal_var_0"]) /\
    state_rel FEMPTY s s /\ ghost_rel FEMPTY FEMPTY T0 FEMPTY T0 /\
    (!tv tr tw G tn w.
      create_window_with advance (\G tn fn w. ~decode_stop G tn fn w)
        (create_guard_trial_fn "r") [] s FEMPTY T0 tv tr tw G tn w ==>
      w.vs_inst_idx = 2) /\
    ?G tn w bb x.
      create_window_with advance (\G tn fn w. ~decode_stop G tn fn w)
        (create_guard_trial_fn "formal_var_0") [] s FEMPTY T0
        {"formal_var_0"} (read_effects CREATE) (window_write_effects CREATE)
        G tn w /\
      w.vs_inst_idx = 3 /\
      lookup_block w.vs_current_bb (create_guard_trial_fn "formal_var_0").fn_blocks = SOME bb /\
      get_instruction bb w.vs_inst_idx = SOME x /\
      x.inst_id = 4 /\ ~is_terminator x.inst_opcode /\ ~is_pseudo x.inst_opcode /\
      ~window_dependent {"formal_var_0"} (read_effects CREATE)
        (window_write_effects CREATE) x
Proof
  strip_tac >>
  qabbrev_tac `u = vs with <| vs_prev_bb := NONE; vs_current_bb := "entry";
                              vs_inst_idx := 0 |>` >>
  qabbrev_tac `s = update_var "r" 0w u with vs_inst_idx := 1` >>
  qabbrev_tac `T0 = entry_taint with t_var := FEMPTY |+ ("r",{})` >>
  qexistsl_tac [`s`, `T0`] >>
  conj_tac
  >- (rpt strip_tac >> irule create_guard_trial_reachable_seed >>
      simp[Abbr `u`, Abbr `s`, Abbr `T0`]) >>
  simp[inst_pair_def, ghost_rel_def, state_rel_def, vars_rel_def,
       vars_ghost_rel_def, mk_inst_def, op_rename_lit] >>
  mp_tac (Q.INST [`s` |-> `s`, `T0` |-> `T0`, `PG` |-> `[]`,
    `advance` |-> `advance`] make_ssa_window_continue_gap) >>
  impl_tac
  >- simp[Abbr `s`, Abbr `u`, Abbr `T0`, update_var_def, lookup_var_def, entry_taint_def, FLOOKUP_UPDATE] >>
  strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`G`, `tn`, `update_var "a" 1w s with vs_inst_idx := 3`,
    `HD (create_guard_trial_fn "formal_var_0").fn_blocks`, `mk_inst 4 ASSIGN [Lit 2w] ["b"]`] >>
  asm_simp_tac bool_ss [] >>
  simp (code_simps @ [Abbr `s`, Abbr `u`, update_var_def, is_pseudo_def,
    is_terminator_def, window_dependent_def, window_write_effects_def,
    read_effects_def, write_effects_def, inst_uses_def, operand_vars_def,
    operand_var_def, empty_effects_def])
QED
