Theory createWindowMakeSsaTrial
Ancestors
  createWindowTrial makeSsaDefs makeSsaRfAssign irSupply venomInst venomState
  venomExecSemantics venomEffects ptrDiscipline finite_map pred_set list

(* The output set can retain dead versions.  Compare membership only
   at the names in use at this cursor. *)
Theorem make_ssa_window_written_names:
  (!v:string. v IN names ==> (v IN tv <=> (before_name v:string) IN tv')) /\
  (!v. v IN names /\ v NOTIN outs ==>
       after_name v = before_name v /\ after_name v NOTIN outs') /\
  (!v. v IN names /\ v IN outs ==> after_name v IN outs') ==>
  !v. v IN names ==>
    (v IN tv DIFF outs <=> after_name v IN tv' DIFF outs')
Proof
  simp[] >> metis_tac[]
QED

Theorem make_ssa_rf_window_written_names:
  rf_local_step V before_name after_name x x' /\ ALL_DISTINCT x.inst_outputs /\
  (!v. MEM v V ==> (v IN tv <=> before_name v IN tv')) ==>
  !v. MEM v V ==>
    (v IN tv DIFF set x.inst_outputs <=> after_name v IN tv' DIFF set x'.inst_outputs)
Proof
  strip_tac >>
  mp_tac (Q.INST [`names` |-> `set V`, `outs` |-> `set x.inst_outputs`,
                   `outs'` |-> `set x'.inst_outputs`] make_ssa_window_written_names) >>
  fs[rf_local_step_def, MEM_MAP] >>
  metis_tac[]
QED

Theorem make_ssa_window_step_independent:
  (!v. v IN uses ==> (v IN tv <=> version v IN tv')) /\
  uses' = IMAGE version uses /\
  (dependent tv tr tw x <=> ~DISJOINT tv uses \/ conflict) /\
  (dependent tv' tr tw x' <=> ~DISJOINT tv' uses' \/ conflict) ==>
  (dependent tv tr tw x <=> dependent tv' tr tw x')
Proof
  simp[DISJOINT_ALT] >> metis_tac[]
QED

Theorem make_ssa_window_draft_independent:
  (!v. MEM v (inst_uses x) ==> (v IN tv <=> version v IN tv')) /\
  set (inst_uses x') = IMAGE version (set (inst_uses x)) /\
  x'.inst_opcode = x.inst_opcode ==>
  (window_dependent tv tr tw x <=> window_dependent tv' tr tw x')
Proof
  strip_tac >> irule make_ssa_window_step_independent >>
  simp[window_dependent_def] >>
  qexistsl_tac [`~DISJOINT tw (read_effects x.inst_opcode UNION
                   window_write_effects x.inst_opcode) \/
                 ~DISJOINT tr (window_write_effects x.inst_opcode)`,
                `set (inst_uses x)`, `version`] >>
  simp[DISJOINT_SYM]
QED

Definition reused_output_ssa_trial_def:
  reused_output_ssa_trial dest =
    mk_raw_function "entry"
      [<| bb_label := "entry";
          bb_instructions :=
            [mk_inst 1 CREATE [Lit 0w; Lit 0w; Lit 0w] ["r"];
             mk_inst 2 ASSIGN [Lit 64w] [dest];
             mk_inst 3 MLOAD [Var dest] ["val"];
             mk_inst 4 STOP [] []] |>]
End

Theorem make_ssa_reused_output_trial:
  FST (make_ssa_current_fn
    <| irs_next_inst := 5; irs_next_var := 0; irs_next_label := 0;
       irs_used_inst_ids := [1;2;3;4]; irs_used_vars := ["r";"val"];
       irs_used_labels := ["entry"] |>
    (reused_output_ssa_trial "r")) =
  reused_output_ssa_trial "formal_var_0"
Proof
  EVAL_TAC
QED

Theorem reused_output_window_trial:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
  ?G tn.
    create_window (\g t f w. T) (reused_output_ssa_trial dest) PG s G0 tn0
      ({"r"} DIFF {dest}) (read_effects CREATE) (window_write_effects CREATE)
      G tn (update_var dest 64w s with vs_inst_idx := 2) /\
    ~window_dependent ({"r"} DIFF {dest}) (read_effects CREATE)
      (window_write_effects CREATE) (mk_inst 3 MLOAD [Var dest] ["val"]) /\
    eval_operand (Var dest) (update_var dest 64w s) = SOME 64w
Proof
  strip_tac >>
  qabbrev_tac `func = reused_output_ssa_trial dest` >>
  qabbrev_tac `g = DRESTRICT G0 (COMPL {"r"})` >>
  qabbrev_tac `t = tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"})` >>
  qabbrev_tac `w = s with vs_inst_idx := 1` >>
  `create_window (\g t f w. T) func PG s G0 tn0 {"r"}
     (read_effects CREATE) (window_write_effects CREATE) g t w` by
    (mp_tac (Q.SPECL [`\g t f w. T`, `func`, `PG`, `s`, `G0`, `tn0`,
      `HD func.fn_blocks`, `mk_inst 1 CREATE [Lit 0w; Lit 0w; Lit 0w] ["r"]`]
      (List.nth (CONJUNCTS create_window_rules, 0))) >>
     simp[Abbr `func`, Abbr `g`, Abbr `t`, Abbr `w`,
          reused_output_ssa_trial_def, mk_raw_function_def,
          lookup_block_def, FIND_thm, get_instruction_def, mk_inst_def]) >>
  qabbrev_tac `x = mk_inst 2 ASSIGN [Lit 64w] [dest]` >>
  mp_tac (Q.SPECL [`\g t f w. T`, `func`, `PG`, `s`, `G0`, `tn0`, `{"r"}`,
    `read_effects CREATE`, `window_write_effects CREATE`, `g`, `t`, `w`,
    `HD func.fn_blocks`, `x`, `update_var dest 64w w`]
    (List.nth (CONJUNCTS create_window_rules, 2))) >>
  simp[Abbr `func`, Abbr `x`, Abbr `w`, reused_output_ssa_trial_def,
    mk_raw_function_def, lookup_block_def, FIND_thm, get_instruction_def, mk_inst_def,
    window_dependent_def, window_write_effects_def, read_effects_def, write_effects_def,
    is_pseudo_def, is_terminator_def, inst_uses_def, operand_vars_def, operand_var_def,
    empty_effects_def, step_inst_base_opcode_eqs, eval_operand_def, update_var_def,
    lookup_var_def, FLOOKUP_UPDATE] >>
  Cases_on `dest = "r"` >> simp[] >> metis_tac[]
QED
