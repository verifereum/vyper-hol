Theory createWindowCfgTrial
Ancestors
  createWindowTrial simplifyCfgDefs simplifyCfgCompute venomInst venomState venomExecSemantics
  venomEffects ptrDiscipline finite_map pred_set list

Definition cfg_trial_create_def:
  cfg_trial_create = mk_inst 1 CREATE [Lit 0w; Lit 0w; Lit 0w] ["r"]
End

Definition cfg_trial_tail_def:
  cfg_trial_tail =
    [mk_inst 5 MLOAD [Lit 64w] ["val"]; mk_inst 6 STOP [] []]
End

Definition cfg_trial_source_def:
  cfg_trial_source term hops phis =
    mk_raw_function "entry"
      ([<| bb_label := "entry"; bb_instructions := [cfg_trial_create; term] |>] ++
       hops ++
       [<| bb_label := "join"; bb_instructions := phis ++ cfg_trial_tail |>])
End

Definition cfg_trial_merged_def:
  cfg_trial_merged prefix =
    mk_raw_function "entry"
      [<| bb_label := "entry";
          bb_instructions := cfg_trial_create :: (prefix ++ cfg_trial_tail) |>]
End

Definition cfg_trial_jump_def:
  cfg_trial_jump = mk_inst 2 JMP [Label "join"] []
End

Definition cfg_trial_equal_jnz_def:
  cfg_trial_equal_jnz = mk_inst 2 JNZ [Var "r"; Label "join"; Label "join"] []
End

Definition cfg_trial_phi_def:
  cfg_trial_phi = mk_inst 4 PHI [Label "entry"; Var "r"] ["p"]
End

Definition cfg_trial_assign_def:
  cfg_trial_assign = mk_inst 4 ASSIGN [Var "r"] ["p"]
End

Definition cfg_trial_diamond_term_def:
  cfg_trial_diamond_term = mk_inst 2 JNZ [Var "r"; Label "hop"; Label "join"] []
End

Definition cfg_trial_hop_def:
  cfg_trial_hop =
    <| bb_label := "hop"; bb_instructions := [mk_inst 3 JMP [Label "join"] []] |>
End

Theorem simplify_cfg_trial_outputs:
  simplify_cfg_fn (cfg_trial_source cfg_trial_jump [] []) = cfg_trial_merged [] /\
  simplify_cfg_fn (cfg_trial_source cfg_trial_equal_jnz [] []) = cfg_trial_merged [] /\
  simplify_cfg_fn (cfg_trial_source cfg_trial_jump [] [cfg_trial_phi]) =
    cfg_trial_merged [cfg_trial_assign] /\
  simplify_cfg_fn (cfg_trial_source cfg_trial_diamond_term [cfg_trial_hop] []) =
    cfg_trial_merged []
Proof
  conj_tac >- EVAL_TAC >>
  conj_tac >- EVAL_TAC >>
  conj_tac >- EVAL_TAC >>
  EVAL_TAC
QED

Theorem cfg_trial_sole_successors:
  sole_successor cfg_trial_jump "join" /\ sole_successor cfg_trial_equal_jnz "join" /\
  canon_jnz_inst cfg_trial_equal_jnz = cfg_trial_jump /\
  ~(?l. sole_successor cfg_trial_diamond_term l)
Proof
  simp[sole_successor_def, canon_jnz_inst_def, cfg_trial_jump_def, cfg_trial_equal_jnz_def,
       cfg_trial_diamond_term_def, mk_inst_def]
QED

Theorem cfg_window_enter_nonphi_with:
  create_window_with advance cont fn PG s G0 tn0 tv tr tw G tn w /\ cont G tn fn w /\
  lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb w.vs_inst_idx = SOME x /\ advance tv x w l /\
  lookup_block l fn.fn_blocks = SOME next /\
  next.bb_instructions = h::xs /\ h.inst_opcode <> PHI ==>
  create_window_with advance cont fn PG s G0 tn0 tv tr tw G tn (jump_to l w)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`advance`, `cont`, `fn`, `PG`, `s`, `G0`, `tn0`, `tv`, `tr`, `tw`,
    `G`, `tn`, `w`, `bb`, `x`, `l`, `next`, `jump_to l w`, `{}:string set`, `tn`]
    (List.nth (CONJUNCTS create_window_with_rules, 3))) >>
  simp[window_eval_phis_def, phi_prefix_length_def, phi_outputs_def, window_phi_skipped_def,
       entry_prov_def, entry_taint_vars_def, phis_prov_def, phis_taint_def, jump_to_def,
       DRESTRICT_UNIV]
QED

val cfg_window_enter_nonphi =
  REWRITE_RULE [GSYM create_window_def]
    (BETA_RULE (Q.INST [`advance` |-> `\tv x w l. sole_successor x l`] cfg_window_enter_nonphi_with));

Triviality cfg_trial_start:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME cfg_trial_create ==>
  create_window cont fn PG s G0 tn0 {"r"} (read_effects CREATE)
    (window_write_effects CREATE) (DRESTRICT G0 (COMPL {"r"}))
    (tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"}))
    (s with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`cont`, `fn`, `PG`, `s`, `G0`, `tn0`, `bb`, `cfg_trial_create`]
    (List.nth (CONJUNCTS create_window_rules, 0))) >>
  fs[cfg_trial_create_def, mk_inst_def]
QED

Theorem cfg_trial_merge_window:
  (term = cfg_trial_jump \/ term = cfg_trial_equal_jnz) /\
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
  create_window (\g t f w. T) (cfg_trial_source term [] []) PG s G0 tn0
    {"r"} (read_effects CREATE) (window_write_effects CREATE)
    (DRESTRICT G0 (COMPL {"r"})) (tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"}))
    (jump_to "join" s) /\
  create_window (\g t f w. T) (simplify_cfg_fn (cfg_trial_source term [] [])) PG s G0 tn0
    {"r"} (read_effects CREATE) (window_write_effects CREATE)
    (DRESTRICT G0 (COMPL {"r"})) (tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"}))
    (s with vs_inst_idx := 1)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `sole_successor term "join"` by metis_tac[cfg_trial_sole_successors] >>
  conj_tac
  >- (qabbrev_tac `fn = cfg_trial_source term [] []` >>
      `create_window (\g t f w. T) fn PG s G0 tn0 {"r"} (read_effects CREATE)
        (window_write_effects CREATE) (DRESTRICT G0 (COMPL {"r"}))
        (tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"}))
        (s with vs_inst_idx := 1)` by
        (mp_tac (Q.INST [`cont` |-> `\g t f w. T`, `bb` |-> `HD fn.fn_blocks`]
           cfg_trial_start) >>
         simp[Abbr `fn`, cfg_trial_source_def, mk_raw_function_def, lookup_block_def,
              FIND_thm, get_instruction_def]) >>
      mp_tac (Q.INST [`cont` |-> `\g t f w. T`, `w` |-> `s with vs_inst_idx := 1`,
        `tv` |-> `{"r"}`, `tr` |-> `read_effects CREATE`, `tw` |-> `window_write_effects CREATE`,
        `G` |-> `DRESTRICT G0 (COMPL {"r"})`,
        `tn` |-> `tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"})`,
        `bb` |-> `HD fn.fn_blocks`, `next` |-> `LAST fn.fn_blocks`, `x` |-> `term`, `l` |-> `"join"`,
        `h` |-> `HD cfg_trial_tail`, `xs` |-> `TL cfg_trial_tail`]
        cfg_window_enter_nonphi) >>
      simp[Abbr `fn`, cfg_trial_source_def, cfg_trial_tail_def, mk_raw_function_def,
           mk_inst_def, lookup_block_def, FIND_thm, get_instruction_def, jump_to_def]) >>
  `simplify_cfg_fn (cfg_trial_source term [] []) = cfg_trial_merged []`
    by metis_tac[simplify_cfg_trial_outputs] >>
  simp[] >> mp_tac (Q.INST [`cont` |-> `\g t f w. T`, `fn` |-> `cfg_trial_merged []`,
                            `bb` |-> `HD (cfg_trial_merged []).fn_blocks`] cfg_trial_start) >>
  simp[cfg_trial_merged_def, mk_raw_function_def, lookup_block_def, FIND_thm,
       get_instruction_def]
QED

Theorem cfg_trial_single_phi_to_skip:
  (!x. MEM (Var "r") x.inst_operands ==> dependent {"r"} tr tw x) ==>
  window_phi_dependent {"r"} "entry" cfg_trial_phi /\
  fix_phi_inst ["entry"] cfg_trial_phi = cfg_trial_assign /\
  dependent {"r"} tr tw cfg_trial_assign /\
  cfg_trial_assign.inst_outputs = cfg_trial_phi.inst_outputs /\
  read_effects cfg_trial_assign.inst_opcode = empty_effects /\
  window_write_effects cfg_trial_assign.inst_opcode = empty_effects
Proof
  simp[cfg_trial_phi_def, cfg_trial_assign_def, mk_inst_def, fix_phi_inst_def,
       filter_phi_ops_def, window_phi_dependent_def, resolve_phi_def,
       window_write_effects_def, read_effects_def, write_effects_def]
QED

Theorem cfg_trial_draft_single_phi_to_skip:
  window_phi_dependent {"r"} "entry" cfg_trial_phi /\
  fix_phi_inst ["entry"] cfg_trial_phi = cfg_trial_assign /\
  window_dependent {"r"} tr tw cfg_trial_assign /\
  cfg_trial_assign.inst_outputs = cfg_trial_phi.inst_outputs /\
  read_effects cfg_trial_assign.inst_opcode = empty_effects /\
  window_write_effects cfg_trial_assign.inst_opcode = empty_effects
Proof
  irule cfg_trial_single_phi_to_skip >>
  simp[window_dependent_def, DISJOINT_ALT] >>
  metis_tac[operand_var_in_inst_uses]
QED

val cfg_shape_simps =
  [cfg_trial_source_def, cfg_trial_merged_def, mk_raw_function_def,
   lookup_block_def, FIND_thm, get_instruction_def];

Triviality cfg_trial_source_started:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
  create_window cont (cfg_trial_source term hops phis) PG s G0 tn0
    {"r"} (read_effects CREATE) (window_write_effects CREATE)
    (DRESTRICT G0 (COMPL {"r"})) (tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"}))
    (s with vs_inst_idx := 1)
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `cfg_trial_source term hops phis`,
     `bb` |-> `HD (cfg_trial_source term hops phis).fn_blocks`] cfg_trial_start) >>
  simp cfg_shape_simps
QED

Triviality cfg_trial_merged_started:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
  create_window cont (cfg_trial_merged prefix) PG s G0 tn0
    {"r"} (read_effects CREATE) (window_write_effects CREATE)
    (DRESTRICT G0 (COMPL {"r"})) (tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"}))
    (s with vs_inst_idx := 1)
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `cfg_trial_merged prefix`,
     `bb` |-> `HD (cfg_trial_merged prefix).fn_blocks`] cfg_trial_start) >>
  simp cfg_shape_simps
QED

Triviality cfg_trial_phi_source_entry:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
  create_window (\g t f w. T) (cfg_trial_source cfg_trial_jump [] [cfg_trial_phi]) PG s G0 tn0
    {"r";"p"} (read_effects CREATE) (window_write_effects CREATE)
    (DRESTRICT (DRESTRICT G0 (COMPL {"r"})) (COMPL {"p"}))
    (tn0 with t_var := DRESTRICT (DRESTRICT tn0.t_var (COMPL {"r"})) (COMPL {"p"}))
    (jump_to "join" s with vs_inst_idx := 1)
Proof
  strip_tac >>
  qabbrev_tac `src = cfg_trial_source cfg_trial_jump [] [cfg_trial_phi]` >>
  qabbrev_tac `w = s with vs_inst_idx := 1` >>
  qabbrev_tac `g = DRESTRICT G0 (COMPL {"r"})` >>
  qabbrev_tac `t = tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"})` >>
  `create_window (\g t f w. T) src PG s G0 tn0 {"r"} (read_effects CREATE)
    (window_write_effects CREATE) g t w` by
    simp[Abbr `src`, Abbr `w`, Abbr `g`, Abbr `t`, cfg_trial_source_started] >>
  mp_tac (Q.SPECL [`\g t f w. T`, `src`, `PG`, `s`, `G0`, `tn0`,
    `{"r"}`, `read_effects CREATE`, `window_write_effects CREATE`, `g`, `t`, `w`,
    `HD src.fn_blocks`, `cfg_trial_jump`, `"join"`, `LAST src.fn_blocks`,
    `jump_to "join" w`, `{"p"}`, `entry_taint_vars src (jump_to "join" w) t`]
    (List.nth (CONJUNCTS create_window_rules, 3))) >>
  simp (cfg_shape_simps @
    [Abbr `src`, Abbr `w`, Abbr `g`, Abbr `t`, cfg_trial_sole_successors,
     cfg_trial_phi_def, cfg_trial_tail_def, mk_inst_def, jump_to_def,
     window_eval_phis_def, window_phi_dependent_def, resolve_phi_def,
     phi_prefix_length_def, phi_outputs_def, window_phi_skipped_def,
     entry_prov_def, phis_prov_def, phi_prov_def, op_prov_def, set_prov_def,
     entry_taint_vars_def, phis_taint_def, phi_taint_def, op_taint_def, set_var_taint_def,
     FLOOKUP_DRESTRICT, INSERT_UNION, GSYM INTER_ASSOC, INTER_IDEMPOT])
QED

Triviality cfg_trial_phi_target_skip:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
  create_window (\g t f w. T) (cfg_trial_merged [cfg_trial_assign]) PG s G0 tn0
    {"r";"p"} (read_effects CREATE) (window_write_effects CREATE)
    (DRESTRICT (DRESTRICT G0 (COMPL {"r"})) (COMPL {"p"}))
    (tn0 with t_var := DRESTRICT (DRESTRICT tn0.t_var (COMPL {"r"})) (COMPL {"p"}))
    (s with vs_inst_idx := 2)
Proof
  strip_tac >>
  qabbrev_tac `dst = cfg_trial_merged [cfg_trial_assign]` >>
  qabbrev_tac `w = s with vs_inst_idx := 1` >>
  qabbrev_tac `g = DRESTRICT G0 (COMPL {"r"})` >>
  qabbrev_tac `t = tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"})` >>
  `create_window (\g t f w. T) dst PG s G0 tn0 {"r"} (read_effects CREATE)
    (window_write_effects CREATE) g t w` by
    simp[Abbr `dst`, Abbr `w`, Abbr `g`, Abbr `t`, cfg_trial_merged_started] >>
  mp_tac (Q.SPECL [`\g t f w. T`, `dst`, `PG`, `s`, `G0`, `tn0`,
    `{"r"}`, `read_effects CREATE`, `window_write_effects CREATE`, `g`, `t`, `w`,
    `HD dst.fn_blocks`, `cfg_trial_assign`]
    (List.nth (CONJUNCTS create_window_rules, 1))) >>
  assume_tac (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 cfg_trial_draft_single_phi_to_skip))) >>
  simp (cfg_shape_simps @
    [Abbr `dst`, Abbr `w`, Abbr `g`, Abbr `t`, cfg_trial_assign_def, mk_inst_def,
     is_terminator_def, is_pseudo_def, window_dependent_def, inst_uses_def, operand_vars_def,
     operand_var_def, read_effects_def, write_effects_def, window_write_effects_def,
     empty_effects_def, INSERT_UNION])
QED

Theorem cfg_trial_phi_window:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
  ?G tn.
    create_window (\g t f w. T) (cfg_trial_source cfg_trial_jump [] [cfg_trial_phi]) PG s G0 tn0
      {"r";"p"} (read_effects CREATE) (window_write_effects CREATE) G tn
      (jump_to "join" s with vs_inst_idx := 1) /\
    create_window (\g t f w. T)
      (simplify_cfg_fn (cfg_trial_source cfg_trial_jump [] [cfg_trial_phi])) PG s G0 tn0
      {"r";"p"} (read_effects CREATE) (window_write_effects CREATE) G tn
      (s with vs_inst_idx := 2)
Proof
  metis_tac[simplify_cfg_trial_outputs, cfg_trial_phi_source_entry, cfg_trial_phi_target_skip]
QED

Triviality cfg_trial_diamond_stops_with:
  !advance cont fn PG s G0 tn0 tv tr tw G tn w.
    create_window_with advance cont fn PG s G0 tn0 tv tr tw G tn w ==>
    advance = (\tv x w l. sole_successor x l) /\
    fn = cfg_trial_source cfg_trial_diamond_term [cfg_trial_hop] [] /\
    s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
    w.vs_current_bb = "entry" /\ w.vs_inst_idx = 1
Proof
  ho_match_mp_tac create_window_with_ind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  gvs (cfg_shape_simps @ [cfg_trial_sole_successors, cfg_trial_diamond_term_def,
                          mk_inst_def, is_terminator_def, sole_successor_def])
QED

val cfg_trial_diamond_stops =
  SIMP_RULE (srw_ss()) []
    (REWRITE_RULE [GSYM create_window_def]
      (ISPEC ``\(tv:string set) x (w:venom_state) l. sole_successor x l``
        cfg_trial_diamond_stops_with));

Theorem cfg_trial_diamond_input_vacuous:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
  create_window_ok Q cont (cfg_trial_source cfg_trial_diamond_term [cfg_trial_hop] []) PG G0 tn0 s
Proof
  strip_tac >> rw[create_window_ok_def] >>
  drule cfg_trial_diamond_stops >> simp[] >> strip_tac >>
  gvs (cfg_shape_simps @ [cfg_trial_diamond_term_def, mk_inst_def, is_terminator_def])
QED

Theorem cfg_trial_diamond_opens_output:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
  ~create_window_ok (\g t f x w. F) (\g t f w. T)
    (simplify_cfg_fn (cfg_trial_source cfg_trial_diamond_term [cfg_trial_hop] [])) PG G0 tn0 s
Proof
  strip_tac >> simp[simplify_cfg_trial_outputs, create_window_ok_def] >>
  qexistsl_tac [`[]`, `{"r"}`, `read_effects CREATE`, `window_write_effects CREATE`,
                `DRESTRICT G0 (COMPL {"r"})`,
                `tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"})`,
                `s with <| vs_gas_readings := []; vs_inst_idx := 1 |>`,
                `HD (cfg_trial_merged []).fn_blocks`, `HD cfg_trial_tail`] >>
  `create_window (\g t f w. T) (cfg_trial_merged []) PG
      (s with vs_gas_readings := []) G0 tn0 {"r"} (read_effects CREATE)
      (window_write_effects CREATE) (DRESTRICT G0 (COMPL {"r"}))
      (tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"}))
      (s with <| vs_gas_readings := []; vs_inst_idx := 1 |>)` by
    (mp_tac (Q.INST [`s` |-> `s with vs_gas_readings := []`, `prefix` |-> `[]`,
                    `cont` |-> `\g t f w. T`] cfg_trial_merged_started) >> simp[]) >>
  simp (cfg_shape_simps @
    [cfg_trial_tail_def, mk_inst_def, is_terminator_def, is_pseudo_def,
     window_dependent_def, inst_uses_def, operand_vars_def, operand_var_def,
     read_effects_def, write_effects_def, window_write_effects_def, empty_effects_def,
     all_effects_def, DISJOINT_ALT])
QED

(* Candidate replacement for sole_successor x l in ~succ.  Use the direct
   edge's predecessor for the parallel PHIs. *)
Definition window_successor_def:
  window_successor fn prev x l <=>
    sole_successor x l \/
    ?c hop mid target j.
      x.inst_opcode = JNZ /\
      (x.inst_operands = [c; Label hop; Label l] \/
       x.inst_operands = [c; Label l; Label hop]) /\ hop <> l /\
      lookup_block hop fn.fn_blocks = SOME mid /\ mid.bb_instructions = [j] /\
      sole_successor j l /\
      lookup_block l fn.fn_blocks = SOME target /\
      EVERY (\i. resolve_phi prev i.inst_operands = resolve_phi hop i.inst_operands)
        (TAKE (phi_prefix_length target.bb_instructions) target.bb_instructions)
End

Theorem window_phi_agreement_from_bypass:
  phi_values_agree prev hop xs /\
  EVERY (\i. IS_SOME (resolve_phi prev i.inst_operands) /\
             IS_SOME (resolve_phi hop i.inst_operands))
    (TAKE (phi_prefix_length xs) xs) ==>
  EVERY (\i. resolve_phi prev i.inst_operands = resolve_phi hop i.inst_operands)
    (TAKE (phi_prefix_length xs) xs)
Proof
  Induct_on `xs` >- simp[phi_prefix_length_def] >>
  gen_tac >> rename1 `_ (h::xs)` >>
  Cases_on `h.inst_opcode = PHI` >> fs[phi_prefix_length_def, phi_values_agree_def] >>
  Cases_on `resolve_phi prev h.inst_operands` >>
  Cases_on `resolve_phi hop h.inst_operands` >> simp[] >>
  metis_tac[]
QED

Theorem cfg_trial_diamond_successor:
  window_successor (cfg_trial_source cfg_trial_diamond_term [cfg_trial_hop] [])
    "entry" cfg_trial_diamond_term "join"
Proof
  rw[window_successor_def] >> disj2_tac >>
  qexistsl_tac [`Var "r"`, `"hop"`, `cfg_trial_hop`,
    `LAST (cfg_trial_source cfg_trial_diamond_term [cfg_trial_hop] []).fn_blocks`,
    `HD cfg_trial_hop.bb_instructions`] >>
  simp (cfg_shape_simps @ [cfg_trial_diamond_term_def, cfg_trial_hop_def,
                           cfg_trial_tail_def, mk_inst_def, phi_prefix_length_def,
                           sole_successor_def])
QED

Theorem cfg_trial_diamond_window:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
  create_window_with
    (\tv x w l. window_successor (cfg_trial_source cfg_trial_diamond_term [cfg_trial_hop] [])
      w.vs_current_bb x l) (\g t f w. T)
    (cfg_trial_source cfg_trial_diamond_term [cfg_trial_hop] []) PG s G0 tn0
    {"r"} (read_effects CREATE) (window_write_effects CREATE)
    (DRESTRICT G0 (COMPL {"r"})) (tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"}))
    (jump_to "join" s)
Proof
  strip_tac >>
  qabbrev_tac `src = cfg_trial_source cfg_trial_diamond_term [cfg_trial_hop] []` >>
  qabbrev_tac `w = s with vs_inst_idx := 1` >>
  qabbrev_tac `g = DRESTRICT G0 (COMPL {"r"})` >>
  qabbrev_tac `t = tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"})` >>
  `create_window_with (\tv x w l. window_successor src w.vs_current_bb x l)
    (\g t f w. T) src PG s G0 tn0 {"r"}
    (read_effects CREATE) (window_write_effects CREATE) g t w` by
    (mp_tac (Q.SPECL [`\tv x w l. window_successor src w.vs_current_bb x l`,
       `\g t f w. T`, `src`, `PG`, `s`,
       `G0`, `tn0`, `HD src.fn_blocks`, `cfg_trial_create`]
       (List.nth (CONJUNCTS create_window_with_rules, 0))) >>
     simp (cfg_shape_simps @ [Abbr `src`, Abbr `w`, Abbr `g`, Abbr `t`,
                              cfg_trial_create_def, mk_inst_def])) >>
  mp_tac (Q.INST [`advance` |-> `\tv x w l. window_successor src w.vs_current_bb x l`, `cont` |-> `\g t f w. T`,
    `fn` |-> `src`, `tv` |-> `{"r"}`, `tr` |-> `read_effects CREATE`,
    `tw` |-> `window_write_effects CREATE`, `G` |-> `g`, `tn` |-> `t`,
    `bb` |-> `HD src.fn_blocks`, `next` |-> `LAST src.fn_blocks`,
    `x` |-> `cfg_trial_diamond_term`, `l` |-> `"join"`,
    `h` |-> `HD cfg_trial_tail`, `xs` |-> `TL cfg_trial_tail`]
    cfg_window_enter_nonphi_with) >>
  assume_tac cfg_trial_diamond_successor >>
  fs (cfg_shape_simps @ [Abbr `src`, Abbr `w`, Abbr `g`, Abbr `t`, jump_to_def,
                           cfg_trial_hop_def, cfg_trial_tail_def, mk_inst_def])
QED

Definition cfg_trial_second_hop_def:
  cfg_trial_second_hop =
    <| bb_label := "next"; bb_instructions := [mk_inst 7 JMP [Label "join"] []] |>
End

Definition cfg_trial_two_hops_def:
  cfg_trial_two_hops =
    cfg_trial_source cfg_trial_diamond_term
      [cfg_trial_hop with bb_instructions := [mk_inst 3 JMP [Label "next"] []];
       cfg_trial_second_hop] []
End

Theorem cfg_trial_one_hop_rule_does_not_compose:
  simplify_cfg_fn cfg_trial_two_hops = cfg_trial_merged [] /\
  ~(?l. window_successor cfg_trial_two_hops "entry" cfg_trial_diamond_term l)
Proof
  conj_tac >- EVAL_TAC >>
  strip_tac >>
  gvs[window_successor_def, cfg_trial_diamond_term_def, mk_inst_def, sole_successor_def] >>
  gvs (cfg_shape_simps @ [cfg_trial_two_hops_def, cfg_trial_diamond_term_def,
    cfg_trial_hop_def, cfg_trial_second_hop_def, mk_inst_def, sole_successor_def,
    cfg_trial_tail_def, phi_prefix_length_def])
QED
