Theory createWindowBranchTrial
Ancestors
  createWindowTrial createWindowCfgTrial simplifyCfgDefs simplifyCfgCompute
  sccpDefs passTransform passSharedDefs indexedLists venomInst venomState venomExecSemantics venomEffects
  ptrDiscipline decodeAbortDefs stateFrame finite_map pred_set list rich_list

Definition branch_window_successor_def:
  branch_window_successor tv x w l <=>
    is_terminator x.inst_opcode /\
    if DISJOINT tv (set (inst_uses x)) then
      ?w'. step_inst_base x w = OK w' /\ w'.vs_current_bb = l
    else MEM l (get_successors x)
End

Definition branch_window_ok_def:
  branch_window_ok Q cont fn PG G0 tn0 s <=>
    !rs tv tr tw G tn w bb x.
      create_window_with branch_window_successor cont fn PG
        (s with vs_gas_readings := rs) G0 tn0 tv tr tw G tn w /\
      lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\
      get_instruction bb w.vs_inst_idx = SOME x /\
      ~is_terminator x.inst_opcode /\ ~is_pseudo x.inst_opcode /\
      ~window_dependent tv tr tw x ==>
      Q G tn fn x w
End

val shape_simps = [cfg_trial_source_def, cfg_trial_merged_def,
  mk_raw_function_def, lookup_block_def, FIND_thm, get_instruction_def];

val effects_simps = [window_dependent_def, read_effects_def,
  window_write_effects_def, write_effects_def, all_effects_def, empty_effects_def,
  is_terminator_def, is_pseudo_def, inst_uses_def, operand_vars_def, operand_var_def,
  DISJOINT_ALT];

val successor_simps = [branch_window_successor_def, is_terminator_def,
  step_inst_base_opcode_eqs, get_successors_def, get_label_def,
  inst_uses_def, operand_vars_def, operand_var_def, eval_operand_def, jump_to_def];

Triviality branch_trial_start:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME cfg_trial_create ==>
  create_window_with branch_window_successor cont fn PG s G0 tn0
    {"r"} (read_effects CREATE) (window_write_effects CREATE)
    (DRESTRICT G0 (COMPL {"r"}))
    (tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"}))
    (s with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.SPECL [`branch_window_successor`, `cont`, `fn`, `PG`, `s`, `G0`,
    `tn0`, `bb`, `cfg_trial_create`] create_window_with_start) >>
  fs[cfg_trial_create_def, mk_inst_def]
QED

Theorem branch_trial_jump_guard:
  lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb w.vs_inst_idx = SOME x /\
  MEM x.inst_opcode [JMP; JNZ] ==>
  ~decode_stop G tn fn w
Proof
  simp[get_instruction_def, AllCaseEqs()] >> rpt strip_tac >>
  gvs[decode_stop_def, in_decode_abort_prefix_def, decode_abort_prefix_at_def,
      DROP_CONS_EL, decode_fault_at_def, pure_decode_run_def,
      pure_decode_opcode_def, operand_only_opcode_def]
QED

Theorem branch_trial_skipped_selectors:
  (!l. branch_window_successor {"r"} cfg_trial_diamond_term w l <=>
       l = "hop" \/ l = "join") /\
  (!l. branch_window_successor {"r"} cfg_trial_equal_jnz w l <=> l = "join") /\
  (!l. branch_window_successor tv cfg_trial_jump w l <=> l = "join")
Proof
  simp (successor_simps @ [cfg_trial_diamond_term_def, cfg_trial_equal_jnz_def,
    cfg_trial_jump_def, mk_inst_def])
QED

Theorem branch_trial_equal_target_requires_defined:
  lookup_var "r" w = NONE /\ "r" NOTIN tv ==>
  ~branch_window_successor tv cfg_trial_equal_jnz w "join"
Proof
  simp (successor_simps @ [cfg_trial_equal_jnz_def, mk_inst_def])
QED

val window_cont = `\G tn fn w. ~decode_stop G tn fn w`;

val fold_simps = [cfg_trial_create_def, cfg_trial_tail_def, cfg_trial_jump_def, mk_inst_def];

Definition branch_trial_literal_def:
  branch_trial_literal = mk_inst 2 JNZ [Lit 1w; Label "join"; Label "drop"] []
End

Definition branch_trial_drop_def:
  branch_trial_drop =
    <| bb_label := "drop"; bb_instructions := [mk_inst 7 STOP [] []] |>
End

Theorem branch_trial_literal_successors:
  (!l. branch_window_successor tv branch_trial_literal w l <=> l = "join") /\
  (!st. sccp_inst st branch_trial_literal = cfg_trial_jump) /\
  canon_jnz_inst branch_trial_literal = branch_trial_literal
Proof
  simp (successor_simps @ [branch_trial_literal_def, cfg_trial_jump_def,
    mk_inst_def, sccp_inst_def, const_subst_op_def, canon_jnz_inst_def])
QED

Theorem branch_trial_sccp_output:
  sccp_function (cfg_trial_source branch_trial_literal [branch_trial_drop] []) =
    SOME (cfg_trial_source cfg_trial_jump [branch_trial_drop] [])
Proof
  simp[sccp_function_def] >>
  `~sccp_has_static_assertion_failure
     (sccp_df_analyze (cfg_trial_source branch_trial_literal [branch_trial_drop] []))
     (cfg_trial_source branch_trial_literal [branch_trial_drop] [])` by
    (simp[sccp_has_static_assertion_failure_def] >> rpt gen_tac >>
     spose_not_then strip_assume_tac >> fs[] >>
     drule EL_MEM >> strip_tac >>
     gvs (shape_simps @ fold_simps @ [branch_trial_drop_def, branch_trial_literal_def])) >>
  asm_simp_tac bool_ss [] >>
  qabbrev_tac `result = sccp_df_analyze (cfg_trial_source branch_trial_literal [branch_trial_drop] [])` >>
  simp (shape_simps @ fold_simps @ [analysis_function_transform_def, function_map_transform_def,
    analysis_block_transform_def, clear_nops_function_def, clear_nops_block_def,
    sccp_inst_def, const_subst_op_def, branch_trial_literal_def, branch_trial_drop_def,
    MAPi_def, combinTheory.o_DEF])
QED

Triviality branch_trial_follow_jump:
  create_window_with branch_window_successor (\G tn fn w. ~decode_stop G tn fn w)
    fn PG s G0 tn0 tv tr tw G tn w /\
  lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb w.vs_inst_idx = SOME x /\ MEM x.inst_opcode [JMP; JNZ] /\
  branch_window_successor tv x w l /\
  lookup_block l fn.fn_blocks = SOME next /\
  next.bb_instructions = h::xs /\ h.inst_opcode <> PHI ==>
  create_window_with branch_window_successor (\G tn fn w. ~decode_stop G tn fn w)
    fn PG s G0 tn0 tv tr tw G tn (jump_to l w)
Proof
  strip_tac >> drule_all branch_trial_jump_guard >> strip_tac >>
  irule cfg_window_enter_nonphi_with >> simp[] >> metis_tac[]
QED

fun follow_jump f w bb x l next h xs =
  mp_tac (Q.INST [`fn` |-> f, `w` |-> w, `bb` |-> bb, `x` |-> x,
    `l` |-> l, `next` |-> next, `h` |-> h, `xs` |-> xs,
    `tv` |-> `{"r"}`, `tr` |-> `read_effects CREATE`, `tw` |-> `window_write_effects CREATE`,
    `G` |-> `DRESTRICT G0 (COMPL {"r"})`,
    `tn` |-> `tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"})`]
    branch_trial_follow_jump);

Triviality branch_trial_source_entry:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
  create_window_with branch_window_successor cont (cfg_trial_source term hops phis) PG s G0 tn0
    {"r"} (read_effects CREATE) (window_write_effects CREATE)
    (DRESTRICT G0 (COMPL {"r"}))
    (tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"}))
    (s with vs_inst_idx := 1)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`fn` |-> `cfg_trial_source term hops phis`,
    `bb` |-> `HD (cfg_trial_source term hops phis).fn_blocks`] branch_trial_start) >>
  simp shape_simps
QED

Triviality branch_trial_merged_entry:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
  create_window_with branch_window_successor cont (cfg_trial_merged prefix) PG s G0 tn0
    {"r"} (read_effects CREATE) (window_write_effects CREATE)
    (DRESTRICT G0 (COMPL {"r"}))
    (tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"}))
    (s with vs_inst_idx := 1)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`fn` |-> `cfg_trial_merged prefix`,
    `bb` |-> `HD (cfg_trial_merged prefix).fn_blocks`] branch_trial_start) >>
  simp shape_simps
QED

Triviality branch_trial_find_join:
  !xs bb. EVERY (\b. b.bb_label <> "join") xs /\ bb.bb_label = "join" ==>
  FIND (\b. b.bb_label = "join") (xs ++ [bb]) = SOME bb
Proof
  Induct >> simp[FIND_thm]
QED

Triviality branch_trial_direct_join:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 /\
  EVERY (\bb. bb.bb_label <> "join") hops /\
  MEM term.inst_opcode [JMP; JNZ] /\
  branch_window_successor {"r"} term (s with vs_inst_idx := 1) "join" ==>
  create_window_with branch_window_successor (\G tn fn w. ~decode_stop G tn fn w)
    (cfg_trial_source term hops []) PG s G0 tn0 {"r"}
    (read_effects CREATE) (window_write_effects CREATE) (DRESTRICT G0 (COMPL {"r"}))
    (tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"}))
    (jump_to "join" s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `fn = cfg_trial_source term hops []` >>
  follow_jump `fn` `s with vs_inst_idx := 1` `HD fn.fn_blocks` `term` `"join"`
    `<|bb_label := "join"; bb_instructions := cfg_trial_tail |>` `HD cfg_trial_tail` `TL cfg_trial_tail` >>
  fs (shape_simps @ [Abbr `fn`, branch_trial_source_entry, branch_trial_find_join,
    LAST_APPEND, cfg_trial_tail_def, mk_inst_def, jump_to_def])
QED

Theorem branch_trial_simplify_cfg_cursor_pair:
  (fn = cfg_trial_source cfg_trial_diamond_term [cfg_trial_hop] [] \/
   fn = cfg_trial_two_hops \/
   fn = cfg_trial_source cfg_trial_jump [] [] \/
   fn = cfg_trial_source cfg_trial_equal_jnz [] []) /\
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
  simplify_cfg_fn fn = cfg_trial_merged [] /\
  create_window_with branch_window_successor (\G tn fn w. ~decode_stop G tn fn w)
    fn PG s G0 tn0 {"r"} (read_effects CREATE) (window_write_effects CREATE)
    (DRESTRICT G0 (COMPL {"r"}))
    (tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"}))
    (jump_to "join" s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac
  >- metis_tac[simplify_cfg_trial_outputs, cfg_trial_one_hop_rule_does_not_compose] >>
  gvs[cfg_trial_two_hops_def] >>
  irule branch_trial_direct_join >>
  simp[branch_trial_skipped_selectors] >>
  simp[cfg_trial_hop_def, cfg_trial_second_hop_def, cfg_trial_diamond_term_def,
       cfg_trial_jump_def, cfg_trial_equal_jnz_def, mk_inst_def]
QED

Triviality branch_merged_cursor:
  !advance cont fn PG s G0 tn0 tv tr tw G tn w.
    create_window_with advance cont fn PG s G0 tn0 tv tr tw G tn w ==>
    advance = branch_window_successor /\ fn = cfg_trial_merged [] /\
    s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
    (w = (s with vs_inst_idx := 1) /\
     tv = {"r"} /\ tr = read_effects CREATE /\ tw = window_write_effects CREATE /\
     G = DRESTRICT G0 (COMPL {"r"}) /\
     tn = (tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"}))) \/
    (w.vs_current_bb = "entry" /\ w.vs_inst_idx = 2)
Proof
  ho_match_mp_tac create_window_with_ind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  gvs (shape_simps @ fold_simps @ effects_simps @ successor_simps @
    [exec_read1_def, update_var_def])
QED

Theorem branch_trial_simplify_cfg_row:
  (fn = cfg_trial_source cfg_trial_diamond_term [cfg_trial_hop] [] \/
   fn = cfg_trial_two_hops \/
   fn = cfg_trial_source cfg_trial_jump [] [] \/
   fn = cfg_trial_source cfg_trial_equal_jnz [] []) /\
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 /\
  branch_window_ok (\G tn f x w. P G tn x (state_frame w) w.vs_vars)
    (\G tn fn w. ~decode_stop G tn fn w) fn PG G0 tn0 s ==>
  branch_window_ok (\G tn f x w. P G tn x
      (state_frame (jump_to "join" w)) w.vs_vars)
    (\G tn fn w. ~decode_stop G tn fn w) (simplify_cfg_fn fn) PG G0 tn0 s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `simplify_cfg_fn fn = cfg_trial_merged []` by
    metis_tac[simplify_cfg_trial_outputs, cfg_trial_one_hop_rule_does_not_compose] >>
  simp[branch_window_ok_def] >> rpt gen_tac >> strip_tac >>
  `create_window_with branch_window_successor (\G tn fn w. ~decode_stop G tn fn w)
      fn PG (s with vs_gas_readings := rs) G0 tn0 {"r"}
      (read_effects CREATE) (window_write_effects CREATE) (DRESTRICT G0 (COMPL {"r"}))
      (tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"}))
      (jump_to "join" (s with vs_gas_readings := rs))` by
    (mp_tac (Q.INST [`s` |-> `s with vs_gas_readings := rs`]
      branch_trial_simplify_cfg_cursor_pair) >> simp[]) >>
  qpat_x_assum `create_window_with _ _ (cfg_trial_merged []) _ _ _ _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP branch_merged_cursor) >>
  simp[] >> strip_tac
  >- (qpat_x_assum `branch_window_ok _ _ _ _ _ _ _`
        (mp_tac o REWRITE_RULE [branch_window_ok_def]) >>
      disch_then (qspecl_then [`rs`, `{"r"}`, `read_effects CREATE`, `window_write_effects CREATE`,
        `DRESTRICT G0 (COMPL {"r"})`, `tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"})`,
        `jump_to "join" (s with vs_gas_readings := rs)`,
        `<|bb_label := "join"; bb_instructions := cfg_trial_tail |>`, `HD cfg_trial_tail`] mp_tac) >>
      impl_tac
      >- (asm_simp_tac bool_ss [] >>
          conj_tac
          >- (qpat_assum `fn = _ \/ _` strip_assume_tac >>
              simp (shape_simps @ [cfg_trial_hop_def, cfg_trial_two_hops_def,
                cfg_trial_second_hop_def, jump_to_def])) >>
          simp (shape_simps @ effects_simps @ [cfg_trial_tail_def, mk_inst_def, jump_to_def])) >>
      gvs (shape_simps @ fold_simps @ [jump_to_def, state_frame_def])) >>
  gvs (shape_simps @ fold_simps @ effects_simps)
QED

Triviality branch_sccp_cursor:
  !advance cont fn PG s G0 tn0 tv tr tw G tn w.
    create_window_with advance cont fn PG s G0 tn0 tv tr tw G tn w ==>
    advance = branch_window_successor /\
    fn = cfg_trial_source cfg_trial_jump [branch_trial_drop] [] /\
    s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
    ((w = (s with vs_inst_idx := 1) \/ w = jump_to "join" s) /\
      tv = {"r"} /\ tr = read_effects CREATE /\ tw = window_write_effects CREATE /\
      G = DRESTRICT G0 (COMPL {"r"}) /\
      tn = (tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"}))) \/
    (w.vs_current_bb = "join" /\ w.vs_inst_idx = 1)
Proof
  ho_match_mp_tac create_window_with_ind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  gvs (shape_simps @ fold_simps @ [branch_trial_drop_def, jump_to_def]) >>
  gvs effects_simps >>
  gvs (successor_simps @ [exec_read1_def, update_var_def]) >>
  gvs[window_eval_phis_def, phi_prefix_length_def, phi_outputs_def,
      window_phi_skipped_def, entry_prov_def, entry_taint_vars_def, phis_prov_def,
      phis_taint_def, DRESTRICT_UNIV, lookup_block_def, FIND_thm]
QED

Theorem branch_trial_sccp_row:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 /\
  branch_window_ok (\G tn fn x w. P G tn x w)
    (\G tn fn w. ~decode_stop G tn fn w)
    (cfg_trial_source branch_trial_literal [branch_trial_drop] []) PG G0 tn0 s ==>
  branch_window_ok (\G tn fn x w. P G tn x w)
    (\G tn fn w. ~decode_stop G tn fn w)
    (THE (sccp_function (cfg_trial_source branch_trial_literal [branch_trial_drop] [])))
    PG G0 tn0 s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  simp[branch_trial_sccp_output, branch_window_ok_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `create_window_with _ _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP branch_sccp_cursor) >>
  simp[] >> disch_then (assume_tac o REWRITE_RULE [DECIDE
    ``(a \/ b) /\ c \/ d <=> (a /\ c) \/ (b /\ c) \/ d``]) >>
  gvs (shape_simps @ fold_simps @ [jump_to_def, is_terminator_def, branch_trial_drop_def])
  >- (qpat_x_assum `branch_window_ok _ _ _ _ _ _ _`
        (mp_tac o REWRITE_RULE [branch_window_ok_def]) >>
      disch_then (qspecl_then [`rs`, `{"r"}`, `read_effects CREATE`, `window_write_effects CREATE`,
        `DRESTRICT G0 (COMPL {"r"})`, `tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"})`,
        `jump_to "join" (s with vs_gas_readings := rs)`,
        `<|bb_label := "join"; bb_instructions := cfg_trial_tail |>`, `HD cfg_trial_tail`] mp_tac) >>
      impl_tac
      >- (conj_tac
          >- (mp_tac (Q.INST [`s` |-> `s with vs_gas_readings := rs`,
                `term` |-> `branch_trial_literal`, `hops` |-> `[branch_trial_drop]`]
                branch_trial_direct_join) >>
              simp[branch_trial_literal_successors] >>
              simp (shape_simps @ fold_simps @ [branch_trial_literal_def,
                branch_trial_drop_def])) >>
          simp (shape_simps @ fold_simps @ effects_simps @
                [branch_trial_drop_def, jump_to_def])) >>
      simp[jump_to_def, cfg_trial_tail_def, mk_inst_def])
QED

Theorem branch_trial_condition_uses:
  (DISJOINT tv (set (inst_uses branch_trial_literal)) /\
   DISJOINT tv (set (inst_uses (sccp_inst st branch_trial_literal)))) /\
  (!prefix. prefix = [] \/ prefix = [cfg_trial_assign] ==>
    EVERY (\x. x.inst_opcode <> JNZ) (fn_insts (cfg_trial_merged prefix)))
Proof
  strip_tac
  >- simp[branch_trial_literal_successors, cfg_trial_jump_def, branch_trial_literal_def,
          mk_inst_def, inst_uses_def, operand_vars_def, operand_var_def] >>
  rpt strip_tac >>
  gvs (fold_simps @ [cfg_trial_merged_def, mk_raw_function_def, fn_insts_def,
         fn_insts_blocks_def, cfg_trial_assign_def])
QED

Theorem branch_trial_phi_to_assign:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 0 ==>
  ?G tn.
    create_window_with branch_window_successor (\G tn fn w. ~decode_stop G tn fn w)
      (cfg_trial_source cfg_trial_jump [] [cfg_trial_phi]) PG s G0 tn0
      {"r";"p"} (read_effects CREATE) (window_write_effects CREATE) G tn
      (jump_to "join" s with vs_inst_idx := 1) /\
    create_window_with branch_window_successor (\G tn fn w. ~decode_stop G tn fn w)
      (simplify_cfg_fn (cfg_trial_source cfg_trial_jump [] [cfg_trial_phi])) PG s G0 tn0
      {"r";"p"} (read_effects CREATE) (window_write_effects CREATE) G tn
      (s with vs_inst_idx := 2)
Proof
  strip_tac >>
  qabbrev_tac `src = cfg_trial_source cfg_trial_jump [] [cfg_trial_phi]` >>
  qabbrev_tac `dst = cfg_trial_merged [cfg_trial_assign]` >>
  qabbrev_tac `w = s with vs_inst_idx := 1` >>
  qabbrev_tac `g = DRESTRICT G0 (COMPL {"r"})` >>
  qabbrev_tac `t = tn0 with t_var := DRESTRICT tn0.t_var (COMPL {"r"})` >>
  qexistsl_tac [`DRESTRICT g (COMPL {"p"})`, `t with t_var := DRESTRICT t.t_var (COMPL {"p"})`] >>
  `simplify_cfg_fn src = dst` by simp[Abbr `src`, Abbr `dst`, simplify_cfg_trial_outputs] >>
  asm_simp_tac bool_ss [] >> conj_tac
  >- (mp_tac (Q.SPECL [`branch_window_successor`, window_cont, `src`, `PG`, `s`, `G0`, `tn0`,
        `{"r"}`, `read_effects CREATE`, `window_write_effects CREATE`, `g`, `t`, `w`,
        `HD src.fn_blocks`, `cfg_trial_jump`, `"join"`, `LAST src.fn_blocks`,
        `jump_to "join" w`, `{"p"}`, `entry_taint_vars src (jump_to "join" w) t`]
        create_window_with_succ) >>
      simp[branch_trial_skipped_selectors] >>
      fs (shape_simps @ fold_simps @ [Abbr `src`, Abbr `w`, Abbr `g`, Abbr `t`,
        branch_trial_source_entry, cfg_trial_phi_def, jump_to_def, decode_stop_def,
        in_decode_abort_prefix_def, decode_abort_prefix_at_def, pure_decode_run_def,
        decode_fault_at_def, pure_decode_opcode_def, operand_only_opcode_def,
        window_eval_phis_def, window_phi_dependent_def, resolve_phi_def,
        phi_prefix_length_def, phi_outputs_def, window_phi_skipped_def,
        entry_prov_def, phis_prov_def, phi_prov_def, op_prov_def, set_prov_def,
        entry_taint_vars_def, phis_taint_def, phi_taint_def, op_taint_def, set_var_taint_def,
        FLOOKUP_DRESTRICT, INSERT_UNION, GSYM INTER_ASSOC, INTER_IDEMPOT])) >>
  mp_tac (Q.SPECL [`branch_window_successor`, window_cont, `dst`, `PG`, `s`, `G0`, `tn0`,
    `{"r"}`, `read_effects CREATE`, `window_write_effects CREATE`, `g`, `t`, `w`,
    `HD dst.fn_blocks`, `cfg_trial_assign`] create_window_with_skip) >>
  fs (shape_simps @ fold_simps @ effects_simps @ [Abbr `dst`, Abbr `w`, Abbr `g`, Abbr `t`,
    branch_trial_merged_entry, cfg_trial_assign_def, INSERT_UNION, decode_stop_def,
    in_decode_abort_prefix_def, decode_abort_prefix_at_def, pure_decode_run_def,
    decode_fault_at_def, pure_decode_opcode_def, operand_only_opcode_def])
QED
