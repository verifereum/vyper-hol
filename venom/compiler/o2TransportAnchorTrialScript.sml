Theory o2TransportAnchorTrial
Ancestors
  cseDefs removeUnusedDefs decodeAbortDefs venomInst venomEffects
  While list relation rich_list finite_map pred_set cfgDefs dfgDefs availExprDefs
  worklistDefs dfAnalyzeDefs latticeDefs venomExecSemantics venomState words
Libs
  finite_mapLib

Definition cross_block_def:
  cross_block = mk_raw_function "bb0"
    [<| bb_label := "bb0"; bb_instructions :=
      [mk_inst 0 CALLDATALOAD [Lit 0w] ["a"];
       mk_inst 1 MUL [Var "a"; Var "a"] ["u0"];
       mk_inst 2 ADD [Var "u0"; Lit 1w] ["s"];
       mk_inst 3 JMP [Label "bb1"] []] |>;
     <| bb_label := "bb1"; bb_instructions :=
      [mk_inst 4 MLOAD [Var "a"] ["r"];
       mk_inst 5 MUL [Var "a"; Var "a"] ["u"];
       mk_inst 6 ADD [Var "u"; Lit 1w] ["t"];
       mk_inst 7 LT [Var "t"; Var "t"] ["f"];
       mk_inst 8 ASSERT [Var "f"] [];
       mk_inst 9 STOP [] []] |>]
End

Definition before_read_def:
  before_read = mk_raw_function "bb0"
    [<| bb_label := "bb0"; bb_instructions :=
      [mk_inst 0 PARAM [] ["a"];
       mk_inst 1 ADD [Var "a"; Lit 1w] ["x"];
       mk_inst 2 ASSERT [Var "x"] [];
       mk_inst 3 JMP [Label "bb1"] []] |>;
     <| bb_label := "bb1"; bb_instructions :=
      [mk_inst 4 ADD [Var "a"; Lit 1w] ["x1"];
       mk_inst 5 ASSERT [Var "x1"] [];
       mk_inst 6 MLOAD [Lit 0w] ["r"];
       mk_inst 7 LT [Var "a"; Var "a"] ["f"];
       mk_inst 8 ASSERT [Var "f"] [];
       mk_inst 9 RET [] []] |>]
End

Definition at_window_end_def:
  at_window_end = mk_raw_function "bb0"
    [<| bb_label := "bb0"; bb_instructions :=
      [mk_inst 0 CALLDATALOAD [Lit 0w] ["a"];
       mk_inst 1 LT [Var "a"; Var "a"] ["f"];
       mk_inst 2 ASSERT [Var "f"] [];
       mk_inst 3 MLOAD [Lit 0w] ["r"];
       mk_inst 4 ASSERT [Var "f"] [];
       mk_inst 5 STOP [] []] |>]
End

val () = computeLib.upd_compset finite_mapLib.add_finite_map_compset;
val () = computeLib.temp_set_EVAL_skip boolSyntax.conditional (SOME 1);
val () = computeLib.add_funs
  [FUN_FMAP_EMPTY, DRESTRICT_FUPDATE, DRESTRICT_FEMPTY,
   FLOOKUP_DRESTRICT, DISJOINT_INSERT, DISJOINT_EMPTY, IN_INTER, IN_UNION];

val () = computeLib.add_funs [OWHILE_THM, WHILE];

Theorem cross_block_cse:
  cse_function cross_block = cross_block
Proof
  EVAL_TAC
QED

Theorem before_read_cse:
  cse_function before_read = before_read
Proof
  EVAL_TAC
QED

Theorem window_end_cse:
  MAP (\i. i.inst_id) (HD (cse_function at_window_end).fn_blocks).bb_instructions =
    [0;1;2;3;5]
Proof
  EVAL_TAC
QED

Theorem cross_block_remove_unused:
  MAP (\bb. (bb.bb_label, MAP (\i. i.inst_id) bb.bb_instructions))
      (remove_unused_function cross_block).fn_blocks =
    [("bb0",[0;3]);("bb1",[5;6;7;8;9])]
Proof
  EVAL_TAC
QED

Triviality trial_bounded_forall:
  (!i. i < n ==> P i) <=> EVERY P (GENLIST I n)
Proof
  simp[EVERY_MEM, MEM_GENLIST] >> metis_tac[]
QED

Triviality trial_bounded_exists:
  (?i. i < n /\ P i) <=> EXISTS P (GENLIST I n)
Proof
  simp[EXISTS_MEM, MEM_GENLIST] >> metis_tac[]
QED

Triviality trial_bound_writes:
  writes_between insts v lo hi <=>
    EXISTS (\i. lo <= i /\ i < hi /\ MEM v (EL i insts).inst_outputs)
           (GENLIST I (LENGTH insts))
Proof
  simp[GSYM trial_bounded_exists, writes_between_def] >> metis_tac[]
QED

Triviality trial_bound_anchor:
  read_window_anchored insts k m <=>
    k < m /\ m < LENGTH insts /\
    MEM (EL k insts).inst_opcode [MLOAD; ILOAD; SHA3] /\
    (EL m insts).inst_opcode = ASSERT /\
    EVERY (\p. k < p ==>
        (pure_decode_opcode (EL p insts).inst_opcode \/
         (EL p insts).inst_opcode = ASSERT) /\
        !v. MEM (Var v) (EL p insts).inst_operands ==>
            EXISTS (\i. k <= i /\ MEM v (EL i insts).inst_outputs)
                   (GENLIST I p) \/
            anchored_before insts k p v)
       (GENLIST I (SUC m))
Proof
  simp[read_window_anchored_def, GSYM trial_bounded_forall,
       GSYM trial_bounded_exists, arithmeticTheory.LESS_EQ_IFF_LESS_SUC] >>
  metis_tac[]
QED

Triviality cross_input_anchor:
  read_window_anchored (EL 1 cross_block.fn_blocks).bb_instructions 0 4
Proof
  rewrite_tac[trial_bound_anchor] >> EVAL_TAC >> simp[] >>
  irule anchored_before_use >> qexistsl_tac [`0`,`0`] >>
  simp[trial_bound_writes] >> EVAL_TAC
QED

Triviality before_read_input_anchor:
  read_window_anchored (EL 1 before_read.fn_blocks).bb_instructions 2 4
Proof
  rewrite_tac[trial_bound_anchor] >> EVAL_TAC >> simp[] >>
  irule anchored_before_use >> qexistsl_tac [`1`,`0`] >>
  simp[trial_bound_writes] >> EVAL_TAC >>
  irule RTC_SINGLE >> simp[pure_dda_step_def, trial_bound_writes] >> EVAL_TAC
QED

Triviality window_end_input_anchor:
  read_window_anchored (HD at_window_end.fn_blocks).bb_instructions 3 4
Proof
  rewrite_tac[trial_bound_anchor] >> EVAL_TAC >> simp[] >>
  irule anchored_before_use >> qexistsl_tac [`2`,`2`] >>
  simp[trial_bound_writes] >> EVAL_TAC
QED

Theorem trial_anchor_results:
  (read_window_anchored (EL 1 cross_block.fn_blocks).bb_instructions 0 4 /\
   read_window_anchored (EL 1 (cse_function cross_block).fn_blocks).bb_instructions 0 4) /\
  (read_window_anchored (EL 1 before_read.fn_blocks).bb_instructions 2 4 /\
   read_window_anchored (EL 1 (cse_function before_read).fn_blocks).bb_instructions 2 4) /\
  (read_window_anchored (HD at_window_end.fn_blocks).bb_instructions 3 4 /\
   ~read_window_anchored (HD (cse_function at_window_end).fn_blocks).bb_instructions 3 4)
Proof
  simp[cross_block_cse, before_read_cse, cross_input_anchor, before_read_input_anchor,
       window_end_input_anchor] >>
  simp[trial_bound_anchor] >> EVAL_TAC
QED

Theorem window_end_remove_unused:
  MAP (\bb. (bb.bb_label, MAP (\i. i.inst_id) bb.bb_instructions))
      (remove_unused_function at_window_end).fn_blocks =
    [("bb0",[0;1;2;4;5])]
Proof
  EVAL_TAC
QED

Definition inside_window_def:
  inside_window = mk_raw_function "bb0"
    [<| bb_label := "bb0"; bb_instructions :=
      [mk_inst 0 CALLDATALOAD [Lit 0w] ["a"];
       mk_inst 1 ISZERO [Var "a"] ["f"];
       mk_inst 2 ASSERT [Var "f"] [];
       mk_inst 3 MLOAD [Lit 0w] ["r"];
       mk_inst 4 ASSERT [Var "f"] [];
       mk_inst 5 LT [Var "r"; Var "r"] ["g"];
       mk_inst 6 ASSERT [Var "g"] [];
       mk_inst 7 STOP [] []] |>]
End

Theorem inside_window_cse:
  (HD (cse_function inside_window).fn_blocks).bb_instructions =
  [mk_inst 0 CALLDATALOAD [Lit 0w] ["a"];
   mk_inst 1 ISZERO [Var "a"] ["f"];
   mk_inst 2 ASSERT [Var "f"] [];
   mk_inst 3 MLOAD [Lit 0w] ["r"];
   mk_inst 5 LT [Var "r"; Var "r"] ["g"];
   mk_inst 6 ASSERT [Var "g"] [];
   mk_inst 7 STOP [] []]
Proof
  EVAL_TAC
QED

Triviality inside_window_input_anchor:
  read_window_anchored (HD inside_window.fn_blocks).bb_instructions 3 6
Proof
  rewrite_tac[trial_bound_anchor] >> EVAL_TAC >> simp[] >>
  irule anchored_before_use >> qexistsl_tac [`2`,`2`] >>
  simp[trial_bound_writes] >> EVAL_TAC
QED

Theorem inside_window_anchors:
  read_window_anchored (HD inside_window.fn_blocks).bb_instructions 3 6 /\
  ~read_window_anchored (HD (cse_function inside_window).fn_blocks).bb_instructions 3 6 /\
  read_window_anchored (HD (cse_function inside_window).fn_blocks).bb_instructions 3 5
Proof
  simp[inside_window_input_anchor, inside_window_cse, trial_bound_anchor] >>
  EVAL_TAC >> simp[]
QED

Definition read_cut_def:
  read_cut = update_var "f" 1w (update_var "a" 0w (init_venom_state "bb0"))
             with vs_inst_idx := 3
End

Triviality read_cut_idx[simp]:
  read_cut.vs_inst_idx = 3
Proof
  simp[read_cut_def]
QED

Triviality trial_decode_at_read:
  3 < LENGTH bb.bb_instructions /\
  EL 3 bb.bb_instructions = mk_inst rid MLOAD [Lit 0w] ["r"] ==>
  (decode_abort_prefix_at bb read_cut <=>
   ?m. read_window_anchored bb.bb_instructions 3 m /\
       !v. pure_decode_run (TAKE (m - 3) (DROP 4 bb.bb_instructions))
         (update_var "r" v (update_var "r" (mload 0 read_cut) read_cut)
            with vs_inst_idx := 4))
Proof
  strip_tac >> simp[decode_abort_prefix_at_def, mk_inst_def] >>
  simp[Once step_inst_base_def, exec_read1_def, eval_operand_def]
QED

val prefix_ss =
  [pure_decode_run_def, decode_fault_at_def, pure_decode_opcode_def,
   operand_only_opcode_def, step_inst_base_opcode_eqs, exec_pure2_def,
   eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE, mk_inst_def,
   bool_to_word_def, read_cut_def, mk_raw_function_def];

Theorem inside_window_prefix:
  decode_abort_prefix_at (HD inside_window.fn_blocks) read_cut /\
  decode_abort_prefix_at (HD (cse_function inside_window).fn_blocks) read_cut
Proof
  `3 < LENGTH (HD inside_window.fn_blocks).bb_instructions /\
   EL 3 (HD inside_window.fn_blocks).bb_instructions =
      mk_inst 3 MLOAD [Lit 0w] ["r"]` by EVAL_TAC >>
  `3 < LENGTH (HD (cse_function inside_window).fn_blocks).bb_instructions /\
   EL 3 (HD (cse_function inside_window).fn_blocks).bb_instructions =
      mk_inst 3 MLOAD [Lit 0w] ["r"]` by (simp[inside_window_cse] >> EVAL_TAC) >>
  imp_res_tac trial_decode_at_read >> conj_tac
  >- (once_asm_rewrite_tac[] >> qexists_tac `6` >>
      simp[inside_window_input_anchor] >>
      simp (inside_window_def :: prefix_ss)) >>
  once_asm_rewrite_tac[] >> qexists_tac `5` >>
  simp[inside_window_anchors] >> simp (inside_window_cse :: prefix_ss)
QED

Theorem terminal_window_first_assert_aborts:
  step_inst_base (EL 2 (HD at_window_end.fn_blocks).bb_instructions)
     (update_var "f" 0w s) =
    Abort Revert_abort (revert_state (set_returndata [] (update_var "f" 0w s)))
Proof
  simp[at_window_end_def, mk_raw_function_def, Once step_inst_base_def, mk_inst_def,
       eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

Triviality terminal_window_only_m:
  read_window_anchored (HD at_window_end.fn_blocks).bb_instructions 3 m ==> m = 4
Proof
  simp[read_window_anchored_def, at_window_end_def, mk_raw_function_def] >>
  strip_tac >> `m = 4 \/ m = 5` by decide_tac >> gvs[mk_inst_def]
QED

Triviality terminal_window_no_m:
  ~read_window_anchored (HD (cse_function at_window_end).fn_blocks).bb_instructions 3 m
Proof
  `LENGTH (HD (cse_function at_window_end).fn_blocks).bb_instructions = 5`
    by EVAL_TAC >>
  strip_tac >> fs[read_window_anchored_def] >>
  `m = 4` by decide_tac >> gvs[] >>
  qpat_x_assum `(EL 4 _).inst_opcode = ASSERT` mp_tac >> EVAL_TAC
QED

Theorem terminal_window_prefix:
  ~decode_abort_prefix_at (HD at_window_end.fn_blocks) read_cut /\
  ~decode_abort_prefix_at (HD (cse_function at_window_end).fn_blocks) read_cut
Proof
  `3 < LENGTH (HD at_window_end.fn_blocks).bb_instructions /\
   EL 3 (HD at_window_end.fn_blocks).bb_instructions =
       mk_inst 3 MLOAD [Lit 0w] ["r"]` by EVAL_TAC >>
  `3 < LENGTH (HD (cse_function at_window_end).fn_blocks).bb_instructions /\
   EL 3 (HD (cse_function at_window_end).fn_blocks).bb_instructions =
       mk_inst 3 MLOAD [Lit 0w] ["r"]` by EVAL_TAC >>
  imp_res_tac trial_decode_at_read >> once_asm_rewrite_tac[] >>
  simp[terminal_window_no_m] >>
  gen_tac >> Cases_on `read_window_anchored (HD at_window_end.fn_blocks).bb_instructions 3 m` >>
  simp[] >> drule terminal_window_only_m >> strip_tac >> gvs[] >>
  qexists_tac `0w` >>
  simp (at_window_end_def :: prefix_ss)
QED
