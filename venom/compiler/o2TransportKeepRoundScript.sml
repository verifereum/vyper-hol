Theory o2TransportKeepRound
Ancestors
  o2TransportDriver o2TransportKeep o2RoundKeepFixtures o2InstanceKeepReplay o2InstanceKeepReplayFixture
  o2InstanceKeepGasDload o2InstanceKeepGasDloadFixture assignElimDefs removeUnusedDefs
  removeUnusedProofs unitMemInv decodeStopReach decodeAbortDefs o2FramePullbackTrial
  ptrDiscipline contextCodegenRel stateFrame venomState venomExecSemantics venomInst
  frameAllocationOwnership contextRawReachable concretizePtrCoverageStaticMemReachability
  ptrDisciplineEmptyTaint unitTransformDefs contextActiveInstProps o1PassContract passSimulationDefs venomWf venomInstProps finite_map list rich_list words relation While
  passTransform dfAnalyzeDefs worklistStepCompute worklistDefs cfgDefs passSharedDefs
Libs
  finite_mapLib

val () = computeLib.upd_compset finite_mapLib.add_finite_map_compset;
val () = computeLib.temp_set_EVAL_skip boolSyntax.conditional (SOME 1);
val () = computeLib.add_funs [FLOOKUP_EMPTY, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT,
  eval_phis_def, phi_prefix_length_def, active_inst_def, enters_block_def,
  lookup_block_def, FIND_thm, lookup_function_def, def_dominates_uses_def, WHILE,
  OWHILE_THM, numTheory.NOT_SUC, prim_recTheory.PRE, FUNION_FEMPTY_1,
  FUNION_FEMPTY_2, FUNION_FUPDATE_1, FLOOKUP_FUNION];
Theorem kp_prefix_read_actual_pass:
  remove_unused_context_with remove_unused_keep_alloca_op (kp_prefix_read_context T) =
    kp_prefix_read_context F
Proof
  EVAL_TAC
QED

Theorem kp_dead_read_actual_pass:
  remove_unused_context_with remove_unused_keep_alloca_op (kp_dead_read_context T) =
    kp_dead_read_context F
Proof
  EVAL_TAC
QED

Theorem gas_dload_cut_matched:
  pullback_or_stopped (\G tn fn i s. ~decode_stop G tn fn s) (gas_dload_start gas_dload_max)
    (gas_dload_context T) (keep_pair (gas_dload_context F) $=)
    [] [] (gas_dload_prov gas_dload_max) (gas_dload_taint gas_dload_max)
    gas_dload_entry gas_dload_read (gas_dload_cut gas_dload_max)
Proof
  simp[pullback_or_stopped_def] >> disj1_tac >>
  simp[pullback_at_def] >>
  qexistsl_tac [`[]`, `[]`, `gas_dload_prov gas_dload_max`,
    `gas_dload_taint gas_dload_max`, `gas_dload_entry`, `gas_dload_read`,
    `gas_dload_cut gas_dload_max`] >>
  simp[gas_dload_reaches_read, keep_pair_def, keep_frames_agree_def,
       keep_state_agrees_def, keep_ghosts_def] >>
  `gas_dload_prov gas_dload_max = FEMPTY` by EVAL_TAC >>
  `DRESTRICT (gas_dload_taint gas_dload_max).t_var (set (fn_ir_vars gas_dload_entry)) =
    (gas_dload_taint gas_dload_max).t_var` by EVAL_TAC >>
  asm_simp_tac std_ss [FLOOKUP_EMPTY] >>
  simp[decode_stop_def, in_decode_abort_prefix_def] >>
  EVAL_TAC >>
  simp[decode_abort_prefix_at_def, pure_decode_run_def, decode_fault_at_def,
       pure_decode_opcode_def, operand_only_opcode_def] >> EVAL_TAC
QED

Triviality ae_window_code:
  (EL 0 (assign_elim_function ae_window_fn).fn_blocks).bb_instructions =
    [mk_inst 0 CALLDATALOAD [Lit 4w] ["x"];
     mk_inst 2 MLOAD [Var "x"] ["m"];
     mk_inst 3 LT [Var "m"; Var "x"] ["z"];
     mk_inst 4 ASSERT [Var "z"] [];
     mk_inst 5 STOP [] []]
Proof
  EVAL_TAC >> simp[pred_setTheory.IN_APP, DRESTRICT_FEMPTY, FLOOKUP_UPDATE]
QED

Triviality window_indices:
  (k:num) < p /\ p <= k + 3 ==> p = k + 1 \/ p = k + 2 \/ p = k + 3
Proof
  decide_tac
QED

Triviality window_inputs:
  (k:num) < p /\ p <= k + 2 ==> p = k + 1 \/ p = k + 2
Proof
  decide_tac
QED

val window_check_tac =
  simp[read_window_anchored_def, kp_prefix_read_fn_def, ae_window_fn_def,
       ae_window_code,
       mk_raw_function_def] >>
  rpt strip_tac >>
  imp_res_tac window_inputs >> imp_res_tac window_indices >>
  gvs[pure_decode_opcode_def, operand_only_opcode_def, mk_inst_def];

Triviality kp_prefix_window:
  read_window_anchored (HD (kp_prefix_read_fn src).fn_blocks).bb_instructions
    0 (if src then 3 else 2)
Proof
  Cases_on `src` >> window_check_tac >>
  disj1_tac
  >- (qexists_tac `0` >> simp[])
  >- (qexists_tac `2` >> simp[]) >>
  qexists_tac `1` >> simp[]
QED

Triviality literal_assert_stop:
  fn.fn_blocks = [bb] /\ bb.bb_label = t.vs_current_bb /\
  DROP t.vs_inst_idx bb.bb_instructions = mk_inst id ASSERT [Lit 0w] [] :: rest ==>
  decode_stop G tn fn t
Proof
  strip_tac >>
  `t.vs_inst_idx < LENGTH bb.bb_instructions /\
   EL t.vs_inst_idx bb.bb_instructions = mk_inst id ASSERT [Lit 0w] []` by
    (Cases_on `t.vs_inst_idx < LENGTH bb.bb_instructions`
     >- (gvs[rich_listTheory.DROP_CONS_EL]) >>
     fs[GSYM arithmeticTheory.NOT_LESS, DROP_LENGTH_TOO_LONG]) >>
  simp[decode_stop_def, in_decode_abort_prefix_def, decode_prefix_reloc_ok_def,
       decode_abort_prefix_at_def, lookup_block_def, FIND_thm, mk_inst_def,
       pure_decode_run_def, decode_fault_at_def, eval_operand_def]
QED

Triviality replay_target_stop:
  t.vs_current_bb = "entry" /\ t.vs_inst_idx = 0 ==>
  decode_stop G tn (keep_replay_fn F) t
Proof
  strip_tac >> irule literal_assert_stop >>
  simp[keep_replay_fn_def, mk_raw_function_def, keep_replay_assert_def] >>
  qexists_tac `1` >> simp[]
QED

Triviality replay_source_entry_for_round:
  frame_reachable_while keep_replay_guard (keep_replay_start []) (keep_replay_context T)
    [] [] FEMPTY entry_taint (keep_replay_fn T) keep_replay_add (keep_replay_start [])
Proof
  mp_tac (Q.SPECL [`keep_replay_guard`, `keep_replay_start []`, `keep_replay_context T`,
    `"entry"`, `keep_replay_fn T`, `"entry"`, `keep_replay_add`, `keep_replay_start []`]
    frame_reachable_while_entry) >>
  EVAL_TAC >> simp[eval_phis_def, phi_prefix_length_def, EXISTS_OR_THM,
                   LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR]
QED

Theorem keep_replay_entry_pullback:
  pullback_or_stopped keep_replay_guard (keep_replay_start []) (keep_replay_context T)
    (keep_pair (keep_replay_context F) $=)
    [] [] FEMPTY entry_taint (keep_replay_fn F) keep_replay_assert (keep_replay_start [])
Proof
  simp[pullback_or_stopped_def] >> disj2_tac >>
  conj_tac
  >- (irule replay_target_stop >> EVAL_TAC) >>
  qexistsl_tac [`[]`, `[]`, `FEMPTY`, `entry_taint`, `keep_replay_fn T`,
    `keep_replay_add`, `keep_replay_start []`] >>
  simp[replay_source_entry_for_round, alloc_bound_ok_def]
QED

Triviality replay_same_abort:
  !src fuel.
    run_context (SUC fuel) (keep_replay_context src) (keep_replay_start []) =
      Abort Revert_abort
        (revert_state (keep_replay_start [] with
          <|vs_vars := if src then FEMPTY |+ ("dead", 0w) else FEMPTY;
            vs_inst_idx := if src then 1 else 0|>))
Proof
  Cases >> gen_tac >>
  simp[run_context_def, run_function_def, keep_replay_context_def, mk_venom_context_def,
       lookup_function_def, FIND_thm, keep_replay_fn_def, mk_raw_function_def,
       fn_entry_label_def, entry_block_def, Once run_blocks_def, lookup_block_def, eval_phis_def,
       phi_prefix_length_def, keep_replay_start_def, init_venom_state_def,
       keep_replay_add_def, keep_replay_assert_def, mk_inst_def] >>
  simp[Once exec_block_def, get_instruction_def] >> EVAL_TAC >> simp[WORD_ADD_0]
QED

Triviality stopped_entry_only:
  C.ctx_entry = SOME name /\
  lookup_function name C.ctx_functions = SOME func /\
  fn_entry_label func = SOME label /\
  (!s. enters_block func
         (vs with <|vs_prev_bb := NONE; vs_current_bb := label; vs_inst_idx := 0|>) s ==>
       s = vs) /\
  (!i. active_inst func i vs ==> i = inst) /\
  ~Q FEMPTY entry_taint func inst vs ==>
  !stk PG G tn fn i s. frame_reachable_while Q vs C stk PG G tn fn i s ==>
    stk = [] /\ PG = [] /\ G = FEMPTY /\ tn = entry_taint /\ fn = func /\ i = inst /\ s = vs
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`Q'` |-> `Q`, `vs'` |-> `vs`, `C'` |-> `C`, `R` |->
    `\stk PG G tn fn i s.
      stk = [] /\ PG = [] /\ G = FEMPTY /\ tn = entry_taint /\ fn = func /\ i = inst /\ s = vs`]
    frame_pullback_rel)) >>
  impl_tac
  >- (simp[pullback_cases_def, pullback_return_case_def] >>
      rpt gen_tac >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  simp[]
QED

Triviality replay_target_entry_only:
  !stk PG G tn fn i s.
    frame_reachable_while keep_replay_guard (keep_replay_start []) (keep_replay_context F)
      stk PG G tn fn i s ==>
    stk = [] /\ PG = [] /\ G = FEMPTY /\ tn = entry_taint /\
    fn = keep_replay_fn F /\ i = keep_replay_assert /\ s = keep_replay_start []
Proof
  mp_tac (Q.INST [`C` |-> `keep_replay_context F`, `Q` |-> `keep_replay_guard`,
      `vs` |-> `keep_replay_start []`, `func` |-> `keep_replay_fn F`,
      `inst` |-> `keep_replay_assert`, `name` |-> `"entry"`, `label` |-> `"entry"`]
      stopped_entry_only) >>
  impl_tac
  >- (simp[keep_replay_guard_def] >> EVAL_TAC >>
      simp[eval_phis_def, phi_prefix_length_def, pure_decode_run_def,
           decode_fault_at_def, eval_operand_def]) >>
  simp[]
QED

Theorem keep_replay_stage:
  !D. ctx_sim_fuel I D (keep_replay_context T) (keep_replay_context F)
        (keep_replay_start []) (keep_replay_start []) /\
      !stk' PG' G' tn' fn' j t.
        frame_reachable_while keep_replay_guard (keep_replay_start []) (keep_replay_context F)
          stk' PG' G' tn' fn' j t ==>
        pullback_or_stopped keep_replay_guard (keep_replay_start []) (keep_replay_context T)
          (keep_pair (keep_replay_context F) $=) stk' PG' G' tn' fn' j t
Proof
  gen_tac >> conj_tac
  >- (simp[ctx_sim_fuel_def] >> Cases
      >- (EVAL_TAC >> simp[terminates_def]) >>
      simp[replay_same_abort, dead_result_rel_def]) >>
  rpt gen_tac >> strip_tac >>
  drule replay_target_entry_only >> strip_tac >> gvs[keep_replay_entry_pullback]
QED

Triviality anchored_at_read_operand:
  MEM (Var v) (EL k insts).inst_operands /\ ~writes_between insts v k p /\ k <= p ==>
  anchored_before insts k p v
Proof
  strip_tac >> irule anchored_before_use >>
  qexistsl_tac [`k`, `k`] >>
  Cases_on `k = p` >> gvs[arithmeticTheory.MIN_DEF, arithmeticTheory.MAX_DEF,
    arithmeticTheory.LESS_OR_EQ]
QED

Theorem ae_window_anchor:
  read_window_anchored (EL 0 ae_window_fn.fn_blocks).bb_instructions 2 4 /\
  read_window_anchored
    (EL 0 (assign_elim_function ae_window_fn).fn_blocks).bb_instructions 1 3
Proof
  window_check_tac
  >- (disj1_tac >> qexists_tac `2` >> simp[])
  >- (disj2_tac >> irule anchored_before_use >> qexistsl_tac [`2`, `1`] >>
      simp[writes_between_def] >>
      conj_tac
      >- (gen_tac >> CCONTR_TAC >> gvs[] >>
          `i = 1 \/ i = 2` by decide_tac >> gvs[]) >>
      irule RTC_SINGLE >> simp[pure_dda_step_def, pure_decode_opcode_def,
        operand_only_opcode_def, writes_between_def] >> decide_tac)
  >- (disj1_tac >> qexists_tac `3` >> simp[])
  >- (disj1_tac >> qexists_tac `1` >> simp[])
  >- (disj2_tac >> irule anchored_at_read_operand >>
      simp[writes_between_def] >> gen_tac >> CCONTR_TAC >> gvs[] >>
      `i = 1` by decide_tac >> gvs[]) >>
  disj1_tac >> qexists_tac `2` >> simp[]
QED

Triviality ae_window_xblock_cfg:
  (cfg_analyze ae_window_xblock_fn).cfg_dfs_pre = ["entry"; "a"; "b"] /\
  cfg_preds_of (cfg_analyze ae_window_xblock_fn) "entry" = [] /\
  cfg_preds_of (cfg_analyze ae_window_xblock_fn) "a" = ["entry"] /\
  cfg_preds_of (cfg_analyze ae_window_xblock_fn) "b" = ["a"] /\
  cfg_succs_of (cfg_analyze ae_window_xblock_fn) "entry" = ["a"] /\
  cfg_succs_of (cfg_analyze ae_window_xblock_fn) "a" = ["b"] /\
  cfg_succs_of (cfg_analyze ae_window_xblock_fn) "b" = [] /\
  fn_entry_label ae_window_xblock_fn = SOME "entry" /\
  MAP (\bb. bb.bb_label) ae_window_xblock_fn.fn_blocks = ["entry"; "a"; "b"] /\
  phi_used_vars ae_window_xblock_fn = {}
Proof
  EVAL_TAC >> simp[]
QED

Triviality ae_window_xblock_lookup_code:
  (case lookup_block lbl ae_window_xblock_fn.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions) =
  if lbl = "entry" then [mk_inst 0 CALLDATALOAD [Lit 4w] ["x"]; mk_inst 1 JMP [Label "a"] []]
  else if lbl = "a" then [mk_inst 2 ASSIGN [Var "x"] ["y"]; mk_inst 3 JMP [Label "b"] []]
  else if lbl = "b" then [mk_inst 4 MLOAD [Var "y"] ["m"]; mk_inst 5 LT [Var "m"; Var "y"] ["z"];
        mk_inst 6 ASSERT [Var "z"] []; mk_inst 7 STOP [] []]
  else []
Proof
  rw[ae_window_xblock_fn_def, mk_raw_function_def, lookup_block_def, FIND_thm]
QED

val ae_worklist_step =
  simp[Once WHILE, wl_step_cons, df_process_block_def,
    df_joined_val_def, df_boundary_def, df_fold_block_def, df_fold_forward_def,
    copy_prop_join_def, copy_prop_join_raw_def, copy_agree_def, copy_prop_transfer_def,
    copy_prop_edge_transfer_def, inst_defs_def, is_forwardable_assign_def,
    FLOOKUP_UPDATE, mk_inst_def, ae_window_xblock_cfg, ae_window_xblock_lookup_code,
    pred_setTheory.IN_APP];

Triviality ae_window_xblock_analysis:
  df_at NONE (copy_prop_analyze ae_window_xblock_fn) "a" 1 =
    SOME (FEMPTY |+ ("y", Var "x")) /\
  df_at NONE (copy_prop_analyze ae_window_xblock_fn) "b" 0 =
    SOME (FEMPTY |+ ("y", Var "x")) /\
  df_at NONE (copy_prop_analyze ae_window_xblock_fn) "b" 1 =
    SOME (FEMPTY |+ ("y", Var "x")) /\
  df_at NONE (copy_prop_analyze ae_window_xblock_fn) "b" 2 =
    SOME (FEMPTY |+ ("y", Var "x")) /\
  df_at NONE (copy_prop_analyze ae_window_xblock_fn) "b" 3 =
    SOME (FEMPTY |+ ("y", Var "x"))
Proof
  simp[copy_prop_analyze_def, df_analyze_def, wl_iterate_def, ae_window_xblock_cfg] >>
  simp[init_df_state_def] >>
  qmatch_goalsub_abbrev_tac `df_populate_inst Forward NONE copy_prop_join copy_prop_transfer
    copy_prop_edge_transfer {} (SOME ("entry",SOME FEMPTY)) (cfg_analyze ae_window_xblock_fn)
    ae_window_xblock_fn.fn_blocks ["entry"; "a"; "b"] boundary` >>
  `boundary = <|ds_inst := FEMPTY;
    ds_boundary := FEMPTY |+ ("entry", NONE) |+ ("a", NONE) |+ ("b", NONE) |+
      ("entry", SOME FEMPTY) |+ ("a", SOME (FEMPTY |+ ("y", Var "x"))) |+
      ("b", SOME (FEMPTY |+ ("y", Var "x")))|>` by
    (simp[Abbr `boundary`] >>
     ae_worklist_step >> ae_worklist_step >> ae_worklist_step >> ae_worklist_step >>
     ae_worklist_step) >>
  simp[df_populate_inst_def] >>
  simp[df_joined_val_def, df_boundary_def, df_fold_block_def,
    df_fold_forward_def, copy_prop_join_def, copy_prop_transfer_def, copy_prop_edge_transfer_def,
    inst_defs_def, is_forwardable_assign_def, ae_window_xblock_lookup_code, mk_inst_def,
    df_at_def, FLOOKUP_UPDATE, df_flookup_funion, ae_window_xblock_cfg, pred_setTheory.IN_APP]
QED

Triviality ae_window_xblock_code:
  (EL 1 (assign_elim_function ae_window_xblock_fn).fn_blocks).bb_instructions =
    [mk_inst 3 JMP [Label "b"] []] /\
  (EL 2 (assign_elim_function ae_window_xblock_fn).fn_blocks).bb_instructions =
    [mk_inst 4 MLOAD [Var "x"] ["m"];
     mk_inst 5 LT [Var "m"; Var "x"] ["z"];
     mk_inst 6 ASSERT [Var "z"] []; mk_inst 7 STOP [] []]
Proof
  simp[assign_elim_function_def, analysis_function_transform_def, function_map_transform_def,
       clear_nops_function_def, ae_window_xblock_cfg] >>
  qabbrev_tac `copies = copy_prop_analyze ae_window_xblock_fn` >>
  `df_at NONE copies "a" 1 = SOME (FEMPTY |+ ("y", Var "x")) /\
   df_at NONE copies "b" 0 = SOME (FEMPTY |+ ("y", Var "x")) /\
   df_at NONE copies "b" 1 = SOME (FEMPTY |+ ("y", Var "x")) /\
   df_at NONE copies "b" 2 = SOME (FEMPTY |+ ("y", Var "x")) /\
   df_at NONE copies "b" 3 = SOME (FEMPTY |+ ("y", Var "x"))` by
     simp[Abbr `copies`, ae_window_xblock_analysis] >>
  simp[analysis_block_transform_def, ae_window_xblock_fn_def,
       mk_raw_function_def, assign_elim_inst_def, is_forwardable_assign_def, clear_nops_block_def,
       unwrap_copies_def, subst_op_map_def, mk_nop_inst_def, mk_inst_def, FLOOKUP_UPDATE]
QED

Theorem ae_window_xblock_anchor:
  read_window_anchored (EL 2 ae_window_xblock_fn.fn_blocks).bb_instructions 0 2 /\
  read_window_anchored (EL 2 (assign_elim_function ae_window_xblock_fn).fn_blocks).bb_instructions 0 2
Proof
  simp[ae_window_xblock_code, ae_window_xblock_fn_def, mk_raw_function_def] >>
  window_check_tac
  >- (irule anchored_at_read_operand >> simp[writes_between_def] >>
      gen_tac >> CCONTR_TAC >> gvs[] >> `i = 0` by decide_tac >> gvs[])
  >- (disj1_tac >> qexists_tac `1` >> simp[])
  >- (irule anchored_at_read_operand >> simp[writes_between_def] >>
      gen_tac >> CCONTR_TAC >> gvs[] >> `i = 0` by decide_tac >> gvs[]) >>
  disj1_tac >> qexists_tac `1` >> simp[]
QED

Triviality kp_prefix_abort_window:
  ?m post out.
    read_window_anchored (HD (kp_prefix_read_fn src).fn_blocks).bb_instructions 0 m /\
    step_inst_base (HD (HD (kp_prefix_read_fn src).fn_blocks).bb_instructions) s = OK post /\
    (HD (HD (kp_prefix_read_fn src).fn_blocks).bb_instructions).inst_outputs = [out] /\
    !v. pure_decode_run
       (TAKE m (TL (HD (kp_prefix_read_fn src).fn_blocks).bb_instructions))
       (update_var out v post with vs_inst_idx := n)
Proof
  qexistsl_tac [`if src then 3 else 2`, `update_var "m" (mload 0 s) s`, `"m"`] >>
  simp[kp_prefix_window] >>
  Cases_on `src` >>
  simp[kp_prefix_read_fn_def, mk_raw_function_def, mk_inst_def,
       step_inst_base_opcode_eqs, exec_read1_def, eval_operand_def] >>
  simp[pure_decode_run_def, pure_decode_opcode_def, operand_only_opcode_def,
       decode_fault_at_def, step_inst_base_opcode_eqs, exec_pure2_def,
       eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE, WORD_AND_CLAUSES] >>
  metis_tac[]
QED

val prefix_windows =
  map (GEN_ALL o SIMP_RULE (srw_ss()) [kp_prefix_read_fn_def, mk_raw_function_def, mk_inst_def])
    [Q.INST [`src` |-> `T`] kp_prefix_abort_window,
     Q.INST [`src` |-> `F`] kp_prefix_abort_window];

Triviality kp_prefix_stop:
  t.vs_current_bb = "entry" /\ t.vs_inst_idx = 0 ==>
  decode_stop G tn (kp_prefix_read_fn src) t
Proof
  strip_tac >> Cases_on `src` >>
  simp ([decode_stop_def, in_decode_abort_prefix_def, decode_prefix_reloc_ok_def,
       decode_abort_prefix_at_def, lookup_block_def, FIND_thm, kp_prefix_read_fn_def,
       mk_raw_function_def, mk_inst_def] @ prefix_windows)
QED

Triviality kp_prefix_entry_data:
  !src.
    (kp_prefix_read_context src).ctx_entry = SOME "entry" /\
    lookup_function "entry" (kp_prefix_read_context src).ctx_functions =
      SOME (kp_prefix_read_fn src) /\
    fn_entry_label (kp_prefix_read_fn src) = SOME "entry" /\
    (!s. enters_block (kp_prefix_read_fn src)
      (keep_replay_start [] with
        <|vs_prev_bb := NONE; vs_current_bb := "entry"; vs_inst_idx := 0|>) s <=>
      s = keep_replay_start []) /\
    (!i. active_inst (kp_prefix_read_fn src) i (keep_replay_start []) <=>
         i = mk_inst 0 MLOAD [Lit 0w] ["m"])
Proof
  Cases >> EVAL_TAC >>
  simp[eval_phis_def, phi_prefix_length_def, EXISTS_OR_THM,
       LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR]
QED

Triviality kp_prefix_entry:
  !src. frame_reachable_while keep_replay_guard (keep_replay_start []) (kp_prefix_read_context src)
    [] [] FEMPTY entry_taint (kp_prefix_read_fn src) (mk_inst 0 MLOAD [Lit 0w] ["m"])
    (keep_replay_start [])
Proof
  gen_tac >>
  mp_tac (Q.SPECL [`keep_replay_guard`, `keep_replay_start []`, `kp_prefix_read_context src`,
    `"entry"`, `kp_prefix_read_fn src`, `"entry"`, `mk_inst 0 MLOAD [Lit 0w] ["m"]`,
    `keep_replay_start []`] frame_reachable_while_entry) >>
  simp[kp_prefix_entry_data]
QED

Triviality kp_start_idx:
  (keep_replay_start []).vs_current_bb = "entry" /\ (keep_replay_start []).vs_inst_idx = 0
Proof
  EVAL_TAC
QED

Triviality kp_prefix_entry_only:
  !src stk PG G tn fn i s.
    frame_reachable_while keep_replay_guard (keep_replay_start []) (kp_prefix_read_context src)
      stk PG G tn fn i s ==>
    stk = [] /\ PG = [] /\ G = FEMPTY /\ tn = entry_taint /\
    fn = kp_prefix_read_fn src /\ i = mk_inst 0 MLOAD [Lit 0w] ["m"] /\
    s = keep_replay_start []
Proof
  gen_tac >>
  mp_tac (Q.INST [`C` |-> `kp_prefix_read_context src`, `Q` |-> `keep_replay_guard`,
      `vs` |-> `keep_replay_start []`, `func` |-> `kp_prefix_read_fn src`,
      `inst` |-> `mk_inst 0 MLOAD [Lit 0w] ["m"]`, `name` |-> `"entry"`, `label` |-> `"entry"`]
      stopped_entry_only) >>
  simp[kp_prefix_entry_data, keep_replay_guard_def, kp_start_idx, kp_prefix_stop]
QED

Theorem kp_prefix_read_pullback:
  !stk' PG' G' tn' fn' j t.
    frame_reachable_while keep_replay_guard (keep_replay_start []) (kp_prefix_read_context F)
      stk' PG' G' tn' fn' j t ==>
    pullback_or_stopped keep_replay_guard (keep_replay_start []) (kp_prefix_read_context T)
      (keep_pair (kp_prefix_read_context F) $=) stk' PG' G' tn' fn' j t
Proof
  rpt gen_tac >> strip_tac >>
  drule kp_prefix_entry_only >> strip_tac >> gvs[] >>
  simp[pullback_or_stopped_def] >> disj2_tac >>
  simp[kp_prefix_stop, kp_start_idx] >>
  qexistsl_tac [`[]`, `[]`, `FEMPTY`, `entry_taint`, `kp_prefix_read_fn T`,
    `mk_inst 0 MLOAD [Lit 0w] ["m"]`, `keep_replay_start []`] >>
  simp[kp_prefix_entry, alloc_bound_ok_def]
QED

Triviality replay_assert_active_stop:
  active_inst (keep_replay_fn F) keep_replay_assert t ==>
  decode_stop G tn (keep_replay_fn F) t
Proof
  strip_tac >> irule replay_target_stop >>
  fs[active_inst_def, get_instruction_def, lookup_block_def, FIND_thm,
     keep_replay_fn_def, mk_raw_function_def] >>
  `t.vs_inst_idx = 0 \/ t.vs_inst_idx = 1` by decide_tac >>
  gvs[keep_replay_assert_def, mk_inst_def, instruction_component_equality]
QED

Theorem keep_replay_stop_transfer:
  stop_transfer_prefix keep_replay_guard (keep_replay_start []) (keep_replay_context T) $=
    (keep_deleted (keep_replay_context F)) (keep_frames_agree (keep_replay_context F) $=)
Proof
  rw[stop_transfer_prefix_def] >>
  drule keep_replay_source_entry_only >> strip_tac >> gvs[kp_start_idx] >>
  `lookup_function (keep_replay_fn T).fn_name (keep_replay_context F).ctx_functions =
    SOME (keep_replay_fn F)` by EVAL_TAC >>
  fs[keep_frames_agree_def] >>
  `bb = HD (keep_replay_fn T).fn_blocks` by
    fs[lookup_block_def, FIND_thm, keep_replay_fn_def, mk_raw_function_def,
       keep_replay_start_def, init_venom_state_def] >>
  gvs[] >>
  `k = 0 \/ k = 1 \/ k = 2` by
    (fs[keep_replay_fn_def, mk_raw_function_def] >> decide_tac) >>
  pop_assum strip_assume_tac >>
  gvs[keep_replay_fn_def, mk_raw_function_def]
  >- (drule active_inst_mem_fn_insts >> EVAL_TAC)
  >- (irule (SIMP_RULE (srw_ss()) [keep_replay_fn_def, mk_raw_function_def]
        replay_assert_active_stop) >> simp[]) >>
  qpat_x_assum `!p. _ ==> keep_deleted _ _ _` (qspec_then `1` mp_tac) >>
  simp[keep_deleted_def, keep_replay_context_def, mk_venom_context_def,
       lookup_function_def, FIND_thm, fn_insts_def, fn_insts_blocks_def,
       keep_replay_fn_def, mk_raw_function_def]
QED

Triviality kp_prefix_mload_active_stop:
  active_inst (kp_prefix_read_fn F) (mk_inst 0 MLOAD [Lit 0w] ["m"]) t ==>
  decode_stop G tn (kp_prefix_read_fn F) t
Proof
  strip_tac >> irule kp_prefix_stop >>
  fs[active_inst_def, get_instruction_def, lookup_block_def, FIND_thm,
     kp_prefix_read_fn_def, mk_raw_function_def] >>
  `t.vs_inst_idx = 0 \/ t.vs_inst_idx = 1 \/ t.vs_inst_idx = 2 \/ t.vs_inst_idx = 3` by
    decide_tac >>
  gvs[mk_inst_def, instruction_component_equality]
QED

Theorem kp_prefix_read_stop_transfer:
  stop_transfer_prefix keep_replay_guard (keep_replay_start []) (kp_prefix_read_context T) $=
    (keep_deleted (kp_prefix_read_context F)) (keep_frames_agree (kp_prefix_read_context F) $=)
Proof
  rw[stop_transfer_prefix_def] >>
  drule kp_prefix_entry_only >> strip_tac >> gvs[kp_start_idx] >>
  `lookup_function (kp_prefix_read_fn T).fn_name (kp_prefix_read_context F).ctx_functions =
    SOME (kp_prefix_read_fn F)` by EVAL_TAC >>
  fs[keep_frames_agree_def] >>
  `bb = HD (kp_prefix_read_fn T).fn_blocks` by
    fs[lookup_block_def, FIND_thm, kp_prefix_read_fn_def, mk_raw_function_def,
       keep_replay_start_def, init_venom_state_def] >>
  gvs[] >>
  Cases_on `k = 0`
  >- (fs[kp_prefix_read_fn_def, mk_raw_function_def] >>
      irule (SIMP_RULE (srw_ss()) [kp_prefix_read_fn_def, mk_raw_function_def]
        kp_prefix_mload_active_stop) >> simp[]) >>
  qpat_x_assum `!p. _ ==> keep_deleted _ _ _` (qspec_then `0` mp_tac) >>
  simp[keep_deleted_def, kp_prefix_read_context_def, kp_prefix_read_fn_def,
       mk_raw_function_def, mk_venom_context_def, lookup_function_def, FIND_thm,
       fn_insts_def, fn_insts_blocks_def]
QED

Triviality dead_read_target_assert_stop:
  active_inst (kp_dead_read_fn F) (mk_inst 1 ASSERT [Lit 0w] []) t ==>
  decode_stop G tn (kp_dead_read_fn F) t
Proof
  strip_tac >> irule literal_assert_stop >>
  fs[active_inst_def, get_instruction_def, lookup_block_def, FIND_thm,
     kp_dead_read_fn_def, mk_raw_function_def] >>
  `t.vs_inst_idx = 0 \/ t.vs_inst_idx = 1` by decide_tac >>
  gvs[mk_inst_def, instruction_component_equality]
QED

Theorem kp_dead_read_stop_transfer:
  stop_transfer_prefix keep_replay_guard (keep_replay_start []) (kp_dead_read_context T) $=
    (keep_deleted (kp_dead_read_context F)) (keep_frames_agree (kp_dead_read_context F) $=)
Proof
  rw[stop_transfer_prefix_def] >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  drule frame_reachable_functions_member >>
  simp[kp_dead_read_context_def, mk_venom_context_def] >> strip_tac >> gvs[] >>
  `lookup_function (kp_dead_read_fn T).fn_name (kp_dead_read_context F).ctx_functions =
    SOME (kp_dead_read_fn F)` by EVAL_TAC >>
  fs[keep_frames_agree_def] >>
  Cases_on `s.vs_current_bb = "entry"` >>
  gvs[lookup_block_def, FIND_thm, kp_dead_read_fn_def, mk_raw_function_def] >>
  `k = 0 \/ k = 1 \/ k = 2` by decide_tac >>
  pop_assum strip_assume_tac >> gvs[]
  >- (qpat_x_assum `active_inst _ _ t`
        (mp_tac o MATCH_MP active_inst_mem_fn_insts) >> EVAL_TAC)
  >- (irule (SIMP_RULE (srw_ss()) [kp_dead_read_fn_def, mk_raw_function_def]
        dead_read_target_assert_stop) >> simp[]) >>
  Cases_on `s.vs_inst_idx <= 1`
  >- (qpat_x_assum `!p. _ ==> keep_deleted _ _ _` (qspec_then `1` mp_tac) >>
      simp[keep_deleted_def, kp_dead_read_context_def, mk_venom_context_def,
           lookup_function_def, FIND_thm, fn_insts_def, fn_insts_blocks_def,
           kp_dead_read_fn_def, mk_raw_function_def]) >>
  `s.vs_inst_idx = 2` by decide_tac >>
  fs[decode_stop_def, in_decode_abort_prefix_def, lookup_block_def, FIND_thm,
     decode_abort_prefix_at_def, pure_decode_run_def, decode_fault_at_def,
     pure_decode_opcode_def, operand_only_opcode_def, mk_inst_def]
QED

Triviality kp_prefix_allocation_free:
  !src. EVERY (\fn. EVERY (\i. allocation_free_opcode i.inst_opcode) (fn_insts fn))
    (kp_prefix_read_context src).ctx_functions /\ (keep_replay_start []).vs_allocas = FEMPTY
Proof
  Cases >> EVAL_TAC
QED

Triviality kp_prefix_taint_row:
  taint_within keep_replay_dead (kp_prefix_read_context src) (keep_replay_start [])
Proof
  irule allocation_free_taint_within >> simp[kp_prefix_allocation_free]
QED

Triviality decode_stop_guard_eq:
  keep_replay_guard = (\G tn fn i s. ~decode_stop G tn fn s)
Proof
  simp[FUN_EQ_THM, keep_replay_guard_def]
QED

Triviality kp_prefix_no_dalloca:
  !src. EVERY (\fn. EVERY (\i. i.inst_opcode <> DALLOCA) (fn_insts fn))
    (kp_prefix_read_context src).ctx_functions
Proof
  Cases >> EVAL_TAC
QED

Triviality kp_prefix_mem_row:
  (!stk PG G tn fn inst s.
     frame_reachable_while keep_replay_guard (keep_replay_start []) (kp_prefix_read_context src)
       stk PG G tn fn inst s ==> s.vs_alloca_next < dimword (:256)) ==>
  mem_inv raw_mem_ok (kp_prefix_read_context src) (keep_replay_start [])
Proof
  simp[mem_inv_raw_reachable] >>
  `?name fn lbl. (kp_prefix_read_context src).ctx_entry = SOME name /\
     lookup_function name (kp_prefix_read_context src).ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl` by
    (qexistsl_tac [`"entry"`, `kp_prefix_read_fn src`, `"entry"`] >> simp[kp_prefix_entry_data]) >>
  simp[] >> rpt strip_tac >>
  drule ptr_raw_reachable_frame >> strip_tac >>
  drule frame_reachable_decode_stop_fields >> simp[GSYM decode_stop_guard_eq] >>
  strip_tac >>
  `s.vs_alloca_next < dimword (:256)` by metis_tac[] >>
  drule frame_reachable_initial_fmp >> strip_tac >>
  drule allocation_free_frame_fmp >> simp[kp_prefix_allocation_free] >> strip_tac >>
  `s.vs_initial_fmp = 0w /\ s.vs_fmp = 0w` by
    fs[keep_replay_start_def, init_venom_state_def] >>
  drule raw_reachable_members >> strip_tac >>
  `inst.inst_opcode <> DALLOCA` by
    metis_tac[REWRITE_RULE [EVERY_MEM] kp_prefix_no_dalloca] >>
  simp[raw_mem_ok_def, inst_mem_ok_in_fn_def, inst_mem_below_frontiers_def,
       EVERY_MEM, pairTheory.FORALL_PROD, dalloca_no_wrap_def]
QED

Theorem kp_prefix_read_source_rows:
  mem_inv raw_mem_ok (kp_prefix_read_context T) (keep_replay_start []) /\
  taint_within keep_replay_dead (kp_prefix_read_context T) (keep_replay_start [])
Proof
  simp[kp_prefix_taint_row] >> irule kp_prefix_mem_row >>
  rpt gen_tac >> strip_tac >>
  drule kp_prefix_entry_only >> strip_tac >> gvs[] >>
  EVAL_TAC >> simp[dimword_def]
QED

Triviality kp_prefix_source_frontier:
  mem_inv raw_mem_ok (kp_prefix_read_context T) (keep_replay_start []) /\
  frame_reachable_while keep_replay_guard (keep_replay_start []) (kp_prefix_read_context T)
    stk PG G tn fn inst s ==>
  s.vs_alloca_next < dimword (:256)
Proof
  strip_tac >> drule kp_prefix_entry_only >> strip_tac >> gvs[] >>
  `raw_reachable (keep_replay_start []) (kp_prefix_read_context T)
     (kp_prefix_read_fn T) (mk_inst 0 MLOAD [Lit 0w] ["m"]) (keep_replay_start [])` by
    (irule raw_reachable_entry >> simp[kp_prefix_entry_data, PULL_EXISTS] >>
     qexistsl_tac [`"entry"`, `"entry"`] >> simp[kp_prefix_entry_data]) >>
  fs[mem_inv_raw_reachable, raw_mem_ok_def] >> metis_tac[]
QED

Theorem kp_prefix_read_row_lift:
  (!stk' PG' G' tn' fn' j t.
     frame_reachable_while keep_replay_guard (keep_replay_start []) (kp_prefix_read_context F)
       stk' PG' G' tn' fn' j t ==>
     pullback_or_stopped keep_replay_guard (keep_replay_start []) (kp_prefix_read_context T)
       (keep_pair (kp_prefix_read_context F) $=) stk' PG' G' tn' fn' j t) /\
  mem_inv raw_mem_ok (kp_prefix_read_context T) (keep_replay_start []) /\
  taint_within keep_replay_dead (kp_prefix_read_context T) (keep_replay_start []) ==>
  mem_inv raw_mem_ok (kp_prefix_read_context F) (keep_replay_start []) /\
  taint_within keep_replay_dead (kp_prefix_read_context F) (keep_replay_start [])
Proof
  strip_tac >> simp[kp_prefix_taint_row] >>
  irule kp_prefix_mem_row >> rpt strip_tac >>
  first_x_assum drule >>
  simp[pullback_or_stopped_def, pullback_at_def, alloc_bound_ok_def,
       keep_pair_def, keep_frames_agree_def, keep_state_agrees_def] >>
  strip_tac
  >- (drule_all kp_prefix_source_frontier >> simp[]) >>
  drule_all kp_prefix_source_frontier >> decide_tac
QED
