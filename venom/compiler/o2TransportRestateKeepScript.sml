Theory o2TransportRestateKeep
Ancestors
  o2TransportRestateDriver o2FramePullbackTrial ptrDiscipline stateFrame removeUnusedDefs venomState venomInst finite_map list
  o2InstanceKeepReplay o2InstanceKeepReplayFixture
  o2InstanceKeepGasDload o2InstanceKeepGasDloadFixture
  o1PassContract contextCodegenRel decodeAbortDefs venomWf venomExecSemantics
  decodeStopReach passSimulationDefs words

Definition keep_deleted_def:
  keep_deleted C' fn inst <=>
    !fn'. lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
          ~MEM inst (fn_insts fn')
End

Definition keep_state_agrees_def:
  keep_state_agrees s t <=>
    execution_frame (s with vs_gas_readings := []) =
      execution_frame (t with vs_gas_readings := []) /\
    s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
    t.vs_vars SUBMAP s.vs_vars
End

Definition keep_ghost_agrees_def:
  keep_ghost_agrees G tn G' tn' <=>
    G' SUBMAP G /\ tn'.t_var SUBMAP tn.t_var /\
    tn' with t_var := FEMPTY = tn with t_var := FEMPTY
End

Definition keep_pair_def:
  keep_pair C' paired stk PG G tn fn i s stk' PG' G' tn' fn' j t <=>
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    at_or_stopped_before paired (keep_deleted C') fn G tn i s j /\
    PG = PG' /\ keep_ghost_agrees G tn G' tn' /\ keep_state_agrees s t /\
    LIST_REL
      (\f f'. lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME f'.cf_fn /\
        paired f.cf_inst f'.cf_inst /\ f.cf_params = f'.cf_params /\
        keep_ghost_agrees f.cf_prov (entry_taint with t_var := f.cf_tvar)
          f'.cf_prov (entry_taint with t_var := f'.cf_tvar) /\
        keep_state_agrees f.cf_state f'.cf_state) stk stk'
End

val restate_keep_goal = ``
!C vs'.
  venom_wf C /\ EVERY wf_ssa C.ctx_functions /\ o1_run_state_ok vs' ==>
  ?vs. gas_variant vs vs' /\
    !D. dead_wf D /\ o1_inv D 2 C vs ==>
      ctx_sim_fuel I D C (remove_unused_context_with remove_unused_keep_alloca_op C) vs vs' /\
      (!stk' PG' G' tn' fn' j t.
         frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s) vs'
           (remove_unused_context_with remove_unused_keep_alloca_op C)
           stk' PG' G' tn' fn' j t ==>
         pullback_at (\G tn fn i s. ~decode_stop G tn fn s) vs C
           (keep_pair (remove_unused_context_with remove_unused_keep_alloca_op C) $=)
           stk' PG' G' tn' fn' j t) /\
      (!stk' PG' G' tn' fn' j t.
         frame_reachable vs'
           (remove_unused_context_with remove_unused_keep_alloca_op C)
           stk' PG' G' tn' fn' j t ==>
         pullback_at (\G tn fn i s. T) vs C
           (keep_pair (remove_unused_context_with remove_unused_keep_alloca_op C) $=)
           stk' PG' G' tn' fn' j t)
``;

val () = if type_of restate_keep_goal = type_of boolSyntax.T then ()
         else raise Fail "Expected a proposition";

val restate_stop_goal = ``
!C. venom_wf C /\ EVERY wf_ssa C.ctx_functions ==>
  stop_forward $= (keep_pair (remove_unused_context_with remove_unused_keep_alloca_op C) $=)
``;

val () = if type_of restate_stop_goal = type_of boolSyntax.T then ()
         else raise Fail "Expected a proposition";

val restate_transport_goal = ``
!C C' vs vs' D.
  C' = remove_unused_context_with remove_unused_keep_alloca_op C /\
  venom_wf C /\ EVERY wf_ssa C.ctx_functions /\ o1_run_state_ok vs' /\
  gas_variant vs vs' /\ dead_wf D /\ o1_inv D 2 C vs /\
  (!stk' PG' G' tn' fn' j t.
     frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s) vs' C'
       stk' PG' G' tn' fn' j t ==>
     pullback_at (\G tn fn i s. ~decode_stop G tn fn s) vs C (keep_pair C' $=)
       stk' PG' G' tn' fn' j t) /\
  (!stk' PG' G' tn' fn' j t.
     frame_reachable vs' C' stk' PG' G' tn' fn' j t ==>
     pullback_at (\G tn fn i s. T) vs C (keep_pair C' $=) stk' PG' G' tn' fn' j t) ==>
  o1_inv D 2 C' vs'
``;

val () = if type_of restate_transport_goal = type_of boolSyntax.T then ()
         else raise Fail "Expected a proposition";

val () = computeLib.temp_set_EVAL_skip boolSyntax.conditional (SOME 1);
val () = computeLib.add_funs [FLOOKUP_EMPTY, FLOOKUP_UPDATE, active_inst_def,
  enters_block_def, lookup_block_def, FIND_thm, lookup_function_def,
  eval_phis_def, phi_prefix_length_def];

Triviality replay_source_entry:
  !Q. frame_reachable_while Q (keep_replay_start []) (keep_replay_context T)
    [] [] FEMPTY entry_taint (keep_replay_fn T) keep_replay_add (keep_replay_start [])
Proof
  gen_tac >>
  mp_tac (Q.SPECL [`Q`, `keep_replay_start []`, `keep_replay_context T`,
    `"entry"`, `keep_replay_fn T`, `"entry"`, `keep_replay_add`, `keep_replay_start []`]
    frame_reachable_while_entry) >>
  EVAL_TAC >> simp[eval_phis_def, phi_prefix_length_def,
    EXISTS_OR_THM, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR]
QED

Theorem restate_R2a:
pullback_at keep_replay_guard (keep_replay_start []) (keep_replay_context T)
  (keep_pair (keep_replay_context F) $=)
  [] [] FEMPTY entry_taint (keep_replay_fn F) keep_replay_assert (keep_replay_start [])
Proof
  simp[pullback_at_def] >>
  qexistsl_tac [`[]`, `[]`, `FEMPTY`, `entry_taint`, `keep_replay_fn T`,
                `keep_replay_add`, `keep_replay_start []`] >>
  simp[replay_source_entry, keep_pair_def, keep_ghost_agrees_def, keep_state_agrees_def,
       at_or_stopped_before_def, keep_replay_source_entry_stop,
       keep_replay_context_def, mk_venom_context_def, lookup_function_def, FIND_thm,
       keep_replay_fn_def, mk_raw_function_def] >>
  disj2_tac >>
  qexistsl_tac [`HD (keep_replay_fn T).fn_blocks`, `1`] >>
  simp[keep_deleted_def, lookup_function_def, FIND_thm, lookup_block_def,
       keep_replay_context_def, mk_venom_context_def, keep_replay_fn_def,
       keep_replay_start_def, init_venom_state_def, mk_raw_function_def,
       fn_insts_def, fn_insts_blocks_def, keep_replay_add_def, keep_replay_assert_def,
       mk_inst_def, instruction_component_equality]
QED

Triviality replay_target_entry_data:
  (keep_replay_context F).ctx_entry = SOME "entry" /\
  lookup_function "entry" (keep_replay_context F).ctx_functions = SOME (keep_replay_fn F) /\
  fn_entry_label (keep_replay_fn F) = SOME "entry" /\
  (!s. enters_block (keep_replay_fn F)
    (keep_replay_start [] with <|vs_prev_bb := NONE; vs_current_bb := "entry"; vs_inst_idx := 0|>)
    s <=> s = keep_replay_start []) /\
  (!i. active_inst (keep_replay_fn F) i (keep_replay_start []) <=> i = keep_replay_assert)
Proof
  EVAL_TAC >> simp[eval_phis_def, phi_prefix_length_def, EXISTS_OR_THM,
                   LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR]
QED

Triviality replay_target_entry_only:
  !stk PG G tn fn i s.
    frame_reachable (keep_replay_start []) (keep_replay_context F) stk PG G tn fn i s ==>
    stk = [] /\ PG = [] /\ G = FEMPTY /\ tn = entry_taint /\
    fn = keep_replay_fn F /\ i = keep_replay_assert /\ s = keep_replay_start []
Proof
  mp_tac (Q.SPEC `\v C stk PG G tn fn i s.
    v = keep_replay_start [] /\ C = keep_replay_context F ==>
    stk = [] /\ PG = [] /\ G = FEMPTY /\ tn = entry_taint /\
    fn = keep_replay_fn F /\ i = keep_replay_assert /\ s = keep_replay_start []`
    frame_reachable_ind) >>
  BETA_TAC >> impl_tac
  >- (rpt conj_tac >> rpt gen_tac >> strip_tac >> rpt strip_tac >>
      gvs[replay_target_entry_data, keep_replay_assert_def, mk_inst_def,
          step_inst_non_invoke, is_terminator_def] >>
      rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  disch_then (qspecl_then [`keep_replay_start []`, `keep_replay_context F`] mp_tac) >>
  simp[]
QED

Triviality replay_source_after_add:
  !s0 s1. s0 = keep_replay_start [] /\ s1 = update_var "dead" 0w s0 ==>
  frame_reachable_while (\G tn fn i s. T) s0 (keep_replay_context T)
    [] [] (step_prov [] FEMPTY keep_replay_add s1)
    (step_taint keep_replay_add s0 s1 entry_taint)
    (keep_replay_fn T) keep_replay_assert (s1 with vs_inst_idx := SUC s0.vs_inst_idx)
Proof
  rpt strip_tac >> gvs[] >>
  mp_tac (Q.SPECL [`\G tn fn i s. T`, `keep_replay_start []`, `keep_replay_context T`,
    `[]`, `[]`, `FEMPTY`, `entry_taint`, `keep_replay_fn T`, `keep_replay_add`,
    `keep_replay_assert`, `keep_replay_start []`, `update_var "dead" 0w (keep_replay_start [])`,
    `0`] frame_reachable_while_next) >>
  simp[replay_source_entry] >> EVAL_TAC >>
  simp[WORD_ADD_0, EXISTS_OR_THM, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR]
QED

Triviality replay_unguarded_entry_pullback:
  pullback_at (\G tn fn i s. T) (keep_replay_start []) (keep_replay_context T)
    (keep_pair (keep_replay_context F) $=)
    [] [] FEMPTY entry_taint (keep_replay_fn F) keep_replay_assert (keep_replay_start [])
Proof
  simp[pullback_at_def] >>
  qabbrev_tac `s0 = keep_replay_start []` >>
  qabbrev_tac `s1 = update_var "dead" 0w s0` >>
  qexistsl_tac [`[]`, `[]`, `step_prov [] FEMPTY keep_replay_add s1`,
    `step_taint keep_replay_add s0 s1 entry_taint`,
    `keep_replay_fn T`, `keep_replay_assert`, `s1 with vs_inst_idx := SUC s0.vs_inst_idx`] >>
  simp[Abbr`s1`, Abbr`s0`, replay_source_after_add, keep_pair_def,
       at_or_stopped_before_def, keep_ghost_agrees_def, keep_state_agrees_def,
       replay_target_entry_data] >>
  EVAL_TAC >> simp[FEMPTY_SUBMAP]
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

Theorem restate_R2b:
!D. ctx_sim_fuel I D (keep_replay_context T) (keep_replay_context F)
      (keep_replay_start []) (keep_replay_start []) /\
    (!stk' PG' G' tn' fn' j t.
       frame_reachable_while keep_replay_guard (keep_replay_start []) (keep_replay_context F)
         stk' PG' G' tn' fn' j t ==>
       pullback_at keep_replay_guard (keep_replay_start []) (keep_replay_context T)
         (keep_pair (keep_replay_context F) $=) stk' PG' G' tn' fn' j t) /\
    (!stk' PG' G' tn' fn' j t.
       frame_reachable (keep_replay_start []) (keep_replay_context F)
         stk' PG' G' tn' fn' j t ==>
       pullback_at (\G tn fn i s. T) (keep_replay_start []) (keep_replay_context T)
         (keep_pair (keep_replay_context F) $=) stk' PG' G' tn' fn' j t)
Proof
  gen_tac >> rpt conj_tac
  >- (simp[ctx_sim_fuel_def] >> Cases
      >- (EVAL_TAC >> simp[terminates_def]) >>
      simp[replay_same_abort, dead_result_rel_def]) >>
  rpt gen_tac >> strip_tac >>
  imp_res_tac frame_reachable_while_unrestricted >>
  imp_res_tac replay_target_entry_only >>
  gvs[restate_R2a, replay_unguarded_entry_pullback]
QED

Theorem restate_R3c:
pullback_at (\G tn fn i s. ~decode_stop G tn fn s) (gas_dload_start gas_dload_max)
  (gas_dload_context T) (keep_pair (gas_dload_context F) $=)
  [] [] (gas_dload_prov gas_dload_max) (gas_dload_taint gas_dload_max)
  gas_dload_entry gas_dload_read (gas_dload_cut gas_dload_max)
Proof
  simp[pullback_at_def] >>
  qexistsl_tac [`[]`, `[]`, `gas_dload_prov gas_dload_max`,
    `gas_dload_taint gas_dload_max`, `gas_dload_entry`, `gas_dload_read`,
    `gas_dload_cut gas_dload_max`] >>
  simp[gas_dload_reaches_read, keep_pair_def, at_or_stopped_before_def,
       keep_ghost_agrees_def, keep_state_agrees_def] >>
  EVAL_TAC
QED
