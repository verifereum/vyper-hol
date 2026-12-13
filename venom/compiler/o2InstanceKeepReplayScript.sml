Theory o2InstanceKeepReplay
Ancestors
  o2InstanceKeepReplayFixture o2TransportKeepCutsTrial o2FramePullbackTrial
  o1PassContract ptrDiscipline decodeAbortDefs contextCodegenRel venomWf
  venomState venomInst venomExecSemantics
  removeUnusedDefs removeUnusedProofs finite_map list words While

val () = computeLib.temp_set_EVAL_skip boolSyntax.conditional (SOME 1);
val () = computeLib.add_funs [FLOOKUP_EMPTY, FLOOKUP_UPDATE, eval_phis_def,
  phi_prefix_length_def, active_inst_def, enters_block_def, lookup_block_def,
  FIND_thm, lookup_function_def, def_dominates_uses_def, WHILE, OWHILE_THM,
  numTheory.NOT_SUC, prim_recTheory.PRE, FUNION_FEMPTY_1, FUNION_FEMPTY_2,
  FUNION_FUPDATE_1, FLOOKUP_FUNION];

(* The real ALLOCA-keeping RemoveUnused deletes the ADD and nothing else. *)
Theorem keep_replay_actual_pass:
  remove_unused_context_with remove_unused_keep_alloca_op (keep_replay_context T) =
    keep_replay_context F /\
  remove_unused_all_eliminated_with remove_unused_keep_alloca_op (keep_replay_context T) =
    set ["dead"]
Proof
  EVAL_TAC >> simp[remove_unused_eliminated_vars_with_def] >> EVAL_TAC >> simp[]
QED

Triviality keep_replay_pure_prefix:
  !s. pure_decode_run [keep_replay_add; keep_replay_assert; mk_inst 2 STOP [] []] s
Proof
  gen_tac >>
  simp[keep_replay_add_def, keep_replay_assert_def, pure_decode_run_def,
       decode_fault_at_def, mk_inst_def, pure_decode_opcode_def, operand_only_opcode_def] >>
  EVAL_TAC >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM (ETA_CONV ``\x:venom_state. (v:venom_state) = x``)))) >>
  qexists_tac `s with vs_vars := s.vs_vars |+ ("dead", 0w + 0w)` >> simp[]
QED

Triviality keep_replay_add_opcode[simp]:
  keep_replay_add.inst_opcode = ADD
Proof
  EVAL_TAC
QED

(* (a) The source entry state, at the ADD, is a decode stop. *)
Theorem keep_replay_source_entry_stop:
  !gas. decode_stop FEMPTY entry_taint (keep_replay_fn T) (keep_replay_start gas)
Proof
  gen_tac >>
  simp[decode_stop_def, in_decode_abort_prefix_def, decode_prefix_reloc_ok_def,
       decode_abort_prefix_at_def, keep_replay_fn_def, mk_raw_function_def,
       lookup_block_def, FIND_thm, keep_replay_start_def, init_venom_state_def] >>
  simp[keep_replay_pure_prefix]
QED

Triviality keep_replay_entry_data:
  !src gas.
    (keep_replay_context src).ctx_entry = SOME "entry" /\
    lookup_function "entry" (keep_replay_context src).ctx_functions = SOME (keep_replay_fn src) /\
    fn_entry_label (keep_replay_fn src) = SOME "entry" /\
    (!s. enters_block (keep_replay_fn src)
      (keep_replay_start gas with <|vs_prev_bb := NONE; vs_current_bb := "entry"; vs_inst_idx := 0|>) s
      <=> s = keep_replay_start gas) /\
    (!i. active_inst (keep_replay_fn src) i (keep_replay_start gas) <=>
         i = if src then keep_replay_add else keep_replay_assert)
Proof
  Cases >> gen_tac >> EVAL_TAC >>
  simp[eval_phis_def, phi_prefix_length_def, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM]
QED

(* (b) Unguarded, the ADD steps; under the guard the source never leaves
   its entry state, since every step rule of frame_reachable_while needs
   the guard and (a) refutes it there. *)
Theorem keep_replay_add_steps:
  !gas fuel.
    ?s'. step_inst fuel (keep_replay_context T) keep_replay_add (keep_replay_start gas) = OK s'
Proof
  rpt gen_tac >>
  qexists_tac `update_var "dead" (0w + 0w) (keep_replay_start gas)` >> EVAL_TAC
QED

Theorem keep_replay_source_entry_only:
  !gas stk PG G tn fn i s.
    frame_reachable_while keep_replay_guard (keep_replay_start gas) (keep_replay_context T)
      stk PG G tn fn i s ==>
    stk = [] /\ PG = [] /\ G = FEMPTY /\ tn = entry_taint /\
    fn = keep_replay_fn T /\ i = keep_replay_add /\ s = keep_replay_start gas
Proof
  gen_tac >>
  mp_tac (Q.SPEC `\Q s0 C stk PG G tn fn i s.
    Q = keep_replay_guard /\ s0 = keep_replay_start gas /\ C = keep_replay_context T ==>
    stk = [] /\ PG = [] /\ G = FEMPTY /\ tn = entry_taint /\
    fn = keep_replay_fn T /\ i = keep_replay_add /\ s = keep_replay_start gas`
    frame_reachable_while_ind) >>
  BETA_TAC >> impl_tac
  >- (rpt conj_tac >> rpt gen_tac >> strip_tac >> rpt strip_tac >>
      gvs[keep_replay_entry_data, keep_replay_guard_def, keep_replay_source_entry_stop]) >>
  disch_then (qspecl_then [`keep_replay_guard`, `keep_replay_start gas`, `keep_replay_context T`]
    mp_tac) >> simp[]
QED

(* (c) The target's entry state, at the ASSERT, is reachable: the entry
   rule checks no guard. *)
Theorem keep_replay_target_entry:
  frame_reachable_while keep_replay_guard (keep_replay_start []) (keep_replay_context F)
    [] [] FEMPTY entry_taint (keep_replay_fn F) keep_replay_assert (keep_replay_start [])
Proof
  mp_tac (Q.SPECL [`keep_replay_guard`, `keep_replay_start []`, `keep_replay_context F`,
    `"entry"`, `keep_replay_fn F`, `"entry"`, `keep_replay_assert`, `keep_replay_start []`]
    frame_reachable_while_entry) >>
  simp[keep_replay_entry_data]
QED

(* (d) For every gas variant of the target start, no guarded source state
   pairs with that target state under keep_case_pair with $=. *)
Theorem keep_replay_no_keep_cut:
  !vs. gas_variant vs (keep_replay_start []) ==>
    ~pullback_at keep_replay_guard vs (keep_replay_context T) (keep_case_pair ["dead"] $=)
      [] [] FEMPTY entry_taint (keep_replay_fn F) keep_replay_assert (keep_replay_start [])
Proof
  gen_tac >> strip_tac >>
  `vs = keep_replay_start vs.vs_gas_readings` by
    (fs[gas_variant_def] >>
     first_x_assum (mp_tac o AP_TERM
       ``\s:venom_state. s with vs_gas_readings := vs.vs_gas_readings``) >>
     simp[keep_replay_start_def]) >>
  pop_assum (fn th => CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV th))) >>
  `keep_replay_assert <> keep_replay_add` by EVAL_TAC >>
  simp[pullback_at_def, keep_case_pair_def] >>
  metis_tac[keep_replay_source_entry_only]
QED

(* The statement fails on this fixture once its source invariant holds for
   every gas variant of the target start (not proved here). *)
Theorem keep_replay_fails_given_invariant:
  (!vs. gas_variant vs (keep_replay_start []) ==>
    o1_inv keep_replay_dead 2 (keep_replay_context T) vs) ==>
  ~(?vs. gas_variant vs (keep_replay_start []) /\
    !D. dead_wf D /\ o1_inv D 2 (keep_replay_context T) vs ==>
      ctx_sim_fuel I D (keep_replay_context T)
        (remove_unused_context_with remove_unused_keep_alloca_op (keep_replay_context T))
        vs (keep_replay_start []) /\
      !stk' PG' G' tn' fn' j t.
        frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s)
          (keep_replay_start [])
          (remove_unused_context_with remove_unused_keep_alloca_op (keep_replay_context T))
          stk' PG' G' tn' fn' j t ==>
        pullback_at (\G tn fn i s. ~decode_stop G tn fn s) vs (keep_replay_context T)
          (keep_case_pair ["dead"] $=) stk' PG' G' tn' fn' j t)
Proof
  `(\G tn fn i s. ~decode_stop G tn fn s) = keep_replay_guard` by
    simp[FUN_EQ_THM, keep_replay_guard_def] >>
  simp[keep_replay_actual_pass] >> rpt strip_tac >>
  gs[] >>
  `dead_wf keep_replay_dead` by simp[dead_wf_def, keep_replay_dead_def] >>
  metis_tac[keep_replay_target_entry, keep_replay_no_keep_cut]
QED
