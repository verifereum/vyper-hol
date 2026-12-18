(* One-layer rules for the zero-count replay induction. *)
Theory frameReadFreeReplayLayers
Ancestors
  gasCount gasOracleReplay instIdxIndep venomExecSemantics venomState venomInst
  arithmetic removeUnusedGasProofs[qualified,ignore_grammar]
Libs
  BasicProvers

Theorem gas_inst_idx_commute[local]:
  ((s with vs_gas_readings := zs) with vs_inst_idx := n) =
  ((s with vs_inst_idx := n) with vs_gas_readings := zs)
Proof
  simp[venom_state_component_equality]
QED

Theorem gas_eval_phis_exact[local]:
  !insts s zs.
    eval_phis (s with vs_gas_readings := zs) insts =
    exec_result_map (\u. u with vs_gas_readings := zs) (eval_phis s insts)
Proof
  rpt gen_tac >>
  qspecl_then [`s`, `insts`] strip_assume_tac eval_phis_ok_or_error_defs >>
  simp[exec_result_map_def] >>
  metis_tac[removeUnusedGasProofsTheory.remove_unused_phi_replay_ok,
            removeUnusedGasProofsTheory.remove_unused_phi_replay_error]
QED

Theorem gas_read_free_invoke_layer:
  !k C i s.
    i.inst_opcode = INVOKE /\
    (!name ops fn args cs.
       decode_invoke i = SOME (name,ops) /\
       lookup_function name C.ctx_functions = SOME fn /\
       eval_operands ops s = SOME args /\
       setup_callee fn args s = SOME cs ==>
       gas_count_blocks k C fn cs = 0 ==>
       !zs. run_blocks k C fn (cs with vs_gas_readings := zs) =
         exec_result_map (\u. u with vs_gas_readings := zs)
           (run_blocks k C fn cs)) ==>
    gas_count_step k C i s = 0 ==>
    !zs. step_inst k C i (s with vs_gas_readings := zs) =
      exec_result_map (\u. u with vs_gas_readings := zs) (step_inst k C i s)
Proof
  rpt gen_tac >> strip_tac >>
  simp[Once gas_count_step_def, step_inst_def] >>
  Cases_on `decode_invoke i` >- simp[exec_result_map_def] >>
  PairCases_on `x` >> simp[] >>
  Cases_on `lookup_function x0 C.ctx_functions` >- simp[exec_result_map_def] >>
  rename1 `lookup_function _ _ = SOME fn` >>
  Cases_on `eval_operands x1 s` >- simp[exec_result_map_def] >>
  rename1 `eval_operands _ _ = SOME args` >>
  Cases_on `setup_callee fn args s` >- simp[gas_setup_callee, exec_result_map_def] >>
  rename1 `setup_callee _ _ _ = SOME cs` >>
  simp[gas_setup_callee] >> strip_tac >>
  `!zs. run_blocks k C fn (cs with vs_gas_readings := zs) =
    exec_result_map (\u. u with vs_gas_readings := zs) (run_blocks k C fn cs)` by
    metis_tac[] >>
  Cases_on `run_blocks k C fn cs` >>
  simp[exec_result_map_def, gas_merge_callee, gas_adopt_return, gas_bind_outputs] >>
  qmatch_goalsub_abbrev_tac `OPTION_MAP _ result` >>
  Cases_on `result` >> simp[exec_result_map_def]
QED

Theorem gas_read_free_block_layer:
  !k C b s.
    (!i. get_instruction b s.vs_inst_idx = SOME i ==>
         gas_count_step k C i s = 0 ==>
         !zs. step_inst k C i (s with vs_gas_readings := zs) =
           exec_result_map (\u. u with vs_gas_readings := zs)
             (step_inst k C i s)) /\
    (!i t. get_instruction b s.vs_inst_idx = SOME i /\
           step_inst k C i s = OK t /\ ~is_terminator i.inst_opcode ==>
           gas_count_block k C b (t with vs_inst_idx := SUC s.vs_inst_idx) = 0 ==>
           !zs. exec_block k C b
                  ((t with vs_inst_idx := SUC s.vs_inst_idx) with vs_gas_readings := zs) =
                exec_result_map (\u. u with vs_gas_readings := zs)
                  (exec_block k C b (t with vs_inst_idx := SUC s.vs_inst_idx))) ==>
    gas_count_block k C b s = 0 ==>
    !zs. exec_block k C b (s with vs_gas_readings := zs) =
      exec_result_map (\u. u with vs_gas_readings := zs) (exec_block k C b s)
Proof
  rpt gen_tac >> strip_tac >>
  pure_once_rewrite_tac[gas_count_block_def, exec_block_def] >> simp[] >>
  Cases_on `get_instruction b s.vs_inst_idx` >- simp[exec_result_map_def] >>
  rename1 `get_instruction _ _ = SOME i` >> simp[] >> strip_tac >>
  `!zs. step_inst k C i (s with vs_gas_readings := zs) =
    exec_result_map (\u. u with vs_gas_readings := zs) (step_inst k C i s)` by
    metis_tac[ADD_EQ_0] >>
  Cases_on `step_inst k C i s` >> simp[exec_result_map_def] >>
  Cases_on `is_terminator i.inst_opcode`
  >- (Cases_on `v.vs_halted` >> simp[exec_result_map_def]) >>
  (bossLib.gvs [])
QED

Theorem gas_read_free_blocks_layer:
  !k C fn s.
    (!j b sp. k = SUC j /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
              eval_phis s b.bb_instructions = OK sp ==>
              gas_count_block j C b
                (sp with vs_inst_idx := phi_prefix_length b.bb_instructions) = 0 ==>
              !zs. exec_block j C b
                     ((sp with vs_inst_idx := phi_prefix_length b.bb_instructions)
                       with vs_gas_readings := zs) =
                   exec_result_map (\u. u with vs_gas_readings := zs)
                     (exec_block j C b
                       (sp with vs_inst_idx := phi_prefix_length b.bb_instructions))) /\
    (!j b sp t. k = SUC j /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
                eval_phis s b.bb_instructions = OK sp /\
                exec_block j C b
                  (sp with vs_inst_idx := phi_prefix_length b.bb_instructions) = OK t /\
                ~t.vs_halted ==>
                gas_count_blocks j C fn t = 0 ==>
                !zs. run_blocks j C fn (t with vs_gas_readings := zs) =
                  exec_result_map (\u. u with vs_gas_readings := zs)
                    (run_blocks j C fn t)) ==>
    gas_count_blocks k C fn s = 0 ==>
    !zs. run_blocks k C fn (s with vs_gas_readings := zs) =
      exec_result_map (\u. u with vs_gas_readings := zs) (run_blocks k C fn s)
Proof
  rpt gen_tac >> strip_tac >>
  pure_once_rewrite_tac[gas_count_blocks_def, run_blocks_def] >>
  Cases_on `k` >- simp[exec_result_map_def] >> rename1 `SUC j` >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- simp[exec_result_map_def] >>
  rename1 `lookup_block _ _ = SOME b` >>
  qspecl_then [`s`, `b.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >- (simp[gas_eval_phis_exact, exec_result_map_def] >>
      pure_once_rewrite_tac[gas_inst_idx_commute] >>
      rename1 `eval_phis _ _ = OK sp` >> strip_tac >>
      qmatch_asmsub_abbrev_tac `gas_count_block j C b entry` >>
      `!zs. exec_block j C b (entry with vs_gas_readings := zs) =
        exec_result_map (\u. u with vs_gas_readings := zs) (exec_block j C b entry)` by
        (simp[Abbr `entry`] >> metis_tac[ADD_EQ_0]) >>
      unabbrev_all_tac >>
      Cases_on `exec_block j C b
        (sp with vs_inst_idx := phi_prefix_length b.bb_instructions)` >>
      simp[exec_result_map_def] >>
      Cases_on `v.vs_halted` >- simp[exec_result_map_def] >>
      gvs[]) >>
  simp[gas_eval_phis_exact, exec_result_map_def]
QED
