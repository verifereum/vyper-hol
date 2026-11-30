(* A normal path cannot reach the cursor immediately after a terminator. *)
Theory exprStmtOpenLanding
Ancestors option[qualified,ignore_grammar]
  fragGasPath fragExec fragFuel compileEnv
  venomInstProps venomExecProofs blockPrefixEquiv rich_list list venomInst venomState

Theorem gas_path_edge_terminated_cut[local]:
  lookup_block sb.cs_current_bb fn.fn_blocks = SOME blk /\
  isPREFIX sb.cs_current_insts blk.bb_instructions /\
  block_is_terminated sb /\ gas_path_edge ctx fn s n (OK t) ==>
  ~at_point sb t
Proof
  strip_tac >>
  `sb.cs_current_insts <> [] /\ is_terminator (LAST sb.cs_current_insts).inst_opcode`
    by (Cases_on `sb.cs_current_insts` >> gvs[block_is_terminated_def]) >>
  qpat_x_assum `isPREFIX _ _`
    (strip_assume_tac o REWRITE_RULE [IS_PREFIX_APPEND]) >>
  qabbrev_tac `i = PRE (LENGTH sb.cs_current_insts)` >>
  `SUC i = LENGTH sb.cs_current_insts /\ i < LENGTH sb.cs_current_insts` by
    (Cases_on `sb.cs_current_insts` >> gvs[Abbr `i`]) >>
  `get_instruction blk i = SOME (LAST sb.cs_current_insts)` by
    simp[get_instruction_def, EL_APPEND_EQN, LAST_EL, Abbr `i`] >>
  `phi_prefix_length blk.bb_instructions <= i` by
    ((irule phi_prefix_length_non_phi >> simp[EL_APPEND_EQN, LAST_EL, Abbr `i`] >>
     strip_tac >> gvs[is_terminator_def] >> (metis_tac[EL_APPEND_EQN, LAST_EL, Abbr `i`, is_terminator_def, phi_prefix_length_non_phi]))) >>
  qpat_x_assum `gas_path_edge _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [gas_path_edge_def]) >>
  gvs[exit_result_def, at_point_def, jump_to_def]
  >- (strip_tac >> drule_all step_preserves_control_flow >> strip_tac >>
      gvs[] >> strip_tac >> `s.vs_inst_idx = i` by decide_tac >> gvs[])
  >- (strip_tac >> drule eval_phis_preserves_current_bb >> strip_tac >>
      gvs[] >> decide_tac) >>
  qpat_x_assum `OK t = step_inst fuel ctx inst s`
    (fn eq => fs[GSYM eq, exit_result_def])
QED

Theorem gas_path_terminated_cut_unreached[local]:
  !ctx fn s n r. gas_path ctx fn s n r ==>
    !sb t. r = OK t /\ ~at_point sb s /\ block_is_terminated sb /\
       (?bb. lookup_block sb.cs_current_bb fn.fn_blocks = SOME bb /\
             isPREFIX sb.cs_current_insts bb.bb_instructions) ==>
       ~at_point sb t
Proof
  ho_match_mp_tac gas_path_ind >> simp[exit_result_def] >>
  rpt strip_tac >> metis_tac[gas_path_edge_terminated_cut]
QED

Theorem gas_path_open_landing:
  gas_path ctx fn s n (OK t) /\ fn_has_code sa sb fn /\ cs_extends sa sb /\
  at_point sa s /\ ~block_is_terminated sa /\ at_point sb t ==>
  ~block_is_terminated sb
Proof
  strip_tac >> strip_tac >>
  `?bb. lookup_block sb.cs_current_bb fn.fn_blocks = SOME bb /\
        isPREFIX sb.cs_current_insts bb.bb_instructions` by fs[fn_has_code_def] >>
  Cases_on `at_point sb s`
  >- (drule_all fn_has_code_start >> strip_tac >>
      fs[at_point_def] >>
      `sa.cs_current_insts = sb.cs_current_insts` by
        (metis_tac [IS_PREFIX_LENGTH_ANTI, prefixes_is_prefix_total, optionTheory.SOME_11]) >>
      fs[block_is_terminated_def]) >>
  metis_tac[gas_path_terminated_cut_unreached]
QED
