Theory decodeAbortReplay
Ancestors
  decodeAbortBlock decodeReadSelected decodeReadFrame decodeSuffixConcrete
  fnBlockBodySteps fnSimSpec blockSimHelpers asmRunBounded asmSem planExec o2UnitShapeDefs
  venomInstructionLookup venomExecSemantics venomState venomInst codegenRel list rich_list arithmetic

Theorem body_decode_read_revert_requests_at:
  d = LENGTH bb.bb_instructions - k /\
  vs.vs_inst_idx = k /\ get_instruction bb k = SOME inst /\
  body_plan_inv_reloc_at sh rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs ast ra pc_ret rest mem0 /\
  decode_read_at fn inst vs ==>
  ?post n out.
    exec_block fuel ctx bb vs = Abort Revert_abort post /\
    post.vs_returndata = [] /\ post.vs_requests = vs.vs_requests /\
    cost_le (OPTION_MAP (\F. (d + 1) * (LENGTH prog + F unit cpl prog + 8)) q) n /\
    create_safe_prefix lo o2pc prog n ast /\
    asm_steps lo o2pc prog n ast = AsmRevert out /\
    venom_asm_terminal_rel post out
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst` by
    fs[get_instruction_def] >>
  drule body_plan_inv_facts_at >> strip_tac >>
  `lookup_block vs.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[] >>
  drule_all decode_read_suffix >>
  disch_then (qspecl_then [`fuel`, `ctx`] (qx_choosel_then [`out`,`actual`]
    (map_every assume_tac o CONJUNCTS))) >>
  drule_all decode_read_exec_block >>
  disch_then (qspecl_then [`fuel`, `ctx`] (qx_choose_then `source_post`
    (map_every assume_tac o CONJUNCTS))) >>
  mp_tac (Q.INST [`u` |-> `vs`, `a` |-> `ast`, `f` |-> `i`]
    decode_read_selected_numeric) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`ops`,`final`,`value`,`b`]
    (map_every assume_tac o CONJUNCTS)) >>
  mp_tac (Q.INST [`u` |-> `vs`, `a` |-> `ast`, `f` |-> `i`,
    `rp` |-> `rpolicy`, `live` |-> `liveness`, `w` |-> `value`]
    decode_read_frame_advance_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `remaining`
    (map_every assume_tac o CONJUNCTS)) >>
  mp_tac (Q.INST [`f` |-> `i`, `rp` |-> `rpolicy`,
    `live` |-> `liveness`]
    (Q.SPECL [`DROP (SUC k) bb.bb_instructions`, `SUC k`, `prefix_ops ++ ops`,
      `remaining`, `final`, `update_var out value vs with vs_inst_idx := SUC k`, `b`]
      decode_suffix_frame_revert_reloc)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY REFL_TAC >>
    qpat_assum `vs.vs_inst_idx = k` (pure_rewrite_tac o single o SYM) >>
    qpat_assum `!v. pure_decode_run _ _` (qspec_then `value` ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`n`,`outasm`] (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `m = LENGTH (execute_plan cpl.cp_initial_fmp ops)` >>
  qexistsl_tac [`source_post`,`m + n`,`outasm`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qpat_assum `source_post = revert_state _` (pure_once_rewrite_tac o single) >>
      simp[revert_state_def, set_returndata_def])
  >- (qpat_assum `source_post = revert_state _` (pure_once_rewrite_tac o single) >>
      simp[revert_state_def, set_returndata_def])
  >- (Cases_on `q` >> simp_tac std_ss [optionTheory.OPTION_MAP_DEF, cost_le_def] >>
      `d = SUC (LENGTH (DROP (SUC k) bb.bb_instructions))` by
        (qpat_assum `d = _` (pure_once_rewrite_tac o single) >>
         simp[LENGTH_DROP] >> decide_tac) >>
      `m + n <= d * (LENGTH prog + 8)` by
        (qpat_assum `d = SUC _` (pure_once_rewrite_tac o single) >>
         qpat_assum `m <= LENGTH prog` mp_tac >>
         qpat_assum `n <= LENGTH (DROP (SUC k) bb.bb_instructions) * _` mp_tac >>
         POP_ASSUM_LIST (K all_tac) >> simp[MULT_CLAUSES] >> decide_tac) >>
      irule LESS_EQ_TRANS >> qexists_tac `d * (LENGTH prog + 8)` >>
      conj_tac >- first_assum ACCEPT_TAC >>
      irule LESS_MONO_MULT2 >> simp[])
  >- (qspecl_then [`m`,`n`,`ast`,`b`] mp_tac create_safe_prefix_compose >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[])
  >- (irule asm_steps_compose_revert >> goal_assum (drule_at Any) >> simp[]) >>
  qpat_assum `venom_asm_terminal_rel (revert_state _) outasm` mp_tac >>
  qpat_assum `source_post = revert_state _` (pure_once_rewrite_tac o single) >>
  simp_tac bool_ss [venom_asm_terminal_rel_def, revert_state_def, set_returndata_def,
    update_var_def, venom_state_accfupds]
QED

Theorem body_decode_read_revert_requests_reloc:
  d = LENGTH bb.bb_instructions - k /\
  vs.vs_inst_idx = k /\ get_instruction bb k = SOME inst /\
  body_plan_inv_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs ast ra pc_ret rest mem0 /\
  decode_read_at fn inst vs ==>
  ?post n out.
    exec_block fuel ctx bb vs = Abort Revert_abort post /\
    post.vs_returndata = [] /\ post.vs_requests = vs.vs_requests /\
    cost_le (OPTION_MAP (\F. (d + 1) * (LENGTH prog + F unit cpl prog + 8)) q) n /\
    create_safe_prefix lo o2pc prog n ast /\
    asm_steps lo o2pc prog n ast = AsmRevert out /\
    venom_asm_terminal_rel post out
Proof
  PURE_REWRITE_TAC [body_plan_inv_reloc_o1_alias_def] >> strip_tac >>
  mp_tac (Q.INST [`sh` |-> `ShapeO1`] body_decode_read_revert_requests_at) >>
  asm_rewrite_tac[]
QED

Theorem body_decode_read_empty_revert_reloc:
  d = LENGTH bb.bb_instructions - k /\
  vs.vs_inst_idx = k /\ get_instruction bb k = SOME inst /\
  body_plan_inv_reloc rpolicy unit cpl prog ctx lo o2pc i fn r liveness dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 vs ast ra pc_ret rest mem0 /\
  decode_read_at fn inst vs ==>
  ?post n out.
    exec_block fuel ctx bb vs = Abort Revert_abort post /\
    post.vs_returndata = [] /\
    cost_le (OPTION_MAP (\F. (d + 1) * (LENGTH prog + F unit cpl prog + 8)) q) n /\
    create_safe_prefix lo o2pc prog n ast /\
    asm_steps lo o2pc prog n ast = AsmRevert out /\
    venom_asm_terminal_rel post out
Proof
  strip_tac >> drule_all body_decode_read_revert_requests_reloc >>
  disch_then (qspecl_then [`q`, `fuel`]
    (qx_choosel_then [`post`, `n`, `out`] strip_assume_tac)) >>
  qexistsl_tac [`post`, `n`, `out`] >> asm_rewrite_tac[]
QED
