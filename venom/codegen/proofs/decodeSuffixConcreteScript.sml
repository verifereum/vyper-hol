Theory decodeSuffixConcrete
Ancestors
  decodeAbortBlock decodeAbortDefs fnBlockBodyClasses fnBlockBodySteps
  fnFrameDeepInst fnFrameDeepAbort frameRel stackPlanGen planExec asmRunBounded asmSem
  blockSimHelpers contextCodegenRel codegenRel contextPlanLayoutProps
  venomRunBounded venomInstructionLookup venomExecSemantics
  venomInst venomEffects venomState venomWf opcodeClass list rich_list arithmetic
Libs
  stepInstBaseLib

Theorem decode_suffix_opcode_facts:
  (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT \/
   inst.inst_opcode = NOP /\ inst.inst_operands = [] /\ inst.inst_outputs = []) /\
  inst_wf inst ==>
  ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
  inst.inst_opcode <> PHI /\ inst.inst_opcode <> GAS /\
  inst.inst_opcode <> INITIAL_FMP /\ inst.inst_opcode <> LOG /\
  inst.inst_opcode <> RETURNDATACOPY /\
  LENGTH (compute_operands inst) <= 16 /\
  source_memory_reads_disjoint cpl inst s /\
  context_source_memory_writes_disjoint cpl inst s /\
  inst_create_size_ok inst s
Proof
  Cases_on `inst.inst_opcode` >>
  simp[pure_decode_opcode_def, operand_only_opcode_def] >>
  simp[inst_wf_def, compute_operands_def, python_stack_operands_def,
       ir_specific_operand_order_def, is_terminator_def,
       source_memory_reads_disjoint_def, source_memory_read_ranges_def,
       context_source_memory_writes_disjoint_def, source_memory_write_ranges_def,
       inst_create_size_ok_def] >> strip_tac >> simp[]
QED

Theorem decode_suffix_frame_step_reloc[local]:
  body_plan_inv_reloc_at sh rp unit cpl prog ctx lo o2pc f fn r live dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    u a ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT \/
   inst.inst_opcode = NOP /\ inst.inst_operands = [] /\ inst.inst_outputs = []) /\
  (!e. step_inst fuel ctx inst u <> Error e) ==>
  ((!v. step_inst fuel ctx inst u = OK v ==>
    ?prefix' rest' final n b.
      n <= LENGTH prog /\ asm_steps lo o2pc prog n a = AsmOK b /\
      create_safe_prefix lo o2pc prog n a /\
      body_plan_inv_reloc_at sh rp unit cpl prog ctx lo o2pc f fn r live dfg cfg ch
        growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
        block_ops ps_dfs_after ps_after prefix' rest'
        (SUC k) final pc0 (v with vs_inst_idx := SUC k)
        b ra pc_ret rest mem0) /\
   (!v. inst.inst_opcode = ASSERT /\ step_inst fuel ctx inst u = Abort Revert_abort v ==>
    ?n b. n <= LENGTH prog + 7 /\ asm_steps lo o2pc prog n a = AsmRevert b /\
          create_safe_prefix lo o2pc prog n a /\ venom_asm_terminal_rel v b))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule body_plan_inv_facts_at >> strip_tac >>
  drule_all body_plan_inv_inst_at >> strip_tac >>
  drule_all body_plan_inv_static_at >> strip_tac >>
  drule body_plan_inv_equiv_at >> disch_then drule >> disch_then drule >> strip_tac >>
  mp_tac (Q.INST [`s` |-> `u`] decode_suffix_opcode_facts) >> simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule body_plan_inv_label_resolve_at >>
  disch_then (qspecl_then [`inst`,`fuel`] mp_tac) >> simp[] >> strip_tac >>
  drule_all body_plan_inv_step_at >>
  disch_then (qx_choosel_then [`ops`, `final`, `remaining`]
    (map_every assume_tac o CONJUNCTS)) >>
  qhdtm_assum `body_plan_inv_reloc_at`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [body_plan_inv_reloc_at_def]) >>
  `!j. ~revert_forward_pair bb k j` by
    (simp[revert_forward_pair_def] >> metis_tac[]) >>
  `LENGTH (execute_plan cpl.cp_initial_fmp ops) <= LENGTH prog` by
    (qpat_assum `asm_block_at prog a.as_pc (execute_plan _ ops)`
       (ACCEPT_TAC o MATCH_MP asm_block_at_length)) >>
  qabbrev_tac `nl = live_vars_at live bb.bb_label (k + 1)` >>
  qabbrev_tac `term = (k + 1 < LENGTH bb.bb_instructions /\
    is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)` >>
  conj_tac
  >- (gen_tac >> disch_tac >>
      qspecl_then [`fuel`, `ctx`, `cpl`, `lo`, `o2pc`, `prog`, `live`, `dfg`, `cfg`,
        `fn`, `inst`, `nl`, `bb_is_halting bb`, `term`, `bb.bb_label`, `spill_base`,
        `ps`, `u`, `a`, `ops`, `final`, `r`, `ra`, `rest`, `mem0`]
        mp_tac gen_inst_frame_sim_deep_reloc >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
      disch_then (qspec_then `v` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qx_choosel_then [`n`,`b`] (map_every assume_tac o CONJUNCTS)) >>
      qexistsl_tac [`prefix_ops ++ ops`,`remaining`,`final`,`n`,`b`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- metis_tac[LESS_EQ_TRANS]
      >- metis_tac[] >>
      mp_tac (Q.INST [`vs` |-> `u`, `vs1` |-> `v`, `as` |-> `a`,
        `i` |-> `f`, `rpolicy` |-> `rp`, `liveness` |-> `live`, `ps'` |-> `final`,
        `as1` |-> `b`, `rest'` |-> `remaining`] body_plan_advance_at) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
        qpat_assum `Abbrev (nl = _)`
          (pure_once_rewrite_tac o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        qpat_assum `Abbrev (term = _)`
          (pure_once_rewrite_tac o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  gen_tac >> strip_tac >>
  qspecl_then [`inst`, `cpl`, `u`, `fn`, `r`, `final`, `spill_base`, `ps`,
    `nl`, `lo`, `ra`, `dfg`, `ops`, `ctx`, `rest`, `mem0`, `a`, `live`,
    `cfg`, `bb_is_halting bb`, `term`, `bb.bb_label`, `prog`, `fuel`,
    `Revert_abort`, `v`, `o2pc`] mp_tac gen_inst_assert_frame_sim_deep >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
  disch_then (qx_choosel_then [`n`,`b`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`n`,`b`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qpat_assum `LENGTH (execute_plan _ ops) <= LENGTH prog` mp_tac >>
  qpat_assum `n <= LENGTH (execute_plan _ ops) + 7` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >> decide_tac
QED

Theorem decode_suffix_frame_induction:
  (!k u a. inv_at k u a ==> u.vs_inst_idx = k) /\
  (!n k inst u a.
    inv_at k u a /\ k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
    decode_fault_at inst u /\ inst.inst_opcode = ASSERT /\
    step_inst 0 ctx inst u = Abort Revert_abort (revert_state (set_returndata [] u)) ==>
    exit_at (SUC n) u a) /\
  (!n k inst u a v.
    inv_at k u a /\ k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
    (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT \/
     inst.inst_opcode = NOP /\ inst.inst_operands = [] /\ inst.inst_outputs = []) /\
    step_inst 0 ctx inst u = OK v /\ v = (u with vs_vars := v.vs_vars) ==>
    ?b. inv_at (SUC k) (v with vs_inst_idx := SUC k) b /\
      (exit_at n (v with vs_inst_idx := SUC k) b ==> exit_at (SUC n) u a)) ==>
  !xs k u a. inv_at k u a /\ DROP k bb.bb_instructions = xs /\ pure_decode_run xs u ==>
    exit_at (LENGTH xs) u a
Proof
  strip_tac >> Induct >- simp[pure_decode_run_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `DROP k bb.bb_instructions = inst::xs` >>
  drule get_instruction_drop >> strip_tac >>
  `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst` by
    fs[get_instruction_def] >>
  `u.vs_inst_idx = k` by metis_tac[] >>
  qpat_x_assum `pure_decode_run (_::_) u` mp_tac >>
  PURE_ONCE_REWRITE_TAC [pure_decode_run_def] >> disch_then DISJ_CASES_TAC
  >- (`inst.inst_opcode = ASSERT /\
        step_inst 0 ctx inst u = Abort Revert_abort (revert_state (set_returndata [] u))` by
        (fs[decode_fault_at_def] >> simp[step_inst_non_invoke] >> with_opcode_clause simp) >>
      simp[] >> metis_tac[]) >>
  qpat_x_assum `_ /\ ?v. step_inst_base inst u = OK v /\ _`
    (CONJUNCTS_THEN2 assume_tac (qx_choose_then `v` strip_assume_tac)) >>
  Q.SUBGOAL_THEN
    `pure_decode_opcode inst.inst_opcode \/
      MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]`
    (map_every assume_tac o CONJUNCTS o MATCH_MP read_window_opcode_facts)
  >- metis_tac[MEM] >>
  `step_inst 0 ctx inst u = OK v` by simp[step_inst_non_invoke] >>
  `v = (u with vs_vars := v.vs_vars)` by
    (irule decode_window_step_vars >> asm_rewrite_tac[] >> metis_tac[MEM]) >>
  qpat_assum `!n k inst u a v. _`
    (qspecl_then [`LENGTH xs`, `k`, `inst`, `u`, `a`, `v`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `b` strip_assume_tac) >>
  simp[] >> metis_tac[]
QED

Theorem decode_suffix_frame_revert_reloc:
  !xs k prefix_ops rest_ops ps u a.
    body_plan_inv_reloc_at sh rp unit cpl prog ctx lo o2pc f fn r live dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
      u a ra pc_ret rest mem0 /\
    DROP k bb.bb_instructions = xs /\ pure_decode_run xs u ==>
    ?n out. n <= LENGTH xs * (LENGTH prog + 8) /\
      asm_steps lo o2pc prog n a = AsmRevert out /\
      create_safe_prefix lo o2pc prog n a /\
      venom_asm_terminal_rel (revert_state (set_returndata [] u)) out
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.ISPECL [
    `\k u (pre,suf,plan,st). body_plan_inv_reloc_at sh rp unit cpl prog ctx lo o2pc f fn r live dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after pre suf k plan pc0 u st ra pc_ret rest mem0`,
    `\limit:num u:venom_state (pre:stack_op list,suf:stack_op list,plan:plan_state,st:asm_state).
      ?n out. n <= limit * (LENGTH prog + 8) /\
      asm_steps lo o2pc prog n st = AsmRevert out /\
      create_safe_prefix lo o2pc prog n st /\
      venom_asm_terminal_rel (revert_state (set_returndata [] u)) out`]
    (Q.GENL [`inv_at`, `exit_at`] decode_suffix_frame_induction)) >>
  simp[pairTheory.FORALL_PROD, pairTheory.EXISTS_PROD] >>
  impl_tac
  >- (rpt conj_tac
      >- (rpt strip_tac >> fs[body_plan_inv_reloc_at_def])
      >- (rpt gen_tac >> strip_tac >>
          rename1 `decode_fault_at (EL slot bb.bb_instructions) state` >>
          rename1 `body_plan_inv_reloc_at sh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ prefix remaining slot plan pc0 state asm ra pc_ret rest mem0` >>
          drule body_plan_inv_facts_at >> strip_tac >>
          mp_tac (Q.INST [`inst` |-> `EL slot bb.bb_instructions`, `fuel` |-> `0`,
            `k` |-> `slot`, `ps` |-> `plan`, `u` |-> `state`, `a` |-> `asm`,
            `prefix_ops` |-> `prefix`, `rest_ops` |-> `remaining`]
            decode_suffix_frame_step_reloc) >>
          impl_tac >- simp[] >>
          disch_then (mp_tac o CONJUNCT2) >>
          disch_then (qspec_then `revert_state (set_returndata [] state)` mp_tac) >>
          simp[] >> disch_then (qx_choosel_then [`steps`,`out`] strip_assume_tac) >>
          qexistsl_tac [`steps`,`out`] >> simp[ADD1, RIGHT_ADD_DISTRIB] >> decide_tac) >>
      rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      rename1 `body_plan_inv_reloc_at sh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ prefix remaining slot plan pc0 state asm ra pc_ret rest mem0` >>
      rename1 `step_inst 0 ctx (EL slot bb.bb_instructions) state = OK next` >>
      mp_tac (Q.INST [`inst` |-> `EL slot bb.bb_instructions`, `fuel` |-> `0`,
        `k` |-> `slot`, `ps` |-> `plan`, `u` |-> `state`, `a` |-> `asm`,
        `prefix_ops` |-> `prefix`, `rest_ops` |-> `remaining`]
        decode_suffix_frame_step_reloc) >>
      impl_tac >- simp[] >>
      disch_then (qspec_then `next` mp_tac o CONJUNCT1) >>
      simp[] >> disch_then (qx_choosel_then [`pre`,`remain`,`final`,`steps`,`mid`] strip_assume_tac) >>
      qexistsl_tac [`pre`,`remain`,`final`,`mid`] >> simp[] >>
      disch_then (qx_choosel_then [`suffix_steps`,`out`] strip_assume_tac) >>
      qexistsl_tac [`steps + suffix_steps`,`out`] >>
      rpt conj_tac
      >- (qpat_assum `steps <= LENGTH prog` mp_tac >>
          qpat_assum `suffix_steps <= _` mp_tac >>
          POP_ASSUM_LIST (K all_tac) >> simp[ADD1, RIGHT_ADD_DISTRIB] >> decide_tac)
      >- (irule asm_steps_compose_revert >> goal_assum (drule_at Any) >> simp[])
      >- (irule create_safe_prefix_compose >> goal_assum (drule_at Any) >> simp[]) >>
      qpat_assum `venom_asm_terminal_rel (revert_state _) out` mp_tac >>
      qpat_assum `next = state with vs_vars := _` (pure_once_rewrite_tac o single) >>
      simp[venom_asm_terminal_rel_def, revert_state_def, set_returndata_def]) >>
  qpat_x_assum `DROP k bb.bb_instructions = xs` (SUBST_ALL_TAC o SYM) >>
  disch_then (qspecl_then [`k`,`u`,`prefix_ops`,`rest_ops`,`ps`,`a`] mp_tac) >>
  simp[]
QED
