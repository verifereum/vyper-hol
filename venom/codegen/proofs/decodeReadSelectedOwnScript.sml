(* A generated memory read is reached before its result is substituted. *)
Theory decodeReadSelectedOwn
Ancestors
  decodeReadSelected asmSymOwnStraightPc decodeReadEmittedOwn decodeReadPostfixOwn decodeReadFrame decodeAbortDefs
  fnBlockBodySteps fnBlockBody fnFramePrefix fnPlanPrefix
  generatedPrefixSim symControlTerminalPrepareOwn symInstKinds symInstPiecesFacts
  symPostfixSim symEmitSim deepResidualSim planSpillBounds symBodyStaticFacts
  asmSymModeOwn asmSymForwardOwn asmSymBridge asmOwnDecodeReadValue
  codegenSymRel asmSpliceOwn asmSymPcOwn asmSymSem asmSem asmIR codegenRel frameRel
  asmRunBounded asmSymWithin planEmissionProps
  contextCodegenRel stackPlanGen stackModel stackOpSim planExec frameViewFacts
  venomExecSemantics venomExecProofs venomState venomWf venomInst venomEffects
  unitShapeDefs sorting finite_map list rich_list arithmetic
  asmSymTable codeJumpMap codegenSymStaticAt codegenSymO2Mode codegenSymO2Rel
  symInstPrefixOwn o2UnitShapeDefs

Theorem decode_numeric_read_arguments[local]:
  sym_frame_inv_own_at sh lo p env own ctx cpl fn ret srest labs arranged
    (mid with as_stack := mid.as_stack ++ rest) smid /\
  k <= LENGTH mid.as_stack /\ k <= LENGTH smid.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE k smid.sym_stack) ==>
  smid.sym_stack = MAP Val (TAKE k mid.as_stack) ++ DROP k smid.sym_stack
Proof
  strip_tac >>
  qpat_assum `sym_frame_inv_own_at sh _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [sym_frame_inv_own_at_def]) >>
  `LIST_REL (\sv w. sval_conc lo sv = SOME w) smid.sym_stack
    (mid with as_stack := mid.as_stack ++ rest).as_stack` by
    (Cases_on `sh` >> fs[asm_sym_rel_own_at_def, asm_sym_rel_own_def]) >>
  `TAKE k smid.sym_stack = MAP Val (TAKE k
      ((mid with as_stack := mid.as_stack ++ rest).as_stack))` by
    (irule asm_sym_numeric_take_core >> conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `lo` >> first_assum ACCEPT_TAC) >>
  `TAKE k (mid.as_stack ++ rest) = TAKE k mid.as_stack` by
    (irule listTheory.TAKE_APPEND1 >> first_assum ACCEPT_TAC) >>
  `TAKE k smid.sym_stack = MAP Val (TAKE k mid.as_stack)` by
    (qpat_assum `TAKE k smid.sym_stack = _` mp_tac >> simp[]) >>
  qpat_assum `TAKE k smid.sym_stack = MAP Val (TAKE k mid.as_stack)`
    (pure_rewrite_tac o single o SYM) >>
  simp[TAKE_DROP]
QED

Theorem decode_read_argument_shape[local]:
  argc <= LENGTH stack /\ argc = (if hash then 2 else 1) ==>
  ?off size. TAKE argc stack = own_decode_read_args off size /\
      own_decode_read_opcode size = AsmOp (if hash then "SHA3" else "MLOAD")
Proof
  Cases_on `hash` >> Cases_on `stack` >> simp[] >>
  rename1 `argc <= SUC (LENGTH xs)` >> Cases_on `xs` >> simp[] >>
  metis_tac[own_decode_read_args_def, own_decode_read_opcode_def]
QED

Theorem decode_selected_straight_gas[local]:
  !j start code stop.
    asm_block_at p start.sym_base.as_pc code /\ j < LENGTH code /\
    EVERY (\i. i <> AsmOp "JUMP" /\ i <> AsmOp "JUMPI" /\
      !stk. create_safe i stk) code /\
    sym_steps_own p env target_code j start = SymOK stop ==>
    stop.sym_base.as_pc < LENGTH p /\
    sym_gas_ok (2 * dimword (:256)) (EL stop.sym_base.as_pc p) stop.sym_stack
Proof
  rpt strip_tac >>
  `stop.sym_base.as_pc = start.sym_base.as_pc + j` by
    (irule own_straight_steps_pc >>
     qexistsl_tac [`env`, `target_code`, `p`] >> simp[] >>
     fs[asm_block_at_def, EVERY_EL] >> metis_tac[LESS_TRANS]) >>
  simp[] >> fs[asm_block_at_def, EVERY_EL] >>
  `start.sym_base.as_pc + j < LENGTH p` by decide_tac >>
  simp[sym_gas_ok_def, create_safe_imp_gas_ok]
QED

Triviality decode_read_single_output:
  inst_wf i /\ MEM i.inst_opcode [MLOAD; ILOAD; SHA3] ==>
  ?out. i.inst_outputs = [out]
Proof
  simp[MEM] >> rpt strip_tac >> fs[inst_wf_def, LENGTH_EQ_NUM_compute]
QED

Theorem read_selected_numeric_own_at:
  (if allow_own then label_flow_own_ok_at sh unit.cu_context
   else label_flow_ok unit.cu_context) /\ (allow_own \/ sh = ShapeO1) /\
  sym_unit_static_ok_at sh unit /\
  asm_static_wf_tbl p /\
  body_plan_inv_reloc_at sh rp unit cpl p unit.cu_context lo o2pc
    fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
    ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    s a ra pc_ret rest mem0 /\
  sym_frame_inv_own_at sh lo p env own unit.cu_context cpl fn ret srest labs ps a ss /\
  active_inst fn i s /\ MEM i.inst_opcode [MLOAD; ILOAD; SHA3] ==>
  ?out n smid off read_size stk.
    i.inst_outputs = [out] /\
    sym_steps p env n ss = SymOK smid /\
    smid.sym_base.as_pc < LENGTH p /\
    EL smid.sym_base.as_pc p = own_decode_read_opcode read_size /\
    smid.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
    smid.sym_base.as_requests = s.vs_requests /\
    smid.sym_base.as_call_ctx = s.vs_call_ctx /\
    (!target_code j pre. j < n /\ sym_steps_own p env target_code j ss = SymOK pre ==>
      pre.sym_base.as_pc < LENGTH p /\
      sym_gas_ok (2 * dimword (:256)) (EL pre.sym_base.as_pc p) pre.sym_stack) /\
    !w. ?m b bs.
      sym_steps p env m (own_decode_read_result off read_size w smid) = SymOK bs /\
      ?ops' remaining_ops final.
        body_plan_inv_reloc_at sh rp unit cpl p unit.cu_context lo o2pc
          fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
          ps_dfs block_ops ps_dfs_after ps_after (prefix_ops ++ ops') remaining_ops (SUC k)
          final pc0 (update_var out w s with vs_inst_idx := SUC k) b ra pc_ret rest mem0 /\
        sym_frame_inv_own_at sh lo p env own unit.cu_context cpl fn ret srest labs final b bs /\
        n + 1 + m <= LENGTH p /\
        (!target_code j pre. j < m /\
          sym_steps_own p env target_code j (own_decode_read_result off read_size w smid) = SymOK pre ==>
          pre.sym_base.as_pc < LENGTH p /\
          sym_gas_ok (2 * dimword (:256)) (EL pre.sym_base.as_pc p) pre.sym_stack)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Q.SUBGOAL_THEN `i.inst_opcode = MLOAD \/ i.inst_opcode = ILOAD \/ i.inst_opcode = SHA3`
    ASSUME_TAC >- (fs[MEM]) >>
  drule_all body_plan_active_inst_at >> strip_tac >>
  drule_all body_plan_inv_inst_at >> strip_tac >>
  drule body_plan_inv_facts_at >> strip_tac >>
  drule_all body_operands_le_16 >> strip_tac >>
  drule_all body_plan_inv_step_at >>
  disch_then (qx_choosel_then [`ops`,`final`,`remaining`] strip_assume_tac) >>
  drule_all body_plan_inv_static_at >> strip_tac >>
  drule body_plan_inv_equiv_at >> disch_then drule >> disch_then drule >> strip_tac >>
  qhdtm_assum `body_plan_inv_reloc_at`
    (strip_assume_tac o REWRITE_RULE [body_plan_inv_reloc_at_def]) >>
  qabbrev_tac `live = live_vars_at lv bb.bb_label (k + 1)` >>
  qabbrev_tac `next_term = (k + 1 < LENGTH bb.bb_instructions /\
    is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)` >>
  qabbrev_tac `name = if i.inst_opcode = SHA3 then "SHA3" else "MLOAD"` >>
  drule_all decode_read_single_output >> strip_tac >>
  `MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
    name = (if i.inst_opcode = SHA3 then "SHA3" else "MLOAD")` by simp[Abbr `name`] >>
  drule_all decode_read_regular_plan >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 (K all_tac)
    (CONJUNCTS_THEN2 assume_tac
      (qx_choosel_then [`iops`, `prepared`, `selected`, `rops`, `arranged`, `emitted`,
        `popops`, `popped`, `optops`, `tail`] (map_every assume_tac o CONJUNCTS))))) >>
  qpat_x_assum `selected = _` SUBST_ALL_TAC >>
  qpat_x_assum `name = if _ then _ else _` kall_tac >>
  `fn_shape_ok_at sh fn` by
    (Cases_on `sh` >>
     qpat_assum `unit_shape_ok_at _ unit`
       (strip_assume_tac o REWRITE_RULE [unit_shape_ok_at_def, unit_shape_ok_def]) >>
     qpat_assum `EVERY _ unit.cu_context.ctx_functions`
       (qspec_then `fn` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[]) >>
  `~ptr_output_inst_at sh fn i` by
    (qpat_assum `i.inst_opcode = MLOAD \/ _` (DISJ_CASES_THEN2 assume_tac DISJ_CASES_TAC) >>
     Cases_on `sh` >> simp[ptr_output_inst_at_def]) >>
  `ssa_form fn` by
    (qpat_assum `codegen_ready_fn fn`
       (map_every assume_tac o CONJUNCTS o REWRITE_RULE [codegen_ready_fn_def]) >>
     first_assum ACCEPT_TAC) >>
  `!n cs sy sy'. asm_sym_rel_own_at sh lo p env own cs sy /\
    sym_steps_mode_at sh F p env own n sy = SymOK sy' ==>
    ?cs'. asm_steps lo o2pc p n cs = AsmOK cs' /\
          asm_sym_rel_own_at sh lo p env own cs' sy'` by
    (rpt strip_tac >> drule_all asm_sym_steps_mode_sim_at >> simp[]) >>
  qpat_assum `sym_frame_inv_own_at sh _ _ _ _ _ _ _ _ _ _ ps a ss`
    (strip_assume_tac o REWRITE_RULE [sym_frame_inv_own_at_def]) >>
  `!op. MEM op (compute_operands i) ==> MEM op i.inst_operands /\ ~is_label_operand op` by
    (mp_tac (Q.INST [`sh` |-> `sh`, `fn` |-> `fn`, `name` |-> `name`,
       `selected` |-> `compute_operands i`, `inst` |-> `i`]
       named_numeric_selected_operands_at) >>
     qpat_assum `i.inst_opcode = MLOAD \/ _` (DISJ_CASES_THEN2 assume_tac DISJ_CASES_TAC) >>
     simp[]) >>
  `!l. MEM (Label l) (compute_operands i) ==> IS_SOME (FLOOKUP lo l)` by
    (rpt strip_tac >>
     first_x_assum (qspec_then `Label l` mp_tac) >> simp[stackPlanTypesTheory.is_label_operand_def]) >>
  `LENGTH (compute_operands i) <= LENGTH prepared.ps_stack` by
    (qpat_assum `LENGTH (compute_operands i) <= LENGTH (SND _).ps_stack` mp_tac >>
     qpat_assum `emit_input_plan _ _ _ _ = (iops,prepared)`
       (fn th => simp[NoAsms, th])) >>
  drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)
    (SRULE [asm_sym_rel_core_own_at, BETA_THM]
      (Q.INST [`code_ok` |-> `\code. asm_data_env_lo_ok lo p env own /\ code = own /\
                           (sh = ShapeO2 ==> sym_table_lo_ok lo p env)`,
               `prog` |-> `p`, `allow_own` |-> `F`]
        (SPEC_ALL sym_frame_entry_selected_prefix_sim_marked_mode_conditional_at))) >>
  disch_then (drule_at (Pat `emit_input_plan _ _ _ _ = _`)) >>
  disch_then (drule_at (Pat `reorder_plan _ _ _ = _`)) >>
  disch_then (drule_at (Pat `ops = iops ++ rops ++ _`)) >>
  disch_then (drule_at (Pat `asm_sym_rel_own_at _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `sym_kinds_ok_at _ _ _ _ _ _ _`)) >>
  disch_then (qspecl_then [`sb`, `r`, `o2pc`, `labs`, `final`] mp_tac) >>
  (impl_tac >-
    (simp[] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- fs[] >>
     qpat_assum `dfg = dfg_build_function fn` (pure_rewrite_tac o single o SYM) >>
     conj_tac >-
       (simp_tac (srw_ss()) [EVERY_MEM] >> rpt strip_tac >>
        qpat_assum `EVERY (\op. op <> dead_stack_marker /\ _) _`
          (qspec_then `op` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
        simp[] >> disch_then irule >> first_assum ACCEPT_TAC) >>
     first_assum ACCEPT_TAC)) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`mid`,`smid`] strip_assume_tac))) >>
  suspend "arguments"
QED

Resume read_selected_numeric_own_at[arguments]:
  qabbrev_tac `pre_code = execute_plan cpl.cp_initial_fmp (iops ++ rops)` >>
  qabbrev_tac `post_code = execute_plan cpl.cp_initial_fmp (popops ++ optops)` >>
  `asm_block_at p mid.as_pc (AsmOp name :: post_code)` by
    (qpat_assum `ops = iops ++ rops ++ (SOEmit name :: _)` (fn plan =>
       qpat_assum `asm_block_at p a.as_pc (execute_plan _ ops)`
         (mp_tac o MATCH_MP decode_read_post_code_at o CONJ plan)) >>
     qpat_assum `mid.as_pc = a.as_pc + _` (pure_once_rewrite_tac o single) >>
     simp[Abbr `pre_code`, Abbr `post_code`]) >>
  `sym_frame_inv_own_at sh lo p env own unit.cu_context cpl fn ret srest labs arranged
    (mid with as_stack := mid.as_stack ++ rest) smid` by
    simp[sym_frame_inv_own_at_def] >>
  `smid.sym_base.as_pc = mid.as_pc /\ smid.sym_base.as_requests = s.vs_requests /\
      smid.sym_base.as_call_ctx = s.vs_call_ctx` by
    (Cases_on `sh` >>
     fs[asm_sym_rel_own_at_def, asm_sym_rel_own_def, venom_asm_rel_def, frame_view_def]) >>
  qabbrev_tac `argc = LENGTH (compute_operands i)` >>
  `argc <= LENGTH smid.sym_stack /\
    EVERY (\sv. ?w. sv = Val w) (TAKE argc smid.sym_stack)` by
    (qunabbrev_tac `argc` >> irule ordinary_prepared_selected_numeric_mode_at >>
     qexistsl_tac [`allow_own`,`cpl`,`unit.cu_context`,`fn`,`i`,`arranged`,
       `stack_pop (LENGTH (compute_operands i)) arranged.ps_stack`,`ret`,`sh`,`srest`] >> fs[]) >>
  `argc <= LENGTH arranged.ps_stack /\ argc <= LENGTH mid.as_stack` by
    (qunabbrev_tac `argc` >> conj_tac
     >- (qpat_assum `arranged.ps_stack = _ ++ _`
          (mp_tac o AP_TERM ``LENGTH : operand list -> num``) >>
         simp_tac bool_ss [LENGTH_APPEND] >> decide_tac) >>
     drule_all prepared_suffix_concrete_height >> disch_then ACCEPT_TAC) >>
  drule_all decode_numeric_read_arguments >> strip_tac >>
  `?off read_size. TAKE argc mid.as_stack = own_decode_read_args off read_size /\
      own_decode_read_opcode read_size = AsmOp name` by
    (qunabbrev_tac `name` >> irule decode_read_argument_shape >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `LENGTH (own_decode_read_args off read_size) = argc` by
    (qpat_assum `TAKE argc mid.as_stack = _`
       (mp_tac o AP_TERM ``LENGTH : bytes32 list -> num``) >> simp[]) >>
  `mid.as_stack = own_decode_read_args off read_size ++ DROP argc mid.as_stack` by
    (qpat_assum `TAKE argc mid.as_stack = _` (pure_rewrite_tac o single o SYM) >>
     simp[TAKE_DROP]) >>
  `mid.as_pc < LENGTH p /\ EL mid.as_pc p = own_decode_read_opcode read_size /\
    asm_block_at p (mid.as_pc + 1) post_code` by
    fs[asm_block_at_cons] >>
  qexistsl_tac [`out`,`LENGTH pre_code`,`smid`,`off`,`read_size`,`DROP argc smid.sym_stack`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (Cases_on `sh` >> fs[sym_steps_mode_at_def, sym_steps_mode_def]) >>
  conj_tac >-
    (qpat_assum `smid.sym_base.as_pc = _` (pure_rewrite_tac o single) >> first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `smid.sym_base.as_pc = _` (pure_rewrite_tac o single) >> first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `TAKE argc mid.as_stack = _` (pure_rewrite_tac o single o SYM) >>
     first_assum ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `asm_block_at p ss.sym_base.as_pc pre_code` by
    (`ss.sym_base.as_pc = a.as_pc` by
       (Cases_on `sh` >> fs[asm_sym_rel_own_at_def] >> metis_tac[asm_sym_rel_own_pc]) >>
     qpat_assum `ss.sym_base.as_pc = a.as_pc` (pure_once_rewrite_tac o single) >>
     qpat_assum `asm_block_at p a.as_pc (execute_plan _ ops)` mp_tac >>
     qpat_assum `ops = iops ++ rops ++ (SOEmit name :: _)`
       (pure_rewrite_tac o single) >>
     disch_then (mp_tac o CONJUNCT1 o MATCH_MP decode_read_code_at) >>
     simp[Once asm_block_at_append, Abbr `pre_code`]) >>
  conj_tac >-
    (rpt gen_tac >> strip_tac >> irule decode_selected_straight_gas >>
     goal_assum (drule_at (Pat `sym_steps_own _ _ _ _ _ = SymOK _`)) >>
     qexists_tac `pre_code` >>
     (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)) >>
     qunabbrev_tac `pre_code` >>
     drule emit_input_plan_admin >> drule reorder_plan_admin >>
     simp[EVERY_APPEND, plan_admin_execute_safe]) >>
  gen_tac >>
  suspend "postfix"
QED

Resume read_selected_numeric_own_at[postfix]:
  `!w. op_kind_ok_at sh fn ret (Var out) (Val w)` by
    (gen_tac >> irule ordinary_output_kind_at >> conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `i` >> fs[]) >>
  `~retpc_var fn out` by
    (irule noncopy_output_not_retpc >> conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `i` >> fs[]) >>
  `LENGTH (compute_operands i) <= 17` by
    (qunabbrev_tac `argc` >> decide_tac) >>
  `LENGTH (compute_operands i) <= LENGTH prepared.ps_stack` by
    (qunabbrev_tac `argc` >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`inst` |-> `i`, `spillbase` |-> `sb`, `selected` |-> `compute_operands i`]
    decode_read_emitted_plan_facts) >>
  (impl_tac >-
    (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
      (qpat_assum `Abbrev (argc = _)`
         (pure_once_rewrite_tac o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
       first_assum ACCEPT_TAC)))) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `emitted = arranged with ps_stack := stack_push (Var out)
      (stack_pop (LENGTH (own_decode_read_args off read_size)) arranged.ps_stack)` by
    (qpat_assum `LENGTH (own_decode_read_args off read_size) = argc` (pure_once_rewrite_tac o single) >>
     qunabbrev_tac `argc` >> first_assum ACCEPT_TAC) >>
  `LENGTH i.inst_outputs <= 1` by simp[] >>
  drule_all sym_regular_postfix_applicability >>
  disch_then (qspec_then `unit.cu_context` strip_assume_tac) >>
  `EVERY (\op. case op of SOSpill spill_off => spill_off < dimword (:256)
                  | SORestore restore_off => restore_off < dimword (:256) | _ => T) optops /\
    (!spill_off. MEM (SOSpill spill_off) (popops ++ optops) ==>
      spill_off < dimword (:256))` by
    (qpat_assum `ops = iops ++ rops ++ (SOEmit name :: _)` (fn plan =>
       qpat_assum `EVERY _ ops` (map_every assume_tac o CONJUNCTS o
         SIMP_RULE (srw_ss()) [plan, EVERY_APPEND])) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rpt strip_tac >>
     pop_assum (DISJ_CASES_TAC o REWRITE_RULE [MEM_APPEND])
     >- (qpat_assum `EVERY _ popops`
          (qspec_then `SOSpill spill_off` mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
     qpat_assum `EVERY _ optops`
       (qspec_then `SOSpill spill_off` mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
  `LENGTH (own_decode_read_args off read_size) <= LENGTH arranged.ps_stack` by
    (qpat_assum `LENGTH (own_decode_read_args off read_size) = argc`
       (pure_once_rewrite_tac o single) >> first_assum ACCEPT_TAC) >>
  drule_all decode_read_emitted_own_at >> disch_then (qspec_then `w` strip_assume_tac) >>
  `asm_block_at p patched.as_pc post_code` by
    (qpat_assum `patched.as_pc = _` (pure_once_rewrite_tac o single) >>
     first_assum ACCEPT_TAC) >>
  `post_code = execute_plan cpl.cp_initial_fmp (popops ++ optops)` by
    simp[Abbr `post_code`] >>
  mp_tac (Q.INST [`inst` |-> `i`, `ctx` |-> `unit.cu_context`, `u` |-> `s`,
    `halting` |-> `bb_is_halting bb`, `live` |-> `live`,
    `post` |-> `post_code`,
    `readss` |-> `own_decode_read_result off (read_size:bytes32 option) w smid`]
    decode_read_postfix_own_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`b`,`bs`] strip_assume_tac) >>
  qexistsl_tac [`LENGTH post_code`,`b`,`bs`] >> conj_tac >- first_assum ACCEPT_TAC >>
  `b.as_pc = a.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops)` by
    (qpat_assum `ops = iops ++ rops ++ (SOEmit name :: _)` (pure_rewrite_tac o single) >>
     simp[execute_plan_append, execute_plan_def, exec_stack_op_def,
          Abbr `pre_code`, Abbr `post_code`]) >>
  qunabbrev_tac `live` >> qunabbrev_tac `next_term` >>
  drule_all read_frame_advance_at >>
  disch_then (qx_choose_then `remaining_ops` (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`ops`, `remaining_ops`, `final`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qpat_assum `asm_block_at p a.as_pc (execute_plan _ ops)` mp_tac >>
     qpat_assum `ops = iops ++ rops ++ (SOEmit name :: _)`
       (pure_rewrite_tac o single) >>
     disch_then (mp_tac o MATCH_MP asm_block_at_length o
       CONJUNCT1 o MATCH_MP decode_read_code_at) >>
     simp[Abbr `pre_code`, Abbr `post_code`]) >>
  `(own_decode_read_result off read_size w smid).sym_base.as_pc = mid.as_pc + 1` by
    (Cases_on `read_size` >>
     asm_simp_tac (srw_ss()) [own_decode_read_result_def, own_decode_read_value_def,
       asm_next_def]) >>
  `asm_block_at p (own_decode_read_result off read_size w smid).sym_base.as_pc post_code` by
    (qpat_assum `(own_decode_read_result _ _ _ _).sym_base.as_pc = _`
       (pure_once_rewrite_tac o single) >> first_assum ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >> irule decode_selected_straight_gas >>
  goal_assum (drule_at (Pat `sym_steps_own _ _ _ _ _ = SymOK _`)) >>
  qexists_tac `post_code` >>
  (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)) >>
  qunabbrev_tac `post_code` >>
  irule plan_admin_execute_safe >> simp[EVERY_APPEND] >>
  conj_tac
  >- (qpat_assum `(if i.inst_outputs = [] \/ _ then _ else _) = (popops,popped)` mp_tac >>
      simp_tac (srw_ss()) [NoAsms] >>
      IF_CASES_TAC >> simp[plan_admin_op_def] >> metis_tac[popmany_plan_admin]) >>
  qpat_assum `(if FILTER _ _ = [] then _ else _) = (optops,tail)` mp_tac >>
  IF_CASES_TAC >> simp[plan_admin_op_def] >> metis_tac[optimistic_swap_plan_admin]
QED

Finalise read_selected_numeric_own_at

Theorem decode_read_selected_numeric_own_at:
  (if allow_own then label_flow_own_ok_at sh unit.cu_context
   else label_flow_ok unit.cu_context) /\ (allow_own \/ sh = ShapeO1) /\
  sym_unit_static_ok_at sh unit /\
  asm_static_wf_tbl p /\
  body_plan_inv_reloc_at sh rp unit cpl p unit.cu_context lo o2pc
    fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
    ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    s a ra pc_ret rest mem0 /\
  sym_frame_inv_own_at sh lo p env own unit.cu_context cpl fn ret srest labs ps a ss /\
  active_inst fn i s /\ decode_read_at fn i s ==>
  ?out n smid off read_size stk.
    i.inst_outputs = [out] /\
    sym_steps p env n ss = SymOK smid /\
    smid.sym_base.as_pc < LENGTH p /\
    EL smid.sym_base.as_pc p = own_decode_read_opcode read_size /\
    smid.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
    smid.sym_base.as_requests = s.vs_requests /\
    smid.sym_base.as_call_ctx = s.vs_call_ctx /\
    (!target_code j pre. j < n /\ sym_steps_own p env target_code j ss = SymOK pre ==>
      pre.sym_base.as_pc < LENGTH p /\
      sym_gas_ok (2 * dimword (:256)) (EL pre.sym_base.as_pc p) pre.sym_stack) /\
    !w. ?m b bs.
      sym_steps p env m (own_decode_read_result off read_size w smid) = SymOK bs /\
      ?ops' remaining_ops final.
        body_plan_inv_reloc_at sh rp unit cpl p unit.cu_context lo o2pc
          fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
          ps_dfs block_ops ps_dfs_after ps_after (prefix_ops ++ ops') remaining_ops (SUC k)
          final pc0 (update_var out w s with vs_inst_idx := SUC k) b ra pc_ret rest mem0 /\
        sym_frame_inv_own_at sh lo p env own unit.cu_context cpl fn ret srest labs final b bs /\
        n + 1 + m <= LENGTH p /\
        (!target_code j pre. j < m /\
          sym_steps_own p env target_code j (own_decode_read_result off read_size w smid) = SymOK pre ==>
          pre.sym_base.as_pc < LENGTH p /\
          sym_gas_ok (2 * dimword (:256)) (EL pre.sym_base.as_pc p) pre.sym_stack)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then assume_tac decode_read_at_opcode >>
  mp_tac read_selected_numeric_own_at >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem read_selected_numeric_own:
  (if allow_own then label_flow_own_ok unit.cu_context
   else label_flow_ok unit.cu_context) /\ sym_unit_static_ok unit /\
  asm_static_wf p /\ code_labels_agree p lo /\
  body_plan_inv_reloc rp unit cpl p unit.cu_context lo (build_offset_to_pc p)
    fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
    ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    s a ra pc_ret rest mem0 /\
  sym_frame_inv_own lo p env own unit.cu_context cpl fn ret srest labs ps a ss /\
  active_inst fn i s /\ MEM i.inst_opcode [MLOAD; ILOAD; SHA3] ==>
  ?out n smid off read_size stk.
    i.inst_outputs = [out] /\
    sym_steps p env n ss = SymOK smid /\
    smid.sym_base.as_pc < LENGTH p /\
    EL smid.sym_base.as_pc p = own_decode_read_opcode read_size /\
    smid.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
    smid.sym_base.as_requests = s.vs_requests /\
    smid.sym_base.as_call_ctx = s.vs_call_ctx /\
    (!target_code j pre. j < n /\ sym_steps_own p env target_code j ss = SymOK pre ==>
      pre.sym_base.as_pc < LENGTH p /\
      sym_gas_ok (2 * dimword (:256)) (EL pre.sym_base.as_pc p) pre.sym_stack) /\
    !w. ?m b bs.
      sym_steps p env m (own_decode_read_result off read_size w smid) = SymOK bs /\
      ?ops' remaining_ops final.
        body_plan_inv_reloc rp unit cpl p unit.cu_context lo (build_offset_to_pc p)
          fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
          ps_dfs block_ops ps_dfs_after ps_after (prefix_ops ++ ops') remaining_ops (SUC k)
          final pc0 (update_var out w s with vs_inst_idx := SUC k) b ra pc_ret rest mem0 /\
        sym_frame_inv_own lo p env own unit.cu_context cpl fn ret srest labs final b bs /\
        n + 1 + m <= LENGTH p /\
        (!target_code j pre. j < m /\
          sym_steps_own p env target_code j (own_decode_read_result off read_size w smid) = SymOK pre ==>
          pre.sym_base.as_pc < LENGTH p /\
          sym_gas_ok (2 * dimword (:256)) (EL pre.sym_base.as_pc p) pre.sym_stack)
Proof
  PURE_REWRITE_TAC [body_plan_inv_reloc_o1_alias_def, sym_frame_inv_own_o1_def] >>
  strip_tac >>
  mp_tac (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc p`] read_selected_numeric_own_at) >>
  fs[asm_static_wf_iff_tbl]
QED

Theorem decode_read_selected_numeric_own:
  (if allow_own then label_flow_own_ok unit.cu_context
   else label_flow_ok unit.cu_context) /\ sym_unit_static_ok unit /\
  asm_static_wf p /\ code_labels_agree p lo /\
  body_plan_inv_reloc rp unit cpl p unit.cu_context lo (build_offset_to_pc p)
    fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
    ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    s a ra pc_ret rest mem0 /\
  sym_frame_inv_own lo p env own unit.cu_context cpl fn ret srest labs ps a ss /\
  active_inst fn i s /\ decode_read_at fn i s ==>
  ?out n smid off read_size stk.
    i.inst_outputs = [out] /\
    sym_steps p env n ss = SymOK smid /\
    smid.sym_base.as_pc < LENGTH p /\
    EL smid.sym_base.as_pc p = own_decode_read_opcode read_size /\
    smid.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
    smid.sym_base.as_requests = s.vs_requests /\
    smid.sym_base.as_call_ctx = s.vs_call_ctx /\
    (!target_code j pre. j < n /\ sym_steps_own p env target_code j ss = SymOK pre ==>
      pre.sym_base.as_pc < LENGTH p /\
      sym_gas_ok (2 * dimword (:256)) (EL pre.sym_base.as_pc p) pre.sym_stack) /\
    !w. ?m b bs.
      sym_steps p env m (own_decode_read_result off read_size w smid) = SymOK bs /\
      ?ops' remaining_ops final.
        body_plan_inv_reloc rp unit cpl p unit.cu_context lo (build_offset_to_pc p)
          fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
          ps_dfs block_ops ps_dfs_after ps_after (prefix_ops ++ ops') remaining_ops (SUC k)
          final pc0 (update_var out w s with vs_inst_idx := SUC k) b ra pc_ret rest mem0 /\
        sym_frame_inv_own lo p env own unit.cu_context cpl fn ret srest labs final b bs /\
        n + 1 + m <= LENGTH p /\
        (!target_code j pre. j < m /\
          sym_steps_own p env target_code j (own_decode_read_result off read_size w smid) = SymOK pre ==>
          pre.sym_base.as_pc < LENGTH p /\
          sym_gas_ok (2 * dimword (:256)) (EL pre.sym_base.as_pc p) pre.sym_stack)
Proof
  PURE_REWRITE_TAC [body_plan_inv_reloc_o1_alias_def, sym_frame_inv_own_o1_def] >>
  strip_tac >>
  mp_tac (Q.INST [`sh` |-> `ShapeO1`, `o2pc` |-> `build_offset_to_pc p`] decode_read_selected_numeric_own_at) >>
  fs[asm_static_wf_iff_tbl]
QED
