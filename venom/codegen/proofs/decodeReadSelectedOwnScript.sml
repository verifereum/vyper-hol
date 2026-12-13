(* A generated memory read is reached before its result is substituted. *)
Theory decodeReadSelectedOwn
Ancestors
  decodeReadEmittedOwn decodeReadPostfixOwn decodeReadFrame decodeAbortDefs
  fnBlockBodySteps fnBlockBody fnFramePrefix fnPlanPrefix
  generatedPrefixSim symControlTerminalPrepareOwn symInstKinds symInstPiecesFacts
  symPostfixSim symEmitSim deepResidualSim planSpillBounds symBodyStaticFacts
  asmSymModeOwn asmSymForwardOwn asmSymBridge asmOwnDecodeReadValue
  codegenSymRel asmSpliceOwn asmSymPcOwn asmSymSem asmSem asmIR codegenRel frameRel
  asmRunBounded asmSymWithin planEmissionProps
  contextCodegenRel stackPlanGen stackModel stackOpSim planExec frameViewFacts
  venomExecSemantics venomExecProofs venomState venomWf venomInst venomEffects
  unitShapeDefs sorting finite_map list rich_list arithmetic

Theorem execute_plan_mload_middle_at[local]:
  asm_block_at prog pc (execute_plan fmp (preops ++ SOEmit name :: postops)) ==>
  asm_block_at prog pc
    (execute_plan fmp preops ++ AsmOp name :: execute_plan fmp postops) /\
  asm_block_at prog (pc + LENGTH (execute_plan fmp preops))
    (AsmOp name :: execute_plan fmp postops) /\
  pc + LENGTH (execute_plan fmp preops) < LENGTH prog /\
  EL (pc + LENGTH (execute_plan fmp preops)) prog = AsmOp name
Proof
  simp[Once execute_plan_append, execute_plan_def, exec_stack_op_def] >>
  simp[Once asm_block_at_append, Once asm_block_at_append, asm_block_at_cons]
QED

Theorem decode_numeric_read_arguments[local]:
  sym_frame_inv_own lo p env own ctx cpl fn ret srest labs arranged
    (mid with as_stack := mid.as_stack ++ rest) smid /\
  k <= LENGTH mid.as_stack /\ k <= LENGTH smid.sym_stack /\
  EVERY (\sv. ?w. sv = Val w) (TAKE k smid.sym_stack) ==>
  smid.sym_stack = MAP Val (TAKE k mid.as_stack) ++ DROP k smid.sym_stack
Proof
  strip_tac >>
  qpat_assum `sym_frame_inv_own _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [sym_frame_inv_own_def, asm_sym_rel_own_def]) >>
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
  Induct
  >- (gen_tac >> Cases >> simp[asm_block_at_cons, sym_steps_own_def] >>
      simp[sym_gas_ok_def, create_safe_imp_gas_ok]) >>
  gen_tac >> Cases >> simp[asm_block_at_cons] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `sym_steps_own _ _ _ (SUC _) _ = _` mp_tac >>
  simp[Once sym_steps_own_def] >>
  Cases_on `sym_step_own p env target_code h start` >> simp[] >>
  rename1 `sym_step_own p env target_code h start = SymOK next` >>
  disch_tac >>
  `next.sym_base.as_pc = start.sym_base.as_pc + 1` by
    (drule_all sym_step_own_pc_next >> simp[]) >>
  first_x_assum irule >> qexistsl_tac [`t`,`next`] >> simp[]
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
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Q.SUBGOAL_THEN `i.inst_opcode = MLOAD \/ i.inst_opcode = ILOAD \/ i.inst_opcode = SHA3`
    ASSUME_TAC >- fs[decode_read_at_def] >>
  drule_all body_plan_active_inst_reloc >> strip_tac >>
  drule_all body_plan_inv_inst_reloc >> strip_tac >>
  drule body_plan_inv_facts_reloc >> strip_tac >>
  drule_all body_operands_le_16 >> strip_tac >>
  drule_all body_plan_inv_step_reloc >>
  disch_then (qx_choosel_then [`ops`,`final`,`remaining`] strip_assume_tac) >>
  drule_all body_plan_inv_static_reloc >> strip_tac >>
  drule body_plan_inv_equiv_reloc >> disch_then drule >> disch_then drule >> strip_tac >>
  qhdtm_assum `body_plan_inv_reloc`
    (strip_assume_tac o REWRITE_RULE [body_plan_inv_reloc_def]) >>
  qabbrev_tac `live = live_vars_at lv bb.bb_label (k + 1)` >>
  qabbrev_tac `next_term = (k + 1 < LENGTH bb.bb_instructions /\
    is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)` >>
  qabbrev_tac `name = if i.inst_opcode = SHA3 then "SHA3" else "MLOAD"` >>
  `?out. i.inst_outputs = [out]` by
    (qpat_assum `inst_wf i` mp_tac >>
     gvs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  `venom_to_evm_name i.inst_opcode = SOME name /\ ~is_commutative i.inst_opcode` by
    fs[Abbr `name`, venom_to_evm_name_def, is_commutative_def] >>
  `generate_regular_inst_plan lv dfg cfg fn i live (bb_is_halting bb)
     next_term bb.bb_label ps = (ops,final)` by
    (qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     gvs[generate_inst_plan_def, is_pre_codegen_opcode_def, is_param_opcode_def,
         is_unlowered_fmp_opcode_def, is_raw_fmp_opcode_def,
         is_unlowered_internal_call_opcode_def]) >>
  drule_all regular_plan_selected_prefix >>
  disch_then (qx_choosel_then
    [`iops`,`prepared`,`selected`,`rops`,`arranged`,`emitted`,
     `popops`,`popped`,`optops`,`tail`] strip_assume_tac) >>
  `selected = compute_operands i` by fs[] >>
  qpat_x_assum `selected = _` SUBST_ALL_TAC >>
  `(if i.inst_outputs = [] \/ bb_is_halting bb then ([],emitted)
     else popmany_plan (MAP Var (FILTER (\x. ~MEM x live) i.inst_outputs)) emitted) =
     (popops,popped)` by
    (qpat_assum `i.inst_outputs = [out]` (fn outs =>
       qpat_assum `if _ then (popops,popped) = _ else _` mp_tac >>
       Cases_on `bb_is_halting bb` >>
       pop_assum (fn guard => simp[NoAsms, outs, guard])) >>
     disch_then strip_assume_tac >> asm_rewrite_tac[]) >>
  `(if FILTER (\x. MEM x live) i.inst_outputs = [] then ([],popped)
     else optimistic_swap_plan dfg i live next_term popped) = (optops,tail)` by
    (qpat_assum `i.inst_outputs = [out]` (fn outs =>
       qpat_assum `if _ then (optops,tail) = _ else _` mp_tac >>
       Cases_on `MEM out live` >>
       pop_assum (fn guard => simp[NoAsms, outs, guard])) >>
     disch_then strip_assume_tac >> asm_rewrite_tac[]) >>
  `emitted.ps_alloc = arranged.ps_alloc` by fs[emit_output_fold_alloc] >>
  drule_all regular_postfix_alloc_frame >> strip_tac >>
  `arranged.ps_alloc.sa_spill_base = final.ps_alloc.sa_spill_base /\
   arranged.ps_alloc.sa_next_offset <= final.ps_alloc.sa_next_offset` by
    (qpat_assum `emitted.ps_alloc = arranged.ps_alloc`
       (pure_rewrite_tac o single o SYM) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `fn_shape_ok fn` by (fs[unit_shape_ok_def, EVERY_MEM] >> metis_tac[]) >>
  `ssa_form fn` by fs[codegen_ready_fn_def] >>
  `!n cs sy sy'. asm_sym_rel_own lo p env own cs sy /\
    sym_steps_mode F p env own n sy = SymOK sy' ==>
    ?cs'. asm_steps lo (build_offset_to_pc p) p n cs = AsmOK cs' /\
          asm_sym_rel_own lo p env own cs' sy'` by
    (rpt strip_tac >> drule_all asm_sym_steps_mode_sim >> simp[]) >>
  qpat_assum `sym_frame_inv_own _ _ _ _ _ _ _ _ _ _ ps a ss`
    (strip_assume_tac o REWRITE_RULE [sym_frame_inv_own_def]) >>
  `!op. MEM op (compute_operands i) ==> MEM op i.inst_operands /\ ~is_label_operand op` by
    (drule_at (Pat `venom_to_evm_name`)
        (Q.INST [`selected` |-> `compute_operands i`, `inst` |-> `i`]
           (SPEC_ALL named_numeric_selected_operands)) >>
     disch_then (qspec_then `fn` mp_tac) >>
     (impl_tac >- fs[]) >> simp[]) >>
  `!l. MEM (Label l) (compute_operands i) ==> IS_SOME (FLOOKUP lo l)` by
    (rpt strip_tac >>
     first_x_assum (qspec_then `Label l` mp_tac) >> simp[stackPlanTypesTheory.is_label_operand_def]) >>
  `ops = iops ++ rops ++ (SOEmit name :: (popops ++ optops))` by simp[APPEND_ASSOC] >>
  `LENGTH (compute_operands i) <= LENGTH prepared.ps_stack` by
    (qpat_assum `LENGTH (compute_operands i) <= LENGTH (SND _).ps_stack` mp_tac >>
     qpat_assum `emit_input_plan _ _ _ _ = (iops,prepared)`
       (fn th => simp[NoAsms, th])) >>
  drule_at (Pat `fn_frame_inv _ _ _ _ _ _ _ _ _ _`)
    (SRULE [asm_sym_rel_core_own, BETA_THM]
      (Q.INST [`code_ok` |-> `\code. asm_data_env_lo_ok lo p env own /\ code = own`,
               `prog` |-> `p`, `o2pc` |-> `build_offset_to_pc p`, `allow_own` |-> `F`]
        (SPEC_ALL sym_frame_entry_selected_prefix_sim_marked_mode_conditional))) >>
  disch_then (drule_at (Pat `emit_input_plan _ _ _ _ = _`)) >>
  disch_then (drule_at (Pat `reorder_plan _ _ _ = _`)) >>
  disch_then (drule_at (Pat `ops = iops ++ rops ++ _`)) >>
  disch_then (drule_at (Pat `asm_sym_rel_own _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `sym_kinds_ok _ _ _ _ _ _`)) >>
  disch_then (qspecl_then [`sb`,`r`,`labs`,`final`] mp_tac) >>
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

Resume decode_read_selected_numeric_own[arguments]:
  qabbrev_tac `pre_code = execute_plan cpl.cp_initial_fmp (iops ++ rops)` >>
  qabbrev_tac `post_code = execute_plan cpl.cp_initial_fmp (popops ++ optops)` >>
  `asm_block_at p mid.as_pc (AsmOp name :: post_code)` by
    (qpat_assum `asm_block_at p a.as_pc (execute_plan _ ops)` mp_tac >>
     qpat_assum `ops = iops ++ rops ++ (SOEmit name :: _)`
       (pure_rewrite_tac o single) >>
     disch_then (strip_assume_tac o MATCH_MP execute_plan_mload_middle_at) >>
     qpat_assum `mid.as_pc = a.as_pc + _` (pure_rewrite_tac o single) >>
     simp_tac bool_ss [Abbr `post_code`, Abbr `pre_code`] >>
     first_assum ACCEPT_TAC) >>
  `sym_frame_inv_own lo p env own unit.cu_context cpl fn ret srest labs arranged
    (mid with as_stack := mid.as_stack ++ rest) smid` by
    simp[sym_frame_inv_own_def] >>
  `smid.sym_base.as_pc = mid.as_pc /\ smid.sym_base.as_requests = s.vs_requests /\
      smid.sym_base.as_call_ctx = s.vs_call_ctx` by
    fs[asm_sym_rel_own_def, venom_asm_rel_def, frame_view_def] >>
  qabbrev_tac `argc = LENGTH (compute_operands i)` >>
  `argc <= LENGTH smid.sym_stack /\
    EVERY (\sv. ?w. sv = Val w) (TAKE argc smid.sym_stack)` by
    (qunabbrev_tac `argc` >> irule ordinary_prepared_selected_numeric_mode >>
     qexistsl_tac [`allow_own`,`cpl`,`unit.cu_context`,`fn`,`i`,`arranged`,
       `stack_pop (LENGTH (compute_operands i)) arranged.ps_stack`,`ret`,`srest`] >> fs[]) >>
  `argc <= LENGTH arranged.ps_stack /\ argc <= LENGTH mid.as_stack` by
    (qpat_assum `venom_asm_rel lo arranged _ mid`
      (pure_rewrite_tac o single o SYM o MATCH_MP (SPEC_ALL plan_stack_rel_length)
       o CONJUNCT1 o REWRITE_RULE [venom_asm_rel_def]) >>
     qpat_assum `arranged.ps_stack = _ ++ _`
       (mp_tac o AP_TERM ``LENGTH : operand list -> num``) >>
     qunabbrev_tac `argc` >> simp_tac bool_ss [LENGTH_APPEND] >> decide_tac) >>
  drule_all decode_numeric_read_arguments >> strip_tac >>
  `argc = (if i.inst_opcode = SHA3 then 2 else 1)` by
    (qpat_assum `inst_wf i` mp_tac >>
     fs[Abbr `argc`, inst_wf_def, compute_operands_def,
        python_stack_operands_def, ir_specific_operand_order_def]) >>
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
    (qpat_assum `sym_steps_mode F _ _ _ _ _ = _`
       (ACCEPT_TAC o SIMP_RULE bool_ss [sym_steps_mode_def])) >>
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
    (qpat_assum `asm_sym_rel_own lo p env own a ss`
       (pure_once_rewrite_tac o single o MATCH_MP asm_sym_rel_own_pc) >>
     qpat_assum `asm_block_at p a.as_pc (execute_plan _ ops)` mp_tac >>
     qpat_assum `ops = iops ++ rops ++ (SOEmit name :: _)`
       (pure_rewrite_tac o single) >>
     disch_then (mp_tac o CONJUNCT1 o MATCH_MP execute_plan_mload_middle_at) >>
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

Resume decode_read_selected_numeric_own[postfix]:
  `!w. op_kind_ok fn ret (Var out) (Val w)` by
    (gen_tac >> irule ordinary_output_kind >> conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `i` >> fs[]) >>
  `~retpc_var fn out` by
    (irule noncopy_output_not_retpc >> conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `i` >> fs[]) >>
  drule_all (Q.INST [`outputs` |-> `i.inst_outputs`] emit_input_plan_output_exclusion) >>
  strip_tac >>
  `LENGTH (compute_operands i) <= 17` by
    (qunabbrev_tac `argc` >> decide_tac) >>
  `LENGTH (compute_operands i) <= LENGTH prepared.ps_stack` by
    (qunabbrev_tac `argc` >> first_assum ACCEPT_TAC) >>
  drule_all (Q.INST [`outputs` |-> `i.inst_outputs`] reorder_plan_output_exclusion) >>
  strip_tac >>
  `generated_plan_state_wf_marked sb emitted` by
    (irule materialised_emit_resources_marked >>
     qexistsl_tac [`argc`,`i.inst_outputs`,`arranged`,`compute_operands i`] >>
     conj_tac >- (qpat_assum `Abbrev (argc = _)`
       (pure_once_rewrite_tac o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
       first_assum ACCEPT_TAC) >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `argc`])) >>
  `emitted = arranged with ps_stack := stack_push (Var out)
      (stack_pop (LENGTH (own_decode_read_args off read_size)) arranged.ps_stack)` by
    fs[Abbr `argc`] >>
  `EVERY (\op. case op of Var x => x <> out | _ => T) arranged.ps_stack /\
    (!op. op IN FDOM arranged.ps_spilled ==> case op of Var x => x <> out | _ => T)` by
    (qpat_assum `i.inst_outputs = [out]` (fn outs =>
       conj_tac
       >- qpat_assum `EVERY _ arranged.ps_stack`
            (ACCEPT_TAC o SIMP_RULE bool_ss [outs, EVERY_DEF])
       >> qpat_assum `!op. op IN FDOM arranged.ps_spilled ==> _`
            (ACCEPT_TAC o SIMP_RULE bool_ss [outs, EVERY_DEF]))) >>
  `stack_get_depth (Var out) emitted.ps_stack = SOME 0` by
    simp[stack_get_depth_push] >>
  `plan_slots_bounded sb emitted /\ spill_alloc_layout_wf emitted.ps_alloc emitted.ps_spilled` by
    (qpat_assum `generated_plan_state_wf_marked sb emitted` mp_tac >>
     simp_tac bool_ss [generated_plan_state_wf_marked_def]) >>
  `ops_spill_bounded sb final.ps_alloc.sa_next_offset (popops ++ optops)` by
    (irule regular_postfix_ops_spill_bounded >>
     qexistsl_tac [`dfg`,`bb_is_halting bb`,`i`,`live`,`emitted`,`popped`,
       `tail`,`next_term`] >> simp[]) >>
  `r.sr_spill_base <= sb` by fs[plan_slots_bounded_def, alloc_slots_bounded_def] >>
  `!off b. MEM (SOSpill off) (popops ++ optops) /\ in_mem_range off 32 b ==>
    closure_spill_byte unit.cu_context cpl fn.fn_name b /\ context_spill_byte cpl b` by
    (mp_tac (Q.INST [`ops` |-> `popops ++ optops`, `ctx` |-> `unit.cu_context`,
       `cplan` |-> `cpl`, `name` |-> `fn.fn_name`,
       `upper` |-> `final.ps_alloc.sa_next_offset`] scratch_ops_region_confined) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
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
  drule_all decode_read_emitted_own >> disch_then (qspec_then `w` strip_assume_tac) >>
  `asm_block_at p patched.as_pc post_code` by
    (qpat_assum `patched.as_pc = _` (pure_once_rewrite_tac o single) >>
     first_assum ACCEPT_TAC) >>
  `post_code = execute_plan cpl.cp_initial_fmp (popops ++ optops)` by
    simp[Abbr `post_code`] >>
  drule_all decode_read_postfix_own >>
  disch_then (qx_choosel_then [`b`,`bs`] strip_assume_tac) >>
  qexistsl_tac [`LENGTH post_code`,`b`,`bs`] >> conj_tac >- first_assum ACCEPT_TAC >>
  `b.as_pc = a.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops)` by
    (qpat_assum `ops = iops ++ rops ++ (SOEmit name :: _)` (pure_rewrite_tac o single) >>
     simp[execute_plan_append, execute_plan_def, exec_stack_op_def,
          Abbr `pre_code`, Abbr `post_code`]) >>
  qunabbrev_tac `live` >> qunabbrev_tac `next_term` >>
  drule_all decode_read_frame_advance_reloc >>
  disch_then (qx_choose_then `remaining_ops` (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`ops`, `remaining_ops`, `final`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qpat_assum `asm_block_at p a.as_pc (execute_plan _ ops)` mp_tac >>
     qpat_assum `ops = iops ++ rops ++ (SOEmit name :: _)`
       (pure_rewrite_tac o single) >>
     disch_then (mp_tac o MATCH_MP asm_block_at_length o
       CONJUNCT1 o MATCH_MP execute_plan_mload_middle_at) >>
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

Finalise decode_read_selected_numeric_own
