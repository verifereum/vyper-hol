Theory decodeReadSelected
Ancestors
  decodeReadEmitted decodeReadPostfix decodeAbortBlock fnFrameDeepAbort fnBlockBodySteps
  generatedPrefixSim deepResidualSim frameViewFacts planEmissionProps asmFrame asmRunBounded stackOpSim asmSem fnPlanPrefix blockSimHelpers
  asmIR venomEffects opcodeClass codegenRel frameRel unitShapeDefs stackPlanGen planExec
  venomWf venomInst venomState sorting finite_map rich_list list arithmetic

Theorem decode_read_regular_plan:
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ inst_wf inst /\
  inst.inst_outputs = [out] /\
  name = (if inst.inst_opcode = SHA3 then "SHA3" else "MLOAD") /\
  generate_inst_plan lv dfg cfg fn inst live halt term label ps = SOME (ops,final) ==>
  venom_to_evm_name inst.inst_opcode = SOME name /\
  ((name = "MLOAD" /\ LENGTH (compute_operands inst) = 1) \/
   (name = "SHA3" /\ LENGTH (compute_operands inst) = 2)) /\
  LENGTH (compute_operands inst) = (if inst.inst_opcode = SHA3 then 2 else 1) /\
  ?iops prepared selected rops arranged emitted popops popped optops tail.
    emit_input_plan inst.inst_opcode (compute_operands inst) live ps = (iops,prepared) /\
    reorder_plan dfg selected prepared = (rops,arranged) /\
    selected = compute_operands inst /\
    emitted = FOLDL (\st out. st with ps_stack := stack_push (Var out) st.ps_stack)
      (arranged with ps_stack := stack_pop (LENGTH (compute_operands inst)) arranged.ps_stack)
      inst.inst_outputs /\
    (if inst.inst_outputs = [] \/ halt then ([],emitted)
     else popmany_plan (MAP Var (FILTER (\x. ~MEM x live) inst.inst_outputs)) emitted) =
      (popops,popped) /\
    (if FILTER (\x. MEM x live) inst.inst_outputs = [] then ([],popped)
     else optimistic_swap_plan dfg inst live term popped) = (optops,tail) /\
    final = release_dead_spills live tail /\
    ops = iops ++ rops ++ (SOEmit name :: (popops ++ optops)) /\
    arranged.ps_alloc.sa_spill_base = final.ps_alloc.sa_spill_base /\
    arranged.ps_alloc.sa_next_offset <= final.ps_alloc.sa_next_offset
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `venom_to_evm_name inst.inst_opcode = SOME name /\ ~is_commutative inst.inst_opcode` by
    gvs[venom_to_evm_name_def, is_commutative_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    gvs[inst_wf_def, compute_operands_def, python_stack_operands_def,
        ir_specific_operand_order_def] >>
  conj_tac >-
    gvs[inst_wf_def, compute_operands_def, python_stack_operands_def,
        ir_specific_operand_order_def] >>
  `generate_regular_inst_plan lv dfg cfg fn inst live halt term label ps = (ops,final)` by
    (qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     gvs[generate_inst_plan_def, is_pre_codegen_opcode_def, is_param_opcode_def]) >>
  drule_all regular_plan_selected_prefix >>
  disch_then (qx_choosel_then
    [`iops`, `prepared`, `selected`, `rops`, `arranged`, `emitted`,
     `popops`, `popped`, `optops`, `tail`]
    (map_every assume_tac o CONJUNCTS)) >>
  `arranged.ps_alloc.sa_spill_base = final.ps_alloc.sa_spill_base /\
   arranged.ps_alloc.sa_next_offset <= final.ps_alloc.sa_next_offset` by
    (drule_all regular_postfix_alloc_frame >> simp[emit_output_fold_alloc]) >>
  `(if inst.inst_outputs = [] \/ halt then ([],emitted)
    else popmany_plan (MAP Var (FILTER (\x. ~MEM x live) inst.inst_outputs)) emitted) =
    (popops,popped)` by
    (qpat_assum `if _ then (popops,popped) = _ else _` mp_tac >>
     qpat_assum `inst.inst_outputs = [out]` (fn th => simp_tac (srw_ss()) [th]) >>
     Cases_on `halt` >> simp[]) >>
  `(if FILTER (\x. MEM x live) inst.inst_outputs = [] then ([],popped)
    else optimistic_swap_plan dfg inst live term popped) = (optops,tail)` by
    (qpat_assum `if _ then (optops,tail) = _ else _` mp_tac >>
     qpat_assum `inst.inst_outputs = [out]` (fn th => simp_tac (srw_ss()) [th]) >>
     Cases_on `MEM out live` >> simp[]) >>
  `selected = compute_operands inst` by
    (qpat_x_assum `selected = _ \/ _` mp_tac >> asm_simp_tac bool_ss []) >>
  qexistsl_tac [`iops`, `prepared`, `selected`, `rops`, `arranged`, `emitted`,
    `popops`, `popped`, `optops`, `tail`] >> fs[APPEND_ASSOC]
QED

Theorem decode_read_code_at:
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

Theorem decode_read_emitted_plan_facts:
  emit_input_plan inst.inst_opcode (compute_operands inst) live ps = (iops,prepared) /\
  reorder_plan dfg selected prepared = (rops,arranged) /\
  LENGTH selected <= LENGTH prepared.ps_stack /\
  LENGTH selected <= 17 /\
  inst.inst_outputs = [out] /\
  EVERY (\op. EVERY (\out. case op of Var x => x <> out | _ => T)
    inst.inst_outputs) ps.ps_stack /\
  (!op. op IN FDOM ps.ps_spilled ==>
    EVERY (\out. case op of Var x => x <> out | _ => T) inst.inst_outputs) /\
  plan_state_residual_wf_marked spillbase selected
    (LENGTH selected) arranged /\
  emitted = FOLDL (\st out. st with ps_stack := stack_push (Var out) st.ps_stack)
    (arranged with ps_stack := stack_pop (LENGTH selected) arranged.ps_stack)
    inst.inst_outputs ==>
  emitted = arranged with ps_stack := stack_push (Var out)
    (stack_pop (LENGTH selected) arranged.ps_stack) /\
  EVERY (\op. case op of Var x => x <> out | _ => T) arranged.ps_stack /\
  (!op. op IN FDOM arranged.ps_spilled ==> case op of Var x => x <> out | _ => T) /\
  generated_plan_state_wf_marked spillbase emitted /\
  stack_get_depth (Var out) emitted.ps_stack = SOME 0
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all (Q.INST [`outputs` |-> `inst.inst_outputs`] emit_input_plan_output_exclusion) >>
  strip_tac >>
  drule_all (Q.INST [`outputs` |-> `inst.inst_outputs`] reorder_plan_output_exclusion) >>
  strip_tac >>
  `emitted = arranged with ps_stack := FOLDL (\stk x. stack_push (Var x) stk)
    (stack_pop (LENGTH selected) arranged.ps_stack) inst.inst_outputs` by
    (qpat_assum `emitted = _` mp_tac >> simp[FOLDL]) >>
  mp_tac (Q.INST [`ps` |-> `arranged`, `n` |-> `LENGTH (selected:operand list)`, `outputs` |-> `inst.inst_outputs`]
    materialised_emit_resources_marked) >>
  (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[]))) >>
  strip_tac >>
  mp_tac (Q.INST [`ps` |-> `arranged`, `n` |-> `LENGTH (selected:operand list)`]
    materialised_emit_singleton_depth) >>
  qpat_assum `inst.inst_outputs = [out]` (fn th => fs[th, FOLDL, EVERY_DEF])
QED

Theorem decode_read_post_code_at:
  ops = iops ++ rops ++ (SOEmit name :: (popops ++ optops)) /\
  asm_block_at prog pc (execute_plan fmp ops) ==>
  asm_block_at prog (pc + LENGTH (execute_plan fmp (iops ++ rops)))
    (AsmOp name :: execute_plan fmp (popops ++ optops))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`preops` |-> `iops ++ rops`, `postops` |-> `popops ++ optops`]
    decode_read_code_at) >> simp[APPEND_ASSOC] >>
  metis_tac[]
QED

Theorem decode_read_selected_numeric:
  body_plan_inv_reloc rpolicy unit cpl prog ctx lo o2pc f fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 u a
      ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  decode_read_at fn inst u /\ inst.inst_outputs = [out] ==>
  ?ops final w b.
    generate_inst_plan liveness dfg cfg fn inst
      (live_vars_at liveness bb.bb_label (k + 1)) (bb_is_halting bb)
      (k + 1 < LENGTH bb.bb_instructions /\
       is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
      bb.bb_label ps = SOME (ops, final) /\
    asm_steps lo o2pc prog (LENGTH (execute_plan cpl.cp_initial_fmp ops)) a = AsmOK b /\
    b.as_pc = a.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops) /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 final (update_var out w u) b /\
    create_safe_prefix lo o2pc prog (LENGTH (execute_plan cpl.cp_initial_fmp ops)) a
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule body_plan_inv_facts_reloc >> strip_tac >>
  drule_all body_plan_inv_inst_reloc >> strip_tac >>
  drule_all body_plan_inv_static_reloc >> strip_tac >>
  drule body_plan_inv_equiv_reloc >> simp[] >> strip_tac >>
  `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ inst.inst_opcode <> INVOKE` by
    (drule decodeAbortDefsTheory.decode_read_at_opcode >> disch_then assume_tac >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `MEM inst.inst_opcode _` mp_tac >>
     simp_tac (srw_ss()) [MEM] >> strip_tac >> gvs[]) >>
  `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[] >>
  `!e. step_inst fuel ctx inst u <> Error e` by
    (drule_all decode_read_suffix >>
     disch_then (qspecl_then [`fuel`, `ctx`] strip_assume_tac) >> simp[]) >>
  drule body_plan_inv_label_resolve_reloc >> disch_then
    (qspecl_then [`inst`, `fuel`] mp_tac) >> simp[] >> strip_tac >>
  drule_all body_plan_inv_step_reloc >>
  disch_then (qx_choosel_then [`ops`, `final`, `rest'`] strip_assume_tac) >>
  qhdtm_assum `body_plan_inv_reloc`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [body_plan_inv_reloc_def]) >>
  qabbrev_tac `nl = live_vars_at liveness bb.bb_label (k + 1)` >>
  qabbrev_tac `term = (k + 1 < LENGTH bb.bb_instructions /\
    is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)` >>
  qabbrev_tac `name = if inst.inst_opcode = SHA3 then "SHA3" else "MLOAD"` >>
  `name = (if inst.inst_opcode = SHA3 then "SHA3" else "MLOAD")` by simp[Abbr `name`] >>
  drule_all decode_read_regular_plan >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 (K all_tac)
      (qx_choosel_then [`iops`, `prepared`, `selected`, `rops`, `arranged`, `emitted`,
         `popops`, `popped`, `optops`, `tail`] (map_every assume_tac o CONJUNCTS))))) >>
  qpat_x_assum `name = if _ then _ else _` kall_tac >>
  qpat_x_assum `Abbrev (name = _)` kall_tac >>
  `LENGTH (compute_operands inst) <= 16` by
    (qpat_assum `(name = _ /\ _) \/ _` mp_tac >> strip_tac >> simp[]) >>
  `LENGTH (compute_operands inst) <= LENGTH prepared.ps_stack` by
    (qpat_assum `LENGTH (compute_operands inst) <= LENGTH (SND _).ps_stack` mp_tac >>
     qpat_assum `emit_input_plan _ _ _ _ = _` mp_tac >>
     qpat_assum `Abbrev (nl = _)` mp_tac >> POP_ASSUM_LIST (K all_tac) >>
     simp[markerTheory.Abbrev_def] >> disch_then SUBST1_TAC >> simp[]) >>
  qspecl_then [`inst.inst_opcode`, `compute_operands inst`, `lo`, `ps`, `nl`,
    `iops`, `prepared`, `dfg`, `selected`, `rops`, `arranged`, `spill_base`,
    `fn`, `ra`, `u`, `cpl`, `ops`, `[SOEmit name] ++ popops ++ optops`,
    `ctx`, `rest`, `mem0`, `a`, `prog`, `r`, `final`, `o2pc`]
    mp_tac frame_entry_selected_prefix_sim_marked >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qpat_assum `selected = _` (pure_rewrite_tac o single) >>
    simp_tac bool_ss [PERM_REFL, APPEND] >> first_assum ACCEPT_TAC)) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `mid` (map_every assume_tac o CONJUNCTS)))) >>
  `LENGTH selected <= 17 /\ LENGTH selected <= LENGTH prepared.ps_stack` by
    (qpat_assum `selected = _` (pure_once_rewrite_tac o single) >>
     conj_tac >- decide_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`spillbase` |-> `spill_base`, `live` |-> `nl`] decode_read_emitted_plan_facts) >>
  (impl_tac >-
    (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
      (qpat_assum `selected = _` (pure_once_rewrite_tac o single) >> first_assum ACCEPT_TAC)))) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH selected <= LENGTH arranged.ps_stack` by
    (qpat_assum `arranged.ps_stack = _` (fn th =>
       mp_tac (AP_TERM ``LENGTH : operand list -> num`` th)) >>
     POP_ASSUM_LIST (K all_tac) >> pure_rewrite_tac[LENGTH_APPEND] >> decide_tac) >>
  `LENGTH selected <= LENGTH mid.as_stack` by
    (drule_all prepared_suffix_concrete_height >> disch_then ACCEPT_TAC) >>
  Q.SUBGOAL_THEN `(name = "MLOAD" /\ LENGTH selected = 1) \/
   (name = "SHA3" /\ LENGTH selected = 2)` ASSUME_TAC
  >- (qpat_assum `selected = _` (pure_once_rewrite_tac o single) >>
      first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`n` |-> `LENGTH (selected:operand list)`,
    `view` |-> `frame_view fn ra u with vs_memory := a.as_memory`] decode_read_emitted) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`value`, `loaded`] (map_every assume_tac o CONJUNCTS)) >>
  `LENGTH inst.inst_outputs <= 1` by
    (qpat_assum `inst.inst_outputs = [out]` (fn th => simp_tac (srw_ss()) [th])) >>
  `spill_alloc_layout_wf emitted.ps_alloc emitted.ps_spilled` by
    (qpat_assum `generated_plan_state_wf_marked spill_base emitted`
       (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [generated_plan_state_wf_marked_def])) >>
  `ssa_form fn` by
    (qpat_assum `codegen_ready_fn fn`
       (map_every assume_tac o CONJUNCTS o REWRITE_RULE [codegen_ready_fn_def]) >>
     first_assum ACCEPT_TAC) >>
  `~retpc_var fn out` by
    (mp_tac (Q.INST [`x` |-> `out`] noncopy_output_not_retpc) >>
     qpat_assum `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]`
       (strip_assume_tac o SIMP_RULE (srw_ss()) []) >> simp[]) >>
  `EVERY (\s. case s of SOSpill off => off < dimword (:256)
        | SORestore off => off < dimword (:256) | _ => T) optops` by
    (qpat_assum `EVERY _ ops` mp_tac >> qpat_assum `ops = iops ++ rops ++ _`
       (pure_rewrite_tac o single) >> simp[EVERY_APPEND]) >>
  qabbrev_tac `prefix = execute_plan cpl.cp_initial_fmp (iops ++ rops)` >>
  qabbrev_tac `suffix = execute_plan cpl.cp_initial_fmp (popops ++ optops)` >>
  `execute_plan cpl.cp_initial_fmp ops = prefix ++ (AsmOp name :: suffix)` by
    (qpat_assum `ops = iops ++ rops ++ _` (pure_once_rewrite_tac o single) >>
     simp[Abbr `prefix`, Abbr `suffix`, execute_plan_append, APPEND_ASSOC,
          execute_plan_def, exec_stack_op_def]) >>
  `asm_block_at prog mid.as_pc (AsmOp name :: suffix)` by
    (qpat_assum `ops = iops ++ rops ++ (SOEmit name :: _)` (fn plan =>
       qpat_assum `asm_block_at prog a.as_pc (execute_plan _ ops)`
         (mp_tac o MATCH_MP decode_read_post_code_at o CONJ plan)) >>
     qpat_assum `mid.as_pc = a.as_pc + _` (pure_once_rewrite_tac o single) >>
     simp[Abbr `prefix`, Abbr `suffix`]) >>
  `asm_block_at prog mid.as_pc [AsmOp name] /\
   asm_block_at prog loaded.as_pc suffix` by
    (qpat_assum `asm_block_at prog mid.as_pc (AsmOp name :: suffix)` mp_tac >>
     qpat_assum `loaded.as_pc = _` (pure_once_rewrite_tac o single) >>
     simp_tac bool_ss [asm_block_at_cons, asm_block_at_nil] >> strip_tac >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qpat_assum `mid.as_pc < LENGTH prog` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> decide_tac) >>
  `asm_steps lo o2pc prog 1 mid = AsmOK loaded` by
    (qpat_assum `asm_block_at prog mid.as_pc [AsmOp name]` mp_tac >>
     qpat_assum `asm_step_op o2pc name mid = AsmOK loaded` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> once_rewrite_tac[ONE] >>
     simp[asm_steps_def, asm_step_def, asm_block_at_def]) >>
  `asm_steps lo o2pc prog 1 (mid with as_stack := mid.as_stack ++ rest) =
       AsmOK (loaded with as_stack := loaded.as_stack ++ rest)` by
    (irule (SIMP_RULE (srw_ss()) [asm_state_component_equality]
       (Q.INST [`top` |-> `s.as_stack`] (SPEC_ALL asm_steps_frame))) >>
     first_assum ACCEPT_TAC) >>
  `venom_asm_rel lo emitted
     (update_var out value (frame_view fn ra u with vs_memory := a.as_memory)) loaded` by
    (qpat_assum `emitted = arranged with ps_stack := stack_push _ _`
       (pure_once_rewrite_tac o single) >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`halting` |-> `bb_is_halting bb`, `live` |-> `nl`,
    `next_term` |-> `term`, `w` |-> `value`,
    `post` |-> `suffix`]
    decode_read_postfix) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    simp[Abbr `suffix`])) >>
  disch_then (qx_choose_then `finished` (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `m = LENGTH (prefix:asm_inst list)` >>
  qabbrev_tac `n = LENGTH (suffix:asm_inst list)` >>
  `LENGTH (execute_plan cpl.cp_initial_fmp ops) = m + (1 + n)` by
    (qpat_assum `execute_plan _ ops = _` (pure_once_rewrite_tac o single) >>
     simp[Abbr `m`, Abbr `n`, LENGTH_APPEND]) >>
  `asm_steps lo o2pc prog (1 + n) (mid with as_stack := mid.as_stack ++ rest) =
    AsmOK finished` by
    (irule asm_steps_compose_ok >> goal_assum (drule_at Any) >> simp[]) >>
  `asm_steps lo o2pc prog (m + (1 + n)) a = AsmOK finished` by
    (irule asm_steps_compose_ok >> goal_assum (drule_at Any) >> simp[]) >>
  `EVERY plan_admin_op (iops ++ rops)` by
    (simp[EVERY_APPEND] >> metis_tac[emit_input_plan_admin, reorder_plan_admin]) >>
  `create_safe_prefix lo o2pc prog m a` by
    (irule plan_admin_create_safe_prefix >>
     qexistsl_tac [`cpl.cp_initial_fmp`, `iops ++ rops`] >>
     simp[Abbr `m`, Abbr `prefix`] >>
     qpat_assum `asm_block_at prog a.as_pc (execute_plan _ ops)` mp_tac >>
     qpat_assum `ops = iops ++ rops ++ _` (pure_once_rewrite_tac o single) >>
     simp[execute_plan_append, asm_block_at_append]) >>
  `create_safe_prefix lo o2pc prog 1 (mid with as_stack := mid.as_stack ++ rest)` by
    (qpat_assum `asm_block_at prog mid.as_pc [AsmOp name]` mp_tac >>
     qpat_assum `(name = _ /\ _) \/ _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> once_rewrite_tac[ONE] >>
     simp[asm_block_at_cons, asm_block_at_nil, create_safe_prefix_suc,
          create_safe_prefix_def, create_safe_def] >> strip_tac >> simp[]) >>
  `create_safe_prefix lo o2pc prog (1 + n) (mid with as_stack := mid.as_stack ++ rest)` by
    (qspecl_then [`1`, `n`, `mid with as_stack := mid.as_stack ++ rest`,
       `loaded with as_stack := loaded.as_stack ++ rest`] mp_tac create_safe_prefix_compose >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  `create_safe_prefix lo o2pc prog (m + (1 + n)) a` by
    (qspecl_then [`m`, `1 + n`, `a`, `mid with as_stack := mid.as_stack ++ rest`]
       mp_tac create_safe_prefix_compose >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  qexistsl_tac [`ops`, `final`, `value`, `finished`] >>
  rpt conj_tac
  >- (qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = SOME (ops,final)` mp_tac >>
      qpat_assum `bb.bb_label = u.vs_current_bb` mp_tac >>
      qpat_assum `Abbrev (nl = _)` mp_tac >>
      POP_ASSUM_LIST (K all_tac) >> simp[markerTheory.Abbrev_def] >> metis_tac[])
  >- (qpat_assum `LENGTH (execute_plan _ ops) = _` (pure_once_rewrite_tac o single) >>
      first_assum ACCEPT_TAC)
  >- (qpat_assum `LENGTH (execute_plan _ ops) = _` (pure_once_rewrite_tac o single) >>
      qpat_assum `mid.as_pc = _` mp_tac >>
      qpat_assum `loaded.as_pc = _` mp_tac >>
      qpat_assum `finished.as_pc = _` mp_tac >>
      POP_ASSUM_LIST (K all_tac) >> decide_tac)
  >- first_assum ACCEPT_TAC >>
  qpat_assum `LENGTH (execute_plan _ ops) = _` (pure_once_rewrite_tac o single) >>
  first_assum ACCEPT_TAC
QED
