Theory decodeReadPlain
Ancestors
  decodeReadSelected decodeReadEmitted decodeReadPostfix decodeAbortBlock fnFrameDeepAbort fnBlockBodySteps
  generatedPrefixSim deepResidualSim frameViewFacts planEmissionProps asmFrame asmRunBounded
  stackOpSim asmSem fnPlanPrefix blockSimHelpers asmIR venomEffects
  opcodeClass codegenRel frameRel unitShapeDefs stackPlanGen planExec
  venomWf venomInst venomState sorting finite_map rich_list
  list arithmetic decodeReadAlias deepInstSim[qualified] fnBlockBodyClasses contextCodegenRel
  fnPlanLineageInventory venomInstructionLookup decodeAbortDefs stackModel asmSymOwnStraightPc decodeReadEmittedOwn
  decodeReadPostfixOwn decodeReadFrame fnBlockBody fnFramePrefix symControlTerminalPrepareOwn symInstKinds
  symInstPiecesFacts symPostfixSim symEmitSim planSpillBounds symBodyStaticFacts asmSymModeOwn
  asmSymForwardOwn asmSymBridge asmOwnDecodeReadValue codegenSymRel asmSpliceOwn asmSymPcOwn
  asmSymSem asmSymWithin venomExecSemantics venomExecProofs

Theorem decode_read_selected_numeric_word_plain:
  body_plan_inv_reloc rpolicy unit cpl prog ctx lo o2pc f fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 u a
      ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  (!e. step_inst fuel ctx inst u <> Error e) /\ inst.inst_outputs = [out] ==>
  ?ops final w b.
    generate_inst_plan liveness dfg cfg fn inst
      (live_vars_at liveness bb.bb_label (k + 1)) (bb_is_halting bb)
      (k + 1 < LENGTH bb.bb_instructions /\
       is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
      bb.bb_label ps = SOME (ops, final) /\
    asm_steps lo o2pc prog (LENGTH (execute_plan cpl.cp_initial_fmp ops)) a = AsmOK b /\
    b.as_pc = a.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops) /\
    fn_frame_inv ctx cpl lo fn ra rest mem0 final (update_var out w u) b /\
    create_safe_prefix lo o2pc prog (LENGTH (execute_plan cpl.cp_initial_fmp ops)) a /\
    ?j m mid loaded stk.
      j + (1 + m) = LENGTH (execute_plan cpl.cp_initial_fmp ops) /\
      asm_steps lo o2pc prog j a = AsmOK mid /\
      mid.as_pc < LENGTH prog /\
      EL mid.as_pc prog = AsmOp (if inst.inst_opcode = SHA3 then "SHA3" else "MLOAD") /\
      asm_steps lo o2pc prog 1 mid = AsmOK loaded /\
      loaded.as_stack = w :: stk /\
      asm_steps lo o2pc prog m loaded = AsmOK b
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule body_plan_inv_facts_reloc >> strip_tac >>
  drule_all body_plan_inv_inst_reloc >> strip_tac >>
  drule_all body_plan_inv_static_reloc >> strip_tac >>
  drule body_plan_inv_equiv_reloc >> simp[] >> strip_tac >>
  `inst.inst_opcode <> INVOKE` by
    (qpat_assum `MEM inst.inst_opcode _` mp_tac >> simp[] >> strip_tac >> gvs[]) >>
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
  `?stk. loaded.as_stack = value :: stk` by
    (qpat_assum `venom_asm_rel lo (arranged with ps_stack := _) _ loaded`
       (assume_tac o SIMP_RULE (srw_ss()) [] o CONJUNCT1 o
        REWRITE_RULE [venom_asm_rel_def]) >>
     `loaded.as_stack <> []` by
       (drule plan_stack_rel_length >> simp[stack_push_def, LENGTH_SNOC] >>
        Cases_on `loaded.as_stack` >> simp[]) >>
     `HD loaded.as_stack = value` by
       (drule plan_stack_rel_hd >>
        simp[stack_push_def, LAST_SNOC, dead_stack_marker_def, operand_val_def,
             update_var_def, FLOOKUP_UPDATE]) >>
     qpat_assum `HD loaded.as_stack = value` mp_tac >>
     qpat_assum `loaded.as_stack <> []` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> Cases_on `loaded.as_stack` >> simp[]) >>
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
  >- first_assum ACCEPT_TAC
  >-
    (qpat_assum `LENGTH (execute_plan _ ops) = _` (pure_once_rewrite_tac o single) >>
     first_assum ACCEPT_TAC) >>
  qexistsl_tac [`m`,`n`,`mid with as_stack := mid.as_stack ++ rest`,
    `loaded with as_stack := loaded.as_stack ++ rest`,`stk ++ rest`] >>
  pure_rewrite_tac[asm_state_accfupds, combinTheory.K_THM] >>
  rpt conj_tac
  >- (qpat_assum `LENGTH (execute_plan _ ops) = _` mp_tac >>
      POP_ASSUM_LIST (K all_tac) >> decide_tac)
  >- first_assum ACCEPT_TAC
  >- (qpat_assum `asm_block_at prog mid.as_pc [AsmOp name]`
      (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [asm_block_at_cons]))
  >- (`name = (if inst.inst_opcode = SHA3 then "SHA3" else "MLOAD")` by
        (qpat_assum `venom_to_evm_name inst.inst_opcode = SOME name` mp_tac >>
         qpat_assum `MEM inst.inst_opcode _` mp_tac >>
         POP_ASSUM_LIST (K all_tac) >> simp[] >> strip_tac >>
         gvs[venom_to_evm_name_def]) >>
      pop_assum (pure_once_rewrite_tac o single o SYM) >>
      qpat_assum `asm_block_at prog mid.as_pc [AsmOp name]`
        (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [asm_block_at_cons]))
  >- first_assum ACCEPT_TAC
  >- (qpat_assum `loaded.as_stack = value :: stk` (pure_once_rewrite_tac o single) >>
      simp_tac bool_ss [APPEND]) >>
  first_assum ACCEPT_TAC
QED

Theorem decode_read_selected_numeric_plain:
  body_plan_inv_reloc rpolicy unit cpl prog ctx lo o2pc f fn r liveness dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0 u a
      ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  (!e. step_inst fuel ctx inst u <> Error e) /\ inst.inst_outputs = [out] ==>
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
  strip_tac >> drule_all decode_read_selected_numeric_word_plain >>
  disch_then (qx_choosel_then [`ops`,`final`,`w`,`b`] strip_assume_tac) >>
  qexistsl_tac [`ops`,`final`,`w`,`b`] >> asm_rewrite_tac[]
QED

Theorem decode_read_frame_advance_reloc_plain:
  body_plan_inv_reloc rp unit cpl prog ctx lo o2pc f fn r live dfg cfg ch
    growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
    block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    u a ra pc_ret rest mem0 /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ inst.inst_outputs = [out] /\
  generate_inst_plan live dfg cfg fn inst (live_vars_at live bb.bb_label (k + 1))
    (bb_is_halting bb) (k + 1 < LENGTH bb.bb_instructions /\
      is_terminator (EL (k + 1) bb.bb_instructions).inst_opcode)
    bb.bb_label ps = SOME (ops,final) /\
  fn_frame_inv ctx cpl lo fn ra rest mem0 final (update_var out w u) b /\
  b.as_pc = a.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops) ==>
  ?remaining_ops.
    LENGTH (execute_plan cpl.cp_initial_fmp ops) <= LENGTH prog /\
    body_plan_inv_reloc rp unit cpl prog ctx lo o2pc f fn r live dfg cfg ch
      growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
      block_ops ps_dfs_after ps_after (prefix_ops ++ ops) remaining_ops
      (SUC k) final pc0 (update_var out w u with vs_inst_idx := SUC k)
      b ra pc_ret rest mem0
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule body_plan_inv_facts_reloc >> strip_tac >>
  drule_all body_plan_inv_inst_reloc >> strip_tac >>
  drule_all body_plan_inv_static_reloc >> strip_tac >>
  drule_all body_plan_inv_step_reloc >>
  disch_then (qx_choosel_then [`emitted_ops`,`next_plan`,`remaining_ops`]
    (map_every assume_tac o CONJUNCTS)) >>
  `emitted_ops = ops /\ next_plan = final` by
    (qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = SOME (emitted_ops,next_plan)`
       mp_tac >>
     qpat_assum `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = SOME (ops,final)`
       (pure_once_rewrite_tac o single) >> simp[]) >>
  qpat_x_assum `emitted_ops = ops` SUBST_ALL_TAC >>
  qpat_x_assum `next_plan = final` SUBST_ALL_TAC >>
  qhdtm_assum `body_plan_inv_reloc`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [body_plan_inv_reloc_def]) >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> ASSIGN /\
    inst.inst_opcode <> JMP /\ inst.inst_opcode <> PHI /\
    inst.inst_opcode <> RETURNDATACOPY` by
    (qpat_assum `MEM inst.inst_opcode _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[] >>
     strip_tac >> simp[is_terminator_def]) >>
  `!j. ~revert_forward_pair bb k j` by
    (simp[revert_forward_pair_def] >> metis_tac[]) >>
  `ssa_form fn` by fs[codegen_ready_fn_def] >>
  `!at. MEM at final.ps_stack \/ at IN FDOM final.ps_spilled ==>
    operand_val (frame_view fn ra (update_var out w u)) lo at =
    operand_val (frame_view fn ra (update_var out w u)) lo (normalize_operand dfg [] at)` by
    (qpat_x_assum `dfg = _` SUBST_ALL_TAC >>
     `!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
       MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled` by
       metis_tac[deepInstSimTheory.marked_operand_owned] >>
     `!op. MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled ==>
       op <> Var out /\ normalize_operand (dfg_build_function fn) [] op <> Var out` by
       (rpt strip_tac >> qpat_assum `!op v. _ ==> ~MEM v _` mp_tac >>
        simp[] >> metis_tac[]) >>
     gen_tac >> disch_tac >>
     drule_at (Pat `generate_inst_plan _ _ _ _ _ _ _ _ _ _ = _`)
       decode_read_preserves_aliases >>
     simp[] >> disch_then (qspecl_then [`w`, `u`, `ra`, `lo`, `at`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[]) >>
  qexists_tac `remaining_ops` >> conj_tac
  >- (qpat_assum `asm_block_at prog a.as_pc (execute_plan _ ops)` (ACCEPT_TAC o MATCH_MP asm_block_at_length)) >>
  mp_tac (Q.INST [`vs` |-> `u`, `vs1` |-> `update_var out w u`, `as` |-> `a`,
     `i` |-> `f`, `rpolicy` |-> `rp`, `liveness` |-> `live`, `ps'` |-> `final`,
     `as1` |-> `b`, `rest'` |-> `remaining_ops`] body_plan_advance_core_reloc) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[update_var_def]) >>
  disch_then ACCEPT_TAC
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
  rpt strip_tac >>
  `stop.sym_base.as_pc = start.sym_base.as_pc + j` by
    (irule own_straight_steps_pc >>
     qexistsl_tac [`env`, `target_code`, `p`] >> simp[] >>
     fs[asm_block_at_def, EVERY_EL] >> metis_tac[LESS_TRANS]) >>
  simp[] >> fs[asm_block_at_def, EVERY_EL] >>
  `start.sym_base.as_pc + j < LENGTH p` by decide_tac >>
  simp[sym_gas_ok_def, create_safe_imp_gas_ok]
QED

Theorem decode_read_selected_numeric_own_plain:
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
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Q.SUBGOAL_THEN `i.inst_opcode = MLOAD \/ i.inst_opcode = ILOAD \/ i.inst_opcode = SHA3`
    ASSUME_TAC >- (qpat_assum `MEM i.inst_opcode _` mp_tac >>
      simp_tac (srw_ss()) [NoAsms]) >>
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
  `MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
    name = (if i.inst_opcode = SHA3 then "SHA3" else "MLOAD")` by simp[Abbr `name`] >>
  drule_all decode_read_regular_plan >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 (K all_tac)
    (CONJUNCTS_THEN2 assume_tac
      (qx_choosel_then [`iops`, `prepared`, `selected`, `rops`, `arranged`, `emitted`,
        `popops`, `popped`, `optops`, `tail`] (map_every assume_tac o CONJUNCTS))))) >>
  qpat_x_assum `selected = _` SUBST_ALL_TAC >>
  qpat_x_assum `name = if _ then _ else _` kall_tac >>
  `fn_shape_ok fn` by
    (qpat_assum `unit_shape_ok unit`
      (qspec_then `fn` mp_tac o REWRITE_RULE [EVERY_MEM] o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
        REWRITE_RULE [unit_shape_ok_def]) >>
     disch_then irule >> first_assum ACCEPT_TAC) >>
  `ssa_form fn` by
    (qpat_assum `codegen_ready_fn fn`
       (map_every assume_tac o CONJUNCTS o REWRITE_RULE [codegen_ready_fn_def]) >>
     first_assum ACCEPT_TAC) >>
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

Resume decode_read_selected_numeric_own_plain[arguments]:
  qabbrev_tac `pre_code = execute_plan cpl.cp_initial_fmp (iops ++ rops)` >>
  qabbrev_tac `post_code = execute_plan cpl.cp_initial_fmp (popops ++ optops)` >>
  `asm_block_at p mid.as_pc (AsmOp name :: post_code)` by
    (qpat_assum `ops = iops ++ rops ++ (SOEmit name :: _)` (fn plan =>
       qpat_assum `asm_block_at p a.as_pc (execute_plan _ ops)`
         (mp_tac o MATCH_MP decode_read_post_code_at o CONJ plan)) >>
     qpat_assum `mid.as_pc = a.as_pc + _` (pure_once_rewrite_tac o single) >>
     simp[Abbr `pre_code`, Abbr `post_code`]) >>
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

Resume decode_read_selected_numeric_own_plain[postfix]:
  `!w. op_kind_ok fn ret (Var out) (Val w)` by
    (gen_tac >> irule ordinary_output_kind >> conj_tac >- first_assum ACCEPT_TAC >>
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
  drule_all decode_read_emitted_own >> disch_then (qspec_then `w` strip_assume_tac) >>
  `asm_block_at p patched.as_pc post_code` by
    (qpat_assum `patched.as_pc = _` (pure_once_rewrite_tac o single) >>
     first_assum ACCEPT_TAC) >>
  `post_code = execute_plan cpl.cp_initial_fmp (popops ++ optops)` by
    simp[Abbr `post_code`] >>
  mp_tac (Q.INST [`inst` |-> `i`, `ctx` |-> `unit.cu_context`, `u` |-> `s`,
    `halting` |-> `bb_is_halting bb`, `live` |-> `live`,
    `post` |-> `post_code`,
    `readss` |-> `own_decode_read_result off (read_size:bytes32 option) w smid`]
    decode_read_postfix_own) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`b`,`bs`] strip_assume_tac) >>
  qexistsl_tac [`LENGTH post_code`,`b`,`bs`] >> conj_tac >- first_assum ACCEPT_TAC >>
  `b.as_pc = a.as_pc + LENGTH (execute_plan cpl.cp_initial_fmp ops)` by
    (qpat_assum `ops = iops ++ rops ++ (SOEmit name :: _)` (pure_rewrite_tac o single) >>
     simp[execute_plan_append, execute_plan_def, exec_stack_op_def,
          Abbr `pre_code`, Abbr `post_code`]) >>
  qunabbrev_tac `live` >> qunabbrev_tac `next_term` >>
  drule_all decode_read_frame_advance_reloc_plain >>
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

Finalise decode_read_selected_numeric_own_plain
