Theory decodeReadHandoff
Ancestors
  decodeReadPlain decodeAbortReplay decodeReadProtected decodeAbortDefs
  fnBlockBodySteps blockSimHelpers asmSem asmRunBounded codegenRel planExec
  codegenAsmStaticWf codegenSymRel contextCodegenRel asmSpliceOwn
  asmOwnDecodeReadValue asmOwnProtectedTrace asmOwnProtectedWithin
  asmSymSem asmSymWithin asmIR venomExecSemantics venomInst venomState
  finite_map list arithmetic

Theorem decode_read_revert_handoff_reloc:
  body_plan_inv_reloc rp unit cpl prog ctx lo o2pc fi fn r lv dfg cfg ch
    growth sb ctr fn_ops ps_end bb ps_l h promised ps_dfs block_ops ps_dfs_after
    ps_after prefix_ops rest_ops k ps pc0 u a ra pc_ret rest mem0 /\
  get_instruction bb k = SOME inst /\ inst.inst_outputs = [dest] /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  (!e. step_inst fuel ctx inst u <> Error e) /\
  (!w. decode_read_at fn next (update_var dest w u with vs_inst_idx := SUC k)) ==>
  ?j mid loaded w stk post n out.
    asm_steps lo o2pc prog j a = AsmOK mid /\
    mid.as_pc < LENGTH prog /\
    EL mid.as_pc prog = AsmOp (if inst.inst_opcode = SHA3 then "SHA3" else "MLOAD") /\
    asm_steps lo o2pc prog 1 mid = AsmOK loaded /\
    loaded.as_stack = w :: stk /\
    exec_block fuel ctx bb (update_var dest w u with vs_inst_idx := SUC k) =
      Abort Revert_abort post /\
    post.vs_requests = u.vs_requests /\
    asm_steps lo o2pc prog n loaded = AsmRevert out /\
    venom_asm_terminal_rel post out
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst` by
    fs[get_instruction_def] >>
  drule_all decode_read_selected_numeric_word_plain >>
  disch_then (qx_choosel_then [`ops`,`final`,`w`,`b`] strip_assume_tac) >>
  drule_all decode_read_frame_advance_reloc_plain >>
  disch_then (qx_choose_then `remaining` strip_assume_tac) >>
  qabbrev_tac `u2 = update_var dest w u with vs_inst_idx := SUC k` >>
  `decode_read_at fn next u2` by simp[Abbr `u2`] >>
  `u2.vs_inst_idx = SUC k /\ u2.vs_requests = u.vs_requests` by
    simp[Abbr `u2`, update_var_def] >>
  `lookup_block u2.vs_current_bb fn.fn_blocks = SOME bb` by
    (qpat_assum `body_plan_inv_reloc rp unit cpl prog ctx lo o2pc fi fn r lv dfg cfg ch
       growth sb ctr fn_ops ps_end bb ps_l h promised ps_dfs block_ops ps_dfs_after
       ps_after (prefix_ops ++ ops) remaining (SUC k) final pc0 u2 b ra pc_ret rest mem0`
       (strip_assume_tac o REWRITE_RULE [body_plan_inv_reloc_def]) >>
     first_assum ACCEPT_TAC) >>
  `get_instruction bb (SUC k) = SOME next` by
    (qpat_assum `decode_read_at fn next u2` (mp_tac o REWRITE_RULE [decode_read_at_def]) >>
     simp[]) >>
  drule_all (SRULE [fnSimSpecTheory.cost_le_def]
    (Q.INST [`d` |-> `LENGTH bb.bb_instructions - k`, `q` |-> `NONE`]
      body_decode_read_revert_requests_reloc)) >>
  disch_then (qspec_then `fuel` (qx_choosel_then [`post`,`n`,`out`] strip_assume_tac)) >>
  qexistsl_tac [`j`,`mid`,`loaded`,`w`,`stk`,`post`,`m + n`,`out`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qpat_assum `Abbrev (u2 = _)`
      (pure_once_rewrite_tac o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
      first_assum ACCEPT_TAC)
  >- (qpat_assum `u2.vs_requests = u.vs_requests` (pure_once_rewrite_tac o single o SYM) >>
      first_assum ACCEPT_TAC) >>
  irule asm_steps_compose_revert >> qexists_tac `b` >> asm_rewrite_tac[]
QED

Theorem decode_read_protected_handoff_own:
  body_plan_inv_reloc rp unit cpl p unit.cu_context lo (build_offset_to_pc p)
    fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
    ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    u a ra pc_ret rest mem0 /\
  sym_frame_inv_own lo p env own unit.cu_context cpl fn ret srest labs ps a ss /\
  active_inst fn inst u /\ MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  (!dest w. inst.inst_outputs = [dest] ==>
    decode_read_at fn next (update_var dest w u with vs_inst_idx := SUC k)) /\
  (if allow_own then label_flow_own_ok unit.cu_context else label_flow_ok unit.cu_context) /\
  sym_unit_static_ok unit /\ (~allow_own \/ target_code = own) /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) ==>
  asm_own_protected_trace p env target_code u.vs_requests 2 ss /\
  sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env target_code 2
    (LENGTH p + SUC (SUC (LENGTH (FLAT (MAP fn_insts unit.cu_context.ctx_functions))) *
      (LENGTH p + 8))) ss
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `code_labels_agree p lo /\ codegen_assembly rp unit = SOME p /\
    unit_shape_ok unit /\ codegen_ready unit.cu_context` by
    fs[body_plan_inv_reloc_def, codegen_context_obligations_def] >>
  `asm_static_wf p` by (irule codegen_asm_static_wf >> metis_tac[]) >>
  drule_all decode_read_selected_numeric_own_plain >>
  disch_then (qx_choosel_then [`dest`,`n`,`smid`,`off`,`read_size`,`stk`]
    (map_every assume_tac o CONJUNCTS)) >>
  `sym_steps_own p env target_code n ss = SymOK smid` by
    metis_tac[sym_steps_mode_def, sym_steps_mode_ok] >>
  qabbrev_tac `limit =
    SUC (SUC (LENGTH (FLAT (MAP fn_insts unit.cu_context.ctx_functions))) *
      (LENGTH p + 8))` >>
  `!w. asm_own_protected_trace p env target_code u.vs_requests 1
       (own_decode_read_result off read_size w smid) /\
       sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env target_code 1
         (LENGTH p + limit - (n + 1)) (own_decode_read_result off read_size w smid)` by
    (gen_tac >>
     qpat_assum `!w. ?m b bs. _` (qspec_then `w`
       (qx_choosel_then [`m`,`b`,`bs`] strip_assume_tac)) >>
     `decode_read_at fn next (update_var dest w u with vs_inst_idx := SUC k)` by simp[] >>
     drule_all decode_active_protected_suffix >>
     qpat_assum `Abbrev (limit = _)`
       (pure_once_rewrite_tac o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     simp[update_var_def] >>
     strip_tac >>
     `sym_steps_own p env target_code m (own_decode_read_result off read_size w smid) =
       SymOK bs` by metis_tac[sym_steps_mode_def, sym_steps_mode_ok] >>
     conj_tac >- (irule asm_own_protected_trace_prepend >> qexistsl_tac [`m`,`bs`] >> simp[]) >>
     irule sym_protected_within_mono >> qexists_tac `m + limit` >>
     conj_tac >- decide_tac >>
     irule sym_protected_within_prepend >>
     conj_tac >-
       (qpat_assum `!target_code j pre. j < m /\ _ ==> _`
          (qspec_then `target_code` ACCEPT_TAC)) >>
     qexists_tac `bs` >> simp[]) >>
  conj_tac >-
    (pure_once_rewrite_tac[TWO] >>
     pure_once_rewrite_tac[CONJUNCT2 asm_own_protected_trace_def] >>
     disj2_tac >> qexistsl_tac [`n`,`smid`,`off`,`read_size`,`stk`] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     gen_tac >> first_x_assum (qspec_then `w` (ACCEPT_TAC o CONJUNCT1))) >>
  `n < LENGTH p + limit` by
    (qpat_assum `!w. ?m b bs. _` (qspec_then `0w` strip_assume_tac) >> decide_tac) >>
  `sym_gas_ok (2 * dimword (:256)) (EL smid.sym_base.as_pc p) smid.sym_stack` by
    (qpat_assum `EL smid.sym_base.as_pc p = _` (pure_once_rewrite_tac o single) >>
     Cases_on `read_size` >>
     simp[own_decode_read_opcode_def, sym_gas_ok_def, asm_inst_gas_ok_def,
          asm_mem_ranges_bounded]) >>
  qpat_assum `Abbrev (limit = _)`
    (pure_once_rewrite_tac o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  CONV_TAC (RATOR_CONV (RATOR_CONV (RAND_CONV (REWR_CONV TWO)))) >>
  match_mp_tac (Q.INST [`a` |-> `smid`, `n` |-> `n`, `off` |-> `off`,
    `read_size` |-> `read_size`, `stk` |-> `stk`] sym_protected_within_read) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qpat_assum `!target_code j pre. j < n /\ _ ==> _`
      (qspec_then `target_code` ACCEPT_TAC)) >>
  gen_tac >> first_x_assum (qspec_then `w` (ACCEPT_TAC o CONJUNCT2))
QED
