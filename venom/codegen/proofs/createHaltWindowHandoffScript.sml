Theory createHaltWindowHandoff
Ancestors
  decodeReadHandoff decodeReadPlain decodeAbortReplay decodeReadProtected decodeAbortDefs
  fnBlockBodySteps blockSimHelpers asmSem asmRunBounded codegenRel planExec
  codegenAsmStaticWf codegenSymRel contextCodegenRel asmSpliceOwn
  asmOwnDecodeReadValue asmOwnProtectedTrace asmOwnProtectedWithin
  asmSymSem asmSymWithin asmIR venomExecSemantics venomInst venomState
  finite_map list arithmetic

Theorem window_decode_read_selected_handoff:
  body_plan_inv_reloc rp unit cpl prog ctx lo o2pc fi fn r lv dfg cfg ch
    growth sb ctr fn_ops ps_end bb ps_l h promised ps_dfs block_ops ps_dfs_after
    ps_after prefix_ops rest_ops k ps pc0 u a ra pc_ret rest mem0 /\
  get_instruction bb k = SOME inst /\ inst.inst_outputs = [dest] /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  (!e. step_inst fuel ctx inst u <> Error e) ==>
  ?j mid loaded w stk.
    asm_steps lo o2pc prog j a = AsmOK mid /\
    mid.as_pc < LENGTH prog /\
    EL mid.as_pc prog = AsmOp (if inst.inst_opcode = SHA3 then "SHA3" else "MLOAD") /\
    asm_steps lo o2pc prog 1 mid = AsmOK loaded /\
    loaded.as_stack = w :: stk /\
    (decode_read_at fn next (update_var dest w u with vs_inst_idx := SUC k) ==>
     ?post n out.
       exec_block fuel ctx bb (update_var dest w u with vs_inst_idx := SUC k) =
         Abort Revert_abort post /\
       post.vs_requests = u.vs_requests /\
       asm_steps lo o2pc prog n loaded = AsmRevert out /\
       out.as_requests = post.vs_requests /\
       venom_asm_terminal_rel post out)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst` by
    fs[get_instruction_def] >>
  drule_all decode_read_selected_numeric_word_plain >>
  disch_then (qx_choosel_then [`ops`,`final`,`w`,`b`] strip_assume_tac) >>
  drule_all decode_read_frame_advance_reloc_plain >>
  disch_then (qx_choose_then `remaining` strip_assume_tac) >>
  qabbrev_tac `u2 = update_var dest w u with vs_inst_idx := SUC k` >>
  qexistsl_tac [`j`,`mid`,`loaded`,`w`,`stk`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  strip_tac >>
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
  qexistsl_tac [`post`,`m + n`,`out`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qpat_assum `Abbrev (u2 = _)`
      (pure_once_rewrite_tac o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
      first_assum ACCEPT_TAC)
  >- (qpat_assum `u2.vs_requests = u.vs_requests` (pure_once_rewrite_tac o single o SYM) >>
      first_assum ACCEPT_TAC)
  >- (irule asm_steps_compose_revert >> qexists_tac `b` >> asm_rewrite_tac[]) >>
  fs[venom_asm_terminal_rel_def]
QED
