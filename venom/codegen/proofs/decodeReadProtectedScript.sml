Theory decodeReadProtected
Ancestors
  decodeReadSelectedOwn decodeSuffixOwn decodeAbortBlock decodeAbortDefs decodeAbortReplay symFnSimSpec fnSimSpec
  fnBlockBody fnBlockBodySteps fnStaticAbortBodyFacts fnStaticAbortBoundary frameRel codegenSymRel asmOwnProtectedTrace asmSem asmSymSem
  asmOwnProtectedWithin asmOwnDecodeReadValue asmRunBounded asmSymWithin asmSymSemWithin
  asmSplice asmSpliceOwn
  venomInstructionLookup venomState venomInst venomExecSemantics list rich_list arithmetic

Theorem decode_flat_length[local]:
  MEM xs xss ==> LENGTH xs <= LENGTH (FLAT xss)
Proof
  simp[MEM_SPLIT] >> rpt strip_tac >> simp[FLAT_APPEND]
QED

Theorem decode_block_length[local]:
  !bbs. MEM bb bbs ==> LENGTH bb.bb_instructions <= LENGTH (fn_insts_blocks bbs)
Proof
  simp[venomWfPropsTheory.fn_insts_blocks_flat] >> rpt strip_tac >>
  irule decode_flat_length >> simp[MEM_MAP] >> metis_tac[]
QED

Theorem decode_remaining_budget[local]:
  n + 1 + m <= len /\ SUC d <= ninst ==>
  n < SUC (SUC ninst * (len + 8)) /\
  m + SUC (d * (len + 8)) <= SUC (SUC ninst * (len + 8)) - (n + 1)
Proof
  strip_tac >>
  `SUC d * (len + 8) <= SUC ninst * (len + 8)` by simp[] >>
  pop_assum (assume_tac o PURE_REWRITE_RULE [MULT_CLAUSES]) >>
  pure_rewrite_tac[MULT_CLAUSES] >> decide_tac
QED

Theorem decode_active_protected_suffix:
  body_plan_inv_reloc rp unit cpl p unit.cu_context lo (build_offset_to_pc p)
    fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
    ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    u a ra pc_ret rest mem0 /\
  sym_frame_inv_own lo p env own unit.cu_context cpl fn ret srest labs ps a ss /\
  decode_read_at fn inst u /\
  code_labels_agree p lo /\ asm_static_wf p /\
  (if allow_own then label_flow_own_ok unit.cu_context else label_flow_ok unit.cu_context) /\
  (~allow_own \/ target_code = own) /\
  sym_unit_static_ok unit /\ (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) ==>
  asm_own_protected_trace p env target_code u.vs_requests 1 ss /\
  sym_protected_within (sym_gas_ok (2 * dimword (:256))) p env target_code 1
    (SUC (SUC (LENGTH (FLAT (MAP fn_insts unit.cu_context.ctx_functions))) *
          (LENGTH p + 8))) ss
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\ u.vs_inst_idx = k` by
    fs[body_plan_inv_reloc_def] >>
  `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = inst` by
    (qpat_assum `decode_read_at fn inst u` mp_tac >>
     pure_rewrite_tac[decode_read_at_def] >> strip_tac >>
     gvs[get_instruction_def, AllCaseEqs()]) >>
  drule_all body_plan_inv_inst_reloc >> strip_tac >>
  drule_all decodeReadSelectedOwnTheory.decode_read_selected_numeric_own >>
  disch_then (qx_choosel_then [`out`,`n`,`smid`,`off`,`read_size`,`stk`]
    (map_every assume_tac o CONJUNCTS)) >>
  `!w. pure_decode_run (DROP (SUC k) bb.bb_instructions)
    (update_var out w u with vs_inst_idx := SUC k)` by
    (drule_all decode_read_suffix >>
     disch_then (qspecl_then [`0`,`unit.cu_context`]
       (qx_choosel_then [`dest`,`value`] strip_assume_tac)) >> gvs[]) >>
  conj_tac >- suspend "trace" >>
  suspend "budget"
QED

Resume decode_active_protected_suffix[trace]:
  pure_once_rewrite_tac[arithmeticTheory.ONE] >>
  pure_once_rewrite_tac[CONJUNCT2 asm_own_protected_trace_def] >> disj2_tac >>
  qexistsl_tac [`n`,`smid`,`off`,`read_size`,`stk`] >>
  conj_tac >- metis_tac[sym_steps_mode_ok, sym_steps_mode_def] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  gen_tac >>
  qpat_assum `!w. ?m b bs. _` (qspec_then `w`
    (qx_choosel_then [`m`,`b`,`bs`] (CONJUNCTS_THEN2 assume_tac strip_assume_tac))) >>
  irule asm_own_protected_trace_prepend >> qexistsl_tac [`m`,`bs`] >>
  conj_tac >- metis_tac[sym_steps_mode_ok, sym_steps_mode_def] >>
  simp[asm_own_protected_trace_def] >>
  qpat_assum `body_plan_inv_reloc rp unit cpl p _ lo _ fi fn r lv dfg cfg ch
    growth sb ctr fn_ops ps_end bb ps_l h promised ps_dfs block_ops ps_dfs_after
    ps_after _ _ (SUC k) _ pc0 _ b ra pc_ret rest mem0` (fn plan =>
      mp_tac (Q.INST [`ss` |-> `bs`, `xs` |-> `DROP (SUC k) bb.bb_instructions`]
        (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
          (SPEC_ALL decode_suffix_frame_exit_own)) plan))) >>
  qpat_assum `!w. pure_decode_run _ _` (qspec_then `w` assume_tac) >>
  simp[update_var_def]
QED

Resume decode_active_protected_suffix[budget]:
  drule body_plan_inv_facts_reloc >> strip_tac >>
  `LENGTH bb.bb_instructions <= LENGTH (fn_insts fn)` by
    (simp[fn_insts_def, decode_block_length]) >>
  `LENGTH (fn_insts fn) <= LENGTH (FLAT (MAP fn_insts unit.cu_context.ctx_functions))` by
    (irule decode_flat_length >> simp[MEM_MAP] >> qexists_tac `fn` >> simp[]) >>
  qabbrev_tac `d = LENGTH (DROP (SUC k) bb.bb_instructions)` >>
  qabbrev_tac `ninst = LENGTH (FLAT (MAP fn_insts unit.cu_context.ctx_functions))` >>
  `SUC d <= ninst` by (fs[Abbr `d`, LENGTH_DROP] >> decide_tac) >>
  qabbrev_tac `fuel_limit = SUC (SUC ninst * (LENGTH p + 8))` >>
  `n < fuel_limit` by
    (qpat_assum `!w. ?m b bs. _` (qspec_then `0w` strip_assume_tac) >>
     drule_all decode_remaining_budget >> simp[Abbr `fuel_limit`]) >>
  `sym_steps_own p env target_code n ss = SymOK smid` by
    metis_tac[sym_steps_mode_ok, sym_steps_mode_def] >>
  `sym_gas_ok (2 * dimword (:256)) (EL smid.sym_base.as_pc p) smid.sym_stack` by
    (qpat_assum `EL smid.sym_base.as_pc p = _` (pure_once_rewrite_tac o single) >>
     Cases_on `read_size` >>
     simp_tac (srw_ss()) [NoAsms, own_decode_read_opcode_def, sym_gas_ok_def,
       asm_inst_gas_ok_def, asm_mem_ranges_bounded]) >>
  pure_once_rewrite_tac[arithmeticTheory.ONE] >>
  match_mp_tac (Q.INST [`a` |-> `smid`, `n` |-> `n`, `off` |-> `off`,
    `read_size` |-> `read_size`, `stk` |-> `stk`] sym_protected_within_read) >>
  rpt (conj_tac >-
    (first_assum ACCEPT_TAC ORELSE
     qpat_assum `!target_code j pre. _` (qspec_then `target_code` ACCEPT_TAC))) >>
  gen_tac >>
  qpat_assum `!w. ?m b bs. _` (qspec_then `w`
    (qx_choosel_then [`m`,`b`,`bs`] (CONJUNCTS_THEN2 assume_tac strip_assume_tac))) >>
  `sym_run_within_for (sym_step_own p env target_code)
    (sym_gas_ok (2 * dimword (:256))) (\i. F) p
    (SUC (d * (LENGTH p + 8))) bs` by
    (qunabbrev_tac `d` >>
     qpat_assum `body_plan_inv_reloc rp unit cpl p _ lo _ fi fn r lv dfg cfg ch
       growth sb ctr fn_ops ps_end bb ps_l h promised ps_dfs block_ops ps_dfs_after
       ps_after _ _ (SUC k) _ pc0 _ b ra pc_ret rest mem0` (fn plan =>
       mp_tac (Q.INST [`ss` |-> `bs`, `xs` |-> `DROP (SUC k) bb.bb_instructions`]
         (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
           (SPEC_ALL decode_suffix_frame_within_own)) plan))) >>
     qpat_assum `!w. pure_decode_run _ _` (qspec_then `w` assume_tac) >>
     simp[]) >>
  irule sym_protected_within_mono >>
  qexists_tac `m + SUC (d * (LENGTH p + 8))` >>
  conj_tac >- (drule_all decode_remaining_budget >> simp[Abbr `fuel_limit`]) >>
  irule sym_protected_within_prepend >>
  conj_tac >-
    (qpat_assum `!target_code j pre. j < m /\ _ ==> _`
       (qspec_then `target_code` ACCEPT_TAC)) >>
  qexists_tac `bs` >>
  conj_tac >- metis_tac[sym_steps_mode_ok, sym_steps_mode_def] >>
  simp[sym_protected_within_def]
QED

Finalise decode_active_protected_suffix

Theorem decode_abort_cut_protected_trace:
  body_inv_abort_reloc rp unit cpl p unit.cu_context lo (build_offset_to_pc p)
    fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
    ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    u a Inv ra pc_ret rest mem0 /\
  sym_frame_inv_own lo p env own unit.cu_context cpl fn ret srest labs ps a ss /\
  (?inst. decode_read_at fn inst u) /\ a.as_requests = req /\
  code_labels_agree p lo /\ asm_static_wf p /\
  (if allow_own then label_flow_own_ok unit.cu_context else label_flow_ok unit.cu_context) /\
  (~allow_own \/ target_code = own) /\
  sym_unit_static_ok unit /\ (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) ==>
  asm_own_protected_trace p env target_code req 1 ss
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?inst. decode_read_at fn inst u` (qx_choose_then `inst` assume_tac) >>
  drule body_inv_abort_plan_reloc >> strip_tac >>
  `fn_frame_inv unit.cu_context cpl lo fn ra rest mem0 ps u a` by
    fs[body_plan_inv_reloc_def] >>
  `a.as_requests = u.vs_requests` by (drule static_abort_frame_cut >> simp[]) >>
  `u.vs_requests = req` by metis_tac[] >>
  drule_all decode_active_protected_suffix >> simp[]
QED

Theorem decode_body_read_cut:
  body_plan_inv_reloc rp unit cpl p unit.cu_context lo (build_offset_to_pc p)
    fi fn r lv dfg cfg ch growth sb ctr fn_ops ps_end bb ps_l h promised
    ps_dfs block_ops ps_dfs_after ps_after prefix_ops rest_ops k ps pc0
    u a ra pc_ret rest mem0 /\
  sym_frame_inv_own lo p env own unit.cu_context cpl fn ret srest labs ps a ss /\
  decode_read_at fn inst u /\
  code_labels_agree p lo /\ asm_static_wf p /\
  (if allow_own then label_flow_own_ok unit.cu_context else label_flow_ok unit.cu_context) /\
  sym_unit_static_ok unit /\ (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) ==>
  ?post n out.
    block_rest fuel unit.cu_context fn bb u = Abort Revert_abort post /\
    asm_steps lo (build_offset_to_pc p) p n a = AsmRevert out /\
    venom_asm_terminal_rel post out /\
    sym_decode_abort allow_own lo (build_offset_to_pc p) p env own unit.cu_context
      a ss Revert_abort post
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\ u.vs_inst_idx = k /\
    fn_frame_inv unit.cu_context cpl lo fn ra rest mem0 ps u a` by
    fs[body_plan_inv_reloc_def] >>
  `get_instruction bb k = SOME inst` by gvs[decode_read_at_def] >>
  drule_all (SRULE [cost_le_def] (Q.INST [`d` |-> `LENGTH bb.bb_instructions - k`,
    `q` |-> `NONE`] body_decode_read_empty_revert_reloc)) >>
  disch_then (qspec_then `fuel` (qx_choosel_then [`post`, `n`, `out'`] strip_assume_tac)) >>
  drule_all decode_read_exec_block >>
  disch_then (qspecl_then [`fuel`, `unit.cu_context`] (qx_choose_then `post'` strip_assume_tac)) >>
  `post' = post` by fs[] >>
  qpat_x_assum `post' = post` SUBST_ALL_TAC >>
  `a.as_requests = u.vs_requests` by (drule static_abort_frame_cut >> simp[]) >>
  `post.vs_requests = u.vs_requests` by
    (qpat_assum `post = revert_state _`
       (fn th => mp_tac (AP_TERM ``venom_state_vs_requests`` th)) >>
     simp[revert_state_def,set_returndata_def]) >>
  qexistsl_tac [`post`,`n`,`out'`] >> simp[block_rest_def] >>
  simp[sym_decode_abort_def] >> qexistsl_tac [`0`,`a`,`ss`] >>
  simp[asm_steps_def,sym_steps_mode_def,sym_steps_def,sym_steps_own_def] >>
  gen_tac >> disch_tac >> drule_all decode_active_protected_suffix >> strip_tac >> simp[]
QED
