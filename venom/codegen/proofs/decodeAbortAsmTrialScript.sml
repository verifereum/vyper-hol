Theory decodeAbortAsmTrial
Ancestors
  decodeAbortDefs contextRawReachable contextCodegenRel
  requestCutNativeAbortVisit dftGasFromListLocator dftGasInvOracleFrame
  decodeEntryOverlap decodeSuffixTrace decodeSuffixOrdinary codegenEntryDecodeOwnProtected
  asmOptOwnProtectedTrace asmOptDecodeProtectedRead asmOwnProtectedTrace
  codegenEntryRel codegenAsmStaticWf fnFrameSymbolicPrefix fnPlanPlaceRevertPostamble
  codegenSymRel stackPlanGen
  asmOptFinalizerOwn asmSymOwnCode asmSpliceOwn asmDataEnv asmSymBridge asmWf asmSymSem asmSem
  venomExecProps venomInstProps venomExecSemantics venomState venomInst venomEffects
  venomWf finite_map pred_set list rich_list arithmetic

Triviality decode_abort_cons:
  inst_wf i /\ decode_abort_run (i :: rest) st ==>
  (?post. i.inst_opcode <> INVOKE /\
          step_inst_base i st = Abort Revert_abort post /\
          post.vs_returndata = []) \/
  (?next. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
          step_inst_base i st = OK next /\
          decode_abort_run rest (next with vs_inst_idx := SUC st.vs_inst_idx))
Proof
  simp[decode_abort_run_def] >> strip_tac
  >- (gvs[decode_fault_at_def, step_inst_base_opcode_eqs] >>
      simp[revert_state_def, set_returndata_def]) >>
  drule decode_prefix_noncall >> strip_tac >> disj2_tac >>
  Cases_on `i.inst_outputs = [] \/ operand_only_opcode i.inst_opcode` >> gvs[] >>
  drule_all decode_prefix_result_id >> strip_tac >> metis_tac[]
QED

Triviality decode_abort_cursor:
  DROP st.vs_inst_idx bb.bb_instructions = i :: rest ==>
  st.vs_inst_idx < LENGTH bb.bb_instructions /\
  EL st.vs_inst_idx bb.bb_instructions = i /\
  DROP (SUC st.vs_inst_idx) bb.bb_instructions = rest
Proof
  strip_tac >>
  `st.vs_inst_idx < LENGTH bb.bb_instructions` by
    (qpat_assum `DROP _ _ = _::_` (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
     simp[LENGTH_DROP] >> decide_tac) >>
  drule DROP_EL_CONS >> fs[ADD1]
QED

Theorem decode_abort_suffix_exec_block:
  !suffix st.
    DROP st.vs_inst_idx bb.bb_instructions = suffix /\
    EVERY inst_wf suffix /\ decode_abort_run suffix st ==>
    ?post. exec_block fuel ctx bb st = Abort Revert_abort post /\
           post.vs_returndata = []
Proof
  Induct >- simp[decode_abort_run_def] >> rpt gen_tac >> strip_tac >>
  drule decode_abort_cursor >> strip_tac >>
  `get_instruction bb st.vs_inst_idx = SOME h` by simp[get_instruction_def] >>
  `inst_wf h /\ EVERY inst_wf suffix` by fs[] >>
  drule_all decode_abort_cons >> strip_tac >>
  simp[Once exec_block_def, step_inst_non_invoke] >>
  first_x_assum irule >> simp[]
QED

Triviality decode_abort_suffix_visit:
  !suffix st i.
    DROP st.vs_inst_idx bb.bb_instructions = suffix /\
    EVERY inst_wf suffix /\ decode_abort_run suffix st /\
    lookup_block st.vs_current_bb fn.fn_blocks = SOME bb /\
    wf_function fn /\ raw_reachable vs C fn i st ==>
    ?j t post. raw_reachable vs C fn j t /\ j.inst_opcode <> INVOKE /\
       step_inst_base j t = Abort Revert_abort post /\ post.vs_returndata = []
Proof
  Induct >- simp[decode_abort_run_def] >> rpt gen_tac >> strip_tac >>
  drule decode_abort_cursor >> strip_tac >>
  drule raw_reachable_active >> strip_tac >>
  `i = h` by
    (fs[active_inst_def, wf_function_def] >>
     `lookup_block st.vs_current_bb fn.fn_blocks = SOME bb'` by
       (irule MEM_lookup_block >> fs[fn_labels_def]) >> gvs[]) >>
  `inst_wf h /\ EVERY inst_wf suffix` by fs[] >>
  drule_all decode_abort_cons >> strip_tac >- metis_tac[] >>
  `step_inst 0 C h st = OK next` by simp[step_inst_non_invoke] >>
  drule_all step_preserves_control_flow >> strip_tac >>
  Cases_on `suffix` >- fs[decode_abort_run_def] >>
  qpat_assum `DROP (SUC _) _ = _::_`
    (strip_assume_tac o MATCH_MP
      (Q.INST [`st` |-> `next with vs_inst_idx := SUC st.vs_inst_idx`] decode_abort_cursor
       |> SIMP_RULE (srw_ss()) [])) >>
  qabbrev_tac `step_i = EL (SUC st.vs_inst_idx) bb.bb_instructions` >>
  `active_inst fn step_i (next with vs_inst_idx := SUC st.vs_inst_idx)` by
    (simp[active_inst_def] >> qexists_tac `bb` >>
     metis_tac[lookup_block_label, lookup_block_MEM]) >>
  `raw_reachable vs C fn step_i (next with vs_inst_idx := SUC st.vs_inst_idx)` by
    metis_tac[raw_reachable_next] >>
  qpat_assum `!st i. _`
    (qspecl_then [`next with vs_inst_idx := SUC st.vs_inst_idx`, `step_i`] mp_tac) >>
  simp[]
QED

Theorem decode_abort_context_empty_payload:
  EVERY wf_function C.ctx_functions /\ fn_inst_wf fn /\
  raw_reachable vs C fn i st /\ in_decode_abort_prefix fn st /\
  run_context fuel C vs = Abort Revert_abort vf ==>
  vf.vs_returndata = []
Proof
  strip_tac >>
  `wf_function fn` by metis_tac[raw_reachable_members, EVERY_MEM] >>
  fs[in_decode_abort_prefix_def] >>
  `EVERY inst_wf (DROP st.vs_inst_idx bb.bb_instructions)` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     drule MEM_DROP_IMP >>
     fs[fn_inst_wf_def] >> metis_tac[lookup_block_MEM]) >>
  qspecl_then [`DROP st.vs_inst_idx bb.bb_instructions`, `st`, `i`]
    mp_tac decode_abort_suffix_visit >> simp[] >>
  disch_then (qx_choosel_then [`abort_i`, `abort_st`, `post`] strip_assume_tac) >>
  drule_all (Q.INST [`inst` |-> `abort_i`, `t` |-> `abort_st`] raw_reachable_trace) >>
  disch_then (qx_choosel_then [`later`, `path`, `depth`] strip_assume_tac) >>
  drule_all native_trace_context_primitive_abort >> strip_tac >>
  Cases_on `C.ctx_entry` >> fs[run_context_def] >>
  rename1 `C.ctx_entry = SOME entry_name` >>
  Cases_on `lookup_function entry_name C.ctx_functions` >> fs[] >>
  rename1 `lookup_function entry_name C.ctx_functions = SOME entry_fn` >>
  Cases_on `fn_entry_label entry_fn` >> fs[run_function_def] >>
  rename1 `fn_entry_label entry_fn = SOME lbl` >>
  `fuel <= MAX fuel later /\ later <= MAX fuel later` by simp[] >>
  `run_blocks (MAX fuel later) C entry_fn
      (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>) = Abort Revert_abort vf` by
    (irule (CONJUNCT2 (CONJUNCT2 fuel_mono)) >> simp[] >> qexists_tac `fuel` >> simp[]) >>
  `run_blocks (MAX fuel later) C entry_fn
      (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>) = Abort Revert_abort post` by
    (irule (CONJUNCT2 (CONJUNCT2 fuel_mono)) >> simp[] >> qexists_tac `later` >> simp[]) >>
  gvs[]
QED

Theorem decode_abort_read_nonstatic:
  raw_reachable vs C fn i st /\ ~vs.vs_call_ctx.cc_static /\
  st.vs_call_ctx = fetch.as_call_ctx /\ asm_sym_rel_own lo p env own fetch ss ==>
  ~st.vs_call_ctx.cc_static /\ ~fetch.as_call_ctx.cc_static /\
  ~ss.sym_base.as_call_ctx.cc_static
Proof
  strip_tac >> drule raw_reachable_call_ctx >> fs[asm_sym_rel_own_def]
QED

Theorem decode_abort_overlap_protected_trace:
  codegen_assembly rpolicy unit = SOME p /\
  asm_opt_finalizer rpolicy p = SOME q /\ asm_static_wf p /\
  start.as_pc = 0 /\ code_labels_agree p lo /\
  focus_s7_symbolic_context_own T unit p /\
  (!l. MEM (AsmDataHeader l) p ==> l IN FDOM env) /\
  (!g j l. MEM g unit.cu_context.ctx_functions /\ MEM j (fn_insts g) /\
     j.inst_opcode <> PHI /\ MEM (Label l) (compute_operands j) ==>
     IS_SOME (FLOOKUP lo l)) /\
  decode_entry_own_read_seed lo p env own rpolicy unit cpl start req ==>
  ?rq h. rq <<= req /\
    asm_own_protected_trace p env own rq h (sym_init start) /\
    asm_own_protected_trace q env own rq h (sym_init start)
Proof
  strip_tac >>
  drule_all decode_entry_own_protected_trace >>
  disch_then (qx_choosel_then [`rq`,`h`] strip_assume_tac) >>
  drule_all asm_opt_finalizer_own_protected_trace >>
  disch_then assume_tac >> qexistsl_tac [`rq`,`h`] >> simp[]
QED

Theorem decode_abort_overlap_empty_revert:
  !fuel rpolicy unit cplan prog prog' Inv vs vf es fn inst s.
    generate_context_plan unit.cu_context = SOME cplan /\
    codegen_assembly rpolicy unit = SOME prog /\
    asm_opt_finalizer rpolicy prog = SOME prog' /\
    unit_shape_ok unit /\
    codegen_context_obligations Inv unit.cu_context cplan /\
    codegen_reachability_package Inv unit.cu_context vs /\
    label_flow_ok unit.cu_context /\ code_end_offset_ok Inv unit.cu_context /\
    sym_unit_static_ok unit /\
    vs.vs_code = assemble prog ++ vs.vs_data_section /\
    codegen_asm_entry_rel cplan prog vs (entry_asm_state vs es) /\
    asm_frame_rel prog' vs.vs_data_section es
      (entry_asm_state vs es with
         as_code := assemble prog' ++ vs.vs_data_section) es /\
    raw_reachable vs unit.cu_context fn inst s /\ ~vs.vs_call_ctx.cc_static /\
    MEM fn unit.cu_context.ctx_functions /\
    MEM inst (fn_insts fn) /\
    inst.inst_opcode = MLOAD /\ in_decode_abort_prefix fn s /\
    ~source_memory_reads_disjoint cplan inst s /\
    run_context fuel unit.cu_context vs = Abort Revert_abort vf ==>
    vf.vs_returndata = [] /\
    ?r es'. run_call es = SOME (r, es') /\
            (frame_resource_starved es r es' \/
             (?lgs. frame_outcome es r es' (SOME Reverted) [] lgs) /\
             frame_inst_raises es Reverted Revert)
Proof
  rpt gen_tac >> strip_tac >>
  `codegen_ready unit.cu_context` by fs[codegen_context_obligations_def] >>
  conj_tac >-
    (`EVERY wf_function unit.cu_context.ctx_functions /\ fn_inst_wf fn` by
       (fs[codegen_ready_def, EVERY_MEM, codegen_ready_fn_def] >> metis_tac[]) >>
     drule_all decode_abort_context_empty_payload >> simp[]) >>
  drule_all decode_first_overlap_symbolic_entry >>
  disch_then (qx_choosel_then [`n`,`ast`,`ss`,`reached_fn`,`reached_i`,`reached`,
    `ra`,`rest`,`mem0`,`ret`,`srest`,`labs`] strip_assume_tac) >>
  `~reached.vs_call_ctx.cc_static` by metis_tac[raw_reachable_call_ctx] >>
  `asm_static_wf prog` by metis_tac[codegen_asm_static_wf] >>
  `asm_static_wf prog' /\ FILTER is_data_inst prog' = FILTER is_data_inst prog` by
    (drule asm_opt_finalizer_refines_own >> simp[asm_refines_own_def]) >>
  qabbrev_tac `start = entry_asm_state vs es with as_code := assemble prog' ++ vs.vs_data_section` >>
  qabbrev_tac `env = asm_data_env prog vs.vs_code` >>
  `start.as_pc = 0 /\ start.as_code = assemble prog' ++ vs.vs_data_section /\
    sym_init start = sym_init (entry_asm_state vs es)` by
    simp[Abbr `start`, entry_asm_state_def, sym_init_def] >>
  `env = asm_data_env prog' start.as_code` by
    (qunabbrev_tac `env` >> simp[] >> irule asm_data_env_agree >> simp[]) >>
  `!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env` by
    simp[Abbr `env`, asm_data_env_header_fdom] >>
  `focus_s7_symbolic_context_own F unit prog /\
    code_labels_agree prog (SND (compute_label_offsets prog))` by
    simp[focus_s7_symbolic_context_own_def, code_labels_agree_refl] >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `in_decode_abort_prefix reached_fn reached`
    (qx_choose_then `bb` strip_assume_tac o REWRITE_RULE [in_decode_abort_prefix_def]) >>
  `active_frame_symbolic_plan_own (SND (compute_label_offsets prog)) env vs.vs_code
    rpolicy unit cplan prog reached_fn reached ast ra rest mem0 ret srest labs ss /\
    sym_steps prog env n (sym_init (entry_asm_state vs es)) = SymOK ss` by
    simp[Abbr `env`] >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  drule_all (SIMP_RULE bool_ss [OR_CLAUSES]
    (Q.INST [`allow_own` |-> `F`, `target_code` |-> `start.as_code`]
      decode_active_protected_suffix)) >>
  disch_then (qspec_then `start` assume_tac) >>
  `sym_steps_own prog env start.as_code n (sym_init start) = SymOK ss` by
    (qpat_assum `sym_init start = _` (pure_once_rewrite_tac o single) >>
     irule (SIMP_RULE bool_ss [sym_steps_mode_def]
       (Q.INST [`allow_own` |-> `T`] sym_steps_mode_ok)) >>
     first_assum ACCEPT_TAC) >>
  drule_all asm_own_protected_trace_prepend >> strip_tac >>
  `asm_frame_rel prog' vs.vs_data_section es start es` by simp[Abbr `start`] >>
  drule_all asm_opt_protected_trace_empty_revert >> disch_then ACCEPT_TAC
QED
