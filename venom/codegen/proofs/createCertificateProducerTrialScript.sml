Theory createCertificateProducerTrial
Ancestors
  createCertificateTrial fnPlanPrefix fnFrameRequestPrefix asmFrameRel jointRequestCut
  contextCodegenRel stackPlanGen stackPlanTypes planExec livenessDefs dfgDefs
  cfgDefs venomInst venomState extCallOracle callTrace asmSem asmOpSim
  spillSim codegenRel
  createMovedReadTrial contextPlanLayoutProps o1PassContract decodeAbortDefs
  memoryReadRel venomCallOracleDefs
  words finite_map list sorting rich_list relation arithmetic

Definition trial_pre_dft_fn_def:
  trial_pre_dft_fn = mk_raw_function "entry" [trial_three_creates]
End

Triviality trial_rtc_frame_prefix:
  !a b. RTC (\x y. LENGTH x.contexts >= d /\ step x = (INL (),y)) a b ==>
    ?n. FUNPOW (step o SND) n (INL (),a) = (INL (),b) /\
        !j. j < n ==>
          ISL (FST (FUNPOW (step o SND) j (INL (),a))) /\
          d <= LENGTH (SND (FUNPOW (step o SND) j (INL (),a))).contexts
Proof
  ho_match_mp_tac RTC_INDUCT_RIGHT1 >> conj_tac
  >- (gen_tac >> qexists_tac `0` >> simp[]) >>
  rpt strip_tac >> qexists_tac `SUC n` >> fs[FUNPOW_SUC] >>
  rpt strip_tac >>
  Cases_on `j = n` >> fs[] >>
  first_x_assum irule >> decide_tac
QED

Theorem trial_frame_cut_outcome_suffix:
  asm_frame_rel prog data es a cut ==>
  a.as_outcomes = DROP (LENGTH a.as_requests) (MAP SND (call_trace es))
Proof
  strip_tac >> fs[asm_frame_rel_def] >>
  drule (Q.INST [`d` |-> `LENGTH es.contexts`] trial_rtc_frame_prefix) >>
  strip_tac >>
  `?pre. call_trace es = pre ++ call_trace cut` by
    (irule call_trace_frame_suffix >> conj_tac >- fs[] >>
     qexists_tac `n` >> simp[] >>
     rpt strip_tac >> Cases_on `j = n` >> fs[] >>
     `j < n` by decide_tac >>
     qpat_x_assum `!j. j < n ==> _` (qspec_then `j` mp_tac) >> simp[]) >>
  `LENGTH pre = LENGTH a.as_requests` by
    (qpat_x_assum `a.as_requests ++ _ = _` (mp_tac o AP_TERM
       (Term `LENGTH : call_request list -> num`)) >>
     simp[call_requests_def]) >>
  pop_assum (SUBST1_TAC o SYM) >> simp[MAP_APPEND, DROP_APPEND2]
QED

Theorem trial_three_create_outcome_suffix:
  raw_reachable vs C trial_pre_dft_fn inst s /\
  asm_frame_rel prog data es a cut /\
  vs.vs_requests = a.as_requests /\ vs.vs_outcomes = a.as_outcomes /\
  k = LENGTH s.vs_requests ==>
  s.vs_outcomes = DROP k (MAP SND (call_trace es))
Proof
  strip_tac >>
  drule (SIMP_RULE std_ss [record_request_def] raw_reachable_recorded_oracle_drop) >>
  drule trial_frame_cut_outcome_suffix >> strip_tac >> strip_tac >>
  `LENGTH a.as_requests <= LENGTH s.vs_requests` by metis_tac[] >>
  `LENGTH s.vs_requests - LENGTH a.as_requests + LENGTH a.as_requests =
   LENGTH s.vs_requests` by decide_tac >>
  simp[DROP_DROP_T]
QED

Definition trial_scheduled_fn_def:
  trial_scheduled_fn =
    mk_raw_function "entry" [trial_dft_block [] trial_three_creates]
End

Triviality eval_operand_membership:
  !(x:operand) P. x IN P <=> P x
Proof
  simp[pred_setTheory.SPECIFICATION]
QED

Triviality eval_fupdate_nonempty:
  !(f:'a |-> 'b) kv. (f |+ kv = FEMPTY) <=> F
Proof
  Cases_on `kv` >> simp[NOT_EQ_FEMPTY_FUPDATE]
QED

val () = computeLib.add_funs
  [eval_operand_membership, eval_fupdate_nonempty,
   DRESTRICT_FEMPTY, DRESTRICT_FUPDATE, PARTITION_DEF, PART_DEF, QSORT_DEF];

Definition trial_spilled_cut_def:
  trial_spilled_cut = (init_plan_state 1024) with <|
    ps_spilled := FEMPTY |+ (Var "q", 1024);
    ps_alloc := <| sa_free_slots := []; sa_next_offset := 1056;
                   sa_spill_base := 1024 |>
  |>
End

Definition trial_spilled_cut_plan_def:
  trial_spilled_cut_plan n = generate_block_insts_prefix
    (liveness_analyze_fuel 30 trial_scheduled_fn)
    (dfg_build_function trial_scheduled_fn) (cfg_analyze trial_scheduled_fn)
    trial_scheduled_fn "entry" T 0 20 2 n
    (DROP 2 (HD trial_scheduled_fn.fn_blocks).bb_instructions)
    trial_spilled_cut
End

Theorem trial_generated_first_create_ops:
  OPTION_MAP FST (trial_spilled_cut_plan 7) =
    SOME [SORestore 1024; SOEmit "MLOAD";
           SOPush (Lit 64w); SOEmit "CALLDATALOAD";
           SOPush (Lit 96w); SOEmit "CALLDATALOAD";
           SOPush (Lit 0w); SOEmit "CREATE"]
Proof
  CONV_TAC EVAL >> simp[]
QED

Theorem trial_generated_second_create_ops:
  OPTION_MAP FST (trial_spilled_cut_plan 16) =
    SOME [SORestore 1024; SOEmit "MLOAD";
           SOPush (Lit 64w); SOEmit "CALLDATALOAD";
           SOPush (Lit 96w); SOEmit "CALLDATALOAD";
           SOPush (Lit 0w); SOEmit "CREATE";
           SOEmit "RETURNDATASIZE"; SOSwap 1; SOPush (Lit 1w);
           SODup 3; SOEmit "XOR"; SODup 4; SOEmit "MUL";
           SOEmit "ISZERO"; SOPushLabel "revert"; SOEmit "JUMPI";
           SOPush (Lit 0w); SOEmit "SSTORE";
           SOPush (Lit 1w); SOSwap 1; SOSwap 2; SOEmit "XOR";
           SOPush (Lit 0w); SOPush (Lit 0w); SOSwap 2; SOEmit "CREATE"]
Proof
  CONV_TAC EVAL >> simp[]
QED

Definition trial_generated_cut_asm_def:
  trial_generated_cut_asm =
    execute_plan 0 (THE (OPTION_MAP FST (trial_spilled_cut_plan 16)) ++
      revert_postamble)
End

val trial_cut_code =
  REWRITE_CONV [trial_generated_cut_asm_def, trial_generated_second_create_ops,
                optionTheory.THE_DEF] ``trial_generated_cut_asm``
  |> CONV_RULE (RAND_CONV EVAL);

Triviality trial_push_spill_word:
  word_of_bytes F (0w:bytes32) [1024w; 4w] = 1024w
Proof
  simp[byteTheory.word_of_bytes_def, byteTheory.set_byte_def,
       byteTheory.byte_index_def, byteTheory.word_slice_alt_def] >>
  blastLib.BBLAST_TAC
QED

val trial_cut_ops =
  [asm_step_asmop, asm_step_op_def, asm_step_arith_def, asm_step_compare_def,
   asm_step_bitwise_def, asm_step_memory_def, asm_step_extcall_def,
   asm_step_copy_def, asm_step_control_def, asm_step_context_def,
   asm_step_def, asm_next_def, asm_push_val_def, asm_state_unop_def,
   asm_mload_def, asm_exec_create_def, asm_consume_create_outcome_def,
   LET_THM, GREATER_DEF, wordsLib.SIZES_CONV ``dimindex (:256)``,
   trial_push_spill_word,
   EVAL ``word_of_bytes F (0w:bytes32) [64w]``,
   EVAL ``word_of_bytes F (0w:bytes32) [96w]``,
   EVAL ``word_of_bytes F (0w:bytes32) []``];

fun trial_step rules n =
  PURE_REWRITE_TAC [numLib.num_CONV (numSyntax.term_of_int n)] >>
  ASM_SIMP_TAC (srw_ss())
    ([Once asm_steps_def, trial_cut_code] @ trial_cut_ops @ rules);

val trial_cut_step = trial_step [];

Theorem trial_generated_empty_create_fault:
  a.as_pc = 0 /\ a.as_outcomes = [] ==>
  ?u. asm_steps lo pc trial_generated_cut_asm 9 a = AsmFault u /\
      u.as_requests = a.as_requests
Proof
  strip_tac >>
  trial_cut_step 9 >> trial_cut_step 8 >> trial_cut_step 7 >>
  trial_cut_step 6 >> trial_cut_step 5 >> trial_cut_step 4 >>
  trial_cut_step 3 >> trial_cut_step 2 >> trial_cut_step 1 >>
  rpt (CASE_TAC >> gs[])
QED

Theorem trial_generated_empty_certificate:
  asm_frame_rel trial_generated_cut_asm data es a cut /\
  a.as_pc = 0 /\ a.as_outcomes = [] ==>
  ?u. asm_steps lo pc trial_generated_cut_asm 9 a = AsmFault u /\
      u.as_requests = call_requests es /\
      LENGTH (call_requests es) <= LENGTH a.as_requests
Proof
  strip_tac >> drule_all trial_generated_empty_create_fault >> strip_tac >>
  fs[asm_frame_rel_def, call_requests_def] >>
  `call_trace cut = []` by metis_tac[MAP_EQ_NIL] >>
  `a.as_requests = MAP FST (call_trace es)` by
    (qpat_x_assum `a.as_requests ++ _ = _` mp_tac >> simp[]) >>
  `LENGTH a.as_requests = LENGTH (call_trace es)` by
    (pop_assum (mp_tac o AP_TERM (Term `LENGTH : call_request list -> num`)) >>
     simp[]) >>
  qpat_x_assum `!pc lo. ?u. _` (qspecl_then [`pc`, `lo`] mp_tac) >>
  simp[]
QED

Triviality trial_spill_expand:
  asm_expand_memory 1056 (mem_write32 1024 1024w []) =
  mem_write32 1024 1024w []
Proof
  EVAL_TAC
QED

Theorem trial_generated_spill_alias:
  ?u. asm_steps lo pc trial_generated_cut_asm 3
        (a with <|as_pc := 0; as_memory := mem_write32 1024 1024w []|>) =
        AsmOK u /\ u.as_stack = 1024w::a.as_stack
Proof
  assume_tac trial_spill_expand >>
  assume_tac (Q.SPECL [`1024`, `1024w`, `[]`] mem_write32_read_same) >>
  trial_cut_step 3 >> trial_cut_step 2 >> trial_cut_step 1 >>
  simp[]
QED

Theorem trial_spill_alias_source_word:
  cpl.cp_regions = [r] /\ r.sr_spill_base = 1024 /\ r.sr_spill_end = 1056 ==>
  context_memory_rel cpl (mem_write32 1024 2w []) (mem_write32 1024 1024w []) /\
  mload 1024 (s with vs_memory := mem_write32 1024 2w []) = 2w
Proof
  strip_tac >> conj_tac
  >- fs[context_memory_rel_def, context_spill_byte_def,
        read_byte_mem_write32_outside] >>
  EVAL_TAC
QED

Theorem trial_alias_has_valid_spill:
  cpl.cp_regions = [r] /\ r.sr_spill_base = 1024 /\ r.sr_spill_end = 1056 /\
  lookup_var "q" s = SOME 1024w ==>
  plan_spill_rel lo s trial_spilled_cut.ps_spilled (mem_write32 1024 1024w []) /\
  ~source_memory_reads_disjoint cpl (EL 9 trial_three_creates.bb_instructions) s
Proof
  strip_tac >> conj_tac
  >- fs[trial_spilled_cut_def, init_plan_state_def, plan_spill_rel_def,
        FLOOKUP_UPDATE, operand_val_def, lookup_var_def, mem_write32_read_same] >>
  simp[EVAL ``EL 9 trial_three_creates.bb_instructions``,
       source_memory_reads_disjoint_def, source_memory_read_ranges_def,
       eval_operand_def]
QED

Theorem trial_scheduled_context_has_no_plan:
  C.ctx_functions = [trial_scheduled_fn] ==> generate_context_plan C = NONE
Proof
  strip_tac >>
  `max_live_eom C = NONE` by
    (Cases_on `global_reserved_end C.ctx_global_reserved 0` >>
     simp[max_live_eom_def, collect_fn_eoms_def,
          trial_scheduled_fn_def, mk_raw_function_def]) >>
  Cases_on `generate_context_plan C` >> simp[] >>
  drule generate_context_plan_spill_gap >> simp[]
QED

Theorem trial_generated_hoisted_mload:
  inst = EL 9 trial_three_creates.bb_instructions /\
  lowered_mem_fact eom C trial_pre_dft_fn inst pre_read /\
  ~in_revert_forward trial_pre_dft_fn pre_read /\
  ~decode_read_at trial_pre_dft_fn inst pre_read /\
  (!r. MEM r cpl.cp_regions /\ r.sr_spill_base < r.sr_spill_end ==>
       eom <= r.sr_spill_base /\ r.sr_spill_end <= w2n pre_read.vs_initial_fmp) /\
  eval_operand (Var "q") t = SOME q /\
  eval_operand (Var "q") pre_read = SOME q /\
  t.vs_memory = pre_read.vs_memory /\
  context_memory_rel cpl t.vs_memory a.as_memory /\
  a.as_pc = 2 /\ a.as_stack = q::rest ==>
  ?u. asm_steps lo pc trial_generated_cut_asm 1 a = AsmOK u /\
      u.as_stack = mload (w2n q) pre_read::rest
Proof
  strip_tac >>
  `(!op. MEM op inst.inst_operands ==> eval_operand op t = eval_operand op pre_read) /\
   MEM (w2n q,32) (source_memory_read_ranges inst t)` by
    simp[EVAL ``EL 9 trial_three_creates.bb_instructions``,
         source_memory_read_ranges_def] >>
  drule_all_then strip_assume_tac moved_read_bytes_in_spill_layout >>
  `TAKE 32 (DROP (w2n q) pre_read.vs_memory ++ REPLICATE 32 0w) =
   TAKE 32 (DROP (w2n q) (asm_expand_memory (w2n q + 32) a.as_memory))` by
    (irule returndata_agree >> rpt strip_tac >> sym_tac >>
     first_x_assum irule >> qexists_tac `32` >> fs[]) >>
  trial_cut_step 1 >> simp[mload_def]
QED

val trial_push_one_word =
  (SIMP_CONV (srw_ss())
    [byteTheory.word_of_bytes_def, byteTheory.set_byte_def,
     byteTheory.byte_index_def, byteTheory.word_slice_alt_zero] THENC EVAL)
    ``word_of_bytes F (0w:bytes32) [1w]``;

val trial_second_create_step = trial_step
  [asm_swap_def, swap_table_def, dup_table_def, log_table_def, asm_binop_def,
   LUPDATE_compute, trial_push_one_word,
   DECIDE ``!n. 1 < SUC (SUC n) /\ 2 < SUC (SUC (SUC n))``];

val trial_create_dispatch =
  SIMP_CONV (srw_ss())
    [asm_step_op_def, asm_step_arith_def, asm_step_compare_def,
     asm_step_bitwise_def, asm_step_memory_def, asm_step_control_def,
     asm_step_extcall_def] ``asm_step_op pc "CREATE" st``;

Theorem trial_generated_second_create_request:
  a.as_pc = 21 /\ a.as_stack = x::value::rest /\
  ~a.as_call_ctx.cc_static /\ a.as_outcomes = oc::ocs /\
  a.as_accounts = pre_create.vs_accounts /\
  a.as_transient = pre_create.vs_transient ==>
  ?u. asm_steps lo pc trial_generated_cut_asm 8 a = AsmOK u /\
      u.as_requests = a.as_requests ++
        [venom_create_request pre_create (word_xor value 1w) 0w 0w NONE] /\
      u.as_outcomes = ocs
Proof
  strip_tac >>
  trial_second_create_step 8 >> trial_second_create_step 7 >>
  trial_second_create_step 6 >> trial_second_create_step 5 >>
  trial_second_create_step 4 >> trial_second_create_step 3 >>
  trial_second_create_step 2 >>
  simp[asm_step_one, trial_cut_code, asm_step_asmop, trial_create_dispatch] >>
  simp[asm_exec_create_def] >> simp[asm_consume_create_outcome_def] >>
  simp[asm_create_request_def, venom_create_request_def, read_memory_def,
       asm_call_memory_def, take_outcome_def, computed_precompile_def,
       record_request_def] >>
  pairarg_tac >> simp[asm_next_def]
QED
