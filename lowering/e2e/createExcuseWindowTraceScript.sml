Theory createExcuseWindowTrace
Ancestors
  requestCutGasCount createExitCorrectness fnFrameSymbolicPrefix frameJointTrace
  frameJointTransition createHaltWindowInduction createHaltRun createHaltDefs
  asmOwnReadTrace asmSymOwnStep asmSymSem asmSem asmDataEnv codegenSymRel
  codegenEntryRel codegenLabelDisciplined contextCodegenRel stackPlanGen
  venomState venomInst venomWf venomExecSemantics venomCallOracleDefs unitShapeDefs
  unitMemInv e2eRequestCutDefs staticAbortDefs decodeAbortDefs
  createHaltGasPath createHaltRunPin decodeAbortProps contextRawReachable
  frameRawProjection codegenRel dftCreateHaltGasPredicates ctxLookupAgree
  venomExecProofs o1PassContract
  finite_map list rich_list words arithmetic

Overload window_memory[local] =
  ``\cpl fn i u. decode_read_at fn i u \/ source_memory_reads_disjoint cpl i u``

Overload append_gas[local] =
  ``\pad (s:venom_state). s with vs_gas_readings := s.vs_gas_readings ++ pad``

Overload gas_count[local] =
  ``\bb j (s:venom_state).
      LENGTH (FILTER (\i. i.inst_opcode = GAS)
        (TAKE (j - s.vs_inst_idx) (DROP s.vs_inst_idx bb.bb_instructions)))``

Overload pinned_operands[local] =
  ``\j RQ SZ rq i (st:venom_state).
      st.vs_inst_idx = j ==>
        st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ /\
        ?value off.
          eval_operand (EL 0 i.inst_operands) st = SOME value /\
          eval_operand (EL 1 i.inst_operands) st = SOME off /\
          venom_create_request st value off SZ
            (if i.inst_opcode = CREATE then NONE
             else eval_operand (EL 3 i.inst_operands) st) = rq``

Overload window_pin_at[local] =
  ``\cpl j RQ SZ rq RD fn i st.
      window_memory cpl fn i st /\
      (st.vs_inst_idx = j ==>
        st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ /\
        st.vs_gas_readings = RD /\
        ?value off.
          eval_operand (EL 0 i.inst_operands) st = SOME value /\
          eval_operand (EL 1 i.inst_operands) st = SOME off /\
          venom_create_request st value off SZ
            (if i.inst_opcode = CREATE then NONE
             else eval_operand (EL 3 i.inst_operands) st) = rq)``

Triviality excuse_window_padded_walk_guards:
  !Q h0 hs0 om0 oms0 inst0 fn0 tn0 G0 PG0 stk0 qlast evs eom s0 qs q0 j0 prog'
      prog vs0 cpl unit pad.
    generate_context_plan unit.cu_context = SOME cpl /\
    codegen_context_obligations (\_0 _1 _2 _3. F) unit.cu_context cpl /\
    vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp /\
    (!l. FLOOKUP vs0.vs_labels l =
         OPTION_MAP n2w (FLOOKUP (lo_reloc prog prog') l)) /\
    (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
       i < j0 /\
       EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
       request_cut (LENGTH s0.vs_requests) s1 /\ ~in_static_abort_prefix fn1 s1 ==>
       code_end_offset_ok (\c fn' inst' u. fn' = fn1 /\ inst' = inst1 /\ u = s1)
         unit.cu_context) /\ max_live_eom unit.cu_context = SOME eom /\
    joint_trace vs0 unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
    (!i stk PG G tn fn inst s oms om hs h.
       i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
       lowered_mem_fact eom unit.cu_context fn inst s) /\
    ~lowered_mem_fact eom unit.cu_context fn0 inst0 s0 /\
    create_halt_exempt
      (\fn' i u. lowered_mem_fact eom unit.cu_context fn' i u /\ Q fn' i u)
      fn0 (append_gas pad s0) ==>
    ?j bb.
      lookup_block s0.vs_current_bb fn0.fn_blocks = SOME bb /\
      EVERY inst_wf bb.bb_instructions /\
      create_halt_run (window_memory cpl) fn0 bb j {} (append_gas pad s0) /\
      (!i stk PG G tn fn inst s oms om hs h.
         i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
         ~in_revert_forward fn s /\
         focus_s7_symbolic_guard_own (lo_reloc prog prog') cpl fn inst s)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `C = unit.cu_context` >>
  fs[create_halt_exempt_def] >>
  `EVERY wf_function C.ctx_functions` by
    fs[codegen_context_obligations_def, codegen_ready_def, codegen_ready_fn_def, EVERY_MEM] >>
  `raw_reachable vs0 C fn0 inst0 s0` by
    (drule_all joint_trace_reachable_at >> simp[] >>
     metis_tac[joint_config_raw]) >>
  `s0.vs_initial_fmp = n2w cpl.cp_initial_fmp` by
    metis_tac[raw_reachable_initial_fmp] >>
  `EVERY inst_wf bb.bb_instructions` by
    (`MEM fn0 C.ctx_functions /\ MEM bb fn0.fn_blocks` by
       metis_tac[raw_reachable_members, lookup_block_MEM] >>
     fs[codegen_context_obligations_def, codegen_ready_def, EVERY_MEM] >>
     qpat_assum `!fn. MEM fn C.ctx_functions ==> codegen_ready_fn fn`
       (qspec_then `fn0` (mp_tac o REWRITE_RULE [codegen_ready_fn_def, fn_inst_wf_def])) >>
     simp[] >> metis_tac[]) >>
  `create_halt_run (\fn i u. window_memory cpl fn i u /\ Q fn i u)
      fn0 bb j {} (append_gas pad s0)` by
    (BETA_TAC >>
     qspecl_then [`j`, `Q`, `bb`, `fn0`, `append_gas pad s0`,
       `eom`, `cpl`, `C`] mp_tac request_cut_window_codegen_walk >>
     simp[]) >>
  `create_halt_run (window_memory cpl) fn0 bb j {} (append_gas pad s0)` by
    (BETA_TAC >> irule create_halt_run_mono >> simp[] >>
     first_assum (irule_at Any) >> simp[]) >>
  `~lowered_mem_ok eom (w2n s0.vs_initial_fmp) C fn0 inst0 s0` by
    fs[lowered_mem_fact_def] >>
  drule_all request_cut_window_entry >> strip_tac >>
  `~MEM inst0.inst_opcode [RETURNDATACOPY; ASSIGN; REVERT]` by
    (mp_tac (BETA_RULE (Q.INST [`s` |-> `s0`, `inst` |-> `inst0`, `fn` |-> `fn0`,
       `M` |-> `window_memory cpl`, `ctx` |-> `C`,
       `gs` |-> `s0.vs_gas_readings ++ pad`, `outs` |-> `s0.vs_outcomes`]
       request_cut_window_start_opcode)) >>
     `s0 with <|vs_gas_readings := s0.vs_gas_readings ++ pad;
                vs_outcomes := s0.vs_outcomes|> = append_gas pad s0` by
       simp[venom_state_component_equality] >>
     asm_rewrite_tac[]) >>
  qexists_tac `j` >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (BETA_TAC >> first_assum ACCEPT_TAC) >>
  map_every qx_gen_tac [`i`, `stk1`, `PG1`, `G1`, `tn1`, `fn1`,
    `inst1`, `s1`, `oms1`, `om1`, `hs1`, `h1`] >> strip_tac >>
  qspecl_then [`C`, `cpl`, `vs0`, `lo_reloc prog prog'`, `eom`, `LENGTH s0.vs_requests`,
    `q0`, `evs`, `qs`, `qlast`, `j0`, `stk0`, `PG0`, `G0`, `tn0`, `fn0`, `inst0`,
    `s0`, `oms0`, `om0`, `hs0`, `h0`, `i`, `stk1`, `PG1`, `G1`, `tn1`, `fn1`, `inst1`,
    `s1`, `oms1`, `om1`, `hs1`, `h1`] mp_tac request_cut_guard_before_j0 >>
  simp[GSYM lowered_mem_fact_def] >>
  impl_tac >-
    (conj_tac >-
       (rpt strip_tac >> first_x_assum (drule_all_then ACCEPT_TAC)) >>
     first_assum ACCEPT_TAC) >>
  simp[]
QED

(* The exit trace names the real readings left at CREATE. Its padded
   companion walk pins the same operands and appends pad to those readings. *)
Triviality excuse_window_pin_unpad:
  EVERY inst_wf bb.bb_instructions /\
  gas_count bb j s <= LENGTH s.vs_gas_readings /\
  create_halt_run (window_pin_at cpl j RQ SZ rq (RD ++ pad))
    fn bb j {} (append_gas pad s) ==>
  create_halt_run (window_pin_at cpl j RQ SZ rq RD) fn bb j {} s
Proof
  simp_tac (srw_ss()) [] >> strip_tac >>
  qabbrev_tac `P = \fn i u. window_memory cpl fn i u /\
                            pinned_operands j RQ SZ rq i u` >>
  `create_halt_run P fn bb j {} (append_gas pad s)` by
    (BETA_TAC >> irule create_halt_run_mono >> simp[] >>
     first_assum (irule_at Any) >> simp[Abbr `P`] >> metis_tac[]) >>
  `create_halt_run P fn bb j {} s` by
    (irule create_halt_run_unpad >> simp[] >> qexists_tac `pad` >>
     simp[Abbr `P`, decode_read_at_gas_readings, source_memory_reads_disjoint_gas_readings,
          eval_operand_def, lookup_var_def, venom_create_request_def, read_memory_def]) >>
  `RD = DROP (gas_count bb j s) s.vs_gas_readings` by
    (mp_tac (BETA_RULE (Q.INST [`M` |-> `window_memory cpl`,
       `tv` |-> `{}:string set`, `RD` |-> `RD ++ pad`, `s` |-> `append_gas pad s`]
       window_pin_observations)) >>
     impl_tac >- simp[] >>
     fs[DROP_APPEND1]) >>
  drule_all (Q.INST [`M` |-> `P`, `s` |-> `s`]
    create_halt_run_pin) >>
  disch_then (qx_choosel_then [`RQ'`, `SZ'`, `rq'`, `RD'`] strip_assume_tac) >>
  `RD' = RD` by
    (mp_tac (BETA_RULE (Q.INST [`M` |-> `P`, `tv` |-> `{}:string set`,
       `RQ` |-> `RQ'`, `SZ` |-> `SZ'`, `rq` |-> `rq'`, `RD` |-> `RD'`]
       window_pin_observations)) >> simp[]) >>
  irule create_halt_run_mono >> simp[] >>
  qpat_assum `create_halt_run (\fn i u. P fn i u /\ _) _ _ _ _ s`
    (irule_at Any) >>
  fs[Abbr `P`] >> metis_tac[]
QED

Theorem excuse_window_read_trace:
  !env es0 rpolicy Q h0 hs0 om0 oms0 inst0 fn0 tn0 G0 PG0 stk0 qlast evs eom s0
      qs q0 j0 prog' prog vs0 cpl unit pad.
    generate_context_plan unit.cu_context = SOME cpl /\
    codegen_context_obligations (\_0 _1 _2 _3. F) unit.cu_context cpl /\
    vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp /\
    (!l. FLOOKUP vs0.vs_labels l =
         OPTION_MAP n2w (FLOOKUP (lo_reloc prog prog') l)) /\
    (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
       i < j0 /\
       EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
       request_cut (LENGTH s0.vs_requests) s1 /\ ~in_static_abort_prefix fn1 s1 ==>
       code_end_offset_ok (\c fn' inst' u. fn' = fn1 /\ inst' = inst1 /\ u = s1)
         unit.cu_context) /\ max_live_eom unit.cu_context = SOME eom /\
    joint_trace vs0 unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
    (!i stk PG G tn fn inst s oms om hs h.
       i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
       lowered_mem_fact eom unit.cu_context fn inst s) /\
    ~lowered_mem_fact eom unit.cu_context fn0 inst0 s0 /\
    create_halt_exempt
      (\fn' i u. lowered_mem_fact eom unit.cu_context fn' i u /\ Q fn' i u)
      fn0 (s0 with vs_gas_readings := s0.vs_gas_readings ++ pad) /\
    codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit /\
    code_labels_agree prog (lo_reloc prog prog') /\
    codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0 (entry_asm_state vs0 es0) /\
    (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
    asm_data_env_lo_ok (lo_reloc prog prog') prog env vs0.vs_code /\
    focus_s7_symbolic_context_own T unit prog ==>
    ?j bb.
      EVERY inst_wf bb.bb_instructions /\
      (LENGTH (FILTER (\i. i.inst_opcode = GAS)
         (TAKE (j - s0.vs_inst_idx) (DROP s0.vs_inst_idx bb.bb_instructions)))
       <= LENGTH s0.vs_gas_readings ==>
       ?ht RQ SZ rq RD.
         asm_own_read_trace (\p r.
           ((?out. r = SymRevert out /\ out.sym_base.as_requests <<= RQ) \/
            (?out. r = SymFault out /\ out.sym_base.as_requests <<= RQ) \/
            (?c c' v off stk. r = SymOK c /\ c.sym_base.as_pc < LENGTH p /\
              MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
              c.sym_stack = Val v::Val off::Val SZ::stk /\
              LENGTH c.sym_base.as_requests = LENGTH RQ /\
              c.sym_base.as_gas_readings = RD /\
              sym_steps_own p env vs0.vs_code 1 c = SymOK c' /\
              c'.sym_base.as_requests = RQ ++ [rq])) \/
           (?a. r = SymOK a /\ a.sym_base.as_pc < LENGTH p /\
              EL a.sym_base.as_pc p = AsmOp "GAS" /\ a.sym_base.as_gas_readings = []))
           (\a. T) prog env vs0.vs_code ht (sym_init (entry_asm_state vs0 es0)) /\
         create_halt_run
           (\fn i st.
              (\fn i v. decode_read_at fn i v \/ source_memory_reads_disjoint cpl i v) fn i st /\
              (st.vs_inst_idx = j ==>
                 st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ /\
                 st.vs_gas_readings = RD /\
                 ?value off.
                   eval_operand (EL 0 i.inst_operands) st = SOME value /\
                   eval_operand (EL 1 i.inst_operands) st = SOME off /\
                   venom_create_request st value off SZ
                     (if i.inst_opcode = CREATE then NONE
                      else eval_operand (EL 3 i.inst_operands) st) = rq)) fn0 bb j {} s0) /\
      (~(LENGTH (FILTER (\i. i.inst_opcode = GAS)
           (TAKE (j - s0.vs_inst_idx) (DROP s0.vs_inst_idx bb.bb_instructions)))
         <= LENGTH s0.vs_gas_readings) ==>
       ?ht RQ. !SZ rq RD.
         asm_own_read_trace (\p r.
           ((?out. r = SymRevert out /\ out.sym_base.as_requests <<= RQ) \/
            (?out. r = SymFault out /\ out.sym_base.as_requests <<= RQ) \/
            (?c c' v off stk. r = SymOK c /\ c.sym_base.as_pc < LENGTH p /\
              MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
              c.sym_stack = Val v::Val off::Val SZ::stk /\
              LENGTH c.sym_base.as_requests = LENGTH RQ /\
              c.sym_base.as_gas_readings = RD /\
              sym_steps_own p env vs0.vs_code 1 c = SymOK c' /\
              c'.sym_base.as_requests = RQ ++ [rq])) \/
           (?a. r = SymOK a /\ a.sym_base.as_pc < LENGTH p /\
              EL a.sym_base.as_pc p = AsmOp "GAS" /\ a.sym_base.as_gas_readings = []))
           (\a. T) prog env vs0.vs_code ht (sym_init (entry_asm_state vs0 es0)))
Proof
  rpt gen_tac >> strip_tac >> BETA_TAC >>
  qspecl_then [`Q`, `h0`, `hs0`, `om0`, `oms0`, `inst0`, `fn0`, `tn0`,
    `G0`, `PG0`, `stk0`, `qlast`, `evs`, `eom`, `s0`, `qs`, `q0`, `j0`,
    `prog'`, `prog`, `vs0`, `cpl`, `unit`, `pad`] mp_tac
    (BETA_RULE excuse_window_padded_walk_guards) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`j`, `bb`] strip_assume_tac) >>
  qspecl_then [`T`, `lo_reloc prog prog'`, `vs0.vs_code`, `j0`] mp_tac
    normal_frame_symbolic_trace_prefix_own >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, REFL_TAC]) >>
  disch_then (qx_choosel_then [`prefix_len`, `ast`, `ss`] strip_assume_tac) >>
  `joint_config_reachable vs0 unit.cu_context
     (JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0)` by
    (qpat_assum `EL j0 _ = _` (SUBST1_TAC o SYM) >>
     irule joint_trace_reachable_at >> metis_tac[]) >>
  qpat_assum `EL j0 _ = _` (fn th => fs[th, sym_steps_mode_def]) >>
  qspecl_then [`rpolicy`, `unit`, `cpl`, `prog`, `lo_reloc prog prog'`, `env`,
    `vs0`, `es0`, `stk0`, `PG0`, `G0`, `tn0`, `fn0`, `inst0`, `s0`,
    `oms0`, `om0`, `hs0`, `h0`, `ast`, `ss`, `bb`, `j`,
    `LENGTH s0.vs_outcomes`, `pad`] mp_tac create_window_general >>
  `s0 with <|vs_outcomes := s0.vs_outcomes;
             vs_gas_readings := s0.vs_gas_readings ++ pad|> = append_gas pad s0` by
    simp[venom_state_component_equality] >>
  simp[venom_state_fupdcanon] >>
  disch_then (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 assume_tac assume_tac) (K ALL_TAC)) >>
  qexistsl_tac [`j`, `bb`] >> simp[] >> conj_tac
  >- (strip_tac >>
      qpat_x_assum `_ ==> ?ht RQ SZ rq RD. _` mp_tac >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qx_choosel_then [`ht`, `RQ`, `SZ`, `rq`, `RD`] strip_assume_tac) >>
      qexistsl_tac [`ht`, `RQ`, `SZ`, `rq`, `RD`] >> conj_tac
      >- (irule asm_own_read_trace_prepend >>
          qexistsl_tac [`prefix_len`, `ss`] >> simp[]) >>
      mp_tac (Q.INST [`fn` |-> `fn0`, `s` |-> `s0`]
        (BETA_RULE excuse_window_pin_unpad)) >>
      simp[]) >>
  strip_tac >>
  qpat_x_assum `_ ==> ?ht RQ. _` mp_tac >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`ht`, `RQ`] strip_assume_tac) >>
  qexistsl_tac [`ht`, `RQ`] >> rpt gen_tac >>
  irule asm_own_read_trace_prepend >>
  qexistsl_tac [`prefix_len`, `ss`] >> simp[]
QED
