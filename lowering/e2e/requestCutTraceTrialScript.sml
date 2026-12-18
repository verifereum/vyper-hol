Theory requestCutTraceTrial
Ancestors
  createExcuseGasBound createHaltDefs createHaltRun createHaltRunPin
  frameJointTrace frameRawProjection contextRawReachable ctxLookupAgree
  contextPlanLayoutProps contextCodegenRel codegenLabelDisciplined
  memSafeRun unitMemInv venomRunBounded o1PassContract fnFrameSymbolicPrefix
  decodeAbortDefs stackPlanGen venomWf venomExecProofs list words

(* Trial: excuse_run_bound_finalized's walk hypotheses from text 2's
   revised third case at the bound's context and entry state, the
   pointwise top-side step taken as an antecedent, and the bound's own
   antecedents (the codegen obligations and the entry relation).  X is any
   proposition: the step drops it, so the proof does not look into it. *)

Theorem request_cut_trace_trial:
  generate_context_plan unit.cu_context = SOME cpl /\
  codegen_context_obligations (\_0 _1 _2 _3. F) unit.cu_context cpl /\
  codegen_asm_entry_rel_reloc lo cpl prog vs0 (entry_asm_state vs0 es0) /\
  max_live_eom unit.cu_context = SOME eom /\
  joint_trace vs0 unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
  EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
  (!i stk PG G tn fn inst s oms om hs h.
     i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
     lowered_mem_fact eom unit.cu_context fn inst s /\ inst_create_size_ok inst s) /\
  ~lowered_mem_fact eom unit.cu_context fn0 inst0 s0 /\
  create_halt_exempt (\fn' i u. lowered_mem_fact eom unit.cu_context fn' i u /\
                                (X \/ inst_create_size_ok i u)) fn0 s0 /\
  (MEM fn0 unit.cu_context.ctx_functions /\
   create_halt_exempt (\fn' i u. lowered_mem_fact eom unit.cu_context fn' i u /\
                                 (X \/ inst_create_size_ok i u)) fn0 s0 ==>
   create_halt_exempt (\fn' i u. lowered_mem_fact eom unit.cu_context fn' i u /\
                                 inst_create_size_ok i u) fn0 s0) ==>
  ?bb j.
    lookup_block s0.vs_current_bb fn0.fn_blocks = SOME bb /\
    create_halt_run (\fn i v. decode_read_at fn i v \/ source_memory_reads_disjoint cpl i v)
      fn0 bb j {} s0 /\
    ?RQ SZ rq RD.
      create_halt_run
        (\fn inst s.
           (decode_read_at fn inst s \/ source_memory_reads_disjoint cpl inst s) /\
           (s.vs_inst_idx = j ==>
            s.vs_requests = RQ /\
            eval_operand (EL 2 inst.inst_operands) s = SOME SZ /\
            s.vs_gas_readings = RD ++ [] /\
            ?value off.
              eval_operand (EL 0 inst.inst_operands) s = SOME value /\
              eval_operand (EL 1 inst.inst_operands) s = SOME off /\
              venom_create_request s value off SZ
                (if inst.inst_opcode = CREATE then NONE
                 else eval_operand (EL 3 inst.inst_operands) s) = rq)) fn0 bb j
        {} (s0 with <|vs_gas_readings := s0.vs_gas_readings ++ [];
                   vs_outcomes := TAKE (LENGTH s0.vs_outcomes) s0.vs_outcomes|>) /\
      w2n SZ <= 2 * max_code_size
Proof
  strip_tac >>
  `EVERY wf_function unit.cu_context.ctx_functions /\
   EVERY fn_inst_wf unit.cu_context.ctx_functions` by
    fs[codegen_context_obligations_def, codegen_ready_def, codegen_ready_fn_def, EVERY_MEM] >>
  `joint_config_reachable vs0 unit.cu_context
     (JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0)` by
    metis_tac[joint_trace_reachable_at] >>
  drule_all_then assume_tac joint_config_raw >>
  drule_then strip_assume_tac raw_reachable_members >>
  `create_halt_exempt (\fn' i u. lowered_mem_fact eom unit.cu_context fn' i u /\
                                 inst_create_size_ok i u) fn0 s0` by res_tac >>
  qpat_x_assum `MEM fn0 _ /\ _ ==> _` kall_tac >>
  qpat_x_assum `create_halt_exempt (\fn' i u. _ /\ (_ \/ _)) fn0 s0` kall_tac >>
  drule_then assume_tac raw_reachable_initial_fmp >>
  drule_then strip_assume_tac generate_context_plan_spill_gap >>
  fs[codegen_asm_entry_rel_reloc_def, create_halt_exempt_def] >>
  `w2n vs0.vs_initial_fmp = cpl.cp_initial_fmp` by
    (qpat_x_assum `n2w _ = vs0.vs_initial_fmp` (SUBST1_TAC o SYM) >>
     simp[w2n_n2w]) >>
  rename1 `create_halt_run _ fn0 bb idx {} s0` >>
  qexists_tac `idx` >>
  `EVERY inst_wf bb.bb_instructions` by
    (drule_then assume_tac lookup_block_MEM >> fs[EVERY_MEM, fn_inst_wf_def] >> metis_tac[]) >>
  `create_halt_run (\fn i u. (decode_read_at fn i u \/
                              source_memory_reads_disjoint cpl i u) /\
                             inst_create_size_ok i u) fn0 bb idx {} s0` by
    (irule create_halt_run_mono >> simp[] >>
     qexistsl_tac [`\fn' i u. lowered_mem_fact eom unit.cu_context fn' i u /\
                              inst_create_size_ok i u`, `{}`] >>
     simp[] >> rpt strip_tac >>
     Cases_on `decode_read_at fn0 i u` >> simp[] >>
     `~in_revert_forward fn0 u` by
       (simp[in_revert_forward_def] >> strip_tac >>
        drule_all revert_forward_at_opcode >> fs[]) >>
     irule lowered_reads_disjoint >>
     qexistsl_tac [`unit.cu_context`, `eom`, `w2n u.vs_initial_fmp`, `fn0`] >>
     gvs[lowered_mem_fact_def] >> metis_tac[]) >>
  qpat_x_assum `create_halt_run (\fn' i u. lowered_mem_fact eom unit.cu_context fn' i u /\
                                            inst_create_size_ok i u) fn0 bb idx {} s0` kall_tac >>
  conj_tac >-
    (irule create_halt_run_mono >> simp[] >>
     first_assum (irule_at Any) >> simp[]) >>
  drule_all (BETA_RULE (Q.INST
    [`M` |-> `\fn i u. decode_read_at fn i u \/ source_memory_reads_disjoint cpl i u`]
    (SPEC_ALL create_halt_run_pin_size))) >> strip_tac >>
  qexistsl_tac [`RQ`, `SZ`, `rq`, `RD`] >>
  `s0 with <|vs_gas_readings := s0.vs_gas_readings;
             vs_outcomes := s0.vs_outcomes|> = s0` by
    simp[venomStateTheory.venom_state_component_equality] >>
  gvs[]
QED
