Theory createExcuseGasBound
Ancestors
  createHaltWindowInduction createHaltDefs decodeAbortDefs contextCodegenRel
  asmOwnProtectedWithin asmSymWithin fnFrameSymbolicPrefix
  frameJointTrace asmSem asmSymSem venomState list words

Theorem window_gas_from_general_pinned:
  !rpolicy unit cpl prog lo env vs0 es0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0
      hs0 h0 ast0 ss0 bb j.
    generate_context_plan unit.cu_context = SOME cpl /\
    codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit /\
    codegen_context_obligations (\_0 _1 _2 _3. F) unit.cu_context cpl /\
    codegen_asm_entry_rel_reloc lo cpl prog vs0 (entry_asm_state vs0 es0) /\
    code_labels_agree prog lo /\
    (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
    asm_data_env_lo_ok lo prog env vs0.vs_code /\
    focus_s7_symbolic_context_own T unit prog /\
    joint_config_reachable vs0 unit.cu_context
      (JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0) /\
    normal_frame_symbolic_plan_own T lo env vs0.vs_code rpolicy unit cpl prog
      vs0 es0 (JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0) ast0
      ss0 /\ lookup_block s0.vs_current_bb fn0.fn_blocks = SOME bb /\
    create_halt_run (\fn i v. (decode_read_at fn i v \/ source_memory_reads_disjoint cpl i v)) fn0 bb j {} s0 /\
    (?RQ SZ rq RD.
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
                  else eval_operand (EL 3 inst.inst_operands) s) = rq)) fn0 bb j {}
         (s0 with <|vs_gas_readings := s0.vs_gas_readings ++ [];
                      vs_outcomes := TAKE (LENGTH s0.vs_outcomes) s0.vs_outcomes|>) /\
       w2n SZ <= 2 * max_code_size) ==>
    sym_protected_within (sym_gas_ok (2 * dimword (:256))) prog env vs0.vs_code
      (SUC (j - s0.vs_inst_idx))
      (SUC
         (SUC (LENGTH (FLAT (MAP fn_insts unit.cu_context.ctx_functions))) *
          (LENGTH prog + 8))) ss0
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [
    `rpolicy`, `unit`, `cpl`, `prog`, `lo`, `env`, `vs0`, `es0`,
    `stk0`, `PG0`, `G0`, `tn0`, `fn0`, `inst0`, `s0`, `oms0`, `om0`, `hs0`, `h0`,
    `ast0`, `ss0`, `bb`, `j`, `LENGTH s0.vs_outcomes`, `[]`] mp_tac
    create_window_general >>
  simp[venom_state_fupdcanon] >>
  disch_then (irule o CONJUNCT2) >>
  qexistsl_tac [`RQ`, `SZ`, `rq`, `RD`] >>
  fs[venom_state_fupdcanon]
QED
