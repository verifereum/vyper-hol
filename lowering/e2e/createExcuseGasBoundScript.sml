Theory createExcuseGasBound
Ancestors
  createHaltWindowInduction createHaltDefs decodeAbortDefs contextCodegenRel
  asmOwnProtectedWithin asmSymWithin fnFrameSymbolicPrefix
  frameJointTrace frameJointTraceBound asmOwnProtectedReplay asmRunBounded
  asmSymBridge codegenEntryRel codegenSymRel stackPlanGen venomWf venomRunBounded
  asmSem asmSymSem venomState list words arithmetic
  asmOptimizer asmOptProtectedBound asmOptFinalizerWithin codegenAsmOpt
  fnPlanPlaceRevertPostamble asmSymOwnStep asmDataEnv asmFrameSurplus
  vfmDecreasesGas frameGas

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

Theorem excuse_run_bound_protected:
  !rpolicy unit cpl prog fuel.
    generate_context_plan unit.cu_context = SOME cpl /\
    codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit ==>
    ?N.
        !h0 hs0 om0 oms0 inst0 tn0 G0 PG0 stk0 j0 qlast qs evs q0 j bb fn0 s0
        env es0 vs0 lo.
      codegen_context_obligations (\_0 _1 _2 _3. F) unit.cu_context cpl /\
      codegen_asm_entry_rel_reloc lo cpl prog vs0 (entry_asm_state vs0 es0) /\
      code_labels_agree prog lo /\
      (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
      asm_data_env_lo_ok lo prog env vs0.vs_code /\
      focus_s7_symbolic_context_own T unit prog /\
      lookup_block s0.vs_current_bb fn0.fn_blocks = SOME bb /\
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
                    else eval_operand (EL 3 inst.inst_operands) s) = rq)) fn0 bb j
           {} (s0 with <|vs_gas_readings := s0.vs_gas_readings ++ [];
                      vs_outcomes := TAKE (LENGTH s0.vs_outcomes) s0.vs_outcomes|>) /\
         w2n SZ <= 2 * max_code_size) /\
      joint_trace vs0 unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
      (!i stk PG G tn fn inst s oms om hs h.
         i < j0 /\ (EL i (q0::qs)) = JointConfig stk PG G tn fn inst s oms om hs h ==>
         ~in_revert_forward fn s /\ focus_s7_symbolic_guard_own lo cpl fn inst s) /\
      (!i stk PG G tn fn inst s oms om hs h.
         i < j0 /\ (EL i (q0::qs)) = JointConfig stk PG G tn fn inst s oms om hs h ==>
         inst_create_size_ok inst s) /\
      (EL j0 (q0::qs)) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
      terminates (run_context fuel unit.cu_context vs0) ==>
      ?h. sym_protected_within (sym_gas_ok (2 * dimword (:256))) prog env
            vs0.vs_code h N (sym_init (entry_asm_state vs0 es0))
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`rpolicy`, `unit`, `cpl`, `prog`] mp_tac
    normal_frame_symbolic_trace_prefix_own_bounded >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `c` assume_tac) >>
  reverse (Cases_on `codegen_context_obligations (\_ _ _ _. F) unit.cu_context cpl`)
  >- (qexists_tac `0` >> rpt strip_tac >> fs[]) >>
  `EVERY (\fn. ALL_DISTINCT (fn_labels fn)) unit.cu_context.ctx_functions` by
    fs[codegen_context_obligations_def, codegen_ready_def, codegen_ready_fn_def,
       wf_function_def, EVERY_MEM] >>
  qspecl_then [`unit`, `fuel`] mp_tac joint_trace_length_bound >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `B` assume_tac) >>
  qabbrev_tac `window_steps =
    SUC (SUC (LENGTH (FLAT (MAP fn_insts unit.cu_context.ctx_functions))) *
      (LENGTH prog + 8))` >>
  qexists_tac `SUC B * c + window_steps` >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!allow_own lo own j env es0 qlast qs evs q0 vs0. _`
    (qspecl_then [`T`, `lo`, `vs0.vs_code`, `j0`, `env`, `es0`, `qlast`,
                  `qs`, `evs`, `q0`, `vs0`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
  strip_tac >>
  `joint_config_reachable vs0 unit.cu_context
     (JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0)` by
    (qpat_x_assum `EL j0 _ = _` (SUBST1_TAC o SYM) >>
     irule joint_trace_reachable_at >> metis_tac[]) >>
  qpat_x_assum `EL j0 _ = _` (fn th => fs[th]) >>
  qspecl_then [
    `rpolicy`, `unit`, `cpl`, `prog`, `lo`, `env`, `vs0`, `es0`,
    `stk0`, `PG0`, `G0`, `tn0`, `fn0`, `inst0`, `s0`, `oms0`, `om0`, `hs0`, `h0`,
    `ast`, `ss`, `bb`, `j`] mp_tac window_gas_from_general_pinned >>
  impl_tac >-
    (simp[venom_state_fupdcanon] >>
     qexistsl_tac [`RQ`, `SZ`, `rq`, `RD`] >> simp[]) >>
  strip_tac >>
  `sym_protected_within (sym_gas_ok (2 * dimword (:256))) prog env vs0.vs_code
      (SUC (j - s0.vs_inst_idx)) window_steps ss` by simp[Abbr `window_steps`] >>
  `asm_static_wf prog` by fs[focus_s7_symbolic_context_own_def] >>
  `asm_sym_rel_own lo prog env vs0.vs_code
      (entry_asm_state vs0 es0) (sym_init (entry_asm_state vs0 es0))` by
    (irule asm_sym_rel_own_init >> simp[entry_asm_state_def]) >>
  fs[sym_steps_mode_def] >>
  `!m t. m < n /\
      sym_steps_own prog env vs0.vs_code m (sym_init (entry_asm_state vs0 es0)) = SymOK t ==>
      t.sym_base.as_pc < LENGTH prog /\
      sym_gas_ok (2 * dimword (:256)) (EL t.sym_base.as_pc prog) t.sym_stack` by
    (match_mp_tac (SIMP_RULE bool_ss []
       (Q.SPECL [`lo`, `prog`, `env`, `vs0.vs_code`, `n`, `entry_asm_state vs0 es0`,
                 `ss`, `2 * dimword (:256)`] sym_gas_prefix)) >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  `LENGTH evs <= B` by metis_tac[] >>
  `SUC j0 * c <= SUC B * c` by simp[LE_MULT_RCANCEL] >>
  qexists_tac `SUC (j - s0.vs_inst_idx)` >>
  irule sym_protected_within_mono >> qexists_tac `n + window_steps` >>
  conj_tac >- decide_tac >>
  irule sym_protected_within_prepend >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `ss` >> simp[]
QED

Theorem excuse_run_bound:
  !rpolicy unit cpl prog fuel.
    generate_context_plan unit.cu_context = SOME cpl /\
    codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit ==>
    ?N.
        !h0 hs0 om0 oms0 inst0 tn0 G0 PG0 stk0 j0 qlast qs evs q0 j bb fn0 s0
        env es0 vs0 lo.
      codegen_context_obligations (\_0 _1 _2 _3. F) unit.cu_context cpl /\
      codegen_asm_entry_rel_reloc lo cpl prog vs0 (entry_asm_state vs0 es0) /\
      code_labels_agree prog lo /\
      (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
      asm_data_env_lo_ok lo prog env vs0.vs_code /\
      focus_s7_symbolic_context_own T unit prog /\
      lookup_block s0.vs_current_bb fn0.fn_blocks = SOME bb /\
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
                    else eval_operand (EL 3 inst.inst_operands) s) = rq)) fn0 bb j
           {} (s0 with <|vs_gas_readings := s0.vs_gas_readings ++ [];
                      vs_outcomes := TAKE (LENGTH s0.vs_outcomes) s0.vs_outcomes|>) /\
         w2n SZ <= 2 * max_code_size) /\
      joint_trace vs0 unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
      (!i stk PG G tn fn inst s oms om hs h.
         i < j0 /\ (EL i (q0::qs)) = JointConfig stk PG G tn fn inst s oms om hs h ==>
         ~in_revert_forward fn s /\ focus_s7_symbolic_guard_own lo cpl fn inst s) /\
      (!i stk PG G tn fn inst s oms om hs h.
         i < j0 /\ (EL i (q0::qs)) = JointConfig stk PG G tn fn inst s oms om hs h ==>
         inst_create_size_ok inst s) /\
      (EL j0 (q0::qs)) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
      terminates (run_context fuel unit.cu_context vs0) ==>
      asm_run_bounded lo (build_offset_to_pc prog) prog (2 * dimword (:256)) N
        (entry_asm_state vs0 es0)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`rpolicy`, `unit`, `cpl`, `prog`, `fuel`] mp_tac
    excuse_run_bound_protected >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `N` assume_tac) >>
  qexists_tac `N` >> rpt gen_tac >>
  disch_then (fn th => assume_tac th >> map_every assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `!h0 hs0 om0 oms0 inst0 tn0 G0 PG0 stk0 j0 qlast qs evs q0
                  j bb fn0 s0 env es0 vs0 lo. _`
    (qspecl_then [`h0`, `hs0`, `om0`, `oms0`, `inst0`, `tn0`, `G0`,
      `PG0`, `stk0`, `j0`, `qlast`, `qs`, `evs`, `q0`, `j`, `bb`,
      `fn0`, `s0`, `env`, `es0`, `vs0`, `lo`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `h` assume_tac) >>
  irule asm_protected_within_run_bounded >>
  conj_tac >- fs[focus_s7_symbolic_context_own_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`env`, `h`, `vs0.vs_code`, `sym_init (entry_asm_state vs0 es0)`] >>
  conj_tac >- (irule asm_sym_rel_own_init >> simp[entry_asm_state_def]) >>
  first_assum ACCEPT_TAC
QED

Theorem excuse_run_bound_finalized:
  !fin rpolicy unit cpl prog fuel prog'.
    (generate_context_plan unit.cu_context = SOME cpl /\
     codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit) /\
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' ==>
    ?N.
        !h0 hs0 om0 oms0 inst0 tn0 G0 PG0 stk0 j0 qlast qs evs q0 j bb fn0 s0
        env es0 vs0.
      (codegen_context_obligations (\_0 _1 _2 _3. F) unit.cu_context cpl /\
       codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0
         (entry_asm_state vs0 es0) /\
       code_labels_agree prog (lo_reloc prog prog') /\
       (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
       asm_data_env_lo_ok (lo_reloc prog prog') prog env vs0.vs_code /\
       focus_s7_symbolic_context_own T unit prog /\
       lookup_block s0.vs_current_bb fn0.fn_blocks = SOME bb /\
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
                     else eval_operand (EL 3 inst.inst_operands) s) = rq)) fn0 bb j
            {} (s0 with <|vs_gas_readings := s0.vs_gas_readings ++ [];
                      vs_outcomes := TAKE (LENGTH s0.vs_outcomes) s0.vs_outcomes|>) /\
          w2n SZ <= 2 * max_code_size) /\
       joint_trace vs0 unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
       (!i stk PG G tn fn inst s oms om hs h.
          i < j0 /\ (EL i (q0::qs)) = JointConfig stk PG G tn fn inst s oms om hs h ==>
          ~in_revert_forward fn s /\
          focus_s7_symbolic_guard_own (lo_reloc prog prog') cpl fn inst s) /\
       (!i stk PG G tn fn inst s oms om hs h.
          i < j0 /\ (EL i (q0::qs)) = JointConfig stk PG G tn fn inst s oms om hs h ==>
          inst_create_size_ok inst s) /\
       (EL j0 (q0::qs)) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
       terminates (run_context fuel unit.cu_context vs0)) /\
      env = asm_data_env prog' vs0.vs_code ==>
      asm_frame_prog_ok prog' /\
      asm_run_bounded (SND (compute_label_offsets prog'))
        (build_offset_to_pc prog') prog' (2 * dimword (:256)) N
        (entry_asm_state vs0 es0)
Proof
  rpt gen_tac >> strip_tac >>
  reverse (Cases_on `asm_static_wf prog`)
  >- (qexists_tac `0` >> rpt strip_tac >> fs[focus_s7_symbolic_context_own_def]) >>
  `asm_static_wf prog' /\
   ?c. !H env own h k start.
     start.as_pc = 0 /\ sym_protected_within (sym_gas_ok H) prog env own h k (sym_init start) ==>
     sym_protected_within (sym_gas_ok H) prog' env own h (c * k) (sym_init start)` by
    (fs[accepted_finalizers_def] >> gvs[combinTheory.K_THM]
     >- (qexists_tac `1` >> simp[]) >>
     conj_tac
     >- (drule asm_opt_finalizer_refines_both >>
         simp[relationTheory.RINTER, asm_refines_def]) >>
     irule asm_opt_finalizer_protected_within >> metis_tac[]) >>
  qspecl_then [`rpolicy`, `unit`, `cpl`, `prog`, `fuel`] mp_tac
    excuse_run_bound_protected >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `N` assume_tac) >>
  qexists_tac `c * N` >> rpt gen_tac >>
  disch_then (fn th => assume_tac (CONJUNCT1 th) >>
                     map_every assume_tac (CONJUNCTS (CONJUNCT1 th)) >>
                     assume_tac (CONJUNCT2 th)) >>
  conj_tac >- metis_tac[asm_static_wf_frame_prog_ok] >>
  qpat_x_assum `!h0 hs0 om0 oms0 inst0 tn0 G0 PG0 stk0 j0 qlast qs evs q0
                  j bb fn0 s0 env es0 vs0 lo. _`
    (qspecl_then [`h0`, `hs0`, `om0`, `oms0`, `inst0`, `tn0`, `G0`,
      `PG0`, `stk0`, `j0`, `qlast`, `qs`, `evs`, `q0`, `j`, `bb`,
      `fn0`, `s0`, `env`, `es0`, `vs0`, `lo_reloc prog prog'`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `h` assume_tac) >>
  `(entry_asm_state vs0 es0).as_pc = 0` by simp[entry_asm_state_def] >>
  `sym_protected_within (sym_gas_ok (2 * dimword (:256))) prog' env vs0.vs_code
    h (c * N) (sym_init (entry_asm_state vs0 es0))` by
    (qpat_assum `!H env own h k start. _` irule >> simp[]) >>
  irule asm_protected_within_run_bounded >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[code_labels_agree_refl] >>
  qexistsl_tac [`env`, `h`, `vs0.vs_code`, `sym_init (entry_asm_state vs0 es0)`] >>
  conj_tac
  >- (irule asm_sym_rel_own_init >>
      simp[entry_asm_state_def, asm_data_env_lo_ok_canonical, asm_data_env_ok_asm_data_env]) >>
  first_assum ACCEPT_TAC
QED

Theorem excuse_surplus:
  !fin rpolicy unit cpl prog fuel prog' D.
    (generate_context_plan unit.cu_context = SOME cpl /\
     codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit) /\
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' ==>
    ?g.
        !g' es h0 hs0 om0 oms0 inst0 tn0 G0 PG0 stk0 j0 qlast qs evs q0 j bb
        fn0 s0 env vs0 s op r s'.
      g <= g' /\ wf_state (add_frame_gas g' es) /\
      g' <= frame_gas_left (add_frame_gas g' es) /\
      ((codegen_context_obligations (\_0 _1 _2 _3. F) unit.cu_context cpl /\
        codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0
          (entry_asm_state vs0 (add_frame_gas g' es)) /\
        code_labels_agree prog (lo_reloc prog prog') /\
        (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
        asm_data_env_lo_ok (lo_reloc prog prog') prog env vs0.vs_code /\
        focus_s7_symbolic_context_own T unit prog /\
        lookup_block s0.vs_current_bb fn0.fn_blocks = SOME bb /\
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
                      else eval_operand (EL 3 inst.inst_operands) s) = rq)) fn0 bb
             j {} (s0 with <|vs_gas_readings := s0.vs_gas_readings ++ [];
                      vs_outcomes := TAKE (LENGTH s0.vs_outcomes) s0.vs_outcomes|>) /\
           w2n SZ <= 2 * max_code_size) /\
        joint_trace vs0 unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
        (!i stk PG G tn fn inst s oms om hs h.
           i < j0 /\ (EL i (q0::qs)) = JointConfig stk PG G tn fn inst s oms om hs h ==>
           ~in_revert_forward fn s /\
           focus_s7_symbolic_guard_own (lo_reloc prog prog') cpl fn inst s) /\
        (!i stk PG G tn fn inst s oms om hs h.
           i < j0 /\ (EL i (q0::qs)) = JointConfig stk PG G tn fn inst s oms om hs h ==>
           inst_create_size_ok inst s) /\
        (EL j0 (q0::qs)) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
        terminates (run_context fuel unit.cu_context vs0)) /\
       env = asm_data_env prog' vs0.vs_code) /\
      asm_frame_rel prog' vs0.vs_data_section (add_frame_gas g' es)
        (entry_asm_state vs0 (add_frame_gas g' es)) (add_frame_gas g' es) /\
      frame_inst_at (add_frame_gas g' es) s op /\ step_inst op s = (r,s') /\
      LENGTH s'.contexts = LENGTH s.contexts ==>
      r <> INR (SOME OutOfGas) /\ D <= frame_gas_left s'
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`fin`, `rpolicy`, `unit`, `cpl`, `prog`, `fuel`, `prog'`] mp_tac
    excuse_run_bound_finalized >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `N` assume_tac) >>
  qspecl_then [`2 * dimword (:256)`, `N`, `D`] (qx_choose_then `g` assume_tac)
    asm_frame_gas_surplus >>
  qexists_tac `g` >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  `g <= frame_gas_left (add_frame_gas g' es)` by decide_tac >>
  first_x_assum (qspecl_then [`prog'`, `vs0.vs_data_section`, `add_frame_gas g' es`,
    `entry_asm_state vs0 (add_frame_gas g' es)`, `add_frame_gas g' es`,
    `s`, `op`, `r`, `s'`] mp_tac) >>
  simp[]
QED

Theorem excuse_gas_sufficient:
  !fin rpolicy unit cpl prog fuel prog'.
    (generate_context_plan unit.cu_context = SOME cpl /\
     codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit) /\
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' ==>
    ?g. !g' es h0 hs0 om0 oms0 inst0 tn0 G0 PG0 stk0 j0 qlast qs evs q0 j bb
        fn0 s0 env vs0.
      g <= g' /\ wf_state (add_frame_gas g' es) /\
      g' <= frame_gas_left (add_frame_gas g' es) /\
      ((codegen_context_obligations (\_0 _1 _2 _3. F) unit.cu_context cpl /\
        codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0
          (entry_asm_state vs0 (add_frame_gas g' es)) /\
        code_labels_agree prog (lo_reloc prog prog') /\
        (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
        asm_data_env_lo_ok (lo_reloc prog prog') prog env vs0.vs_code /\
        focus_s7_symbolic_context_own T unit prog /\
        lookup_block s0.vs_current_bb fn0.fn_blocks = SOME bb /\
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
                      else eval_operand (EL 3 inst.inst_operands) s) = rq)) fn0 bb
             j {} (s0 with <|vs_gas_readings := s0.vs_gas_readings ++ [];
                      vs_outcomes := TAKE (LENGTH s0.vs_outcomes) s0.vs_outcomes|>) /\
           w2n SZ <= 2 * max_code_size) /\
        joint_trace vs0 unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
        (!i stk PG G tn fn inst s oms om hs h.
           i < j0 /\ (EL i (q0::qs)) = JointConfig stk PG G tn fn inst s oms om hs h ==>
           ~in_revert_forward fn s /\
           focus_s7_symbolic_guard_own (lo_reloc prog prog') cpl fn inst s) /\
        (!i stk PG G tn fn inst s oms om hs h.
           i < j0 /\ (EL i (q0::qs)) = JointConfig stk PG G tn fn inst s oms om hs h ==>
           inst_create_size_ok inst s) /\
        (EL j0 (q0::qs)) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
        terminates (run_context fuel unit.cu_context vs0)) /\
       env = asm_data_env prog' vs0.vs_code) /\
      asm_frame_rel prog' vs0.vs_data_section (add_frame_gas g' es)
        (entry_asm_state vs0 (add_frame_gas g' es)) (add_frame_gas g' es) ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        ~(?op. frame_inst_raises (add_frame_gas g' es) OutOfGas op)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all excuse_surplus >>
  disch_then (qspecl_then [`fuel`, `0`] (qx_choose_then `g` assume_tac)) >>
  qexists_tac `g` >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `run_call (add_frame_gas g' es)` >- fs[run_call_eq_tr] >>
  rename1 `run_call _ = SOME res` >> PairCases_on `res` >>
  qexistsl_tac [`res0`, `res1`] >> simp[frame_inst_raises_def] >>
  rpt strip_tac >>
  `LENGTH s.contexts = LENGTH (add_frame_gas g' es).contexts` by
    fs[frame_inst_at_step] >>
  first_x_assum (qspecl_then [`g'`, `es`, `h0`, `hs0`, `om0`, `oms0`, `inst0`, `tn0`,
    `G0`, `PG0`, `stk0`, `j0`, `qlast`, `qs`, `evs`, `q0`, `j`, `bb`, `fn0`,
    `s0`, `env`, `vs0`, `s`, `op`, `INR (SOME OutOfGas)`, `s'`] mp_tac) >>
  simp[] >> conj_tac >> first_assum ACCEPT_TAC
QED
