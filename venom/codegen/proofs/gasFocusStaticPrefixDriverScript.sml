Theory gasFocusStaticPrefixDriver
Ancestors
  gasFocusPrefixDriver gasFocusPacketPipelineStages gasFocusStaticReplay
  o1StaticPipelineCorrect o1SafeUpto o1PassContract
  o1RequestContract o1PassLift gasEvents codegenEntryRel codegenEntrySim
  codegenAsmProgOk codegenLabelDisciplined fnPlanPlaceRevertPostamble
  asmFrameRel asmSem asmOptimizer callTrace vfmExecution venomExecProps
  unitMemInv staticAbortDefs codegenSymRel contextRawReachable memSafeRun
  vyperCompiler lowerDloadDefs createHaltDefs venomRunBounded
  list rich_list pred_set words arithmetic

Theorem focus_producer_finalizer_static_own:
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
  o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\
  code_layout_valid vs0 /\
  (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
     ~MEM (Label "runtime_begin") inst.inst_operands) /\
  unit_shape_ok out.po_unit /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
  (label_flow_own_ok unit.cu_context /\
     (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
                ~MEM (Label "code_end") inst.inst_operands) /\
     EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                       ds.ds_items) unit.cu_data_segment /\
     ((?fn inst. MEM fn unit.cu_context.ctx_functions /\
                 MEM inst (fn_insts fn) /\
                 MEM (Label "runtime_begin") inst.inst_operands) ==>
      EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment) /\
     LENGTH vs0.vs_data_section < dimword (:256) DIV 2) /\
  vs0.vs_code = assemble prog' ++ vs0.vs_data_section /\
  codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0
    (entry_asm_state vs0 es0) /\
  asm_frame_rel_tail [] prog' vs0.vs_data_section es0
    (entry_asm_state vs0 es0) es0 /\
  unit.cu_context.ctx_entry = SOME nm /\
  lookup_function nm unit.cu_context.ctx_functions = SOME entryfn /\
  fn_entry_label entryfn = SOME lbl /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\ w2n fmp < 2 ** 254 /\
  unit_alloca_budget unit.cu_context +
    32 * ctx_dload_count unit.cu_context <= w2n fmp /\
  (!gs. ?D f extra.
    dead_wf D /\
    (!fn inst s.
         raw_reachable (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>)
           unit.cu_context fn inst s /\
         gas_cut (MIN (LENGTH (markf gs)) (LENGTH gs))
           (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>) s ==>
         inst_dload_in_section inst s) /\
    o1_safe_upto D lo (MIN (LENGTH (markf gs)) (LENGTH gs))
      unit.cu_context (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    MAP project
      (gas_events_blocks f unit.cu_context entryfn
        (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp;
                    vs_prev_bb := NONE;
                    vs_current_bb := lbl; vs_inst_idx := 0|>)) =
      markf gs ++ extra) /\
  run_call es0 = SOME (result,final) /\
  ~frame_resource_starved es0 result final ==>
  ?raw_slots sites unused.
    LENGTH raw_slots = LENGTH sites /\
    PERM (MAP THE (FILTER IS_SOME raw_slots) ++ unused) (gas_readings es0) /\
    !raw.
      LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw ==>
      (?rest. MAP project sites = markf (raw ++ [0w]) ++ rest) /\
      !D.
        (?fr. terminates (run_context fr unit.cu_context
           (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>))) /\
        dead_wf D /\
        o1_pre_walk_inv D unit.cu_context
          (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
        (mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
                     s.vs_code = vs0.vs_code /\ s.vs_data_section = vs0.vs_data_section)
             unit.cu_context (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
        ((ctx_sim D unit.cu_context out.po_unit.cu_context
          (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
        (!fuel fuel' post tpost.
           run_context fuel unit.cu_context (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) = Abort Revert_abort post /\
           run_context fuel' out.po_unit.cu_context vs0 = Abort Revert_abort tpost ==>
           tpost.vs_returndata = post.vs_returndata) /\
        ctx_abort_rq D unit.cu_context out.po_unit.cu_context
          (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
        (fin = asm_opt_finalizer ==>
           code_end_offset_ok
             (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
               ~in_static_abort_prefix fn s) out.po_unit.cu_context) /\
        ((o1_lowered_inv out.po_unit.cu_context vs0 /\
          (fin = asm_opt_finalizer ==>
             code_end_offset_ok (raw_reachable vs0) out.po_unit.cu_context)) \/
         ((?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
            mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                      lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
              out.po_unit.cu_context vs0) /\
          !fuel. terminates (run_context fuel unit.cu_context
                    (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
                 ?u. run_context fuel unit.cu_context
                       (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) =
                     Abort ExHalt_abort u))) \/
         (?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
           max_live_eom out.po_unit.cu_context = SOME eom /\
           joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
           EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
           (!i stk PG G tn fn inst s oms om hs h.
              i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
              lowered_mem_fact eom out.po_unit.cu_context fn inst s /\ inst_create_size_ok inst s) /\
           (!i stk PG G tn fn inst s oms om hs h.
              i < j0 /\
              EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
              e2eRequestCutDefs$request_cut (LENGTH s0.vs_requests) s /\
              ~in_static_abort_prefix fn s ==>
              code_end_offset_ok (\c fn' inst' u. fn' = fn /\ inst' = inst /\ u = s)
                out.po_unit.cu_context) /\
           ~lowered_mem_fact eom out.po_unit.cu_context fn0 inst0 s0 /\
           (?pad. create_halt_exempt
             (\fn' i u. lowered_mem_fact eom out.po_unit.cu_context fn' i u /\
                  ((?pre supply entry stage gs f j u.
                      run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
                        (init_ir_supply unit) = SOME (pre,supply) /\ pre.cu_context.ctx_entry = SOME entry /\
                      stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
                      (!k. k < LENGTH o1_fn_passes ==>
                        ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
                      (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
                      (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
                      stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\
                      raw_reachable (vs0 with vs_gas_readings := gs) (stage 7) f j u /\
                      MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u) \/
                   inst_create_size_ok i u))
             fn0 (s0 with vs_gas_readings := s0.vs_gas_readings ++ pad))) /\
         (!fuel. terminates (run_context fuel unit.cu_context
                   (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
                 ?u. run_context fuel unit.cu_context
                       (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) =
                     Abort ExHalt_abort u))
Proof
  assume_tac (Q.GENL [`pre`, `t`, `t'`, `stage`] focus_finalizer_select_replay_own) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all focus_packet_pipeline_stages >> strip_tac >>
  `vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp` by
    (qpat_assum `codegen_asm_entry_rel_reloc _ cpl prog vs0 _`
       (mp_tac o PURE_REWRITE_RULE [codegen_asm_entry_rel_reloc_def]) >>
     simp_tac bool_ss [EQ_SYM_EQ]) >>
  qpat_x_assum `!pre t t' stage. _`
    (qspecl_then [`pre`, `t`, `t'`, `stage`] mp_tac) >>
  (impl_tac >- (rpt conj_tac
    >~ [`vs0.vs_call_ctx.cc_static ==> _`]
    >- (disch_tac >> first_assum ACCEPT_TAC)
    >~ [`fin = asm_opt_finalizer ==> label_flow_own_ok _ /\ _`]
    >- (disch_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
    first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`raw_slots`, `sites`, `unused`] strip_assume_tac) >>
  map_every qexists_tac [`raw_slots`, `sites`, `unused`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> disch_tac >>
  qpat_x_assum `!raw. LIST_REL _ _ raw ==> _` (qspec_then `raw` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `!D. _ ==> _ \/ _` (qspec_then `D` mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (DISJ_CASES_THEN2
    (qx_choose_then `orc` strip_assume_tac) ASSUME_TAC)
  >- (disj1_tac >>
      `fin = asm_opt_finalizer ==>
         (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
                    ~MEM (Label "code_end") inst.inst_operands) /\
         LENGTH vs0.vs_data_section < dimword (:256) DIV 2` by
       (disch_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
      mp_tac (Q.INST [`rpolicy` |-> `rpolicy`, `pre` |-> `pre`, `t` |-> `t`,
        `nm` |-> `nm`, `stage` |-> `stage`, `cpl` |-> `cpl`,
        `orc` |-> `orc`] focus_static_replay_exit_for) >>
      (impl_tac >- (rpt conj_tac >>
        (first_assum ACCEPT_TAC ORELSE (disch_tac >> first_assum ACCEPT_TAC)))) >>
      disch_then ACCEPT_TAC) >>
  qpat_x_assum `(vs0.vs_call_ctx.cc_static /\ _) \/ _`
    (DISJ_CASES_THEN2 (map_every assume_tac o CONJUNCTS)
       (fn th => disj2_tac >> ACCEPT_TAC (CONJUNCT2 th))) >>
  disj1_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (rpt gen_tac >>
    disch_then (CONJUNCTS_THEN2 (mk_asm "source_revert") kall_tac) >>
    qpat_assum `!fuel. terminates _ ==> ?u. _ = Abort ExHalt_abort u`
      (qspec_then `fuel` mp_tac) >>
    asm "source_revert" (fn th =>
      pure_rewrite_tac[th, passSimulationDefsTheory.terminates_def]) >>
    simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  disj2_tac >> conj_tac >> first_assum ACCEPT_TAC
QED
