(* One source oracle witnesses simulation, abort requests and wave memory. *)
Theory dftWaveStaticGasContract
Ancestors
  o1CtxShapeProps
  dftStaticContextSim dftStaticRequestSim dftGasRequestRel dftContractGas
  dftGasOracleFromList dftGasOracleToList dftGasOracleSim dftGasOracleDefs
  o1RequestContract o1PassContract o1PassLift unitShapeDefs dftRunRel dftDefs
  dftScheduleOrder dftWf venomExecSemantics venomState list venomRetProps
  passSimulationDefs venomInst dftGasToListAbort dftWaveStaticMemoryInv
  unitMemInv stackPlanGen dftCorrectnessFinal staticAbortDefs
  dftGasAheadDefs createHaltDefs dftGasInvOracleFrame createSizeExit
  dftCreateHaltGasPredicates dftGasPadZeros createHaltRun createHaltZeroUnpad
  dftLifting dftGasToListReachBoundary venomWf
  words rich_list

Theorem ev_reachable_static_write_exhalt:
  EVERY wf_function ctx.ctx_functions /\
  ev_reachable orc s ctx p d fn inst t /\
  static_abort_terminal_opcode inst.inst_opcode /\
  t.vs_call_ctx.cc_static /\
  IS_SOME (eval_operands inst.inst_operands t) ==>
  !fuel. terminates (ev_context orc fuel ctx s) ==>
    ?u. ev_context orc fuel ctx s = Abort ExHalt_abort u
Proof
  strip_tac >>
  `inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE` by
    gvs[static_abort_terminal_opcode_def] >>
  `ev_step orc p d 0 ctx inst t =
     Abort ExHalt_abort (halt_state (set_returndata [] t))` by
    (irule dftStaticAbortCompletionTheory.inv_reached_static_write_fails >>
     simp[]) >>
  `step_inst_base inst t =
     Abort ExHalt_abort (halt_state (set_returndata [] t))` by
    (qpat_x_assum `ev_step _ _ _ 0 _ _ _ = _` mp_tac >>
     simp[Once ev_step_def, Once step_inst_def]) >>
  metis_tac[ev_reachable_primitive_abort]
QED

Theorem dft_ctx_replay_gas_wave_static_abort:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ C'.ctx_global_reserved = C.ctx_global_reserved /\
  o1_ctx_shape C /\
  ctx_labels_bound C vs'.vs_labels /\ o1_initial_state_ok vs' /\
  vs'.vs_fmp = vs'.vs_initial_fmp /\ code_layout_valid vs' /\
  (vs'.vs_call_ctx.cc_static ==>
    !fn inst l. MEM fn C.ctx_functions /\ MEM inst (fn_insts fn) /\
      inst.inst_opcode = CODECOPY /\ MEM (Label l) inst.inst_operands ==>
      l IN FDOM vs'.vs_labels) /\
  (!fuel. gas_res_rel
    (run_context fuel C (vs' with vs_gas_readings := rds))
    (ev_context orc fuel C vs')) /\
  (!fuel. gas_res_rel (run_context fuel C' vs') (ev_context orc fuel C' vs')) /\
  (!p d fn inst t. ev_reachable orc vs' C p d fn inst t ==>
     ?ws. raw_reachable (vs' with vs_gas_readings := rds) C fn inst
              (t with vs_gas_readings := ws)) /\
  (!fn inst t. raw_reachable vs' C' fn inst t ==>
     ?p d. ev_reachable orc vs' C' p d fn inst
              (t with vs_gas_readings := vs'.vs_gas_readings)) ==>
  ctx_sim_fuel I D C C' (vs' with vs_gas_readings := rds) vs' /\
  (!fuel fuel' post tpost.
     run_context fuel C (vs' with vs_gas_readings := rds) = Abort Revert_abort post /\
     run_context fuel' C' vs' = Abort Revert_abort tpost ==>
     tpost.vs_returndata = post.vs_returndata) /\
  (dead_wf D ==> ctx_abort_rq D C C' (vs' with vs_gas_readings := rds) vs') /\
  (o1_lowered_inv C (vs' with vs_gas_readings := rds) ==>
     o1_lowered_inv C' vs' \/
     ((?eom. max_live_eom C' = SOME eom /\
        mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                  lowered_mem_fact eom ctx fn inst s) C' vs') /\
      !fuel. terminates (run_context fuel C (vs' with vs_gas_readings := rds)) ==>
             ?u. run_context fuel C (vs' with vs_gas_readings := rds) = Abort ExHalt_abort u))
Proof
  strip_tac >>
  `C'.ctx_functions = MAP dft_fn C.ctx_functions` by
    metis_tac[dft_ctx_functions_map] >>
  drule dft_ctx_block_ids_distinct >> strip_tac >>
  drule_all o1_ctx_shape_wf_functions >> strip_tac >>
  drule_all dft_ctx_wf_functions >> strip_tac >>
  conj_tac
  >- (rw[ctx_sim_fuel_def] >>
      irule gas_dft_dead_result >>
      simp[run_context_not_ok, o1_ctx_shape_no_intret] >>
      qexistsl [`ev_context orc fuel C vs'`, `ev_context orc fuel C' vs'`] >>
      simp[] >> irule dft_ev_context_sim_static >> simp[] >>
      metis_tac[gas_res_rel_terminates]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `!n. gas_res_rel (run_context n C _) _`
        (qspec_then `fuel` mp_tac) >>
      simp[gas_res_rel_abort] >> strip_tac >>
      rename1 `ev_context orc fuel C vs' = Abort Revert_abort a` >>
      `?b. ev_context orc fuel C' vs' = Abort Revert_abort b /\
           b.vs_returndata = a.vs_returndata` by
        (irule dft_ev_context_revert_payload >> qexists_tac `C` >> simp[] >>
         first_assum ACCEPT_TAC) >>
      qpat_x_assum `!n. gas_res_rel (run_context n C' _) _`
        (qspec_then `fuel` mp_tac) >>
      simp[gas_res_rel_abort] >> strip_tac >>
      rename1 `run_context fuel C' vs' = Abort Revert_abort dst` >>
      `dst.vs_returndata = post.vs_returndata` by
        fs[gas_variant_def, venom_state_component_equality] >>
      `dst = tpost` suffices_by (disch_then (SUBST1_TAC o SYM) >> simp[]) >>
      irule run_context_revert_unique >> metis_tac[]) >>
  conj_tac
  >- (strip_tac >> rw[ctx_abort_rq_def] >>
      qpat_x_assum `!fuel. gas_res_rel (run_context fuel C _) _`
        (qspec_then `fuel` mp_tac) >>
      simp[] >> disch_tac >>
      `terminates (ev_context orc fuel C vs')` by
        (irule gas_res_rel_terminates >> goal_assum (drule_at Any) >>
         simp[terminates_def]) >>
      `dft_rq_res_rel D (ev_context orc fuel C vs')
                         (ev_context orc fuel C' vs')` by
        (irule dft_ev_context_sim_rq_static >> simp[] >> metis_tac[]) >>
      drule (cj 1 gas_res_rel_abort_requests) >> strip_tac >>
      gvs[dft_rq_res_rel_abort] >>
      qpat_x_assum `!fuel. gas_res_rel (run_context fuel C' _) _`
        (qspec_then `fuel` mp_tac) >>
      simp[gas_res_rel_abort] >> strip_tac >>
      qexists_tac `fuel` >>
      metis_tac[gas_variant_requests]) >>
  simp[o1_lowered_inv_def, mem_inv_raw_reachable] >> strip_tac >>
  `max_live_eom C' = SOME eom` by
    gvs[max_live_eom_def, collect_fn_eoms_dft] >>
  `?name fn lbl. C'.ctx_entry = SOME name /\
     lookup_function name C'.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl` by
    (simp[lookup_function_map, dft_fn_entry_label] >> metis_tac[]) >>
  gvs[] >>
  `!p d fn inst t. ev_reachable orc vs' C p d fn inst t ==>
     lowered_mem_fact eom C fn inst t` by
    (rpt strip_tac >> first_x_assum drule >> strip_tac >>
     first_x_assum drule >> simp[]) >>
  Cases_on `!p d fn inst t. ev_reachable orc vs' C' p d fn inst t ==>
     lowered_mem_fact eom C' fn inst t`
  >- (disj1_tac >>
      rpt strip_tac >> first_x_assum drule >> strip_tac >>
      first_x_assum drule >> simp[]) >>
  disj2_tac >> conj_tac
  >- (simp[mem_inv_raw_reachable,
           lookup_function_map, dft_fn_entry_label] >>
      `!p d fn inst t. ev_reachable orc vs' C' p d fn inst t ==>
         (in_static_abort_prefix fn t \/ lowered_mem_fact eom C' fn inst t)` by
        (mp_tac (Q.INST [`s:venom_state` |-> `vs'`]
                   dft_ev_lowered_inv_wave_static_abort) >>
         simp[] >> impl_tac
         >- (rpt strip_tac >>
             simp[] >>
             metis_tac[]) >> simp[]) >>
      rpt strip_tac >> first_x_assum drule >> strip_tac >>
      first_x_assum drule >> simp[in_static_abort_prefix_def]) >>
  qpat_x_assum `~(!p d fn inst t. _)` mp_tac >>
  simp[NOT_FORALL_THM] >> strip_tac >>
  rename1 `~lowered_mem_fact eom C' badfn inst t` >>
  mp_tac (Q.INST [`s:venom_state` |-> `vs'`, `fn':ir_function` |-> `badfn`]
            dft_ev_lowered_mem_violation_source_write_available) >>
  simp[] >> (impl_tac >- metis_tac[]) >> strip_tac >>
  `!fuel. terminates (ev_context orc fuel C vs') ==>
     ?u. ev_context orc fuel C vs' = Abort ExHalt_abort u` by
    (rpt strip_tac >> irule ev_reachable_static_write_exhalt >>
     simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  `terminates (ev_context orc fuel C vs')` by
    metis_tac[gas_res_rel_terminates] >>
  first_x_assum drule >> strip_tac >>
  qpat_x_assum `!fuel. gas_res_rel (run_context fuel C _) _`
    (qspec_then `fuel` mp_tac) >>
  simp[gas_res_rel_def] >>
  Cases_on `run_context fuel C (vs' with vs_gas_readings := rds)` >>
  simp[gas_res_rel_def]
QED

Theorem dft_replay_gas_wave_effects[local]:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ C'.ctx_global_reserved = C.ctx_global_reserved /\
  o1_ctx_shape C /\
  ctx_labels_bound C vs'.vs_labels /\ o1_initial_state_ok vs' /\
  vs'.vs_fmp = vs'.vs_initial_fmp /\ code_layout_valid vs' /\
  (vs'.vs_call_ctx.cc_static ==>
    !fn inst l. MEM fn C.ctx_functions /\ MEM inst (fn_insts fn) /\
      inst.inst_opcode = CODECOPY /\ MEM (Label l) inst.inst_operands ==>
      l IN FDOM vs'.vs_labels) /\
  (!fuel. gas_res_rel
    (run_context fuel C (vs' with vs_gas_readings := rds))
    (ev_context orc fuel C vs')) /\
  (!fuel. gas_res_rel (run_context fuel C' vs') (ev_context orc fuel C' vs')) ==>
  ctx_sim_fuel I D C C' (vs' with vs_gas_readings := rds) vs' /\
  (!fuel fuel' post tpost.
     run_context fuel C (vs' with vs_gas_readings := rds) = Abort Revert_abort post /\
     run_context fuel' C' vs' = Abort Revert_abort tpost ==>
     tpost.vs_returndata = post.vs_returndata) /\
  (dead_wf D ==> ctx_abort_rq D C C' (vs' with vs_gas_readings := rds) vs')
Proof
  strip_tac >>
  `C'.ctx_functions = MAP dft_fn C.ctx_functions` by
    metis_tac[dft_ctx_functions_map] >>
  drule dft_ctx_block_ids_distinct >> strip_tac >>
  drule_all o1_ctx_shape_wf_functions >> strip_tac >>
  drule_all dft_ctx_wf_functions >> strip_tac >>
  conj_tac
  >- (rw[ctx_sim_fuel_def] >>
      irule gas_dft_dead_result >>
      simp[run_context_not_ok, o1_ctx_shape_no_intret] >>
      qexistsl [`ev_context orc fuel C vs'`, `ev_context orc fuel C' vs'`] >>
      simp[] >> irule dft_ev_context_sim_static >> simp[] >>
      metis_tac[gas_res_rel_terminates]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `!n. gas_res_rel (run_context n C _) _`
        (qspec_then `fuel` mp_tac) >>
      simp[gas_res_rel_abort] >> strip_tac >>
      rename1 `ev_context orc fuel C vs' = Abort Revert_abort a` >>
      `?b. ev_context orc fuel C' vs' = Abort Revert_abort b /\
           b.vs_returndata = a.vs_returndata` by
        (irule dft_ev_context_revert_payload >> qexists_tac `C` >> simp[] >>
         first_assum ACCEPT_TAC) >>
      qpat_x_assum `!n. gas_res_rel (run_context n C' _) _`
        (qspec_then `fuel` mp_tac) >>
      simp[gas_res_rel_abort] >> strip_tac >>
      rename1 `run_context fuel C' vs' = Abort Revert_abort dst` >>
      `dst.vs_returndata = post.vs_returndata` by
        fs[gas_variant_def, venom_state_component_equality] >>
      `dst = tpost` suffices_by (disch_then (SUBST1_TAC o SYM) >> simp[]) >>
      irule run_context_revert_unique >> metis_tac[]) >>
  strip_tac >> rw[ctx_abort_rq_def] >>
  qpat_x_assum `!fuel. gas_res_rel (run_context fuel C _) _`
    (qspec_then `fuel` mp_tac) >>
  simp[] >> disch_tac >>
  `terminates (ev_context orc fuel C vs')` by
    (irule gas_res_rel_terminates >> goal_assum (drule_at Any) >>
     simp[terminates_def]) >>
  `dft_rq_res_rel D (ev_context orc fuel C vs')
                     (ev_context orc fuel C' vs')` by
    (irule dft_ev_context_sim_rq_static >> simp[] >> metis_tac[]) >>
  drule (cj 1 gas_res_rel_abort_requests) >> strip_tac >>
  gvs[dft_rq_res_rel_abort] >>
  qpat_x_assum `!fuel. gas_res_rel (run_context fuel C' _) _`
    (qspec_then `fuel` mp_tac) >>
  simp[gas_res_rel_abort] >> strip_tac >>
  qexists_tac `fuel` >>
  metis_tac[gas_variant_requests]
QED

Theorem dft_replay_gas_wave_static_memory[local]:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\
  o1_ctx_shape C /\
  ctx_labels_bound C vs'.vs_labels /\ o1_initial_state_ok vs' /\
  vs'.vs_fmp = vs'.vs_initial_fmp /\ code_layout_valid vs' /\
  vs'.vs_call_ctx.cc_static /\
  (!fuel. gas_res_rel
    (run_context fuel C (vs' with vs_gas_readings := rds))
    (ev_context orc fuel C vs')) /\
  max_live_eom C' = SOME eom /\
  (?name fn lbl. C'.ctx_entry = SOME name /\
     lookup_function name C'.ctx_functions = SOME fn /\ fn_entry_label fn = SOME lbl) /\
  (!p d fn inst t. ev_reachable orc vs' C p d fn inst t ==>
     lowered_mem_fact eom C fn inst t) /\
  (!fn inst t. raw_reachable vs' C' fn inst t ==>
     ?p d. ev_reachable orc vs' C' p d fn inst
       (t with vs_gas_readings := vs'.vs_gas_readings)) /\
  ~(!fn inst t. raw_reachable vs' C' fn inst t ==>
     lowered_mem_fact eom C' fn inst t) ==>
  (?eom. max_live_eom C' = SOME eom /\
    mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
              lowered_mem_fact eom ctx fn inst s) C' vs') /\
  !fuel. terminates (run_context fuel C (vs' with vs_gas_readings := rds)) ==>
    ?u. run_context fuel C (vs' with vs_gas_readings := rds) = Abort ExHalt_abort u
Proof
  strip_tac >>
  `!fn inst t. raw_reachable vs' C' fn inst t /\ ~lowered_mem_fact eom C' fn inst t ==>
     in_static_abort_prefix fn t /\
     ?p d f x0 u. ev_reachable orc vs' C p d f x0 u /\
       static_abort_terminal_opcode x0.inst_opcode /\ u.vs_call_ctx.cc_static /\
       IS_SOME (eval_operands x0.inst_operands u)` by
    (rpt gen_tac >> strip_tac >>
     rename1 `raw_reachable vs' C' targetFn inst t` >>
     qpat_assum `!fn inst t. raw_reachable vs' C' fn inst t ==> _` drule >>
     disch_then (qx_choosel_then [`p`, `d`] strip_assume_tac) >>
     mp_tac (Q.INST [`s` |-> `vs'`, `fn'` |-> `targetFn`,
                     `t` |-> `t with vs_gas_readings := vs'.vs_gas_readings`]
       dft_static_lowered_mem_violation_source_write) >>
     impl_tac >-
       (PURE_REWRITE_TAC [lowered_mem_fact_gas_readings] >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[in_static_abort_prefix_def] >>
     metis_tac[]) >>
  conj_tac >-
    (qexists_tac `eom` >> simp[mem_inv_raw_reachable] >> metis_tac[]) >>
  `?fn inst t. raw_reachable vs' C' fn inst t /\ ~lowered_mem_fact eom C' fn inst t` by
    metis_tac[] >>
  `!fuel. terminates (ev_context orc fuel C vs') ==>
     ?u. ev_context orc fuel C vs' = Abort ExHalt_abort u` by
    (rpt strip_tac >> irule ev_reachable_static_write_exhalt >>
     simp[o1_ctx_shape_wf_functions] >> metis_tac[]) >>
  rpt strip_tac >>
  `terminates (ev_context orc fuel C vs')` by metis_tac[gas_res_rel_terminates] >>
  qpat_x_assum `!n. terminates (ev_context _ n _ _) ==> _` (qspec_then `fuel` mp_tac) >>
  simp[] >> strip_tac >>
  qpat_x_assum `!fuel. gas_res_rel (run_context fuel C _) _` (qspec_then `fuel` mp_tac) >>
  simp[gas_res_rel_def] >>
  Cases_on `run_context fuel C (vs' with vs_gas_readings := rds)` >>
  simp[gas_res_rel_def]
QED

Theorem dft_ctx_replay_gas_wave_shared:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ C'.ctx_global_reserved = C.ctx_global_reserved /\
  o1_ctx_shape C /\
  ctx_labels_bound C vs'.vs_labels /\ o1_initial_state_ok vs' /\
  vs'.vs_fmp = vs'.vs_initial_fmp /\ code_layout_valid vs' /\
  (vs'.vs_call_ctx.cc_static ==>
    !fn inst l. MEM fn C.ctx_functions /\ MEM inst (fn_insts fn) /\
      inst.inst_opcode = CODECOPY /\ MEM (Label l) inst.inst_operands ==>
      l IN FDOM vs'.vs_labels) /\
  (!fuel. gas_res_rel
    (run_context fuel C (vs' with vs_gas_readings := rds))
    (ev_context orc fuel C vs')) /\
  (!fuel. gas_res_rel (run_context fuel C' vs') (ev_context orc fuel C' vs')) /\
  (!p d fn inst t. ev_reachable orc vs' C p d fn inst t ==>
     ?ws. raw_reachable (vs' with vs_gas_readings := rds) C fn inst
              (t with vs_gas_readings := ws)) /\
  (!fn inst t. raw_reachable vs' C' fn inst t ==>
     ?p d. ev_reachable orc vs' C' p d fn inst
              (t with vs_gas_readings := vs'.vs_gas_readings) /\
       (!eom. max_live_eom C' = SOME eom /\ ~lowered_mem_fact eom C' fn inst t ==>
        !bb' m.
          lookup_block t.vs_current_bb fn.fn_blocks = SOME bb' /\
          t.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
          (EL m bb'.bb_instructions).inst_opcode = GAS /\
          EVERY (\i. i.inst_opcode <> INVOKE)
            (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions)) /\
          LENGTH (FILTER (\i. i.inst_opcode = GAS)
            (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))) <
            LENGTH t.vs_gas_readings ==>
          orc (p,d,(EL m bb'.bb_instructions).inst_id) =
          case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                     (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))))
                    t.vs_gas_readings of
            [] => 0w
          | r :: _ => r)) ==>
  ctx_sim_fuel I D C C' (vs' with vs_gas_readings := rds) vs' /\
  (!fuel fuel' post tpost.
     run_context fuel C (vs' with vs_gas_readings := rds) = Abort Revert_abort post /\
     run_context fuel' C' vs' = Abort Revert_abort tpost ==>
     tpost.vs_returndata = post.vs_returndata) /\
  (dead_wf D ==> ctx_abort_rq D C C' (vs' with vs_gas_readings := rds) vs') /\
  (o1_lowered_inv C (vs' with vs_gas_readings := rds) ==>
     (o1_lowered_inv C' vs' \/
     ((?eom. max_live_eom C' = SOME eom /\
        mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                  lowered_mem_fact eom ctx fn inst s) C' vs') /\
      !fuel. terminates (run_context fuel C (vs' with vs_gas_readings := rds)) ==>
             ?u. run_context fuel C (vs' with vs_gas_readings := rds) = Abort ExHalt_abort u)) \/
     ((?eom. max_live_eom C' = SOME eom /\
       mem_inv (\ctx fn inst s.
         lowered_mem_fact eom ctx fn inst s \/
         !p d.
           ev_reachable orc vs' ctx p d fn inst
             (s with vs_gas_readings := vs'.vs_gas_readings) /\
           (!eom'. max_live_eom C' = SOME eom' /\ ~lowered_mem_fact eom' C' fn inst s ==>
        !bb' m.
          lookup_block s.vs_current_bb fn.fn_blocks = SOME bb' /\
          s.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
          (EL m bb'.bb_instructions).inst_opcode = GAS /\
          EVERY (\i. i.inst_opcode <> INVOKE)
            (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions)) /\
          LENGTH (FILTER (\i. i.inst_opcode = GAS)
            (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions))) <
            LENGTH s.vs_gas_readings ==>
          orc (p,d,(EL m bb'.bb_instructions).inst_id) =
          case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                     (TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb'.bb_instructions))))
                    s.vs_gas_readings of
            [] => 0w
          | r :: _ => r) ==>
           ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
              create_halt_exempt (lowered_mem_fact eom ctx) fn
                (s with vs_gas_readings := s.vs_gas_readings ++ gas_pad orc p d bb s))
         C' vs') /\
      !n. terminates (run_context n C (vs' with vs_gas_readings := rds)) ==>
          ?u. run_context n C (vs' with vs_gas_readings := rds) = Abort ExHalt_abort u /\
            (oversized_create_abort C (Abort ExHalt_abort u) \/
             u.vs_outcomes = [] /\ ~u.vs_call_ctx.cc_static /\
             ?fn bb inst. MEM fn C.ctx_functions /\
               lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
               get_instruction bb u.vs_inst_idx = SOME inst /\
               MEM inst.inst_opcode [CREATE; CREATE2])))
Proof
  strip_tac >>
  `!fn inst t. raw_reachable vs' C' fn inst t ==>
     ?p d. ev_reachable orc vs' C' p d fn inst
              (t with vs_gas_readings := vs'.vs_gas_readings)` by metis_tac[] >>
  mp_tac dft_replay_gas_wave_effects >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then strip_assume_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  `max_live_eom C' = max_live_eom C` by
    (`C'.ctx_functions = MAP dft_fn C.ctx_functions` by metis_tac[dft_ctx_functions_map] >>
     simp[max_live_eom_def, collect_fn_eoms_dft]) >>
  qpat_x_assum `o1_lowered_inv C _` (strip_assume_tac o REWRITE_RULE [o1_lowered_inv_def]) >>
  `max_live_eom C' = SOME eom` by simp[] >>
  `!p d fn inst t. ev_reachable orc vs' C p d fn inst t ==>
     lowered_mem_fact eom C fn inst t` by
    (rpt strip_tac >>
     qpat_assum `!p d fn inst t. ev_reachable _ _ C p d fn inst t ==> _` drule >>
     strip_tac >>
     qpat_assum `mem_inv (lowered_mem_fact eom) C _`
       (strip_assume_tac o REWRITE_RULE [mem_inv_raw_reachable]) >>
     qpat_assum `raw_reachable _ C fn inst (t with vs_gas_readings := ws)` (fn reach =>
       qpat_assum `!fn inst t. raw_reachable _ C fn inst t ==> _`
         (ACCEPT_TAC o REWRITE_RULE [lowered_mem_fact_gas_readings] o
          (fn mem => MATCH_MP mem reach)))) >>
  `?name fn lbl. C'.ctx_entry = SOME name /\
     lookup_function name C'.ctx_functions = SOME fn /\ fn_entry_label fn = SOME lbl` by
    (`C'.ctx_functions = MAP dft_fn C.ctx_functions` by metis_tac[dft_ctx_functions_map] >>
     qpat_assum `mem_inv (lowered_mem_fact eom) C _`
       (strip_assume_tac o PURE_REWRITE_RULE [mem_inv_raw_reachable]) >>
     rename1 `lookup_function name C.ctx_functions = SOME sourceFn` >>
     qexistsl_tac [`name`, `dft_fn sourceFn`, `lbl`] >>
     simp[lookup_function_map, dft_fn_entry_label]) >>
  Cases_on `!fn inst t. raw_reachable vs' C' fn inst t ==> lowered_mem_fact eom C' fn inst t`
  >- (DISJ1_TAC >> DISJ1_TAC >> simp[o1_lowered_inv_def, mem_inv_raw_reachable] >> metis_tac[]) >>
  Cases_on `vs'.vs_call_ctx.cc_static`
  >- (disj1_tac >> disj2_tac >>
      mp_tac dft_replay_gas_wave_static_memory >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
      simp[]) >>
  `o1_run_state_ok vs'` by simp[o1_run_state_ok_def] >>
  DISJ2_TAC >> conj_tac
  >- (qexists_tac `eom` >> simp[mem_inv_raw_reachable] >>
      rpt gen_tac >> strip_tac >>
      rename1 `raw_reachable vs' C' targetFn inst s` >>
      Cases_on `lowered_mem_fact eom C' targetFn inst s` >> simp[] >>
      rpt gen_tac >> strip_tac >>
      qabbrev_tac `k = LENGTH s.vs_requests + LENGTH s.vs_outcomes` >>
      `LENGTH s.vs_requests <= k /\ k - LENGTH s.vs_requests = LENGTH s.vs_outcomes` by
        simp[Abbr `k`] >>
      `~s.vs_call_ctx.cc_static` by metis_tac[raw_reachable_call_ctx] >>
      mp_tac (Q.INST [`s` |-> `vs'`, `t` |-> `s`, `fn'` |-> `targetFn`]
        dftCreateHaltCoreTheory.dft_create_halt_core_exempt) >>
      impl_tac >- (simp[] >> metis_tac[]) >>
      simp[venom_state_fupdcanon] >>
      strip_tac >> qexists_tac `bb` >>
      `s with <|vs_outcomes := s.vs_outcomes;
                vs_gas_readings := s.vs_gas_readings ++ gas_pad orc p d bb s|> =
       s with vs_gas_readings := s.vs_gas_readings ++ gas_pad orc p d bb s` by
        simp[venom_state_component_equality] >>
      fs[]) >>
  qpat_x_assum `~(!fn inst t. raw_reachable _ _ _ _ _ ==> _)` mp_tac >>
  simp[NOT_FORALL_THM] >> strip_tac >>
  rename1 `raw_reachable vs' C' targetFn inst t` >>
  qpat_assum `!fn inst t. raw_reachable _ _ _ _ _ ==> ?p d. ev_reachable _ _ _ _ _ _ _ _`
    (drule_at Any o SPEC_ALL) >>
  disch_then (qx_choosel_then [`p`,`d`] assume_tac) >>
  `~lowered_mem_fact eom C' targetFn inst (t with vs_gas_readings := vs'.vs_gas_readings)` by
    simp[lowered_mem_fact_gas_readings] >>
  mp_tac (Q.INST [`t` |-> `t with vs_gas_readings := vs'.vs_gas_readings`]
    dft_replay_source_create_halt) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  simp[MEM]
QED

Theorem dft_wave_create_exempt[local]:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  ~s.vs_call_ctx.cc_static /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t ==>
     lowered_mem_fact eom C fn inst t) /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t ==>
     ?ws. raw_reachable (s with vs_gas_readings := rds) C fn inst
            (t with vs_gas_readings := ws)) /\
  ev_reachable orc s C' p d targetFn inst
    (t with vs_gas_readings := s.vs_gas_readings) /\
  gas_ahead_agree orc p d targetFn t /\
  ~lowered_mem_fact eom C' targetFn inst t ==>
  create_halt_exempt
    (\fn' i u. lowered_mem_fact eom C' fn' i u /\
      ((?f j w. raw_reachable (s with vs_gas_readings := rds) C f j w /\
                MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j w) \/
       inst_create_size_ok i u)) targetFn t
Proof
  strip_tac >>
  `~t.vs_call_ctx.cc_static` by
    (drule_all inv_ev_reachable_nonstatic >> simp[]) >>
  `MEM targetFn C'.ctx_functions` by metis_tac[ev_reachable_function_member] >>
  `?f. MEM f C.ctx_functions /\ targetFn = dft_fn f /\ dft_fn_rel f targetFn` by
    (fs[LIST_REL_EL_EQN, MEM_EL] >> metis_tac[]) >>
  `EVERY inst_shape_ok (fn_insts f)` by
    metis_tac[o1_ctx_shape_def, o1_fn_shape_def, fn_shape_ok_def, EVERY_MEM] >>
  `fn_inst_wf targetFn` by metis_tac[dft_fn_inst_wf, dft_fn_rel_def] >>
  qabbrev_tac `k = LENGTH t.vs_requests + LENGTH t.vs_outcomes` >>
  `LENGTH t.vs_requests <= k /\ k - LENGTH t.vs_requests = LENGTH t.vs_outcomes` by
    simp[Abbr `k`] >>
  mp_tac (Q.SPECL [`t`, `inst`, `targetFn`, `d`, `p`, `eom`, `k`, `orc`,
                    `s`, `C'`, `C`] lowered_inv_under_requests) >>
  impl_tac >- (simp[gas_ahead_agree_def] >> metis_tac[gas_ahead_agree_def]) >>
  simp[in_static_abort_prefix_def, venom_state_fupdcanon] >>
  disch_then (qx_choose_then `bb` (fn th =>
    assume_tac (CONJUNCT1 th) >> assume_tac (CONJUNCT1 (CONJUNCT2 th)))) >>
  `t with <|vs_outcomes := t.vs_outcomes;
            vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb t|> =
   t with vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb t` by
    simp[venom_state_component_equality] >>
  qpat_assum `t with <|vs_outcomes := _; vs_gas_readings := _|> = _`
    (fn th => qpat_x_assum `create_halt_exempt _ _ _`
      (assume_tac o PURE_REWRITE_RULE [th])) >>
  qabbrev_tac `M = \fn' i u. lowered_mem_fact eom C' fn' i u /\
    ((?f j w. raw_reachable (s with vs_gas_readings := rds) C f j w /\
              MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j w) \/
     inst_create_size_ok i u)` >>
  `create_halt_exempt M targetFn
     (t with vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb t)` by
    (irule create_halt_exempt_mono >>
     conj_tac >-
       (qpat_assum `fn_inst_wf targetFn` mp_tac >>
        PURE_REWRITE_TAC [fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
     qpat_assum `create_halt_exempt _ _ _`
       (EXISTS_TAC o hd o snd o strip_comb o concl) >>
     simp[Abbr `M`] >> metis_tac[inst_create_size_ok_gas_readings]) >>
  `gas_pad orc p d bb t = REPLICATE (LENGTH (gas_pad orc p d bb t)) 0w` by
    (irule gas_pad_zeros >> metis_tac[]) >>
  `create_halt_exempt M targetFn t` suffices_by simp[Abbr `M`] >>
  qpat_x_assum `create_halt_exempt M _ _` mp_tac >>
  simp[create_halt_exempt_def] >>
  disch_then (qx_choose_then `j` assume_tac) >>
  qexists_tac `j` >>
  irule create_halt_run_zero_unpad >>
  conj_tac >- simp[Abbr `M`, lowered_mem_fact_gas_readings,
                   inst_create_size_ok_gas_readings] >>
  qexists_tac `LENGTH (gas_pad orc p d bb t)` >>
  qpat_assum `gas_pad orc p d bb t = _` (fn pad =>
    qpat_assum `create_halt_run M _ _ _ _ _`
      (mp_tac o PURE_ONCE_REWRITE_RULE [pad])) >>
  simp[]
QED

Theorem dft_ctx_replay_gas_wave_witness:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ C'.ctx_global_reserved = C.ctx_global_reserved /\
  o1_ctx_shape C /\
  ctx_labels_bound C vs'.vs_labels /\ o1_initial_state_ok vs' /\
  vs'.vs_fmp = vs'.vs_initial_fmp /\ code_layout_valid vs' /\
  (vs'.vs_call_ctx.cc_static ==>
    !fn inst l. MEM fn C.ctx_functions /\ MEM inst (fn_insts fn) /\
      inst.inst_opcode = CODECOPY /\ MEM (Label l) inst.inst_operands ==>
      l IN FDOM vs'.vs_labels) /\
  (!fuel. gas_res_rel
    (run_context fuel C (vs' with vs_gas_readings := rds))
    (ev_context orc fuel C vs')) /\
  (!fuel. gas_res_rel (run_context fuel C' vs') (ev_context orc fuel C' vs')) /\
  (!p d fn inst t. ev_reachable orc vs' C p d fn inst t ==>
     ?ws. raw_reachable (vs' with vs_gas_readings := rds) C fn inst
              (t with vs_gas_readings := ws)) /\
  (!fn inst t. raw_reachable vs' C' fn inst t ==>
     ?p d. ev_reachable orc vs' C' p d fn inst
              (t with vs_gas_readings := vs'.vs_gas_readings) /\
       gas_ahead_agree orc p d fn t) ==>
  ctx_sim_fuel I D C C' (vs' with vs_gas_readings := rds) vs' /\
  (!fuel fuel' post tpost.
     run_context fuel C (vs' with vs_gas_readings := rds) = Abort Revert_abort post /\
     run_context fuel' C' vs' = Abort Revert_abort tpost ==>
     tpost.vs_returndata = post.vs_returndata) /\
  (dead_wf D ==> ctx_abort_rq D C C' (vs' with vs_gas_readings := rds) vs') /\
  (o1_lowered_inv C (vs' with vs_gas_readings := rds) ==>
     (o1_lowered_inv C' vs' \/
     ((?eom. max_live_eom C' = SOME eom /\
        mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                  lowered_mem_fact eom ctx fn inst s) C' vs') /\
      !fuel. terminates (run_context fuel C (vs' with vs_gas_readings := rds)) ==>
             ?u. run_context fuel C (vs' with vs_gas_readings := rds) = Abort ExHalt_abort u)) \/
     ((?eom. max_live_eom C' = SOME eom /\
       mem_inv (\ctx fn inst s. create_halt_exempt
         (\fn' i u. lowered_mem_fact eom ctx fn' i u /\
           ((?f j w. raw_reachable (vs' with vs_gas_readings := rds) C f j w /\
                     MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j w) \/
            inst_create_size_ok i u)) fn s \/
                              lowered_mem_fact eom ctx fn inst s) C' vs') /\
      !n. terminates (run_context n C (vs' with vs_gas_readings := rds)) ==>
          ?u. run_context n C (vs' with vs_gas_readings := rds) = Abort ExHalt_abort u /\
            (oversized_create_abort C (Abort ExHalt_abort u) \/
             u.vs_outcomes = [] /\ ~u.vs_call_ctx.cc_static /\
             ?fn bb inst. MEM fn C.ctx_functions /\
               lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
               get_instruction bb u.vs_inst_idx = SOME inst /\
               MEM inst.inst_opcode [CREATE; CREATE2])))
Proof
  strip_tac >>
  `C'.ctx_functions = MAP dft_fn C.ctx_functions` by
    metis_tac[dft_ctx_functions_map] >>
  drule dft_ctx_block_ids_distinct >> strip_tac >>
  drule_all o1_ctx_shape_wf_functions >> strip_tac >>
  drule_all dft_ctx_wf_functions >> strip_tac >>
  `!fn inst t. raw_reachable vs' C' fn inst t ==>
     ?p d. ev_reachable orc vs' C' p d fn inst
              (t with vs_gas_readings := vs'.vs_gas_readings)` by metis_tac[] >>
  mp_tac dft_replay_gas_wave_effects >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then strip_assume_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[o1_lowered_inv_def, mem_inv_raw_reachable] >> strip_tac >>
  `max_live_eom C' = SOME eom` by
    gvs[max_live_eom_def, collect_fn_eoms_dft] >>
  `?name fn lbl. C'.ctx_entry = SOME name /\
     lookup_function name C'.ctx_functions = SOME fn /\ fn_entry_label fn = SOME lbl` by
    (simp[lookup_function_map, dft_fn_entry_label] >> metis_tac[]) >>
  `!p d fn inst t. ev_reachable orc vs' C p d fn inst t ==>
     lowered_mem_fact eom C fn inst t` by
    (rpt strip_tac >>
     qpat_assum `!p d fn inst t. ev_reachable _ _ C p d fn inst t ==> _` drule >>
     strip_tac >>
     qpat_x_assum `!fn inst t. raw_reachable _ C fn inst t ==> _` drule >>
     simp[lowered_mem_fact_gas_readings]) >>
  Cases_on `!fn inst t. raw_reachable vs' C' fn inst t ==>
                         lowered_mem_fact eom C' fn inst t`
  >- (disj1_tac >> disj1_tac >> qexists_tac `eom` >>
      simp[lookup_function_map, dft_fn_entry_label]) >>
  Cases_on `vs'.vs_call_ctx.cc_static`
  >- (disj1_tac >> disj2_tac >>
      mp_tac dft_replay_gas_wave_static_memory >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
      simp[mem_inv_raw_reachable, lookup_function_map, dft_fn_entry_label]) >>
  disj2_tac >> conj_tac
  >- (qexists_tac `eom` >> simp[lookup_function_map, dft_fn_entry_label] >>
      rpt gen_tac >> strip_tac >>
      rename1 `raw_reachable vs' C' targetFn inst t` >>
      Cases_on `lowered_mem_fact eom C' targetFn inst t` >> simp[] >>
      qpat_assum `!fn inst t. raw_reachable vs' C' fn inst t ==>
           ?p d. _ /\ gas_ahead_agree orc p d fn t` drule >>
      disch_then (qx_choosel_then [`p`, `d`] strip_assume_tac) >>
      mp_tac (Q.INST [`s` |-> `vs'`] dft_wave_create_exempt) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      simp[]) >>
  qpat_x_assum `~(!fn inst t. raw_reachable _ _ _ _ _ ==> _)` mp_tac >>
  simp[NOT_FORALL_THM] >> strip_tac >>
  rename1 `raw_reachable vs' C' targetFn inst t` >>
  qpat_assum `!fn inst t. raw_reachable vs' C' fn inst t ==> _` drule >>
  disch_then (qx_choosel_then [`p`, `d`] strip_assume_tac) >>
  mp_tac (Q.INST [`t` |-> `t with vs_gas_readings := vs'.vs_gas_readings`]
    dft_replay_source_create_halt) >>
  impl_tac >-
    (PURE_REWRITE_TAC [o1_run_state_ok_def, lowered_mem_fact_gas_readings] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED
