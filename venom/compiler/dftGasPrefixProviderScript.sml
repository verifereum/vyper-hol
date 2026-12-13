(* Uniform all-fillings prefix mask with entry-aligned oracle replay. *)
Theory dftGasPrefixProvider
Ancestors alist[qualified,ignore_grammar] dftHelpers[qualified,ignore_grammar]
  dftPacketClosedRowNative dftPacketEntryReplay
  dftGasOracleKeyReplay dftGasToListReplay dftGasOracleDefs
  dftGasSimSwap dftGasSimLocalBoundary dftGasSimSchedule
  dftGasFromListRestore dftGasFromListReplay dftGasFromListReadings
  dftGasFromListReplayBoundary dftGasFromListTraceDefs dftGasFromListTraceNames
  dftGasFromListTracePrefix[qualified,ignore_grammar]
  dftGasToListTrace dftGasToListAgreement gasOracleReplay
  dftGasToListReachWitness dftGasToListVisitReplay
  dftGasFromListLocator dftGasFromListContextReach
  dftRunRel dftDefs o1PassContract contextRawReachable gasEvents gasCount
  venomExecSemantics venomState venomInst list sorting
  dftGasInvResidualTrace dftGasInvFixedTrace dftGasInvExtraction venomInstProps venomInstProofs stateEquivProofs
  dftBlockSim stateFrame venomEffects dftScheduleOrder
  dftGasInvSSAProbe unitShapeDefs venomWf option
  dftPermSim dftShape dftStructural dftCorrectness passSharedDefs
  dftSsaPreserve[qualified,ignore_grammar]

Definition dft_blocks_gas_prefix_def:
  dft_blocks_gas_prefix <=>
  !fuel C C' fn fn' s.
    LIST_REL (\f g. g = dft_fn f) C.ctx_functions C'.ctx_functions /\
    LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
    o1_ctx_shape C /\ o1_ctx_shape C' /\
    MEM fn C.ctx_functions /\ fn' = dft_fn fn /\
    dft_fn_rel fn fn' /\ strict_dom_vars_defined fn s /\
    fn_reachable fn s.vs_current_bb /\
    ctx_labels_bound C s.vs_labels /\
    ctx_labels_bound C' s.vs_labels /\ ~s.vs_call_ctx.cc_static /\
    terminates (run_blocks fuel C' fn' s) /\
    gas_count_blocks fuel C' fn' s <= LENGTH s.vs_gas_readings
    ==>
    ?raw_slots sites unused.
      LENGTH raw_slots = LENGTH sites /\
      PERM (MAP THE (FILTER IS_SOME raw_slots) ++ unused) s.vs_gas_readings /\
      (!t.
        (?ir. run_blocks fuel C' fn' s = IntRet ir t) ==>
        EVERY IS_SOME raw_slots /\ unused = t.vs_gas_readings) /\
      (!gobs tail.
        LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots gobs ==>
        (?extra.
          sites = gas_events_blocks fuel C fn
            (s with vs_gas_readings := gobs ++ tail) ++ extra) /\
        ((?fuel_src. terminates
          (run_blocks fuel_src C fn (s with vs_gas_readings := gobs ++ tail)))
         ==>
        terminates
          (run_blocks fuel C fn (s with vs_gas_readings := gobs ++ tail)) /\
        dft_res_rel
          (restore_result []
            (run_blocks fuel C fn (s with vs_gas_readings := gobs ++ tail)))
          (restore_result [] (run_blocks fuel C' fn' s)) /\
        (!vs' nm lbl.
          C.ctx_entry = SOME nm /\ C'.ctx_entry = SOME nm /\
          lookup_function nm C.ctx_functions = SOME fn /\
          lookup_function nm C'.ctx_functions = SOME fn' /\
          fn_entry_label fn = SOME lbl /\ fn_entry_label fn' = SOME lbl /\
          s = vs' with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                         vs_inst_idx := 0 |> /\ o1_run_state_ok vs' ==>
          ?orc.
            (!f. gas_res_rel
              (run_context f C (vs' with vs_gas_readings := gobs ++ tail))
              (ev_context orc f C vs')) /\
            (!f. gas_res_rel (run_context f C' vs')
                            (ev_context orc f C' vs')) /\
            (!p d f inst t. ev_reachable orc vs' C p d f inst t ==>
               ?ws. raw_reachable (vs' with vs_gas_readings := gobs ++ tail)
                         C f inst (t with vs_gas_readings := ws)) /\
            (!f inst t. raw_reachable vs' C' f inst t ==>
               ?p d. ev_reachable orc vs' C' p d f inst
                         (t with vs_gas_readings := vs'.vs_gas_readings))) /\
        (!t.
          (?ir. run_blocks fuel C' fn' s = IntRet ir t) ==>
          gas_events_blocks fuel C fn
            (s with vs_gas_readings := gobs ++ tail) = sites /\
          residual_result tail (run_blocks fuel C' fn' s)
            (run_blocks fuel C fn (s with vs_gas_readings := gobs ++ tail))))) /\
      (!gobs tail f_src.
        LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots gobs ==>
        ?extra.
          sites = gas_events_blocks f_src C fn
            (s with vs_gas_readings := gobs ++ tail) ++ extra)
End

Theorem native_trace_oracle_agreement:
  (!p d fuel ctx fn inst s. !orc gs.
    trace_agrees orc
      (((p,d,inst.inst_id),fn,inst,s)::
        dftGasFromListTraceDefs$trace_step p d fuel ctx fn inst s) ==>
    MAP FST (visit_gas ((p,d,inst.inst_id),fn,inst,s) ++
      trace_gas (dftGasFromListTraceDefs$trace_step p d fuel ctx fn inst s)) =
      trace_events (dftGasToListTrace$trace_step orc p d fuel ctx inst (s with vs_gas_readings := gs)) /\
    agrees orc s.vs_gas_readings
      (trace_events (dftGasToListTrace$trace_step orc p d fuel ctx inst (s with vs_gas_readings := gs)))) /\
  (!p d fuel ctx fn bb s. !orc gs.
    trace_agrees orc
      (dftGasFromListTraceDefs$trace_block p d fuel ctx fn bb s) ==>
    MAP FST (trace_gas (dftGasFromListTraceDefs$trace_block p d fuel ctx fn bb s)) =
      trace_events (dftGasToListTrace$trace_block orc p d fuel ctx fn bb (s with vs_gas_readings := gs)) /\
    agrees orc s.vs_gas_readings
      (trace_events (dftGasToListTrace$trace_block orc p d fuel ctx fn bb (s with vs_gas_readings := gs)))) /\
  (!p d fuel ctx fn s. !orc gs.
    trace_agrees orc
      (dftGasFromListTraceDefs$trace_blocks p d fuel ctx fn s) ==>
    MAP FST (trace_gas (dftGasFromListTraceDefs$trace_blocks p d fuel ctx fn s)) =
      trace_events (dftGasToListTrace$trace_blocks orc p d fuel ctx fn (s with vs_gas_readings := gs)) /\
    agrees orc s.vs_gas_readings
      (trace_events (dftGasToListTrace$trace_blocks orc p d fuel ctx fn (s with vs_gas_readings := gs))))
Proof
  ho_match_mp_tac dftGasFromListTraceDefsTheory.trace_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "blocks"
QED

Resume native_trace_oracle_agreement[step]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp[trace_agrees_cons] >> strip_tac >>
  Cases_on `inst.inst_opcode = GAS`
  >- (simp[dftGasFromListTraceDefsTheory.trace_step_gas,
           dftGasToListTraceTheory.trace_step_gas,
           visit_gas_def, trace_events_def, agrees_cons] >>
      Cases_on `s.vs_gas_readings` >> gvs[]) >>
  simp[visit_gas_def, dftGasFromListTraceDefsTheory.trace_step_noninvoke,
       dftGasToListTraceTheory.trace_step_eq, gas_setup_callee] >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (gvs[cj 1 dftGasFromListTraceDefsTheory.trace_defs] >>
      Cases_on `decode_invoke inst` >> gvs[trace_events_def] >>
      rename1 `decode_invoke inst = SOME pair` >> PairCases_on `pair` >>
      Cases_on `lookup_function pair0 ctx.ctx_functions` >> gvs[trace_events_def] >>
      rename1 `lookup_function _ _ = SOME callee` >>
      Cases_on `eval_operands pair1 s` >> gvs[trace_events_def] >>
      rename1 `eval_operands _ _ = SOME args` >>
      Cases_on `setup_callee callee args s` >> gvs[trace_events_def] >>
      metis_tac[gas_setup_callee_readings]) >>
  gvs[trace_events_def, dftGasFromListTraceDefsTheory.trace_step_noninvoke]
QED

Resume native_trace_oracle_agreement[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (once_rewrite_tac[cj 2 dftGasFromListTraceDefsTheory.trace_defs,
                        dftGasToListTraceTheory.trace_block_eq] >>
      simp[trace_events_def]) >>
  rename1 `get_instruction _ _ = SOME inst` >>
  qpat_x_assum `trace_agrees _ _` mp_tac >>
  simp[Once (cj 2 dftGasFromListTraceDefsTheory.trace_defs),
       trace_agrees_cons] >> strip_tac >>
  `restore_rel gs (step_inst fuel ctx inst s)
    (ev_step orc p d fuel ctx inst (s with vs_gas_readings := gs))` by
    (irule (cj 1 dftGasFromListReplayTheory.trace_replay) >>
     qexists_tac `fn` >> simp[trace_agrees_cons]) >>
  `MAP FST (visit_gas ((p,d,inst.inst_id),fn,inst,s) ++
     trace_gas (dftGasFromListTraceDefs$trace_step p d fuel ctx fn inst s)) =
     trace_events (dftGasToListTrace$trace_step orc p d fuel ctx inst
       (s with vs_gas_readings := gs)) /\
   agrees orc s.vs_gas_readings
     (trace_events (dftGasToListTrace$trace_step orc p d fuel ctx inst
       (s with vs_gas_readings := gs)))` by
    (first_x_assum irule >> simp[trace_agrees_cons]) >>
  once_rewrite_tac[cj 2 dftGasFromListTraceDefsTheory.trace_defs,
                   dftGasToListTraceTheory.trace_block_eq] >> simp[] >>
  Cases_on `step_inst fuel ctx inst s` >>
  gvs[restore_rel_cases, trace_events_def, trace_events_append,
      agrees_append, MAP_APPEND, APPEND_ASSOC] >>
  rename1 `step_inst _ _ _ _ = OK t` >>
  Cases_on `is_terminator inst.inst_opcode` >> gvs[trace_events_def] >>
  `t.vs_gas_readings = DROP (gas_count_step fuel ctx inst s) s.vs_gas_readings` by
    (mp_tac (cj 1 gas_count_suffix) >>
     disch_then (qspecl_then [`fuel`, `ctx`, `inst`, `s`] mp_tac) >>
     simp[gas_count_suffix_def]) >>
  `LENGTH (trace_events (dftGasToListTrace$trace_step orc p d fuel ctx inst
     (s with vs_gas_readings := gs))) = gas_count_step fuel ctx inst s` by
    metis_tac[cj 1 trace_gas_lengths, LENGTH_MAP, LENGTH_APPEND] >>
  first_x_assum (qspecl_then [`orc`, `gs`] mp_tac) >> gvs[]
QED

Resume native_trace_oracle_agreement[blocks]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `fuel`
  >- simp[dftGasToListTraceTheory.trace_blocks_zero, trace_events_def] >>
  rename1 `SUC k` >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (once_rewrite_tac[cj 3 dftGasFromListTraceDefsTheory.trace_defs,
                        dftGasToListTraceTheory.trace_blocks_eq] >>
      simp[trace_events_def]) >>
  rename1 `lookup_block _ _ = SOME bb` >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac
    eval_phis_ok_or_error_defs
  >- suspend "blocks_ok" >>
  `restore_rel gs (eval_phis s bb.bb_instructions)
     (eval_phis (s with vs_gas_readings := gs) bb.bb_instructions)` by
    metis_tac[eval_phis_restore] >>
  once_rewrite_tac[cj 3 dftGasFromListTraceDefsTheory.trace_defs,
                   dftGasToListTraceTheory.trace_blocks_eq] >>
  gvs[restore_rel_cases, trace_events_def]
QED

Resume native_trace_oracle_agreement[blocks_ok]:
  `restore_rel gs (eval_phis s bb.bb_instructions)
     (eval_phis (s with vs_gas_readings := gs) bb.bb_instructions)` by
    metis_tac[eval_phis_restore] >>
  gvs[restore_rel_cases] >>
  `s'.vs_gas_readings = s.vs_gas_readings` by
    metis_tac[gas_count_phis_ok] >>
  qpat_x_assum `trace_agrees _ _` mp_tac >>
  simp[Once (cj 3 dftGasFromListTraceDefsTheory.trace_defs),
       trace_agrees_append] >> strip_tac >>
  `restore_rel gs
     (exec_block k ctx bb (s' with vs_inst_idx := phi_prefix_length bb.bb_instructions))
     (ev_block orc p (SUC d) k ctx bb
       (s' with <| vs_inst_idx := phi_prefix_length bb.bb_instructions;
                   vs_gas_readings := gs |>))` by
    (drule (cj 2 dftGasFromListReplayTheory.trace_replay) >>
     disch_then (qspec_then `gs` mp_tac) >> simp[]) >>
  first_x_assum (qspec_then `orc` mp_tac) >>
  disch_then (qspec_then `gs` mp_tac) >> simp[] >> strip_tac >>
  once_rewrite_tac[cj 3 dftGasFromListTraceDefsTheory.trace_defs,
                   dftGasToListTraceTheory.trace_blocks_eq] >> simp[] >>
  Cases_on `exec_block k ctx bb
    (s' with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  gvs[restore_rel_cases, trace_events_def, trace_events_append,
      agrees_append, MAP_APPEND] >>
  rename1 `run_block_non_phis _ _ _ _ = OK t` >>
  Cases_on `t.vs_halted` >> gvs[trace_events_def] >>
  `t.vs_gas_readings = DROP
     (gas_count_block k ctx bb
       (s' with vs_inst_idx := phi_prefix_length bb.bb_instructions))
     s'.vs_gas_readings` by
    (mp_tac (cj 2 gas_count_suffix) >>
     disch_then (qspecl_then [`k`, `ctx`, `bb`,
       `s' with vs_inst_idx := phi_prefix_length bb.bb_instructions`] mp_tac) >>
     simp[gas_count_suffix_def]) >>
  `LENGTH (trace_events (dftGasToListTrace$trace_block orc p (SUC d) k ctx fn bb
      (s' with <| vs_inst_idx := phi_prefix_length bb.bb_instructions;
                  vs_gas_readings := gs |>))) =
    gas_count_block k ctx bb
      (s' with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    metis_tac[cj 2 trace_gas_lengths, LENGTH_MAP] >>
  first_x_assum (qspecl_then [`orc`, `gs`] mp_tac) >> gvs[]
QED

Finalise native_trace_oracle_agreement

Theorem fixed_shared_oracle_replay:
  !C C' orc readings s.
  EVERY wf_function C.ctx_functions /\ EVERY wf_function C'.ctx_functions /\
  (!n. agrees orc readings
    (trace_events (dftGasToListTrace$trace_context orc n C s))) /\
  (!n. trace_agrees orc (dftGasFromListTraceDefs$trace_context n C' s)) ==>
  (!f. gas_res_rel (run_context f C (s with vs_gas_readings := readings))
    (ev_context orc f C s)) /\
  (!f. gas_res_rel (run_context f C' s) (ev_context orc f C' s)) /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t ==>
    ?ws. raw_reachable (s with vs_gas_readings := readings) C fn inst
      (t with vs_gas_readings := ws)) /\
  (!fn inst t. raw_reachable s C' fn inst t ==>
    ?p d. ev_reachable orc s C' p d fn inst
      (t with vs_gas_readings := s.vs_gas_readings))
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (gen_tac >> metis_tac[replay_context, residual_result_gas_rel]) >>
  conj_tac
  >- (gen_tac >> irule trace_context_gas_res >> simp[]) >>
  conj_tac
  >- (rpt strip_tac >> drule_all ev_reachable_trace_witness >>
      strip_tac >> qexists_tac `DROP n readings` >>
      irule replay_context_visit >> metis_tac[]) >>
  rpt strip_tac >> drule_all raw_reachable_trace >> strip_tac >>
  qexistsl_tac [`p`, `d`] >> irule trace_context_reachable >>
  metis_tac[]
QED

Theorem returning_child_packet_exhaustion:
  LENGTH keys = LENGTH g /\ LENGTH sites = LENGTH g /\
  ((?f. terminates (run_blocks f C fn
      (cs with vs_gas_readings := g ++ tail))) ==>
    terminates (run_blocks b C fn (cs with vs_gas_readings := g ++ tail)) /\
    dft_res_rel
      (restore_result [] (run_blocks b C fn (cs with vs_gas_readings := g ++ tail)))
      (restore_result [] target)) /\
  (!v t. target = IntRet v t ==>
    residual_result tail target
      (run_blocks b C fn (cs with vs_gas_readings := g ++ tail))) /\
  (!f. ?k. k <= LENGTH keys /\
    trace_gas (dftGasFromListTraceDefs$trace_blocks p d f C fn
      (cs with vs_gas_readings := g ++ tail)) =
      ZIP (TAKE k keys, TAKE k g)) /\
  (!f. ?extra. sites = gas_events_blocks f C fn
      (cs with vs_gas_readings := g ++ tail) ++ extra) /\
  run_blocks n C fn (cs with vs_gas_readings := g ++ tail) = IntRet ret u ==>
  (?t. target = IntRet ret t) /\
  run_blocks b C fn (cs with vs_gas_readings := g ++ tail) = IntRet ret u /\
  trace_gas (dftGasFromListTraceDefs$trace_blocks p d n C fn
    (cs with vs_gas_readings := g ++ tail)) = ZIP (keys,g) /\
  gas_events_blocks n C fn (cs with vs_gas_readings := g ++ tail) = sites /\
  u.vs_gas_readings = tail
Proof
  strip_tac >>
  `terminates (run_blocks b C fn (cs with vs_gas_readings := g ++ tail)) /\
   dft_res_rel
    (restore_result [] (run_blocks b C fn (cs with vs_gas_readings := g ++ tail)))
    (restore_result [] target)` by
    (first_x_assum irule >> qexists_tac `n` >> simp[passSimulationDefsTheory.terminates_def]) >>
  `run_blocks b C fn (cs with vs_gas_readings := g ++ tail) = IntRet ret u` by
    (mp_tac (cj 3 venomExecProofsTheory.fuel_mono) >>
     disch_then (qspecl_then [`b`, `MAX b n`, `C`, `fn`,
       `cs with vs_gas_readings := g ++ tail`,
       `run_blocks b C fn (cs with vs_gas_readings := g ++ tail)`] mp_tac) >>
     simp[] >>
     `(!e. run_blocks b C fn (cs with vs_gas_readings := g ++ tail) <> Error e)` by
       (Cases_on `run_blocks b C fn (cs with vs_gas_readings := g ++ tail)` >>
        gvs[passSimulationDefsTheory.terminates_def]) >>
     simp[] >> strip_tac >>
     mp_tac (cj 3 venomExecProofsTheory.fuel_mono) >>
     disch_then (qspecl_then [`n`, `MAX b n`, `C`, `fn`,
       `cs with vs_gas_readings := g ++ tail`, `IntRet ret u`] mp_tac) >>
     simp[]) >>
  Cases_on `target` >>
  gvs[restore_result_def, dft_res_rel_def] >>
  fs[residual_result_def, stateEquivTheory.lift_result_def] >>
  qpat_x_assum `!f. ?k. _ /\ trace_gas _ = _`
    (qspec_then `n` strip_assume_tac) >>
  `gas_count_blocks n C fn (cs with vs_gas_readings := g ++ tail) = k` by
    (mp_tac (cj 3 trace_gas_lengths) >>
     disch_then (qspecl_then [`p`, `d`, `n`, `C`, `fn`,
       `cs with vs_gas_readings := g ++ tail`] mp_tac) >>
     simp[LENGTH_ZIP, LENGTH_TAKE]) >>
  `tail = DROP k (g ++ tail)` by
    (mp_tac (cj 3 gas_count_suffix) >>
     disch_then (qspecl_then [`n`, `C`, `fn`,
       `cs with vs_gas_readings := g ++ tail`] mp_tac) >>
     simp[gas_count_suffix_def]) >>
  `k = LENGTH g` by
    (qpat_x_assum `tail = DROP _ _` (mp_tac o Q.AP_TERM `LENGTH`) >>
     simp[LENGTH_DROP] >> decide_tac) >>
  gvs[] >>
  qpat_x_assum `!f. ?extra. _` (qspec_then `n` strip_assume_tac) >>
  `extra = []` by
    (mp_tac (cj 3 gas_events_length) >>
     disch_then (qspecl_then [`n`, `C`, `fn`,
       `cs with vs_gas_readings := g ++ tail`] mp_tac) >>
     simp[] >> strip_tac >> gvs[]) >>
  gvs[TAKE_LENGTH_TOO_LONG]
QED

Theorem ambient_region_mask:
  EVERY R keys ==>
  MAP (ALOOKUP (FILTER (\kw. R (FST kw)) obs)) keys =
  MAP (ALOOKUP obs) keys
Proof
  strip_tac >> irule MAP_CONG >> simp[] >>
  fs[EVERY_MEM] >> rpt strip_tac >>
  `R x` by metis_tac[] >>
  simp[pairTheory.LAMBDA_PROD, alistTheory.ALOOKUP_FILTER]
QED

Theorem native_blocks_gas_region:
  EVERY (\kw. later_region p d (FST kw))
    (trace_gas (dftGasFromListTraceDefs$trace_blocks p d fuel C fn s))
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  `MEM (FST kw) (MAP FST
    (dftGasFromListTraceDefs$trace_blocks p d fuel C fn s))` by
    (irule trace_gas_name_mem >> simp[MEM_MAP] >> metis_tac[]) >>
  gvs[MEM_MAP] >> drule trace_blocks_region >> simp[]
QED

Theorem native_pseudo_fold_preserves_readings[local]:
  !xs s t.
    EVERY (\i. is_pseudo i.inst_opcode) xs /\
    FOLDR (dft_exec_cons b C) OK xs s = OK t ==>
    t.vs_gas_readings = s.vs_gas_readings
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  `h.inst_opcode <> INVOKE /\ h.inst_opcode <> GAS /\
   ~is_terminator h.inst_opcode` by
    (Cases_on `h.inst_opcode` >> gvs[is_pseudo_def, is_terminator_def]) >>
  gvs[dftIndexedExecTheory.dft_exec_cons_def, AllCaseEqs()] >>
  drule_all dftBlockSimTheory.step_inst_ok_non_gas_oracle >> strip_tac >>
  first_x_assum drule >> simp[]
QED

Theorem native_pseudo_phase_readings:
  EVERY (\i. is_pseudo i.inst_opcode) pre /\
  eval_phis s pre = OK u /\
  FOLDR (dft_exec_cons b C) OK (DROP (phi_prefix_length pre) pre)
    (u with vs_inst_idx := phi_prefix_length pre) = OK t ==>
  t.vs_gas_readings = s.vs_gas_readings /\
  !n D W.
    eval_phis (s with vs_gas_readings := W) pre =
      OK (u with vs_gas_readings := W) /\
    FOLDR (dft_exec_cons n D) OK (DROP (phi_prefix_length pre) pre)
      ((u with vs_gas_readings := W) with vs_inst_idx := phi_prefix_length pre) =
      OK (t with vs_gas_readings := W)
Proof
  strip_tac >>
  `EVERY (\i. is_pseudo i.inst_opcode)
    (DROP (phi_prefix_length pre) pre)` by metis_tac[rich_listTheory.EVERY_DROP] >>
  drule_all native_pseudo_fold_preserves_readings >> strip_tac >>
  qspecl_then [`pre`, `s`] mp_tac gas_eval_phis >>
  simp[gas_replay_at_def] >>
  disch_then (qspec_then `s.vs_gas_readings` mp_tac) >>
  simp[stateEquivTheory.lift_result_def] >> strip_tac >>
  simp[] >> rpt gen_tac >> conj_tac
  >- metis_tac[eval_phis_restore, restore_rel_cases] >>
  drule_all dft_packet_pseudo_fold_gas >>
  simp[venom_state_component_equality]
QED

Theorem native_from_block_observations[local]:
  ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\ MEM h bi /\
  from_block bi i /\ h.inst_id = i.inst_id ==>
  step_inst n C h a = step_inst n C i a /\
  is_terminator h.inst_opcode = is_terminator i.inst_opcode /\
  visit_gas ((p,d,h.inst_id),fn,h,a) ++
    trace_gas (dftGasFromListTraceDefs$trace_step p d n C fn h a) =
  visit_gas ((p,d,i.inst_id),fn,i,a) ++
    trace_gas (dftGasFromListTraceDefs$trace_step p d n C fn i a) /\
  gas_events_step n C fn.fn_name h a = gas_events_step n C fn.fn_name i a
Proof
  strip_tac >> fs[from_block_def]
  >- (`h = i` by metis_tac[all_distinct_map_mem_inj] >> simp[]) >>
  rename1 `i = flip_operands original` >>
  `h = original` by
    metis_tac[all_distinct_map_mem_inj, flip_operands_inst_id] >>
  qpat_x_assum `h = original` SUBST_ALL_TAC >>
  `original.inst_opcode <> GAS /\ original.inst_opcode <> INVOKE` by
    (Cases_on `original.inst_opcode` >>
     gvs[is_flippable_def, is_commutative_def, is_comparator_def]) >>
  `(flip_operands original).inst_opcode <> GAS /\
   (flip_operands original).inst_opcode <> INVOKE` by
    metis_tac[flip_operands_special_opcode, MEM] >>
  gvs[flip_operands_step_inst, flip_operands_is_terminator, visit_gas_def,
      dftGasFromListTraceDefsTheory.trace_step_noninvoke, gas_events_step_def]
QED

Theorem native_normalized_suffix_observations[local]:
  !norm scheduled a bn bt.
    ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
    EVERY (\i. MEM i bi) norm /\ EVERY (from_block bi) scheduled /\
    LIST_REL (\h i. h.inst_id = i.inst_id) norm scheduled /\
    DROP a.vs_inst_idx bn.bb_instructions = norm /\
    DROP a.vs_inst_idx bt.bb_instructions = scheduled ==>
    exec_block n C bn a = exec_block n C bt a /\
    trace_gas (dftGasFromListTraceDefs$trace_block p d n C fn bn a) =
    trace_gas (dftGasFromListTraceDefs$trace_block p d n C fn bt a) /\
    gas_events_block n C fn.fn_name bn a = gas_events_block n C fn.fn_name bt a
Proof
  Induct >> Cases_on `scheduled` >> simp[] >> rpt gen_tac >> strip_tac
  >- (gvs[DROP_EQ_NIL] >>
      once_rewrite_tac[exec_block_def, cj 2 dftGasFromListTraceDefsTheory.trace_defs,
                       gas_events_block_def] >> simp[get_instruction_def]) >>
  rename1 `MEM source bi` >> rename1 `from_block bi target` >>
  `a.vs_inst_idx < LENGTH bn.bb_instructions /\
   a.vs_inst_idx < LENGTH bt.bb_instructions` by
    (qpat_x_assum `DROP _ bn.bb_instructions = _`
       (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
     qpat_x_assum `DROP _ bt.bb_instructions = _`
       (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
     simp[LENGTH_DROP]) >>
  `EL a.vs_inst_idx bn.bb_instructions = source /\
   EL a.vs_inst_idx bt.bb_instructions = target /\
   DROP (SUC a.vs_inst_idx) bn.bb_instructions = norm /\
   DROP (SUC a.vs_inst_idx) bt.bb_instructions = t` by
    gvs[rich_listTheory.DROP_CONS_EL] >>
  drule_all native_from_block_observations >>
  disch_then (qspecl_then [`p`, `n`, `fn`, `d`, `a`, `C`] strip_assume_tac) >>
  once_rewrite_tac[exec_block_def, cj 2 dftGasFromListTraceDefsTheory.trace_defs,
                   gas_events_block_def] >>
  simp[get_instruction_def] >>
  Cases_on `step_inst n C target a` >> gs[] >>
  Cases_on `is_terminator target.inst_opcode` >> gs[] >>
  first_x_assum (qspecl_then
    [`t`, `v with vs_inst_idx := SUC a.vs_inst_idx`, `bn`, `bt`] mp_tac) >>
  simp[] >> strip_tac >> gvs[APPEND_ASSOC]
QED

Theorem native_normalized_block_observations:
  !norm scheduled a.
    ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
    EVERY (\i. MEM i bi) norm /\ EVERY (from_block bi) scheduled /\
    LIST_REL (\h i. h.inst_id = i.inst_id) norm scheduled /\
    a.vs_inst_idx = j ==>
    !n C fn p d.
      exec_block n C (bb with bb_instructions := REPLICATE j pad ++ norm) a = exec_block n C (bb
        with bb_instructions := REPLICATE j pad ++ scheduled) a /\
      trace_gas (dftGasFromListTraceDefs$trace_block p d n C fn (bb with bb_instructions :=
        REPLICATE j pad ++ norm) a) =
      trace_gas (dftGasFromListTraceDefs$trace_block p d n C fn (bb with bb_instructions :=
        REPLICATE j pad ++ scheduled) a) /\
      gas_events_block n C fn.fn_name (bb with bb_instructions := REPLICATE j pad ++ norm) a =
        gas_events_block n C fn.fn_name (bb with bb_instructions := REPLICATE j pad ++ scheduled) a
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> simp_tac pure_ss [LET_THM] >>
  irule native_normalized_suffix_observations >>
  qexists_tac `bi` >> simp[DROP_APPEND]
QED

Theorem native_prefix_cut:
  !pre a j.
    a.vs_inst_idx = j /\ EVERY (\i. ~is_terminator i.inst_opcode) pre ==>
    !n C fn p d rest bb pad.
    exec_block n C (bb with bb_instructions := REPLICATE j pad ++ (pre ++ rest)) a = (case (FOLDR
      (dft_exec_cons n C) OK pre a) of OK t => exec_block n C (bb with bb_instructions := REPLICATE
      (j + LENGTH pre) pad ++ rest) t | other => other) /\
    trace_gas (dftGasFromListTraceDefs$trace_block p d n C fn (bb with bb_instructions := REPLICATE
      j pad ++ (pre ++ rest)) a) =
      trace_gas (dftGasFromListTraceDefs$trace_block p d n C fn (bb with bb_instructions :=
        REPLICATE j pad ++ pre) a) ++
      (case (FOLDR (dft_exec_cons n C) OK pre a) of OK t => trace_gas
        (dftGasFromListTraceDefs$trace_block p d n C fn (bb with bb_instructions := REPLICATE (j +
        LENGTH pre) pad ++ rest) t) | _ => []) /\
    gas_events_block n C fn.fn_name (bb with bb_instructions := REPLICATE j pad ++ (pre ++ rest)) a
      = gas_events_block n C fn.fn_name (bb with bb_instructions := REPLICATE j pad ++ pre) a ++
      (case (FOLDR (dft_exec_cons n C) OK pre a) of OK t => gas_events_block n C fn.fn_name (bb with
        bb_instructions := REPLICATE (j + LENGTH pre) pad ++ rest) t | _ => []) /\
    (!t. (FOLDR (dft_exec_cons n C) OK pre a) = OK t ==> t.vs_inst_idx = j + LENGTH pre)
Proof
  Induct >> rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp_tac pure_ss [LET_THM]
  >- (gvs[] >> simp[Once dftGasFromListTraceDefsTheory.trace_defs,
        Once gas_events_block_def, get_instruction_def]) >>
  gvs[EVERY_DEF] >>
  `!xs.
    exec_block n C (bb with bb_instructions := REPLICATE a.vs_inst_idx pad ++ h::xs) a =
      (case step_inst n C h a of OK u => exec_block n C
        (bb with bb_instructions := REPLICATE a.vs_inst_idx pad ++ h::xs)
        (u with vs_inst_idx := SUC a.vs_inst_idx) | other => other) /\
    dftGasFromListTraceDefs$trace_block p d n C fn
      (bb with bb_instructions := REPLICATE a.vs_inst_idx pad ++ h::xs) a =
      ((p,d,h.inst_id),fn,h,a)::(dftGasFromListTraceDefs$trace_step p d n C fn h a ++
        case step_inst n C h a of OK u => dftGasFromListTraceDefs$trace_block p d n C fn
          (bb with bb_instructions := REPLICATE a.vs_inst_idx pad ++ h::xs)
          (u with vs_inst_idx := SUC a.vs_inst_idx) | _ => []) /\
    gas_events_block n C fn.fn_name
      (bb with bb_instructions := REPLICATE a.vs_inst_idx pad ++ h::xs) a =
      gas_events_step n C fn.fn_name h a ++
        (case step_inst n C h a of OK u => gas_events_block n C fn.fn_name
          (bb with bb_instructions := REPLICATE a.vs_inst_idx pad ++ h::xs)
          (u with vs_inst_idx := SUC a.vs_inst_idx) | _ => [])` by
    (gen_tac >> conj_tac
     >- (CONV_TAC (LAND_CONV (REWR_CONV exec_block_def)) >>
         simp[get_instruction_def, EL_APPEND_EQN]) >>
     conj_tac
     >- (CONV_TAC (LAND_CONV (REWR_CONV (cj 2 dftGasFromListTraceDefsTheory.trace_defs))) >>
         simp[get_instruction_def, EL_APPEND_EQN]) >>
     CONV_TAC (LAND_CONV (REWR_CONV gas_events_block_def)) >>
     simp[get_instruction_def, EL_APPEND_EQN]) >>
  simp_tac pure_ss [GSYM APPEND_ASSOC, APPEND] >>
  qpat_x_assum `!xs. exec_block _ _ _ _ = _ /\ _`
    (fn th => rewrite_tac[cj 1 th, cj 2 th, cj 3 th]) >>
  simp[dftIndexedExecTheory.dft_exec_cons_def] >>
  Cases_on `step_inst n C h a` >> simp[] >>
  rename1 `step_inst n C h a = OK u` >>
  `a.vs_inst_idx - SUC a.vs_inst_idx = 0 /\
   SUC a.vs_inst_idx - (a.vs_inst_idx + 1) = 0` by decide_tac >>
  `!xs.
    exec_block n C (bb with bb_instructions := REPLICATE a.vs_inst_idx pad ++ h::xs)
      (u with vs_inst_idx := SUC a.vs_inst_idx) =
    exec_block n C (bb with bb_instructions := REPLICATE (SUC a.vs_inst_idx) pad ++ xs)
      (u with vs_inst_idx := SUC a.vs_inst_idx) /\
    dftGasFromListTraceDefs$trace_block p d n C fn
      (bb with bb_instructions := REPLICATE a.vs_inst_idx pad ++ h::xs)
      (u with vs_inst_idx := SUC a.vs_inst_idx) =
    dftGasFromListTraceDefs$trace_block p d n C fn
      (bb with bb_instructions := REPLICATE (SUC a.vs_inst_idx) pad ++ xs)
      (u with vs_inst_idx := SUC a.vs_inst_idx) /\
    gas_events_block n C fn.fn_name
      (bb with bb_instructions := REPLICATE a.vs_inst_idx pad ++ h::xs)
      (u with vs_inst_idx := SUC a.vs_inst_idx) =
    gas_events_block n C fn.fn_name
      (bb with bb_instructions := REPLICATE (SUC a.vs_inst_idx) pad ++ xs)
      (u with vs_inst_idx := SUC a.vs_inst_idx)` by
    (gen_tac >> conj_tac
     >- (irule venomExecProofsTheory.exec_block_same_suffix >> simp[DROP_APPEND]) >>
     conj_tac
     >- (irule native_trace_block_suffix_cong >> simp[DROP_APPEND]) >>
     irule gas_events_block_suffix_cong >> simp[DROP_APPEND]) >>
  simp_tac pure_ss [GSYM APPEND_ASSOC, APPEND] >>
  qpat_x_assum `!xs. exec_block _ _ _ _ = _ /\ _`
    (fn th => rewrite_tac[cj 1 th, cj 2 th, cj 3 th]) >>
  first_x_assum (qspec_then `u with vs_inst_idx := SUC a.vs_inst_idx` mp_tac) >>
  simp[arithmeticTheory.ADD_CLAUSES] >> disch_then (mp_tac o cj 4) >> metis_tac[]
QED

Theorem native_inventory_root_visit[local]:
  !s. ctx_labels_bound C s.vs_labels /\
    ctx_labels_bound C' s.vs_labels /\ ~s.vs_call_ctx.cc_static /\
    terminates (exec_block b C' bb s) /\
    gas_count_block b C' bb s <= LENGTH s.vs_gas_readings ==>
    !i a. MEM ((p,d,i.inst_id),fn',i,a)
      (dftGasFromListTraceDefs$trace_block p d b C' fn' bb s) ==>
      ctx_labels_bound C a.vs_labels /\ ctx_labels_bound C' a.vs_labels /\
      ~a.vs_call_ctx.cc_static /\ terminates (step_inst b C' i a) /\
      gas_count_step b C' i a <= LENGTH a.vs_gas_readings
Proof
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> disch_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (qpat_x_assum `MEM _ _` mp_tac >>
      simp[Once (cj 2 dftGasFromListTraceDefsTheory.trace_defs)]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  `~MEM ((p,d,i.inst_id),fn',i,a)
      (dftGasFromListTraceDefs$trace_step p d b C' fn' inst s)` by
    (spose_not_then assume_tac >>
     `MEM (p,d,i.inst_id) (MAP FST
        (dftGasFromListTraceDefs$trace_step p d b C' fn' inst s))` by
       (simp[MEM_MAP] >> metis_tac[pairTheory.FST]) >>
     metis_tac[trace_step_not_root]) >>
  qpat_x_assum `MEM _ (dftGasFromListTraceDefs$trace_block _ _ _ _ _ _ _)` mp_tac >>
  simp[Once (cj 2 dftGasFromListTraceDefsTheory.trace_defs), MEM_APPEND] >>
  strip_tac
  >- (gvs[] >> conj_tac
      >- (qpat_x_assum `terminates _` mp_tac >>
          simp[Once run_block_non_phis_def] >>
          Cases_on `step_inst b C' i a` >>
          simp[passSimulationDefsTheory.terminates_def]) >>
      qpat_x_assum `gas_count_block _ _ _ _ <= _` mp_tac >>
      simp[Once gas_count_block_def] >>
      Cases_on `step_inst b C' i a` >> simp[] >>
      Cases_on `is_terminator i.inst_opcode` >> simp[]) >>
  Cases_on `step_inst b C' inst s` >> gvs[] >>
  rename1 `step_inst b C' inst s = OK u` >>
  Cases_on `is_terminator inst.inst_opcode` >> gvs[] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by gvs[get_instruction_def] >>
  `u.vs_gas_readings = DROP (gas_count_step b C' inst s) s.vs_gas_readings` by
    (mp_tac (cj 1 gas_count_suffix) >>
     disch_then (qspecl_then [`b`, `C'`, `inst`, `s`] mp_tac) >>
     simp[gas_count_suffix_def]) >>
  `ctx_labels_bound C u.vs_labels /\ ctx_labels_bound C' u.vs_labels` by
    metis_tac[ctx_labels_bound_step] >>
  `~u.vs_call_ctx.cc_static` by metis_tac[venomExecProofsTheory.step_inst_ok_preserves_call_ctx] >>
  `terminates (exec_block b C' bb (u with vs_inst_idx := SUC s.vs_inst_idx))` by
    (qpat_x_assum `terminates _` mp_tac >> simp[Once run_block_non_phis_def]) >>
  `gas_count_block b C' bb (u with vs_inst_idx := SUC s.vs_inst_idx) <=
     LENGTH u.vs_gas_readings` by
    (qpat_x_assum `gas_count_block b C' bb s <= _` mp_tac >>
     simp[Once gas_count_block_def, LENGTH_DROP]) >>
  first_x_assum (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  simp[] >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  gvs[LENGTH_DROP] >> metis_tac[]
QED

Theorem native_inventory_call_admissible[local]:
  LIST_REL (\f g. g = dft_fn f) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  ctx_labels_bound C t.vs_labels /\ ctx_labels_bound C' t.vs_labels /\
  ~t.vs_call_ctx.cc_static /\ terminates (exec_block b C' bt t) /\
  gas_count_block b C' bt t <= LENGTH t.vs_gas_readings /\
  i.inst_opcode = INVOKE /\
  MEM ((p,d,i.inst_id),fn',i,a)
    (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t) ==>
  ?nm ops args cf cf' cs ct.
    i.inst_opcode = INVOKE /\
    MEM ((p,d,i.inst_id),fn',i,a)
      (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t) /\
    decode_invoke i = SOME (nm,ops) /\
    lookup_function nm C.ctx_functions = SOME cf /\
    lookup_function nm C'.ctx_functions = SOME cf' /\
    MEM cf C.ctx_functions /\ MEM cf' C'.ctx_functions /\
    cf' = dft_fn cf /\ dft_fn_rel cf cf' /\
    eval_operands ops a = SOME args /\
    setup_callee cf args a = SOME cs /\
    setup_callee cf' args a = SOME ct /\ cs = ct /\
    fn_entry_label cf = SOME cs.vs_current_bb /\
    strict_dom_vars_defined cf cs /\ fn_reachable cf cs.vs_current_bb /\
    ctx_labels_bound C cs.vs_labels /\ ctx_labels_bound C' cs.vs_labels /\
    ~cs.vs_call_ctx.cc_static /\ terminates (run_blocks b C' cf' ct) /\
    gas_count_blocks b C' cf' ct <= LENGTH ct.vs_gas_readings
Proof
  strip_tac >>
  `ctx_labels_bound C a.vs_labels /\ ctx_labels_bound C' a.vs_labels /\
   ~a.vs_call_ctx.cc_static /\ terminates (step_inst b C' i a) /\
   gas_count_step b C' i a <= LENGTH a.vs_gas_readings` by
    (irule native_inventory_root_visit >> metis_tac[]) >>
  qpat_x_assum `terminates (step_inst _ _ _ _)` mp_tac >>
  simp[Once step_inst_def] >>
  Cases_on `decode_invoke i` >> simp[passSimulationDefsTheory.terminates_def] >>
  rename1 `decode_invoke i = SOME dec` >> PairCases_on `dec` >>
  Cases_on `lookup_function dec0 C'.ctx_functions` >>
  simp[passSimulationDefsTheory.terminates_def] >>
  rename1 `lookup_function dec0 C'.ctx_functions = SOME cf'` >>
  Cases_on `eval_operands dec1 a` >> simp[passSimulationDefsTheory.terminates_def] >>
  rename1 `eval_operands dec1 a = SOME args` >>
  Cases_on `setup_callee cf' args a` >> simp[passSimulationDefsTheory.terminates_def] >>
  rename1 `setup_callee cf' args a = SOME ct` >>
  strip_tac >>
  `terminates (run_blocks b C' cf' ct)` by
    (Cases_on `run_blocks b C' cf' ct` >> gvs[passSimulationDefsTheory.terminates_def]) >>
  drule dft_fn_rel_lookup_function >>
  disch_then (qspec_then `dec0` mp_tac) >>
  Cases_on `lookup_function dec0 C.ctx_functions` >> simp[] >> strip_tac >>
  rename1 `lookup_function dec0 C.ctx_functions = SOME cf` >>
  `OPTREL (\f g. g = dft_fn f)
    (lookup_function dec0 C.ctx_functions)
    (lookup_function dec0 C'.ctx_functions)` by
    (irule o1PassLiftTheory.list_rel_lookup_function >> simp[] >>
     gen_tac >> simp[dftDefsTheory.dft_fn_def] >> pairarg_tac >> simp[]) >>
  `cf' = dft_fn cf` by gvs[] >>
  `setup_callee cf args a = SOME ct` by
    metis_tac[dft_fn_rel_setup_callee] >>
  `ct.vs_gas_readings = a.vs_gas_readings` by gvs[setup_callee_def] >>
  `gas_count_blocks b C' cf' ct <= LENGTH ct.vs_gas_readings` by
    (gvs[gas_count_step_def]) >>
  qexists_tac `ct` >>
  simp[GSYM passSimulationDefsTheory.terminates_def] >>
  `fn_entry_label cf = SOME ct.vs_current_bb` by metis_tac[dft_setup_callee_entry] >>
  `fn_reachable cf ct.vs_current_bb` by simp[fn_reachable_def] >>
  metis_tac[venomInstTheory.lookup_function_MEM,
    dftGasSimInvariantTheory.ev_setup_callee_dominators,
    ctx_labels_bound_setup_callee, dftGasSimInvariantTheory.ev_setup_callee_nonstatic]
QED

Theorem native_inventory_gas_excludes[local]:
  ~MEM id ids /\
  EVERY (\v. block_region p d ids (FST v)) visits ==>
  FILTER (\kw. frame_below ((d,id)::p) (FST (FST kw)))
    (trace_gas visits) = []
Proof
  simp[FILTER_EQ_NIL, EVERY_MEM] >> rpt strip_tac >>
  `MEM (FST kw) (MAP FST visits)` by
    (irule trace_gas_name_mem >> simp[MEM_MAP] >> metis_tac[]) >>
  gvs[MEM_MAP] >>
  first_x_assum drule >> strip_tac >>
  PairCases_on `y` >> gvs[] >>
  `block_region p d [id] (y0,y1,y2)` by
    (irule below_call_region >> simp[]) >>
  `~block_region p d [id] (y0,y1,y2)` by
    (irule block_regions_disjoint >> qexists_tac `ids` >> simp[]) >>
  metis_tac[]
QED

Theorem native_inventory_root_subtree[local]:
  !s. ALL_DISTINCT (MAP (\i. i.inst_id)
      (DROP s.vs_inst_idx bb.bb_instructions)) ==>
  !i a. MEM ((p,d,i.inst_id),fn',i,a)
    (dftGasFromListTraceDefs$trace_block p d b C' fn' bb s) ==>
  FILTER (\kw. frame_below ((d,i.inst_id)::p) (FST (FST kw)))
    (trace_gas (dftGasFromListTraceDefs$trace_block p d b C' fn' bb s)) =
  trace_gas (dftGasFromListTraceDefs$trace_step p d b C' fn' i a)
Proof
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> disch_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (qpat_x_assum `MEM _ _` mp_tac >>
      simp[Once (cj 2 dftGasFromListTraceDefsTheory.trace_defs)]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  `~MEM ((p,d,i.inst_id),fn',i,a)
      (dftGasFromListTraceDefs$trace_step p d b C' fn' inst s)` by
    (spose_not_then assume_tac >>
     `MEM (p,d,i.inst_id) (MAP FST
        (dftGasFromListTraceDefs$trace_step p d b C' fn' inst s))` by
       (simp[MEM_MAP] >> metis_tac[pairTheory.FST]) >>
     metis_tac[trace_step_not_root]) >>
  drule remaining_ids_step >> strip_tac >> gvs[] >>
  qpat_x_assum `MEM _ (dftGasFromListTraceDefs$trace_block _ _ _ _ _ _ _)` mp_tac >>
  simp[Once (cj 2 dftGasFromListTraceDefsTheory.trace_defs), MEM_APPEND] >>
  strip_tac
  >- (gvs[] >>
      `FILTER (\kw. frame_below ((d,i.inst_id)::p) (FST (FST kw)))
         (trace_gas (dftGasFromListTraceDefs$trace_step p d b C' fn' i a)) =
       trace_gas (dftGasFromListTraceDefs$trace_step p d b C' fn' i a)` by
        (simp[FILTER_EQ_ID, EVERY_MEM] >> rpt strip_tac >>
         `MEM (FST kw) (MAP FST
           (dftGasFromListTraceDefs$trace_step p d b C' fn' i a))` by
           (irule trace_gas_name_mem >> simp[MEM_MAP] >> metis_tac[]) >>
         gvs[MEM_MAP] >>
         mp_tac (cj 1 trace_regions) >> simp[EVERY_MEM] >> metis_tac[]) >>
      CONV_TAC (LAND_CONV (RAND_CONV (RAND_CONV
        (REWR_CONV (cj 2 dftGasFromListTraceDefsTheory.trace_defs))))) >>
      Cases_on `i.inst_opcode = GAS` >>
      simp[FILTER_APPEND_DISTRIB, visit_gas_def, frame_not_below_self] >>
      Cases_on `step_inst b C' i a` >> simp[] >>
      Cases_on `is_terminator i.inst_opcode` >> simp[] >>
      irule native_inventory_gas_excludes >>
      qexists_tac `MAP (\i. i.inst_id) (DROP (SUC a.vs_inst_idx) bb.bb_instructions)` >>
      gvs[] >>
      qspecl_then [`p`, `d`, `b`, `C'`, `fn'`, `bb`,
        `v with vs_inst_idx := SUC a.vs_inst_idx`] mp_tac (cj 2 trace_regions) >>
      simp[]) >>
  Cases_on `step_inst b C' inst s` >> gvs[] >>
  rename1 `step_inst b C' inst s = OK u` >>
  Cases_on `is_terminator inst.inst_opcode` >> gvs[] >>
  `MEM i.inst_id (MAP (\i. i.inst_id)
    (DROP (SUC s.vs_inst_idx) bb.bb_instructions))` by
    (drule trace_block_region >> simp[block_region_def] >>
     strip_tac >> gvs[] >>
     `frame_below ((d,call_id)::p) p` by
       (simp[frame_below_def] >> metis_tac[]) >>
     metis_tac[frame_not_below_self]) >>
  `i.inst_id <> inst.inst_id` by metis_tac[] >>
  `FILTER (\kw. frame_below ((d,i.inst_id)::p) (FST (FST kw)))
     (trace_gas (dftGasFromListTraceDefs$trace_step p d b C' fn' inst s)) = []` by
    (irule native_inventory_gas_excludes >> qexists_tac `[inst.inst_id]` >>
     simp[EVERY_MEM] >> rpt strip_tac >> irule trace_step_region >> metis_tac[]) >>
  CONV_TAC (LAND_CONV (RAND_CONV (RAND_CONV
    (REWR_CONV (cj 2 dftGasFromListTraceDefsTheory.trace_defs))))) >>
  simp[FILTER_APPEND_DISTRIB, visit_gas_def, frame_not_below_self] >>
  Cases_on `inst.inst_opcode = GAS` >> gvs[frame_not_below_self] >>
  qpat_x_assum `!y. _` (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  (impl_tac >- gvs[get_instruction_def]) >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem native_inventory_child_lookup[local]:
  ALL_DISTINCT (MAP (\i. i.inst_id) (DROP t.vs_inst_idx bt.bb_instructions)) /\
  MEM ((p,d,i.inst_id),fn',i,a)
    (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t) /\
  i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\
  lookup_function nm C'.ctx_functions = SOME cf' /\
  eval_operands ops a = SOME args /\ setup_callee cf' args a = SOME ct /\
  EVERY (later_region ((d,i.inst_id)::p) d) keys ==>
  MAP (ALOOKUP (trace_gas (dftGasFromListTraceDefs$trace_blocks
    ((d,i.inst_id)::p) d b C' cf' ct))) keys =
  MAP (ALOOKUP (trace_gas
    (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t))) keys
Proof
  strip_tac >>
  `FILTER (\kw. frame_below ((d,i.inst_id)::p) (FST (FST kw)))
    (trace_gas (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t)) =
    trace_gas (dftGasFromListTraceDefs$trace_blocks ((d,i.inst_id)::p) d b C' cf' ct)` by
    (drule_all native_inventory_root_subtree >>
     drule_all dftGasFromListTraceDefsTheory.trace_step_invoke >> simp[]) >>
  pop_assum (SUBST1_TAC o SYM) >> ho_match_mp_tac ambient_region_mask >>
  gvs[EVERY_MEM] >> rpt strip_tac >> first_x_assum drule >>
  rename1 `later_region _ _ key` >> PairCases_on `key` >>
  simp[] >> metis_tac[later_region_frame]
QED

Theorem native_inventory_suffix_distinct[local]:
  !s. EVERY (\f. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
      f.fn_blocks) ctx.ctx_functions /\
    ALL_DISTINCT (MAP (\i. i.inst_id) (DROP s.vs_inst_idx bb.bb_instructions)) ==>
    ALL_DISTINCT (MAP FST
      (dftGasFromListTraceDefs$trace_block p d fuel ctx fn bb s))
Proof
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- simp[Once (cj 2 dftGasFromListTraceDefsTheory.trace_defs)] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  drule remaining_ids_step >> strip_tac >> gvs[] >>
  `ALL_DISTINCT (MAP FST
    (dftGasFromListTraceDefs$trace_step p d fuel ctx fn inst s))` by
    metis_tac[cj 1 trace_names_distinct] >>
  simp[Once (cj 2 dftGasFromListTraceDefsTheory.trace_defs), MAP_APPEND,
       ALL_DISTINCT_APPEND] >>
  conj_tac
  >- (simp[trace_step_not_root] >>
      Cases_on `step_inst fuel ctx inst s` >> simp[] >>
      Cases_on `is_terminator inst.inst_opcode` >> simp[] >>
      irule trace_block_excludes >> simp[]) >>
  Cases_on `step_inst fuel ctx inst s` >> simp[] >>
  rename1 `step_inst fuel ctx inst s = OK t` >>
  Cases_on `is_terminator inst.inst_opcode` >> simp[] >>
  `ALL_DISTINCT (MAP FST (dftGasFromListTraceDefs$trace_block p d fuel ctx fn bb
    (t with vs_inst_idx := SUC s.vs_inst_idx)))` by
    (qpat_x_assum `!y. _` (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
     (impl_tac >- gvs[get_instruction_def]) >>
     disch_then (qspec_then `t with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >> simp[]) >>
  simp[] >> rpt strip_tac >>
  `~MEM inst.inst_id (MAP (\i. i.inst_id)
    (DROP (t with vs_inst_idx := SUC s.vs_inst_idx).vs_inst_idx bb.bb_instructions))` by simp[] >>
  drule trace_step_block_disjoint >> metis_tac[]
QED

Theorem native_lookup_fill_subtrace_agreement:
  !obs keys vals target source.
    ALL_DISTINCT (MAP FST obs) ==>
    (EVERY (\kw. MEM kw obs) (trace_gas target) ==>
      trace_agrees
        (\key. case ALOOKUP (obs ++ ZIP (keys,vals)) key of
          NONE => 0w | SOME w => w) target) /\
    (ALL_DISTINCT keys /\ LENGTH keys = LENGTH vals /\
     LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
       (MAP (ALOOKUP obs) keys) vals /\
     EVERY (\kw. MEM kw (ZIP (keys,vals))) (trace_gas source) ==>
      trace_agrees
        (\key. case ALOOKUP (obs ++ ZIP (keys,vals)) key of
          NONE => 0w | SOME w => w) source)
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (simp[trace_agrees_def, EVERY_MEM] >> strip_tac >>
      qx_gen_tac `kw` >> Cases_on `kw` >> simp[] >> strip_tac >>
      rename1 `MEM (key,w) (trace_gas target)` >>
      `MEM (key,w) obs` by metis_tac[] >>
      `ALOOKUP obs key = SOME w` by
        metis_tac[alistTheory.ALOOKUP_ALL_DISTINCT_MEM] >>
      simp[alistTheory.ALOOKUP_APPEND]) >>
  strip_tac >>
  `EVERY (\(key,w). ALOOKUP obs key = NONE \/ ALOOKUP obs key = SOME w)
     (ZIP (keys,vals))` by
    (gvs[LIST_REL_MAP1, LIST_REL_EVERY_ZIP, combinTheory.o_DEF]) >>
  `ALL_DISTINCT (MAP FST (ZIP (keys,vals)))` by simp[MAP_ZIP] >>
  fs[EVERY_MEM] >> simp[trace_agrees_def, EVERY_MEM] >>
  qx_gen_tac `kw` >> Cases_on `kw` >> simp[] >> strip_tac >>
  rename1 `MEM (key,w) (trace_gas source)` >>
  `MEM (key,w) (ZIP (keys,vals))` by metis_tac[] >>
  `ALOOKUP (ZIP (keys,vals)) key = SOME w` by
    metis_tac[alistTheory.ALOOKUP_ALL_DISTINCT_MEM] >>
  qpat_x_assum `!kw. MEM kw (ZIP _) ==> _`
    (qspec_then `(key,w)` mp_tac) >> simp[] >> strip_tac >>
  simp[alistTheory.ALOOKUP_APPEND]
QED

Theorem native_inventory_child_agreement:
  ctx_inst_ids_distinct C' /\
  ALL_DISTINCT (MAP (\i. i.inst_id) (DROP t.vs_inst_idx bt.bb_instructions)) /\
  MEM ((p,d,i.inst_id),fn',i,a)
    (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t) /\
  i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\
  lookup_function nm C'.ctx_functions = SOME cf' /\
  eval_operands ops a = SOME args /\ setup_callee cf' args a = SOME ct ==>
  ALL_DISTINCT (MAP FST (trace_gas (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t))) /\
     EVERY (\kw. MEM kw (trace_gas (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t)))
       (trace_gas (dftGasFromListTraceDefs$trace_blocks ((d,i.inst_id)::p) d b C' cf' ct)) /\
     trace_agrees
       (\key. case ALOOKUP ((trace_gas (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t)) ++
         ZIP (keys,vals)) key of
         NONE => 0w | SOME w => w) (dftGasFromListTraceDefs$trace_blocks ((d,i.inst_id)::p) d b C'
           cf' ct)
Proof
  strip_tac >> simp_tac pure_ss [LET_THM] >>
  qmatch_goalsub_abbrev_tac `ALL_DISTINCT (MAP FST obs)` >>
  qmatch_goalsub_abbrev_tac `trace_gas child` >>
  conj_asm1_tac
  >- (simp_tac pure_ss [Abbr `obs`] >> irule trace_gas_names_distinct >>
      irule native_inventory_suffix_distinct >> simp[] >>
      qpat_x_assum `ctx_inst_ids_distinct C'` mp_tac >>
      simp_tac bool_ss [ctx_inst_ids_distinct_def] >> strip_tac >>
      simp[EVERY_MEM] >> rpt strip_tac >>
      drule_all venomWfPropsTheory.all_distinct_flat_map_member >>
      BETA_TAC >> strip_tac >>
      drule_all venomWfPropsTheory.all_distinct_flat_map_member >> simp[]) >>
  conj_asm1_tac
  >- (`FILTER (\kw. frame_below ((d,i.inst_id)::p) (FST (FST kw))) obs =
       trace_gas child` by
        (simp_tac pure_ss [Abbr `obs`, Abbr `child`] >>
         drule_all native_inventory_root_subtree >>
         drule_all dftGasFromListTraceDefsTheory.trace_step_invoke >> simp[]) >>
      pop_assum (SUBST1_TAC o SYM) >> simp[EVERY_MEM, MEM_FILTER]) >>
  irule (cj 1 native_lookup_fill_subtrace_agreement) >> simp[]
QED

Theorem native_inventory_lookup_rows[local]:
  !keys obs. ALL_DISTINCT keys /\ ALL_DISTINCT (MAP FST obs) ==>
  PERM
    (MAP (\k. (k,THE (ALOOKUP obs k)))
      (FILTER (\k. IS_SOME (ALOOKUP obs k)) keys))
    (FILTER (\kw. MEM (FST kw) keys) obs)
Proof
  rpt gen_tac >> strip_tac >>
  `ALL_DISTINCT (MAP (\k. (k,THE (ALOOKUP obs k)))
      (FILTER (\k. IS_SOME (ALOOKUP obs k)) keys))` by
    (irule ALL_DISTINCT_MAP_INJ >> simp[FILTER_ALL_DISTINCT]) >>
  `ALL_DISTINCT (FILTER (\kw. MEM (FST kw) keys) obs)` by
    (irule FILTER_ALL_DISTINCT >> metis_tac[listTheory.ALL_DISTINCT_MAP]) >>
  irule PERM_ALL_DISTINCT >> simp[] >>
  Cases >> simp[MEM_MAP, MEM_FILTER] >>
  eq_tac
  >- (rpt strip_tac >> gvs[] >>
      Cases_on `ALOOKUP obs q` >> gvs[] >>
      metis_tac[alistTheory.ALOOKUP_MEM]) >>
  strip_tac >> drule_all alistTheory.ALOOKUP_ALL_DISTINCT_MEM >> simp[]
QED

Theorem native_inventory_lookup_values[local]:
  !keys obs.
    MAP THE (FILTER IS_SOME (MAP (ALOOKUP obs) keys)) =
    MAP (\k. THE (ALOOKUP obs k))
      (FILTER (\k. IS_SOME (ALOOKUP obs k)) keys)
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `ALOOKUP obs h` >> simp[]
QED

Theorem native_inventory_lookup_partition[local]:
  ALL_DISTINCT keys /\ ALL_DISTINCT (MAP FST obs) ==>
  PERM
    (MAP THE (FILTER IS_SOME (MAP (ALOOKUP obs) keys)) ++
      MAP SND (FILTER (\kw. ~MEM (FST kw) keys) obs))
    (MAP SND obs)
Proof
  strip_tac >>
  qspecl_then [`keys`, `obs`] mp_tac native_inventory_lookup_rows >>
  simp[] >> disch_then (mp_tac o MATCH_MP PERM_MAP) >>
  disch_then (qspec_then `SND` mp_tac) >>
  simp[MAP_MAP_o, combinTheory.o_DEF, GSYM native_inventory_lookup_values] >>
  strip_tac >>
  irule PERM_TRANS >>
  qexists_tac `MAP SND (FILTER (\kw. MEM (FST kw) keys) obs) ++
    MAP SND (FILTER (\kw. ~MEM (FST kw) keys) obs)` >>
  conj_tac >- simp[PERM_APPEND_IFF] >>
  rewrite_tac[GSYM MAP_APPEND] >> irule PERM_MAP >>
  qspecl_then [`\kw. MEM (FST kw) keys`, `obs`] mp_tac PERM_SPLIT >>
  simp[combinTheory.o_DEF, PERM_SYM]
QED

Theorem native_inventory_return_saturation[local]:
  ALL_DISTINCT keys /\ ALL_DISTINCT (MAP FST obs) /\
  PERM (MAP THE (FILTER IS_SOME (MAP (ALOOKUP obs) keys)) ++ residual) input /\
  residual = DROP (LENGTH obs) input /\ LENGTH obs <= LENGTH input ==>
  FILTER (\kw. ~MEM (FST kw) keys) obs = []
Proof
  strip_tac >>
  `PERM (MAP THE (FILTER IS_SOME (MAP (ALOOKUP obs) keys)) ++
      MAP SND (FILTER (\kw. ~MEM (FST kw) keys) obs)) (MAP SND obs)` by
    (irule native_inventory_lookup_partition >> simp[]) >>
  pop_assum (assume_tac o MATCH_MP PERM_LENGTH) >>
  qpat_x_assum `PERM _ input` (assume_tac o MATCH_MP PERM_LENGTH) >>
  gvs[LENGTH_APPEND, LENGTH_MAP, LENGTH_DROP] >>
  `LENGTH (FILTER (\kw. ~MEM (FST kw) keys) obs) = 0` by decide_tac >>
  metis_tac[LENGTH_NIL]
QED

Theorem native_selected_operands[local]:
  wf_ssa fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  dft_remaining_inv fn bb (pre ++ z::post) s /\
  EVERY (\x. ~dft_must_order x z) pre /\
  ~is_terminator z.inst_opcode /\ z.inst_opcode <> INVOKE /\
  z.inst_opcode <> CODECOPY ==>
  !op. MEM op z.inst_operands ==> IS_SOME (eval_operand op s)
Proof
  strip_tac >> Cases_on `pre = []`
  >- (gvs[] >> metis_tac[inv_remaining_head_operands]) >>
  drule_all dft_remaining_inv_ready >> strip_tac >>
  Cases >> simp[eval_operand_def, lookup_var_def,
    finite_mapTheory.FLOOKUP_DEF] >> metis_tac[]
QED

Theorem native_bubbles_perm[local]:
  !src dst. dft_head_bubbles A src dst ==> PERM src dst
Proof
  ho_match_mp_tac dft_head_bubbles_ind >> simp[] >>
  rpt strip_tac >> (simp[sortingTheory.PERM_FUN_APPEND_CONS])
QED

Theorem native_bubbles_inversion[local]:
  !src dst. dft_head_bubbles R src dst ==>
    ALL_DISTINCT src ==>
    !x z. id_before src x z /\ id_before dst z x ==> R x z
Proof
  ho_match_mp_tac dft_head_bubbles_strongind >> conj_tac
  >- simp[id_before_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `dft_head_bubbles R (pre ++ post) rest` >>
  `PERM (pre ++ post) rest` by metis_tac[native_bubbles_perm] >>
  `ALL_DISTINCT (pre ++ post) /\ ~MEM y pre /\ ~MEM y post` by
    (gvs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  Cases_on `z = y`
  >- (gvs[dftSsaPreserveTheory.id_before_append, id_before_cons,
          EVERY_MEM] >> metis_tac[id_before_mem]) >>
  `~MEM y rest` by metis_tac[PERM_MEM_EQ, MEM_APPEND] >>
  `x <> y` by
    (gvs[id_before_cons] >> metis_tac[id_before_mem]) >>
  first_x_assum irule >> simp[] >>
  gvs[dftSsaPreserveTheory.id_before_append, id_before_cons] >>
  metis_tac[]
QED

Theorem native_bubbles_filter[local]:
  (!x y. A x y ==> ~(P x /\ P y)) ==>
  !src dst. dft_head_bubbles A src dst ==> FILTER P src = FILTER P dst
Proof
  strip_tac >> ho_match_mp_tac dft_head_bubbles_ind >> simp[] >>
  rpt strip_tac >> Cases_on `P y` >> gvs[FILTER_APPEND_DISTRIB] >>
  `FILTER P pre = []` by
    (simp[FILTER_EQ_NIL, EVERY_MEM] >> fs[EVERY_MEM] >> metis_tac[]) >> gvs[]
QED

Theorem native_bubbles_prefix_remaining[local]:
  !done todo rest s t.
    wf_function fn /\ EVERY inst_wf bb.bb_instructions /\
    dft_remaining_inv fn bb todo s /\ ~s.vs_call_ctx.cc_static /\
    dft_head_bubbles A todo (done ++ rest) /\
    EVERY (\i. ~is_terminator i.inst_opcode) done /\
    FOLDR (dft_exec_cons b C) OK done s = OK t ==>
    ?residual. dft_remaining_inv fn bb residual t /\
      ~t.vs_call_ctx.cc_static /\ dft_head_bubbles A residual rest
Proof
  Induct >- (simp[] >> metis_tac[]) >>
  rpt gen_tac >> simp[] >> strip_tac >>
  qpat_x_assum `dft_head_bubbles _ _ _` mp_tac >>
  simp[Once dft_head_bubbles_cases] >> strip_tac >> gvs[] >>
  gvs[dftIndexedExecTheory.dft_exec_cons_def, AllCaseEqs()] >>
  rename1 `step_inst b C h s = OK u` >>
  `dft_remaining_inv fn bb (pre ++ post)
     (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule dft_remaining_inv_step >> simp[] >>
     qexistsl_tac [`C`, `b`, `h`] >> simp[] >>
     qpat_x_assum `dft_remaining_inv fn bb _ s` mp_tac >>
     pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  `~u.vs_call_ctx.cc_static` by
    metis_tac[venomInstProofsTheory.step_preserves_call_ctx] >>
  first_x_assum (qspecl_then [`pre ++ post`, `rest`,
    `u with vs_inst_idx := SUC s.vs_inst_idx`, `t`] mp_tac) >> simp[]
QED

Theorem native_selected_maximal_cut:
  !P n C s. ?A rest q.
    P = A ++ rest /\
    EVERY (\i. ~is_terminator i.inst_opcode) A /\
    FOLDR (dft_exec_cons n C) OK A s = OK q /\
    (rest = [] \/ ?i more. rest = i::more /\
       (is_terminator i.inst_opcode \/ ~(?u. step_inst n C i q = OK u)))
Proof
  Induct >> rpt gen_tac
  >- (qexistsl_tac [`[]`, `[]`, `s`] >> simp[]) >>
  Cases_on `is_terminator h.inst_opcode \/ ~(?u. step_inst n C h s = OK u)`
  >- (qexistsl_tac [`[]`, `h::P`, `s`] >> gvs[]) >>
  gvs[] >>
  rename1 `step_inst n C h s = OK u` >>
  qpat_x_assum `!n C s. _` (qspecl_then
    [`n`, `C`, `u with vs_inst_idx := SUC s.vs_inst_idx`] mp_tac) >>
  strip_tac >>
  qexistsl_tac [`h::A`, `rest`, `q`] >>
  simp[dftIndexedExecTheory.dft_exec_cons_def]
QED

Theorem native_suffix_stopping_decomposition:
  !xs b C t. terminates (dft_exec_suffix b C xs t) ==>
  ?done z later tz.
    xs = done ++ z::later /\
    EVERY (\i. ~is_terminator i.inst_opcode) done /\
    FOLDR (dft_exec_cons b C) OK done t = OK tz /\
    tz.vs_inst_idx = t.vs_inst_idx + LENGTH done /\
    dft_exec_suffix b C xs t = dft_exec_suffix b C [z] tz /\
    (is_terminator z.inst_opcode \/ ~(?u. step_inst b C z tz = OK u))
Proof
  Induct >> rpt gen_tac
  >- simp[dftIndexedExecTheory.dft_exec_suffix_def, passSimulationDefsTheory.terminates_def] >>
  strip_tac >>
  Cases_on `is_terminator h.inst_opcode \/ ~(?u. step_inst b C h t = OK u)`
  >- (qexistsl_tac [`[]`, `h`, `xs`, `t`] >> simp[] >>
      Cases_on `step_inst b C h t` >>
      gvs[dftIndexedExecTheory.dft_exec_suffix_def]) >>
  gvs[] >>
  rename1 `step_inst b C h t = OK u` >>
  qpat_x_assum `!b C t. _` (qspecl_then
    [`b`, `C`, `u with vs_inst_idx := SUC t.vs_inst_idx`] mp_tac) >>
  impl_tac
  >- gvs[dftIndexedExecTheory.dft_exec_suffix_def] >>
  strip_tac >>
  qexistsl_tac [`h::done`, `z`, `later`, `tz`] >>
  gvs[dftIndexedExecTheory.dft_exec_cons_def] >>
  simp[Once dftIndexedExecTheory.dft_exec_suffix_def] >>
  decide_tac
QED

Theorem native_remaining_frontier_cut[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\ dft_remaining_inv fn bb todo t /\
  PERM todo (done ++ z::later) /\
  FILTER (\i. i.inst_opcode = INVOKE \/ i = z) todo =
    FILTER (\i. i.inst_opcode = INVOKE \/ i = z) (done ++ z::later) ==>
  ?before after. todo = before ++ z::after /\
    EVERY (\i. ~is_terminator i.inst_opcode) before /\
    FILTER (\i. i.inst_opcode = INVOKE) (before ++ [z]) =
      FILTER (\i. i.inst_opcode = INVOKE) (done ++ [z]) /\
    (is_terminator z.inst_opcode ==> after = [])
Proof
  strip_tac >>
  `MEM z todo` by metis_tac[sortingTheory.PERM_MEM_EQ, MEM_APPEND, MEM] >>
  `?before after. todo = before ++ z::after` by metis_tac[MEM_SPLIT] >>
  pop_assum strip_assume_tac >>
  `ALL_DISTINCT todo` by
    (qpat_x_assum `dft_remaining_inv fn bb todo t` mp_tac >>
     simp[dft_remaining_inv_def]) >>
  `ALL_DISTINCT (before ++ z::after) /\
   ALL_DISTINCT (done ++ z::later)` by
    metis_tac[sortingTheory.ALL_DISTINCT_PERM] >>
  `~MEM z before /\ ~MEM z after /\ ~MEM z done` by
    (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `FILTER (\i. i.inst_opcode = INVOKE \/ i = z) before =
   FILTER (\i. i.inst_opcode = INVOKE \/ i = z) done` by
    (qpat_x_assum `FILTER _ todo = _` mp_tac >>
     simp[FILTER_APPEND_DISTRIB] >> strip_tac >>
     drule MEM_APPEND_lemma >> simp[MEM_FILTER]) >>
  `FILTER (\i. i.inst_opcode = INVOKE) before =
   FILTER (\i. i.inst_opcode = INVOKE) done` by
    (qpat_x_assum `FILTER _ before = FILTER _ done`
       (mp_tac o Q.AP_TERM `FILTER (\i. i.inst_opcode = INVOKE)`) >>
     simp[rich_listTheory.FILTER_FILTER, SF CONJ_ss]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) before` by
    (simp[EVERY_MEM] >> gen_tac >> disch_tac >>
     `id_before todo i z` by
       (simp[] >> irule id_before_append_member >> simp[]) >>
     irule dft_wf_order_nonterminator >>
     qexistsl_tac [`bb`, `fn`, `z`] >>
     fs[dft_remaining_inv_def, EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
  qexistsl_tac [`before`, `after`] >> simp[FILTER_APPEND_DISTRIB] >>
  disch_tac >>
  `MEM z bb.bb_instructions /\
   (!x. MEM x after ==>
      id_before (MAP (\i. i.inst_id) bb.bb_instructions) z.inst_id x.inst_id)` by
    (qpat_x_assum `dft_remaining_inv fn bb todo t` mp_tac >>
     simp[] >> metis_tac[dft_remaining_inv_head_order]) >>
  Cases_on `after` >> simp[] >>
  metis_tac[dft_wf_order_nonterminator, MEM]
QED

Theorem native_step_root_calls_nil[local]:
  FILTER (\(e,f,i,a). e = (p,d,i.inst_id) /\ i.inst_opcode = INVOKE)
    (dftGasFromListTraceDefs$trace_step p d b C fn inst s) = []
Proof
  simp[FILTER_EQ_NIL, EVERY_MEM, pairTheory.FORALL_PROD] >>
  rpt strip_tac >> rename1 `MEM ((p,d,call.inst_id),owner,call,a) _` >>
  `MEM (p,d,call.inst_id) (MAP FST
    (dftGasFromListTraceDefs$trace_step p d b C fn inst s))` by
    (simp[MEM_MAP] >> metis_tac[pairTheory.FST]) >>
  metis_tac[trace_step_not_root]
QED

Theorem native_from_block_calls[local]:
  ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\ MEM h bi /\
  from_block bi i /\ h.inst_id = i.inst_id ==>
  FILTER (\i. i.inst_opcode = INVOKE) [h] =
    FILTER (\i. i.inst_opcode = INVOKE) [i]
Proof
  strip_tac >> fs[from_block_def]
  >- (`h = i` by metis_tac[all_distinct_map_mem_inj] >> simp[]) >>
  rename1 `i = flip_operands original` >>
  `h = original` by
    metis_tac[all_distinct_map_mem_inj, flip_operands_inst_id] >>
  `original.inst_opcode <> INVOKE` by
    (Cases_on `original.inst_opcode` >>
     gvs[is_flippable_def, is_commutative_def, is_comparator_def]) >>
  `(flip_operands original).inst_opcode <> INVOKE` by
    metis_tac[flip_operands_special_opcode, MEM] >>
  simp[]
QED

Theorem native_frontier_suffix_root_calls[local]:
  !done t body tz.
  ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
  EVERY (\i. MEM i bi) (done ++ z::later) /\
  EVERY (from_block bi) body /\
  LIST_REL (\h i. h.inst_id = i.inst_id) (done ++ z::later) body /\
  DROP t.vs_inst_idx bt.bb_instructions = body /\
  EVERY (\i. ~is_terminator i.inst_opcode) done /\
  FOLDR (dft_exec_cons b C') OK done t = OK tz /\
  (is_terminator z.inst_opcode \/ ~(?u. step_inst b C' z tz = OK u)) ==>
  MAP FST (MAP (\(e,f,i,a). (i,a))
    (FILTER (\(e,f,i,a). e = (p,d,i.inst_id) /\ i.inst_opcode = INVOKE)
      (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t))) =
    FILTER (\i. i.inst_opcode = INVOKE) (done ++ [z])
Proof
  Induct >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS)
  >- suspend "stop"
  >> suspend "next"
QED

Resume native_frontier_suffix_root_calls[stop]:
  rename1 `LIST_REL _ _ actual_body` >>
  Cases_on `actual_body` >> gvs[] >>
  rename1 `from_block bi actual` >>
  rename1 `DROP a.vs_inst_idx bt.bb_instructions = _` >>
  `a.vs_inst_idx < LENGTH bt.bb_instructions` by
    (qpat_x_assum `DROP _ _ = _`
       (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
     simp[LENGTH_DROP]) >>
  `EL a.vs_inst_idx bt.bb_instructions = actual` by
    gvs[rich_listTheory.DROP_CONS_EL] >>
  drule_all native_from_block_observations >>
  disch_then (qspecl_then [`p`, `b`, `fn'`, `d`, `a`, `C'`] strip_assume_tac) >>
  drule_all native_from_block_calls >> disch_tac >>
  once_rewrite_tac[cj 2 dftGasFromListTraceDefsTheory.trace_defs] >>
  simp[get_instruction_def] >>
  Cases_on `step_inst b C' actual a` >> gs[] >>
  Cases_on `actual.inst_opcode = INVOKE` >>
  gs[native_step_root_calls_nil]
QED

Resume native_frontier_suffix_root_calls[next]:
  rename1 `LIST_REL _ _ actual_body` >>
  Cases_on `actual_body` >> fs[] >>
  rename1 `~is_terminator source.inst_opcode` >>
  rename1 `from_block bi actual` >>
  `t.vs_inst_idx < LENGTH bt.bb_instructions` by
    (qpat_x_assum `DROP _ _ = _`
       (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
     simp[LENGTH_DROP]) >>
  `EL t.vs_inst_idx bt.bb_instructions = actual /\
   DROP (SUC t.vs_inst_idx) bt.bb_instructions = t'` by
    gvs[rich_listTheory.DROP_CONS_EL] >>
  drule_all native_from_block_observations >>
  disch_then (qspecl_then [`p`, `b`, `fn'`, `d`, `t`, `C'`] strip_assume_tac) >>
  drule_all native_from_block_calls >> disch_tac >>
  qpat_x_assum `dft_exec_cons _ _ _ _ _ = _` mp_tac >>
  Cases_on `step_inst b C' actual t` >>
  gs[dftIndexedExecTheory.dft_exec_cons_def] >> strip_tac >>
  rename1 `step_inst b C' actual t = OK mid` >>
  first_x_assum (qspecl_then
    [`mid with vs_inst_idx := SUC t.vs_inst_idx`, `tz`] mp_tac) >>
  (impl_tac >-
    (simp[] >> qpat_x_assum `LIST_REL _ _ _` mp_tac >>
     pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[])) >> disch_tac >>
  once_rewrite_tac[cj 2 dftGasFromListTraceDefsTheory.trace_defs] >>
  simp[get_instruction_def] >>
  Cases_on `actual.inst_opcode = INVOKE` >>
  gs[FILTER_APPEND_DISTRIB, native_step_root_calls_nil] >>
  Cases_on `source.inst_opcode = INVOKE` >> gs[]
QED

Finalise native_frontier_suffix_root_calls[local]

Theorem native_frontier_root_calls:
  !body.
  ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
  EVERY (\i. MEM i bi) (done ++ z::later) /\
  EVERY (from_block bi) body /\
  LIST_REL (\h i. h.inst_id = i.inst_id) (done ++ z::later) body /\
  bt = bb with bb_instructions := REPLICATE j pad ++ body /\
  t.vs_inst_idx = j /\
  EVERY (\i. ~is_terminator i.inst_opcode) done /\
  FOLDR (dft_exec_cons b C') OK done t = OK tz /\
  (is_terminator z.inst_opcode \/ ~(?u. step_inst b C' z tz = OK u)) /\
  FILTER (\i. i.inst_opcode = INVOKE) (before ++ [z]) =
    FILTER (\i. i.inst_opcode = INVOKE) (done ++ [z]) ==>
  MAP FST (MAP (\(e,f,i,a). (i,a))
    (FILTER (\(e,f,i,a). e = (p,d,i.inst_id) /\ i.inst_opcode = INVOKE)
      (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t))) =
    FILTER (\i. i.inst_opcode = INVOKE) (before ++ [z])
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `LIST_REL _ _ actual_body` >>
  `DROP t.vs_inst_idx bt.bb_instructions = actual_body` by simp[DROP_APPEND] >>
  drule_all native_frontier_suffix_root_calls >> simp[]
QED

Theorem native_bubbles_terminator_last[local]:
  (!x y. A x y ==> ~is_terminator y.inst_opcode) ==>
  !src dst. dft_head_bubbles A src dst ==>
    (!x y. id_before src x y ==> ~is_terminator x.inst_opcode) ==>
    !x y. id_before dst x y ==> ~is_terminator x.inst_opcode
Proof
  strip_tac >> ho_match_mp_tac dft_head_bubbles_strongind >>
  simp[id_before_cons] >> rpt gen_tac >> strip_tac >> strip_tac >>
  rename1 `dft_head_bubbles A (pre ++ post) rest` >>
  `!x z. id_before (pre ++ post) x z ==> ~is_terminator x.inst_opcode` by
    (gvs[dftSsaPreserveTheory.id_before_append, id_before_cons] >> metis_tac[]) >>
  `!x z. id_before rest x z ==> ~is_terminator x.inst_opcode` by metis_tac[] >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  Cases_on `pre` >> gvs[EVERY_MEM]
  >- (drule native_bubbles_perm >>
      disch_then (assume_tac o MATCH_MP sortingTheory.PERM_MEM_EQ) >>
      metis_tac[id_before_cons]) >>
  metis_tac[]
QED

Theorem native_success_suffix_gas_coverage[local]:
  !xs s bt.
    DROP s.vs_inst_idx bt.bb_instructions = xs /\
    (!x y. id_before xs x y ==> ~is_terminator x.inst_opcode) /\
    ((?u. exec_block b C bt s = OK u) \/
     (?v u. exec_block b C bt s = IntRet v u)) ==>
    !i. MEM i xs /\ i.inst_opcode = GAS ==>
      MEM (p,d,i.inst_id) (MAP FST (trace_gas
        (dftGasFromListTraceDefs$trace_block p d b C fn bt s)))
Proof
  Induct >> simp[] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `s.vs_inst_idx < LENGTH bt.bb_instructions` by
    (qpat_x_assum `DROP _ _ = _` (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >> simp[]) >>
  `EL s.vs_inst_idx bt.bb_instructions = h /\
   DROP (SUC s.vs_inst_idx) bt.bb_instructions = xs` by
    metis_tac[rich_listTheory.DROP_CONS_EL, CONS_11] >>
  `get_instruction bt s.vs_inst_idx = SOME h` by simp[get_instruction_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule dftGasFromListTraceDefsTheory.trace_block_visit >>
  disch_then (fn th => rewrite_tac[th]) >>
  simp[trace_gas_def, MAP_FLAT, MAP_APPEND] >>
  Cases_on `i = h`
  >- gvs[visit_gas_def] >>
  `MEM i xs /\ ~is_terminator h.inst_opcode` by
    metis_tac[MEM, id_before_cons] >>
  `?u. step_inst b C h s = OK u /\
    ((?t. exec_block b C bt (u with vs_inst_idx := SUC s.vs_inst_idx) = OK t) \/
     (?v t. exec_block b C bt (u with vs_inst_idx := SUC s.vs_inst_idx) = IntRet v t))` by
    (qpat_x_assum `(?u. exec_block _ _ _ _ = OK u) \/ _`
       (mp_tac o PURE_ONCE_REWRITE_RULE [exec_block_def]) >> simp[] >>
     Cases_on `step_inst b C h s` >> simp[] >>
     metis_tac[dft_swap_nonterminator_no_intret]) >>
  simp[] >>
  `MEM (p,d,i.inst_id) (MAP FST (trace_gas
      (dftGasFromListTraceDefs$trace_block p d b C fn bt
        (u with vs_inst_idx := SUC s.vs_inst_idx))))` by
    (first_x_assum irule >> simp[] >> metis_tac[id_before_cons]) >>
  gvs[trace_gas_def, MAP_FLAT]
QED

Theorem native_inventory_observation_origin:
  !s kw.
    MEM kw (trace_gas
      (dftGasFromListTraceDefs$trace_block p d b C' fn' bt s)) ==>
    ?i a.
      MEM i (DROP s.vs_inst_idx bt.bb_instructions) /\
      MEM ((p,d,i.inst_id),fn',i,a)
        (dftGasFromListTraceDefs$trace_block p d b C' fn' bt s) /\
      ((i.inst_opcode = GAS /\ FST kw = (p,d,i.inst_id)) \/
       (i.inst_opcode = INVOKE /\
        MEM kw (trace_gas
          (dftGasFromListTraceDefs$trace_step p d b C' fn' i a))))
Proof
  measureInduct_on `LENGTH bt.bb_instructions - s.vs_inst_idx` >>
  rpt gen_tac >> disch_tac >> gvs[] >> gen_tac >>
  Cases_on `get_instruction bt s.vs_inst_idx`
  >- simp[Once (cj 2 dftGasFromListTraceDefsTheory.trace_defs)] >>
  rename1 `get_instruction bt s.vs_inst_idx = SOME inst` >>
  `s.vs_inst_idx < LENGTH bt.bb_instructions /\
   EL s.vs_inst_idx bt.bb_instructions = inst` by
    gvs[get_instruction_def, AllCaseEqs()] >>
  `DROP s.vs_inst_idx bt.bb_instructions =
     inst :: DROP (SUC s.vs_inst_idx) bt.bb_instructions` by
    metis_tac[rich_listTheory.DROP_CONS_EL] >>
  drule dftGasFromListTraceDefsTheory.trace_block_visit >>
  disch_then (fn th => rewrite_tac[th]) >>
  simp[] >> strip_tac
  >- (qexistsl_tac [`inst`, `s`] >>
      Cases_on `inst.inst_opcode = GAS` >> gvs[visit_gas_def])
  >- (qexistsl_tac [`inst`, `s`] >> simp[] >>
      Cases_on `inst.inst_opcode = INVOKE` >> simp[] >>
      gvs[dftGasFromListTraceDefsTheory.trace_step_noninvoke]) >>
  Cases_on `step_inst b C' inst s` >> gvs[] >>
  rename1 `step_inst b C' inst s = OK u` >>
  Cases_on `is_terminator inst.inst_opcode` >> gvs[] >>
  first_x_assum (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  simp[] >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp[] >> disch_then drule >> strip_tac >> metis_tac[]
QED

Theorem native_inventory_root_success[local]:
  !s i a.
    ((?u. exec_block b C' bt s = OK u) \/
     (?v u. exec_block b C' bt s = IntRet v u)) /\
    MEM ((p,d,i.inst_id),fn',i,a)
      (dftGasFromListTraceDefs$trace_block p d b C' fn' bt s) ==>
    ((?u. step_inst b C' i a = OK u) \/
     (?v u. step_inst b C' i a = IntRet v u))
Proof
  measureInduct_on `LENGTH bt.bb_instructions - s.vs_inst_idx` >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `get_instruction bt s.vs_inst_idx`
  >- (qpat_x_assum `MEM _ _` mp_tac >>
      simp[Once (cj 2 dftGasFromListTraceDefsTheory.trace_defs)]) >>
  rename1 `get_instruction bt s.vs_inst_idx = SOME inst` >>
  `~MEM ((p,d,i.inst_id),fn',i,a)
      (dftGasFromListTraceDefs$trace_step p d b C' fn' inst s)` by
    (spose_not_then assume_tac >>
     `MEM (p,d,i.inst_id) (MAP FST
       (dftGasFromListTraceDefs$trace_step p d b C' fn' inst s))` by
       (simp[MEM_MAP] >> metis_tac[pairTheory.FST]) >>
     metis_tac[trace_step_not_root]) >>
  qpat_x_assum `MEM _ (dftGasFromListTraceDefs$trace_block _ _ _ _ _ _ _)` mp_tac >>
  pure_once_rewrite_tac[cj 2 dftGasFromListTraceDefsTheory.trace_defs] >>
  simp[MEM_APPEND] >> strip_tac
  >- (gvs[] >>
      qpat_x_assum `exec_block b C' bt _ = _` mp_tac >>
      simp[Once run_block_non_phis_def] >>
      Cases_on `step_inst b C' i a` >> simp[]) >>
  Cases_on `step_inst b C' inst s` >> gvs[] >>
  rename1 `step_inst b C' inst s = OK mid` >>
  Cases_on `is_terminator inst.inst_opcode` >> gvs[] >>
  qpat_x_assum `!y. _` (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  (impl_tac >- gvs[get_instruction_def]) >>
  disch_then (qspec_then `mid with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp_tac bool_ss [venom_state_accfupds, combinTheory.K_THM] >>
  disch_then (qspecl_then [`i`, `a`] mp_tac) >>
  (impl_tac >- (conj_tac >- (qpat_x_assum `exec_block b C' bt s = _` mp_tac >>
    simp[Once run_block_non_phis_def] >> metis_tac[]) >> simp[])) >>
  simp[]
QED

Theorem native_inventory_root_owner[local]:
  !s f i a. MEM ((p,d,i.inst_id),f,i,a)
    (dftGasFromListTraceDefs$trace_block p d b C' fn' bt s) ==> f = fn'
Proof
  measureInduct_on `LENGTH bt.bb_instructions - s.vs_inst_idx` >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> disch_tac >>
  Cases_on `get_instruction bt s.vs_inst_idx`
  >- (qpat_x_assum `MEM _ _` mp_tac >>
      pure_once_rewrite_tac[cj 2 dftGasFromListTraceDefsTheory.trace_defs] >> simp[]) >>
  rename1 `get_instruction bt s.vs_inst_idx = SOME inst` >>
  `~MEM ((p,d,i.inst_id),f,i,a)
      (dftGasFromListTraceDefs$trace_step p d b C' fn' inst s)` by
    (spose_not_then assume_tac >>
     `MEM (p,d,i.inst_id) (MAP FST
       (dftGasFromListTraceDefs$trace_step p d b C' fn' inst s))` by
       (simp[MEM_MAP] >> metis_tac[pairTheory.FST]) >>
     metis_tac[trace_step_not_root]) >>
  qpat_x_assum `MEM _ (dftGasFromListTraceDefs$trace_block _ _ _ _ _ _ _)` mp_tac >>
  pure_once_rewrite_tac[cj 2 dftGasFromListTraceDefsTheory.trace_defs] >>
  simp[MEM_APPEND] >> strip_tac >>
  Cases_on `step_inst b C' inst s` >> gvs[] >>
  rename1 `step_inst b C' inst s = OK u` >>
  Cases_on `is_terminator inst.inst_opcode` >> gvs[] >>
  first_x_assum (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  (impl_tac >- gvs[get_instruction_def]) >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp[] >> metis_tac[]
QED

(* Quotation macros only: these introduce no logical constants or selectors. *)
val native_inventory_Dq = ``\q r f f' cs ct K S U.
  ALL_DISTINCT K /\ EVERY (later_region q r) K /\ LENGTH K = LENGTH S /\
    PERM (MAP THE (FILTER IS_SOME (MAP (ALOOKUP (trace_gas (dftGasFromListTraceDefs$trace_blocks q r
      b C' f' ct))) K)) ++ U) ct.vs_gas_readings /\
    (!v u. (run_blocks b C' f' ct) = IntRet v u ==> EVERY IS_SOME (MAP (ALOOKUP (trace_gas
      (dftGasFromListTraceDefs$trace_blocks q r b C' f' ct))) K) /\ U = u.vs_gas_readings) /\
    (!g tail. LIST_REL (\slot w. slot = NONE \/ slot = SOME w) (MAP (ALOOKUP (trace_gas
      (dftGasFromListTraceDefs$trace_blocks q r b C' f' ct))) K) g ==>
      (!n. ?k. k <= LENGTH K /\
        trace_gas (dftGasFromListTraceDefs$trace_blocks q r n C f
          (cs with vs_gas_readings := g ++ tail)) = ZIP (TAKE k K, TAKE k g) /\
        gas_events_blocks n C f (cs with vs_gas_readings := g ++ tail) = TAKE k S) /\
      ((?n. terminates (run_blocks n C f (cs with vs_gas_readings := g ++ tail))) ==>
       terminates (run_blocks b C f (cs with vs_gas_readings := g ++ tail)) /\
       dft_res_rel
         (restore_result [] (run_blocks b C f (cs with vs_gas_readings := g ++ tail)))
         (restore_result [] (run_blocks b C' f' ct)) /\
       (!v u. (run_blocks b C' f' ct) = IntRet v u ==>
         gas_events_blocks b C f (cs with vs_gas_readings := g ++ tail) = S /\
         residual_result tail (run_blocks b C' f' ct)
           (run_blocks b C f (cs with vs_gas_readings := g ++ tail)))))``;

val native_inventory_IHq = ``!f f' x q r.
  LIST_REL (\h h'. h' = dft_fn h) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  o1_ctx_shape C /\ o1_ctx_shape C' /\
  MEM f C.ctx_functions /\ f' = dft_fn f /\ dft_fn_rel f f' /\
  strict_dom_vars_defined f x /\ fn_reachable f x.vs_current_bb /\
  ctx_labels_bound C x.vs_labels /\ ctx_labels_bound C' x.vs_labels /\
  ~x.vs_call_ctx.cc_static /\ terminates (run_blocks b C' f' x) /\
  gas_count_blocks b C' f' x <= LENGTH x.vs_gas_readings ==>
  ?K S U. ^native_inventory_Dq q r f f' x x K S U``;

val native_inventory_Aq = ``\i a nm ops args cf cf' cs ct.
  i.inst_opcode = INVOKE /\
  MEM ((p,d,i.inst_id),fn',i,a)
    (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t) /\
  decode_invoke i = SOME (nm,ops) /\
  lookup_function nm C.ctx_functions = SOME cf /\
  lookup_function nm C'.ctx_functions = SOME cf' /\
  MEM cf C.ctx_functions /\ MEM cf' C'.ctx_functions /\
  cf' = dft_fn cf /\ dft_fn_rel cf cf' /\
  eval_operands ops a = SOME args /\ setup_callee cf args a = SOME cs /\
  setup_callee cf' args a = SOME ct /\ cs = ct /\
  fn_entry_label cf = SOME cs.vs_current_bb /\
  strict_dom_vars_defined cf cs /\ fn_reachable cf cs.vs_current_bb /\
  ctx_labels_bound C cs.vs_labels /\ ctx_labels_bound C' cs.vs_labels /\
  ~cs.vs_call_ctx.cc_static /\ terminates (run_blocks b C' cf' ct) /\
  gas_count_blocks b C' cf' ct <= LENGTH ct.vs_gas_readings``;

val native_inventory_Rq = ``\obs i Kc Sc cert.
  if i.inst_opcode = INVOKE then
    ?a nm ops args cf cf' cs ct Uc.
      cert = SOME (a,nm,ops,args,cf,cf',cs,ct,Uc) /\
      ^native_inventory_Aq i a nm ops args cf cf' cs ct /\
      ^native_inventory_Dq ((d,i.inst_id)::p) d cf cf' cs ct Kc Sc Uc /\
      MAP (ALOOKUP (trace_gas (dftGasFromListTraceDefs$trace_blocks
        ((d,i.inst_id)::p) d b C' cf' ct))) Kc = MAP (ALOOKUP obs) Kc
  else cert = NONE /\
    (if i.inst_opcode = GAS then
       Kc = [(p,d,i.inst_id)] /\ Sc = [(fn.fn_name,i.inst_id)]
     else Kc = [] /\ Sc = [])``;

Theorem native_selected_child_return_replay:
  !K.
  ^native_inventory_Rq
    (trace_gas (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t))
    i Kc Sc (SOME (a,nm,ops,args,cf,cf',cs,ct,Uc)) /\
  i.inst_opcode = INVOKE /\ ctx_inst_ids_distinct C' /\
  ALL_DISTINCT (MAP (\i. i.inst_id) (DROP t.vs_inst_idx bt.bb_instructions)) /\
  K = Kpre ++ Kc ++ Kpost /\ g = gpre ++ gc ++ gpost /\
  LENGTH Kpre = LENGTH gpre /\ LENGTH Kc = LENGTH gc /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
    (MAP (ALOOKUP (trace_gas
      (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t))) K) g /\
  run_blocks n C cf (cs with vs_gas_readings := gc ++ tailc) = IntRet ret u ==>
  ?v.
    run_blocks b C' cf' ct = IntRet ret v /\
    run_blocks b C cf (cs with vs_gas_readings := gc ++ tailc) = IntRet ret u /\
    trace_gas (dftGasFromListTraceDefs$trace_blocks ((d,i.inst_id)::p) d n C cf
      (cs with vs_gas_readings := gc ++ tailc)) = ZIP (Kc,gc) /\
    gas_events_blocks n C cf (cs with vs_gas_readings := gc ++ tailc) = Sc /\
    u.vs_gas_readings = tailc /\
    (u with vs_gas_readings := []) = (v with vs_gas_readings := []) /\
    ev_blocks
      (\key. case ALOOKUP
        (trace_gas (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t) ++
          ZIP (K,g)) key of NONE => 0w | SOME w => w)
      ((d,i.inst_id)::p) d b C' cf' (ct with vs_gas_readings := []) =
      IntRet ret (u with vs_gas_readings := [])
Proof
  gen_tac >> BETA_TAC >> strip_tac >>
  qpat_x_assum `(if _ then _ else _)` mp_tac >>
  asm_simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  gvs[MAP_APPEND, LIST_REL_APPEND_EQ] >>
  qpat_x_assum `!g' tail. LIST_REL _ _ g' ==> _`
    (qspecl_then [`gc`, `tailc`] mp_tac) >>
  simp[] >> strip_tac >>
  `?n. terminates (run_blocks n C cf (cs with vs_gas_readings := gc ++ tailc))` by
    (qexists_tac `n` >> simp[passSimulationDefsTheory.terminates_def]) >>
  `(?v. run_blocks b C' (dft_fn cf) cs = IntRet ret v) /\
   run_blocks b C cf (cs with vs_gas_readings := gc ++ tailc) = IntRet ret u /\
   trace_gas (dftGasFromListTraceDefs$trace_blocks ((d,i.inst_id)::p) d n C cf
     (cs with vs_gas_readings := gc ++ tailc)) = ZIP (Kc,gc) /\
   gas_events_blocks n C cf (cs with vs_gas_readings := gc ++ tailc) = Sc /\
   u.vs_gas_readings = tailc` by
    (irule returning_child_packet_exhaustion >> simp[] >>
     conj_tac >- metis_tac[] >>
     reverse conj_tac >- metis_tac[] >>
     gen_tac >> qpat_x_assum `!n'. ?k. _ /\ _ /\ _`
       (qspec_then `f` strip_assume_tac) >>
     qexists_tac `DROP k Sc` >> simp[]) >>
  `u with vs_gas_readings := [] = v with vs_gas_readings := []` by
    (qpat_x_assum `(?n. terminates _) ==> _` mp_tac >>
     simp[restore_result_def, dft_res_rel_def] >> metis_tac[]) >>
  qexists_tac `v` >> simp[] >>
  qmatch_goalsub_abbrev_tac `ev_blocks orc` >>
  `trace_agrees orc (dftGasFromListTraceDefs$trace_blocks
     ((d,i.inst_id)::p) d b C' (dft_fn cf) cs)` by
    (simp_tac pure_ss [Abbr `orc`] >>
     drule_all native_inventory_child_agreement >>
     simp_tac pure_ss [LET_THM] >> metis_tac[]) >>
  drule (cj 3 dftGasFromListReplayTheory.trace_replay) >>
  disch_then (qspec_then `[]` mp_tac) >>
  simp[restore_rel_cases]
QED

Theorem native_successful_trace_pull_enabled[local]:
  !X s u v.
    ALL_DISTINCT X /\ EVERY (\x. MEM x universe) X /\ MEM y universe /\
    (!x. id_before X x y \/ (MEM x X /\ ~MEM y X) ==> indep x y) /\
    (!x y q r t. MEM x universe /\ MEM y universe /\ x <> y /\ indep x y /\
      inv_ev_trace orc p d b C [x] q r /\
      inv_ev_trace orc p d b C [y] q t ==>
      ?w. inv_ev_trace orc p d b C [y] r w /\
          inv_ev_trace orc p d b C [x] t w) /\
    inv_ev_trace orc p d b C X s u /\
    inv_ev_trace orc p d b C [y] s v ==>
    ?w. inv_ev_trace orc p d b C (if MEM y X then [] else [y]) u w /\
        inv_ev_trace orc p d b C (FILTER (\x. x <> y) X) v w
Proof
  Induct
  >- (simp[inv_ev_trace_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `h = y`
  >- (gvs[] >>
      `FILTER (\x. x <> h) X = X` by simp[FILTER_EQ_ID, EVERY_MEM] >>
      gvs[inv_ev_trace_def]) >>
  `indep h y` by
    (first_x_assum irule >> simp[id_before_cons] >> metis_tac[MEM]) >>
  qpat_x_assum `inv_ev_trace _ _ _ _ _ (h::X) _ _` mp_tac >>
  simp[Once inv_ev_trace_def] >> strip_tac >>
  rename1 `ev_step orc p d b C h s = OK r` >>
  `?w. inv_ev_trace orc p d b C [y]
          (r with vs_inst_idx := SUC s.vs_inst_idx) w /\
        inv_ev_trace orc p d b C [h] v w` by
    (first_x_assum irule >> simp[] >> conj_tac
     >- gvs[] >>
     qexists_tac `s` >> simp[inv_ev_trace_def] >>
     metis_tac[inv_ev_trace_def]) >>
  first_x_assum (qspecl_then
    [`r with vs_inst_idx := SUC s.vs_inst_idx`, `u`, `w`] mp_tac) >>
  impl_tac
  >- (gvs[id_before_cons] >> metis_tac[]) >>
  strip_tac >> goal_assum (drule_at Any) >> simp[] >>
  qpat_x_assum `inv_ev_trace _ _ _ _ _ [h] v w` mp_tac >>
  simp[inv_ev_trace_def] >> metis_tac[]
QED

Theorem native_successful_prefix_union_core[local]:
  !Y X Xrest Yrest.
    ALL_DISTINCT (X ++ Xrest) /\ ALL_DISTINCT (Y ++ Yrest) /\
    PERM (X ++ Xrest) (Y ++ Yrest) /\
    (!x y. id_before (X ++ Xrest) x y /\
       id_before (Y ++ Yrest) y x ==> indep x y) /\
    (!x y q r t. MEM x (X ++ Xrest) /\ MEM y (X ++ Xrest) /\
      x <> y /\ indep x y /\
      inv_ev_trace orc p d b C [x] q r /\
      inv_ev_trace orc p d b C [y] q t ==>
      ?w. inv_ev_trace orc p d b C [y] r w /\
          inv_ev_trace orc p d b C [x] t w) ==>
    !s u v. inv_ev_trace orc p d b C X s u /\
      inv_ev_trace orc p d b C Y s v ==>
      ?w. inv_ev_trace orc p d b C (FILTER (\i. ~MEM i X) Y) u w /\
          inv_ev_trace orc p d b C (FILTER (\i. ~MEM i Y) X) v w
Proof
  Induct
  >- (simp[inv_ev_trace_def, FILTER_EQ_ID] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `ALL_DISTINCT X /\ ~MEM h Y /\ ~MEM h Yrest` by gvs[ALL_DISTINCT_APPEND] >>
  `MEM h (X ++ Xrest)` by metis_tac[PERM_MEM_EQ, MEM, MEM_APPEND] >>
  `!x. id_before X x h \/ (MEM x X /\ ~MEM h X) ==> indep x h` by
    (qpat_x_assum `!A B D. ALL_DISTINCT _ /\ _ ==> _` kall_tac >>
     qpat_x_assum `!x y q r t. _` kall_tac >>
     qpat_x_assum `inv_ev_trace _ _ _ _ _ X s u` kall_tac >>
     qpat_x_assum `inv_ev_trace _ _ _ _ _ (h::Y) s v` kall_tac >>
     drule PERM_MEM_EQ >> simp[] >> strip_tac >>
     `!x. MEM x X /\ x <> h ==> MEM x Y \/ MEM x Yrest` by
       (rpt strip_tac >> first_x_assum (qspec_then `x` mp_tac) >> simp[]) >>
     rpt strip_tac >> first_x_assum irule >>
     simp[dftSsaPreserveTheory.id_before_append, id_before_cons] >>
     metis_tac[id_before_mem, id_before_distinct_endpoints, MEM_APPEND]) >>
  `?a. inv_ev_trace orc p d b C [h] s a /\
       inv_ev_trace orc p d b C Y a v` by
    (qpat_x_assum `inv_ev_trace _ _ _ _ _ (h::Y) _ _` mp_tac >>
     simp[inv_ev_trace_def] >> metis_tac[]) >>
  `?z. inv_ev_trace orc p d b C (if MEM h X then [] else [h]) u z /\
       inv_ev_trace orc p d b C (FILTER (\i. i <> h) X) a z` by
    (irule native_successful_trace_pull_enabled >> simp[] >>
     conj_tac
     >- (qexistsl_tac [`indep`, `X ++ Xrest`] >>
         asm_rewrite_tac[EVERY_MEM] >> simp[]) >>
     qexists_tac `s` >> simp[]) >>
  first_x_assum (qspecl_then
    [`FILTER (\i. i <> h) X`, `FILTER (\i. i <> h) Xrest`, `Yrest`] mp_tac) >>
  impl_tac
  >- suspend "deleted_orders" >>
  disch_then drule_all >> strip_tac >>
  qexists_tac `w` >>
  conj_tac
  >- suspend "left_extension" >>
  suspend "right_extension"
QED
Resume native_successful_prefix_union_core[deleted_orders]:
  `FILTER (\i. i <> h) (Y ++ Yrest) = Y ++ Yrest` by
    simp[FILTER_EQ_ID, EVERY_MEM] >>
  `PERM (FILTER (\i. i <> h) (X ++ Xrest)) (Y ++ Yrest)` by
    (drule PERM_FILTER >>
     disch_then (qspec_then `\i. i <> h` mp_tac) >> simp[]) >>
  pure_rewrite_tac[GSYM FILTER_APPEND_DISTRIB] >>
  conj_tac >- (irule FILTER_ALL_DISTINCT >> simp[]) >>
  conj_tac >- gvs[] >>
  asm_rewrite_tac[] >> conj_tac
  >- (rpt strip_tac >> first_x_assum irule >> conj_tac
      >- metis_tac[dftGasInvExtractionTheory.inv_id_before_filter_reflect] >>
      simp_tac (srw_ss()) [APPEND, id_before_cons] >> simp[]) >>
  simp_tac (srw_ss()) [MEM_FILTER] >> rpt strip_tac >>
  first_x_assum irule >> simp[] >> qexists_tac `q` >> simp[]
QED
Resume native_successful_prefix_union_core[left_extension]:
  `FILTER (\i. ~MEM i (FILTER (\i. i <> h) X)) Y =
   FILTER (\i. ~MEM i X) Y` by
    (simp[rich_listTheory.FILTER_EQ, MEM_FILTER] >> metis_tac[]) >>
  Cases_on `MEM h X`
  >- (qpat_x_assum `inv_ev_trace _ _ _ _ _ (if _ then _ else _) u z` mp_tac >>
      simp[inv_ev_trace_def] >> strip_tac >>
      qpat_x_assum `inv_ev_trace _ _ _ _ _ (FILTER _ Y) z w` mp_tac >>
      simp[]) >>
  qpat_x_assum `inv_ev_trace _ _ _ _ _ (if _ then _ else _) u z` mp_tac >>
  simp[inv_ev_trace_def] >> strip_tac >>
  simp[Once inv_ev_trace_def] >> (gvs[])
QED
Resume native_successful_prefix_union_core[right_extension]:
  qpat_x_assum `inv_ev_trace _ _ _ _ _ (FILTER _ (FILTER _ X)) _ _` mp_tac >>
  simp[rich_listTheory.FILTER_FILTER, MEM_FILTER] >>
  ` (\i. ~MEM i Y /\ i <> h) = (\i. ~MEM i (h::Y))` by
    (simp[FUN_EQ_THM] >> metis_tac[]) >> simp[]
QED
Finalise native_successful_prefix_union_core[local]

Theorem native_successful_prefix_union:
  !L L' X Xrest Y Yrest indep orc p d b C s u v.
    ALL_DISTINCT L /\ ALL_DISTINCT L' /\ PERM L L' /\
    L = X ++ Xrest /\ L' = Y ++ Yrest /\
    (!x y. indep x y ==> indep y x) /\
    (!x y. id_before L x y /\ id_before L' y x ==> indep x y) /\
    (!x q r t. MEM x L /\ ev_step orc p d b C x q = OK r /\
       ev_step orc p d b C x q = OK t ==>
       (r with vs_inst_idx := SUC q.vs_inst_idx) =
       (t with vs_inst_idx := SUC q.vs_inst_idx)) /\
    (!x y q r t. MEM x L /\ MEM y L /\ x <> y /\ indep x y /\
       ~is_terminator x.inst_opcode /\ ~is_terminator y.inst_opcode /\
       ev_step orc p d b C x q = OK r /\
       ev_step orc p d b C y q = OK t ==>
       ?r' t'.
         ev_step orc p d b C y (r with vs_inst_idx := SUC q.vs_inst_idx) = OK r' /\
         ev_step orc p d b C x (t with vs_inst_idx := SUC q.vs_inst_idx) = OK t' /\
         (r' with vs_inst_idx := SUC (SUC q.vs_inst_idx)) =
         (t' with vs_inst_idx := SUC (SUC q.vs_inst_idx))) /\
    inv_ev_trace orc p d b C X s u /\ inv_ev_trace orc p d b C Y s v ==>
    ?w.
      inv_ev_trace orc p d b C (X ++ FILTER (\i. ~MEM i X) Y) s w /\
      inv_ev_trace orc p d b C (Y ++ FILTER (\i. ~MEM i Y) X) s w /\
      inv_ev_trace orc p d b C (FILTER (\i. ~MEM i X) Y) u w /\
      inv_ev_trace orc p d b C (FILTER (\i. ~MEM i Y) X) v w
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `L = _` SUBST_ALL_TAC >>
  qpat_x_assum `L' = _` SUBST_ALL_TAC >>
  `!x y q r t. MEM x (X ++ Xrest) /\ MEM y (X ++ Xrest) /\
      x <> y /\ indep x y /\
      inv_ev_trace orc p d b C [x] q r /\
      inv_ev_trace orc p d b C [y] q t ==>
      ?w. inv_ev_trace orc p d b C [y] r w /\
          inv_ev_trace orc p d b C [x] t w` by suspend "square" >>
  qspecl_then [`Y`, `X`, `Xrest`, `Yrest`] mp_tac native_successful_prefix_union_core >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then drule_all >> strip_tac >> qexists_tac `w` >>
  simp[inv_ev_trace_append] >> conj_tac
  >- (qexists_tac `u` >> simp[]) >>
  qexists_tac `v` >> simp[]
QED
Resume native_successful_prefix_union[square]:
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `inv_ev_trace _ _ _ _ _ [x] q r` mp_tac >>
  qpat_x_assum `inv_ev_trace _ _ _ _ _ [y] q t` mp_tac >>
  simp[inv_ev_trace_def] >> rpt strip_tac >>
  qpat_x_assum `!x y q r t. _` drule_all >> strip_tac >>
  gvs[inv_ev_trace_def]
QED
Finalise native_successful_prefix_union

(* Coinitial success: first construct a forward extension, then exchange it. *)
Theorem native_coenabled_gas[local]:
  dft_gas_swap_pair g i /\ g.inst_opcode = GAS /\
  inst_wf g /\ inst_wf i /\
  ev_step orc p d b C g s = OK sg /\
  ev_step orc p d b C i s = OK si ==>
  ?u. ev_step orc p d b C i sg = OK u
Proof
  strip_tac >>
  `?out. g.inst_outputs = [out]` by metis_tac[ev_step_gas_shape] >>
  `sg = update_var out (orc (p,d,g.inst_id)) s` by
    (gvs[ev_step_def, ev_gas_def]) >>
  drule_all dft_independent_gas_output >> strip_tac >>
  drule_all dftGasSimSwapSuccessTheory.ev_step_independent_update_ok_iff >> metis_tac[]
QED

Theorem native_coenabled_invoke[local]:
  dft_gas_swap_pair c i /\ c.inst_opcode = INVOKE /\
  i.inst_opcode <> GAS /\ inst_wf c /\ inst_wf i /\
  ev_step orc p d b C c s = OK sc /\
  ev_step orc p d b C i s = OK si ==>
  ?u. ev_step orc p d b C i sc = OK u
Proof
  strip_tac >>
  drule dftGasSimInvokePartnerTheory.ev_invoke_partner_updates >>
  simp[] >> metis_tac[]
QED

Theorem native_coenabled_ordinary[local]:
  dft_gas_swap_pair a b /\ inst_wf a /\ inst_wf b /\
  a.inst_opcode <> GAS /\ a.inst_opcode <> INVOKE /\
  b.inst_opcode <> GAS /\ b.inst_opcode <> INVOKE /\
  ~is_ext_call_op a.inst_opcode /\ ~is_ext_call_op b.inst_opcode /\
  ev_step orc p d fuel C a s = OK sa /\
  ev_step orc p d fuel C b s = OK sb ==>
  ?u. ev_step orc p d fuel C b sa = OK u
Proof
  strip_tac >> gvs[ev_step_ordinary] >>
  `~is_terminator a.inst_opcode /\ ~is_terminator b.inst_opcode /\
   ~is_alloca_op a.inst_opcode /\ ~is_alloca_op b.inst_opcode /\
   effects_independent a.inst_opcode b.inst_opcode` by
    gvs[dft_gas_swap_pair_def] >>
  `step_inst_base b s = OK sb` by gvs[step_inst_non_invoke] >>
  simp[step_inst_non_invoke] >>
  irule passSharedTransferTheory.step_inst_base_ok_transfer >> simp[] >>
  qexistsl_tac [`s`, `sb`] >> simp[] >>
  `sa.vs_call_ctx = s.vs_call_ctx /\ sa.vs_prev_bb = s.vs_prev_bb /\
   sa.vs_params = s.vs_params /\
   (Eff_RETURNDATA NOTIN write_effects a.inst_opcode ==>
      sa.vs_returndata = s.vs_returndata)` by
    metis_tac[step_inst_preserves_eligible_fields] >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> sym_tac >> irule eval_operand_step_pres >>
      qexistsl_tac [`C`, `fuel`, `a`] >> simp[] >>
      metis_tac[dft_swap_output_frame]) >>
  strip_tac >>
  `Eff_RETURNDATA IN read_effects RETURNDATACOPY` by EVAL_TAC >>
  gvs[effects_independent_def] >> metis_tac[pred_setTheory.IN_DISJOINT]
QED

Theorem native_coenabled_external[local]:
  dft_gas_swap_pair a b /\ inst_wf a /\ inst_wf b /\
  a.inst_opcode <> GAS /\ a.inst_opcode <> INVOKE /\
  b.inst_opcode <> GAS /\ b.inst_opcode <> INVOKE /\
  is_ext_call_op a.inst_opcode /\ ~is_ext_call_op b.inst_opcode /\
  ev_step orc p d fuel C a s = OK sa /\
  ev_step orc p d fuel C b s = OK sb ==>
  ?u. ev_step orc p d fuel C b sa = OK u
Proof
  strip_tac >> gvs[ev_step_ordinary] >>
  `~is_terminator a.inst_opcode /\ ~is_terminator b.inst_opcode /\
   ~is_alloca_op b.inst_opcode /\
   effects_independent a.inst_opcode b.inst_opcode` by
    gvs[dft_gas_swap_pair_def] >>
  `b.inst_opcode <> RETURNDATACOPY` by
    (strip_tac >> gvs[] >> Cases_on `a.inst_opcode` >>
     gvs[is_ext_call_op_def, effects_independent_def,
         read_effects_def, write_effects_def, all_effects_def,
         empty_effects_def, pred_setTheory.DISJOINT_DEF,
         pred_setTheory.EXTENSION]) >>
  `step_inst_base b s = OK sb` by gvs[step_inst_non_invoke] >>
  drule_all venomInstProofsTheory.step_ext_call_preserves >> strip_tac >>
  simp[step_inst_non_invoke] >>
  irule passSharedTransferTheory.step_inst_base_ok_transfer >> simp[] >>
  qexistsl_tac [`s`, `sb`] >> simp[] >>
  rpt strip_tac >> sym_tac >> irule eval_operand_step_pres >>
  qexistsl_tac [`C`, `fuel`, `a`] >> simp[] >>
  metis_tac[dft_swap_output_frame]
QED

Theorem native_coenabled_step_square:
  dft_gas_swap_pair a b /\ inst_wf a /\ inst_wf b /\
  ev_step orc p d fuel C a s = OK sa /\
  ev_step orc p d fuel C b s = OK sb ==>
  ?u. ev_step orc p d fuel C b sa = OK u /\
      ev_step orc p d fuel C a sb = OK u
Proof
  strip_tac >>
  `dft_gas_swap_pair b a` by metis_tac[dft_gas_swap_pair_sym] >>
  `(?u. ev_step orc p d fuel C b sa = OK u) \/
   (?u. ev_step orc p d fuel C a sb = OK u)` by
    (Cases_on `a.inst_opcode = GAS`
     >- (disj1_tac >> irule native_coenabled_gas >> metis_tac[]) >>
     Cases_on `b.inst_opcode = GAS`
     >- (disj2_tac >> irule native_coenabled_gas >> metis_tac[]) >>
     Cases_on `a.inst_opcode = INVOKE`
     >- (disj1_tac >> irule native_coenabled_invoke >> metis_tac[]) >>
     Cases_on `b.inst_opcode = INVOKE`
     >- (disj2_tac >> irule native_coenabled_invoke >> metis_tac[]) >>
     `~(is_ext_call_op a.inst_opcode /\ is_ext_call_op b.inst_opcode)` by
       (strip_tac >>
        `effects_independent a.inst_opcode b.inst_opcode` by
          gvs[dft_gas_swap_pair_def] >>
        qpat_x_assum `effects_independent _ _` mp_tac >>
        qpat_x_assum `is_ext_call_op a.inst_opcode` mp_tac >>
        qpat_x_assum `is_ext_call_op b.inst_opcode` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >>
        Cases_on `a.inst_opcode` >> simp[is_ext_call_op_def] >>
        Cases_on `b.inst_opcode` >> simp[is_ext_call_op_def] >>
        EVAL_TAC) >>
     Cases_on `is_ext_call_op a.inst_opcode`
     >- (disj1_tac >> irule native_coenabled_external >> metis_tac[]) >>
     Cases_on `is_ext_call_op b.inst_opcode`
     >- (disj2_tac >> irule native_coenabled_external >> metis_tac[]) >>
     disj1_tac >> irule native_coenabled_ordinary >> metis_tac[]) >>
  first_x_assum strip_assume_tac >>
  drule_all dftGasSimSwapSuccessTheory.ev_pair_success >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Theorem native_coenabled_indexed_square:
  dft_gas_swap_pair a b /\ inst_wf a /\ inst_wf b /\
  ev_step orc p d fuel C a s = OK sa /\
  ev_step orc p d fuel C b s = OK sb ==>
  ?u v.
    ev_step orc p d fuel C b (sa with vs_inst_idx := SUC s.vs_inst_idx) = OK u /\
    ev_step orc p d fuel C a (sb with vs_inst_idx := SUC s.vs_inst_idx) = OK v /\
    (u with vs_inst_idx := SUC (SUC s.vs_inst_idx)) =
    (v with vs_inst_idx := SUC (SUC s.vs_inst_idx))
Proof
  strip_tac >> drule_all native_coenabled_step_square >> strip_tac >>
  `~is_terminator a.inst_opcode /\ ~is_terminator b.inst_opcode` by
    gvs[dft_gas_swap_pair_def] >>
  metis_tac[dftGasSimLocalBoundaryTheory.ev_step_nonterminator_ok_idx]
QED

Theorem native_successful_cut_call_inputs:
  ALL_DISTINCT (A ++ i::srcpost) /\
  dft_head_bubbles R (A ++ i::srcpost) (consumed ++ i::later) /\
  (!x y. R x y ==> dft_gas_swap_pair x y /\ inst_wf x /\ inst_wf y) /\
  i.inst_opcode = INVOKE /\
  inv_ev_trace orc p d b C' A s0 u /\
  inv_ev_trace orc p d b C' consumed s0 v
  ==>
  (!op. MEM op i.inst_operands ==> eval_operand op u = eval_operand op v) /\
  (!callee args. setup_callee callee args u = setup_callee callee args v)
Proof
  strip_tac >>
  `PERM (A ++ i::srcpost) (consumed ++ i::later)` by
    metis_tac[native_bubbles_perm] >>
  `ALL_DISTINCT (consumed ++ i::later)` by metis_tac[ALL_DISTINCT_PERM] >>
  `?w.
    inv_ev_trace orc p d b C' (A ++ FILTER (\x. ~MEM x A) consumed) s0 w /\
    inv_ev_trace orc p d b C' (consumed ++ FILTER (\x. ~MEM x consumed) A) s0 w /\
    inv_ev_trace orc p d b C' (FILTER (\x. ~MEM x A) consumed) u w /\
    inv_ev_trace orc p d b C' (FILTER (\x. ~MEM x consumed) A) v w` by
    (irule native_successful_prefix_union >> reverse conj_tac >- simp[] >>
     qexistsl_tac [`A ++ i::srcpost`, `consumed ++ i::later`,
       `i::srcpost`, `i::later`,
       `\x y. dft_gas_swap_pair x y /\ inst_wf x /\ inst_wf y`] >>
     simp[] >> suspend "union") >>
  `EVERY (\x. dft_gas_swap_pair i x /\ inst_wf x)
     (FILTER (\x. ~MEM x A) consumed) /\
   EVERY (\x. dft_gas_swap_pair i x /\ inst_wf x)
     (FILTER (\x. ~MEM x consumed) A)` by suspend "partners" >>
  `inv_ev_ftrace orc p d C' (FILTER (\x. ~MEM x A) consumed) u w /\
   inv_ev_ftrace orc p d C' (FILTER (\x. ~MEM x consumed) A) v w` by
    metis_tac[dftGasInvFlexibleTraceTheory.inv_ev_trace_ftrace] >>
  metis_tac[dftGasInvInversionTheory.inv_ev_trailing_trace_frame,
    dftGasInvCallerInputTheory.inv_ev_invoke_trace_setup]
QED
Resume native_successful_cut_call_inputs[union]:
  conj_tac
  >- (rpt strip_tac >> irule native_coenabled_indexed_square >>
      goal_assum (drule_at Any) >> goal_assum (drule_at Any) >> simp[]) >>
  conj_tac >- metis_tac[dft_gas_swap_pair_sym] >>
  conj_tac >- metis_tac[native_bubbles_inversion] >>
  rpt strip_tac >> gvs[]
QED
Resume native_successful_cut_call_inputs[partners]:
  simp[EVERY_MEM, MEM_FILTER] >> conj_tac
  >- (rpt strip_tac >>
      `~MEM x (i::later)` by gvs[ALL_DISTINCT_APPEND] >>
      `MEM x srcpost` by
        (drule PERM_MEM_EQ >> disch_then (qspec_then `x` mp_tac) >>
         simp[] >> metis_tac[MEM]) >>
      `id_before (A ++ i::srcpost) i x /\
       id_before (consumed ++ i::later) x i` by
        (simp[dftSsaPreserveTheory.id_before_append, id_before_cons]) >>
      `R i x` by metis_tac[native_bubbles_inversion] >> metis_tac[]) >>
  rpt strip_tac >>
  `~MEM x (i::srcpost)` by gvs[ALL_DISTINCT_APPEND] >>
  `MEM x later` by
    (drule PERM_MEM_EQ >> disch_then (qspec_then `x` mp_tac) >>
     simp[] >> metis_tac[MEM]) >>
  `id_before (A ++ i::srcpost) x i /\
   id_before (consumed ++ i::later) i x` by
    (simp[dftSsaPreserveTheory.id_before_append, id_before_cons]) >>
  `R x i` by metis_tac[native_bubbles_inversion] >>
  metis_tac[dft_gas_swap_pair_sym]
QED
Finalise native_successful_cut_call_inputs

Theorem native_successful_cut_frontier_step:
  ALL_DISTINCT (before ++ z::after) /\
  dft_head_bubbles R (before ++ z::after) (done ++ z::later) /\
  (!x y. R x y ==> dft_gas_swap_pair x y /\ inst_wf x /\ inst_wf y) /\
  inv_ev_trace orc p d b C' (before ++ [z]) s0 u /\
  inv_ev_trace orc p d b C' done s0 v
  ==> ?w. ev_step orc p d b C' z v = OK w
Proof
  strip_tac >>
  `PERM (before ++ z::after) (done ++ z::later)` by
    metis_tac[native_bubbles_perm] >>
  `ALL_DISTINCT (done ++ z::later)` by metis_tac[ALL_DISTINCT_PERM] >>
  `~MEM z done` by (gvs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `?w.
    inv_ev_trace orc p d b C'
      ((before ++ [z]) ++ FILTER (\i. ~MEM i (before ++ [z])) done) s0 w /\
    inv_ev_trace orc p d b C'
      (done ++ FILTER (\i. ~MEM i done) (before ++ [z])) s0 w /\
    inv_ev_trace orc p d b C'
      (FILTER (\i. ~MEM i (before ++ [z])) done) u w /\
    inv_ev_trace orc p d b C'
      (FILTER (\i. ~MEM i done) (before ++ [z])) v w` by
    (irule native_successful_prefix_union >> simp[] >>
     qexistsl_tac [`after`, `z::later`,
       `\x y. dft_gas_swap_pair x y /\ inst_wf x /\ inst_wf y`] >>
     simp[] >> rpt conj_tac
     >- (rpt strip_tac >> irule native_coenabled_indexed_square >> simp[])
     >- metis_tac[dft_gas_swap_pair_sym]
     >- (rpt strip_tac >>
         `R x y` by
           (qpat_x_assum `id_before (before ++ [z] ++ after) _ _` mp_tac >>
            pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> strip_tac >>
            drule_all native_bubbles_inversion >> simp[]) >> metis_tac[])
     >- (rpt strip_tac >> gvs[]) >>
     pure_asm_rewrite_tac[GSYM APPEND_ASSOC, APPEND]) >>
  `EVERY (\x. dft_gas_swap_pair z x /\ inst_wf z /\ inst_wf x)
    (FILTER (\i. ~MEM i done) before)` by suspend "crossings" >>
  `inv_ev_trace orc p d b C'
    (z::FILTER (\i. ~MEM i done) before) v w` by
    (drule inv_trace_pull >>
     disch_then (qspec_then `[]` mp_tac) >>
     simp[] >> disch_then irule >>
     qpat_x_assum `inv_ev_trace _ _ _ _ _ (FILTER _ (before ++ [z])) _ _` mp_tac >>
     gvs[ALL_DISTINCT_APPEND, FILTER_APPEND_DISTRIB]) >>
  gvs[Once inv_ev_trace_def] >> metis_tac[]
QED
Resume native_successful_cut_frontier_step[crossings]:
  simp[EVERY_MEM, MEM_FILTER] >> rpt strip_tac >>
  `R x z` by
    (drule native_bubbles_inversion >> disch_then drule >>
     disch_then irule >>
     simp[dftSsaPreserveTheory.id_before_append, id_before_cons] >>
     drule PERM_MEM_EQ >> disch_then (qspec_then `x` mp_tac) >>
     gvs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  metis_tac[dft_gas_swap_pair_sym]
QED
Finalise native_successful_cut_frontier_step

Theorem native_target_cut[local]:
  !pre s a rest.
  ALL_DISTINCT (MAP (\x. x.inst_id) (pre ++ i::rest)) /\
  DROP s.vs_inst_idx bt.bb_instructions = pre ++ i::rest /\
  MEM ((p,d,i.inst_id),fn',i,a)
    (dftGasFromListTraceDefs$trace_block p d b C' fn' bt s) ==>
  EVERY (\x. ~is_terminator x.inst_opcode) pre /\
  FOLDR (dft_exec_cons b C') OK pre s = OK a
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- (`get_instruction bt s.vs_inst_idx = SOME i` by
        (`s.vs_inst_idx < LENGTH bt.bb_instructions` by
          (qpat_x_assum `DROP _ _ = _` (mp_tac o Q.AP_TERM `LENGTH`) >> simp[LENGTH_DROP]) >>
         simp[get_instruction_def] >>
         qpat_x_assum `DROP _ _ = _` (mp_tac o Q.AP_TERM `HD`) >> simp[HD_DROP]) >>
      `~MEM (p,d,i.inst_id) (MAP FST
         (dftGasFromListTraceDefs$trace_step p d b C' fn' i s))` by
        simp[trace_step_not_root] >>
      `!u. ~MEM (p,d,i.inst_id) (MAP FST
         (dftGasFromListTraceDefs$trace_block p d b C' fn' bt
           (u with vs_inst_idx := SUC s.vs_inst_idx)))` by
        (gen_tac >> irule trace_block_excludes >>
         `DROP (SUC s.vs_inst_idx) bt.bb_instructions = rest` by
           (gvs[get_instruction_def] >> qpat_x_assum `DROP _ _ = _` mp_tac >>
            simp[Once rich_listTheory.DROP_CONS_EL]) >> gvs[]) >>
      `a = s` by
        (qpat_x_assum `MEM _ (dftGasFromListTraceDefs$trace_block _ _ _ _ _ _ _)` mp_tac >>
         simp[Once (cj 2 dftGasFromListTraceDefsTheory.trace_defs)] >>
         Cases_on `step_inst b C' i s` >> simp[] >>
         Cases_on `is_terminator i.inst_opcode` >> simp[] >>
         metis_tac[MEM_MAP, pairTheory.FST]) >> simp[]) >>
  `get_instruction bt s.vs_inst_idx = SOME h` by
    (`s.vs_inst_idx < LENGTH bt.bb_instructions` by
       (qpat_x_assum `DROP _ _ = _` (mp_tac o Q.AP_TERM `LENGTH`) >> simp[LENGTH_DROP]) >>
     simp[get_instruction_def] >>
     qpat_x_assum `DROP _ _ = _` (mp_tac o Q.AP_TERM `HD`) >> simp[HD_DROP]) >>
  `h.inst_id <> i.inst_id` by gvs[ALL_DISTINCT_APPEND] >>
  `~MEM ((p,d,i.inst_id),fn',i,a)
    (dftGasFromListTraceDefs$trace_step p d b C' fn' h s)` by
    (strip_tac >>
     `MEM (p,d,i.inst_id) (MAP FST
       (dftGasFromListTraceDefs$trace_step p d b C' fn' h s))` by
       (simp[MEM_MAP] >> metis_tac[pairTheory.FST]) >>
     metis_tac[trace_step_not_root]) >>
  qpat_x_assum `MEM _ (dftGasFromListTraceDefs$trace_block _ _ _ _ _ _ _)` mp_tac >>
  simp[Once (cj 2 dftGasFromListTraceDefsTheory.trace_defs)] >>
  Cases_on `step_inst b C' h s` >> simp[] >>
  Cases_on `is_terminator h.inst_opcode` >> simp[] >> strip_tac >>
  rename1 `step_inst b C' h s = OK u` >>
  `DROP (SUC s.vs_inst_idx) bt.bb_instructions = pre ++ i::rest` by
    (gvs[get_instruction_def] >> qpat_x_assum `DROP _ _ = _` mp_tac >>
     simp[Once rich_listTheory.DROP_CONS_EL]) >>
  first_x_assum (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`, `a`, `rest`] mp_tac) >>
  simp[dftIndexedExecTheory.dft_exec_cons_def] >> gvs[]
QED

Theorem native_fixed_native_prefix[local]:
  !pre s u rest.
  DROP s.vs_inst_idx bt.bb_instructions = pre ++ rest /\
  EVERY (\x. ~is_terminator x.inst_opcode) pre /\
  FOLDR (dft_exec_cons b C') OK pre s = OK u /\
  trace_agrees orc (dftGasFromListTraceDefs$trace_block p d b C' fn' bt s) ==>
  inv_ev_trace orc p d b C' pre
    (s with vs_gas_readings := []) (u with vs_gas_readings := [])
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[inv_ev_trace_def] >>
  `get_instruction bt s.vs_inst_idx = SOME h` by
    (`s.vs_inst_idx < LENGTH bt.bb_instructions` by
       (qpat_x_assum `DROP _ _ = _` (mp_tac o Q.AP_TERM `LENGTH`) >> simp[LENGTH_DROP]) >>
     simp[get_instruction_def] >>
     qpat_x_assum `DROP _ _ = _` (mp_tac o Q.AP_TERM `HD`) >> simp[HD_DROP]) >>
  qpat_x_assum `trace_agrees _ _` mp_tac >>
  simp[Once (cj 2 dftGasFromListTraceDefsTheory.trace_defs), trace_agrees_cons,
       trace_agrees_append] >> strip_tac >>
  qpat_x_assum `FOLDR _ _ _ _ = _` mp_tac >>
  simp[dftIndexedExecTheory.dft_exec_cons_def] >>
  Cases_on `step_inst b C' h s` >> simp[] >> strip_tac >>
  rename1 `step_inst b C' h s = OK mid` >>
  `ev_step orc p d b C' h (s with vs_gas_readings := []) =
     OK (mid with vs_gas_readings := [])` by
    (mp_tac (cj 1 dftGasFromListReplayTheory.trace_replay) >>
     disch_then (qspecl_then [`p`, `d`, `b`, `C'`, `fn'`, `h`, `s`, `orc`, `[]`] mp_tac) >>
     simp[trace_agrees_cons, restore_rel_cases]) >>
  gvs[EVERY_DEF] >> simp[Once inv_ev_trace_def] >>
  `DROP (SUC s.vs_inst_idx) bt.bb_instructions = pre ++ rest` by
    (gvs[get_instruction_def] >> qpat_x_assum `DROP _ _ = _` mp_tac >>
     simp[Once rich_listTheory.DROP_CONS_EL]) >>
  first_x_assum (qspecl_then [`mid with vs_inst_idx := SUC s.vs_inst_idx`, `u`, `rest`] mp_tac) >>
  gvs[]
QED

Theorem native_selected_target_event_cut:
  !keys vals body.
  ALL_DISTINCT (MAP (\x. x.inst_id) bi) /\
  ALL_DISTINCT (MAP (\x. x.inst_id) (consumed ++ i::later)) /\
  EVERY (\x. MEM x bi) (consumed ++ i::later) /\
  EVERY (from_block bi) body /\
  LIST_REL (\h x. h.inst_id = x.inst_id) (consumed ++ i::later) body /\
  DROP t.vs_inst_idx bt.bb_instructions = body /\
  ctx_inst_ids_distinct C' /\ i.inst_opcode = INVOKE /\
  MEM ((p,d,i.inst_id),fn',i,a)
    (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t) ==>
  inv_ev_trace
    (\key. case ALOOKUP
      (trace_gas (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t) ++
       ZIP (keys,vals)) key of NONE => 0w | SOME w => w)
    p d b C' consumed (t with vs_gas_readings := []) (a with vs_gas_readings := [])
Proof
  rpt gen_tac >> strip_tac >>
  rename1 `EVERY (from_block bi) actual_body` >>
  `?actualpre actualcall actualpost.
    actual_body = actualpre ++ actualcall::actualpost /\
    LIST_REL (\h x. h.inst_id = x.inst_id) consumed actualpre /\
    i.inst_id = actualcall.inst_id /\
    LIST_REL (\h x. h.inst_id = x.inst_id) later actualpost` by
    (gvs[LIST_REL_SPLIT1, LIST_REL_CONS1] >> metis_tac[]) >>
  `MEM i bi /\ from_block bi actualcall` by gvs[EVERY_APPEND] >>
  `actualcall = i` by
    (fs[from_block_def] >- metis_tac[all_distinct_map_mem_inj] >>
     rename1 `actualcall = flip_operands original` >>
     `i = original` by metis_tac[all_distinct_map_mem_inj, flip_operands_inst_id] >>
     Cases_on `i.inst_opcode` >>
     gvs[is_flippable_def, is_commutative_def, is_comparator_def,
         flip_operands_special_opcode]) >>
  qpat_x_assum `actualcall = i` SUBST_ALL_TAC >>
  qpat_x_assum `actual_body = _` SUBST_ALL_TAC >>
  `MAP (\x. x.inst_id) (actualpre ++ i::actualpost) =
     MAP (\x. x.inst_id) (consumed ++ i::later)` by
    (sym_tac >> simp[MAP_EQ_EVERY2] >> metis_tac[LIST_REL_LENGTH]) >>
  `EVERY (\x. ~is_terminator x.inst_opcode) actualpre /\
   FOLDR (dft_exec_cons b C') OK actualpre t = OK a` by
    (irule native_target_cut >> goal_assum (drule_at Any) >> simp[] >>
     metis_tac[MAP_APPEND, MAP]) >>
  qmatch_goalsub_abbrev_tac `inv_ev_trace orc` >>
  `trace_agrees orc (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t)` by
    (simp_tac pure_ss [Abbr `orc`] >>
     irule (cj 1 native_lookup_fill_subtrace_agreement) >>
     simp[EVERY_MEM] >> irule trace_gas_names_distinct >>
     irule native_inventory_suffix_distinct >> conj_tac
     >- (qpat_x_assum `DROP _ _ = _` (fn th => rewrite_tac[th]) >>
         simp_tac pure_ss [GSYM MAP_APPEND, GSYM MAP] >> metis_tac[]) >>
     qpat_x_assum `ctx_inst_ids_distinct C'` mp_tac >>
     simp_tac bool_ss [ctx_inst_ids_distinct_def] >> strip_tac >>
     simp[EVERY_MEM] >> rpt strip_tac >>
     drule_all venomWfPropsTheory.all_distinct_flat_map_member >>
     BETA_TAC >> strip_tac >>
     drule_all venomWfPropsTheory.all_distinct_flat_map_member >> simp[]) >>
  `inv_ev_trace orc p d b C' actualpre
     (t with vs_gas_readings := []) (a with vs_gas_readings := [])` by
    (irule native_fixed_native_prefix >> metis_tac[]) >>
  `?originals. MAP (\x. x.inst_id) originals = MAP (\x. x.inst_id) actualpre /\
    EVERY (\x. MEM x bi /\ ~is_pseudo x.inst_opcode) originals /\
    inv_ev_trace orc p d b C' originals
      (t with vs_gas_readings := []) (a with vs_gas_readings := [])` by
    (irule inv_trace_original_representatives >> simp[] >> gvs[EVERY_APPEND]) >>
  `originals = consumed` by
    (`LENGTH originals = LENGTH actualpre` by
       (qpat_x_assum `MAP _ originals = _` (mp_tac o Q.AP_TERM `LENGTH`) >> simp[]) >>
     simp_tac pure_ss [LIST_EQ_REWRITE] >> conj_tac >- metis_tac[LIST_REL_LENGTH] >>
     rpt strip_tac >> irule (Q.ISPEC `\x:instruction. x.inst_id` all_distinct_map_mem_inj) >>
     conj_tac >- (fs[LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP] >> metis_tac[]) >>
     qexists_tac `bi` >> fs[EVERY_EL, LIST_REL_EL_EQN] >> metis_tac[]) >> metis_tac[]
QED

Theorem native_lookup_fill_schedule_result:
  !body K g.
  wf_ssa fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  EVERY inst_wf bb.bb_instructions /\
  EVERY (\i. ~is_alloca_op i.inst_opcode) bb.bb_instructions /\
  dft_remaining_inv fn bb todo t /\ ~t.vs_call_ctx.cc_static /\
  dft_head_bubbles (\x y.
    MEM x bb.bb_instructions /\ MEM y bb.bb_instructions /\
    ~is_pseudo x.inst_opcode /\ ~is_pseudo y.inst_opcode /\
    id_before (MAP (\i. i.inst_id) bb.bb_instructions) x.inst_id y.inst_id /\
    ~dft_must_order x y /\ dft_abort_compatible x.inst_opcode y.inst_opcode)
    todo scheduled /\
  EVERY (from_block bb.bb_instructions) body /\
  LIST_REL (\h i. h.inst_id = i.inst_id) scheduled body /\
  bt = bb with bb_instructions := REPLICATE j pad ++ body /\ t.vs_inst_idx = j /\
  ctx_inst_ids_distinct C' /\
  ALL_DISTINCT (MAP (\i. i.inst_id) (DROP t.vs_inst_idx bt.bb_instructions)) ==>
  dft_res_rel
    (ev_suffix ((\key. case ALOOKUP ((trace_gas (dftGasFromListTraceDefs$trace_block p d b C' fn' bt
      t)) ++ ZIP (K,g)) key of
        NONE => 0w | SOME w => w)) p d b C' todo (t with vs_gas_readings := []))
    (restore_result [] (exec_block b C' bt t))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  simp_tac pure_ss [LET_THM] >>
  qmatch_goalsub_abbrev_tac `ev_suffix orc` >>
  `ALL_DISTINCT (MAP FST (trace_gas
     (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t)))` by
    (irule trace_gas_names_distinct >> irule native_inventory_suffix_distinct >> simp[] >>
     qpat_x_assum `ctx_inst_ids_distinct C'` mp_tac >>
     simp_tac bool_ss [ctx_inst_ids_distinct_def] >> strip_tac >>
     simp[EVERY_MEM] >> rpt strip_tac >>
     drule_all venomWfPropsTheory.all_distinct_flat_map_member >> BETA_TAC >> strip_tac >>
     drule_all venomWfPropsTheory.all_distinct_flat_map_member >> simp[]) >>
  `trace_agrees orc (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t)` by
    (simp_tac pure_ss [Abbr `orc`] >>
     irule (cj 1 native_lookup_fill_subtrace_agreement) >> simp[EVERY_MEM]) >>
  `restore_rel [] (exec_block b C' bt t)
     (ev_block orc p d b C' bt (t with vs_gas_readings := []))` by
    (irule (cj 2 dftGasFromListReplayTheory.trace_replay) >> qexists_tac `fn'` >> simp[]) >>
  `dft_remaining_inv fn bb todo (t with vs_gas_readings := [])` by
    (qpat_x_assum `dft_remaining_inv fn bb todo t` mp_tac >>
     simp[dft_remaining_inv_def, venomWfPropsTheory.strict_dom_vars_defined_def] >>
     metis_tac[]) >>
  `dft_res_rel
     (ev_suffix orc p d b C' todo (t with vs_gas_readings := []))
     (ev_suffix orc p d b C' scheduled (t with vs_gas_readings := []))` by
    (drule dftGasSimScheduleTheory.ev_head_bubbles >>
     disch_then irule >> simp[] >> qexists_tac `fn` >> simp[]) >>
  `EVERY (\i. MEM i bb.bb_instructions) scheduled` by
    (drule native_bubbles_perm >>
     disch_then (mp_tac o MATCH_MP PERM_MEM_EQ) >>
     fs[dft_remaining_inv_def, EVERY_MEM] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[dftWfTheory.wf_fn_block_inst_ids_distinct] >>
  rename1 `EVERY (from_block bb.bb_instructions) actual_body` >>
  `ev_suffix orc p d b C' scheduled (t with vs_gas_readings := []) =
   ev_suffix orc p d b C' actual_body (t with vs_gas_readings := [])` by
    (irule dftGasSimScheduleTheory.ev_normalized_suffix_eq >> metis_tac[]) >>
  `ev_suffix orc p d b C' actual_body (t with vs_gas_readings := []) =
   ev_block orc p d b C' bt (t with vs_gas_readings := [])` by
    (irule dftGasSimBoundaryTheory.ev_suffix_block >> simp[DROP_APPEND]) >>
  qpat_x_assum `dft_res_rel _ _` mp_tac >>
  qpat_x_assum `restore_rel [] _ _` mp_tac >>
  simp[] >>
  Cases_on `exec_block b C' bt t` >>
  simp[restore_result_def, dft_res_rel_def, restore_rel_cases] >>
  rpt strip_tac >> gvs[dft_res_rel_def]
QED

Theorem native_selected_child_stopped_transport:
  !K.
  ^native_inventory_Rq
    (trace_gas (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t))
    i Kc Sc (SOME (a,nm,ops,args,cf,cf',cs,ct,Uc)) /\
  i.inst_opcode = INVOKE /\
  ALL_DISTINCT (A ++ i::srcpost) /\
  dft_head_bubbles R (A ++ i::srcpost) (consumed ++ i::later) /\
  (!x y. R x y ==> dft_gas_swap_pair x y /\ inst_wf x /\ inst_wf y) /\
  inv_ev_trace orc p d b C' A
    (t with vs_gas_readings := []) (q with vs_gas_readings := []) /\
  inv_ev_trace orc p d b C' consumed
    (t with vs_gas_readings := []) (a with vs_gas_readings := []) /\
  K = Kpre ++ Kc ++ Kpost /\ g = gpre ++ gc ++ gpost /\
  LENGTH Kpre = LENGTH gpre /\ LENGTH Kc = LENGTH gc /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
    (MAP (ALOOKUP (trace_gas
      (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t))) K) g /\
  q.vs_gas_readings = gc ++ gpost ++ tail /\
  ~(?u. step_inst n C i q = OK u) ==>
  (?k. k <= LENGTH Kc /\
    trace_gas (dftGasFromListTraceDefs$trace_step p d n C fn i q) =
      ZIP (TAKE k Kc, TAKE k gc) /\
    gas_events_step n C fn.fn_name i q = TAKE k Sc) /\
  (terminates (step_inst n C i q) ==>
    terminates (step_inst b C i q) /\
    ~(?u. step_inst b C i q = OK u) /\
    dft_res_rel (restore_result [] (step_inst b C i q))
      (restore_result [] (step_inst b C' i a)))
Proof
  gen_tac >> BETA_TAC >> strip_tac >>
  `(!op. MEM op i.inst_operands ==>
      eval_operand op (q with vs_gas_readings := []) =
      eval_operand op (a with vs_gas_readings := [])) /\
   (!callee vals. setup_callee callee vals (q with vs_gas_readings := []) =
      setup_callee callee vals (a with vs_gas_readings := []))` by
    (irule native_successful_cut_call_inputs >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any) >> simp[] >>
     metis_tac[]) >>
  `eval_operands ops q = SOME args /\
   setup_callee cf args q = SOME (cs with vs_gas_readings := gc ++ gpost ++ tail)` by
    suspend "setup" >>
  qpat_x_assum `(if _ then _ else _)` mp_tac >>
  simp[LET_THM] >> strip_tac >>
  gvs[MAP_APPEND, LIST_REL_APPEND_EQ] >>
  qpat_x_assum `!g' tail'. LIST_REL _ _ g' ==> _`
    (qspecl_then [`gc`, `gpost ++ tail`] mp_tac) >>
  simp[] >> strip_tac >>
  conj_tac >- suspend "prefix" >>
  suspend "result"
QED
Resume native_selected_child_stopped_transport[setup]:
  qpat_x_assum `(if _ then _ else _)` mp_tac >> simp[] >> strip_tac >>
  `!op. MEM op ops ==> MEM op i.inst_operands` by
    (fs[decode_invoke_def, AllCaseEqs()] >> metis_tac[MEM]) >>
  `eval_operands ops q = eval_operands ops a` by
    (irule eval_operands_agree >> rpt strip_tac >> metis_tac[gas_eval_operand]) >>
  simp[] >>
  qpat_x_assum `!callee vals. _` (qspecl_then [`cf`, `args`] mp_tac) >>
  simp[gas_setup_callee] >>
  Cases_on `setup_callee cf args q` >> simp[] >> strip_tac >>
  drule gas_setup_callee_readings >> strip_tac >>
  qpat_x_assum `_ with vs_gas_readings := [] = _`
    (mp_tac o Q.AP_TERM `\z. z with vs_gas_readings := x.vs_gas_readings`) >>
  simp[venom_state_component_equality]
QED
Resume native_selected_child_stopped_transport[prefix]:
  qpat_x_assum `!n'. ?k. _ /\ _ /\ _` (qspec_then `n` strip_assume_tac) >>
  qexists_tac `k` >>
  simp[Once (cj 1 dftGasFromListTraceDefsTheory.trace_defs),
       Once gas_events_step_def]
QED
Resume native_selected_child_stopped_transport[result]:
  strip_tac >>
  `terminates (run_blocks n C cf (cs with vs_gas_readings := gc ++ gpost ++ tail))` by
    (qpat_x_assum `terminates (step_inst _ _ _ _)` mp_tac >>
     simp[Once step_inst_def] >>
     Cases_on `run_blocks n C cf (cs with vs_gas_readings := gc ++ gpost ++ tail)` >>
     simp[passSimulationDefsTheory.terminates_def, AllCaseEqs()]) >>
  qpat_x_assum `(?n'. terminates _) ==> _` mp_tac >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `run_blocks n C cf (cs with vs_gas_readings := gc ++ gpost ++ tail) =
   run_blocks b C cf (cs with vs_gas_readings := gc ++ gpost ++ tail)` by
    (Cases_on `n <= b`
     >- (sym_tac >> irule (cj 3 venomExecProofsTheory.fuel_mono) >>
         conj_tac
         >- (Cases_on `run_blocks n C cf (cs with vs_gas_readings := gc ++ gpost ++ tail)` >>
             gvs[passSimulationDefsTheory.terminates_def]) >>
         qexists_tac `n` >> simp[]) >>
     irule (cj 3 venomExecProofsTheory.fuel_mono) >> conj_tac
     >- (Cases_on `run_blocks b C cf (cs with vs_gas_readings := gc ++ gpost ++ tail)` >>
         gvs[passSimulationDefsTheory.terminates_def]) >>
     qexists_tac `b` >> simp[]) >>
  `step_inst b C i q = step_inst n C i q` by simp[step_inst_def] >>
  conj_tac >- simp[] >>
  conj_tac >- simp[] >>
  Cases_on `run_blocks b C cf (cs with vs_gas_readings := gc ++ gpost ++ tail)` >>
  gvs[step_inst_def, passSimulationDefsTheory.terminates_def,
      restore_result_def, dft_res_rel_def, AllCaseEqs()]
QED
Finalise native_selected_child_stopped_transport

Theorem native_normalized_target_frontier_replay:
  !body.
  ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
  EVERY (\i. MEM i bi) (done ++ z::later) /\
  EVERY (from_block bi) body /\
  LIST_REL (\h i. h.inst_id = i.inst_id) (done ++ z::later) body /\
  bt = bb with bb_instructions := REPLICATE j pad ++ body /\
  t.vs_inst_idx = j /\
  EVERY (\i. ~is_terminator i.inst_opcode) done /\
  FOLDR (dft_exec_cons b C') OK done t = OK tz /\
  trace_agrees orc (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t)
  ==>
  inv_ev_trace orc p d b C' done
    (t with vs_gas_readings := []) (tz with vs_gas_readings := []) /\
  restore_rel [] (step_inst b C' z tz)
    (ev_step orc p d b C' z (tz with vs_gas_readings := []))
Proof
  gen_tac >> strip_tac >>
  `trace_gas (dftGasFromListTraceDefs$trace_block p d b C' fn'
     (bb with bb_instructions := REPLICATE j pad ++ (done ++ z::later)) t) =
   trace_gas (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t)` by
    (rename1 `EVERY (from_block bi) actual_body` >>
     qspecl_then [`done ++ z::later`, `actual_body`, `t`] mp_tac
       native_normalized_block_observations >>
     simp[] >> disch_then (qspecl_then [`b`, `C'`, `fn'`, `p`, `d`] mp_tac) >> simp[]) >>
  `trace_agrees orc (dftGasFromListTraceDefs$trace_block p d b C' fn'
     (bb with bb_instructions := REPLICATE j pad ++ (done ++ z::later)) t)` by
    metis_tac[trace_agrees_def] >>
  qspecl_then [`done`, `t`, `j`] mp_tac native_prefix_cut >> simp[] >>
  disch_then (qspecl_then [`b`, `C'`, `fn'`, `p`, `d`, `z::later`, `bb`, `pad`] mp_tac) >>
  simp[] >> strip_tac >>
  `trace_agrees orc (dftGasFromListTraceDefs$trace_block p d b C' fn'
     (bb with bb_instructions := REPLICATE j pad ++ done) t) /\
   trace_agrees orc (dftGasFromListTraceDefs$trace_block p d b C' fn'
     (bb with bb_instructions := REPLICATE (j + LENGTH done) pad ++ z::later) tz)` by
    (rule_assum_tac (PURE_REWRITE_RULE [trace_agrees_def, GSYM APPEND_ASSOC, APPEND]) >>
     pure_rewrite_tac[trace_agrees_def, GSYM APPEND_ASSOC, APPEND] >>
     metis_tac[EVERY_APPEND]) >>
  conj_tac
  >- (irule native_fixed_native_prefix >> simp[] >>
      qexistsl_tac [`bb with bb_instructions := REPLICATE j pad ++ done`, `fn'`, `[]`] >>
      simp[DROP_APPEND]) >>
  `trace_agrees orc (((p,d,z.inst_id),fn',z,tz)::
     dftGasFromListTraceDefs$trace_step p d b C' fn' z tz)` by
    (qpat_x_assum `trace_agrees _ (dftGasFromListTraceDefs$trace_block _ _ _ _ _ _ tz)` mp_tac >>
     simp[Once (cj 2 dftGasFromListTraceDefsTheory.trace_defs), get_instruction_def,
          EL_APPEND_EQN, trace_agrees_cons, trace_agrees_append]) >>
  irule (cj 1 dftGasFromListReplayTheory.trace_replay) >>
  qexists_tac `fn'` >> simp[]
QED

(* The selected frontier environment is notation, not a logical definition. *)
val native_inventory_frontierq = ``
  LIST_REL (\f g. g = dft_fn f) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  o1_ctx_shape C /\ o1_ctx_shape C' /\
  MEM fn C.ctx_functions /\ fn' = dft_fn fn /\ dft_fn_rel fn fn' /\
  wf_ssa fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  EVERY inst_wf bb.bb_instructions /\
  EVERY (\i. ~is_alloca_op i.inst_opcode) bb.bb_instructions /\
  EVERY inst_shape_ok bb.bb_instructions /\
  dft_remaining_inv fn bb todo t /\
  (s with vs_gas_readings := []) = (t with vs_gas_readings := []) /\
  dft_head_bubbles (\x y.
    MEM x bb.bb_instructions /\ MEM y bb.bb_instructions /\
    ~is_pseudo x.inst_opcode /\ ~is_pseudo y.inst_opcode /\
    id_before (MAP (\i. i.inst_id) bb.bb_instructions) x.inst_id y.inst_id /\
    ~dft_must_order x y /\ dft_abort_compatible x.inst_opcode y.inst_opcode)
    todo scheduled /\
  EVERY (from_block bb.bb_instructions) frontier_body /\
  LIST_REL (\h x. h.inst_id = x.inst_id) scheduled frontier_body /\
  bt = bb with bb_instructions := REPLICATE j pad ++ frontier_body /\ t.vs_inst_idx = j /\
  ctx_labels_bound C t.vs_labels /\ ctx_labels_bound C' t.vs_labels /\
  ~t.vs_call_ctx.cc_static /\ terminates (exec_block b C' bt t) /\
  gas_count_block b C' bt t <= LENGTH t.vs_gas_readings /\
  LENGTH key_rows = LENGTH (before ++ [z]) /\
  LENGTH site_rows = LENGTH (before ++ [z]) /\ LENGTH certs = LENGTH (before ++ [z]) /\
  (!h. h < LENGTH (before ++ [z]) ==>
    ^native_inventory_Rq
      (trace_gas (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t))
      (EL h (before ++ [z])) (EL h key_rows) (EL h site_rows) (EL h certs)) /\
  ALL_DISTINCT (FLAT key_rows) /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
    (MAP (ALOOKUP (trace_gas (dftGasFromListTraceDefs$trace_block p d b C' fn' bt t)))
      (FLAT key_rows)) g /\
  todo = before ++ z::after /\ scheduled = done ++ z::later /\
  EVERY (\i. ~is_terminator i.inst_opcode) done /\
  EVERY (\i. ~is_terminator i.inst_opcode) before /\
  FOLDR (dft_exec_cons b C') OK done t = OK tz /\
  exec_block b C' bt t = dft_exec_suffix b C' [z] tz /\
  (is_terminator z.inst_opcode \/ ~(?u. step_inst b C' z tz = OK u)) /\
  (((?u. exec_block b C' bt t = OK u) \/
    (?v u. exec_block b C' bt t = IntRet v u)) ==> after = [])``;

Theorem native_event_cut_suffix[local]:
  !A s q. inv_ev_trace orc p d b C A s q ==>
    ev_suffix orc p d b C (A ++ rest) s = ev_suffix orc p d b C rest q
Proof
  Induct >> simp[inv_ev_trace_def, dftGasSimBoundaryTheory.ev_suffix_def] >>
  rpt strip_tac >> simp[] >> metis_tac[]
QED

Theorem native_stopped_suffix_budget_lift[local]:
  !A n b C x q i rest frontpost.
  EVERY (\j. ~is_terminator j.inst_opcode) A /\
  FOLDR (dft_exec_cons n C) OK A x = OK q /\
  (is_terminator i.inst_opcode \/ ~(?u. step_inst n C i q = OK u)) /\
  terminates (dft_exec_suffix n C (A ++ i::rest) x) /\
  (!H h r fp u.
    A ++ i::rest = H ++ h::r /\ A ++ i::frontpost = H ++ h::fp /\
    EVERY (\j. ~is_terminator j.inst_opcode) H /\
    FOLDR (dft_exec_cons n C) OK H x = OK u /\
    h.inst_opcode = INVOKE /\ terminates (step_inst n C h u) ==>
    step_inst b C h u = step_inst n C h u) ==>
  dft_exec_suffix b C (A ++ i::rest) x =
    dft_exec_suffix n C (A ++ i::rest) x
Proof
  Induct >- (
    rpt gen_tac >> simp[] >> strip_tac >>
    `terminates (step_inst n C i x)` by
      (Cases_on `step_inst n C i x` >>
       gvs[dftIndexedExecTheory.dft_exec_suffix_def,
           passSimulationDefsTheory.terminates_def]) >>
    `step_inst b C i x = step_inst n C i x` by
      (Cases_on `i.inst_opcode = INVOKE`
       >- (first_x_assum irule >> simp[] >>
           qexistsl_tac [`[]`, `frontpost`, `rest`] >> simp[]) >>
       simp[step_inst_non_invoke]) >>
    once_rewrite_tac[dftIndexedExecTheory.dft_exec_suffix_def] >>
    simp[] >> Cases_on `step_inst n C i x` >> gvs[]) >>
  rpt gen_tac >> simp[] >> strip_tac >>
  gvs[dftIndexedExecTheory.dft_exec_cons_def, AllCaseEqs()] >> (
  rename1 `step_inst n C h x = OK v` >>
  `step_inst b C h x = OK v` by
    (Cases_on `h.inst_opcode = INVOKE`
     >- (`step_inst b C h x = step_inst n C h x` suffices_by simp[] >>
         first_x_assum irule >>
         simp[passSimulationDefsTheory.terminates_def] >>
         qexistsl_tac [`[]`, `A ++ i::frontpost`, `A ++ i::rest`] >> simp[]) >>
     metis_tac[step_inst_non_invoke]) >>
  once_rewrite_tac[dftIndexedExecTheory.dft_exec_suffix_def] >> simp[] >>
  first_x_assum irule >>
  conj_tac
  >- (qexists_tac `frontpost` >> rpt strip_tac >>
      first_x_assum irule >> simp[] >>
      qexistsl_tac [`h::H`, `fp`, `r`] >>
      simp[dftIndexedExecTheory.dft_exec_cons_def]) >>
  conj_tac
  >- (qpat_x_assum `terminates _` mp_tac >>
      simp[dftIndexedExecTheory.dft_exec_suffix_def]) >>
  qexists_tac `q` >> simp[])
QED

Theorem native_stopped_cut_budget_lift:
  todo = A ++ i::rest /\ P = A ++ i::frontpost /\
  EVERY (\j. ~is_terminator j.inst_opcode) A /\
  FOLDR (dft_exec_cons n C) OK A (s with vs_gas_readings := g ++ tail) = OK q /\
  (is_terminator i.inst_opcode \/ ~(?u. step_inst n C i q = OK u)) /\
  terminates (exec_block n C (bb with
        bb_instructions := REPLICATE s.vs_inst_idx pad ++ todo) (s with vs_gas_readings := g ++
          tail)) /\
  (!H h r fp u.
    todo = H ++ h::r /\ P = H ++ h::fp /\
    EVERY (\j. ~is_terminator j.inst_opcode) H /\
    FOLDR (dft_exec_cons n C) OK H (s with vs_gas_readings := g ++ tail) = OK u /\
    h.inst_opcode = INVOKE /\ terminates (step_inst n C h u) ==>
    step_inst b C h u = step_inst n C h u) ==>
  exec_block b C (bb with
        bb_instructions := REPLICATE s.vs_inst_idx pad ++ todo) (s with vs_gas_readings := g ++
          tail) = exec_block n C (bb with
        bb_instructions := REPLICATE s.vs_inst_idx pad ++ todo) (s with vs_gas_readings := g ++
          tail) /\
  terminates (exec_block b C (bb with
        bb_instructions := REPLICATE s.vs_inst_idx pad ++ todo) (s with vs_gas_readings := g ++
          tail))
Proof
  simp_tac pure_ss [LET_THM] >> strip_tac >>
  `!f. exec_block f C
     (bb with bb_instructions := REPLICATE s.vs_inst_idx pad ++ todo)
     (s with vs_gas_readings := g ++ tail) =
   dft_exec_suffix f C todo (s with vs_gas_readings := g ++ tail)` by
    (gen_tac >> irule dftIndexedExecTheory.dft_exec_suffix_boundary >>
     simp[NoAsms, DROP_APPEND]) >>
  gvs[] >>
  rule_assum_tac (PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
  `dft_exec_suffix b C (A ++ i::rest) (s with vs_gas_readings := g ++ tail) =
   dft_exec_suffix n C (A ++ i::rest) (s with vs_gas_readings := g ++ tail)` by
    (irule native_stopped_suffix_budget_lift >>
     asm_simp_tac bool_ss [] >>
     conj_tac >- (qexists_tac `frontpost` >> first_assum ACCEPT_TAC) >>
     qexists_tac `q` >> asm_simp_tac bool_ss []) >>
  pure_rewrite_tac [GSYM APPEND_ASSOC, APPEND] >> asm_rewrite_tac []
QED

Theorem native_successful_suffix_cut[local]:
  !pre n C x rest.
  EVERY (\i. ~is_terminator i.inst_opcode) pre /\
  ((?u. dft_exec_suffix n C (pre ++ rest) x = OK u) \/
   (?v u. dft_exec_suffix n C (pre ++ rest) x = IntRet v u)) ==>
  ?q. FOLDR (dft_exec_cons n C) OK pre x = OK q /\
      dft_exec_suffix n C (pre ++ rest) x = dft_exec_suffix n C rest q
Proof
  Induct >- simp[] >> rpt gen_tac >> simp_tac bool_ss [EVERY_DEF, APPEND] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?u. step_inst n C h x = OK u` by
    (qpat_x_assum `(?u. dft_exec_suffix _ _ _ _ = OK u) \/ _` mp_tac >>
     simp[dftIndexedExecTheory.dft_exec_suffix_def] >>
     Cases_on `step_inst n C h x` >> simp[] >>
     metis_tac[dft_swap_nonterminator_no_intret]) >>
  qpat_x_assum `(?u. dft_exec_suffix _ _ _ _ = OK u) \/ _` mp_tac >>
  simp[dftIndexedExecTheory.dft_exec_suffix_def] >> strip_tac >>
  first_x_assum (qspecl_then [`n`, `C`, `u with vs_inst_idx := SUC x.vs_inst_idx`, `rest`] mp_tac) >>
  simp[] >> strip_tac >> qexists_tac `q` >>
  simp[dftIndexedExecTheory.dft_exec_cons_def]
QED

Theorem native_pseudo_fold_cases[local]:
  !xs s. EVERY (\i. is_pseudo i.inst_opcode) xs ==>
    (?t. FOLDR (dft_exec_cons b C) OK xs s = OK t) \/
    (?e. FOLDR (dft_exec_cons b C) OK xs s = Error e)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  `~is_terminator h.inst_opcode /\
   ((?u. step_inst b C h s = OK u) \/ (?e. step_inst b C h s = Error e))` by
    (Cases_on `h.inst_opcode = PHI`
     >- simp[step_inst_non_invoke, step_inst_base_def, is_terminator_def] >>
     `is_param_opcode h.inst_opcode` by
       (Cases_on `h.inst_opcode` >> gvs[is_pseudo_def, is_param_opcode_def]) >>
     conj_tac
     >- (Cases_on `h.inst_opcode` >> gvs[is_pseudo_def, is_terminator_def]) >>
     metis_tac[step_inst_param_ok_or_error]) >>
  gvs[dftIndexedExecTheory.dft_exec_cons_def] >> metis_tac[]
QED

Theorem native_pseudo_suffix_skip[local]:
  !xs a bb t br rest.
    EVERY (\i. is_pseudo i.inst_opcode) xs /\
    DROP a.vs_inst_idx bb.bb_instructions = xs ++ rest /\
    DROP t.vs_inst_idx br.bb_instructions = rest /\
    FOLDR (dft_exec_cons n C) OK xs a = OK t ==>
    exec_block n C bb a = exec_block n C br t /\
    trace_gas (dftGasFromListTraceDefs$trace_block p d n C fn bb a) =
      trace_gas (dftGasFromListTraceDefs$trace_block p d n C fn br t) /\
    gas_events_block n C fn.fn_name bb a = gas_events_block n C fn.fn_name br t
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- (gvs[] >> conj_tac
      >- (irule venomExecProofsTheory.exec_block_same_suffix >> simp[]) >>
      conj_tac
      >- (AP_TERM_TAC >> irule native_trace_block_suffix_cong >> simp[]) >>
      irule gas_events_block_suffix_cong >> simp[]) >>
  `a.vs_inst_idx < LENGTH bb.bb_instructions /\
   get_instruction bb a.vs_inst_idx = SOME h` by
    (conj_asm1_tac
     >- (qpat_x_assum `DROP _ _ = (h::xs) ++ rest`
           (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
         simp[LENGTH_DROP]) >>
     qpat_x_assum `DROP _ _ = (h::xs) ++ rest`
       (mp_tac o AP_TERM ``HD:instruction list -> instruction``) >>
     simp[get_instruction_def, HD_DROP]) >>
  `h.inst_opcode <> GAS /\ h.inst_opcode <> INVOKE /\
   ~is_terminator h.inst_opcode` by
    (Cases_on `h.inst_opcode` >> gvs[is_pseudo_def, is_terminator_def]) >>
  gvs[dftIndexedExecTheory.dft_exec_cons_def, AllCaseEqs()] >>
  `DROP (SUC a.vs_inst_idx) bb.bb_instructions =
     xs ++ DROP t.vs_inst_idx br.bb_instructions` by
    (qpat_x_assum `DROP _ _ = h::_`
       (mp_tac o AP_TERM ``DROP 1:instruction list -> instruction list``) >>
     simp[rich_listTheory.DROP_DROP_T, arithmeticTheory.ADD1]) >>
  `exec_block n C bb (t' with vs_inst_idx := SUC a.vs_inst_idx) = exec_block n C br t /\
   trace_gas (dftGasFromListTraceDefs$trace_block p d n C fn bb
      (t' with vs_inst_idx := SUC a.vs_inst_idx)) =
     trace_gas (dftGasFromListTraceDefs$trace_block p d n C fn br t) /\
   gas_events_block n C fn.fn_name bb (t' with vs_inst_idx := SUC a.vs_inst_idx) =
     gas_events_block n C fn.fn_name br t` by
    (first_x_assum irule >> simp[]) >>
  conj_tac
  >- (CONV_TAC (LAND_CONV (REWR_CONV exec_block_def)) >> simp[]) >>
  conj_tac
  >- (CONV_TAC (LAND_CONV (RAND_CONV
        (REWR_CONV (cj 2 dftGasFromListTraceDefsTheory.trace_defs)))) >>
      simp[dftGasFromListTraceDefsTheory.trace_step_noninvoke, visit_gas_def]) >>
  CONV_TAC (LAND_CONV (REWR_CONV gas_events_block_def)) >>
  simp[gas_events_step_def]
QED

Theorem native_pseudo_entry_bridge[local]:
  bb.bb_instructions = pre ++ rest /\
  EVERY (\i. is_pseudo i.inst_opcode) pre /\
  EVERY (\i. ~is_pseudo i.inst_opcode) rest /\
  eval_phis s pre = OK sp /\
  FOLDR (dft_exec_cons b D) OK (DROP (phi_prefix_length pre) pre)
    (sp with vs_inst_idx := phi_prefix_length pre) = OK t /\
  t.vs_inst_idx = LENGTH pre ==>
  !n W C pad fn p d.
    run_block n C bb (s with vs_gas_readings := W) =
      exec_block n C (bb with bb_instructions := REPLICATE (LENGTH pre) pad ++ rest) (t with
        vs_gas_readings := W) /\
    (case eval_phis (s with vs_gas_readings := W) bb.bb_instructions of
       OK u => gas_count_block n C bb
         (u with vs_inst_idx := phi_prefix_length bb.bb_instructions) | _ => 0) =
      gas_count_block n C (bb with bb_instructions := REPLICATE (LENGTH pre) pad ++ rest) (t with
        vs_gas_readings := W) /\
    (case eval_phis (s with vs_gas_readings := W) bb.bb_instructions of
       OK u => trace_gas (dftGasFromListTraceDefs$trace_block p d n C fn bb
         (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)) | _ => []) =
      trace_gas (dftGasFromListTraceDefs$trace_block p d n C fn (bb with bb_instructions :=
        REPLICATE (LENGTH pre) pad ++ rest)
        (t with vs_gas_readings := W)) /\
    (case eval_phis (s with vs_gas_readings := W) bb.bb_instructions of
       OK u => gas_events_block n C fn.fn_name bb
         (u with vs_inst_idx := phi_prefix_length bb.bb_instructions) | _ => []) =
      gas_events_block n C fn.fn_name (bb with bb_instructions := REPLICATE (LENGTH pre) pad ++
        rest) (t with vs_gas_readings := W)
Proof
  strip_tac >> drule_all native_pseudo_phase_readings >> strip_tac >>
  map_every qx_gen_tac [`n`, `ws`, `C`, `pad`, `fn`, `p`, `d`] >>
  simp_tac pure_ss [LET_THM] >>
  `EVERY (\i. i.inst_opcode <> PHI) rest` by
    (fs[EVERY_MEM] >> metis_tac[is_pseudo_def]) >>
  `phi_prefix_length pre <= LENGTH pre` by
    simp[venomExecProofsTheory.phi_prefix_length_le] >>
  `phi_prefix_length pre - LENGTH pre = 0` by decide_tac >>
  `exec_block n C bb ((sp with vs_gas_readings := ws) with
      vs_inst_idx := phi_prefix_length pre) =
      exec_block n C (bb with bb_instructions := REPLICATE (LENGTH pre) pad ++ rest)
        (t with vs_gas_readings := ws) /\
   trace_gas (dftGasFromListTraceDefs$trace_block p d n C fn bb
      ((sp with vs_gas_readings := ws) with vs_inst_idx := phi_prefix_length pre)) =
      trace_gas (dftGasFromListTraceDefs$trace_block p d n C fn
        (bb with bb_instructions := REPLICATE (LENGTH pre) pad ++ rest)
        (t with vs_gas_readings := ws)) /\
   gas_events_block n C fn.fn_name bb
      ((sp with vs_gas_readings := ws) with vs_inst_idx := phi_prefix_length pre) =
      gas_events_block n C fn.fn_name
        (bb with bb_instructions := REPLICATE (LENGTH pre) pad ++ rest)
        (t with vs_gas_readings := ws)` by
    (irule native_pseudo_suffix_skip >>
     qexistsl_tac [`rest`, `DROP (phi_prefix_length pre) pre`] >>
     simp[DROP_APPEND, rich_listTheory.EVERY_DROP, arithmeticTheory.SUB_EQ_0]) >>
  simp[run_block_def, dftIndexedExecTheory.dft_phi_prefix_append,
       dftIndexedExecTheory.dft_eval_phis_append] >>
  metis_tac[gas_events_length]
QED

Theorem native_dft_strict_dom_transport:
  fn' = dft_fn fn /\ dft_fn_rel fn fn' ==>
  (strict_dom_vars_defined fn' x <=> strict_dom_vars_defined fn x)
Proof
  strip_tac >>
  `fn' = fn with fn_blocks := fn'.fn_blocks` by
    (gvs[dft_fn_def] >> pairarg_tac >> simp[]) >>
  qpat_x_assum `fn' = dft_fn fn` kall_tac >>
  `wf_function fn /\ LIST_REL dftScheduleOrder$dft_block_rel fn.fn_blocks fn'.fn_blocks` by
    gvs[dft_fn_rel_def] >>
  `!d n. fn_dominates fn' d n <=> fn_dominates fn d n` by
    metis_tac[dftSsaPreserveTheory.dft_block_rel_dominates] >>
  simp[venomWfPropsTheory.strict_dom_vars_defined_def] >>
  eq_tac >> rpt strip_tac
  >- (drule_all dftSsaPreserveTheory.dft_blocks_member_left >> strip_tac >>
      `ALL_DISTINCT (MAP (\i. i.inst_id) d_bb.bb_instructions)` by
        metis_tac[dftCorrectnessTheory.bb_inst_ids_distinct] >>
      drule_all dftSsaPreserveTheory.dft_block_rel_member >> strip_tac >>
      metis_tac[dftSsaPreserveTheory.dft_block_rel_label,
                dftStructuralTheory.flip_operands_inst_outputs]) >>
  drule_all dftSsaPreserveTheory.dft_blocks_member_right >> strip_tac >>
  drule_all dftSsaPreserveTheory.dft_block_rel_origin >> strip_tac >>
  metis_tac[dftSsaPreserveTheory.dft_block_rel_label,
            dftStructuralTheory.flip_operands_inst_outputs]
QED

(* Whole-block projections keep the silent entry phase behind its boundary. *)
val native_block_gasq = ``\q r n D f bx x.
  case eval_phis x bx.bb_instructions of
    OK z => trace_gas (dftGasFromListTraceDefs$trace_block q r n D f bx
      (z with vs_inst_idx := phi_prefix_length bx.bb_instructions))
  | _ => []``;
val native_block_sitesq = ``\n D f bx x.
  case eval_phis x bx.bb_instructions of
    OK z => gas_events_block n D f.fn_name bx
      (z with vs_inst_idx := phi_prefix_length bx.bb_instructions)
  | _ => []``;
val native_block_packetq = ``\q r bx bx' x K S U.
  ALL_DISTINCT K /\
  EVERY (block_region q r (MAP (\i. i.inst_id)
    (FILTER (\i. ~is_pseudo i.inst_opcode) bx.bb_instructions))) K /\
  LENGTH K = LENGTH S /\
  PERM (MAP THE (FILTER IS_SOME (MAP (ALOOKUP (^native_block_gasq q r b C' fn' bx' x)) K)) ++ U)
    x.vs_gas_readings /\
  (!u. (run_block b C' bx' x) = OK u ==> EVERY IS_SOME (MAP (ALOOKUP (^native_block_gasq q r b C'
    fn' bx' x)) K) /\ U = u.vs_gas_readings) /\
  (!v u. (run_block b C' bx' x) = IntRet v u ==> EVERY IS_SOME (MAP (ALOOKUP (^native_block_gasq q r
    b C' fn' bx' x)) K) /\ U = u.vs_gas_readings) /\
  (!g tail. LIST_REL (\slot w. slot = NONE \/ slot = SOME w) (MAP (ALOOKUP (^native_block_gasq q r b
    C' fn' bx' x)) K) g ==>
    (!n. ?k. k <= LENGTH K /\
      ^native_block_gasq q r n C fn bx (x with vs_gas_readings := g ++ tail) =
        ZIP (TAKE k K, TAKE k g) /\
      ^native_block_sitesq n C fn bx (x with vs_gas_readings := g ++ tail) = TAKE k S) /\
    ((?n. terminates (run_block n C bx (x with vs_gas_readings := g ++ tail))) ==>
      terminates (run_block b C bx (x with vs_gas_readings := g ++ tail)) /\
      dft_res_rel (restore_result [] (run_block b C bx (x with vs_gas_readings := g ++ tail)))
        (restore_result [] (run_block b C' bx' x)) /\
      (((?u. (run_block b C' bx' x) = OK u) \/ (?v u. (run_block b C' bx' x) = IntRet v u)) ==>
        ^native_block_sitesq b C fn bx (x with vs_gas_readings := g ++ tail) = S /\
        (!u. run_block b C bx (x with vs_gas_readings := g ++ tail) = OK u ==>
          u.vs_gas_readings = tail) /\
        (!v u. run_block b C bx (x with vs_gas_readings := g ++ tail) = IntRet v u ==>
          u.vs_gas_readings = tail) /\
        residual_result tail (run_block b C' bx' x) (run_block b C bx (x with vs_gas_readings := g
          ++ tail)))))``;

Theorem native_whole_block_packet_ok[local]:
  !K S U. ^native_block_packetq p d bb bb' x K S U /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
    (MAP (ALOOKUP (^native_block_gasq p d b C' fn' bb' x)) K) g /\
  run_block n C bb (x with vs_gas_readings := g ++ tail) = OK v ==>
  ?u. run_block b C' bb' x = OK u /\
      v = u with vs_gas_readings := tail /\
      ^native_block_gasq p d n C fn bb (x with vs_gas_readings := g ++ tail) = ZIP (K,g) /\
      ^native_block_sitesq n C fn bb (x with vs_gas_readings := g ++ tail) = S
Proof
  map_every qx_gen_tac [`keys`, `sites`, `unused`] >>
  simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  `LENGTH g = LENGTH keys` by metis_tac[LIST_REL_LENGTH, LENGTH_MAP] >>
  qpat_x_assum `!g tail. LIST_REL _ _ g ==> _`
    (qspecl_then [`g`, `tail`] mp_tac) >>
  simp[] >> strip_tac >>
  `terminates (run_block n C bb (x with vs_gas_readings := g ++ tail))` by
    simp[passSimulationDefsTheory.terminates_def] >>
  `terminates (run_block b C bb (x with vs_gas_readings := g ++ tail))` by metis_tac[] >>
  `run_block (MAX b n) C bb (x with vs_gas_readings := g ++ tail) = OK v` by
    (irule venomExecProofsTheory.run_block_fuel_mono >> simp[] >> qexists_tac `n` >> simp[]) >>
  `run_block (MAX b n) C bb (x with vs_gas_readings := g ++ tail) =
     run_block b C bb (x with vs_gas_readings := g ++ tail)` by
    (irule venomExecProofsTheory.run_block_fuel_mono >>
     conj_tac >- (Cases_on `run_block b C bb (x with vs_gas_readings := g ++ tail)` >>
                  fs[passSimulationDefsTheory.terminates_def]) >>
     qexists_tac `b` >> simp[]) >>
  `run_block b C bb (x with vs_gas_readings := g ++ tail) = OK v` by metis_tac[] >>
  `?u. run_block b C' bb' x = OK u /\
       v with vs_gas_readings := [] = u with vs_gas_readings := []` by
    (Cases_on `run_block b C' bb' x` >>
     fs[dft_res_rel_def, restore_result_def] >> metis_tac[]) >>
  `v.vs_gas_readings = tail` by metis_tac[] >>
  qexists_tac `u` >> simp[] >>
  conj_tac >- (qpat_x_assum `v with vs_gas_readings := [] = _` mp_tac >>
                simp[venom_state_component_equality]) >>
  qpat_x_assum `!n'. ?k. _` (qspec_then `n` strip_assume_tac) >>
  `?sp. eval_phis (x with vs_gas_readings := g ++ tail) bb.bb_instructions = OK sp /\
    exec_block n C bb (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions) = OK v` by
    (mp_tac (Q.SPECL [`x with vs_gas_readings := g ++ tail`, `bb.bb_instructions`]
      eval_phis_ok_or_error_defs) >> strip_tac >> fs[run_block_def] >> metis_tac[]) >>
  `sp.vs_gas_readings = g ++ tail` by (drule gas_count_phis_ok >> simp[]) >>
  `gas_count_block n C bb (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions) = k` by
    (mp_tac (cj 2 trace_gas_lengths) >>
     disch_then (qspecl_then [`p`, `d`, `n`, `C`, `fn`, `bb`,
       `sp with vs_inst_idx := phi_prefix_length bb.bb_instructions`] mp_tac) >>
     fs[LENGTH_ZIP, LENGTH_TAKE]) >>
  `DROP k (g ++ tail) = tail` by
    (mp_tac (cj 2 gas_count_suffix) >>
     disch_then (qspecl_then [`n`, `C`, `bb`,
       `sp with vs_inst_idx := phi_prefix_length bb.bb_instructions`] mp_tac) >>
     fs[gas_count_suffix_def]) >>
  `k = LENGTH keys` by
    (qpat_x_assum `DROP k _ = _` (mp_tac o AP_TERM ``LENGTH : bytes32 list -> num``) >>
     fs[LENGTH_DROP] >> decide_tac) >>
  fs[] >>
  `TAKE (LENGTH sites) g = g` by
    (irule TAKE_LENGTH_ID_rwt >> metis_tac[]) >>
  simp[]
QED

Theorem native_blocks_projections[local]:
  lookup_block x.vs_current_bb fn.fn_blocks = SOME bb ==>
  trace_gas (dftGasFromListTraceDefs$trace_blocks p d (SUC n) C fn x) =
    ^native_block_gasq p (SUC d) n C fn bb x ++
    (case run_block n C bb x of
       OK v => if v.vs_halted then [] else
         trace_gas (dftGasFromListTraceDefs$trace_blocks p (SUC d) n C fn v)
     | _ => []) /\
  gas_events_blocks (SUC n) C fn x =
    ^native_block_sitesq n C fn bb x ++
    (case run_block n C bb x of
       OK v => if v.vs_halted then [] else gas_events_blocks n C fn v
     | _ => [])
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`x`, `bb.bb_instructions`] eval_phis_ok_or_error_defs) >>
  strip_tac >>
  simp[Once dftGasFromListTraceDefsTheory.trace_defs, Once gas_events_blocks_def,
       run_block_def, trace_gas_def, MAP_APPEND, FLAT_APPEND] >>
  Cases_on `exec_block n C bb (s' with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  simp[] >> IF_CASES_TAC >> simp[]
QED

Theorem native_stopped_block_packet[local]:
  !keys sites unused.
  ^native_block_packetq p (SUC d) bb bb' x keys sites unused /\
  lookup_block x.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block x.vs_current_bb fn'.fn_blocks = SOME bb' /\
  (!u. run_block b C' bb' x = OK u ==> u.vs_halted) ==>
  (\b. ^native_inventory_Dq p d fn fn' x x keys sites unused) (SUC b)
Proof
  rpt gen_tac >> strip_tac >>
  `!g tail n v.
    LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
      (MAP (ALOOKUP (^native_block_gasq p (SUC d) b C' fn' bb' x)) keys) g /\
    run_block n C bb (x with vs_gas_readings := g ++ tail) = OK v ==>
    v.vs_halted` by
    (rpt strip_tac >> drule_all native_whole_block_packet_ok >>
     strip_tac >> fs[]) >>
  simp_tac (srw_ss()) [LET_THM] >>
  `trace_gas (dftGasFromListTraceDefs$trace_blocks p d (SUC b) C' fn' x) =
    ^native_block_gasq p (SUC d) b C' fn' bb' x` by
    (drule native_blocks_projections >> simp[] >> strip_tac >>
     Cases_on `run_block b C' bb' x` >> fs[]) >>
  `run_blocks (SUC b) C' fn' x =
    (case run_block b C' bb' x of OK u => Halt u | z => z)` by
    (simp[Once run_blocks_unfold] >> Cases_on `run_block b C' bb' x` >> fs[]) >>
  fs[] >>
  conj_tac >- (fs[EVERY_MEM] >> metis_tac[block_region_later]) >>
  conj_tac >- (Cases_on `run_block b C' bb' x` >> fs[]) >>
  rpt gen_tac >> disch_tac >>
  qpat_x_assum `!g tail. LIST_REL _ _ g ==> _`
    (qspecl_then [`g`, `tail`] mp_tac) >> simp[] >> strip_tac >>
  `!n. trace_gas (dftGasFromListTraceDefs$trace_blocks p d (SUC n) C fn
       (x with vs_gas_readings := g ++ tail)) =
       ^native_block_gasq p (SUC d) n C fn bb (x with vs_gas_readings := g ++ tail) /\
     gas_events_blocks (SUC n) C fn (x with vs_gas_readings := g ++ tail) =
       ^native_block_sitesq n C fn bb (x with vs_gas_readings := g ++ tail)` by
    (gen_tac >>
     mp_tac (Q.SPEC `x with vs_gas_readings := g ++ tail`
       (Q.GEN `x` native_blocks_projections)) >>
     simp[] >> strip_tac >>
     Cases_on `run_block n C bb (x with vs_gas_readings := g ++ tail)` >>
     fs[] >> metis_tac[]) >>
  conj_tac
  >- (Cases
      >- (qexists_tac `0` >> simp[trace_gas_def, Once gas_events_blocks_def]) >>
      fs[] >> metis_tac[]) >>
  `!n. run_blocks (SUC n) C fn (x with vs_gas_readings := g ++ tail) =
     (case run_block n C bb (x with vs_gas_readings := g ++ tail) of
        OK u => Halt u | z => z)` by
    (gen_tac >> simp[Once run_blocks_unfold] >>
     Cases_on `run_block n C bb (x with vs_gas_readings := g ++ tail)` >>
     fs[] >> metis_tac[]) >>
  strip_tac >>
  `?n. terminates (run_block n C bb (x with vs_gas_readings := g ++ tail))` by
    (Cases_on `n`
     >- fs[Once run_blocks_def, passSimulationDefsTheory.terminates_def] >>
     qexists_tac `n'` >>
     qpat_x_assum `!n. run_blocks _ _ _ _ = _` (qspec_then `n'` assume_tac) >>
     Cases_on `run_block n' C bb (x with vs_gas_readings := g ++ tail)` >>
     fs[passSimulationDefsTheory.terminates_def]) >>
  qpat_x_assum `(?n. terminates (run_block _ _ _ _)) ==> _` mp_tac >>
  simp[] >> strip_tac >> fs[] >>
  Cases_on `run_block b C bb (x with vs_gas_readings := g ++ tail)` >>
  Cases_on `run_block b C' bb' x` >>
  fs[passSimulationDefsTheory.terminates_def, dft_res_rel_def, restore_result_def,
     residual_result_def] >> metis_tac[]
QED

Theorem native_block_gas_not_later[local]:
  EVERY (\kw. ~later_region p d (FST kw))
    (^native_block_gasq p d n C fn bb x)
Proof
  simp_tac (srw_ss()) [] >> Cases_on `eval_phis x bb.bb_instructions` >> simp[] >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  `MEM (FST kw) (MAP FST (dftGasFromListTraceDefs$trace_block p d n C fn bb
    (v with vs_inst_idx := phi_prefix_length bb.bb_instructions)))` by
    (irule trace_gas_name_mem >> simp[MEM_MAP] >> metis_tac[]) >>
  fs[MEM_MAP] >> drule trace_block_region >>
  metis_tac[block_later_disjoint]
QED

Theorem native_region_append_mask[local]:
  !R O1 O2 K1 K2.
  EVERY (\kw. ~R (FST kw)) O1 /\ EVERY (\kw. R (FST kw)) O2 /\
  EVERY (\k. ~R k) K1 /\ EVERY R K2 ==>
  MAP (ALOOKUP (O1 ++ O2)) (K1 ++ K2) =
    MAP (ALOOKUP O1) K1 ++ MAP (ALOOKUP O2) K2
Proof
  rpt strip_tac >>
  `FILTER (\kw. ~R (FST kw)) O1 = O1 /\
   FILTER (\kw. ~R (FST kw)) O2 = [] /\
   FILTER (\kw. R (FST kw)) O1 = [] /\
   FILTER (\kw. R (FST kw)) O2 = O2` by
    (fs[FILTER_EQ_ID, FILTER_EQ_NIL, EVERY_MEM]) >>
  simp[MAP_APPEND] >> BINOP_TAC
  >- (mp_tac (Q.SPECL [`\k. ~R k`, `K1`, `O1 ++ O2`]
        (Q.GENL [`R`, `keys`, `obs`] ambient_region_mask)) >>
      simp[FILTER_APPEND_DISTRIB]) >>
  mp_tac (Q.SPECL [`R`, `K2'`, `O1 ++ O2`]
    (Q.GENL [`R`, `keys`, `obs`] ambient_region_mask)) >>
  simp[FILTER_APPEND_DISTRIB]
QED

