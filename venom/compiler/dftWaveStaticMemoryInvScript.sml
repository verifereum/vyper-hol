(* DFT memory observations on the raw-FMP wave, with actual static aborts. *)
Theory dftWaveStaticMemoryInv
Ancestors
  o2PassContract o2UnitShapeDefs
  dftDecodePairedRead dftGasOracleInv dftGasInvMemoryRanges dftGasInvTerminalReach
  dftGasInvForwardActive dftGasInvCrossingProbe dftGasInvPairedHistory
  dftGasOracleDefs dftRunRel dftScheduleOrder dftDefs o1PassContract
  unitMemInv unitShapeDefs contextCodegenRel venomExecSemantics
  dftStaticAbortCompletion dftStaticAbortInterval dftStaticAbortExtension dftStaticAbortTrace
  dftGasInvOracleFrame staticAbortDefs staticShadowEventReachable
  dftGasInvFlexibleTrace dftGasToListReachBoundary venomInst venomState list
  dftCreateHaltCore venomRunBounded dftGasAheadDefs dftContractGas createHaltDefs words rich_list

Theorem inv_observation_range_transfer[local]:
  o1_ctx_shape_at shape C /\ MEM fn C.ctx_functions /\
  dft_fn_rel fn (dft_fn fn) /\
  active_inst fn inst sS /\ active_inst (dft_fn fn) inst t /\
  sS.vs_current_bb = t.vs_current_bb /\
  sS.vs_initial_fmp = t.vs_initial_fmp /\
  inst_mem_ranges inst sS = inst_mem_ranges inst t /\
  (in_revert_forward fn sS \/
   EVERY (\(off,len). P sS.vs_initial_fmp off len)
     (inst_mem_ranges inst sS)) ==>
  in_revert_forward (dft_fn fn) t \/
  EVERY (\(off,len). P t.vs_initial_fmp off len)
    (inst_mem_ranges inst t)
Proof
  strip_tac >- (disj1_tac >> irule inv_forward_active_at >> metis_tac[]) >>
  metis_tac[]
QED

(* One extraction serves preservation and the available-source-write API. *)
Theorem inv_wave_static_observation_classification[local]:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape_at shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  s.vs_call_ctx.cc_static /\ ev_reachable orc s C' p d fn' inst t ==>
  lowered_mem_fact eom C' fn' inst t \/
  (?fn sS. MEM fn C.ctx_functions /\ fn' = dft_fn fn /\ dft_fn_rel fn fn' /\
    ev_reachable orc s C p d fn inst sS /\ sS.vs_requests = t.vs_requests /\
    (in_static_abort_prefix fn sS ==> in_static_abort_prefix fn' t) /\
    (lowered_mem_fact eom C fn inst sS ==> lowered_mem_fact eom C' fn' inst t)) \/
  (in_static_abort_prefix fn' t /\
   ?fn x0 s_x0. MEM fn C.ctx_functions /\ fn' = dft_fn fn /\
     dft_fn_rel fn fn' /\ ev_reachable orc s C p d fn x0 s_x0 /\
     active_inst fn x0 s_x0 /\ static_abort_terminal_opcode x0.inst_opcode /\
     s_x0.vs_call_ctx.cc_static /\
     IS_SOME (eval_operands x0.inst_operands s_x0))
Proof
  strip_tac >>
  `active_inst fn' inst t` by
    (qpat_assum `ev_reachable orc s C' p d fn' inst t` mp_tac >>
     rewrite_tac[Once ev_reachable_cases] >> metis_tac[]) >>
  Cases_on `inv_memory_observation inst.inst_opcode`
  >- (Cases_on `inst.inst_opcode = DRET`
      >- suspend "dret" >>
      mp_tac (Q.INST [`initial` |-> `s`] inv_static_observation_source_completion_oracle_at) >>
      impl_tac
      >- (conj_tac >- metis_tac[inv_remaining_trace_prefix_no_static_writes_at] >>
          conj_tac >- metis_tac[inv_static_ftrace_no_writes] >>
          metis_tac[]) >>
      strip_tac >- suspend "observation" >> suspend "write") >>
  suspend "nonobservation"
QED

Resume inv_wave_static_observation_classification[nonobservation]:
  `inst_mem_ranges inst t = []` by
    metis_tac[inv_memory_observation_covers_ranges] >>
  disj1_tac >> simp[lowered_mem_fact_def, lowered_mem_ok_def]
QED

Resume inv_wave_static_observation_classification[dret]:
  drule_all inv_reachable_dret_exact_static >> strip_tac >>
  `active_inst fn inst t` by
    (qpat_assum `ev_reachable orc s C p d fn inst t` mp_tac >>
     rewrite_tac[Once ev_reachable_cases] >> metis_tac[]) >>
  `~in_static_abort_prefix fn t` by
    (strip_tac >> fs[in_static_abort_prefix_def] >>
     `get_instruction bb t.vs_inst_idx = SOME inst` by
       (`ALL_DISTINCT (fn_labels fn)` by
          metis_tac[dft_fn_rel_def, venomWfTheory.wf_function_def] >>
        drule_all active_inst_lookup_distinct >> strip_tac >> gvs[]) >>
     gvs[static_abort_at_def, static_abort_pair_def] >>
     (Cases_on `t.vs_inst_idx = j`
      >- gvs[get_instruction_def] >>
      `t.vs_inst_idx < j` by decide_tac >>
      qpat_x_assum `!k i. _` (qspecl_then [`t.vs_inst_idx`, `inst`] mp_tac) >>
      simp[is_terminator_def])) >>
  disj2_tac >> disj1_tac >> qexistsl [`fn`, `t`] >> simp[] >>
  simp[lowered_mem_fact_def, lowered_mem_ok_def, decodeAbortDefsTheory.decode_read_at_def] >>
  mp_tac (BETA_RULE (Q.INST
    [`sS` |-> `t`, `P` |-> `\fmp off len. len = 0 \/ off + len <= eom \/ w2n fmp <= off`]
    inv_observation_range_transfer)) >> simp[] >> metis_tac[]
QED

Resume inv_wave_static_observation_classification[observation]:
  `sS.vs_current_bb = s0.vs_current_bb` by
    (`inv_ev_ftrace orc p d C srcpre s0 sS` by
       (irule (iffRL inv_ev_ftrace_slice) >>
        qexistsl [`pseudos`, `inst::srcpost`, `bb`] >> simp[APPEND_ASSOC]) >>
     metis_tac[dftGasInvFlexibleTraceTheory.inv_ev_ftrace_current_bb]) >>
  `inst_mem_ranges inst sS = inst_mem_ranges inst t` by
    metis_tac[inv_non_dret_ranges_cong] >>
  disj2_tac >> disj1_tac >> qexistsl [`fn`, `sS`] >> simp[] >> conj_tac
  >- (strip_tac >> fs[in_static_abort_prefix_def] >>
      `static_abort_at bb (LENGTH pseudos + LENGTH srcpre)` by gvs[] >>
      `static_abort_at bb' (LENGTH pseudos + LENGTH consumed)` by
        (irule inv_source_prefix_target_abort >> simp[] >>
         goal_assum (drule_at Any) >> simp[] >>
         goal_assum (drule_at Any) >> simp[APPEND_ASSOC] >>
         qexistsl_tac [`fn`, `t.vs_current_bb`, `shape`] >> gvs[]) >>
      `t.vs_call_ctx.cc_static` by metis_tac[static_shadow_ev_reachable] >>
      simp[in_static_abort_prefix_def, arithmeticTheory.ADD_COMM] >> gvs[]) >>
  rewrite_tac[lowered_mem_fact_def, lowered_mem_ok_def] >> strip_tac
  >- (disj1_tac >> irule inv_forward_active_at >> metis_tac[])
  >- (disj2_tac >> disj1_tac >> irule inv_static_observation_decode_read_at >>
      metis_tac[]) >>
  disj2_tac >> disj2_tac >>
  qpat_assum `sS.vs_initial_fmp = t.vs_initial_fmp`
    (fn th => PURE_REWRITE_TAC [SYM th]) >>
  qpat_assum `inst_mem_ranges inst sS = inst_mem_ranges inst t`
    (fn th => PURE_REWRITE_TAC [SYM th]) >>
  first_assum ACCEPT_TAC
QED

Resume inv_wave_static_observation_classification[write]:
  `in_static_abort_prefix fn' t` by
    (drule_all_then ACCEPT_TAC inv_missing_write_static_abort_prefix_at) >>
  disj2_tac >> disj2_tac >> conj_tac
  >- first_assum ACCEPT_TAC >>
  qexistsl [`fn`, `x0`, `sX`] >> simp[]
QED

Finalise inv_wave_static_observation_classification[local]

Theorem dft_static_lowered_mem_violation_source_write_at:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape_at shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t ==>
     lowered_mem_fact eom C fn inst t) /\
  s.vs_call_ctx.cc_static /\
  ev_reachable orc s C' p d fn' inst t /\
  ~lowered_mem_fact eom C' fn' inst t ==>
  in_static_abort_prefix fn' t /\
  ?fn x0 s_x0. ev_reachable orc s C p d fn x0 s_x0 /\
    static_abort_terminal_opcode x0.inst_opcode /\
    s_x0.vs_call_ctx.cc_static /\
    IS_SOME (eval_operands x0.inst_operands s_x0)
Proof
  strip_tac >> drule_all inv_wave_static_observation_classification >>
  metis_tac[]
QED

Theorem dft_static_lowered_mem_violation_source_write:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t ==>
     lowered_mem_fact eom C fn inst t) /\
  s.vs_call_ctx.cc_static /\
  ev_reachable orc s C' p d fn' inst t /\
  ~lowered_mem_fact eom C' fn' inst t ==>
  in_static_abort_prefix fn' t /\
  ?fn x0 s_x0. ev_reachable orc s C p d fn x0 s_x0 /\
    static_abort_terminal_opcode x0.inst_opcode /\
    s_x0.vs_call_ctx.cc_static /\
    IS_SOME (eval_operands x0.inst_operands s_x0)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] dft_static_lowered_mem_violation_source_write_at))
QED

Theorem lowered_inv_under_requests_at:
  !t inst fn' d p eom k orc s C' C.
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape_at shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  (!p d fn inst u.
     ev_reachable orc s C p d fn inst u /\ LENGTH u.vs_requests <= k ==>
     in_static_abort_prefix fn u \/ lowered_mem_fact eom C fn inst u) /\
  ev_reachable orc s C' p d fn' inst (t with vs_gas_readings := s.vs_gas_readings) /\
  (~s.vs_call_ctx.cc_static ==>
   ~lowered_mem_fact eom C' fn' inst t ==>
   !bb' m.
     lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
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
     | r :: _ => r) /\
  LENGTH t.vs_requests <= k ==>
  in_static_abort_prefix fn' t \/ lowered_mem_fact eom C' fn' inst t \/
  ?bb. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\
    create_halt_exempt
      (\fn' i u. lowered_mem_fact eom C' fn' i u /\
        ((?fn7 bb create stop n.
            fn' = dft_fn fn7 /\ stop.vs_current_bb = t.vs_current_bb /\
            lookup_block stop.vs_current_bb fn7.fn_blocks = SOME bb /\
            get_instruction bb (SUC stop.vs_inst_idx + n) = SOME inst /\
            ev_reachable orc s C p d fn7 create stop /\
            MEM create.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok create stop) \/
         inst_create_size_ok i u)) fn'
      (t with <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb t;
                vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>) /\
    ?j fn7 bb7 c sr q.
      create_halt_run
        (\fn' i u. lowered_mem_fact eom C' fn' i u /\
          ((?fn7 bb create stop n.
              fn' = dft_fn fn7 /\ stop.vs_current_bb = t.vs_current_bb /\
              lookup_block stop.vs_current_bb fn7.fn_blocks = SOME bb /\
              get_instruction bb (SUC stop.vs_inst_idx + n) = SOME inst /\
              ev_reachable orc s C p d fn7 create stop /\
              MEM create.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok create stop) \/
           inst_create_size_ok i u)) fn' bb j {}
        (t with <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb t;
                  vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>) /\
      get_instruction bb j = SOME c /\
      fn' = dft_fn fn7 /\ sr.vs_current_bb = t.vs_current_bb /\
      lookup_block sr.vs_current_bb fn7.fn_blocks = SOME bb7 /\
      get_instruction bb7 (SUC sr.vs_inst_idx + q) = SOME inst /\
      ev_reachable orc s C p d fn7 c sr /\ MEM c.inst_opcode [CREATE; CREATE2] /\
      LENGTH sr.vs_requests <= k /\
      (ev_step orc p d 0 C c sr = Abort ExHalt_abort (halt_state (set_returndata [] sr)) \/
       LENGTH sr.vs_requests = k /\
       ?u. ev_step orc p d 0 C c sr = OK u /\ k < LENGTH u.vs_requests)
Proof
  rpt gen_tac >> strip_tac >> Cases_on `s.vs_call_ctx.cc_static`
  >- (mp_tac (Q.INST [`t` |-> `t with vs_gas_readings := s.vs_gas_readings`]
        inv_wave_static_observation_classification) >>
      simp[] >>
      `in_static_abort_prefix fn' (t with vs_gas_readings := s.vs_gas_readings) <=>
       in_static_abort_prefix fn' t` by simp[in_static_abort_prefix_def] >>
      strip_tac >> metis_tac[]) >>
  Cases_on `lowered_mem_fact eom C' fn' inst t` >> simp[] >>
  disj2_tac >>
  `!p d fn inst u. ev_reachable orc s C p d fn inst u /\ LENGTH u.vs_requests <= k ==>
     lowered_mem_fact eom C fn inst u` by
    (rpt strip_tac >>
     `~u.vs_call_ctx.cc_static` by metis_tac[inv_ev_reachable_nonstatic] >>
     metis_tac[in_static_abort_prefix_def]) >>
  mp_tac (SPEC_ALL dft_create_halt_core) >> simp[] >>
  disch_then irule >> first_assum ACCEPT_TAC
QED

Theorem lowered_inv_under_requests:
  !t inst fn' d p eom k orc s C' C.
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  (!p d fn inst u.
     ev_reachable orc s C p d fn inst u /\ LENGTH u.vs_requests <= k ==>
     in_static_abort_prefix fn u \/ lowered_mem_fact eom C fn inst u) /\
  ev_reachable orc s C' p d fn' inst (t with vs_gas_readings := s.vs_gas_readings) /\
  (~s.vs_call_ctx.cc_static ==>
   ~lowered_mem_fact eom C' fn' inst t ==>
   !bb' m.
     lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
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
     | r :: _ => r) /\
  LENGTH t.vs_requests <= k ==>
  in_static_abort_prefix fn' t \/ lowered_mem_fact eom C' fn' inst t \/
  ?bb. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\
    create_halt_exempt
      (\fn' i u. lowered_mem_fact eom C' fn' i u /\
        ((?fn7 bb create stop n.
            fn' = dft_fn fn7 /\ stop.vs_current_bb = t.vs_current_bb /\
            lookup_block stop.vs_current_bb fn7.fn_blocks = SOME bb /\
            get_instruction bb (SUC stop.vs_inst_idx + n) = SOME inst /\
            ev_reachable orc s C p d fn7 create stop /\
            MEM create.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok create stop) \/
         inst_create_size_ok i u)) fn'
      (t with <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb t;
                vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>) /\
    ?j fn7 bb7 c sr q.
      create_halt_run
        (\fn' i u. lowered_mem_fact eom C' fn' i u /\
          ((?fn7 bb create stop n.
              fn' = dft_fn fn7 /\ stop.vs_current_bb = t.vs_current_bb /\
              lookup_block stop.vs_current_bb fn7.fn_blocks = SOME bb /\
              get_instruction bb (SUC stop.vs_inst_idx + n) = SOME inst /\
              ev_reachable orc s C p d fn7 create stop /\
              MEM create.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok create stop) \/
           inst_create_size_ok i u)) fn' bb j {}
        (t with <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb t;
                  vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>) /\
      get_instruction bb j = SOME c /\
      fn' = dft_fn fn7 /\ sr.vs_current_bb = t.vs_current_bb /\
      lookup_block sr.vs_current_bb fn7.fn_blocks = SOME bb7 /\
      get_instruction bb7 (SUC sr.vs_inst_idx + q) = SOME inst /\
      ev_reachable orc s C p d fn7 c sr /\ MEM c.inst_opcode [CREATE; CREATE2] /\
      LENGTH sr.vs_requests <= k /\
      (ev_step orc p d 0 C c sr = Abort ExHalt_abort (halt_state (set_returndata [] sr)) \/
       LENGTH sr.vs_requests = k /\
       ?u. ev_step orc p d 0 C c sr = OK u /\ k < LENGTH u.vs_requests)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] lowered_inv_under_requests_at))
QED

Theorem dft_ev_lowered_inv_wave_static_abort_under_requests:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  s.vs_call_ctx.cc_static /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t /\ P t.vs_requests ==>
     (in_static_abort_prefix fn t \/ lowered_mem_fact eom C fn inst t)) ==>
  !p d fn inst t. ev_reachable orc s C' p d fn inst t /\ P t.vs_requests ==>
    (in_static_abort_prefix fn t \/ lowered_mem_fact eom C' fn inst t)
Proof
  strip_tac >> rpt strip_tac >>
  drule_all (REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inv_wave_static_observation_classification)) >>
  metis_tac[]
QED

Theorem dft_ev_lowered_mem_violation_source_effect:
  !t inst fn' d p eom orc s C' C.
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t ==>
     lowered_mem_fact eom C fn inst t) /\
  ev_reachable orc s C' p d fn' inst (t with vs_gas_readings := s.vs_gas_readings) /\
  ~lowered_mem_fact eom C' fn' inst t /\
  (~s.vs_call_ctx.cc_static ==>
   !bb' m.
     lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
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
     | r :: _ => r) ==>
  (in_static_abort_prefix fn' t /\
   ?fn x0 s_x0. MEM fn C.ctx_functions /\ fn' = dft_fn fn /\
     dft_fn_rel fn fn' /\ ev_reachable orc s C p d fn x0 s_x0 /\
     active_inst fn x0 s_x0 /\
     static_abort_terminal_opcode x0.inst_opcode /\
     s_x0.vs_call_ctx.cc_static /\
     IS_SOME (eval_operands x0.inst_operands s_x0)) \/
  (~s.vs_call_ctx.cc_static /\
   ?fn7 c sr. fn' = dft_fn fn7 /\ ev_reachable orc s C p d fn7 c sr /\
     MEM c.inst_opcode [CREATE; CREATE2] /\
     LENGTH sr.vs_requests <= LENGTH t.vs_requests /\
     (ev_step orc p d 0 C c sr = Abort ExHalt_abort (halt_state (set_returndata [] sr)) \/
      LENGTH sr.vs_requests = LENGTH t.vs_requests /\
      ?u. ev_step orc p d 0 C c sr = OK u /\ LENGTH t.vs_requests < LENGTH u.vs_requests))
Proof
  rpt gen_tac >> strip_tac >> Cases_on `s.vs_call_ctx.cc_static` >> simp[]
  >- (`in_static_abort_prefix fn' (t with vs_gas_readings := s.vs_gas_readings) <=>
       in_static_abort_prefix fn' t` by simp[in_static_abort_prefix_def] >>
      drule_all (REWRITE_RULE [o1_ctx_shape_at_o1]
        (Q.INST [`shape` |-> `ShapeO1`] inv_wave_static_observation_classification)) >>
      simp[lowered_mem_fact_gas_readings] >> metis_tac[]) >>
  disj2_tac >>
  `~in_static_abort_prefix fn' t` by
    (drule_all inv_ev_reachable_nonstatic >> simp[in_static_abort_prefix_def]) >>
  mp_tac (Q.SPECL [`t`, `inst`, `fn'`, `d`, `p`, `eom`, `LENGTH t.vs_requests`,
                  `orc`, `s`, `C'`, `C`] lowered_inv_under_requests) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  simp[] >> strip_tac >> qexistsl [`fn7`, `c`, `sr`] >> simp[]
QED
