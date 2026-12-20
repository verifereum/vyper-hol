Theory requestCutRetainedGuard
Ancestors
  requestCutCfgFrontierGuard requestCutAbortGuard requestCutAbortObservation
  requestCutReplaySuffix unitMemInv stateFrame contextCodegenRel
  dftGasOracleDefs dftGasInvOracleFrame dftGasInvCrossingProbe dftGasInvMemoryObservation dftRunRel dftDefs
  createHaltDefs staticAbortDefs
  o1PassContract frameJointTransition venomInst venomState words list decodeAbortDefs decodeAbortProps

(* A successful C7 cut supplies the observation even when the C9 walk
   stops at a failed spill guard before attempting the next instruction. *)
Theorem request_cut_retained_memory_guard:
  (cfg_norm_joint_cursors C8 C9 (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  inst_shape_ok inst8 /\ inst8.inst_opcode <> DRET /\ ~in_revert_forward fn9 s9 /\
  LENGTH s9.vs_requests <= k /\
  (!r. MEM r cpl.cp_regions /\ r.sr_spill_base < r.sr_spill_end ==> eom <= r.sr_spill_base /\
    r.sr_spill_end <= w2n s9.vs_initial_fmp) /\
  mem_inv (\ctx fn i s. LENGTH s.vs_requests <= k ==> lowered_mem_fact eom ctx fn i s) C7 v7 /\
  (inv_memory_observation inst8.inst_opcode ==>
    ?ws. raw_reachable v7 C7 fn7 inst8 (u with vs_gas_readings := ws) /\
      ~in_revert_forward fn7 u /\
      fn8 = dft_fn fn7 /\ u.vs_current_bb = s8.vs_current_bb /\
      ev_reachable orc initial C7 p d fn7 inst8 u /\
      ev_reachable orc initial C8 p d fn8 inst8 (s8 with vs_gas_readings := initial.vs_gas_readings))) /\
  (~in_static_abort_prefix fn9 s9 ==>
    lowered_mem_ok eom (w2n s9.vs_initial_fmp) C9 fn9 inst9 s9 \/
    create_halt_exempt (lowered_mem_fact eom C9) fn9
      (s9 with <|vs_gas_readings := s9.vs_gas_readings ++ pad;
                 vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>)) ==>
  ((decode_read_at fn7 inst8 u \/ decode_read_at fn9 inst9 s9 \/
    source_memory_reads_disjoint cpl inst9 s9) /\
   context_source_memory_writes_disjoint cpl inst9 s9) \/
  (?pad. ~in_static_abort_prefix fn9 s9 /\
    create_halt_exempt (lowered_mem_fact eom C9) fn9
      (s9 with <|vs_gas_readings := s9.vs_gas_readings ++ pad;
                 vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>))
Proof
  disch_then (map_every (map_every assume_tac o CONJUNCTS) o CONJUNCTS) >>
  Cases_on `in_static_abort_prefix fn9 s9` >- suspend "static_prefix" >>
  qpat_x_assum `~in_static_abort_prefix fn9 s9 ==> _`
    (drule_then (DISJ_CASES_THEN2 assume_tac assume_tac))
  >- (disj1_tac >> conj_tac
      >- (Cases_on `decode_read_at fn9 inst9 s9` >> simp[] >>
          metis_tac[lowered_reads_disjoint]) >>
      metis_tac[lowered_writes_disjoint]) >>
  disj2_tac >> qexists_tac `pad` >> simp[]
QED

Resume request_cut_retained_memory_guard[static_prefix]:
  disj1_tac >>
  Cases_on `inst_mem_ranges inst9 s9 = []`
  >- fs[inst_mem_ranges_def, source_memory_reads_disjoint_def,
        context_source_memory_writes_disjoint_def] >>
  Cases_on `decode_read_at fn9 inst9 s9`
  >- (simp[context_source_memory_writes_disjoint_def] >>
      drule decode_read_at_opcode >>
      strip_tac >> gvs[codegenRelTheory.source_memory_write_ranges_def]) >>
  drule_all_then (map_every assume_tac o CONJUNCTS) request_cut_cfg_guard_projection >>
  Cases_on `decode_read_at fn7 inst8 u`
  >- (simp[context_source_memory_writes_disjoint_def] >>
      drule decode_read_at_opcode >>
      strip_tac >> gvs[codegenRelTheory.source_memory_write_ranges_def]) >>
  `inv_memory_observation inst8.inst_opcode` by
    metis_tac[inv_memory_observation_covers_ranges] >>
  qpat_x_assum `inv_memory_observation _ ==> _` (drule_then strip_assume_tac) >>
  qpat_x_assum `fn8 = dft_fn fn7` SUBST_ALL_TAC >>
  `s8.vs_requests = s9.vs_requests /\ s8.vs_call_ctx = s9.vs_call_ctx` by
    (drule cfg_norm_joint_cursor_execution_frame >>
     disch_then (fn th =>
       mp_tac (AP_TERM ``\s:venom_state. s.vs_requests`` th) >>
       mp_tac (AP_TERM ``\s:venom_state. s.vs_call_ctx`` th)) >>
     simp[execution_frame_def]) >>
  `initial.vs_call_ctx.cc_static` by
    (qpat_assum `ev_reachable orc initial C8 _ _ _ _ _`
       (mp_tac o MATCH_MP inv_ev_reachable_call_ctx) >>
     simp[] >> disch_then (fn th => fs[th, in_static_abort_prefix_def])) >>
  mp_tac (Q.INST [`src` |-> `fn7`, `dst` |-> `dft_fn fn7`, `u` |-> `u`,
    `t` |-> `s8 with vs_gas_readings := initial.vs_gas_readings`,
    `inst` |-> `inst8`] request_cut_retained_static_oracle) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
  simp[eval_operand_def] >> strip_tac >>
  `!r. MEM r cpl.cp_regions /\ r.sr_spill_base < r.sr_spill_end ==>
      eom <= r.sr_spill_base /\ r.sr_spill_end <= w2n s8.vs_initial_fmp` by metis_tac[] >>
  `~decode_read_at fn7 inst8 (u with vs_gas_readings := ws)` by
    simp[decode_read_at_gas_readings] >>
  `~in_revert_forward fn7 (u with vs_gas_readings := ws)` by fs[in_revert_forward_def] >>
  `(!op. MEM op inst8.inst_operands ==>
      eval_operand op (u with vs_gas_readings := ws) = eval_operand op s8) /\
    (u with vs_gas_readings := ws).vs_initial_fmp = s8.vs_initial_fmp /\
    LENGTH (u with vs_gas_readings := ws).vs_requests <= k` by
    (simp[eval_operand_def] >> metis_tac[]) >>
  `source_memory_reads_disjoint cpl inst8 s8 /\
   context_source_memory_writes_disjoint cpl inst8 s8` by
    (mp_tac (Q.INST [`inst` |-> `inst8`, `fn9` |-> `dft_fn fn7`, `t` |-> `s8`,
        `fn` |-> `fn7`, `u` |-> `u with vs_gas_readings := ws`]
        request_cut_paired_memory_guard) >>
     impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
     simp[]) >>
  `source_memory_reads_disjoint cpl inst9 s9 /\
   context_source_memory_writes_disjoint cpl inst9 s9` by
    (irule request_cut_cfg_disjoint_guard >> metis_tac[]) >>
  simp[]
QED

Finalise request_cut_retained_memory_guard
