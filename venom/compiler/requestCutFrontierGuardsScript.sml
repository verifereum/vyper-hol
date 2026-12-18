Theory requestCutFrontierGuards
Ancestors
  requestCutStoppedObservation requestCutRetainedGuard requestCutRetainedCodeEnd
  requestCutCfgFrontierGuard requestCutCfgCodeEnd requestCutReplaySuffix frameJointTransition
  codegenEntrySim unitMemInv codegenSymRel o1PassContract contextCodegenRel
  dftGasOracleDefs dftRunRel dftDefs staticAbortDefs decodeAbortDefs venomInst venomState
  venomExecSemantics venomWf asmIR finite_map words list
  createHaltDefs stateFrame dftGasInvOracleFrame dftGasInvMemoryObservation
  dftGasInvReachSlice dftGasInvFlexibleTrace dftGasToListReachBoundary
  dftContractGas dftCorrectness dftWf dftGasSimLocalBoundary
  requestCutEventAbort venomEffects

Triviality frontier_halt_before_writer:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_run_state_ok initial /\
  ev_reachable orc initial C8 p d fn8 inst t /\
  inv_memory_observation inst.inst_opcode /\
  ev_reachable orc initial C7 p d stopfn create stop /\
  fn8 = dft_fn stopfn /\ stop.vs_current_bb = t.vs_current_bb /\
  lookup_block stop.vs_current_bb stopfn.fn_blocks = SOME stopbb /\
  get_instruction stopbb (SUC stop.vs_inst_idx + n) = SOME inst /\
  MEM create.inst_opcode [CREATE; CREATE2] /\
  ev_step orc p d 0 C7 create stop = Abort ExHalt_abort (halt_state (set_returndata [] stop)) ==>
  Eff_MEMORY NOTIN write_effects inst.inst_opcode
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> strip_tac >>
  mp_tac (Q.INST [`C` |-> `C7`, `C'` |-> `C8`, `fn'` |-> `fn8`]
    inv_reachable_ordered_memory_observation) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`fn7`, `u`, `s0`, `bb`, `bb'`, `pseudos`,
    `srcpre`, `srcpost`, `consumed`, `later`] (map_every assume_tac o CONJUNCTS)) >>
  `EVERY wf_function C7.ctx_functions /\
   EVERY (\f. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
     f.fn_blocks) C7.ctx_functions` by
    (drule o1_ctx_shape_wf_functions >> simp[] >>
     rewrite_tac [EVERY_MEM] >> metis_tac[wf_fn_block_inst_ids_distinct]) >>
  `MEM stopfn C7.ctx_functions /\ wf_function fn7` by
    metis_tac[ev_reachable_function_member, EVERY_MEM] >>
  `stopfn.fn_name = fn7.fn_name` by
    (qpat_assum `fn8 = dft_fn stopfn` mp_tac >>
     qpat_assum `fn8 = dft_fn fn7` mp_tac >> strip_tac >>
     disch_then (mp_tac o Q.AP_TERM `\f. f.fn_name`) >> simp[]) >>
  `stopfn = fn7` by
    (fs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
     metis_tac[all_distinct_map_mem_inj]) >>
  qpat_x_assum `stopfn = fn7` SUBST_ALL_TAC >>
  `u.vs_current_bb = s0.vs_current_bb /\ u.vs_inst_idx = LENGTH pseudos + LENGTH srcpre` by
    (drule inv_ev_prefix_ftrace >> strip_tac >>
     drule_then assume_tac inv_ev_ftrace_current_bb >>
     drule_then assume_tac inv_ev_ftrace_idx >>
     fs[LENGTH_TAKE, LENGTH_DROP] >> decide_tac) >>
  `stopbb = bb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `stopbb = bb` SUBST_ALL_TAC >>
  `get_instruction bb u.vs_inst_idx = SOME inst` by
    simp[get_instruction_def, EL_APPEND_EQN] >>
  `stop.vs_inst_idx < u.vs_inst_idx` by
    (`ALL_DISTINCT bb.bb_instructions` by
       metis_tac[wf_fn_block_inst_ids_distinct, ALL_DISTINCT_MAP] >>
     `u.vs_inst_idx = SUC stop.vs_inst_idx + n` by
       (map_every (fn pat => qpat_assum pat mp_tac)
          [`get_instruction bb u.vs_inst_idx = SOME inst`,
           `get_instruction bb (SUC stop.vs_inst_idx + n) = SOME inst`,
           `ALL_DISTINCT bb.bb_instructions`] >>
        POP_ASSUM_LIST (K all_tac) >>
        simp[get_instruction_def, AllCaseEqs()] >> metis_tac[ALL_DISTINCT_EL_IMP]) >>
     simp[]) >>
  `!fuel. ev_step orc p d fuel C7 create stop =
      Abort ExHalt_abort (halt_state (set_returndata [] stop))` by
    (`create.inst_opcode <> GAS /\ create.inst_opcode <> INVOKE` by fs[MEM] >>
     fs[ev_step_ordinary, step_inst_non_invoke]) >>
  metis_tac[event_visit_after_abort_impossible]
QED

(* At or before the request cut, a stopped check either leads into the
   certified static suffix or leaves an executable primitive terminal. *)
Theorem request_cut_frontier_guards_reloc:
  (cfg_norm_joint_cursors C8 C9 (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  EVERY wf_function C8.ctx_functions /\ raw_reachable initial C8 fn8 inst8 s8 /\
  inst_shape_ok inst8 /\ inst8.inst_opcode <> DRET /\ ~in_revert_forward fn9 s9 /\
  LENGTH s9.vs_requests <= k /\
  (!r. MEM r cpl.cp_regions /\ r.sr_spill_base < r.sr_spill_end ==> eom <= r.sr_spill_base /\
    r.sr_spill_end <= w2n s9.vs_initial_fmp) /\
  mem_inv (\ctx fn i s. LENGTH s.vs_requests <= k ==> lowered_mem_fact eom ctx fn i s) C7 v7 /\
  (guarded ==> code_end_offset_ok
    (\ctx fn i s. raw_reachable v7 ctx fn i s /\ LENGTH s.vs_requests <= k) C7) /\
  (!off. FLOOKUP lo "code_end" = SOME off ==>
    FLOOKUP initial.vs_labels "code_end" = SOME (n2w off)) /\
  (inv_memory_observation inst8.inst_opcode /\ ~in_revert_forward fn8 s8 ==>
    (((?fn7 u ws. raw_reachable v7 C7 fn7 inst8 (u with vs_gas_readings := ws) /\
      ~in_revert_forward fn7 u /\ fn8 = dft_fn fn7 /\
      u.vs_current_bb = s8.vs_current_bb /\ ev_reachable orc initial C7 p d fn7 inst8 u) \/
     (in_static_abort_prefix fn8 s8 /\ !p d fn i t. ev_reachable orc initial C7 p d fn i t ==>
       ?ws. raw_reachable v7 C7 fn i (t with vs_gas_readings := ws))) \/
     (~initial.vs_call_ctx.cc_static /\ ?fn7 bb create s n ws.
       fn8 = dft_fn fn7 /\ s.vs_current_bb = s8.vs_current_bb /\
       lookup_block s.vs_current_bb fn7.fn_blocks = SOME bb /\
       get_instruction bb (SUC s.vs_inst_idx + n) = SOME inst8 /\
       raw_reachable v7 C7 fn7 create (s with vs_gas_readings := ws) /\
       ev_reachable orc initial C7 p d fn7 create s /\
       MEM create.inst_opcode [CREATE; CREATE2] /\
       ev_step orc p d 0 C7 create s =
         Abort ExHalt_abort (halt_state (set_returndata [] s)))) /\
    ev_reachable orc initial C8 p d fn8 inst8 (s8 with vs_gas_readings := initial.vs_gas_readings)) /\
  ((inst9.inst_opcode <> INVOKE /\
     ?post. step_inst 0 C9 inst9 s9 = Halt post \/
            ?a. step_inst 0 C9 inst9 s9 = Abort a post) \/
   (~source_memory_reads_disjoint cpl inst9 s9 \/
    ~context_source_memory_writes_disjoint cpl inst9 s9) \/
   (guarded /\ ?dst x sz src off.
     inst9.inst_opcode = CODECOPY /\ inst9.inst_operands = [dst; Var x; sz] /\
     code_end_var fn9 x /\ eval_operand (Var x) s9 = SOME src /\
     FLOOKUP lo "code_end" = SOME off /\
     ~(w2n (src - n2w off) < dimword (:256) DIV 2)))) /\
  (~in_static_abort_prefix fn9 s9 ==>
   lowered_mem_ok eom (w2n s9.vs_initial_fmp) C9 fn9 inst9 s9 \/
   create_halt_exempt (lowered_mem_fact eom C9) fn9
     (s9 with <|vs_gas_readings := s9.vs_gas_readings ++ pad;
                vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>)) ==>
  ((inv_memory_observation inst9.inst_opcode /\ in_static_abort_prefix fn8 s8 /\
   !p d fn i t. ev_reachable orc initial C7 p d fn i t ==>
     ?ws. raw_reachable v7 C7 fn i (t with vs_gas_readings := ws)) \/
  (context_source_memory_writes_disjoint cpl inst9 s9 /\
   ((~source_memory_reads_disjoint cpl inst9 s9 /\
     ((?fn7 u ws. raw_reachable v7 C7 fn7 inst8 (u with vs_gas_readings := ws) /\
       ~in_revert_forward fn7 u /\ fn8 = dft_fn fn7 /\
       u.vs_current_bb = s8.vs_current_bb /\ ev_reachable orc initial C7 p d fn7 inst8 u /\
       decode_read_at fn7 inst8 u) \/ decode_read_at fn9 inst9 s9)) \/
    (source_memory_reads_disjoint cpl inst9 s9 /\ inst9.inst_opcode <> INVOKE /\
     ?post. step_inst 0 C9 inst9 s9 = Halt post \/
            ?a. step_inst 0 C9 inst9 s9 = Abort a post)))) \/
  (?pad. ~in_static_abort_prefix fn9 s9 /\
    create_halt_exempt (lowered_mem_fact eom C9) fn9
      (s9 with <|vs_gas_readings := s9.vs_gas_readings ++ pad;
                 vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>))
Proof
  disch_then (CONJUNCTS_THEN2 (map_every assume_tac o CONJUNCTS) assume_tac) >>
  Cases_on `inst_mem_ranges inst9 s9 <> [] \/
    ?x. inst9.inst_opcode = CODECOPY /\ MEM (Var x) inst9.inst_operands /\ code_end_var fn9 x`
  >- (drule_all request_cut_stopped_observation >> strip_tac >>
      qpat_x_assum `inv_memory_observation _ /\ ~in_revert_forward _ _ ==> _`
        (drule_all_then (CONJUNCTS_THEN2
          (DISJ_CASES_THEN2
            (DISJ_CASES_THEN2
              (qx_choosel_then [`fn7`, `u`, `ws`] (map_every assume_tac o CONJUNCTS))
              (map_every assume_tac o CONJUNCTS))
            (CONJUNCTS_THEN2 assume_tac
              (qx_choosel_then [`haltfn`, `bb`, `create`, `stop`, `n`, `ws`]
                (map_every assume_tac o CONJUNCTS))))
          assume_tac))
      >- suspend "paired"
      >- (disj1_tac >> disj1_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      suspend "halted") >>
  `source_memory_reads_disjoint cpl inst9 s9 /\
   context_source_memory_writes_disjoint cpl inst9 s9` by
    (irule request_cut_cfg_disjoint_guard >> metis_tac[]) >>
  disj1_tac >> disj2_tac >> simp[] >> metis_tac[MEM]
QED

Resume request_cut_frontier_guards_reloc[paired]:
  `((decode_read_at fn7 inst8 u \/ decode_read_at fn9 inst9 s9 \/
    source_memory_reads_disjoint cpl inst9 s9) /\
   context_source_memory_writes_disjoint cpl inst9 s9) \/
   (?pad. ~in_static_abort_prefix fn9 s9 /\
     create_halt_exempt (lowered_mem_fact eom C9) fn9
       (s9 with <|vs_gas_readings := s9.vs_gas_readings ++ pad;
                  vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>))` suffices_by
    (disch_then (DISJ_CASES_THEN2 (CONJUNCTS_THEN assume_tac)
                  (fn th => disj2_tac >> ACCEPT_TAC th)) >>
     disj1_tac >>
     disj2_tac >> conj_tac >- first_assum ACCEPT_TAC >>
     Cases_on `source_memory_reads_disjoint cpl inst9 s9`
     >- (disj2_tac >> conj_tac >- first_assum ACCEPT_TAC >>
         qpat_x_assum `(inst9.inst_opcode <> INVOKE /\ _) \/ _` mp_tac >>
         asm_simp_tac bool_ss [] >>
         disch_then (DISJ_CASES_THEN2 ACCEPT_TAC strip_assume_tac) >>
         `FLOOKUP initial.vs_labels "code_end" = SOME (n2w off)` by metis_tac[] >>
         `code_end_offset_ok
           (\ctx fn i s. raw_reachable v7 ctx fn i s /\ LENGTH s.vs_requests <= k) C7` by
           metis_tac[] >>
         mp_tac request_cut_retained_code_end_at >>
         (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
         metis_tac[]) >>
     disj1_tac >> conj_tac >- first_assum ACCEPT_TAC >>
     Cases_on `decode_read_at fn9 inst9 s9` >- simp[] >>
     `decode_read_at fn7 inst8 u` by metis_tac[] >>
     disj1_tac >> qexistsl_tac [`fn7`, `u`, `ws`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`fn7` |-> `fn7`, `u` |-> `u`, `pad` |-> `pad`]
    request_cut_retained_memory_guard) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
  simp[]
QED


Resume request_cut_frontier_guards_reloc[halted]:
  `s8.vs_call_ctx = s9.vs_call_ctx` by
    (drule cfg_norm_joint_cursor_execution_frame >>
     disch_then (mp_tac o Q.AP_TERM `\st. st.vs_call_ctx`) >> simp[execution_frame_def]) >>
  `~s8.vs_call_ctx.cc_static` by
    (qpat_assum `ev_reachable orc initial C8 _ _ _ _ _`
       (mp_tac o MATCH_MP inv_ev_reachable_call_ctx) >> simp[]) >>
  `~in_static_abort_prefix fn9 s9` by
    (qpat_assum `s8.vs_call_ctx = s9.vs_call_ctx`
       (fn eq => PURE_REWRITE_TAC [in_static_abort_prefix_def, GSYM eq]) >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `~in_static_abort_prefix fn9 s9 ==> _`
    (drule_then (DISJ_CASES_THEN2 assume_tac assume_tac))
  >- suspend "halted_guard" >>
  disj2_tac >> qexists_tac `pad` >> simp[]
QED

Resume request_cut_frontier_guards_reloc[halted_guard]:
  `context_source_memory_writes_disjoint cpl inst9 s9` by
    drule_all_then ACCEPT_TAC lowered_writes_disjoint >>
  disj1_tac >> disj2_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  Cases_on `source_memory_reads_disjoint cpl inst9 s9`
  >- (disj2_tac >> simp[] >>
      qpat_x_assum `(inst9.inst_opcode <> INVOKE /\ _) \/ _` mp_tac >>
      asm_simp_tac bool_ss [] >>
      disch_then (DISJ_CASES_THEN2 ACCEPT_TAC
        (CONJUNCTS_THEN2 assume_tac
          (qx_choosel_then [`dst`, `x`, `sz`, `src`, `off`]
            (map_every assume_tac o CONJUNCTS)))) >>
      `MEM (Var x) inst9.inst_operands` by simp[] >>
      drule_all_then strip_assume_tac request_cut_cfg_codecopy >>
      `Eff_MEMORY IN write_effects inst8.inst_opcode` by simp[write_effects_def] >>
      `o1_run_state_ok initial` by simp[o1_run_state_ok_def] >>
      mp_tac (Q.INST [`inst` |-> `inst8`, `stopfn` |-> `haltfn`, `stopbb` |-> `bb`,
        `t` |-> `s8 with vs_gas_readings := initial.vs_gas_readings`]
        frontier_halt_before_writer) >>
      simp[] >> metis_tac[]) >>
  `decode_read_at fn9 inst9 s9` by metis_tac[lowered_reads_disjoint] >>
  simp[]
QED

Finalise request_cut_frontier_guards_reloc
