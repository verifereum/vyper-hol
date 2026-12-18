Theory requestCutAbortObservation
Ancestors
  requestCutEventAbort requestCutNativeEventCover dftStaticAbortCompletion dftStaticAbortExtension dftStaticAbortTrace
  dftGasOracleInv[qualified] dftDecodePairedRead[qualified]
  createWriterObservationCheck dftGasSimLocalBoundary dftDefs venomEffects
  decodeAbortDefs[qualified]
  dftGasInvMemoryObservation dftGasToListReachBoundary dftGasOracleDefs
  dftContractGas dftRunRel dftWf dftCorrectness o1PassContract unitShapeDefs
  venomExecSemantics venomExecProofs venomInst venomWf venomState list arithmetic

(* On an OK rooted cut the retained source observation exists. This rules
   out the prior-static-write arm of the DFT pointwise correspondence. *)
Theorem request_cut_retained_static_oracle:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  ev_reachable orc initial C7 p d src inst u /\
  ev_reachable orc initial C8 p d dst inst t /\
  dst = dft_fn src /\ u.vs_current_bb = t.vs_current_bb /\
  initial.vs_call_ctx.cc_static /\
  inv_memory_observation inst.inst_opcode /\ inst.inst_opcode <> DRET ==>
  (!op. MEM op inst.inst_operands ==> eval_operand op u = eval_operand op t) /\
  u.vs_initial_fmp = t.vs_initial_fmp /\
  u.vs_requests = t.vs_requests /\ u.vs_outcomes = t.vs_outcomes /\
  (decodeAbortDefs$decode_read_at src inst u ==> decodeAbortDefs$decode_read_at dst inst t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY wf_function C7.ctx_functions /\
   EVERY (\fn. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
     fn.fn_blocks) C7.ctx_functions` by
    (drule o1_ctx_shape_wf_functions >> simp[] >>
     rewrite_tac[EVERY_MEM] >> metis_tac[wf_fn_block_inst_ids_distinct]) >>
  mp_tac (Q.INST [`C` |-> `C7`, `C'` |-> `C8`, `fn'` |-> `dst`]
    inv_static_observation_source_completion_oracle) >>
  (impl_tac
   >- (conj_tac >- metis_tac[inv_remaining_trace_prefix_no_static_writes] >>
       conj_tac >- metis_tac[inv_static_ftrace_no_writes] >>
       rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac
  >- (`src = fn /\ u = sS` by metis_tac[request_cut_event_visit_unique] >>
      gvs[] >>
      strip_tac >>
      mp_tac (Q.INST [`C` |-> `C7`, `bb'` |-> `bb'`, `bb` |-> `bb`,
        `s0` |-> `s0`, `sS` |-> `sS`, `inst` |-> `inst`, `t` |-> `t`,
        `fn` |-> `fn`, `pseudos` |-> `pseudos`, `srcpre` |-> `srcpre`,
        `srcpost` |-> `srcpost`, `consumed` |-> `consumed`, `later` |-> `later`,
        `orc` |-> `orc`, `p` |-> `p`, `d` |-> `d`]
      dftDecodePairedReadTheory.inv_static_observation_decode_read) >>
      impl_tac >-
        (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE ALL_TAC) >>
         asm_simp_tac bool_ss [GSYM APPEND_ASSOC, APPEND, MAP_APPEND, MAP,
           EVERY_APPEND, EVERY_DEF] >> decide_tac) >>
      disch_then ACCEPT_TAC) >>
  suspend "static_write"
QED

Resume request_cut_retained_static_oracle[static_write]:
  `MEM src C7.ctx_functions /\ wf_function src` by
    metis_tac[ev_reachable_function_member, EVERY_MEM] >>
  `src.fn_name = fn.fn_name` by
    (qpat_assum `dst = dft_fn src` mp_tac >>
     qpat_assum `dst = dft_fn fn` mp_tac >> strip_tac >>
     disch_then (mp_tac o Q.AP_TERM `\f. f.fn_name`) >> simp[]) >>
  `src = fn` by
    (fs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
     metis_tac[all_distinct_map_mem_inj]) >>
  qpat_x_assum `src = fn` SUBST_ALL_TAC >>
  `bb.bb_label = sX.vs_current_bb` by fs[dft_remaining_inv_def] >>
  `u.vs_current_bb = sX.vs_current_bb` by
    metis_tac[lookup_block_label] >>
  `active_inst fn inst u` by
    (qpat_assum `ev_reachable orc initial C7 p d fn inst u` mp_tac >>
     rewrite_tac[Once ev_reachable_cases] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `get_instruction bb u.vs_inst_idx = SOME inst` by
    (drule_all_then strip_assume_tac active_inst_lookup_distinct >> gvs[]) >>
  `u.vs_inst_idx = LENGTH pseudos + LENGTH (a ++ x0::b)` by
    (`u.vs_inst_idx < LENGTH bb.bb_instructions /\
       EL u.vs_inst_idx bb.bb_instructions = inst` by gvs[get_instruction_def] >>
     `LENGTH pseudos + LENGTH (a ++ x0::b) < LENGTH bb.bb_instructions /\
      EL (LENGTH pseudos + LENGTH (a ++ x0::b)) bb.bb_instructions = inst` by
       simp[EL_APPEND_EQN] >>
     `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
       metis_tac[wf_fn_block_inst_ids_distinct] >>
     `ALL_DISTINCT bb.bb_instructions` by
       metis_tac[ALL_DISTINCT_MAP] >>
     metis_tac[ALL_DISTINCT_EL_IMP]) >>
  `sX.vs_inst_idx < u.vs_inst_idx` by simp[] >>
  metis_tac[event_visit_after_abort_impossible]
QED

Finalise request_cut_retained_static_oracle

Theorem request_cut_retained_observation_decode:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  ev_reachable orc initial C7 p d src inst u /\
  ev_reachable orc initial C8 p d dst inst t /\
  dst = dft_fn src /\ u.vs_current_bb = t.vs_current_bb /\
  inv_memory_observation inst.inst_opcode /\ inst.inst_opcode <> DRET ==>
  (!op. MEM op inst.inst_operands ==> eval_operand op u = eval_operand op t) /\
  u.vs_initial_fmp = t.vs_initial_fmp /\
  (?extra. (Eff_MEMORY IN write_effects inst.inst_opcode ==> extra = []) /\
    ((u.vs_requests = t.vs_requests ++ extra /\
      u.vs_outcomes = DROP (LENGTH extra) t.vs_outcomes) \/
     (t.vs_requests = u.vs_requests ++ extra /\
      t.vs_outcomes = DROP (LENGTH extra) u.vs_outcomes))) /\
  (decodeAbortDefs$decode_read_at src inst u ==> decodeAbortDefs$decode_read_at dst inst t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY wf_function C7.ctx_functions /\
   EVERY (\fn. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
     fn.fn_blocks) C7.ctx_functions` by
    (drule o1_ctx_shape_wf_functions >> simp[] >>
     rewrite_tac[EVERY_MEM] >> metis_tac[wf_fn_block_inst_ids_distinct]) >>
  Cases_on `initial.vs_call_ctx.cc_static`
  >- (drule_all request_cut_retained_static_oracle >> strip_tac >> simp[]) >>
  `o1_run_state_ok initial` by simp[o1_run_state_ok_def] >>
  drule_all dftGasOracleInvTheory.inv_reachable_memory_observation_decode_or_create_halt >>
  disch_then (qx_choosel_then [`fn`, `bb`, `bb'`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `(?sS. ev_reachable _ _ _ _ _ _ _ _ /\ _) \/ _`
    (DISJ_CASES_THEN2 (qx_choose_then `sS` (map_every assume_tac o CONJUNCTS))
      (qx_choosel_then [`create`, `sH`, `n`] (map_every assume_tac o CONJUNCTS)))
  >- (`fn = src /\ sS = u` by metis_tac[request_cut_event_visit_unique] >>
      qpat_x_assum `fn = src` SUBST_ALL_TAC >>
      qpat_x_assum `sS = u` SUBST_ALL_TAC >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      Cases_on `Eff_MEMORY IN write_effects inst.inst_opcode`
      >- (drule_all paired_memory_writer_oracle >>
          disch_then (fn th =>
            qexists_tac `[]` >>
            simp_tac (srw_ss()) [th, APPEND_NIL, LENGTH, DROP_0])) >>
      qpat_x_assum `?extra. _` (qx_choose_then `extra` assume_tac) >>
      qexists_tac `extra` >> conj_tac >- asm_simp_tac bool_ss [] >>
      qpat_assum `(_ /\ _) \/ (_ /\ _)` (ACCEPT_TAC o REWRITE_RULE [Once DISJ_COMM])) >>
  suspend "create_halt"
QED

Resume request_cut_retained_observation_decode[create_halt]:
  `MEM src C7.ctx_functions /\ wf_function fn` by
    metis_tac[ev_reachable_function_member, EVERY_MEM] >>
  `src.fn_name = fn.fn_name` by
    (qpat_assum `dst = dft_fn src` mp_tac >>
     qpat_assum `dst = dft_fn fn` mp_tac >> strip_tac >>
     disch_then (mp_tac o Q.AP_TERM `\f. f.fn_name`) >> simp[]) >>
  `src = fn` by
    (fs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
     metis_tac[all_distinct_map_mem_inj]) >>
  qpat_x_assum `src = fn` SUBST_ALL_TAC >>
  `active_inst fn inst u` by
    (qpat_assum `ev_reachable orc initial C7 p d fn inst u` mp_tac >>
     rewrite_tac[Once ev_reachable_cases] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` by simp[] >>
  `get_instruction bb u.vs_inst_idx = SOME inst` by
    (drule_all_then strip_assume_tac active_inst_lookup_distinct >> gvs[]) >>
  `sH.vs_inst_idx < u.vs_inst_idx` by
    (`ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
       metis_tac[wf_fn_block_inst_ids_distinct, lookup_block_MEM] >>
     `ALL_DISTINCT bb.bb_instructions` by metis_tac[ALL_DISTINCT_MAP] >>
     `u.vs_inst_idx = SUC sH.vs_inst_idx + n` by
       (gvs[get_instruction_def] >> metis_tac[ALL_DISTINCT_EL_IMP]) >>
     simp[]) >>
  `!fuel. ev_step orc p d fuel C7 create sH =
      Abort ExHalt_abort (halt_state (set_returndata [] sH))` by
    (`create.inst_opcode <> GAS /\ create.inst_opcode <> INVOKE` by fs[MEM] >>
     fs[ev_step_ordinary, step_inst_non_invoke]) >>
  metis_tac[event_visit_after_abort_impossible]
QED

Finalise request_cut_retained_observation_decode

Theorem request_cut_retained_abort_observation:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  ev_reachable orc initial C7 p d src inst u /\
  ev_reachable orc initial C8 p d dst inst t /\
  dst = dft_fn src /\ u.vs_current_bb = t.vs_current_bb /\
  inv_memory_observation inst.inst_opcode /\ inst.inst_opcode <> DRET ==>
  (!op. MEM op inst.inst_operands ==> eval_operand op u = eval_operand op t) /\
  u.vs_initial_fmp = t.vs_initial_fmp /\
  (?extra. (Eff_MEMORY IN write_effects inst.inst_opcode ==> extra = []) /\
    ((u.vs_requests = t.vs_requests ++ extra /\
      u.vs_outcomes = DROP (LENGTH extra) t.vs_outcomes) \/
     (t.vs_requests = u.vs_requests ++ extra /\
      t.vs_outcomes = DROP (LENGTH extra) u.vs_outcomes)))
Proof
  strip_tac >> drule_all request_cut_retained_observation_decode >> simp[]
QED
