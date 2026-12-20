Theory requestCutStaticObservation
Ancestors
  dftStaticAbortCompletion dftStaticAbortExtension dftStaticAbortTrace dftGasInvMemoryObservation
  dftGasInvPairedHistory dftGasInvFlexibleTrace dftGasInvTerminalReach dftGasOracleDefs dftRunRel dftDefs
  o1PassContract staticAbortDefs venomInst venomState list

(* A scheduled observation can precede a C7 static write or a halting CREATE. *)
Theorem request_cut_observation_or_static_write:
  !C7 C8 initial orc p d fn8 inst t.
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  ev_reachable orc initial C8 p d fn8 inst t /\
  inv_memory_observation inst.inst_opcode /\ inst.inst_opcode <> DRET ==>
  (?fn7 u. ev_reachable orc initial C7 p d fn7 inst u /\ fn8 = dft_fn fn7 /\
    u.vs_current_bb = t.vs_current_bb /\ u.vs_initial_fmp = t.vs_initial_fmp /\
    (?extra. (u.vs_requests = t.vs_requests ++ extra /\
              u.vs_outcomes = DROP (LENGTH extra) t.vs_outcomes) \/
             (t.vs_requests = u.vs_requests ++ extra /\
              t.vs_outcomes = DROP (LENGTH extra) u.vs_outcomes)) /\
    (!op. MEM op inst.inst_operands ==> eval_operand op u = eval_operand op t)) \/
  (in_static_abort_prefix fn8 t /\ ?fn7 op s.
    ev_reachable orc initial C7 p d fn7 op s /\
    static_abort_terminal_opcode op.inst_opcode /\ s.vs_call_ctx.cc_static /\
    IS_SOME (eval_operands op.inst_operands s)) \/
  (~initial.vs_call_ctx.cc_static /\ ?fn7 bb create s n.
    fn8 = dft_fn fn7 /\ s.vs_current_bb = t.vs_current_bb /\
    lookup_block s.vs_current_bb fn7.fn_blocks = SOME bb /\
    get_instruction bb (SUC s.vs_inst_idx + n) = SOME inst /\
    ev_reachable orc initial C7 p d fn7 create s /\
    MEM create.inst_opcode [CREATE; CREATE2] /\
    ev_step orc p d 0 C7 create s =
      Abort ExHalt_abort (halt_state (set_returndata [] s)) /\
    !k. LENGTH t.vs_requests <= k /\ k < LENGTH s.vs_requests ==>
      ?y sy u7 m.
        ev_reachable orc initial C7 p d fn7 y sy /\
        sy.vs_current_bb = t.vs_current_bb /\
        get_instruction bb (SUC sy.vs_inst_idx + m) = SOME inst /\
        MEM y.inst_opcode [CREATE; CREATE2] /\
        LENGTH sy.vs_requests = k /\ ev_step orc p d 0 C7 y sy = OK u7 /\
        k < LENGTH u7.vs_requests)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `initial.vs_call_ctx.cc_static`
  >- (mp_tac (Q.INST [`C` |-> `C7`, `C'` |-> `C8`, `fn'` |-> `fn8`]
        inv_static_observation_source_completion_oracle) >>
      (impl_tac
       >- (conj_tac >- metis_tac[inv_remaining_trace_prefix_no_static_writes] >>
           conj_tac >- metis_tac[inv_static_ftrace_no_writes] >>
           rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      strip_tac
      >- (`inv_ev_ftrace orc p d C7 srcpre s0 sS` by
            (irule (iffRL inv_ev_ftrace_slice) >>
             qexistsl_tac [`pseudos`, `inst::srcpost`, `bb`] >>
             simp[APPEND_ASSOC]) >>
          disj1_tac >> qexistsl_tac [`fn`, `sS`] >> simp[] >>
          `sS.vs_current_bb = t.vs_current_bb` by
            metis_tac[dftGasInvFlexibleTraceTheory.inv_ev_ftrace_current_bb] >>
          simp[] >> qexists_tac `[]` >> simp[]) >>
      disj2_tac >> disj1_tac >> conj_tac
      >- (drule_all_then ACCEPT_TAC inv_missing_write_static_abort_prefix) >>
      qexistsl_tac [`fn`, `x0`, `sX`] >> simp[]) >>
  `o1_run_state_ok initial` by simp[o1_run_state_ok_def] >>
  drule_all inv_reachable_memory_observation_crossed_requests >>
  disch_then (qx_choosel_then [`fn`, `bb`, `bb'`, `s0`, `pseudos`, `srcpre`, `srcpost`,
    `scheduled`, `targetpost`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `(?sS. ev_reachable _ _ _ _ _ _ _ _ /\ _) \/ _`
    (DISJ_CASES_THEN2 (qx_choose_then `sS` (map_every assume_tac o CONJUNCTS))
      (qx_choosel_then [`create`, `sH`, `n`] (map_every assume_tac o CONJUNCTS)))
  >- (disj1_tac >> qexistsl_tac [`fn`, `sS`] >> asm_simp_tac bool_ss [] >>
      metis_tac[]) >>
  disj2_tac >> disj2_tac >> asm_simp_tac bool_ss [] >>
  qexistsl_tac [`fn`, `bb`, `create`, `sH`, `n`] >> asm_simp_tac bool_ss []
QED
