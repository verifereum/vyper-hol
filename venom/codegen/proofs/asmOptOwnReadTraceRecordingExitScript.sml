Theory asmOptOwnReadTraceRecordingExit
Ancestors
  asmOptOwnReadTrace asmOwnReadTraceClosure asmOwnReadTraceRecordingExit
  asmFinalizerPrefixStatic asmOwnReadTrace asmFrameRel asmSymBridge asmSymSem
  asmOptimizer asmWf asmSem asmIR callTrace frameOutcome rich_list list

Theorem accepted_finalizer_read_trace_recording_exit:
  !fin rp prog prog' E env data es0 h k RQ SZ rq RD.
    (fin IN accepted_finalizers /\ fin rp prog = SOME prog' /\
    asm_static_wf prog /\ E.as_pc = 0 /\
    env = asm_data_env prog' E.as_code /\
    asm_data_env_lo_ok (SND (compute_label_offsets prog')) prog' env E.as_code /\
    asm_frame_prog_ok prog' /\ asm_frame_rel prog' data es0 E es0 /\
    asm_own_read_trace
      (\p r.
        ((?out. r = SymRevert out /\ out.sym_base.as_requests <<= RQ) \/
         (?out. r = SymFault out /\ out.sym_base.as_requests <<= RQ) \/
         (?c c' v off stk.
            r = SymOK c /\ c.sym_base.as_pc < LENGTH p /\
            MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
            c.sym_stack = Val v :: Val off :: Val SZ :: stk /\
            LENGTH c.sym_base.as_requests = LENGTH RQ /\
            c.sym_base.as_gas_readings = RD /\
            sym_steps_own p env E.as_code 1 c = SymOK c' /\
            c'.sym_base.as_requests = RQ ++ [rq])) \/
         (?a. r = SymOK a /\ a.sym_base.as_pc < LENGTH p /\
            EL a.sym_base.as_pc p = AsmOp "GAS" /\ a.sym_base.as_gas_readings = []))
      (\a. T) prog env E.as_code h (sym_init E) /\
    k < LENGTH (call_requests es0) /\ LENGTH RQ <= k) /\
    (run_call es0 = SOME (r0,final) /\ ~frame_resource_starved es0 r0 final) ==>
    ?m cb cb'.
      asm_steps (SND (compute_label_offsets prog')) (build_offset_to_pc prog')
        prog' m E = AsmOK cb /\
      asm_steps (SND (compute_label_offsets prog')) (build_offset_to_pc prog')
        prog' (m + 1) E = AsmOK cb' /\
      LENGTH cb.as_requests = LENGTH RQ /\ cb.as_gas_readings = RD /\
      cb'.as_requests = RQ ++ [rq]
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `asm_static_wf prog'` by
    (mp_tac (Q.SPECL [`fin`, `rp`, `prog`, `prog'`, `[]:word8 list`]
       finalizer_prefix_static) >> simp[]) >>
  `asm_sym_rel_own (SND (compute_label_offsets prog')) prog' env E.as_code E (sym_init E)` by
    (match_mp_tac asm_sym_rel_own_init >> simp[]) >>
  qpat_assum `asm_own_read_trace _ _ prog env _ h _` (fn th =>
    let val exit = hd (snd (strip_comb (concl th))) in Q.SUBGOAL_THEN
      `asm_own_read_trace ^exit (\a. T) prog' env E.as_code h (sym_init E)` assume_tac
    end)
  >- (qpat_assum `fin IN accepted_finalizers`
        (strip_assume_tac o SIMP_RULE (srw_ss()) [accepted_finalizers_def])
      >- gvs[] >>
      `asm_opt_finalizer rp prog = SOME prog'` by fs[] >>
      qpat_assum `asm_own_read_trace _ _ prog env _ h _` (fn th =>
        let val exit = hd (snd (strip_comb (concl th))) in
          match_mp_tac (BETA_RULE (Q.INST [
            `Exit` |-> `^exit`, `Cond` |-> `\a:sym_state. T`,
            `p` |-> `prog`, `q` |-> `prog'`, `start` |-> `E`,
            `own` |-> `E.as_code`] asm_opt_finalizer_own_read_trace))
        end) >>
      rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
        ACCEPT_TAC (Q.INST [`own` |-> `E.as_code`] asm_own_read_trace_window_closed)]) >>
  match_mp_tac (Q.SPECL [`prog'`, `data`, `es0`, `env`, `E.as_code`, `h`,
    `sym_init E`, `E`, `k`, `RQ`, `rq`, `RD`, `SZ`] asm_own_read_trace_recording_exit) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
