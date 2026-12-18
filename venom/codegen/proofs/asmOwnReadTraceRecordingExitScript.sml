Theory asmOwnReadTraceRecordingExit
Ancestors
  asmOwnReadTraceReplay asmOwnReadTrace asmOwnInstalledChunk asmOwnInstalledChunkFault
  asmSymBridge asmSymSem asmSpliceOwn asmWf asmSem asmIR
  asmFrameRun asmFrameRel frameOutcome codegenRequestPrefix callTrace
  stackOpSim rich_list arithmetic list

Theorem asm_own_read_trace_recording_exit:
  !q data es0 env own h ss b k RQ rq RD SZ.
    (asm_static_wf q /\ asm_frame_prog_ok q /\
    asm_frame_rel q data es0 b es0 /\
    asm_sym_rel_own (SND (compute_label_offsets q)) q env own b ss /\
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
            sym_steps_own p env own 1 c = SymOK c' /\
            c'.sym_base.as_requests = RQ ++ [rq])) \/
         (?a. r = SymOK a /\ a.sym_base.as_pc < LENGTH p /\
            EL a.sym_base.as_pc p = AsmOp "GAS" /\ a.sym_base.as_gas_readings = []))
      (\a. T) q env own h ss /\
    k < LENGTH (call_requests es0) /\ LENGTH RQ <= k) /\
    (run_call es0 = SOME (r0,final) /\ ~frame_resource_starved es0 r0 final) ==>
    ?n c c'.
      asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b = AsmOK c /\
      asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q (n + 1) b = AsmOK c' /\
      LENGTH c.as_requests = LENGTH RQ /\ c.as_gas_readings = RD /\
      c'.as_requests = RQ ++ [rq]
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `asm_own_read_trace _ _ _ _ _ _ _` (fn th =>
    let val exit = hd (snd (strip_comb (concl th))) in
      mp_tac (Q.SPECL [`h`, `ss`] (Q.INST [
        `Exit` |-> `^exit`, `Cond` |-> `\a:sym_state. T`,
        `CExit` |-> `\r.
          ((?out. (r = AsmRevert out \/ r = AsmFault out) /\ out.as_requests <<= RQ) \/
           (?c c'. r = AsmOK c /\
             asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q 1 c = AsmOK c' /\
             LENGTH c.as_requests = LENGTH RQ /\ c.as_gas_readings = RD /\
             c'.as_requests = RQ ++ [rq])) \/
          (?a. r = AsmOK a /\ a.as_pc < LENGTH q /\
             EL a.as_pc q = AsmOp "GAS" /\ a.as_gas_readings = [])`] asm_own_read_trace_replay_within))
    end) >>
  BETA_TAC >>
  (impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- suspend "reify" >>
     first_assum ACCEPT_TAC)) >>
  disch_then (qx_choose_then `bound` (qspec_then `b` mp_tac)) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  reverse (disch_then (qx_choose_then `n` strip_assume_tac))
  >- (`asm_frame_rel_tail [] q data es0 b es0` by simp[asm_frame_rel_tail_nil] >>
      drule_all asm_frame_prefix_gas_available_tail >> simp[])
  >- (qexistsl_tac [`n`, `c`, `c'`] >> simp[asm_steps_add]) >>
  `call_requests es0 <<= out.as_requests` by
    (match_mp_tac (Q.SPECL [`n`, `q`, `data`, `es0`, `b`, `es0`, `out`]
                     asm_frame_run_requests) >> simp[]) >>
  `LENGTH (call_requests es0) <= LENGTH RQ` by metis_tac[IS_PREFIX_TRANS, IS_PREFIX_LENGTH] >>
  CCONTR_TAC >> qpat_x_assum `k < LENGTH (call_requests es0)` mp_tac >>
  qpat_x_assum `LENGTH RQ <= k` mp_tac >>
  qpat_x_assum `LENGTH (call_requests es0) <= LENGTH RQ` mp_tac >>
  decide_tac
QED

Resume asm_own_read_trace_recording_exit[reify]:
  map_every qx_gen_tac [`m`, `src`, `start`] >>
  reverse (disch_then strip_assume_tac)
  >- (mp_tac (Q.INST [`n` |-> `m`, `ss` |-> `src`, `b` |-> `start`]
                 asm_own_installed_chunk_reify) >>
      simp[] >> disch_then (qx_choose_then `fetch` strip_assume_tac) >>
      disj2_tac >>
      qpat_assum `asm_sym_rel_own _ q env own fetch _`
        (strip_assume_tac o REWRITE_RULE [asm_sym_rel_own_def]) >> gvs[])
  >- (mp_tac (Q.INST [`n` |-> `m`, `ss` |-> `src`, `b` |-> `start`]
                 asm_own_installed_chunk_reify) >>
      simp[] >> disch_then (qx_choose_then `fetch` strip_assume_tac) >>
      mp_tac (Q.INST [`n` |-> `1`, `ss` |-> `c`, `b` |-> `fetch`]
                 asm_own_installed_chunk_reify) >>
      simp[] >> disch_then (qx_choose_then `next` strip_assume_tac) >>
      disj1_tac >> qexists_tac `next` >> simp[] >>
      qpat_assum `asm_sym_rel_own _ q env own fetch c`
        (strip_assume_tac o REWRITE_RULE [asm_sym_rel_own_def]) >>
      qpat_assum `c.sym_base = _`
        (mp_tac o AP_TERM ``asm_state_as_gas_readings``) >> simp[])
  >- (mp_tac (Q.INST [`n` |-> `m`, `ss` |-> `src`, `b` |-> `start`]
                 asm_own_installed_chunk_reify_fault) >>
      simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`n` |-> `m`, `ss` |-> `src`, `b` |-> `start`]
             asm_own_installed_chunk_reify) >>
  simp[] >> metis_tac[]
QED

Finalise asm_own_read_trace_recording_exit
