Theory asmOwnReadTraceRecordingExit
Ancestors
  asmOwnReadTraceReplay asmOwnReadTrace asmOwnInstalledChunk asmOwnInstalledChunkFault
  asmSymBridge asmSymSem asmSpliceOwn asmWf asmSem asmIR
  asmFrameRun asmFrameRel frameOutcome codegenRequestPrefix callTrace
  asmRunBounded words
  stackOpSim rich_list arithmetic list

Theorem asm_own_read_trace_general_exit:
  ∀final r0 h rq RD SZ RQ ss own env b es0 data q.
  asm_static_wf q ∧ asm_frame_prog_ok q ∧ asm_frame_rel q data es0 b es0 ∧
  asm_sym_rel_own (SND (compute_label_offsets q)) q env own b ss ∧
  asm_own_read_trace
    (λp r.
       ((∃out. r = SymRevert out ∧ out.sym_base.as_requests ≼ RQ) ∨
        (∃out. r = SymFault out ∧ out.sym_base.as_requests ≼ RQ) ∨
        ∃c c' v off stk.
          r = SymOK c ∧ c.sym_base.as_pc < LENGTH p ∧
          MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] ∧
          c.sym_stack = Val v::Val off::Val SZ::stk ∧
          LENGTH c.sym_base.as_requests = LENGTH RQ ∧
          c.sym_base.as_gas_readings = RD ∧
          sym_steps_own p env own 1 c = SymOK c' ∧
          c'.sym_base.as_requests = RQ ⧺ [rq]) ∨
       ∃a. r = SymOK a ∧ a.sym_base.as_pc < LENGTH p ∧
           (EL a.sym_base.as_pc p) = AsmOp "GAS" ∧
           a.sym_base.as_gas_readings = []) (λa. T) q env own h ss ∧
  run_call es0 = SOME (r0,final) ⇒
  frame_resource_starved es0 r0 final ∨
  (∃n out.
     (asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
      AsmRevert out ∧
      (∃lgs. frame_outcome es0 r0 final (SOME Reverted) out.as_returndata lgs) ∧
      frame_inst_raises es0 Reverted Revert ∨
      asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
      AsmFault out ∧
      ∃exc lgs. exc ≠ Reverted ∧ frame_outcome es0 r0 final (SOME exc) [] lgs) ∧
     call_requests es0 ≼ out.as_requests ∧ out.as_requests ≼ RQ) ∨
  ∃n c c'.
    asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
    AsmOK c ∧
    asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q
      (n + 1) b = AsmOK c' ∧ LENGTH c.as_requests = LENGTH RQ ∧
    c.as_gas_readings = RD ∧ (∃v off stk. c.as_stack = v::off::SZ::stk) ∧
    w2n SZ ≤ 2 * max_code_size ∧ c'.as_requests = RQ ⧺ [rq] ∧
    c'.as_requests ≼ call_requests es0
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `frame_resource_starved es0 r0 final` >> simp[] >>
  qpat_assum `asm_own_read_trace _ _ _ _ _ _ _` (fn th =>
    let val exit = hd (snd (strip_comb (concl th))) in
      mp_tac (Q.SPECL [`h`, `ss`] (Q.INST [
        `Exit` |-> `^exit`, `Cond` |-> `\a:sym_state. T`,
        `CExit` |-> `\r.
          ((?out. (r = AsmRevert out \/ r = AsmFault out) /\ out.as_requests <<= RQ) \/
           (?c c'. r = AsmOK c /\
             asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q 1 c = AsmOK c' /\
             LENGTH c.as_requests = LENGTH RQ /\ c.as_gas_readings = RD /\
             (?v off stk. c.as_stack = v :: off :: SZ :: stk) /\
             w2n SZ <= 2 * max_code_size /\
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
  `asm_frame_rel_tail [] q data es0 b es0` by simp[asm_frame_rel_tail_nil] >>
  reverse (disch_then (qx_choose_then `n` strip_assume_tac))
  >- (drule_all asm_frame_prefix_gas_available_tail >> simp[])
  >- (disj2_tac >> qexistsl_tac [`n`, `c`, `c'`] >>
      `asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q)
         q (n + 1) b = AsmOK c'` by simp[asm_steps_add] >>
      simp[] >>
      drule_all (Q.SPECL [`n + 1`, `[]:bytes32 list`, `q`, `data`, `es0`,
        `b`, `es0`, `c'`, `r0`, `final`] asm_frame_prefix_tail) >>
      rewrite_tac[asm_frame_rel_tail_nil] >>
      disch_then (qx_choose_then `es'` strip_assume_tac) >>
      qpat_assum `asm_frame_rel q data es0 c' es'`
        (strip_assume_tac o REWRITE_RULE [asm_frame_rel_def]) >>
      `c'.as_requests <<= call_requests es0` suffices_by simp[] >>
      REWRITE_TAC [IS_PREFIX_APPEND] >> qexists_tac `call_requests es'` >>
      qpat_assum `c'.as_requests ++ call_requests es' = call_requests es0`
        (ACCEPT_TAC o SYM)) >>
  `call_requests es0 <<= out.as_requests` by
    (match_mp_tac (Q.SPECL [`n`, `q`, `data`, `es0`, `b`, `es0`, `out`]
                     asm_frame_run_requests) >> simp[]) >>
  disj1_tac >> qexistsl_tac [`n`, `out`] >> simp[] >>
  mp_tac (Q.SPECL [`n`, `q`, `data`, `es0`, `b`, `es0`, `r0`, `final`]
     asm_frame_run) >>
  simp[] >> metis_tac[]
QED

Resume asm_own_read_trace_general_exit[reify]:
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
      `?tail. fetch.as_stack = v :: off :: SZ :: tail` by
        (qpat_assum `c.sym_stack = _` (fn th =>
           qpat_assum `LIST_REL _ c.sym_stack fetch.as_stack`
             (strip_assume_tac o SIMP_RULE (srw_ss()) [th, LIST_REL_CONS1, sval_conc_def])) >>
         asm_simp_tac bool_ss [CONS_11]) >>
      `create_safe (EL fetch.as_pc q) fetch.as_stack` by
        (drule (Q.INST [`n` |-> `1`, `s` |-> `fetch`, `t` |-> `next`]
           (SPEC_ALL asm_steps_ok_create_safe_prefix)) >>
         disch_then (mp_tac o Q.SPECL [`0`, `fetch`] o
           REWRITE_RULE [create_safe_prefix_def]) >> simp[]) >>
      `w2n SZ <= 2 * max_code_size` by
        (qpat_assum `create_safe _ _` (mp_tac o REWRITE_RULE [create_safe_def]) >>
         qpat_assum `c.sym_base = _` (fn th => fs[th])) >>
      qpat_assum `c.sym_base = _` (fn th => fs[th]))
  >- (mp_tac (Q.INST [`n` |-> `m`, `ss` |-> `src`, `b` |-> `start`]
                 asm_own_installed_chunk_reify_fault) >>
      simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`n` |-> `m`, `ss` |-> `src`, `b` |-> `start`]
             asm_own_installed_chunk_reify) >>
  simp[] >> metis_tac[]
QED

Finalise asm_own_read_trace_general_exit

Theorem call_link_close:
  ∀k rq SZ RD RQ b q final r0 es0.
  (frame_resource_starved es0 r0 final ∨
   (∃n out.
      (asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
       AsmRevert out ∧
       (∃lgs.
          frame_outcome es0 r0 final (SOME Reverted) out.as_returndata lgs) ∧
       frame_inst_raises es0 Reverted Revert ∨
       asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
       AsmFault out ∧
       ∃exc lgs.
         exc ≠ Reverted ∧ frame_outcome es0 r0 final (SOME exc) [] lgs) ∧
      call_requests es0 ≼ out.as_requests ∧ out.as_requests ≼ RQ) ∨
   ∃n c c'.
     asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
     AsmOK c ∧
     asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q
       (n + 1) b = AsmOK c' ∧ LENGTH c.as_requests = LENGTH RQ ∧
     c.as_gas_readings = RD ∧ (∃v off stk. c.as_stack = v::off::SZ::stk) ∧
     w2n SZ ≤ 2 * max_code_size ∧ c'.as_requests = RQ ⧺ [rq] ∧
     c'.as_requests ≼ call_requests es0) ∧
  ¬frame_resource_starved es0 r0 final ∧ k < LENGTH (call_requests es0) ∧
  LENGTH RQ ≤ k ⇒
  ∃n c c'.
    asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
    AsmOK c ∧
    asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q
      (n + 1) b = AsmOK c' ∧ LENGTH c.as_requests = LENGTH RQ ∧
    c.as_gas_readings = RD ∧ c'.as_requests = RQ ⧺ [rq]
Proof
  rpt gen_tac >> reverse (strip_tac >> gvs[])
  >- (qexistsl_tac [`n`, `c`, `c'`] >> simp[]) >>
  `LENGTH (call_requests es0) <= LENGTH RQ` by
    metis_tac[IS_PREFIX_TRANS, IS_PREFIX_LENGTH] >>
  `F` by decide_tac >> simp[]
QED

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
  match_mp_tac (Q.SPECL [`k`, `rq`, `SZ`, `RD`, `RQ`, `b`, `q`,
     `final`, `r0`, `es0`] call_link_close) >>
  simp[] >>
  mp_tac (Q.SPECL [`final`, `r0`, `h`, `rq`, `RD`, `SZ`, `RQ`,
    `ss`, `own`, `env`, `b`, `es0`, `data`, `q`] asm_own_read_trace_general_exit) >>
  simp[]
QED
