Theory createExitCorrectness
Ancestors
  asmSem asmIR frameOutcome callTrace vfmExecution words list rich_list
  deployFrameReplay e2eDefs vfmContext vfmState vyperInterpreter
  asmOptOwnReadTraceRecordingExit asmOptimizer asmWf asmFrameRel
  asmOwnReadTrace asmSymSem asmDataEnv extCallOracle

Theorem call_correct_excuse_close:
  ∀rq SZ RD RQ b q final r0 es0.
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
  (2 * max_code_size < w2n SZ ∨ LENGTH RQ = LENGTH (call_requests es0)) ⇒
  ∃exc out lgs. frame_outcome es0 r0 final (SOME exc) out lgs
Proof
  rpt gen_tac >> strip_tac >> gvs[frame_resource_starved_def] >>
  imp_res_tac IS_PREFIX_LENGTH >> fs[] >> metis_tac[]
QED

Theorem call_excuse_close_unmet_count:
  ∀final r0 h RQ es0 data env E prog' prog rp fin.
  fin ∈ accepted_finalizers ∧ fin rp prog = SOME prog' ∧ asm_static_wf prog ∧
  E.as_pc = 0 ∧ env = asm_data_env prog' E.as_code ∧
  asm_data_env_lo_ok (SND (compute_label_offsets prog')) prog' env E.as_code ∧
  asm_frame_prog_ok prog' ∧ asm_frame_rel prog' data es0 E es0 ∧
  (∀SZ rq RD.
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
             sym_steps_own p env E.as_code 1 c = SymOK c' ∧
             c'.sym_base.as_requests = RQ ⧺ [rq]) ∨
          ∃a. r = SymOK a ∧ a.sym_base.as_pc < LENGTH p ∧
              (EL a.sym_base.as_pc p) = AsmOp "GAS" ∧
              a.sym_base.as_gas_readings = []) (λa. T) prog env E.as_code h
       (sym_init E)) ∧
  run_call es0 = SOME (r0,final) ⇒
  ∃exc out lgs. frame_outcome es0 r0 final (SOME exc) out lgs
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  CCONTR_TAC >>
  `!rq. RQ ++ [rq] <<= call_requests es0` by
    (gen_tac >>
     qspecl_then [`final`, `r0`, `h`, `rq`, `[]:bytes32 list`, `ARB:bytes32`, `RQ`,
       `es0`, `data`, `env`, `E`, `prog'`, `prog`, `rp`, `fin`]
       mp_tac accepted_finalizer_read_trace_general_exit >>
     impl_tac >-
       (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
        qpat_assum `!SZ rq RD. asm_own_read_trace _ _ _ _ _ _ _`
          (qspecl_then [`ARB:bytes32`, `rq`, `[]:bytes32 list`] ACCEPT_TAC)) >>
     disch_then strip_assume_tac >> fs[frame_resource_starved_def] >> metis_tac[]) >>
  qabbrev_tac `rq1 = (ARB:call_request) with cr_gas := NONE` >>
  qabbrev_tac `rq2 = (ARB:call_request) with cr_gas := SOME 0` >>
  qpat_x_assum `!rq. RQ ++ [rq] <<= call_requests es0` (fn th =>
    qspec_then `rq1` assume_tac th >> qspec_then `rq2` assume_tac th) >>
  `LENGTH (RQ ++ [rq1]) = LENGTH (RQ ++ [rq2])` by simp[] >>
  `RQ ++ [rq1] = RQ ++ [rq2]` by
    metis_tac[prefixes_is_prefix_total, IS_PREFIX_LENGTH_ANTI] >>
  `rq1 = rq2` by fs[] >>
  pop_assum (mp_tac o AP_TERM ``call_request_cr_gas``) >> simp[Abbr `rq1`, Abbr `rq2`]
QED

Theorem deploy_correct_excuse_close:
  ∀exc a rest rb entry rq SZ RD RQ b q final r0 es.
  (frame_resource_starved (shadow_head es) r0 final ∨
   (∃n out.
      (asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
       AsmRevert out ∧
       (∃lgs.
          frame_outcome (shadow_head es) r0 final (SOME Reverted) out.as_returndata lgs) ∧
       frame_inst_raises (shadow_head es) Reverted Revert ∨
       asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
       AsmFault out ∧
       ∃exc lgs.
         exc ≠ Reverted ∧ frame_outcome (shadow_head es) r0 final (SOME exc) [] lgs) ∧
      call_requests (shadow_head es) ≼ out.as_requests ∧ out.as_requests ≼ RQ) ∨
   ∃n c c'.
     asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
     AsmOK c ∧
     asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q
       (n + 1) b = AsmOK c' ∧ LENGTH c.as_requests = LENGTH RQ ∧
     c.as_gas_readings = RD ∧ (∃v off stk. c.as_stack = v::off::SZ::stk) ∧
     w2n SZ ≤ 2 * max_code_size ∧ c'.as_requests = RQ ⧺ [rq] ∧
     c'.as_requests ≼ call_requests (shadow_head es)) ∧
  (2 * max_code_size < w2n SZ ∨
   LENGTH RQ = LENGTH (call_requests (shadow_head es))) ∧
  wf_state es ∧ es.contexts = (entry,rb)::rest ∧
  entry.msgParams.outputTo = Code a ∧ run_call (shadow_head es) = SOME (r0,final) ∧
  ((∃e. exc = Error e ∧ ∀d. e ≠ RevertData d) ∨ exc = AssertException "UNREACHABLE") ⇒
  ∃r es'. run_call es = SOME (r,es') ∧
    exception_outcome_rel exc es r es'
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `∃exc out lgs. frame_outcome (shadow_head es) r0 final (SOME exc) out lgs` by
    (qspecl_then [`rq`, `SZ`, `RD`, `RQ`, `b`, `q`, `final`, `r0`, `shadow_head es`]
       mp_tac call_correct_excuse_close >>
     asm_rewrite_tac[]) >>
  drule_all deploy_shadow_exception >> strip_tac >>
  qexistsl_tac [`r0`, `es'`] >>
  qpat_x_assum `(∃e. exc = Error e ∧ ∀d. e ≠ RevertData d) ∨ _` strip_assume_tac >>
  gvs[exception_outcome_rel_def] >> metis_tac[]
QED

Theorem deploy_excuse_close_unmet_count:
∀exc a rest rb entry final r0 h RQ es data env E prog' prog rp fin.
  fin ∈ accepted_finalizers ∧ fin rp prog = SOME prog' ∧ asm_static_wf prog ∧
  E.as_pc = 0 ∧ env = asm_data_env prog' E.as_code ∧
  asm_data_env_lo_ok (SND (compute_label_offsets prog')) prog' env E.as_code ∧
  asm_frame_prog_ok prog' ∧
  asm_frame_rel prog' data (shadow_head es) E (shadow_head es) ∧
  (∀SZ rq RD.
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
             sym_steps_own p env E.as_code 1 c = SymOK c' ∧
             c'.sym_base.as_requests = RQ ⧺ [rq]) ∨
          ∃a. r = SymOK a ∧ a.sym_base.as_pc < LENGTH p ∧
              (EL a.sym_base.as_pc p) = AsmOp "GAS" ∧
              a.sym_base.as_gas_readings = []) (λa. T) prog env E.as_code h
       (sym_init E)) ∧ run_call (shadow_head es) = SOME (r0,final) ∧
  wf_state es ∧ es.contexts = (entry,rb)::rest ∧
  entry.msgParams.outputTo = Code a ∧
  ((∃e. exc = Error e ∧ ∀d. e ≠ RevertData d) ∨ exc = AssertException "UNREACHABLE") ⇒
  ∃r es'.
    run_call es = SOME (r,es') ∧
    exception_outcome_rel exc es r es'
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qspecl_then [`final`, `r0`, `h`, `RQ`, `shadow_head es`, `data`, `env`, `E`,
    `prog'`, `prog`, `rp`, `fin`] mp_tac call_excuse_close_unmet_count >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> drule_all deploy_shadow_exception >> strip_tac >>
  qexistsl_tac [`r0`, `es'`] >>
  qpat_x_assum `(∃e. exc = Error e ∧ ∀d. e ≠ RevertData d) ∨ _` strip_assume_tac >>
  gvs[exception_outcome_rel_def] >> metis_tac[]
QED
