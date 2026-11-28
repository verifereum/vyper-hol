(* Frame consequences once the emitted block establishes the two cuts. *)
Theory createAbortFrameTrial
Ancestors
  createAbortBlockTrial asmFrameRun asmFrameRel staticAbortFrameException
  asmOpSim blockSimHelpers asmSem asmIR symbolResolve callTrace frameOutcome
  vfmExecution venomExecSemantics venomCallOracleDefs venomState
  vfmConstants words list rich_list arithmetic

Triviality create_at_pc:
  asm_block_at prog t.as_pc [AsmOp "CREATE"] ==>
  asm_steps lo otp prog 1 t = asm_step lo otp (AsmOp "CREATE") t
Proof
  simp[asm_block_at_def] >> strip_tac >>
  `t.as_pc < LENGTH prog` by decide_tac >> simp[asm_step_one]
QED

Theorem create_trial_frame_request_at_cut:
  asm_frame_prog_ok prog /\ asm_frame_rel prog data es start es /\
  run_call es = SOME (r,final) /\ ~frame_resource_starved es r final /\
  asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
    prog n start = AsmOK t /\ asm_block_at prog t.as_pc [AsmOp "CREATE"] /\
  t.as_stack = 0w::off::54w::stk /\ ~t.as_call_ctx.cc_static /\
  t.as_outcomes = oc::rest /\ s.vs_outcomes = oc::rest /\
  t.as_requests = s.vs_requests /\ k = LENGTH s.vs_requests /\
  t.as_accounts = s.vs_accounts /\ t.as_transient = s.vs_transient /\
  (!i. i < 54 ==> read_byte (w2n off + i) t.as_memory =
                   read_byte (w2n off + i) s.vs_memory) /\
  exec_create proxy_create s 0w off 54w NONE = OK s1 ==>
  k < LENGTH (call_requests es) /\ k < LENGTH s1.vs_requests /\
  EL k (call_requests es) = EL k s1.vs_requests
Proof
  strip_tac >>
  drule_all create_trial_proxy_request >> strip_tac >>
  drule_all create_trial_proxy_venom_step >> strip_tac >>
  drule_all create_trial_proxy_step >> disch_then (qspecl_then
    [`build_offset_to_pc prog`, `SND (compute_label_offsets prog)`] strip_assume_tac) >>
  `asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
     prog (n + 1) start = AsmOK u` by
    (irule asm_steps_compose_ok >> qexists_tac `t` >>
     fs[create_at_pc]) >>
  drule_all (REWRITE_RULE [asm_frame_rel_tail_nil]
    (Q.SPEC `n + 1` asm_frame_prefix_progress_tail |> Q.SPEC `[]`)) >>
  strip_tac >>
  `call_requests es = u.as_requests ++ call_requests es1` by
    fs[asm_frame_rel_def] >>
  simp[EL_APPEND_EQN]
QED

Theorem create_trial_frame_abort_prefix:
  asm_frame_prog_ok prog /\ asm_frame_rel prog data es start es /\
  asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
    prog n start = AsmOK t /\ asm_block_at prog t.as_pc [AsmOp "CREATE"] /\
  t.as_stack = 0w::off::54w::stk /\ ~t.as_call_ctx.cc_static /\
  t.as_outcomes = oc::rest /\ s.vs_outcomes = oc::rest /\
  t.as_requests = s.vs_requests /\
  t.as_accounts = s.vs_accounts /\ t.as_transient = s.vs_transient /\
  (!i. i < 54 ==> read_byte (w2n off + i) t.as_memory =
                   read_byte (w2n off + i) s.vs_memory) /\
  exec_create proxy_create s 0w off 54w NONE = OK s1 /\
  (!u. asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
      prog 1 t = AsmOK u ==>
    asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
      prog m u = AsmOK v /\ v.as_requests = u.as_requests) /\
  asm_block_at prog v.as_pc [AsmOp "CREATE"] /\
  v.as_stack = value::offset::rawsz::stk' /\ w2n rawsz > 2 * max_code_size /\
  w2n src_size > 2 * max_code_size /\
  exec_create raw_create_inst s1 src_value src_offset src_size NONE =
    Abort ExHalt_abort s' ==>
  (?r final. run_call es = SOME (r,final) /\
    (frame_resource_starved es r final \/
     ?exc out logs. frame_outcome es r final (SOME exc) out logs)) /\
  call_requests es <<= s'.vs_requests
Proof
  strip_tac >>
  drule_all create_trial_proxy_request >> strip_tac >>
  drule_all create_trial_proxy_venom_step >> strip_tac >>
  drule_all create_trial_proxy_step >> disch_then (qspecl_then
    [`build_offset_to_pc prog`, `SND (compute_label_offsets prog)`] strip_assume_tac) >>
  `asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
    prog 1 t = AsmOK u` by simp[create_at_pc] >>
  first_x_assum (qspec_then `u` mp_tac) >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`t` |-> `v`, `s` |-> `s1`, `value` |-> `value`,
    `offset` |-> `offset`, `rawsz` |-> `rawsz`, `stk` |-> `stk'`,
    `lo` |-> `SND (compute_label_offsets prog)`, `otp` |-> `build_offset_to_pc prog`]
    create_trial_raw_step) >> simp[] >> strip_tac >>
  `asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
    prog (n + 1) start = AsmOK u` by
    (irule asm_steps_compose_ok >> qexists_tac `t` >> simp[]) >>
  `asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
    prog (n + 1 + m) start = AsmOK v` by
    (irule asm_steps_compose_ok >> qexists_tac `u` >> simp[]) >>
  `asm_steps (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
    prog (n + 1 + m + 1) start = AsmFault (v with as_returndata := [])` by
    (irule asm_steps_compose_fault >> qexists_tac `v` >> simp[create_at_pc]) >>
  `v.as_requests = s'.vs_requests` by
    gvs[exec_create_abort_iff, halt_state_def, set_returndata_def] >>
  irule asm_frame_exception_requests >>
  qexistsl_tac [`v with as_returndata := []`, `data`, `n + 1 + m + 1`,
               `prog`, `start`] >> simp[]
QED
