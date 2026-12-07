(* Run the installed assembly from a protected empty-revert trace. *)
Theory asmOptDecodeProtectedRead
Ancestors
  asmOptOwnProtectedTrace asmOwnProtectedReplay asmFrameRun asmFrameRel
  codegenAsmOpt asmOptFinalizerOwn asmSymBridge asmDataEnv
  asmOptimizer asmSem asmWf asmSymOwnCode asmSymOwnStep
  vfmExecution vfmExecutionProp vfmDecreasesGas frameOutcome

Theorem asm_opt_protected_trace_empty_revert:
  asm_opt_finalizer rp p = SOME q /\ asm_static_wf p /\ start.as_pc = 0 /\
  env = asm_data_env q start.as_code /\
  asm_own_protected_trace p env start.as_code rq h (sym_init start) /\
  asm_frame_rel q data es start es ==>
  ?r es'. run_call es = SOME (r, es') /\
    (frame_resource_starved es r es' \/
     (?lgs. frame_outcome es r es' (SOME Reverted) [] lgs) /\
     frame_inst_raises es Reverted Revert)
Proof
  strip_tac >>
  `asm_static_wf q` by
    (drule asm_opt_finalizer_refines_own >> fs[asm_refines_own_def]) >>
  `asm_frame_prog_ok q` by simp[asm_static_wf_frame_prog_ok] >>
  `asm_own_protected_trace q env start.as_code rq h (sym_init start)` by
    (drule_all asm_opt_finalizer_own_protected_trace >> simp[]) >>
  `asm_sym_rel_own (SND (compute_label_offsets q)) q env start.as_code
      start (sym_init start)` by
    (irule asm_sym_rel_own_init >>
     simp[asm_data_env_lo_ok_canonical, asm_data_env_ok_asm_data_env]) >>
  drule_all asm_own_protected_trace_replay_within >>
  disch_then (qx_choose_then `k` (qspec_then `start` mp_tac)) >>
  simp[] >> disch_then (qx_choosel_then [`n`, `out`] strip_assume_tac) >>
  fs[asm_protected_replay_at_def] >>
  Cases_on `run_call es` >- fs[run_call_eq_tr] >>
  rename1 `run_call es = SOME result` >> PairCases_on `result` >>
  qexistsl_tac [`result0`, `result1`] >> simp[] >>
  qspecl_then [`n`, `q`, `data`, `es`, `start`, `es`, `result0`, `result1`]
    mp_tac asm_frame_run >>
  simp[] >> metis_tac[]
QED
