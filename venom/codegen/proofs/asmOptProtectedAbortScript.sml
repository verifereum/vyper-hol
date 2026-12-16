Theory asmOptProtectedAbort
Ancestors
  asmOptOwnProtectedTrace asmOwnProtectedReplay asmOptFinalizerOwn
  asmSymOwnStep asmSymOwnCode asmSymSem asmSymBridge asmDataEnv asmOptimizer asmSem

Theorem asm_opt_finalizer_protected_abort:
  asm_opt_finalizer rp p = SOME q /\ asm_static_wf p /\
  start.as_pc = 0 /\ env = asm_data_env q start.as_code /\
  asm_own_protected_trace p env start.as_code req 1 (sym_init start) ==>
  ?n out. asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n start =
          AsmRevert out /\ out.as_requests = req /\ out.as_returndata = []
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `asm_static_wf q` by
    (drule asm_opt_finalizer_refines_own >> simp[asm_refines_own_def]) >>
  drule_all asm_opt_finalizer_own_protected_trace >> strip_tac >>
  `asm_sym_rel_own (SND (compute_label_offsets q)) q env start.as_code start (sym_init start)` by
    (irule asm_sym_rel_own_init >>
     simp[asm_data_env_lo_ok_canonical, asm_data_env_ok_asm_data_env]) >>
  drule_all asm_own_protected_trace_replay_within >>
  disch_then (qx_choose_then `bound` (qspec_then `start` mp_tac)) >>
  simp[asm_protected_replay_at_def] >> metis_tac[]
QED
