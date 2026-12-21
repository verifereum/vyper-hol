Theory o2FmpHandoffExit
Ancestors
  o2FmpHandoffControl o2FmpHandoffOrdinary o2FmpHandoffFrame
  o2FmpBlockExit o2FmpSourceSites o2FmpLoweringHandoffDefs
  o2FmpBackward fmpStageBlockSim contextCodegenRel decodeStopReach frameContinuationReplay
  venomExecProofs[qualified] o1LowerDloadRunnerBoundary
  o2FmpCallEntry o2FmpFrameInvariant fmpStageCoverBackParam fmpStageOpCode
  fmpStageFocus fmpStageRel fmpRestoreEraseProps simplifyCfgMergeRuns
  fnFrameBoundaryInvoke concretizePtrDallocaRuntimeBlock venomInstProofs ptrDiscipline callLayoutDefs
  fmpStageFmpStepsLedgerRestrict fmpRestoreCheck fmpWfDefs contextActiveInstProps opcodeClass ptrSafeRun
  dftGasToListReachBoundary ctxLookupAgreeHelpers o2PassContract o1PassContract
  passSimulationDefs venomExecSemantics venomInst venomState venomWf
  finite_map list rich_list o2FmpSplice

Theorem fmp_handoff_exit_fixed:
  fmp_handoff_frame_pre fr restored D p sm lo fl G tn i a t /\
  stack_gas_variant fr.hfr_stack stk /\
  (fr.hfr_filling = p ++ zs0 \/
   zs0 = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) ==>
  (?ss. stack_gas_variant stk ss /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       (fmp_src_root fr.hfr_root fr.hfr_raw_fmp fr.hfr_filling)
       fr.hfr_source ss fr.hfr_params G tn fr.hfr_fn i
       (a with vs_gas_readings := zs0)) /\
  (?ss. stack_gas_variant stk ss /\
     frame_reachable F (fmp_src_root fr.hfr_root fr.hfr_raw_fmp fr.hfr_filling)
       fr.hfr_source ss fr.hfr_params G tn fr.hfr_fn i
       (a with vs_gas_readings := zs0)) /\
  (!zs. ?ss. stack_gas_variant stk ss /\
     frame_reachable F (fmp_src_root fr.hfr_root fr.hfr_raw_fmp (p ++ zs))
       fr.hfr_source ss fr.hfr_params G tn fr.hfr_fn i (a with vs_gas_readings := zs))
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `fmp_handoff_reach fr p i G tn a` by fs[fmp_handoff_frame_pre_def] >>
  drule_all fmp_handoff_reach_fixed >> strip_tac >>
  simp[] >> rpt conj_tac
  >- metis_tac[]
  >- metis_tac[frame_reachable_while_unrestricted] >>
  fs[fmp_handoff_reach_def] >>
  metis_tac[frame_reachable_while_unrestricted,fmp_stack_gas_variant_equiv]
QED

Theorem fmp_handoff_terminal_prefix[local]:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
  tb.vs_current_bb = t.vs_current_bb /\ active_inst fr.hfr_fn' i tb /\
  fmp_handoff_prefix fr b' t n tb c /\ (!k. step_inst k fr.hfr_target i tb = r) /\
  (!v. r <> OK v) ==> !k. exec_block k fr.hfr_target b' t = r
Proof
  strip_tac >>
  `lookup_block tb.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b'` by simp[] >>
  `get_instruction b' tb.vs_inst_idx = SOME i` by
    metis_tac[wf_function_def, active_inst_lookup_distinct, optionTheory.SOME_11] >>
  `lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn'` by
    metis_tac[lookup_function_selected_name] >>
  drule_all fmp_handoff_exec_prefix >> strip_tac >>
  gen_tac >>
  qpat_assum `!k. exec_block k _ _ t = _` (qspec_then `k` SUBST1_TAC) >>
  irule scfg_exec_terminal >> simp[] >> qexists_tac `i` >> simp[]
QED

Theorem fmp_handoff_source_ret[local]:
  fmp_stretch_root D X X' vs' fmp eom gr /\ MEM fn X.ctx_functions /\
  active_inst fn i a /\ step_inst 0 X i a = IntRet ir u ==>
  i.inst_opcode = RET /\ ~fn_is_context_entry X fn
Proof
  strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `i.inst_opcode <> INVOKE` by metis_tac[step_inst_intret_not_invoke] >>
  `step_inst_base i a = IntRet ir u` by
    (qpat_x_assum `step_inst 0 X i a = _` mp_tac >>
     simp[Once step_inst_def]) >>
  drule step_inst_base_intret_opcodes >> strip_tac >>
  qpat_assum `pre_fmp_syntax_ok fn`
    (qspec_then `i` mp_tac o SRULE [pre_fmp_syntax_ok_def, LET_THM, EVERY_MEM]) >>
  simp[pre_fmp_opcode_def] >> strip_tac >> gvs[] >>
  fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
  `o1_fn_shape_at ShapeO2 X fn` by metis_tac[] >>
  fs[o1_fn_shape_at_def, fn_is_context_entry_def, entry_fn_no_return_def, EVERY_MEM] >>
  metis_tac[MEM]
QED

Theorem fmp_handoff_return_proved:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry ==>
  fmp_handoff_return fr
Proof
  strip_tac >> simp[fmp_handoff_return_def] >> rpt gen_tac >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qabbrev_tac `a = fmp_handoff_align s t` >>
  drule_all fmp_handoff_restore_prefix >>
  disch_then (qx_choosel_then [`n`, `tb`, `sm0`, `cut`] strip_assume_tac) >>
  qpat_assum `fmp_handoff_frame_pre fr T _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP fmp_handoff_pre_reachable) >>
  drule_all fmp_handoff_exit_fixed >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_handoff_source_ret >> strip_tac >>
  `terminates (step_inst 0 fr.hfr_source i a)` by simp[terminates_def] >>
  drule_all fmp_stretch_ret >> strip_tac >>
  `ret = ir /\ u = a` by fs[] >>
  `fl = fr.hfr_entry_floor` by simp[] >>
  qexistsl_tac [`ret'`, `tb`] >> simp[] >>
  conj_tac
  >- (irule fmp_handoff_terminal_prefix >> simp[] >>
      metis_tac[]) >>
  `DRESTRICT sm0 {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} =
     fr.hfr_entry_sites` by metis_tac[] >>
  metis_tac[fmp_memory_agree_drestrict]
QED

Theorem fmp_handoff_corridor_abort[local]:
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  fmp_handoff_point fr D p sm lo fl G tn i b b' s t /\
  (fr.hfr_filling = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  (decode_stop G tn fr.hfr_fn s \/ in_revert_forward fr.hfr_fn s) ==>
  ?reason u v.
    (!k. exec_block k fr.hfr_source b (fmp_handoff_align s t) = Abort reason u) /\
    (!k. exec_block k fr.hfr_target b' t = Abort reason v) /\
    u.vs_returndata = v.vs_returndata /\
    LIST_REL (request_agree_except D) u.vs_requests v.vs_requests
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qabbrev_tac `a = fmp_handoff_align s t` >>
  drule fmp_handoff_pre_reachable >> strip_tac >>
  drule_all fmp_handoff_exit_fixed >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `a.vs_current_bb = s.vs_current_bb /\ a.vs_inst_idx = s.vs_inst_idx` by
    simp[Abbr `a`, fmp_handoff_align_def] >>
  `lookup_block a.vs_current_bb fr.hfr_fn.fn_blocks = SOME b` by simp[] >>
  Cases_on `decode_stop G tn fr.hfr_fn a`
  >- (drule_all fmp_stretch_decode_abort >>
      strip_tac >>
      qpat_x_assum `!k k'. ?se te. _` (qspecl_then [`0`, `0`] strip_assume_tac) >>
      qexistsl_tac [`Revert_abort`, `se`, `te`] >> simp[] >>
      rpt strip_tac >>
      irule (CONJUNCT1 (CONJUNCT2 venomExecProofsTheory.fuel_mono)) >> simp[] >>
      qexists_tac `0` >> simp[]) >>
  `in_revert_forward fr.hfr_fn s` by
    fs[Abbr `a`, fmp_handoff_align_def, decode_stop_gas_readings] >>
  drule_all fmp_payload_corridor_position >> strip_tac >>
  `?j. revert_forward_pair b a.vs_inst_idx j` by metis_tac[] >>
  drule_all (Q.INST [`k` |-> `0`] fmp_stretch_back_forward) >> strip_tac >>
  drule_all fmp_stretch_revert_forward >> strip_tac >>
  qpat_x_assum `!k'. ?te. _` (qspec_then `0` strip_assume_tac) >>
  qexistsl_tac [`reason`, `u`, `te`] >> simp[] >>
  rpt strip_tac >>
  irule (CONJUNCT1 (CONJUNCT2 venomExecProofsTheory.fuel_mono)) >> simp[] >>
  qexists_tac `0` >> simp[]
QED

Theorem fmp_handoff_step_stop_kind:
  i.inst_opcode <> INVOKE /\ step_inst k X i s = r /\
  ((?u. r = Halt u) \/ (?a u. r = Abort a u)) ==>
  MEM i.inst_opcode [STOP; SINK; INVALID; SELFDESTRUCT; RETURN; REVERT] \/
  MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] \/
  i.inst_opcode = RETURNDATACOPY \/
  MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; SSTORE; TSTORE; LOG]
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  Cases_on `r` >> gvs[MEM] >>
  metis_tac[step_inst_halt_opcodes, step_inst_abort_opcodes]
QED

Theorem fmp_handoff_step_stop_result[local]:
  fmp_handoff_stop_rel D r q ==> !v. q <> OK v
Proof
  Cases_on `r` >> Cases_on `q` >> simp[fmp_handoff_stop_rel_def]
QED

Theorem fmp_handoff_restored_stop[local]:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
  fmp_handoff_frame_pre fr F D p sm lo fl G tn i a t /\
  (fr.hfr_filling = p ++ zs0 \/
   zs0 = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  ~in_revert_forward fr.hfr_fn a /\
  MEM i.inst_opcode [STOP; SINK; INVALID; SELFDESTRUCT; RETURN; REVERT] /\
  step_inst 0 fr.hfr_source i a = r /\
  ((?u. r = Halt u) \/ (?reason u. r = Abort reason u)) ==>
  ?q. (!k. exec_block k fr.hfr_target b' t = q) /\ fmp_handoff_stop_rel D r q
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_handoff_restore_prefix >>
  disch_then (qx_choosel_then [`n`, `tb`, `sm0`, `cut`] strip_assume_tac) >>
  qpat_assum `fmp_handoff_frame_pre fr T _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP fmp_handoff_pre_reachable) >>
  drule_all fmp_handoff_exit_fixed >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `terminates r` by fs[terminates_def] >>
  drule_all fmp_stretch_running_floor >> strip_tac >>
  `stk = [] ==> !z. fl = SOME z ==>
    ?ending. FLOOKUP fr.hfr_fn.fn_bb_eom a.vs_current_bb = SOME ending /\ ending <= z` by
    metis_tac[] >>
  `active_inst fr.hfr_fn' i tb /\
   ?q. (!k. step_inst k fr.hfr_target i tb = q) /\ fmp_handoff_stop_rel D r q` by
    (Cases_on `MEM i.inst_opcode [STOP; SINK; INVALID]`
     >- (drule_all fmp_stretch_stop_sink_invalid >> Cases_on `r` >>
         simp[fmp_handoff_stop_rel_def] >> strip_tac >>
         Cases_on `r'` >> fs[] >> metis_tac[]) >>
     Cases_on `i.inst_opcode = SELFDESTRUCT`
     >- (drule_all fmp_stretch_selfdestruct >> Cases_on `r` >>
         simp[fmp_handoff_stop_rel_def] >> strip_tac >>
         Cases_on `r'` >> fs[] >> metis_tac[]) >>
     Cases_on `i.inst_opcode = RETURN`
     >- (`?u. r = Halt u` by
           (qpat_x_assum `(?u. r = Halt u) \/ _` strip_assume_tac >> gvs[] >>
            drule step_inst_abort_opcodes >> simp[]) >>
         qpat_x_assum `r = Halt u` SUBST_ALL_TAC >>
         drule_all fmp_stretch_return >> strip_tac >>
         simp[fmp_handoff_stop_rel_def]) >>
     `i.inst_opcode = REVERT` by fs[MEM] >>
     `?u. r = Abort Revert_abort u` by
       (qpat_x_assum `step_inst 0 fr.hfr_source i a = r` mp_tac >>
        simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >>
        Cases_on `r` >> gvs[] >>
        disch_tac >> gvs[AllCaseEqs()]) >>
     qpat_x_assum `r = Abort Revert_abort u` SUBST_ALL_TAC >>
     drule_all fmp_stretch_revert_abort >> strip_tac >>
     simp[fmp_handoff_stop_rel_def]) >>
  qexists_tac `q` >> simp[] >>
  irule fmp_handoff_terminal_prefix >> simp[] >>
  metis_tac[fmp_handoff_step_stop_result]
QED

Theorem fmp_handoff_kept_abort_layout:
  wf_function fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
  fmp_handoff_frame_pre fr F D p sm lo fl G tn i a t /\
  (fr.hfr_filling = p ++ zs0 \/
   zs0 = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  ~decode_stop G tn fr.hfr_fn a /\ ~in_revert_forward fr.hfr_fn a /\
  (MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] \/
   i.inst_opcode = RETURNDATACOPY \/
   MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; SSTORE; TSTORE; LOG]) /\
  step_inst 0 fr.hfr_source i a = r /\
  ((?u. r = Halt u) \/ (?reason u. r = Abort reason u)) ==>
  ?q. get_instruction b' t.vs_inst_idx = SOME i /\
      (!k. step_inst k fr.hfr_target i t = q) /\
      (!k. exec_block k fr.hfr_target b' t = q) /\ fmp_handoff_stop_rel D r q
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `?reason u. r = Abort reason u` by
    (qpat_x_assum `(?u. r = Halt u) \/ _` strip_assume_tac >> gvs[] >>
     drule step_inst_halt_opcodes >> fs[MEM] >> metis_tac[]) >>
  drule fmp_handoff_pre_reachable >> strip_tac >>
  drule_all fmp_handoff_exit_fixed >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `r = Abort reason u` SUBST_ALL_TAC >>
  drule_all fmp_stretch_running_floor >> strip_tac >>
  `terminates (Abort reason u)` by simp[terminates_def] >>
  `?v. active_inst fr.hfr_fn' i t /\ step_inst 0 fr.hfr_target i t = Abort reason v /\
       u.vs_returndata = v.vs_returndata /\
       LIST_REL (request_agree_except D) u.vs_requests v.vs_requests` by
    (Cases_on `MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]`
     >- (`MEM i.inst_opcode [PARAM; ASSIGN; NOP; ASSERT; ASSERT_UNREACHABLE]` by fs[MEM] >>
         drule_all (Q.INST [`p` |-> `p`] fmp_stretch_copy_step) >> simp[] >> metis_tac[]) >>
     Cases_on `i.inst_opcode = RETURNDATACOPY`
     >- (`MEM i.inst_opcode
          [MSTORE; MSTORE8; MCOPY; CALLDATACOPY; CODECOPY; RETURNDATACOPY; DLOADBYTES; EXTCODECOPY]` by
           simp[] >>
         drule_all (Q.INST [`p` |-> `p`] fmp_stretch_memory_step) >> simp[] >> metis_tac[]) >>
     `MEM i.inst_opcode
        [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; SLOAD; TLOAD; SSTORE; TSTORE; ISTORE; LOG]` by
       fs[MEM] >>
     drule_all (Q.INST [`p` |-> `p`] fmp_stretch_shared_step) >> simp[] >> metis_tac[]) >>
  `get_instruction b' t.vs_inst_idx = SOME i` by
    metis_tac[wf_function_def, active_inst_lookup_distinct, optionTheory.SOME_11] >>
  qexists_tac `Abort reason v` >> simp[fmp_handoff_stop_rel_def] >>
  `!k. step_inst k fr.hfr_target i t = Abort reason v` by
    (gen_tac >> irule (CONJUNCT1 venomExecProofsTheory.fuel_mono) >> simp[] >>
     qexists_tac `0` >> simp[]) >>
  simp[] >> gen_tac >> irule scfg_exec_terminal >> simp[]
QED

Theorem fmp_handoff_kept_abort[local]:
  wf_function fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
  fmp_handoff_frame_pre fr F D p sm lo fl G tn i a t /\
  (fr.hfr_filling = p ++ zs0 \/
   zs0 = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p)) /\
  ~decode_stop G tn fr.hfr_fn a /\ ~in_revert_forward fr.hfr_fn a /\
  (MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] \/
   i.inst_opcode = RETURNDATACOPY \/
   MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; SSTORE; TSTORE; LOG]) /\
  step_inst 0 fr.hfr_source i a = r /\
  ((?u. r = Halt u) \/ (?reason u. r = Abort reason u)) ==>
  ?q. (!k. exec_block k fr.hfr_target b' t = q) /\ fmp_handoff_stop_rel D r q
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  mp_tac fmp_handoff_kept_abort_layout >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  metis_tac[]
QED

Theorem fmp_handoff_stop_proved:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) ==>
  fmp_handoff_stop fr
Proof
  strip_tac >> simp[fmp_handoff_stop_def] >> rpt gen_tac >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  Cases_on `decode_stop G tn fr.hfr_fn s \/ in_revert_forward fr.hfr_fn s`
  >- (drule_all fmp_handoff_corridor_abort >>
      disch_then (qx_choosel_then [`reason`, `u`, `v`] strip_assume_tac) >>
      qpat_assum `!k. exec_block k fr.hfr_source _ _ = _` (qspec_then `0` assume_tac) >>
      qexists_tac `Abort reason v` >> gvs[fmp_handoff_stop_rel_def]) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qabbrev_tac `a = fmp_handoff_align s t` >>
  `~a.vs_halted` by fs[fmp_handoff_frame_pre_def] >>
  `step_inst 0 fr.hfr_source i a = r` by
    (qpat_x_assum `(if _ then _ else _) ` mp_tac >> simp[] >>
     metis_tac[ld_step_ok_halted]) >>
  `~decode_stop G tn fr.hfr_fn a /\ ~in_revert_forward fr.hfr_fn a` by
    fs[Abbr `a`, fmp_handoff_align_def, decode_stop_gas_readings, in_revert_forward_def,
       revert_forward_at_def] >>
  drule_all fmp_handoff_step_stop_kind >>
  disch_then (DISJ_CASES_THEN assume_tac)
  >- (drule_all fmp_handoff_restored_stop >> simp[]) >>
  drule_all fmp_handoff_kept_abort >> simp[]
QED

Theorem fmp_handoff_reach_param_lengths[local]:
  !root X stk PG G tn g i s.
    frame_reachable F root X stk PG G tn g i s ==>
    LENGTH PG <= LENGTH s.vs_params /\
    EVERY (\f. LENGTH f.cf_params <= LENGTH f.cf_state.vs_params) stk
Proof
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac >> rpt strip_tac >> simp[]
  >- (drule_all step_preserves_params >> simp[])
  >- (drule_all scfg_terminator_jump >> strip_tac >>
      qpat_assum `s' = jump_to _ s`
        (mp_tac o Q.AP_TERM `\s:venom_state. s.vs_params`) >>
      simp[jump_to_def] >> disch_tac >>
      drule ptr_dalloca_runtime_block_params >> simp[])
  >- (drule setup_callee_frame >> strip_tac >>
      drule ptr_dalloca_runtime_block_params >>
      drule eval_operands_some_length >> simp[]) >>
  drule invoke_bind_frame_fields >>
  disch_then (mp_tac o Q.AP_TERM `\s:venom_state. s.vs_params`) >>
  Cases_on `ret.iret_adopt_fmp` >>
  simp[adopt_return_fmp_def, merge_callee_state_def] >> strip_tac >> gvs[]
QED

Theorem fmp_handoff_entry_param_bound:
  fmp_stretch_root D X X' vs' fmp eom gs /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g' ei s t ==>
  fn_is_context_entry X g \/ LENGTH (fn_user_param_insts g) <= LENGTH PG
Proof
  strip_tac >> Cases_on `fn_is_context_entry X g` >> simp[] >>
  drule fmp_stretch_root_wf >> strip_tac >>
  qpat_x_assum `fmp_stretch_entry D X _ vs' fmp eom sm lo stk PG G tn p fl g g' ei s t`
    (map_every assume_tac o CONJUNCTS o SRULE [fmp_stretch_entry_def, LET_THM]) >>
  qpat_x_assum `!gs. ?stk_gs. stack_gas_variant _ _ /\ _`
    (qspec_then `s.vs_gas_readings` strip_assume_tac) >>
  `frame_reachable F (fmp_src_root vs' fmp (p ++ s.vs_gas_readings)) X stk_gs PG G tn g ei s` by
    (`(fmp_src_root vs' fmp gs with vs_gas_readings := p ++ s.vs_gas_readings) =
       fmp_src_root vs' fmp (p ++ s.vs_gas_readings)` by
        simp[fmp_src_root_def, venom_state_component_equality] >>
     pop_assum (fn th => qpat_assum `frame_reachable F _ X stk_gs PG G tn g ei _`
       (ACCEPT_TAC o SRULE [th]))) >>
  drule_all fmp_stretch_reachable_entry_stack >> strip_tac >>
  Cases_on `stk_gs` >> fs[] >>
  drule_all frame_reachable_internal_entry_fields >> simp[]
QED

Theorem fmp_handoff_source_param:
  fmp_stretch_root D X X' vs' fmp eom gr /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn g i a /\
  MEM g X.ctx_functions /\ active_inst g i a /\ i.inst_opcode = PARAM /\
  (fn_is_context_entry X g \/ LENGTH (fn_user_param_insts g) <= LENGTH PG) /\
  fmp_stage_lowered infos ctx runner g g' ==>
  terminates (step_inst k X i a)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `MEM i (fn_insts g)` by metis_tac[active_inst_mem_fn_insts] >>
  `~fn_is_context_entry X g` by
    (qpat_assum `fmp_stretch_root _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fmp_stretch_root_def, o1_ctx_shape_at_def]) >>
     `o1_fn_shape_at ShapeO2 X g` by fs[EVERY_MEM] >>
     fs[o1_fn_shape_at_def, fn_is_context_entry_def, entry_fn_no_params_def, EVERY_MEM] >>
     metis_tac[is_param_opcode_def]) >>
  drule fmp_handoff_reach_param_lengths >> strip_tac >>
  irule fmp_frame_back_param >> simp[] >>
  qexistsl_tac [`ctx`, `g`, `g'`, `infos`, `runner`] >> simp[] >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem fmp_handoff_backward_proved:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn \/
   LENGTH (fn_user_param_insts fr.hfr_fn) <= LENGTH fr.hfr_params) ==>
  fmp_handoff_backward fr
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  simp[fmp_handoff_backward_def] >> rpt gen_tac >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  Cases_on `decode_stop G tn fr.hfr_fn s \/ in_revert_forward fr.hfr_fn s` >> simp[]
  >- (drule_all fmp_handoff_corridor_abort >> metis_tac[]) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qabbrev_tac `a = fmp_handoff_align s t` >>
  drule fmp_handoff_pre_reachable >> strip_tac >>
  Cases_on `MEM i.inst_opcode [DALLOCA; RETPC_PARAM]`
  >- (drule_all fmp_stretch_back_fmp_ops >> simp[]) >>
  Cases_on `i.inst_opcode = SETFMP`
  >- (drule_all fmp_stretch_back_setfmp >> simp[]) >>
  Cases_on `i.inst_opcode = PARAM`
  >- (`fmp_stage_lowered fr.hfr_infos fr.hfr_context fr.hfr_runner fr.hfr_fn fr.hfr_fn'` by
        fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def] >>
      drule_all fmp_handoff_source_param >> simp[]) >>
  drule fmp_stretch_root_wf >> strip_tac >>
  drule_all frame_reachable_no_phi >> strip_tac >>
  `~MEM i.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; PARAM; SETFMP]` by fs[MEM] >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `MEM i (fn_insts fr.hfr_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `pre_fmp_opcode i.inst_opcode` by metis_tac[pre_fmp_syntax_ok_opcode] >>
  drule_all fmp_handoff_restore_prefix >>
  disch_then (qx_choosel_then [`n`, `tb`, `sm0`, `cut`] strip_assume_tac) >>
  qpat_assum `fmp_handoff_frame_pre fr T _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o MATCH_MP fmp_handoff_pre_reachable) >>
  qpat_x_assum `?seed stk. _` (qx_choosel_then [`seed1`, `stk1`] strip_assume_tac) >>
  `fmp_frame_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed1 sm0
      (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp)
      (fmp_frame_base (w2n fr.hfr_raw_fmp) stk1) fr.hfr_entry_lo cut T
      fr.hfr_fn fr.hfr_fn' fr.hfr_params G tn.t_var a tb` by
    fs[fmp_focus_rel_at_def] >>
  `get_instruction b' tb.vs_inst_idx = SOME i` by
    (`i.inst_opcode <> DALLOCA /\ i.inst_opcode <> RETPC_PARAM` by fs[MEM] >>
     drule_all (SRULE [MEM] (Q.INST [`restored` |-> `T`] fmp_frame_target_fetch_at)) >>
     simp[] >> metis_tac[optionTheory.SOME_11]) >>
  `lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn'` by
    metis_tac[lookup_function_selected_name] >>
  drule_all fmp_handoff_exec_prefix >>
  disch_then (qspec_then `k` assume_tac) >>
  `terminates (step_inst k fr.hfr_target i tb)` by
    (qpat_x_assum `terminates (exec_block k fr.hfr_target b' t)` mp_tac >>
     simp[] >> simp[Once exec_block_def] >>
     Cases_on `step_inst k fr.hfr_target i tb` >> simp[terminates_def]) >>
  mp_tac (Q.INST [`restored` |-> `T`, `sm` |-> `sm0`, `lo` |-> `cut`,
    `t` |-> `tb`, `stk` |-> `stk1`, `zs0` |-> `s.vs_gas_readings`] fmp_handoff_exit_fixed) >>
  simp[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all fmp_stretch_back_kept_nonparam >> simp[]
QED
