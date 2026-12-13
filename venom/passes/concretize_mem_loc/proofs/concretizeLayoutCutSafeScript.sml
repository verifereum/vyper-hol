(*
 * The layout chain's pointer and taint invariants, cut at a gas reading.
 *
 * ptr_discipline and taint_within quantify over every frame_reachable
 * state of a run, so a run cut at its n-th GAS event can't supply them.
 * Their guarded forms ask only for states that have consumed fewer than
 * n gas readings (gas_cut).  The layout chain consults them at the
 * configurations of one joint trace, and gas readings only shrink along
 * a trace, so gas_cut at the trace's end gives it at every configuration
 * on the trace (trace_config_gas_cut).  layout_cut_safe bundles the
 * guarded invariants with gas_cut at the trace's end.
 *
 * With n = SUC (LENGTH vs0.vs_gas_readings) gas_cut always holds, so the
 * whole-run invariants give layout_cut_safe (layout_cut_safe_whole_run).
 *)
Theory concretizeLayoutCutSafe
Ancestors
  frameJointTrace frameJointTransition frameOriginHistory frameOriginReachable
  o1SafeUpto ptrDiscipline ptrSafeRun contextCodegenRel gasOracleReplay gasCount
  stateEquiv venomExecSemantics venomState venomInst list arithmetic

(* ===== Gas readings only shrink ===== *)

Theorem gas_cut_readings_mono:
  gas_cut n vs t /\ LENGTH t.vs_gas_readings <= LENGTH s.vs_gas_readings ==>
  gas_cut n vs s
Proof
  simp[gas_cut_def]
QED

Theorem step_inst_noninvoke_readings_le:
  inst.inst_opcode <> INVOKE /\
  (step_inst fuel ctx inst s = OK t \/ step_inst fuel ctx inst s = IntRet v t) ==>
  LENGTH t.vs_gas_readings <= LENGTH s.vs_gas_readings
Proof
  strip_tac >> gvs[step_inst_non_invoke] >> (
  Cases_on `inst.inst_opcode = GAS`
  >- gvs[step_inst_base_def, exec_gas_def, AllCaseEqs()] >>
  `gas_replay_at 0 (step_inst_base inst) s` by simp[gas_base_non_gas] >>
  `s with vs_gas_readings := s.vs_gas_readings = s` by
    simp[venom_state_component_equality] >>
  gvs[gas_replay_at_def] >>
  first_x_assum (qspec_then `s.vs_gas_readings` mp_tac) >>
  gvs[lift_result_def])
QED

Theorem enters_block_readings:
  enters_block fn s s1 ==> s1.vs_gas_readings = s.vs_gas_readings
Proof
  simp[enters_block_def] >> strip_tac >> gvs[] >>
  drule gas_count_phis_ok >> simp[]
QED

Theorem return_readings_le:
  step_inst fuel ctx rinst s = IntRet ret s_end /\
  bind_outputs outs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state caller s_end)) = SOME s' ==>
  LENGTH s'.vs_gas_readings <= LENGTH s.vs_gas_readings
Proof
  strip_tac >> drule step_inst_intret_not_invoke >> strip_tac >>
  drule gas_bind_outputs_readings >> simp[] >> strip_tac >>
  irule step_inst_noninvoke_readings_le >> metis_tac[]
QED

Definition joint_state_def:
  joint_state (JointConfig stk PG G tn fn inst s oms om hs h) = s
End

Theorem joint_transition_readings_le:
  joint_transition ctx q ev q' ==>
  LENGTH (joint_state q').vs_gas_readings <=
  LENGTH (joint_state q).vs_gas_readings
Proof
  simp[Once joint_transition_cases] >> rpt strip_tac >>
  gvs[joint_state_def]
  >- (irule step_inst_noninvoke_readings_le >> metis_tac[])
  >- (drule enters_block_readings >> simp[] >> strip_tac >>
      irule step_inst_noninvoke_readings_le >>
      `inst.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >>
      metis_tac[])
  >- (drule enters_block_readings >> drule gas_setup_callee_readings >>
      simp[])
  >> metis_tac[return_readings_le]
QED

Theorem joint_chain_readings_le:
  !es q qs r. joint_chain ctx q es qs r ==>
    EVERY (\u. LENGTH (joint_state r).vs_gas_readings <=
               LENGTH (joint_state u).vs_gas_readings) (q::qs)
Proof
  Induct >> Cases_on `qs` >> simp[joint_chain_def] >>
  rpt gen_tac >> strip_tac >> first_x_assum drule >> simp[] >>
  strip_tac >> drule joint_transition_readings_le >> decide_tac
QED

Theorem trace_config_gas_cut:
  joint_trace vs0 C q0 es qs q /\ gas_cut n vs0 (joint_state q) /\
  k <= LENGTH es ==>
  gas_cut n vs0 (joint_state (EL k (q0::qs)))
Proof
  simp[joint_trace_def] >> strip_tac >>
  `LENGTH es = LENGTH qs` by metis_tac[joint_chain_length] >>
  drule joint_chain_readings_le >> rewrite_tac[EVERY_EL] >>
  disch_then (qspec_then `k` mp_tac) >> impl_tac >- gvs[] >>
  metis_tac[gas_cut_readings_mono]
QED

(* ===== The bundled premise ===== *)

Definition layout_cut_safe_def:
  layout_cut_safe D lo n vs0 C q <=>
    ptr_discipline_upto lo n C vs0 /\ taint_within_upto D n C vs0 /\
    gas_cut n vs0 (joint_state q) /\ alloca_frontier_upto n C vs0
End

Theorem layout_cut_safe_whole_run:
  EVERY wf_function C.ctx_functions /\ mem_inv raw_mem_ok C vs0 /\
  ptr_discipline lo C vs0 /\ taint_within D C vs0 ==>
  layout_cut_safe D lo (SUC (LENGTH vs0.vs_gas_readings)) vs0 C q
Proof
  simp[layout_cut_safe_def, gas_cut_def, mem_inv_raw_alloca_frontier_upto,
       ptr_discipline_upto_whole, taint_within_upto_whole]
QED

(* A configuration on the trace is frame-reachable and inside the cut. *)
Theorem layout_cut_safe_frame:
  layout_cut_safe D lo n vs0 C qend /\ joint_trace vs0 C q0 es qs qend /\
  k <= LENGTH es /\ EL k (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
  frame_reachable vs0 C stk PG G tn fn inst s /\ gas_cut n vs0 s
Proof
  strip_tac >>
  `LENGTH es = LENGTH qs` by metis_tac[joint_trace_def, joint_chain_length] >>
  conj_tac
  >- (drule joint_trace_prefix_reachable >> rewrite_tac[EVERY_EL] >>
      disch_then (qspec_then `k` mp_tac) >> impl_tac >- gvs[] >>
      gvs[joint_config_reachable_def] >>
      metis_tac[joint_origin_history_erasure, origin_frame_erasure]) >>
  `gas_cut n vs0 (joint_state (EL k (q0::qs)))` by
    (irule trace_config_gas_cut >> qexistsl_tac [`C`, `es`, `qend`] >>
     fs[layout_cut_safe_def]) >>
  gvs[joint_state_def]
QED

(* The alloca frontier at a configuration on the trace fits a word. *)
Theorem layout_cut_safe_frontier:
  layout_cut_safe D lo n vs0 C qend /\ joint_trace vs0 C q0 es qs qend /\
  k <= LENGTH es /\ EL k (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
  s.vs_alloca_next < dimword (:256)
Proof
  strip_tac >> drule_all layout_cut_safe_frame >>
  fs[layout_cut_safe_def, alloca_frontier_upto_def] >> metis_tac[]
QED

Theorem layout_cut_safe_edge_frame:
  layout_cut_safe D lo n vs0 C qend /\ joint_trace vs0 C q0 es qs qend /\
  k < LENGTH es /\ EL k (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
  frame_reachable vs0 C stk PG G tn fn inst s /\ gas_cut n vs0 s
Proof
  strip_tac >> `k <= LENGTH es` by decide_tac >>
  drule_all layout_cut_safe_frame >> simp[]
QED

Theorem ptr_discipline_upto_at:
  ptr_discipline_upto lo n C vs0 /\
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs0 C stk PG G tn fn inst s /\ gas_cut n vs0 s ==>
  (~decode_stop G tn fn s ==>
   access_ok lo G fn inst s /\ taint_ok fn tn inst s) /\ allocas_from lo s /\
  (ctx_has_dalloca C ==> allocas_below_fmp s)
Proof
  simp[ptr_discipline_upto_def, ptr_state_ok_def] >> metis_tac[]
QED

Triviality frame_decode_step_allocation_fields:
  (decodeAbortDefs$pure_decode_opcode inst.inst_opcode \/
   MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) /\
  step_inst_base inst s = OK t ==>
  t.vs_allocas = s.vs_allocas /\ t.vs_fmp = s.vs_fmp /\
  t.vs_initial_fmp = s.vs_initial_fmp /\ t.vs_gas_readings = s.vs_gas_readings
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS /\
   inst.inst_opcode <> ALLOCA /\ inst.inst_opcode <> SETFMP /\
   inst.inst_opcode <> DALLOCA /\ ~is_terminator inst.inst_opcode /\
   ~is_alloca_op inst.inst_opcode /\ ~is_ext_call_op inst.inst_opcode` by
    (qpat_assum `_ \/ MEM _ _` mp_tac >> POP_ASSUM_LIST (K all_tac) >>
     qspec_tac (`(inst:instruction).inst_opcode`, `opc:opcode`) >> Cases >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def,
          is_terminator_def, is_alloca_op_def, is_ext_call_op_def]) >>
  metis_tac[venomMemProofsTheory.step_inst_base_preserves_allocas,
            venomInstProofs1Theory.step_inst_base_preserves_fmp_ordinary,
            ctxLookupAgreeHelpersTheory.step_inst_base_initial_fmp,
            oracleExecPropsTheory.step_inst_base_gas_readings]
QED

fun decode_cut_rule th =
  BETA_RULE (Q.SPEC `\G tn fn inst s. ~decode_stop G tn fn s` th)

(* A decode window can change variables, but leaves the allocation fields
   and the gas cut of its starting state intact. *)
Theorem frame_reachable_allocas_upto:
  !vs0 C stk PG G tn fn inst s.
  frame_reachable vs0 C stk PG G tn fn inst s ==>
  ptr_discipline_upto lo n C vs0 /\ gas_cut n vs0 s ==>
  allocas_from lo s /\ (ctx_has_dalloca C ==> allocas_below_fmp s)
Proof
  ho_match_mp_tac frame_reachable_strongind >> rpt conj_tac
  >- (rpt strip_tac >>
      drule_all (decode_cut_rule frame_reachable_while_entry) >>
      metis_tac[ptr_discipline_upto_at])
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      rename1 `step_inst fuel C inst s = OK t` >>
      Cases_on `decodeAbortDefs$pure_decode_opcode inst.inst_opcode \/
                MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]`
      >- (`step_inst_base inst s = OK t` by metis_tac[step_inst_non_invoke] >>
          drule_all_then strip_assume_tac frame_decode_step_allocation_fields >>
          gvs[gas_cut_def, allocas_from_def, allocas_below_fmp_def] >> metis_tac[]) >>
      `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
         vs0 C stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
        (irule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
         fs[]) >>
      drule_all (decode_cut_rule frame_reachable_while_next) >>
      metis_tac[ptr_discipline_upto_at])
  >- (rpt strip_tac >>
      `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
         vs0 C stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
        (irule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
         simp[decodeAbortDefsTheory.pure_decode_opcode_def,
              decodeAbortDefsTheory.operand_only_opcode_def] >>
         Cases_on `inst.inst_opcode` >> gvs[is_terminator_def]) >>
      drule_all (decode_cut_rule frame_reachable_while_block) >>
      metis_tac[ptr_discipline_upto_at])
  >- (rpt strip_tac >>
      `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
         vs0 C stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
        (irule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
         fs[decodeAbortDefsTheory.pure_decode_opcode_def,
            decodeAbortDefsTheory.operand_only_opcode_def]) >>
      drule_all (decode_cut_rule frame_reachable_while_call) >>
      metis_tac[ptr_discipline_upto_at]) >>
  rpt strip_tac >>
  rename1 `frame_reachable vs0 C (fr::stk) PG G tn fn rinst s` >>
  `is_terminator rinst.inst_opcode` by
    (drule step_inst_intret_not_invoke >> strip_tac >>
     metis_tac[step_inst_non_invoke, opcodeClassTheory.step_inst_base_no_intret]) >>
  `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
     vs0 C (fr::stk) PG G tn fn rinst s /\ ~decode_stop G tn fn s` by
    (irule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def] >>
     Cases_on `rinst.inst_opcode` >> gvs[is_terminator_def]) >>
  drule_all (decode_cut_rule frame_reachable_while_ret) >>
  metis_tac[ptr_discipline_upto_at]
QED

Theorem frame_reachable_allocas:
  frame_reachable vs0 C stk PG G tn fn inst s /\ ptr_discipline lo C vs0 ==>
  allocas_from lo s /\ (ctx_has_dalloca C ==> allocas_below_fmp s)
Proof
  metis_tac[frame_reachable_allocas_upto, ptr_discipline_upto_whole, gas_cut_whole]
QED

Theorem frame_reachable_write_while:
  frame_reachable vs0 C stk PG G tn fn inst s /\
  source_memory_write_ranges inst s <> [] ==>
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs0 C stk PG G tn fn inst s /\ ~decode_stop G tn fn s
Proof
  strip_tac >>
  irule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
  simp[decodeAbortDefsTheory.pure_decode_opcode_def,
       decodeAbortDefsTheory.operand_only_opcode_def] >>
  Cases_on `inst.inst_opcode` >>
  gvs[codegenRelTheory.source_memory_write_ranges_def]
QED

Triviality active_inst_selected_block:
  active_inst fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  (!b. MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb ==>
       lookup_block s.vs_current_bb fn.fn_blocks = SOME b) ==>
  get_instruction bb s.vs_inst_idx = SOME inst
Proof
  simp[active_inst_def, get_instruction_def] >> metis_tac[optionTheory.SOME_11]
QED

Theorem layout_active_nonwindow_not_decode_stop:
  active_inst fn inst s /\
  ~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT /\
  inst.inst_opcode <> NOP ==>
  ~decode_stop G tn fn s
Proof
  strip_tac >> strip_tac >>
  mp_tac (Q.INST [`G` |-> `G`, `tn` |-> `tn`, `fn` |-> `fn`,
                  `inst` |-> `inst`, `s` |-> `s`] decodeStopReachTheory.decode_frame_window) >>
  simp[]
QED

Theorem frame_reachable_access_while:
  frame_reachable vs0 C stk PG G tn fn inst s /\
  ~decode_stop G tn fn s /\
  (source_memory_write_ranges inst s <> [] \/ source_memory_read_ranges inst s <> []) ==>
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs0 C stk PG G tn fn inst s /\ ~decode_stop G tn fn s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~decodeAbortDefs$pure_decode_opcode inst.inst_opcode /\
   inst.inst_opcode <> ASSERT /\ inst.inst_opcode <> NOP` by
    (qpat_assum `source_memory_write_ranges _ _ <> [] \/ _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     Cases_on `inst.inst_opcode` >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def,
          codegenRelTheory.source_memory_write_ranges_def, source_memory_read_ranges_def]) >>
  `active_inst fn inst s` by
    (qpat_x_assum `frame_reachable _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  drule decodeStopReachTheory.frame_reachable_until_decode >> strip_tac
  >- simp[] >>
  drule_all_then assume_tac active_inst_selected_block >>
  Cases_on `n` >>
  gvs[get_instruction_def, rich_listTheory.DROP_CONS_EL,
      decodeAbortDefsTheory.pure_decode_run_def, decodeAbortDefsTheory.decode_fault_at_def]
QED

Definition layout_decode_stop_config_def:
  layout_decode_stop_config (JointConfig stk PG G tn fn inst s oms om hs h) <=>
    decode_stop G tn fn s
End

Theorem layout_joint_before_decode:
  !k. joint_trace vs0 C q0 es qs qend /\ k < LENGTH (q0::qs) /\
      (!m. m < k ==> ~layout_decode_stop_config (EL m (q0::qs))) ==>
      case EL k (q0::qs) of JointConfig stk PG G tn fn inst s oms om hs h =>
        frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
          vs0 C stk PG G tn fn inst s
Proof
  Induct
  >- (simp[joint_trace_def, Once joint_initial_cases] >>
      strip_tac >> gvs[] >> irule frame_reachable_while_entry >> metis_tac[]) >>
  rpt strip_tac >>
  `LENGTH es = LENGTH qs` by metis_tac[joint_trace_def, joint_chain_length] >>
  `k < LENGTH es` by fs[] >>
  drule_all joint_trace_edge_at >> strip_tac >>
  qpat_x_assum `_ ==> case _ of JointConfig _ _ _ _ _ _ _ _ _ _ _ => _` mp_tac >>
  impl_tac >- (simp[] >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  qpat_x_assum `!m. _ ==> ~layout_decode_stop_config _` (qspec_then `k` mp_tac) >>
  simp[] >>
  qpat_x_assum `joint_transition _ _ _ _` mp_tac >>
  simp[Once joint_transition_cases] >> rpt strip_tac >>
  gvs[layout_decode_stop_config_def]
  >- (irule frame_reachable_while_next >> simp[] >> metis_tac[])
  >- (irule frame_reachable_while_block >> simp[] >> metis_tac[])
  >- (irule frame_reachable_while_call >> simp[] >> metis_tac[]) >>
  irule frame_reachable_while_ret >> simp[] >> metis_tac[]
QED

Triviality layout_decode_prefix_next:
  joint_transition C (JointConfig stk PG G tn fn inst s oms om hs h) ev q' /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  (!b. MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb ==>
    lookup_block s.vs_current_bb fn.fn_blocks = SOME b) /\
  decode_abort_prefix_at bb s ==>
  ?G' tn' inst' t om' h'.
    q' = JointConfig stk PG G' tn' fn inst' t oms om' hs h' /\
    decode_abort_prefix_at bb t /\
    t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = SUC s.vs_inst_idx
Proof
  simp[Once joint_transition_cases] >>
  disch_then (CONJUNCTS_THEN2 strip_assume_tac strip_assume_tac) >> gvs[] >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    (irule active_inst_selected_block >> qexists_tac `fn` >>
     asm_simp_tac std_ss [] >> metis_tac[]) >>
  drule_all decodeStopReachTheory.decode_abort_prefix_step >> strip_tac >>
  gvs[]
  >~ [`F`] >- (drule venomRetPropsTheory.step_inst_IntRet_opcode >>
      disch_then (strip_assume_tac o REWRITE_RULE [callLayoutDefsTheory.is_raw_return_opcode_def]) >>
      gvs[is_terminator_def]) >>
  qpat_assum `!fuel ctx t. step_inst fuel ctx inst s = OK t ==> _`
    (qspecl_then [`fuel`, `C`, `s'`] mp_tac) >> simp[]
QED

Theorem layout_joint_after_decode:
  !d. joint_trace vs0 C q0 es qs qend /\ m + d < LENGTH (q0::qs) /\
    EL m (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    (!b. MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb ==>
      lookup_block s.vs_current_bb fn.fn_blocks = SOME b) /\
    decode_abort_prefix_at bb s ==>
    ?G' tn' i' t om' h'.
      EL (m + d) (q0::qs) = JointConfig stk PG G' tn' fn i' t oms om' hs h' /\
      decode_abort_prefix_at bb t /\
      t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx + d
Proof
  Induct >- (simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  `m + d < LENGTH es` by
    (fs[joint_trace_def] >> drule joint_chain_length >> simp[]) >>
  `m + d < LENGTH (q0::qs)` by decide_tac >>
  first_x_assum drule_all >> simp[] >> strip_tac >>
  drule_all joint_trace_edge_at >> strip_tac >>
  qpat_x_assum `joint_transition _ _ _ _` mp_tac >>
  simp[arithmeticTheory.ADD_CLAUSES] >> strip_tac >>
  `lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
   (!b. MEM b fn.fn_blocks /\ b.bb_label = t.vs_current_bb ==>
     lookup_block t.vs_current_bb fn.fn_blocks = SOME b)` by metis_tac[] >>
  drule_all layout_decode_prefix_next >> strip_tac >>
  simp[arithmeticTheory.ADD_CLAUSES] >> metis_tac[]
QED

Triviality layout_decode_at_or_after_phis:
  decode_abort_prefix_at bb s ==>
  phi_prefix_length bb.bb_instructions <= s.vs_inst_idx
Proof
  strip_tac >> CCONTR_TAC >> fs[NOT_LESS_EQUAL] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (assume_tac (Q.SPEC `bb.bb_instructions` venomExecProofsTheory.phi_prefix_length_le) >>
     decide_tac) >>
  `get_instruction bb s.vs_inst_idx = SOME (EL s.vs_inst_idx bb.bb_instructions)` by
    simp[get_instruction_def] >>
  drule_all decodeStopReachTheory.decode_abort_window >>
  simp[venomExecProofsTheory.phi_prefix_length_el_phi,
    decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def]
QED

Theorem layout_joint_decode_after_stop:
  joint_trace vs0 C q0 es qs qend /\ n < LENGTH (q0::qs) /\
  EL n (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
  m < n /\ layout_decode_stop_config (EL m (q0::qs)) ==>
  ?bb p. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    (!b. MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb ==>
      lookup_block s.vs_current_bb fn.fn_blocks = SOME b) /\
    decode_abort_prefix_at bb s /\ decode_abort_prefix_at bb p /\
    p.vs_inst_idx < s.vs_inst_idx
Proof
  strip_tac >> Cases_on `EL m (q0::qs)` >>
  fs[layout_decode_stop_config_def, decode_stop_def,
      decodeAbortDefsTheory.in_decode_abort_prefix_def] >>
  `m + (n - m) = n` by decide_tac >>
  qpat_assum `m + (n - m) = n` (fn idx =>
    drule_all (PURE_REWRITE_RULE [idx, LENGTH]
      (Q.SPEC `n - m` layout_joint_after_decode))) >>
  strip_tac >> gvs[] >>
  qexists_tac `v` >> simp[] >> decide_tac
QED

Theorem layout_joint_nonwindow_history:
  joint_trace vs0 C q0 es qs qend /\ n < LENGTH (q0::qs) /\
  EL n (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
  active_inst fn inst s /\ ~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT /\
  inst.inst_opcode <> NOP ==>
  !m. m < SUC n ==> ~layout_decode_stop_config (EL m (q0::qs))
Proof
  rpt strip_tac >>
  `m < n \/ m = n` by decide_tac
  >- (drule_all layout_joint_decode_after_stop >>
      strip_tac >> drule_all active_inst_selected_block >> strip_tac >>
      drule_all decodeStopReachTheory.decode_abort_window >> fs[]) >>
  gvs[layout_decode_stop_config_def] >>
  mp_tac (Q.INST [`G` |-> `G`, `tn` |-> `tn`] layout_active_nonwindow_not_decode_stop) >>
  simp[]
QED

Theorem layout_joint_block_entry_before_decode:
  joint_trace vs0 C q0 es qs qend /\ n < LENGTH (q0::qs) /\
  EL n (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx = phi_prefix_length bb.bb_instructions ==>
  !m. m < n ==> ~layout_decode_stop_config (EL m (q0::qs))
Proof
  rpt strip_tac >> drule_all layout_joint_decode_after_stop >> strip_tac >>
  gvs[] >> drule layout_decode_at_or_after_phis >> decide_tac
QED

Theorem layout_cut_safe_ptr_at:
  layout_cut_safe D lo n vs0 C qend /\ joint_trace vs0 C q0 es qs qend /\
  k <= LENGTH es /\ EL k (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
  ((frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      vs0 C stk PG G tn fn inst s /\ ~decode_stop G tn fn s) ==>
   access_ok lo G fn inst s /\ taint_ok fn tn inst s) /\ allocas_from lo s /\
  (ctx_has_dalloca C ==> allocas_below_fmp s)
Proof
  strip_tac >> drule_all layout_cut_safe_frame >> strip_tac >>
  fs[layout_cut_safe_def] >>
  drule_all_then strip_assume_tac frame_reachable_allocas_upto >>
  simp[] >> strip_tac >>
  drule_all_then strip_assume_tac ptr_discipline_upto_at >> simp[]
QED

Theorem layout_cut_safe_ptr_edge:
  layout_cut_safe D lo n vs0 C qend /\ joint_trace vs0 C q0 es qs qend /\
  k < LENGTH es /\ EL k (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
  ((frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      vs0 C stk PG G tn fn inst s /\ ~decode_stop G tn fn s) ==>
   access_ok lo G fn inst s /\ taint_ok fn tn inst s) /\ allocas_from lo s /\
  (ctx_has_dalloca C ==> allocas_below_fmp s)
Proof
  strip_tac >> `k <= LENGTH es` by decide_tac >>
  drule_all layout_cut_safe_ptr_at >> simp[]
QED

Theorem layout_cut_safe_ptr_cfg:
  layout_cut_safe D lo n vs0 C qend /\ joint_trace vs0 C q0 es qs qend /\
  k < LENGTH (q0::qs) /\
  EL k (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
  ((frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      vs0 C stk PG G tn fn inst s /\ ~decode_stop G tn fn s) ==>
   access_ok lo G fn inst s /\ taint_ok fn tn inst s) /\ allocas_from lo s /\
  (ctx_has_dalloca C ==> allocas_below_fmp s)
Proof
  strip_tac >>
  `LENGTH es = LENGTH qs` by metis_tac[joint_trace_def, joint_chain_length] >>
  `k <= LENGTH es` by fs[] >>
  drule_all layout_cut_safe_ptr_at >> simp[]
QED

Theorem layout_cut_safe_frame_cfg:
  layout_cut_safe D lo n vs0 C qend /\ joint_trace vs0 C q0 es qs qend /\
  k < LENGTH (q0::qs) /\
  EL k (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
  frame_reachable vs0 C stk PG G tn fn inst s /\ gas_cut n vs0 s
Proof
  strip_tac >>
  `LENGTH es = LENGTH qs` by metis_tac[joint_trace_def, joint_chain_length] >>
  `k <= LENGTH es` by fs[] >>
  drule_all layout_cut_safe_frame >> simp[]
QED

(* The request clause, at a request-growing step inside the cut. *)
Theorem taint_within_upto_request:
  taint_within_upto D n ctx vs /\
  frame_reachable vs ctx stk PG G tn fn inst s /\ gas_cut n vs s /\
  active_inst fn inst s /\ inst.inst_opcode <> INVOKE /\
  step_inst fuel ctx inst s = OK s' /\
  LENGTH s.vs_requests < LENGTH s'.vs_requests ==>
  tn.t_stor SUBSET
    D.d_stor s.vs_call_ctx.cc_address
      (s.vs_accounts s.vs_call_ctx.cc_address).storage /\
  tn.t_trans SUBSET
    D.d_trans s.vs_call_ctx.cc_address
      (s.vs_transient s.vs_call_ctx.cc_address)
Proof
  strip_tac >> fs[taint_within_upto_def] >> first_x_assum drule_all >> simp[]
QED

(* The halt clause, at a halting step inside the cut. *)
Theorem taint_within_upto_halt:
  taint_within_upto D n ctx vs /\
  frame_reachable vs ctx stk PG G T0 fn inst s /\ gas_cut n vs s /\
  active_inst fn inst s /\ inst.inst_opcode <> INVOKE /\
  step_inst fuel ctx inst s = Halt s_h ==>
  (step_taint inst s s_h T0).t_stor SUBSET
    D.d_stor s_h.vs_call_ctx.cc_address
      (s_h.vs_accounts s_h.vs_call_ctx.cc_address).storage /\
  (step_taint inst s s_h T0).t_trans SUBSET
    D.d_trans s_h.vs_call_ctx.cc_address
      (s_h.vs_transient s_h.vs_call_ctx.cc_address) /\
  (step_taint inst s s_h T0).t_imm SUBSET D.d_imm s_h.vs_immutables /\
  ret_taint T0 inst s SUBSET D.d_ret s_h.vs_returndata
Proof
  strip_tac >> fs[taint_within_upto_def] >> first_x_assum drule_all >> simp[]
QED
