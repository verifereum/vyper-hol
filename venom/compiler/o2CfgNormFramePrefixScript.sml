(* Finite instruction prefixes with a single oracle for all internal calls. *)
Theory o2CfgNormFramePrefix
Ancestors
  o2CfgNormCallOracle o1PassLift o1FrameLockstep contextCodegenRel
  venomExecSemantics venomExecProps venomInstProps venomInstProofs1 venomState
  passSimulationDefs arithmetic

Inductive o2_frame_prefix:
[~start:]
  (!K f s0 i s1.
     enters_block f s0 s1 /\ active_inst f i s1 ==>
     o2_frame_prefix K f s0 i s1)
[~next:]
  (!K f s0 i j s u.
     o2_frame_prefix K f s0 i s /\
     ~is_terminator i.inst_opcode /\ o2_oracle_step K i s = OK u /\
     active_inst f j (u with vs_inst_idx := SUC s.vs_inst_idx) ==>
     o2_frame_prefix K f s0 j (u with vs_inst_idx := SUC s.vs_inst_idx))
[~block:]
  (!K f s0 i j s u s1.
     o2_frame_prefix K f s0 i s /\
     is_terminator i.inst_opcode /\ o2_oracle_step K i s = OK u /\
     ~u.vs_halted /\ enters_block f u s1 /\ active_inst f j s1 ==>
     o2_frame_prefix K f s0 j s1)
End

Theorem o2_frame_prefix_active:
  !K f s0 i s. o2_frame_prefix K f s0 i s ==> active_inst f i s
Proof
  ho_match_mp_tac o2_frame_prefix_ind >> simp[]
QED

Theorem o2_real_oracle_step_extend[local]:
  step_inst k C i s = OK u /\ k <= h /\ s.vs_labels = labels ==>
  o2_oracle_step (o2_real_oracle C labels h) i s = OK u
Proof
  strip_tac >> qpat_x_assum `s.vs_labels = labels` (SUBST_ALL_TAC o SYM) >>
  simp[o2_oracle_step_replay] >>
  irule (cj 1 venomExecPropsTheory.fuel_mono) >> simp[] >> metis_tac[]
QED

Theorem o2_frame_reach_to_prefix:
  !C f s0 i s. frame_reach C f s0 i s ==>
    s.vs_labels = s0.vs_labels /\
    ?k. !h. k <= h ==>
      o2_frame_prefix (o2_real_oracle C s0.vs_labels h) f s0 i s
Proof
  ho_match_mp_tac frame_reach_ind >> rpt conj_tac >> rpt strip_tac
  >- metis_tac[enters_block_labels]
  >- (qexists_tac `0` >> metis_tac[o2_frame_prefix_start])
  >- (simp[] >> metis_tac[step_inst_preserves_labels_always])
  >- (rename1 `step_inst fuel C i s = OK u` >>
      qexists_tac `MAX k fuel` >> simp[MAX_LE] >> rpt strip_tac >>
      drule_all o2_real_oracle_step_extend >> strip_tac >>
      irule o2_frame_prefix_next >> metis_tac[])
  >- metis_tac[enters_block_labels, step_inst_preserves_labels_always]
  >> rename1 `step_inst fuel C i s = OK u` >>
  qexists_tac `MAX k fuel` >> simp[MAX_LE] >> rpt strip_tac >>
  drule_all o2_real_oracle_step_extend >> strip_tac >>
  irule o2_frame_prefix_block >> metis_tac[]
QED

Theorem o2_oracle_step_ok_replay:
  o2_oracle_step oracle i s = OK u /\
  o2_oracle_agree oracle (o2_real_oracle C s.vs_labels k) ==>
  step_inst k C i s = OK u
Proof
  strip_tac >>
  `terminates (o2_oracle_step oracle i s)` by simp[terminates_def] >>
  drule_all o2_oracle_step_success >> simp[o2_oracle_step_replay] >>
  Cases_on `step_inst k C i s` >> simp[step_result_rel_def, frame_result_rel_def]
QED

Theorem o2_frame_prefix_to_reach:
  !K f s0 i s. o2_frame_prefix K f s0 i s ==>
    !C k. o2_oracle_agree K (o2_real_oracle C s0.vs_labels k) ==>
    frame_reach C f s0 i s /\ s.vs_labels = s0.vs_labels
Proof
  ho_match_mp_tac o2_frame_prefix_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- metis_tac[frame_reach_start, enters_block_labels]
  >> first_x_assum (drule_then strip_assume_tac) >>
  `step_inst k C i s = OK u` by metis_tac[o2_oracle_step_ok_replay] >>
  drule_then assume_tac step_inst_preserves_labels_always >> conj_tac
  >- metis_tac[frame_reach_next]
  >- simp[]
  >- metis_tac[frame_reach_block]
  >> metis_tac[enters_block_labels]
QED

Theorem o2_invoke_result_keeps_bb[local]:
  invoke_result outs s r = OK u ==> u.vs_current_bb = s.vs_current_bb
Proof
  Cases_on `r` >> simp[invoke_result_def, AllCaseEqs()] >> strip_tac >>
  mp_tac (Q.ISPEC `\s:venom_state. s.vs_current_bb` bind_outputs_preserves) >>
  simp[update_var_def] >> disch_then drule >>
  Cases_on `i.iret_adopt_fmp` >> simp[adopt_return_fmp_def, merge_callee_state_def]
QED

Theorem o2_oracle_nonterm_keeps_bb:
  ~is_terminator i.inst_opcode /\ o2_oracle_step oracle i s = OK u ==>
  u.vs_current_bb = s.vs_current_bb
Proof
  Cases_on `i.inst_opcode = INVOKE`
  >- (simp[o2_oracle_step_def, AllCaseEqs()] >> metis_tac[o2_invoke_result_keeps_bb])
  >> strip_tac >>
  `step_inst 0 ARB i s = OK u` by gvs[step_inst_non_invoke, o2_oracle_step_def] >>
  metis_tac[step_preserves_control_flow]
QED
