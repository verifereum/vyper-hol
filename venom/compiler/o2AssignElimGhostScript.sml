Theory o2AssignElimGhost
Ancestors
  assignElimReach assignElimMap assignElimDefs o2AssignElimWindow o2AssignElimCopyRun
  contextCodegenRel venomExecSemantics o1FrameLockstep ptrPhiUpdate ptrTaintClean ptrDiscipline o1PassLift
  frameCfgBoundary frameHistoryCfg frameHistoryInstructions
  venomSsaAvailability[qualified, ignore_grammar] venomInstProofs
  venomWf venomWfProps venomExecProofs venomState venomInst
  finite_map list pred_set

Definition ae_copy_ghost_at_def:
  ae_copy_ghost_at fn i s G tv <=>
    !bb v src. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      FLOOKUP (assign_elim_copy fn) v = SOME src /\
      def_available_at fn bb (SOME i) v ==>
      op_prov G (Var v) = op_prov G src /\
      op_taint (entry_taint with t_var := tv) (Var v) =
        op_taint (entry_taint with t_var := tv) src
End

Theorem ae_copy_ghost_entry[local]:
  wf_function fn /\ ssa_form fn /\ fn_entry_label fn = SOME s.vs_current_bb /\
  enters_block fn s0 s /\ active_inst fn i s ==>
  ae_copy_ghost_at fn i s G tv
Proof
  strip_tac >> simp[ae_copy_ghost_at_def] >> rpt strip_tac >>
  drule enters_block_entry_index >> strip_tac >>
  drule lookup_block_MEM >> drule lookup_block_label >> strip_tac >> strip_tac >>
  fs[active_inst_def] >>
  `bb' = bb /\ bb'' = bb` by metis_tac[same_label_same_block] >> gvs[] >>
  metis_tac[assign_elim_entry_copy_unavailable]
QED

Theorem ae_copy_succ_cases[local]:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ SUC n < LENGTH bb.bb_instructions /\ i = EL n bb.bb_instructions /\
  FLOOKUP (assign_elim_copy fn) v = SOME src /\
  def_available_at fn bb (SOME (EL (SUC n) bb.bb_instructions)) v ==>
  (i.inst_opcode = ASSIGN /\ i.inst_outputs = [v] /\ i.inst_operands = [src] /\
    (!w. src = Var w ==> w <> v)) \/
  (~MEM v i.inst_outputs /\ def_available_at fn bb (SOME i) v /\
    (!w. src = Var w ==> ~MEM w i.inst_outputs))
Proof
  strip_tac >>
  `MEM i bb.bb_instructions` by (gvs[] >> simp[EL_MEM]) >>
  Cases_on `MEM v i.inst_outputs`
  >- (disj1_tac >> drule assign_elim_copy_lookup >> strip_tac >>
      rename1 `is_forwardable_assign _ di` >>
      `di = i` by metis_tac[ssa_form_output_unique, MEM] >> gvs[] >>
      drule assign_elim_forwardable_shape >> strip_tac >>
      simp[] >> rpt strip_tac >> gvs[] >>
      drule_all assign_elim_copy_available >> strip_tac >>
      rename1 `is_forwardable_assign _ writer` >>
      `writer = EL n bb.bb_instructions` by metis_tac[ssa_form_output_unique, MEM] >>
      gvs[] >> metis_tac[venomSsaAvailabilityTheory.ssa_output_unavailable_at_definition, MEM]) >>
  disj2_tac >> simp[] >>
  `def_available_at fn bb (SOME i) v` by metis_tac[available_before_succ] >> simp[] >>
  rpt strip_tac >> gvs[] >>
  `def_available_at fn bb (SOME (EL n bb.bb_instructions)) w` by metis_tac[assign_elim_copy_available] >>
  metis_tac[venomSsaAvailabilityTheory.ssa_output_unavailable_at_definition]
QED

Theorem ae_copy_ghost_next[local]:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  active_inst fn i s /\ active_inst fn j (t with vs_inst_idx := SUC s.vs_inst_idx) /\
  ae_copy_ghost_at fn i s G tn.t_var /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  step_inst fuel C i s = OK t ==>
  ae_copy_ghost_at fn j (t with vs_inst_idx := SUC s.vs_inst_idx)
    (step_prov PG G i t) (step_taint i s t tn).t_var
Proof
  strip_tac >> drule_all step_preserves_control_flow >> strip_tac >>
  simp[ae_copy_ghost_at_def] >> rpt gen_tac >> strip_tac >>
  drule lookup_block_MEM >> drule lookup_block_label >> strip_tac >> strip_tac >>
  fs[active_inst_def] >>
  rename1 `EL s.vs_inst_idx before_bb.bb_instructions = i` >>
  rename1 `EL (SUC s.vs_inst_idx) after_bb.bb_instructions = j` >>
  `before_bb = bb /\ after_bb = bb` by metis_tac[same_label_same_block] >> gvs[] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  mp_tac (Q.INST [`n` |-> `s.vs_inst_idx`, `i` |-> `EL s.vs_inst_idx bb.bb_instructions`,
     `src` |-> `src`, `v` |-> `v`, `fn` |-> `fn`, `bb` |-> `bb`] ae_copy_succ_cases) >>
  simp[] >> strip_tac
  >- (`?value. eval_operand src s = SOME value` by
        (gvs[step_inst_non_invoke, step_inst_base_def, AllCaseEqs()] >> metis_tac[]) >>
      Cases_on `src` >>
      gvs[step_prov_def, step_taint_def, out_prov_def, out_taint_def, first_prov_def, op_prov_def, op_taint_var,
          op_taint_def, var_taint_def, FLOOKUP_set_prov, var_taint_set,
          set_var_taint_def, FLOOKUP_UPDATE] >>
      rename1 `FLOOKUP (assign_elim_copy fn) v = SOME (Var w)` >> Cases_on `FLOOKUP G w` >> simp[]) >>
  `op_prov G (Var v) = op_prov G src /\
    op_taint (entry_taint with t_var := tn.t_var) (Var v) =
      op_taint (entry_taint with t_var := tn.t_var) src` by
    (fs[ae_copy_ghost_at_def] >> metis_tac[]) >>
  Cases_on `src` >> gvs[step_prov_def, step_taint_def, op_prov_def, op_taint_var,
                        op_taint_def, var_taint_def, FLOOKUP_set_prov, var_taint_set, set_var_taint_lookup]
QED

Theorem ae_phi_ghost_nonwrite[local]:
  !xs v.
    (!i. MEM i xs ==> ~MEM v i.inst_outputs) ==>
    FLOOKUP (phis_prov prev G xs) v = FLOOKUP G v /\
    var_taint (phis_taint prev tn xs) v = var_taint tn.t_var v
Proof
  Induct >> simp[phis_prov_def, phis_taint_def] >> rpt strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[FLOOKUP_set_prov, var_taint_set] >> metis_tac[]
QED

Theorem ae_copy_ghost_block[local]:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  fn_reachable fn s.vs_current_bb /\
  active_inst fn i s /\ active_inst fn j entered /\
  ae_copy_ghost_at fn i s G tn.t_var /\
  is_terminator i.inst_opcode /\ step_inst fuel C i s = OK t /\
  ~t.vs_halted /\ enters_block fn t entered ==>
  ae_copy_ghost_at fn j entered (entry_prov fn t G) (entry_taint_vars fn t tn).t_var
Proof
  strip_tac >> drule_all active_terminator_cfg_transition >> strip_tac >>
  drule enters_block_control_labels >> strip_tac >>
  drule enters_block_entry_index >> strip_tac >>
  simp[ae_copy_ghost_at_def] >> rpt gen_tac >> strip_tac >>
  drule lookup_block_MEM >> drule lookup_block_label >> strip_tac >> strip_tac >>
  fs[active_inst_def] >>
  rename1 `EL s.vs_inst_idx old.bb_instructions = i` >>
  rename1 `EL (phi_prefix_length bb.bb_instructions) next.bb_instructions = j` >>
  rename1 `lookup_block t.vs_current_bb fn.fn_blocks = SOME looked` >>
  `next = bb /\ looked = bb` by metis_tac[same_label_same_block] >>
  gvs[] >>
  rename1 `lookup_block t.vs_current_bb fn.fn_blocks = SOME bb` >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME old` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `EL s.vs_inst_idx old.bb_instructions = LAST old.bb_instructions` by
    (fs[wf_function_def, bb_well_formed_def, LAST_EL] >> metis_tac[]) >>
  `def_available_at fn old (SOME (LAST old.bb_instructions)) v` by
    (irule assign_elim_copy_pred_available >> simp[] >> conj_tac >- metis_tac[] >> qexists_tac `bb` >> simp[]) >>
  `op_prov G (Var v) = op_prov G src /\
   op_taint (entry_taint with t_var := tn.t_var) (Var v) =
     op_taint (entry_taint with t_var := tn.t_var) src` by
    (fs[ae_copy_ghost_at_def] >> metis_tac[]) >>
  `!a. MEM a (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) ==>
       ~MEM v a.inst_outputs /\ (!w. src = Var w ==> ~MEM w a.inst_outputs)` by
    metis_tac[assign_elim_copy_phi_no_write] >>
  simp[entry_prov_def, entry_taint_vars_def] >>
  ONCE_REWRITE_TAC [phis_prov_prefix, phis_taint_prefix] >>
  `FLOOKUP (phis_prov t.vs_prev_bb G (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) v =
      FLOOKUP G v /\
   var_taint (phis_taint t.vs_prev_bb tn (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) v =
      var_taint tn.t_var v` by (irule ae_phi_ghost_nonwrite >> simp[]) >>
  Cases_on `src` >> gvs[op_prov_def, op_taint_var, op_taint_def, var_taint_def] >>
  rename1 `FLOOKUP (assign_elim_copy fn) v = SOME (Var w)` >>
  `FLOOKUP (phis_prov t.vs_prev_bb G (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) w =
      FLOOKUP G w /\
   var_taint (phis_taint t.vs_prev_bb tn (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) w =
      var_taint tn.t_var w` by (irule ae_phi_ghost_nonwrite >> simp[] >> metis_tac[]) >>
  gvs[var_taint_def]
QED

Theorem ae_copy_ghost_resume[local]:
  wf_function f.cf_fn /\ ssa_form f.cf_fn /\ fn_defs_reach_uses f.cf_fn /\
  f.cf_inst.inst_opcode = INVOKE /\ active_inst f.cf_fn f.cf_inst f.cf_state /\
  active_inst f.cf_fn j (t with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
  t.vs_current_bb = f.cf_state.vs_current_bb /\
  ae_copy_ghost_at f.cf_fn f.cf_inst f.cf_state f.cf_prov f.cf_tvar ==>
  ae_copy_ghost_at f.cf_fn j (t with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
    (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
    (DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
Proof
  strip_tac >> simp[ae_copy_ghost_at_def] >> rpt gen_tac >> strip_tac >>
  drule lookup_block_MEM >> drule lookup_block_label >> strip_tac >> strip_tac >>
  fs[active_inst_def] >>
  rename1 `EL f.cf_state.vs_inst_idx before_bb.bb_instructions = f.cf_inst` >>
  rename1 `EL (SUC f.cf_state.vs_inst_idx) after_bb.bb_instructions = j` >>
  `before_bb = bb /\ after_bb = bb` by metis_tac[same_label_same_block] >>
  gvs[] >>
  rename1 `lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks = SOME bb` >>
  mp_tac (Q.INST [`n` |-> `f.cf_state.vs_inst_idx`,
    `i` |-> `f.cf_inst`, `src` |-> `src`, `v` |-> `v`, `fn` |-> `f.cf_fn`,
    `bb` |-> `bb`] ae_copy_succ_cases) >> simp[] >> strip_tac >>
  `op_prov f.cf_prov (Var v) = op_prov f.cf_prov src /\
   op_taint (entry_taint with t_var := f.cf_tvar) (Var v) =
     op_taint (entry_taint with t_var := f.cf_tvar) src` by
    (fs[ae_copy_ghost_at_def] >> metis_tac[]) >>
  Cases_on `src` >> gvs[op_prov_def, op_taint_def, FLOOKUP_DRESTRICT]
QED

Theorem ae_copy_ghost_reachable:
  !vs C stk PG G tn fn inst s.
  frame_reachable F vs C stk PG G tn fn inst s ==>
  EVERY (\fn. wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn) C.ctx_functions ==>
  MEM fn C.ctx_functions /\ ae_copy_ghost_at fn inst s G tn.t_var /\
  EVERY (\f. MEM f.cf_fn C.ctx_functions /\ active_inst f.cf_fn f.cf_inst f.cf_state /\
     f.cf_inst.inst_opcode = INVOKE /\
     ae_copy_ghost_at f.cf_fn f.cf_inst f.cf_state f.cf_prov f.cf_tvar) stk
Proof
  ho_match_mp_tac frame_reachable_strongind >> rpt conj_tac
  >- (rpt strip_tac >> drule lookup_function_MEM >> strip_tac >> simp[] >>
      irule ae_copy_ghost_entry >> simp[] >>
      drule enters_block_control_labels >> strip_tac >> gvs[] >>
      fs[EVERY_MEM] >> qexists_tac `vs with <|vs_prev_bb := NONE; vs_current_bb := s.vs_current_bb; vs_inst_idx := 0|>` >> simp[])
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >> suspend "ret"
QED

Resume ae_copy_ghost_reachable[next]:
  rpt gen_tac >> strip_tac >> disch_tac >>
  first_x_assum (drule_then strip_assume_tac) >> simp[] >>
  irule ae_copy_ghost_next >>
  simp[] >> fs[EVERY_MEM] >> qexistsl_tac [`C`,`fuel`] >> simp[]
QED

Resume ae_copy_ghost_reachable[block]:
  rpt gen_tac >> strip_tac >> disch_tac >>
  first_x_assum (drule_then strip_assume_tac) >> simp[] >>
  `EVERY wf_function C.ctx_functions` by fs[EVERY_MEM] >>
  drule_all ae_frame_block_reachable >> strip_tac >>
  irule ae_copy_ghost_block >>
  simp[] >> fs[EVERY_MEM] >> qexistsl_tac [`C`,`fuel`,`inst`,`s`] >> simp[]
QED

Resume ae_copy_ghost_reachable[call]:
  rpt gen_tac >> strip_tac >> disch_tac >>
  first_x_assum (drule_then strip_assume_tac) >>
  drule lookup_function_MEM >> strip_tac >> simp[] >>
  irule ae_copy_ghost_entry >> simp[] >>
  drule_all setup_enters_block_entry >> strip_tac >> fs[EVERY_MEM] >> qexists_tac `cs` >> simp[]
QED

Resume ae_copy_ghost_reachable[ret]:
  rpt gen_tac >> strip_tac >> disch_tac >>
  first_x_assum (drule_then strip_assume_tac) >> gvs[] >>
  drule return_binding_current_bb >> strip_tac >>
  irule ae_copy_ghost_resume >> simp[] >>
  fs[EVERY_MEM]
QED

Finalise ae_copy_ghost_reachable

Theorem ae_copy_ghost_resolve:
  !n op.
    wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
    ae_copy_ghost_at fn i s G tv /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    (!v. op = Var v ==> def_available_at fn bb (SOME i) v) ==>
    op_prov G (assign_elim_resolve (assign_elim_copy fn) n op) = op_prov G op /\
    op_taint (entry_taint with t_var := tv) (assign_elim_resolve (assign_elim_copy fn) n op) =
      op_taint (entry_taint with t_var := tv) op
Proof
  Induct >> simp[assign_elim_resolve_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `op` >> simp[] >> rename1 `FLOOKUP _ v` >>
  Cases_on `FLOOKUP (assign_elim_copy fn) v` >> simp[] >>
  rename1 `FLOOKUP (assign_elim_copy fn) v = SOME src` >>
  `def_available_at fn bb (SOME i) v` by metis_tac[] >>
  `!w. src = Var w ==> def_available_at fn bb (SOME i) w` by
    metis_tac[assign_elim_copy_available] >>
  fs[ae_copy_ghost_at_def] >> metis_tac[]
QED
