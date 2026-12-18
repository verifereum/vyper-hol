Theory assignElimFunction
Ancestors
  assignElimExec assignElimStep assignElimDefs
  assignElimMap passSharedDefs passTransform passSimulationDefs passSimulationProps
  o1PassLift contextCodegenRel venomWf venomInst venomState venomExecSemantics
  venomExecProofs fnBlockBodySteps stateEquiv stateEquivProps execEquivProofs
  list rich_list finite_map

Triviality pin_nonphis:
  !xs. EVERY (\i. i.inst_opcode <> PHI) xs ==>
  EVERY (\i. i.inst_opcode <> PHI) (FLAT (MAP (assign_elim_inst pv m) xs))
Proof
  Induct >> simp[assign_elim_inst_def] >>
  rpt strip_tac >> simp[subst_operands_map_def] >> rw[]
QED

Triviality pin_phi_prefix:
  !xs s. EVERY (\i. i.inst_opcode <> PHI) (DROP (phi_prefix_length xs) xs) ==>
    phi_prefix_length (FLAT (MAP (assign_elim_inst pv m) xs)) = phi_prefix_length xs /\
    DROP (phi_prefix_length xs) (FLAT (MAP (assign_elim_inst pv m) xs)) =
      FLAT (MAP (assign_elim_inst pv m) (DROP (phi_prefix_length xs) xs)) /\
    eval_phis s (FLAT (MAP (assign_elim_inst pv m) xs)) = eval_phis s xs
Proof
  Induct >- simp[] >> rpt gen_tac >>
  Cases_on `h.inst_opcode = PHI`
  >- (`~is_forwardable_assign pv h` by simp[is_forwardable_assign_def] >>
      simp[phi_prefix_length_def, assign_elim_inst_def, eval_phis_def] >> metis_tac[]) >>
  strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI) (h::xs)` by gvs[phi_prefix_length_def] >>
  drule pin_nonphis >> disch_then (qspecl_then [`pv`,`m`] assume_tac) >>
  simp[no_phis_phi_prefix_length_zero, eval_phis_no_phis]
QED

Triviality pin_block_nonphis:
  bb_well_formed bb ==>
  EVERY (\i. i.inst_opcode <> PHI) (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions)
Proof
  strip_tac >> simp[EVERY_EL, EL_DROP] >> rpt gen_tac >> strip_tac >>
  irule phi_prefix_not_phi >> fs[bb_well_formed_def] >>
  first_assum ACCEPT_TAC
QED

Triviality assign_elim_entered_head:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  eval_phis s bb.bb_instructions = OK p /\
  DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions = h::xs ==>
  enters_block fn s (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) /\
  active_inst fn h (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
Proof
  strip_tac >> conj_tac >- (simp[enters_block_def] >> metis_tac[]) >>
  simp[active_inst_def] >> qexists_tac `bb` >>
  `p.vs_current_bb = s.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
  `phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions` by
    (qpat_x_assum `DROP _ _ = _` (mp_tac o Q.AP_TERM `LENGTH`) >> simp[]) >>
  simp[] >> rpt conj_tac
  >- metis_tac[lookup_block_MEM]
  >- metis_tac[lookup_block_label] >>
  metis_tac[HD_DROP, HD]
QED

Triviality assign_elim_pin_lookup:
  lookup_block l (assign_elim_function fn).fn_blocks =
  OPTION_MAP (\bb. bb with bb_instructions :=
    FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) bb.bb_instructions))
    (lookup_block l fn.fn_blocks)
Proof
  simp[assign_elim_function_def, function_map_transform_def] >>
  irule lookup_block_map >> simp[]
QED

Theorem assign_elim_run_blocks:
  !fuel C fn s0 s t.
    wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\ fn_inst_wf fn /\
    fn_entry_state fn s0 /\
    (!i p. enters_block fn s p /\ active_inst fn i p ==> frame_reach C fn s0 i p) /\
    state_equiv (FDOM (assign_elim_copy fn)) s t /\
    terminates (run_blocks fuel C fn s) ==>
    frame_result_rel (run_blocks fuel C fn s)
                     (run_blocks fuel C (assign_elim_function fn) t)
Proof
  Induct >- simp[run_blocks_def, terminates_def] >>
  rpt gen_tac >> strip_tac >>
  `s.vs_current_bb = t.vs_current_bb` by fs[state_equiv_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = lookup_block t.vs_current_bb fn.fn_blocks` by simp[] >>
  qpat_x_assum `terminates (run_blocks (SUC fuel) C fn s)` mp_tac >>
  once_rewrite_tac[run_blocks_unfold] >> simp[assign_elim_pin_lookup] >>
  Cases_on `lookup_block t.vs_current_bb fn.fn_blocks` >> simp[]
  >- simp[terminates_def] >> strip_tac >>
  rename1 `lookup_block t.vs_current_bb fn.fn_blocks = SOME bb` >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_MEM, lookup_block_label] >>
  `bb_well_formed bb` by fs[wf_function_def] >>
  drule pin_block_nonphis >> strip_tac >>
  qabbrev_tac `out = bb with bb_instructions := FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) bb.bb_instructions)` >>
  `!st. eval_phis st out.bb_instructions = eval_phis st bb.bb_instructions` by
    (simp[Abbr`out`] >> metis_tac[pin_phi_prefix]) >>
  `phi_prefix_length out.bb_instructions = phi_prefix_length bb.bb_instructions /\
   DROP (phi_prefix_length bb.bb_instructions) out.bb_instructions =
   FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions))` by
    (simp[Abbr`out`] >> metis_tac[pin_phi_prefix]) >>
  qspecl_then [`s`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
  gvs[run_block_def] >>
  gs[terminates_def] >>
  rename1 `eval_phis s bb.bb_instructions = OK p` >>
  `EVERY (\i. i.inst_opcode = PHI ==> !x. MEM (Var x) i.inst_operands ==> x NOTIN FDOM (assign_elim_copy fn)) bb.bb_instructions` by
    (simp[EVERY_MEM] >> metis_tac[assign_elim_phi_operand_kept]) >>
  drule_all eval_phis_state_equiv >> strip_tac >>
  rename1 `eval_phis t bb.bb_instructions = OK q` >>
  qabbrev_tac `u = p with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `v = q with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  `state_equiv (FDOM (assign_elim_copy fn)) u (v with vs_inst_idx := u.vs_inst_idx)` by
    simp[Abbr`u`, Abbr`v`, state_equiv_inst_idx] >>
  `bb.bb_label = u.vs_current_bb` by (simp[Abbr`u`] >> metis_tac[eval_phis_preserves_current_bb]) >>
  `!i rest. DROP u.vs_inst_idx bb.bb_instructions = i::rest ==> frame_reach C fn s0 i u` by
    (simp[Abbr`u`] >> rpt strip_tac >> metis_tac[assign_elim_entered_head]) >>
  mp_tac (Q.SPECL [`DROP u.vs_inst_idx bb.bb_instructions`,`fn`,`bb`,`out`,`u`,`v`,`C`,`fuel`,`s0`] assign_elim_exec_suffix) >>
  impl_tac >- (simp[Abbr`u`, Abbr`v`] >> metis_tac[]) >> strip_tac >>
  `run_block fuel C out t = exec_block fuel C out v` by simp[run_block_def, Abbr`v`] >>
  `run_block fuel C bb s = exec_block fuel C bb u` by simp[run_block_def, Abbr`u`] >>
  simp[] >>
  Cases_on `exec_block fuel C bb u` >> Cases_on `exec_block fuel C out v` >>
  gvs[lift_result_def, frame_result_rel_def, terminates_def, execution_equiv_def] >>
  rpt strip_tac >>
  rename1 `state_equiv _ post (post' with vs_inst_idx := post.vs_inst_idx)` >>
  `post.vs_inst_idx = 0 /\ post'.vs_inst_idx = 0 /\ ~post.vs_halted /\ ~post'.vs_halted` by metis_tac[exec_block_OK_inst_idx_0, exec_block_OK_not_halted] >>
  `state_equiv (FDOM (assign_elim_copy fn)) post post'` by
    fs[state_equiv_def, execution_equiv_def, lookup_var_def] >>
  gvs[] >> first_x_assum irule >> simp[] >>
  qexists_tac `s0` >> simp[] >> rpt strip_tac >> irule (cj 3 frame_reach_rules) >> metis_tac[]
QED
