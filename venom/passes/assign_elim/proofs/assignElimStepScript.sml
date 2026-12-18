Theory assignElimStep
Ancestors
  assignElimMap assignElimReach passSharedSubst passSharedDefs
  venomState venomExecSemantics analysisSimDefs instIdxIndep
  frameCfgBoundary contextCodegenRel o1PassLift venomWf venomExecProofs
  execEquivProofs stateEquiv stateEquivProps stateFrame runInstsExecBlockProps
  finite_map list

Theorem assign_elim_reached_subst_step:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\ fn_entry_state fn s0 /\
  frame_reach C fn s0 inst s /\ inst_wf inst /\ inst.inst_opcode <> PHI ==>
  step_inst fuel C (subst_operands_map (assign_elim_copies fn) inst) s =
  step_inst fuel C inst s /\
  (!w. MEM (Var w) (subst_operands_map (assign_elim_copies fn) inst).inst_operands ==>
       w NOTIN FDOM (assign_elim_copy fn))
Proof
  strip_tac >>
  `!op. MEM op inst.inst_operands ==>
    eval_operand (subst_op_map (assign_elim_copies fn) op) s = eval_operand op s /\
    (!w. subst_op_map (assign_elim_copies fn) op = Var w ==> w NOTIN FDOM (assign_elim_copy fn))` by
    metis_tac[assign_elim_frame_subst_operand] >>
  conj_tac
  >- (qabbrev_tac `m = DRESTRICT (assign_elim_copies fn) {v | MEM (Var v) inst.inst_operands}` >>
      `subst_operands_map (assign_elim_copies fn) inst = subst_operands_map m inst` by
        (`MAP (subst_op_map (assign_elim_copies fn)) inst.inst_operands =
          MAP (subst_op_map m) inst.inst_operands` suffices_by simp[subst_operands_map_def] >> irule MAP_CONG >>
         simp[] >> Cases >> simp[subst_op_map_def, Abbr`m`, FLOOKUP_DRESTRICT]) >>
      pop_assum SUBST1_TAC >> irule subst_operands_map_correct_wf >>
      simp[Abbr`m`, FLOOKUP_DRESTRICT, AllCaseEqs()] >>
      rpt strip_tac >> first_x_assum (qspec_then `Var v` mp_tac) >>
      simp[subst_op_map_def]) >>
  simp[subst_operands_map_def, MEM_MAP] >> metis_tac[]
QED

Theorem assign_elim_forwardable_step:
  MEM inst (fn_insts fn) /\ is_forwardable_assign (phi_used_vars fn) inst ==>
  (?e. step_inst fuel C inst s = Error e) \/
  ?u. step_inst fuel C inst s = OK u /\ state_equiv (FDOM (assign_elim_copy fn)) s u
Proof
  strip_tac >> drule assign_elim_forwardable_shape >> strip_tac >>
  `v IN FDOM (assign_elim_copy fn)` by (simp[assign_elim_copy_domain] >> metis_tac[]) >>
  simp[step_inst_non_invoke, step_inst_base_def] >>
  Cases_on `eval_operand op s` >> simp[] >>
  simp[state_equiv_def, execution_equiv_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE] >> rw[] >> gvs[]
QED

Triviality phi_operand_used:
  !ops v. phi_well_formed ops /\ MEM (Var v) ops ==> MEM v (phi_value_vars ops)
Proof
  ho_match_mp_tac phi_value_vars_ind >> rw[phi_well_formed_def, phi_value_vars_def] >>
  gvs[] >> metis_tac[]
QED

Theorem assign_elim_phi_operand_kept:
  fn_inst_wf fn /\ MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  inst.inst_opcode = PHI /\ MEM (Var w) inst.inst_operands ==>
  w NOTIN FDOM (assign_elim_copy fn)
Proof
  strip_tac >> strip_tac >> drule assign_elim_copy_not_phi_used >>
  `phi_well_formed inst.inst_operands` by
    (gvs[fn_inst_wf_def, EVERY_MEM] >> res_tac >> gvs[inst_wf_def]) >>
  drule_all phi_operand_used >> strip_tac >>
  simp[phi_used_vars_def, MEM_FLAT, MEM_MAP] >>
  qexists_tac `FLAT (MAP (\i. if i.inst_opcode = PHI then phi_value_vars i.inst_operands else []) bb.bb_instructions)` >>
  conj_tac >- metis_tac[] >> simp[MEM_FLAT, MEM_MAP] >>
  qexists_tac `phi_value_vars inst.inst_operands` >> simp[] >> metis_tac[]
QED

Theorem assign_elim_step_idx_equiv:
  state_equiv vars s (t with vs_inst_idx := s.vs_inst_idx) /\
  (!v. MEM (Var v) inst.inst_operands ==> v NOTIN vars) ==>
  result_equiv vars (result_idx_zero (step_inst fuel C inst s))
                    (result_idx_zero (step_inst fuel C inst t))
Proof
  strip_tac >>
  `result_equiv vars (step_inst fuel C inst s)
     (step_inst fuel C inst (t with vs_inst_idx := s.vs_inst_idx))` by
    metis_tac[step_inst_result_equiv_full] >>
  `result_idx_zero (step_inst fuel C inst (t with vs_inst_idx := s.vs_inst_idx)) =
   result_idx_zero (step_inst fuel C inst t)` by simp[step_inst_idx_zero] >>
  pop_assum (SUBST1_TAC o SYM) >>
  Cases_on `step_inst fuel C inst s` >>
  Cases_on `step_inst fuel C inst (t with vs_inst_idx := s.vs_inst_idx)` >>
  gvs[result_equiv_def, result_idx_zero_def, exec_result_map_def,
      state_equiv_def, execution_equiv_def, lookup_var_def]
QED

Theorem assign_elim_result_idx_equiv:
  result_equiv vars (result_idx_zero r) (result_idx_zero r') <=>
  lift_result (\s t. state_equiv vars s (t with vs_inst_idx := s.vs_inst_idx))
    (execution_equiv vars) (execution_equiv vars) r r'
Proof
  Cases_on `r` >> Cases_on `r'` >>
  simp[result_equiv_def, lift_result_def, result_idx_zero_def, exec_result_map_def,
       state_equiv_def, execution_equiv_def, lookup_var_def]
QED
