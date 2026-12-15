Theory affineFoldingCorrectness
Ancestors
  affineFoldingProofs affineFoldingBoundary ssaBoundaryState ssaAvailablePred
  o1PassLift venomExecProofs list finite_map
  venomWf
  passSimulationProps
  affineFoldingDefs
  passSimulationDefs
  venomInst
  execEquivProps passSharedDefs passSharedProps stateEquivProps venomExecProps venomExecSemantics venomInstProps venomState
  passTransform

Libs
  BasicProvers

(* ===== Structural properties of af_rewrite_inst ===== *)

Theorem af_rewrite_inst_preserves_id[local]:
  !dfg vi inst result.
    af_rewrite_inst dfg vi inst = SOME result ==>
    result.inst_id = inst.inst_id
Proof
  rw[af_rewrite_inst_def] >>
  gvs[AllCaseEqs()]
QED

Theorem af_rewrite_inst_preserves_outputs[local]:
  !dfg vi inst result.
    af_rewrite_inst dfg vi inst = SOME result ==>
    result.inst_outputs = inst.inst_outputs
Proof
  rw[af_rewrite_inst_def] >>
  gvs[AllCaseEqs()]
QED

Theorem af_rewrite_inst_not_terminator[local]:
  !dfg vi inst result.
    af_rewrite_inst dfg vi inst = SOME result ==>
    ~is_terminator result.inst_opcode
Proof
  rw[af_rewrite_inst_def] >>
  gvs[AllCaseEqs(), is_terminator_def]
QED

(* ===== Per-instruction structural properties ===== *)

Theorem af_transform_inst_id[local]:
  !dfg vi inst.
    (af_transform_inst dfg vi inst).inst_id = inst.inst_id
Proof
  rw[af_transform_inst_def] >>
  EVERY_CASE_TAC >> rw[] >>
  imp_res_tac af_rewrite_inst_preserves_id >> rw[]
QED

Theorem af_transform_inst_outputs[local]:
  !dfg vi inst.
    (af_transform_inst dfg vi inst).inst_outputs = inst.inst_outputs
Proof
  rw[af_transform_inst_def] >>
  EVERY_CASE_TAC >> rw[] >>
  imp_res_tac af_rewrite_inst_preserves_outputs >> rw[]
QED

Theorem af_transform_inst_terminator[local]:
  !dfg vi inst.
    is_terminator inst.inst_opcode ==>
    af_transform_inst dfg vi inst = inst
Proof
  rw[af_transform_inst_def] >>
  Cases_on `inst.inst_outputs = []` >> simp[] >>
  Cases_on `inst.inst_opcode` >> fs[is_terminator_def] >>
  simp[af_rewrite_inst_def]
QED

Theorem af_transform_inst_not_terminator[local]:
  !dfg vi inst.
    ~is_terminator inst.inst_opcode ==>
    ~is_terminator (af_transform_inst dfg vi inst).inst_opcode
Proof
  rw[af_transform_inst_def] >>
  EVERY_CASE_TAC >> rw[] >>
  imp_res_tac af_rewrite_inst_not_terminator >> rw[]
QED

Theorem af_transform_inst_phi[local]:
  !dfg vi inst.
    inst.inst_opcode = PHI ==>
    (af_transform_inst dfg vi inst).inst_opcode = PHI
Proof
  rw[af_transform_inst_def]
QED

(* ===== Transform equals function_map_transform ===== *)

Theorem af_transform_eq_fmt[local]:
  !dfg vi fn.
    fn with fn_blocks :=
      MAP (af_transform_block dfg vi) fn.fn_blocks =
    function_map_transform
      (block_map_transform (af_transform_inst dfg vi)) fn
Proof
  rw[function_map_transform_def, block_map_transform_def,
     af_transform_block_def, ir_function_component_equality,
     listTheory.MAP_EQ_f]
QED

(* ===== Obligations ===== *)

Theorem af_preserves_ssa_form:
  !fn. wf_function fn /\ ssa_form fn ==> ssa_form (af_transform_function fn)
Proof
  rw[af_transform_function_def] >>
  ONCE_REWRITE_TAC[af_transform_eq_fmt] >>
  irule map_transform_preserves_ssa >>
  rw[af_transform_inst_id, af_transform_inst_outputs]
QED

Theorem af_preserves_wf_function:
  !fn. wf_function fn ==> wf_function (af_transform_function fn)
Proof
  rw[af_transform_function_def] >>
  ONCE_REWRITE_TAC[af_transform_eq_fmt] >>
  irule map_transform_preserves_wf >>
  rw[af_transform_inst_id, af_transform_inst_terminator,
     af_transform_inst_not_terminator,
     af_transform_inst_phi, af_transform_inst_not_phi]
QED

Theorem af_rewrite_step_at_boundary[local]:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  boundary_state fn
    (\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> vi_sound vi v s) s /\
  af_rewrite_inst (dfg_build_function fn) (af_compute_fn_var_info fn) inst = SOME result ==>
  step_inst fuel ctx result s = step_inst fuel ctx inst s
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb`
    by metis_tac[lookup_block_MEM, lookup_block_label] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   inst = EL s.vs_inst_idx bb.bb_instructions`
    by gvs[get_instruction_def, AllCaseEqs()] >>
  `MEM inst bb.bb_instructions` by metis_tac[EL_MEM] >>
  drule af_rewrite_inst_cases >> strip_tac >>
  `!v. MEM (Var v) result.inst_operands ==>
       def_available_at fn bb (SOME inst) v`
    by metis_tac[af_rewrite_operands_available] >>
  `boundary_pred fn bb s.vs_inst_idx
     (\v. IS_SOME (lookup_var v s) /\
        !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> vi_sound vi v s)`
    by fs[boundary_state_def, fn_boundary_def] >>
  `!v. MEM (Var v) result.inst_operands ==>
       IS_SOME (lookup_var v s) /\
       !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> vi_sound vi v s`
    by (rpt gen_tac >> disch_tac >>
        MATCH_MP_TAC (BETA_RULE (Q.INST [`fn` |-> `fn`, `bb` |-> `bb`,
                       `n` |-> `s.vs_inst_idx`, `v` |-> `v`,
                       `P` |-> `\v. IS_SOME (lookup_var v s) /\
                         !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==>
                              vi_sound vi v s`] af_available_fact)) >>
        ASM_REWRITE_TAC [] >> metis_tac[]) >>
  `!v. MEM (Var v) inst.inst_operands ==> IS_SOME (lookup_var v s)`
    by (rpt strip_tac >>
        `inst.inst_opcode <> PHI` by gvs[] >>
        `MEM (Var v) (EL s.vs_inst_idx bb.bb_instructions).inst_operands /\
         (EL s.vs_inst_idx bb.bb_instructions).inst_opcode <> PHI` by metis_tac[] >>
        drule_all boundary_pred_operand >> simp[]) >>
  drule af_rewrite_inst_no_labels >> strip_tac >>
  `?v1. eval_operand op1 s = SOME v1`
    by (irule eval_operand_non_label >> simp[eval_operand_def] >>
        fs[optionTheory.IS_SOME_EQ_NOT_NONE] >> metis_tac[MEM]) >>
  `?v2. eval_operand op2 s = SOME v2`
    by (irule eval_operand_non_label >> simp[eval_operand_def] >>
        fs[optionTheory.IS_SOME_EQ_NOT_NONE] >> metis_tac[MEM]) >>
  `?w. step_inst fuel ctx inst s = OK (update_var out_var w s)`
    by (gvs[step_inst_non_invoke, step_inst_base_ADD, step_inst_base_SUB, exec_pure2_def] >>
        metis_tac[]) >>
  `fn_local_fact fn (\v s.
       !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> vi_sound vi v s)`
    by metis_tac[af_local_fact] >>
  `fn_boundary fn (\v.
       !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> vi_sound vi v s) s`
    by (fs[boundary_state_def, fn_boundary_avail] >> metis_tac[]) >>
  `vi_sound (VarInfo (SOME vi_b) offset) out_var (update_var out_var w s)`
    by (fs[fn_local_fact_def] >> metis_tac[MEM]) >>
  `af_vi_value (VarInfo (SOME vi_b) offset) (update_var out_var w s) w`
    by (qpat_x_assum `vi_sound _ _ _` mp_tac >>
        simp[vi_sound_value, lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  `eval_operand vi_b (update_var out_var w s) = eval_operand vi_b s`
    by (Cases_on `vi_b` >> gvs[eval_operand_def, lookup_var_def, update_var_def,
                               FLOOKUP_UPDATE]) >>
  drule af_rewrite_inst_result_sound >>
  disch_then (qspecl_then [`s`, `out_var`, `vi_b`, `offset`] mp_tac) >>
  impl_tac >- (simp[eval_operand_def] >> rpt strip_tac >>
                Cases_on `lookup_var v s` >> gvs[] >> metis_tac[]) >>
  strip_tac >>
  gvs[af_vi_value_def, step_inst_non_invoke, step_inst_base_ADD, step_inst_base_ASSIGN,
      step_inst_base_SUB, exec_pure2_def, eval_operand_def,
      optionTheory.IS_SOME_EQ_NOT_NONE] >> metis_tac[]
QED

Theorem af_block_eq_from_boundary[local]:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  boundary_state fn
    (\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> vi_sound vi v s) s ==>
  run_block fuel ctx
    (af_transform_block (dfg_build_function fn) (af_compute_fn_var_info fn) bb) s =
  run_block fuel ctx bb s
Proof
  strip_tac >>
  simp[af_transform_block_def] >>
  ONCE_REWRITE_TAC[venomExecSemanticsTheory.run_block_def] >>
  simp[eval_phis_af_transform_inst, phi_prefix_length_af_transform_inst] >>
  Cases_on `eval_phis s bb.bb_instructions` >> simp[] >>
  qabbrev_tac `Q = \v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==>
                             vi_sound vi v s` >>
  rename1 `eval_phis s bb.bb_instructions = OK s_phi` >>
  `s_phi.vs_current_bb = s.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
  `fn_local_fact fn Q` by simp[Abbr`Q`, af_local_fact] >>
  irule exec_block_inst_transform_eq >>
  simp[affineFoldingProofsTheory.af_transform_inst_terminator] >>
  qexists_tac `\st. lookup_block st.vs_current_bb fn.fn_blocks = SOME bb /\
                     boundary_state fn Q st` >>
  simp[] >>
  conj_tac >- metis_tac[boundary_state_phis] >>
  conj_tac
  >- (rpt strip_tac >>
      rename1 `step_inst fuel ctx inst s0 = OK s1` >>
      `s1.vs_current_bb = s0.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
      simp[] >>
      `inst.inst_opcode <> PHI` by metis_tac[step_inst_ok_imp_not_phi] >>
      fs[get_instruction_def, AllCaseEqs()] >>
      metis_tac[boundary_state_step]) >>
  rpt strip_tac >>
  rw[af_transform_inst_def] >>
  Cases_on `af_rewrite_inst (dfg_build_function fn) (af_compute_fn_var_info fn) inst` >>
  gvs[Abbr`Q`] >>
  metis_tac[af_rewrite_step_at_boundary]
QED

Theorem af_transform_function_correct:
  !fuel ctx fn s.
    wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\ fn_entry_state fn s ==>
    run_blocks fuel ctx (af_transform_function fn) s =
    run_blocks fuel ctx fn s
Proof
  rpt strip_tac >>
  simp[af_transform_function_def, GSYM function_map_transform_def] >>
  irule run_blocks_map_inv_eq >>
  simp[af_transform_block_label] >>
  qexists_tac `boundary_state fn
    (\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> vi_sound vi v s)` >>
  simp[af_transform_block_label, boundary_state_entry] >>
  metis_tac[af_block_eq_from_boundary, boundary_state_block, af_local_fact]
QED
