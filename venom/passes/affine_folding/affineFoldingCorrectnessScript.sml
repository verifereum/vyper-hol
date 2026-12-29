Theory affineFoldingCorrectness
Ancestors
  affineFoldingProofs affineFoldingWfSsa affineFoldingBoundary ssaBoundaryState ssaAvailablePred
  o1PassLift venomExecProofs list finite_map
  venomWf
  passSimulationProps
  affineFoldingDefs
  passSimulationDefs
  venomInst
  execEquivProps passSharedDefs passSharedProps stateEquivProps venomExecProps venomExecSemantics venomInstProps venomState
  passTransform
  indexedLists

Libs
  BasicProvers

Theorem af_rewrite_step_at_boundary:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  boundary_state fn
    (\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> vi_sound vi v s) s /\
  af_rewrite_inst dfg (af_compute_fn_var_info fn) inst = SOME result /\
  (!v. MEM (Var v) result.inst_operands ==> def_available_at fn bb (SOME inst) v) ==>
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

Theorem af_block_eq_from_boundary:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  boundary_state fn
    (\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> vi_sound vi v s) s ==>
  ?bb'. lookup_block s.vs_current_bb (af_transform_function fn).fn_blocks = SOME bb' /\
        run_block fuel ctx bb' s = run_block fuel ctx bb s
Proof
  rpt strip_tac >>
  qspec_then `fn` strip_assume_tac af_transform_position >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb`
    by metis_tac[lookup_block_MEM, lookup_block_label] >>
  `?b. b < LENGTH fn.fn_blocks /\ EL b fn.fn_blocks = bb` by metis_tac[MEM_EL] >>
  qabbrev_tac `out = af_transform_function fn` >>
  qabbrev_tac `bb' = EL b out.fn_blocks` >>
  `LENGTH out.fn_blocks = LENGTH fn.fn_blocks` by
    (qpat_assum `MAP _ out.fn_blocks = _` (mp_tac o Q.AP_TERM `\xs. LENGTH xs`) >> simp[]) >>
  `b < LENGTH out.fn_blocks` by simp[] >>
  `bb'.bb_label = bb.bb_label /\ LENGTH bb'.bb_instructions = LENGTH bb.bb_instructions` by
    (qpat_x_assum `MAP _ out.fn_blocks = _` (mp_tac o Q.AP_TERM `EL b`) >>
     simp[Abbr `bb'`, EL_MAP]) >>
  qexists_tac `bb'` >> conj_tac
  >- (irule venomExecProofsTheory.MEM_lookup_block >>
      fs[Abbr `bb'`, Abbr `out`, EL_MEM, af_transform_function_labels, wf_function_def,
         fn_labels_def]) >>
  `ALL_DISTINCT bb.bb_instructions` by
    metis_tac[venomFnInstsProofsTheory.fn_inst_ids_block_distinct, wf_function_def, ALL_DISTINCT_MAP] >>
  qabbrev_tac `tr = \i. EL (THE (INDEX_OF i bb.bb_instructions)) bb'.bb_instructions` >>
  `!k. k < LENGTH bb.bb_instructions ==> tr (EL k bb.bb_instructions) = EL k bb'.bb_instructions`
    by simp[Abbr `tr`, ALL_DISTINCT_INDEX_OF_EL] >>
  `!k. k < LENGTH bb.bb_instructions ==>
        ?dfg. tr (EL k bb.bb_instructions) =
          af_transform_inst dfg (af_compute_fn_var_info fn) (EL k bb.bb_instructions)` by
    (rpt strip_tac >> qpat_x_assum `!b i. b < LENGTH fn.fn_blocks /\ _ ==> _`
       (qspecl_then [`b`, `k`] mp_tac) >> simp[Abbr `bb'`] >> metis_tac[]) >>
  `!i. MEM i bb.bb_instructions ==>
        ?dfg. tr i = af_transform_inst dfg (af_compute_fn_var_info fn) i` by metis_tac[MEM_EL] >>
  `bb' = bb with bb_instructions := MAP tr bb.bb_instructions` by
    (simp[basic_block_component_equality] >> irule LIST_EQ >> simp[EL_MAP]) >>
  `!xs st. EVERY (\i. (tr i).inst_opcode = PHI <=> i.inst_opcode = PHI) xs /\
            EVERY (\i. i.inst_opcode = PHI ==> tr i = i) xs ==>
            eval_phis st (MAP tr xs) = eval_phis st xs /\
            phi_prefix_length (MAP tr xs) = phi_prefix_length xs` by
    (Induct >> simp[eval_phis_def, phi_prefix_length_def] >> rpt strip_tac >>
     Cases_on `h.inst_opcode = PHI` >> gvs[eval_phis_def, phi_prefix_length_def]) >>
  first_x_assum (qspecl_then [`bb.bb_instructions`, `s`] mp_tac) >>
  impl_tac >- (simp[EVERY_MEM] >> metis_tac[af_transform_inst_not_phi,
    SIMP_RULE (srw_ss()) [] (GEN_ALL af_transform_inst_def)]) >>
  strip_tac >> simp[Once run_block_def, SimpLHS] >> simp[Once run_block_def, SimpRHS] >>
  Cases_on `eval_phis s bb.bb_instructions` >> simp[] >>
  rename1 `eval_phis s bb.bb_instructions = OK st` >>
  qabbrev_tac `Q = \v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==>
                             vi_sound vi v s` >>
  `st.vs_current_bb = s.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
  `fn_local_fact fn Q` by simp[Abbr `Q`, af_local_fact] >>
  irule exec_block_inst_transform_eq >> conj_tac
  >- (qexists_tac `\u. lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\ boundary_state fn Q u` >>
      simp[] >> conj_tac >- metis_tac[boundary_state_phis] >>
      conj_tac
      >- (rpt strip_tac >> imp_res_tac step_preserves_control_flow >> simp[] >>
          gvs[get_instruction_def, AllCaseEqs()] >>
          metis_tac[boundary_state_step, step_inst_ok_imp_not_phi]) >>
      rpt strip_tac >> rename1 `get_instruction bb u.vs_inst_idx = SOME inst` >>
      `u.vs_inst_idx < LENGTH bb.bb_instructions /\ EL u.vs_inst_idx bb.bb_instructions = inst` by
        gvs[get_instruction_def, AllCaseEqs()] >>
      `?dfg. tr inst = af_transform_inst dfg (af_compute_fn_var_info fn) inst` by metis_tac[] >>
      Cases_on `tr inst = inst` >- simp[] >>
      `?x. af_rewrite_inst dfg (af_compute_fn_var_info fn) inst = SOME x /\
           tr inst = x /\ inst.inst_opcode <> PHI` by
        (Cases_on `af_rewrite_inst dfg (af_compute_fn_var_info fn) inst` >>
         gvs[af_transform_inst_def, AllCaseEqs()]) >>
      `!v. MEM (Var v) x.inst_operands ==> def_available_at fn bb (SOME inst) v` by
        (rpt strip_tac >> qspecl_then [`fn`, `b`, `u.vs_inst_idx`, `v`] mp_tac af_transform_operands_available >>
         `EL u.vs_inst_idx bb'.bb_instructions = x` by metis_tac[] >>
         gvs[Abbr `bb'`, Abbr `out`]) >>
      `boundary_state fn
        (\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> vi_sound vi v s) u`
        by fs[Abbr `Q`] >>
      metis_tac[af_rewrite_step_at_boundary]) >>
  metis_tac[affineFoldingProofsTheory.af_transform_inst_terminator]
QED

Theorem af_transform_function_correct:
  !fuel ctx fn s.
    wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\ fn_entry_state fn s ==>
    run_blocks fuel ctx (af_transform_function fn) s =
    run_blocks fuel ctx fn s
Proof
  rpt strip_tac >>
  qabbrev_tac `Q = \v u. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==>
                              vi_sound vi v u` >>
  `fn_local_fact fn Q` by simp[Abbr `Q`, af_local_fact] >>
  `!l. IS_SOME (lookup_block l (af_transform_function fn).fn_blocks) <=>
       IS_SOME (lookup_block l fn.fn_blocks)` by
    (irule lookup_block_labels_agree >> simp[af_transform_function_labels]) >>
  `!k u. boundary_state fn Q u ==>
         run_blocks k ctx (af_transform_function fn) u = run_blocks k ctx fn u`
    suffices_by metis_tac[boundary_state_entry] >>
  Induct >- simp[run_blocks_def] >>
  rpt strip_tac >>
  simp[Once run_blocks_unfold, SimpLHS] >> simp[Once run_blocks_unfold, SimpRHS] >>
  Cases_on `lookup_block u.vs_current_bb fn.fn_blocks`
  >- (first_x_assum (qspec_then `u.vs_current_bb` mp_tac) >>
      Cases_on `lookup_block u.vs_current_bb (af_transform_function fn).fn_blocks` >> simp[]) >>
  rename1 `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` >>
  mp_tac (Q.INST [`fuel` |-> `k`, `s` |-> `u`] af_block_eq_from_boundary) >>
  impl_tac >- fs[Abbr `Q`] >>
  strip_tac >> simp[] >>
  Cases_on `run_block k ctx bb u` >> simp[] >>
  rename1 `run_block k ctx bb u = OK u1` >>
  `boundary_state fn Q u1` by metis_tac[boundary_state_block] >> simp[]
QED
