Theory functionInlinerSiteFitVarSupport
Ancestors
  contextRawReachable contextCodegenRel contextCodegenRelProps
  allocaFrontierBound cfgTransformProofs cfgTransform basePtrProofs
  venomExecProps venomExecProofs venomExecSemantics venomState venomInst
  venomFnInstsProofs finite_map pred_set list string
  functionInlinerSiteRun functionInlinerSiteInv functionInlinerWf
  functionInlinerDefs o1LowerDloadOccurrence frameRawProjection

Triviality inl_fit_enter_var_support:
  FDOM s.vs_vars SUBSET set (fn_all_vars fn) /\ enters_block fn s sp ==>
  FDOM sp.vs_vars SUBSET set (fn_all_vars fn)
Proof
  simp[enters_block_def, SUBSET_DEF, PULL_EXISTS] >> rpt strip_tac >> gvs[] >>
  drule eval_phis_lookup_cases >> disch_then (qspec_then `x` strip_assume_tac)
  >- (Cases_on `x IN FDOM s.vs_vars` >> fs[lookup_var_def, FLOOKUP_DEF]) >>
  metis_tac[venomExecProofsTheory.lookup_block_MEM, inst_output_in_fn_all_vars, MEM]
QED

Triviality inl_fit_active_output_in_vars:
  active_inst fn i s /\ MEM v i.inst_outputs ==> MEM v (fn_all_vars fn)
Proof
  strip_tac >> drule active_inst_mem_fn_insts >>
  simp[fn_insts_def] >> metis_tac[inst_output_in_fn_all_vars, mem_fn_insts_blocks_rev]
QED

Triviality inl_fit_step_var_support:
  FDOM s.vs_vars SUBSET set (fn_all_vars fn) /\ active_inst fn i s /\
  step_inst fuel C i s = OK sp ==> FDOM sp.vs_vars SUBSET set (fn_all_vars fn)
Proof
  simp[SUBSET_DEF] >> strip_tac >> rpt strip_tac >>
  Cases_on `MEM x i.inst_outputs` >- metis_tac[inl_fit_active_output_in_vars] >>
  drule_all step_inst_preserves_lookup >>
  fs[lookup_var_def, FLOOKUP_DEF] >> metis_tac[]
QED

Theorem inl_fit_raw_var_support:
  !vs C fn i s. raw_reachable vs C fn i s ==>
    vs.vs_vars = FEMPTY ==> FDOM s.vs_vars SUBSET set (fn_all_vars fn)
Proof
  ho_match_mp_tac raw_reachable_ind >> rpt conj_tac >> rpt strip_tac
  >- (irule inl_fit_enter_var_support >>
      qexists_tac `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
      simp[])
  >- (simp[] >> metis_tac[inl_fit_step_var_support])
  >- metis_tac[inl_fit_enter_var_support,inl_fit_step_var_support]
  >> drule setup_callee_props >> strip_tac >>
  irule inl_fit_enter_var_support >> qexists_tac `cs` >> simp[]
QED

