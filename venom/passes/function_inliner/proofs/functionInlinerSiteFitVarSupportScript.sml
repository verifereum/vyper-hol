Theory functionInlinerSiteFitVarSupport
Ancestors
  functionInlinerSiteStep[qualified,ignore_grammar] contextActiveInstProps
  contextRawReachable contextCodegenRel contextCodegenRelProps
  allocaFrontierBound cfgTransformProofs cfgTransform basePtrProofs
  venomExecProps venomExecProofs venomExecSemantics venomState venomInst
  venomFnInstsProofs finite_map pred_set list string
  functionInlinerSiteRun functionInlinerSiteInv functionInlinerWf
  functionInlinerDefs o1LowerDloadOccurrence frameRawProjection
  functionInlinerSiteFitFreshVars functionInlinerDecodeHeadroom
  lowerDloadDescriptorObservation ptrDiscipline pointerConfinedDefs memLocDefs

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

Theorem inl_fit_enter_var_support:
  FDOM s.vs_vars SUBSET set (fn_all_vars fn) /\ enters_block fn s sp ==>
  FDOM sp.vs_vars SUBSET set (fn_all_vars fn)
Proof
  simp[enters_block_def, SUBSET_DEF, PULL_EXISTS] >> rpt strip_tac >> gvs[] >>
  drule eval_phis_lookup_cases >> disch_then (qspec_then `x` strip_assume_tac)
  >- (Cases_on `x IN FDOM s.vs_vars` >> fs[lookup_var_def, FLOOKUP_DEF]) >>
  metis_tac[venomExecProofsTheory.lookup_block_MEM, inst_output_in_fn_all_vars, MEM]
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

Theorem inl_fit_caller_namespace:
  inl_site_layout C C' id ist ist' site /\ inliner_site_fresh C ist ==>
  ~MEM (STRCAT site.site_prefix v) (fn_all_vars site.site_caller)
Proof
  strip_tac >>
  `MEM site.site_caller (reachable_ctx C).ctx_functions /\
   site.site_prefix = inline_prefix ist.is_inline_count` by
    fs[inl_site_layout_def, LET_THM] >>
  strip_tac >> metis_tac[inl_fit_reachable_var_fresh]
QED

Theorem inl_fit_distinct_local_names:
  inl_site_layout C C' id ist ist' site /\ inliner_site_fresh C ist /\
  vs.vs_vars = FEMPTY /\ EVERY wf_function C.ctx_functions /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn ==>
  INJ f.if_var UNIV UNIV /\
  (!g u v. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v)
Proof
  strip_tac >> qhdtm_x_assum `inl_site_boundary`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  Cases_on `fs` >- fs[inl_site_frame_position_def, INJ_I] >>
  fs[inl_site_frame_position_def, INJ_DEF] >>
  `frame_reachable vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  drule_all frame_reachable_saved_raw >> strip_tac >>
  gvs[inl_saved_frame_def] >>
  drule_all inl_fit_raw_var_support >> simp[SUBSET_DEF] >>
  metis_tac[inl_fit_caller_namespace]
QED

Theorem inl_fit_boundary_effect_outputs:
  inl_site_layout C C' id ist ist' site /\ inliner_site_fresh C ist /\
  vs.vs_vars = FEMPTY /\ EVERY wf_function C.ctx_functions /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  j.inst_outputs = MAP f.if_var i.inst_outputs ==>
  inl_effect_outputs f fs i j
Proof
  strip_tac >> drule_all inl_fit_distinct_local_names >>
  simp[functionInlinerSiteStepTheory.inl_effect_outputs_def]
QED

Theorem inl_first_cut_projected_operands:
  inl_frame_projection discarded f s G H tv /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) ==>
  !op. MEM op i.inst_operands ==>
    eval_operand op f.if_state = eval_operand op s /\
    op_prov f.if_prov op = op_prov G op /\
    op_prov f.if_occ op = op_prov H op /\
    op_taint (entry_taint with t_var := f.if_tvar) op =
      op_taint (entry_taint with t_var := tv) op
Proof
  strip_tac >> Cases >> fs[inl_frame_projection_def, eval_operand_def,
    op_prov_def, op_taint_def, FLOOKUP_DRESTRICT] >>
  rpt strip_tac >> rename1 `MEM (Var v) i.inst_operands` >>
  `v NOTIN discarded` by metis_tac[] >>
  simp[inl_decode_mask_tvar_unmasked]
QED

Theorem inl_boundary_projected_access:
  inl_frame_projection discarded f s G H tn.t_var /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  access_ok lo G fn i s /\ taint_ok (source_fn:ir_function) tn i s ==>
  access_ok lo f.if_prov fn i f.if_state /\
  taint_ok source_fn (tn with t_var := f.if_tvar) i f.if_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`tv` |-> `tn.t_var`] (SPEC_ALL inl_first_cut_projected_operands)) >>
  impl_tac >- simp[] >> strip_tac >>
  `!v. MEM (Var v) i.inst_operands ==> FLOOKUP f.if_prov v = FLOOKUP G v` by
    (gen_tac >> disch_tac >> first_x_assum drule >> simp[op_prov_def]) >>
  `!op. MEM op i.inst_operands ==> op_taint (tn with t_var := f.if_tvar) op = op_taint tn op` by
    (rpt strip_tac >> first_x_assum drule >> Cases_on `op` >> simp[op_taint_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  simp[] >> conj_tac
  >- (qpat_x_assum `access_ok _ _ _ _ _` mp_tac >>
      simp[access_ok_def] >> strip_tac >> conj_tac
      >- (strip_tac >> first_x_assum drule >> simp[] >> strip_tac >>
          conj_tac
          >- (rpt strip_tac >>
              qpat_assum `!off len. MEM (off,len) (source_memory_write_ranges i s) /\ _ ==> _`
                (qspecl_then [`off`,`len`] mp_tac) >>
              impl_tac >- (simp[] >> metis_tac[ld_descriptor_offset_operand]) >>
              strip_tac >> metis_tac[ld_descriptor_offset_operand]) >>
          rpt strip_tac >>
          qpat_assum `!off len. MEM (off,len) (source_memory_read_ranges i s) /\ _ ==> _`
            (qspecl_then [`off`,`len`] mp_tac) >>
          impl_tac >- (simp[] >> metis_tac[ld_descriptor_offset_operand]) >>
          strip_tac >> metis_tac[ld_descriptor_offset_operand]) >>
      rpt strip_tac >>
      qpat_x_assum `!u w. _ ==> ?b sz x y. _` (qspecl_then [`u`,`w`] mp_tac) >>
      `u NOTIN discarded /\ w NOTIN discarded` by metis_tac[MEM] >>
      gvs[inl_frame_projection_def, FDOM_DRESTRICT, FLOOKUP_DRESTRICT]) >>
  qpat_x_assum `taint_ok _ _ _ _` mp_tac >>
  simp[taint_ok_def] >> strip_tac >> conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!op. MEM op i.inst_operands /\ op_taint tn op <> {} ==> _`
        (qspec_then `op` mp_tac) >>
      impl_tac >- metis_tac[] >> strip_tac >> gvs[MEM] >> metis_tac[]) >>
  rpt strip_tac >> metis_tac[]
QED
