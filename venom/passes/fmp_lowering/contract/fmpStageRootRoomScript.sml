Theory fmpStageRootRoom
Ancestors
  fmpStepPredicateTransport fmpStepRewriteOrigin fmpStepBridge
  fmpEntryRootPhase fmpLowerDefs fmpLowerProps o1PassContract o1ComposeSupport
  venomPassDispatcher venomInstProps venomWf venomLayout venomState venomInst callLayoutDefs
  fmpWfDefs venomPassSchedule fmpRestoreErase fmpRestoreEraseShape finite_map words list

Triviality pre_fmp_no_initial:
  pre_fmp_syntax_ok fn /\
  MEM i (fn_insts fn) ==> i.inst_opcode <> INITIAL_FMP
Proof
  simp[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, EVERY_MEM] >>
  strip_tac >> first_x_assum drule >>
  Cases_on `i.inst_opcode` >> simp[fmpRestoreCheckTheory.pre_fmp_opcode_def]
QED

(* Proof before the SETFMP redraft - scratch break count, job 1997960 proof
Proof
  strip_tac >>
  drule fmp_lower_function_every >>
  disch_then (qspec_then
    `\i. !bound. i.inst_opcode = INITIAL_FMP /\ i.inst_operands = [Lit bound] ==>
       initial_fmp_value spill (w2n bound) <= w2n fmp` mp_tac) >>
  simp[] >> disch_then irule >> rpt conj_tac
  >~ [`fmp_make_entry_roots`]
  >- (rpt strip_tac >>
      drule_all fmp_make_entry_roots_bound >>
      disch_then (qspec_then `eom` mp_tac) >>
      simp[EVERY_MEM] >> strip_tac >> gvs[] >>
      `bound' <= eom` by
        (first_x_assum irule >> rpt strip_tac >>
         qpat_assum `!lbl b. FLOOKUP _ lbl = SOME b ==> b <= eom` drule >> simp[]) >>
      drule_all fmp_entry_seed_bounds >> simp[w2n_n2w])
  >~ [`fmp_lower_inst`]
  >- (rpt strip_tac >>
      `i.inst_opcode <> INITIAL_FMP` by fs[pre_fmp_ops_def, pre_fmp_opcode_def, EVERY_MEM] >>
      gvs[fmp_lower_inst_def, AllCaseEqs(), mk_inst_def, EVERY_MEM, MEM_APPEND])
  >~ [`fmp_emit_restores`]
  >- (simp[EVERY_MEM] >> rpt strip_tac >>
      drule_all fmp_emit_restores_assign_origin >> strip_tac >> gvs[mk_inst_def])
  >~ [`fmp_make_root_layout`]
  >- (simp[fmp_make_root_layout_def, AllCaseEqs()] >> rpt strip_tac >>
      gvs[OPTION_TO_LIST_def, set_param_index_def, mk_inst_def] >>
      (imp_res_tac split_fmp_entry_retpc_opcode >> fs[])
      >~ [`OPTION_TO_LIST pc`] >>
      Cases_on `pc` >> gvs[OPTION_TO_LIST_def] >>
      imp_res_tac split_fmp_entry_retpc_opcode >> fs[]) >>
  fs[pre_fmp_ops_def, pre_fmp_opcode_def, EVERY_MEM] >> metis_tac[]
QED
*)
(* TEMPORARILY CHEATED - scratch break count, c2 replay 2008203 branch close
Proof
  strip_tac >>
  drule fmp_lower_function_every >>
  disch_then (qspec_then
    `\i. !bound. i.inst_opcode = INITIAL_FMP /\ i.inst_operands = [Lit bound] ==>
       initial_fmp_value spill (w2n bound) <= w2n fmp` mp_tac) >>
  simp[] >> disch_then irule >> rpt conj_tac
  >~ [`fmp_make_entry_roots`]
  >- (rpt strip_tac >>
      drule_all fmp_make_entry_roots_bound >>
      disch_then (qspec_then `eom` mp_tac) >>
      simp[EVERY_MEM] >> strip_tac >> gvs[] >>
      `bound' <= eom` by
        (first_x_assum irule >> rpt strip_tac >>
         qpat_assum `!lbl b. FLOOKUP _ lbl = SOME b ==> b <= eom` drule >> simp[]) >>
      drule_all fmp_entry_seed_bounds >> simp[w2n_n2w])
  >~ [`fmp_lower_inst`]
  >- (rpt strip_tac >>
      drule_all pre_fmp_no_initial >> strip_tac >>
      gvs[fmp_lower_inst_def, AllCaseEqs(), mk_inst_def, EVERY_MEM, MEM_APPEND])
  >~ [`fmp_emit_restores`]
  >- (simp[EVERY_MEM] >> rpt strip_tac >>
      drule_all fmp_emit_restores_assign_origin >> strip_tac >> gvs[mk_inst_def])
  >~ [`fmp_make_root_layout`]
  >- (simp[fmp_make_root_layout_def, AllCaseEqs()] >> rpt strip_tac >>
      gvs[OPTION_TO_LIST_def, set_param_index_def, mk_inst_def] >>
      (imp_res_tac split_fmp_entry_retpc_opcode >> fs[])
      >~ [`OPTION_TO_LIST pc`] >>
      Cases_on `pc` >> gvs[OPTION_TO_LIST_def] >>
      imp_res_tac split_fmp_entry_retpc_opcode >> fs[]) >>
  simp[EVERY_MEM] >> rpt strip_tac >> drule_all pre_fmp_no_initial >> simp[]
QED
*)
Theorem fmp_lower_function_root_room[local]:
  fmp_lower_function ctx s fn = SOME (fn',s') /\
  pre_fmp_syntax_ok fn /\
  (fn_is_context_entry ctx fn ==>
   !lbl bound. FLOOKUP fn.fn_bb_eom lbl = SOME bound ==> bound <= eom) /\
  initial_fmp_value spill eom <= w2n (fmp : bytes32) ==>
  EVERY (\i. !bound. i.inst_opcode = INITIAL_FMP /\ i.inst_operands = [Lit bound] ==>
    initial_fmp_value spill (w2n bound) <= w2n fmp) (fn_insts fn')
Proof
  cheat
QED

(* TEMPORARILY CHEATED - scratch break count, c2 replay 2009364 drule_all fmp_lower_function_root_room
Proof
  strip_tac >>
  `max_live_eom C' = max_live_eom C` by
    (irule ctx_pass_stage_max_live_eom >> goal_assum (drule_at Any) >>
     simp[fn_pass_static_layout_effect_def, fn_pass_tag_def]) >>
  `initial_fmp_value (w2n vs'.vs_initial_fmp) eom <= w2n fmp` by
    fs[fmp_variant_room_def] >>
  rpt strip_tac >>
  qpat_x_assum `MEM g C'.ctx_functions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `j < LENGTH C'.ctx_functions` >>
  `j < LENGTH C.ctx_functions` by fs[ctx_pass_stage_def, LIST_REL_EL_EQN] >>
  qabbrev_tac `src = EL j C.ctx_functions` >>
  `MEM src C.ctx_functions` by simp[Abbr `src`, EL_MEM] >>
  `?observed s out.
     fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed s src out /\
     out.fpo_function = g /\ observed.cu_context.ctx_entry = C.ctx_entry` by
    (qpat_x_assum `ctx_pass_stage _ _ _ _ _` mp_tac >>
     simp[ctx_pass_stage_def, LIST_REL_EL_EQN] >>
     strip_tac >>
     qpat_assum `!n. n < LENGTH C.ctx_functions ==> _` (qspec_then `j` mp_tac) >>
     simp[Abbr `src`] >> metis_tac[]) >>
  `pre_fmp_syntax_ok src` by fs[fmp_free_ctx_def, EVERY_MEM] >>
  `fn_is_context_entry observed.cu_context src ==>
    !lbl bound. FLOOKUP src.fn_bb_eom lbl = SOME bound ==> bound <= eom` by
    (simp[fn_is_context_entry_def] >> strip_tac >>
     `lookup_function src.fn_name C.ctx_functions = SOME src` by
       (irule lookup_function_self >>
        gvs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
     metis_tac[]) >>
  drule fmp_fn_pass_step_result >> strip_tac >>
  `pre_fmp_syntax_ok (strip_dalloca_restores src)` by
    metis_tac[fmp_strip_pre_fmp_syntax] >>
  `(fn_is_context_entry (strip_ctx_dalloca_restores observed.cu_context)
      (strip_dalloca_restores src) ==>
    !lbl bound. FLOOKUP (strip_dalloca_restores src).fn_bb_eom lbl = SOME bound ==>
       bound <= eom)` by
    (fs[strip_ctx_dalloca_restores_def, strip_dalloca_restores_def,
        fn_is_context_entry_def] >> metis_tac[]) >>
  drule_all fmp_lower_function_root_room >> simp[EVERY_MEM] >>
  metis_tac[]
QED
*)
Theorem fmp_stage_installed_root_room_by_end:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\ fmp_free_ctx C /\ max_live_eom C = SOME eom /\
  (!entry src. C.ctx_entry = SOME entry /\
     lookup_function entry C.ctx_functions = SOME src ==>
     !lbl bound. FLOOKUP src.fn_bb_eom lbl = SOME bound ==> bound <= eom) /\
  fmp_variant_room (SOME fmp) C' vs' ==>
  !g i bound.
    MEM g C'.ctx_functions /\ MEM i (fn_insts g) /\
    i.inst_opcode = INITIAL_FMP /\ i.inst_operands = [Lit bound] ==>
    initial_fmp_value (w2n vs'.vs_initial_fmp) (w2n bound) <= w2n fmp
Proof
  cheat
QED

Theorem fmp_stage_installed_root_room:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\ o1_static_inv D C vs /\ fmp_variant_room (SOME fmp) C' vs' ==>
  !g i bound.
    MEM g C'.ctx_functions /\ MEM i (fn_insts g) /\
    i.inst_opcode = INITIAL_FMP /\ i.inst_operands = [Lit bound] ==>
    initial_fmp_value (w2n vs'.vs_initial_fmp) (w2n bound) <= w2n fmp
Proof
  disch_then (strip_assume_tac o REWRITE_RULE [o1_static_inv_def]) >>
  mp_tac (Q.INST [`eom` |-> `eom`] fmp_stage_installed_root_room_by_end) >>
  impl_tac >- metis_tac[] >> simp[]
QED
