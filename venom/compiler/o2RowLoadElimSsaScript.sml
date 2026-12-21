Theory o2RowLoadElimSsa
Ancestors
  o2WalkStepWrappers o2WalkCertIntro o2FnRowCheck o1PassContract o2PassContract o2UnitShapeDefs
  venomPassSchedule venomPassDispatcher venomFnScheduleRunnerProps
  loadElimRoundComposition loadElimDefs loadElimKeyShapeInvariant loadElimReachableSSA
  loadElimRoundNames loadElimStaticPointClosure loadElimRoundStructure
  cfgReachability cfgWf venomWf venomInst venomExecProofs
  cfgDefs basePtrDefs dfgDefs memAliasDefs fmpStepBridge irSupply list pair pred_set

Triviality le_round_closure_visits:
  !visits acc.
    wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
    le_round_closure original (FST acc) (SND acc) /\ EVERY le_configured_context visits ==>
    le_round_closure original
      (FST (FOLDL (le_frozen_visit original) acc visits))
      (SND (FOLDL (le_frozen_visit original) acc visits))
Proof
  Induct
  >- (simp_tac bool_ss [FOLDL] >> rpt strip_tac >> fs[]) >>
  qx_genl_tac [`visit`,`acc`] >>
  PURE_REWRITE_TAC [FOLDL, EVERY_DEF] >>
  strip_tac >>
  first_x_assum match_mp_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
  PURE_REWRITE_TAC [UNCURRY] >> BETA_TAC >>
  match_mp_tac (Q.INST [`fn` |-> `FST (acc : ir_function # ir_supply)`, `su` |-> `SND (acc : ir_function # ir_supply)`, `snapshot` |-> `visit`,
    `visit` |-> `visit with lctx_dfg := dfg_build_function (FST (acc : ir_function # ir_supply))`,
    `result` |-> `load_analyze visit original`] le_round_closure_step) >>
  rpt (conj_tac >> TRY (first_assum ACCEPT_TAC)) >>
  fs[le_configured_context_def]
QED

Triviality le_wf_ssa_of_all_reachable:
  le_reachable_ssa fn /\ all_reachable fn ==> wf_ssa fn
Proof
  strip_tac >>
  `!bb. MEM bb fn.fn_blocks ==> fn_reachable fn bb.bb_label` by
    fs[all_reachable_def] >>
  simp[wf_ssa_def, le_reachable_ssa_unique, def_dominates_uses_def] >>
  rpt strip_tac >> IF_CASES_TAC
  >- (simp[phi_edge_uses_wf_def] >>
      drule_all_then assume_tac le_reachable_ssa_phi_shape >>
      drule_all_then assume_tac le_reachable_ssa_phi_distinct >>
      simp[] >> rpt strip_tac
      >- metis_tac[le_reachable_ssa_phi_edges] >>
      `fn_cfg_edge fn pred bb.bb_label` by metis_tac[le_reachable_ssa_phi_edges, FST] >>
      `fn_reachable fn pred` by metis_tac[fn_cfg_edge_def] >>
      metis_tac[le_reachable_ssa_phi_available]) >>
  metis_tac[le_reachable_ssa_ordinary_available]
QED

Theorem o2_load_elim_wf_ssa_and_reachability:
  !k rp observed s fn out.
    MEM k [16; 25; 43] /\ o2_fn_row k fn /\
    fn_pass_step rp (CFP_Simple VP_LoadElimination) observed s fn out /\
    o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
    wf_ssa out.fpo_function /\ all_reachable out.fpo_function
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_at_def] >>
  `wf_ssa fn /\ all_reachable fn /\
    EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn)` by
    (qpat_assum `MEM k _`
       (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o SIMP_RULE (srw_ss()) []) >>
     fs[o2_fn_row_def]) >>
  `MEM fn observed.cu_context.ctx_functions` by
    metis_tac[fn_pass_step_def, lookup_unique_function_member] >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, ir_supply_covers_unit_member] >>
  `le_reachable_ssa fn` by metis_tac[le_wf_ssa_reachable] >>
  `le_round_name_bound fn fn s` by metis_tac[le_round_name_bound_covers_fn] >>
  `le_round_closure fn fn s` by
    (simp[] >> rpt conj_tac
     >- (rpt strip_tac >> `ob = bb` by metis_tac[same_label_same_block] >> gvs[])
     >- ACCEPT_TAC (SIMP_RULE (srw_ss()) [] le_round_body_rewrites_refl) >>
     metis_tac[]) >>
  qabbrev_tac `bp = bp_analyze (cfg_analyze fn) fn` >>
  `EVERY le_configured_context (le_function_contexts fn bp)` by
    simp[le_configured_context_def, mk_load_context_def, config_addr_space_def,
         memory_config_def, transient_config_def, storage_config_def,
         dload_config_def, calldataload_config_def] >>
  `load_elim_function_supplied s fn =
     FOLDL (le_frozen_visit fn) (fn,s) (le_function_contexts fn bp)` by
    (PURE_REWRITE_TAC [load_elim_function_supplied_def, LET_THM, FOLDL, UNCURRY] >>
     BETA_TAC >> simp[Abbr `bp`, mk_load_context_def]) >>
  `le_round_closure fn (FST (load_elim_function_supplied s fn))
     (SND (load_elim_function_supplied s fn))` by
    (qpat_assum `load_elim_function_supplied s fn = _` SUBST1_TAC >>
     mp_tac (Q.SPECL [`le_function_contexts fn bp`, `(fn,s)`]
       (Q.INST [`original` |-> `fn`] le_round_closure_visits)) >>
     PURE_REWRITE_TAC [FST, SND] >> BETA_TAC >>
     impl_tac >-
       (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
          ACCEPT_TAC (SIMP_RULE (srw_ss()) [] le_round_body_rewrites_refl), simp[]]) >>
     simp[]) >>
  qpat_x_assum `load_elim_function_supplied s fn = _` kall_tac >>
  `out.fpo_function = FST (load_elim_function_supplied s fn)` by
    (Cases_on `load_elim_function_supplied s fn` >>
     gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def]) >>
  `all_reachable out.fpo_function` by
    (irule cfg_preserves_all_reachable >> qexists_tac `fn` >> fs[]) >>
  `le_reachable_ssa out.fpo_function` by fs[] >>
  simp[le_wf_ssa_of_all_reachable]
QED
