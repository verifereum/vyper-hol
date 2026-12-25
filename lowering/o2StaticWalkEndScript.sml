Theory o2StaticWalkEnd
Ancestors
  o2StaticWalkBudget o2InlinerSeedMarginTrial o2CompileEntry e2eCodegenSpillBudget e2eProducers
  contextPlanLayoutProps venomLayout stackPlanGen list arithmetic functionInlinerContract

Triviality collect_fn_eoms_fold_upper:
  !fns ends start. collect_fn_eoms fns = SOME ends /\ start <= limit /\
    EVERY (\f. ?eom. f.fn_eom = SOME eom /\ eom <= limit) fns ==>
    FOLDL MAX start ends <= limit
Proof
  Induct >> simp[collect_fn_eoms_def, AllCaseEqs(), MAX_LE] >>
  rpt strip_tac >> gvs[]
QED

Theorem o2_static_walk_end_bound:
  o2_static_walk_budget C [] reserved spent charge /\ max_live_eom C = SOME eom ==>
  eom <= charge
Proof
  simp[o2_static_walk_budget_def, max_live_eom_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  irule LESS_EQ_TRANS >> qexists_tac `spent` >> simp[] >>
  irule collect_fn_eoms_fold_upper >> goal_assum (drule_at Any) >> simp[] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem o2_codegen_seed_margin_from_static_end:
  finalize_codegen fin rpolicy unit = SOME bc /\
  o2_static_walk_budget unit.cu_context [] reserved spent charge /\
  charge + o2_dynamic_fmp_reserve < 2 ** 254 ==>
  ?cplan seed. generate_context_plan unit.cu_context = SOME cplan /\
    seed = initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom /\
    seed + 2 ** 128 < 2 ** 254
Proof
  strip_tac >> drule finalize_codegen_success_plan >> strip_tac >>
  drule generate_context_plan_spill_gap >> strip_tac >>
  drule_all finalize_codegen_spill_budget >> strip_tac >>
  drule_all o2_static_walk_end_bound >> strip_tac >>
  qexists_tac `cplan` >> simp[o2_dynamic_fmp_reserve_def] >>
  fs[o2_dynamic_fmp_reserve_def] >> decide_tac
QED

Theorem o2_raw_variant_margin_from_static_end:
  finalize_codegen fin rpolicy unit = SOME bc /\
  o2_static_walk_budget unit.cu_context [] reserved spent charge /\
  charge + o2_dynamic_fmp_reserve < 2 ** 254 /\
  generate_context_plan unit.cu_context = SOME cplan /\
  global_reserved_end lowered.cu_context.ctx_global_reserved 0 = SOME low_reserved /\
  budget = low_reserved + unit_alloca_budget lowered.cu_context +
    32 * ctx_dload_count lowered.cu_context /\
  budget + 2 ** 128 < 2 ** 254 /\
  o2_fmp_room_check o2_dynamic_fmp_reserve
    (unit_alloca_budget (reachable_ctx C)) C /\
  global_reserved_end C.ctx_global_reserved 0 = SOME output_reserved /\
  output_budget = output_reserved + unit_alloca_budget (reachable_ctx C) +
    32 * ctx_dload_count C /\
  raw_variant
    (n2w (MAX (initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom)
              (MAX budget output_budget)))
    vs entry ==>
  w2n vs.vs_initial_fmp + 2 ** 64 * 2 ** 64 < 2 ** 254
Proof
  strip_tac >> drule_all o2_codegen_seed_margin_from_static_end >> strip_tac >>
  gvs[] >>
  irule (SIMP_RULE (srw_ss()) [] (Q.INST [`unit` |-> `lowered`, `reserved` |-> `low_reserved`,
    `seed` |-> `initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom`,
    `budget` |-> `low_reserved + unit_alloca_budget lowered.cu_context +
                   32 * ctx_dload_count lowered.cu_context`,
    `output_budget` |-> `output_reserved + unit_alloca_budget (reachable_ctx C) +
                          32 * ctx_dload_count C`]
    o2_inliner_scoped_initial_fmp_margin)) >>
  qexistsl_tac [`C`, `cplan`, `entry`, `low_reserved`, `lowered`, `output_reserved`] >> simp[]
QED
