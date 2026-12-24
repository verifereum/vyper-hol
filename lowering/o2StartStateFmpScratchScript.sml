Theory o2StartStateFmpScratch
Ancestors
  o2StaticWalkEntry o2SeedRowsScratch o2EntryProjectionScratch o2IdleFwdTexts
  o2CompileEntry o2PolicySpec compileUnit vyperTypeContract vyperCompiler
  immSectionDead e2eEntry callRawVariant functionInlinerContract o1PassContract
  lowerDloadDefs staticLayoutDefs stackPlanGen codegen fcgDefs irSupply
  venomCompilerTypes venomPipelineRunner venomPolicyTypes venomLayout venomState
  linkedRawUnitShape ctorDeployShape arithmetic words

val compiled = ``
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps``;

val pre_walk = ``
  run_pipeline_stages rp o2_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,supply)``;

Theorem o2_current_entry_seed_margin:
  resolve_o1_policy policy = SOME rp /\
  ^compiled /\
  o2_unit_pipeline_with idle_fwd_runner rp unit = SOME out /\
  finalize_codegen fin rp out.po_unit = SOME bc /\
  generate_context_plan out.po_unit.cu_context = SOME cplan ==>
  initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom +
    2 ** 128 < 2 ** 254
Proof
  strip_tac >> drule_all o2_compiled_seed_margin_first_path >>
  strip_tac >> gvs[]
QED

(* The start state of a compiled unit, runtime or deploy, at any label map;
   the runtime one's vs_alloca_next is 0 already.  Its initial free
   pointer can be raised to one fmp above both budgets, that of the lowered
   unit and that of the pre-walk's output, with 2 ** 128 left below 2 ** 254.
   No premise is on fmp or on the seed: the seed's margin is
   o2_compiled_seed_margin's and the budgets' the two room checks'.
   The margin is not o2_dynamic_fmp_reserve, which is twice this one: neither
   the seed nor the lowered unit's check leaves that much. *)
Theorem o2_start_state_fmp:
  !deploy mods exps policy rp runtime_bc unit layouts addr art out pre supply
   fin bc cplan prog' labels es vs0.
    resolve_o1_policy policy = SOME rp /\
    ^compiled /\
    o2_unit_pipeline_with idle_fwd_runner rp unit = SOME out /\
    ^pre_walk /\
    finalize_codegen fin rp out.po_unit = SOME bc /\
    generate_context_plan out.po_unit.cu_context = SOME cplan /\
    vs0 = (entry_venom_state prog' cplan es with
             <| vs_labels := labels;
                vs_alloca_next := if deploy then imm_len_mods mods else 0 |>) ==>
    ?reserved fmp.
      global_reserved_end unit.cu_context.ctx_global_reserved 0 =
        SOME reserved /\
      global_reserved_end pre.cu_context.ctx_global_reserved 0 =
        SOME reserved /\
      fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\
      w2n fmp + 2 ** 64 * 2 ** 64 < 2 ** 254 /\
      reserved + unit_alloca_budget unit.cu_context +
        32 * ctx_dload_count unit.cu_context <= w2n fmp /\
      reserved + unit_alloca_budget (reachable_ctx pre.cu_context) +
        32 * ctx_dload_count pre.cu_context <= w2n fmp /\
      !vs. raw_variant fmp vs vs0 ==>
           vs.vs_initial_fmp = fmp /\ vs.vs_fmp = fmp /\
           vs.vs_alloca_next <= reserved
Proof
  rpt gen_tac >> strip_tac >>
  drule_all o2_current_entry_seed_margin >> strip_tac >>
  drule o2_unit_pipeline_idle_fwd_same >> strip_tac >>
  drule run_pipeline_stages_global_reserved >> strip_tac >>
  drule o2_unit_pipeline_success >> simp[] >> strip_tac >>
  qabbrev_tac `reserved = if deploy then imm_len_mods mods else 0` >>
  `?r. global_reserved_end unit.cu_context.ctx_global_reserved 0 = SOME r` by
    (Cases_on `global_reserved_end unit.cu_context.ctx_global_reserved 0` >>
     fs[o2_fmp_room_check_def]) >>
  `r = reserved` by
    (Cases_on `deploy` >> fs[Abbr `reserved`]
     >- (drule lower_vyper_deploy_unit_global_reserved_mods >> strip_tac >>
         Cases_on `imm_len_mods mods = 0` >>
         gvs[global_reserved_end_def, MAX_DEF, AllCaseEqs()])
     >- (drule lower_vyper_runtime_unit_global_reserved_mods >>
         strip_tac >> gvs[global_reserved_end_def])) >>
  pop_assum SUBST_ALL_TAC >>
  `global_reserved_end pre.cu_context.ctx_global_reserved 0 = SOME reserved`
    by simp[] >>
  qabbrev_tac `lo = reserved + unit_alloca_budget unit.cu_context +
                    32 * ctx_dload_count unit.cu_context` >>
  qabbrev_tac `hi = reserved + unit_alloca_budget (reachable_ctx pre.cu_context) +
                    32 * ctx_dload_count pre.cu_context` >>
  `MAX lo hi + 2 ** 128 < 2 ** 254` by
    (gvs[o2_fmp_room_check_def, o2_dynamic_fmp_reserve_def, Abbr `lo`, Abbr `hi`] >>
     rw[MAX_DEF] >> decide_tac) >>
  mp_tac (Q.SPECL [`out.po_unit.cu_context`,`cplan`,`vs0`,`MAX lo hi`,`2 ** 128`]
    generated_context_raw_fmp_margin) >>
  impl_tac >- simp[entry_venom_state_def] >>
  disch_then (qx_choose_then `fmp` strip_assume_tac) >>
  qexistsl_tac [`reserved`,`fmp`] >>
  gvs[MAX_LE, Abbr `lo`, Abbr `hi`] >>
  rw[raw_variant_def, gas_variant_def] >>
  pop_assum (fn th =>
    MAP_EVERY (fn proj => mp_tac (AP_TERM proj th))
      [``venom_state_vs_initial_fmp``, ``venom_state_vs_fmp``, ``venom_state_vs_alloca_next``]) >> simp[] >> rpt strip_tac >> gvs[]
QED
