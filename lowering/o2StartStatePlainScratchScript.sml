(*
 * Scratch statements: the start-state chain over the plain compile run.
 *
 * Each is an admitted text of the guarded chain with the run by
 * idle_fwd_runner replaced by the plain run and no other change:
 *   o2_walk_prefix_facts_plain      o2_walk_prefix_facts (o2SeedRowsScratch)
 *   o2_compiled_seed_margin_plain   o2_compiled_seed_margin_first_path
 *                                   (o2StaticWalkEntry)
 *   o2_start_state_fmp_plain        o2_start_state_fmp (o2StartStateFmpScratch)
 * Each gives its guarded text by o2_unit_pipeline_idle_fwd_same.  The last two
 * are written out because their theories do not build at this head: both rest on
 * o2StaticChargeCopyForwarding, whose ricf_block_static_carry has a type error.
 *)
Theory o2StartStatePlainScratch
Ancestors
  o2SeedRowsScratch o2StaticWalkBudget o2EntryProjectionScratch o2IdleFwdTexts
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

fun over_plain_run th =
  let
    val old = concl th
    val new = Term.subst
      [``o2_unit_pipeline_with idle_fwd_runner`` |-> ``o2_unit_pipeline``] old
    val _ = not (aconv old new) orelse raise Fail "guarded run not found"
  in new end;

(* The guarded run gave Mem2Var's two facts on its input,
   m2v_promotable_wf and m2v_return_size_bounded, by its own tests.  Over the
   plain run they are owed at row 8, as o2_walk_stages_idle_fwd
   (o2IdleFwdDriver) asks them. *)
Theorem o2_walk_prefix_facts_plain:
  ^(over_plain_run o2_walk_prefix_facts)
Proof
  cheat
QED

(* From o2_compiled_seed_margin (o2StaticWalkEntry), its two antecedents by
   o2_walk_input_current_entry and o2_walk_prefix_facts_plain. *)
Theorem o2_compiled_seed_margin_plain:
  resolve_o1_policy policy = SOME rp /\
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  o2_unit_pipeline rp unit = SOME out /\
  finalize_codegen fin rp out.po_unit = SOME bc ==>
  ?pre pre_supply output_reserved output_budget reserved spent charge cplan seed.
    run_pipeline_stages rp o2_pipeline_spec.ps_pre_walk_stages unit
      (init_ir_supply unit) = SOME (pre,pre_supply) /\
    o2_fmp_room_check o2_dynamic_fmp_reserve
      (unit_alloca_budget (reachable_ctx pre.cu_context)) pre.cu_context /\
    global_reserved_end pre.cu_context.ctx_global_reserved 0 = SOME output_reserved /\
    output_budget = output_reserved + unit_alloca_budget (reachable_ctx pre.cu_context) +
      32 * ctx_dload_count pre.cu_context /\
    o2_static_walk_budget out.po_unit.cu_context [] reserved spent charge /\
    charge + o2_dynamic_fmp_reserve < 2 ** 254 /\
    generate_context_plan out.po_unit.cu_context = SOME cplan /\
    seed = initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom /\
    seed + 2 ** 128 < 2 ** 254 /\
    (!low_reserved budget vs entry.
      global_reserved_end unit.cu_context.ctx_global_reserved 0 = SOME low_reserved /\
      budget = low_reserved + unit_alloca_budget unit.cu_context +
        32 * ctx_dload_count unit.cu_context /\
      budget + 2 ** 128 < 2 ** 254 /\
      raw_variant (n2w (MAX seed (MAX budget output_budget))) vs entry ==>
      w2n vs.vs_initial_fmp + 2 ** 64 * 2 ** 64 < 2 ** 254)
Proof
  cheat
QED

(* From o2_compiled_seed_margin_plain, as o2_start_state_fmp from its
   guarded twin. *)
Theorem o2_start_state_fmp_plain:
  !deploy mods exps policy rp runtime_bc unit layouts addr art out pre supply
   fin bc cplan prog' labels es vs0.
    resolve_o1_policy policy = SOME rp /\
    ^compiled /\
    o2_unit_pipeline rp unit = SOME out /\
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
  drule o2_unit_pipeline_success >> asm_rewrite_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
  strip_tac >>
  qpat_x_assum `pre = walk_pre` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `supply = walk_supply` (SUBST_ALL_TAC o SYM) >>
  `pre.cu_context.ctx_global_reserved = unit.cu_context.ctx_global_reserved` by
    (drule_then ACCEPT_TAC run_pipeline_stages_global_reserved) >>
  Cases_on `global_reserved_end unit.cu_context.ctx_global_reserved 0`
  >- fs[o2_fmp_room_check_def] >>
  rename1 `global_reserved_end unit.cu_context.ctx_global_reserved 0 = SOME reserved` >>
  qabbrev_tac `raw_budget = reserved + unit_alloca_budget unit.cu_context +
    32 * ctx_dload_count unit.cu_context` >>
  qabbrev_tac `pre_budget = reserved + unit_alloca_budget (reachable_ctx pre.cu_context) +
    32 * ctx_dload_count pre.cu_context` >>
  `MAX raw_budget pre_budget + 2 ** 64 * 2 ** 64 < 2 ** 254` by
    (gvs[o2_fmp_room_check_def, o2_dynamic_fmp_reserve_def,
       Abbr `raw_budget`, Abbr `pre_budget`] >>
     rw[MAX_DEF] >> decide_tac) >>
  mp_tac o2_compiled_seed_margin_plain >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`margin_pre`, `margin_supply`,
    `output_reserved`, `output_budget`, `spent_reserved`, `spent`, `charge`,
    `margin_plan`, `seed`] strip_assume_tac) >>
  `margin_plan = cplan` by
    (qpat_x_assum `generate_context_plan _ = SOME margin_plan` mp_tac >> simp[]) >>
  pop_assum SUBST_ALL_TAC >>
  `initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom +
     2 ** 64 * 2 ** 64 < 2 ** 254` by gvs[] >>
  `vs0.vs_initial_fmp = n2w cplan.cp_initial_fmp` by
    simp[entry_venom_state_def] >>
  qspecl_then [`out.po_unit.cu_context`, `cplan`, `vs0`,
    `MAX raw_budget pre_budget`, `2 ** 64 * 2 ** 64`] mp_tac generated_context_raw_fmp_margin >>
  impl_tac >- asm_rewrite_tac[] >> disch_then (qx_choose_then `fmp` strip_assume_tac) >>
  `reserved = if deploy then imm_len_mods mods else 0` by
    (Cases_on `deploy` >> fs[]
     >- (drule lower_vyper_deploy_unit_global_reserved_mods >> strip_tac >>
         Cases_on `imm_len_mods mods = 0` >>
         gvs[global_reserved_end_def, MAX_DEF, AllCaseEqs()])
     >- (drule lower_vyper_runtime_unit_global_reserved_mods >>
         strip_tac >> gvs[global_reserved_end_def])) >>
  qexistsl_tac [`reserved`, `fmp`] >> asm_rewrite_tac[] >>
  gvs[MAX_LE, Abbr `raw_budget`, Abbr `pre_budget`] >>
  rw[raw_variant_def, gas_variant_def] >>
  pop_assum (fn th =>
    MAP_EVERY (fn proj => mp_tac (AP_TERM proj th))
      [``venom_state_vs_initial_fmp``, ``venom_state_vs_fmp``, ``venom_state_vs_alloca_next``]) >>
  simp[] >> rpt strip_tac >> gvs[]
QED
