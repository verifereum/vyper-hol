Theory o2StaticWalkEntry
Ancestors
  o2StaticWalkBudget o2StaticWalkDriver o2StaticWalkSchedule o2StaticWalkEnd o2StaticWalkInput o2PassContract o2StaticWalkPrefix o2StaticWalkDeadStores
  o2CompileEntry o2PolicySpec o2EntryProjectionScratch venomPipelineDriver venomPipelineRunner
  functionInlinerContract fcgPostorder fcgDefs o1ComposeSupport venomWf
  venomFnScheduleRunner venomPassDispatcher venomPassSchedule venomCompilerTypes o1PassContract o1FnScheduleDecompHelpers deadStoreElimDefs venomFnScheduleRunnerProps irSupply
  venomLayout stackPlanGen vyperCompiler venomInst finite_map list
  callRawVariant staticLayoutDefs lowerDloadDefs venomState words
  o2SeedRowsScratch o2IdleFwdTexts vyperTypeContract venomPolicyTypes

Overload unplaced[local] =
  ``\fn. fn.fn_eom = NONE /\ fn.fn_forced_alloc_positions = FEMPTY /\
    fn.fn_mems_used = [] /\ EVERY
      (\i. i.inst_opcode = ALLOCA ==> ?sz. i.inst_operands = [Lit sz]) (fn_insts fn)``

Theorem o2_unit_pipeline_callee_first:
  o2_unit_pipeline rp unit = SOME out ==>
  ?pre su entry final_supply.
    run_pipeline_stages rp o2_pipeline_spec.ps_pre_walk_stages unit
      (init_ir_supply unit) = SOME (pre,su) /\
    o2_fmp_room_check o2_dynamic_fmp_reserve
      (unit_alloca_budget (reachable_ctx pre.cu_context)) pre.cu_context /\
    pre.cu_context.ctx_entry = SOME entry /\
    run_callee_first rp o2_fn_passes (fcg_postorder (fcg_analyze pre.cu_context) entry)
      (pre with cu_context := reachable_ctx pre.cu_context) su =
      SOME (out.po_unit,final_supply)
Proof
  strip_tac >> drule o2_unit_pipeline_success >> strip_tac >>
  gvs[run_venom_pipeline_def, o2_pipeline_spec_def, run_pipeline_stages_def,
      prune_unit_fcg_unreachable_def, reachable_ctx_def, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem o2_compiled_seed_margin_from_walk:
  (!cur su fn labels relabels fn' ls ds t.
    unplaced fn /\
    run_configured_fn_pass_fold execute_configured_fn_pass rp (TAKE 36 o2_fn_passes)
      cur su fn labels relabels = SOME (fn',ls,ds,t) ==>
    fn'.fn_name = fn.fn_name /\ unplaced fn' /\
    o2_fn_static_charge fn' <= o2_fn_static_charge fn) /\
  (!pre su.
    run_pipeline_stages rp o2_pipeline_spec.ps_pre_walk_stages unit
      (init_ir_supply unit) = SOME (pre,su) ==>
    ctx_wf pre.cu_context /\ wf_invoke_targets pre.cu_context /\
    EVERY unplaced pre.cu_context.ctx_functions) /\
  o2_unit_pipeline rp unit = SOME out /\
  finalize_codegen fin rp out.po_unit = SOME bc ==>
  ?cplan seed. generate_context_plan out.po_unit.cu_context = SOME cplan /\
    seed = initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom /\
    seed + 2 ** 128 < 2 ** 254
Proof
  strip_tac >> drule o2_unit_pipeline_callee_first >> strip_tac >>
  drule o2_static_walk_room_charge >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule_all postorder_pruned_names >> strip_tac >>
  qabbrev_tac `names = fcg_postorder (fcg_analyze pre.cu_context) entry` >>
  qabbrev_tac `start = pre with cu_context := reachable_ctx pre.cu_context` >>
  `ALL_DISTINCT names` by simp[Abbr `names`, fcg_postorder_all_distinct] >>
  `o2_static_walk_budget start.cu_context names reserved reserved charge` by
    (simp[Abbr `start`] >> irule o2_static_walk_budget_init >>
     simp[Abbr `names`, ctx_fn_names_def, prune_unit_fcg_unreachable_def,
          reachable_ctx_def, EVERY_MEM, MEM_FILTER, MEM_MAP] >>
     fs[EVERY_MEM, ctx_fn_names_def, prune_unit_fcg_unreachable_def,
        reachable_ctx_def, MEM_FILTER, MEM_MAP] >> metis_tac[]) >>
  fs[run_callee_first_def] >>
  `?spent. o2_static_walk_budget out.po_unit.cu_context [] reserved spent charge` by
    (irule (INST_TYPE [alpha |-> ``:resolved_compiler_policy``]
       o2_static_walk_named_schedules) >>
     goal_assum (drule_at Any) >>
     simp[] >>
     qexistsl_tac [`final_supply`, `o2_fn_passes`, `rp`,
                   `execute_configured_fn_pass`, `su`] >>
     simp[] >> rpt strip_tac >>
     irule o2_static_walk_schedule_budget >> goal_assum (drule_at Any) >>
     qexists_tac `used` >> simp[] >> first_assum ACCEPT_TAC) >>
  drule_all (SIMP_RULE (srw_ss()) [] o2_codegen_seed_margin_from_static_end) >> simp[]
QED

Theorem o2_lowered_walk_initial_budget:
  (lower_vyper_runtime_unit_mods mods exps rp = SOME unit \/
   lower_vyper_deploy_unit_mods mods exps rp runtime_bc = SOME unit) /\
  run_pipeline_stages rp o2_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,su) /\
  o2_fmp_room_check o2_dynamic_fmp_reserve
    (unit_alloca_budget (reachable_ctx pre.cu_context)) pre.cu_context /\
  o1_ctx_shape_at ShapeO2 (reachable_ctx pre.cu_context) /\
  (!fn. MEM fn (reachable_ctx pre.cu_context).ctx_functions ==>
     MEM fn.fn_name names) ==>
  ?reserved charge.
    o2_static_walk_budget (reachable_ctx pre.cu_context) names
      reserved reserved charge /\
    charge + o2_dynamic_fmp_reserve < 2 ** 254
Proof
  disch_then (CONJUNCTS_THEN2
    (assume_tac o MATCH_MP lowered_unit_unplaced_metadata_mods) strip_assume_tac) >>
  drule_all o2_pre_walk_pending_metadata >> strip_tac >>
  drule_all o2_walk_reachable_unplaced >> strip_tac >>
  drule o2_static_walk_room_charge >> strip_tac >>
  qexistsl_tac [`reserved`,`charge`] >> simp[] >>
  gvs[] >> irule o2_static_walk_budget_init >>
  conj_tac >- simp[reachable_ctx_def] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Overload walk_names[local] =
  ``\pre entry. fcg_postorder (fcg_analyze pre.cu_context) entry``

Overload walk_start[local] =
  ``\pre. pre with cu_context := reachable_ctx pre.cu_context``

Theorem o2_compiled_seed_margin:
  (lower_vyper_runtime_unit_mods mods exps rp = SOME unit \/
   lower_vyper_deploy_unit_mods mods exps rp runtime_bc = SOME unit) /\
  o2_unit_pipeline rp unit = SOME out /\
  finalize_codegen fin rp out.po_unit = SOME bc /\
  (!pre s entry.
    run_pipeline_stages rp o2_pipeline_spec.ps_pre_walk_stages unit
      (init_ir_supply unit) = SOME (pre,s) /\
    pre.cu_context.ctx_entry = SOME entry ==>
    o1_ctx_shape_at ShapeO2 (reachable_ctx pre.cu_context) /\
    (!fn. MEM fn (reachable_ctx pre.cu_context).ctx_functions ==>
      MEM fn.fn_name (walk_names pre entry))) /\
  (!pre s entry done name todo cur su fn prefix pass rest f0 ls ds s0.
    run_pipeline_stages rp o2_pipeline_spec.ps_pre_walk_stages unit
      (init_ir_supply unit) = SOME (pre,s) /\
    pre.cu_context.ctx_entry = SOME entry /\
    walk_names pre entry = done ++ name::todo /\
    run_named_fn_schedules execute_configured_fn_pass rp o2_fn_passes done
      (walk_start pre) s = SOME (cur,su) /\
    lookup_unique_function name cur.cu_context.ctx_functions = SOME fn /\
    TAKE 36 o2_fn_passes = prefix ++ pass::rest /\
    run_configured_fn_pass_fold execute_configured_fn_pass rp prefix
      cur su fn [] [] = SOME (f0,ls,ds,s0) ==>
    (MEM pass (MAP CFP_Simple
      [VP_SimplifyCFG; VP_MakeSSA; VP_AlgebraicOptimization;
       VP_RevertToAssert; VP_ReadonlyInvokeArgCopyForwarding]) ==> wf_function f0) /\
    (pass = CFP_Simple VP_MakeSSA ==> fn_inst_wf f0) /\
    (MEM pass (MAP CFP_Simple [VP_MakeSSA; VP_RevertToAssert]) ==>
      ir_supply_inst_ok s0)) ==>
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
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule o2_unit_pipeline_callee_first >> strip_tac >>
  qpat_assum `!pre s entry. _ ==> o1_ctx_shape_at ShapeO2 _ /\ _`
    (qspecl_then [`pre`,`su`,`entry`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  drule_all o2_lowered_walk_initial_budget >> strip_tac >>
  qabbrev_tac `names = walk_names pre entry` >>
  qabbrev_tac `start = walk_start pre` >>
  fs[run_callee_first_def] >>
  `?spent. o2_static_walk_budget out.po_unit.cu_context [] reserved spent charge` by
    (irule (INST_TYPE [alpha |-> ``:resolved_compiler_policy``]
       o2_static_walk_reached_named_schedules) >>
     goal_assum (drule_at Any) >>
     qexists_tac `reserved` >>
     CONJ_TAC >| [ALL_TAC, simp[Abbr `names`, Abbr `start`, fcg_postorder_all_distinct]] >>
     simp[] >> rpt gen_tac >> strip_tac >>
     irule o2_static_walk_reached_schedule_budget >>
     goal_assum (drule_at Any) >> simp[] >>
     rename1 `o2_static_walk_budget cur.cu_context (name::pending) reserved used charge` >>
     qexists_tac `used` >> simp[] >> rpt gen_tac >> strip_tac >>
     rename1 `run_configured_fn_pass_fold _ rp (TAKE 36 o2_fn_passes)
       cur s fn [] [] = SOME (fn_after,labels_after,data_after,prefix_supply)` >>
     mp_tac (Q.SPECL [`TAKE 36 o2_fn_passes`,`s`,`fn`,`[]`,`[]`,
                      `fn_after`,`labels_after`,`data_after`,`prefix_supply`]
       (Q.INST [`unit` |-> `cur`, `rp` |-> `rp`] o2_static_prefix_fold)) >>
     impl_tac
     >- (simp[EVERY_MEM] >> conj_tac
         >- (`MAP (\f. if f.fn_name = fn.fn_name then fn else f)
                  cur.cu_context.ctx_functions = cur.cu_context.ctx_functions` by
               (CONV_TAC (RAND_CONV (REWR_CONV (GSYM (CONJUNCT1 MAP_ID)))) >>
                rewrite_tac[MAP_EQ_f] >> simp[] >> rpt strip_tac >>
                drule lookup_unique_function_member >>
                metis_tac[lookup_unique_function_unique]) >>
             simp[]) >>
         qx_genl_tac [`fn_prefix`,`tag`,`after_tags`,`stage_supply`,
                      `stage_fn`,`stage_labels`,`stage_data`] >> strip_tac >>
         qpat_x_assum `!done name todo cur su fn prefix pass rest f0 ls ds s0. _`
           (qspecl_then [`prefix`,`name`,`pending`,`cur`,`s`,`fn`,`fn_prefix`,`tag`,
                        `after_tags`,`stage_fn`,`stage_labels`,`stage_data`,`stage_supply`] mp_tac) >>
         impl_tac >- simp[] >> strip_tac >>
         ntac 3 (CONJ_TAC >- first_assum ACCEPT_TAC) >>
         qx_genl_tac [`sp`,`observed`,`pass_out`] >> strip_tac >>
         qpat_x_assum `tag = CFP_DeadStoreElimination sp` SUBST_ALL_TAC >>
         mp_tac (Q.INST [`rp` |-> `rp`, `sp` |-> `sp`,
                         `obs` |-> `observed`, `su` |-> `stage_supply`,
                         `fn` |-> `stage_fn`, `out` |-> `pass_out`]
           o2_dead_store_configured_step_carry) >>
         simp[EVERY_MEM]) >>
     simp[]) >>
  drule_all (SIMP_RULE (srw_ss()) [] o2_codegen_seed_margin_from_static_end) >>
  disch_then (qx_choose_then `cplan` strip_assume_tac) >>
  `global_reserved_end pre.cu_context.ctx_global_reserved 0 = SOME reserved` by
    (qpat_assum `o2_static_walk_budget (reachable_ctx pre.cu_context) _ _ _ _`
       (mp_tac o REWRITE_RULE [o2_static_walk_budget_def]) >>
     simp[reachable_ctx_def]) >>
  qexistsl_tac [`reserved`,`reserved`,`spent`,`charge`,`cplan`] >>
  simp[] >> qx_genl_tac [`low_reserved`,`vs`,`raw_entry`] >> strip_tac >>
  mp_tac (Q.INST [`unit` |-> `out.po_unit`, `lowered` |-> `unit`,
                  `rpolicy` |-> `rp`, `fin` |-> `fin`, `bc` |-> `bc`,
                  `reserved` |-> `reserved`, `spent` |-> `spent`, `charge` |-> `charge`,
                  `cplan` |-> `cplan`, `low_reserved` |-> `low_reserved`,
                  `budget` |-> `low_reserved + unit_alloca_budget unit.cu_context +
                                 32 * ctx_dload_count unit.cu_context`,
                  `C` |-> `pre.cu_context`, `output_reserved` |-> `reserved`,
                  `output_budget` |-> `reserved +
                    unit_alloca_budget (reachable_ctx pre.cu_context) +
                    32 * ctx_dload_count pre.cu_context`,
                  `vs` |-> `vs`, `entry` |-> `raw_entry`]
    o2_raw_variant_margin_from_static_end) >> simp[]
QED

val seed_margin_result = rand (concl o2_compiled_seed_margin);

Theorem o2_compiled_seed_margin_first_path:
  resolve_o1_policy policy = SOME rp /\
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  o2_unit_pipeline_with idle_fwd_runner rp unit = SOME out /\
  finalize_codegen fin rp out.po_unit = SOME bc ==>
  ^seed_margin_result
Proof
  strip_tac >> drule o2_unit_pipeline_idle_fwd_same >> strip_tac >>
  mp_tac o2_compiled_seed_margin >> impl_tac >-
  (asm_rewrite_tac[] >> conj_tac
   >- (Cases_on `deploy` >> fs[]) >>
   conj_tac
   >- (rpt gen_tac >> strip_tac >>
       drule_all o2_walk_input_current_entry >> strip_tac >>
       fs[ctx_fn_names_def, MEM_MAP] >> metis_tac[]) >>
   rpt gen_tac >> strip_tac >>
   drule_all o2_walk_prefix_facts >> simp[]) >>
  simp[]
QED
