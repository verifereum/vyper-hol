Theory o2StaticWalkDriver
Ancestors
  o2StaticWalkBudget o2CompileEntry lowerDloadDefs functionInlinerContract
  lowerDloadStackBound venomPipelineRunner venomFnScheduleRunner
  vyperCompiler venomInst list arithmetic

Triviality static_charge_functions:
  !fns. SUM (MAP o2_fn_static_charge fns) =
    SUM (MAP alloca_size (FILTER (\i. i.inst_opcode = ALLOCA) (FLAT (MAP fn_insts fns)))) +
    32 * SUM (MAP (\fn. LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts fn))) fns)
Proof
  Induct >> simp[o2_fn_static_charge_def, rich_listTheory.FILTER_APPEND,
    MAP_APPEND, SUM_APPEND, LEFT_ADD_DISTRIB] >> decide_tac
QED

Theorem o2_static_walk_room_charge:
  o2_fmp_room_check o2_dynamic_fmp_reserve
    (unit_alloca_budget (reachable_ctx C)) C ==>
  ?reserved charge.
    global_reserved_end C.ctx_global_reserved 0 = SOME reserved /\
    charge = reserved + SUM (MAP o2_fn_static_charge (reachable_ctx C).ctx_functions) /\
    charge + o2_dynamic_fmp_reserve < 2 ** 254
Proof
  Cases_on `global_reserved_end C.ctx_global_reserved 0` >>
  simp[o2_fmp_room_check_def] >>
  strip_tac >> simp[static_charge_functions] >>
  `SUM (MAP alloca_size (FILTER (\i. i.inst_opcode = ALLOCA)
      (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions)))) <=
   unit_alloca_budget (reachable_ctx C)` by
    simp[unit_alloca_budget_def, RIGHT_ADD_DISTRIB] >>
  `SUM (MAP (\fn. LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts fn)))
        (reachable_ctx C).ctx_functions) <=
   SUM (MAP (\fn. LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts fn)))
        C.ctx_functions)` by
    (simp[reachable_ctx_def] >> irule ld_sum_filter_le) >>
  fs[ctx_dload_count_def] >> decide_tac
QED

Theorem o2_static_walk_budget_init:
  global_reserved_end C.ctx_global_reserved 0 = SOME reserved /\
  EVERY (\fn. MEM fn.fn_name pending /\ fn.fn_eom = NONE /\
    fn.fn_forced_alloc_positions = FEMPTY /\ fn.fn_mems_used = [] /\
    EVERY (\i. i.inst_opcode = ALLOCA ==> ?sz. i.inst_operands = [Lit sz])
      (fn_insts fn)) C.ctx_functions ==>
  o2_static_walk_budget C pending reserved reserved
    (reserved + SUM (MAP o2_fn_static_charge C.ctx_functions))
Proof
  simp[o2_static_walk_budget_def] >> strip_tac >> conj_tac
  >- simp[ld_sum_filter_le] >>
  fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> simp[]
QED

Theorem o2_static_walk_reached_named_schedules:
  !names unit supply out out_supply spent.
    (!prefix name pending cur s next t used.
       names = prefix ++ name::pending /\
       run_named_fn_schedules runner rpolicy passes prefix unit supply = SOME (cur,s) /\
       ~MEM name pending /\
       o2_static_walk_budget cur.cu_context (name::pending) reserved used charge /\
       run_configured_fn_passes runner rpolicy passes name cur s = SOME (next,t) ==>
       ?used'. o2_static_walk_budget next.cu_context pending reserved used' charge) /\
    ALL_DISTINCT names /\
    o2_static_walk_budget unit.cu_context names reserved spent charge /\
    run_named_fn_schedules runner rpolicy passes names unit supply = SOME (out,out_supply) ==>
    ?spent'. o2_static_walk_budget out.cu_context [] reserved spent' charge
Proof
  Induct >> simp[run_named_fn_schedules_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()]
  >- metis_tac[] >>
  rename1 `run_configured_fn_passes runner rpolicy passes h unit supply = SOME (next,t)` >>
  qpat_assum `!prefix name pending cur s next t used. _`
    (qspecl_then [`[]`,`h`,`names`,`unit`,`supply`,`next`,`t`,`spent`] mp_tac) >>
  simp[run_named_fn_schedules_def] >> strip_tac >>
  rename1 `o2_static_walk_budget next.cu_context names reserved spent_next charge` >>
  qpat_x_assum `!u s o' t used. _`
    (qspecl_then [`next`,`t`,`out`,`out_supply`,`spent_next`] mp_tac) >>
  simp[] >> disch_then irule >> rpt gen_tac >> strip_tac >>
  rename1 `run_configured_fn_passes runner rpolicy passes name cur cur_supply =
    SOME (res,res_supply)` >>
  qpat_x_assum `!prefix name pending cur s next t used. _`
    (qspecl_then
      [`h::prefix`,`name`,`pending`,`cur`,`cur_supply`,`res`,`res_supply`,`used`] mp_tac) >>
  simp[run_named_fn_schedules_def]
QED

Theorem o2_static_walk_named_schedules:
  !names unit supply out out_supply spent.
    (!name pending cur s next t used.
       ~MEM name pending /\
       o2_static_walk_budget cur.cu_context (name::pending) reserved used charge /\
       run_configured_fn_passes runner rpolicy passes name cur s = SOME (next,t) ==>
       ?used'. o2_static_walk_budget next.cu_context pending reserved used' charge) /\
    ALL_DISTINCT names /\
    o2_static_walk_budget unit.cu_context names reserved spent charge /\
    run_named_fn_schedules runner rpolicy passes names unit supply = SOME (out,out_supply) ==>
    ?spent'. o2_static_walk_budget out.cu_context [] reserved spent' charge
Proof
  rpt gen_tac >> strip_tac >>
  irule o2_static_walk_reached_named_schedules >>
  goal_assum (drule_at Any) >> simp[] >>
  qexists_tac `spent` >> simp[] >> metis_tac[]
QED
