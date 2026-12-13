Theory o2FmpRoomChecks
Ancestors
  vyperCompiler lowerDloadDefs functionInlinerContract stackPlanTypes
  venomLayout dallocaBounds fmpAlignment functionInlinerSeedMargin
  arithmetic words list

Definition o2_dynamic_fmp_reserve_def:
  o2_dynamic_fmp_reserve = (2 ** 64 * 2 ** 64 + 2 ** 128 : num)
End

Definition o2_inliner_fmp_room_check_def:
  o2_inliner_fmp_room_check C =
    (unit_alloca_budget (reachable_ctx C) +
     32 * ctx_dload_count (reachable_ctx C) +
     o2_dynamic_fmp_reserve < 2 ** 254)
End

Definition o2_deploy_inliner_fmp_room_check_def:
  o2_deploy_inliner_fmp_room_check (runtime_bc : byte list) immutables_len C =
    (LENGTH runtime_bc + immutables_len +
     unit_alloca_budget (reachable_ctx C) +
     32 * ctx_dload_count (reachable_ctx C) +
     o2_dynamic_fmp_reserve < 2 ** 254)
End

Definition o2_plan_fmp_room_check_def:
  o2_plan_fmp_room_check (cp : context_plan) =
    (initial_fmp_value cp.cp_initial_fmp cp.cp_max_static_eom +
     o2_dynamic_fmp_reserve < 2 ** 254)
End

Theorem o2_deploy_inliner_fmp_room_check_exclusion:
  LENGTH runtime_bc + immutables_len < 2 ** 65 /\
  (!i. MEM i (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions)) /\
       i.inst_opcode = ALLOCA ==> alloca_size i < 2 ** 64) /\
  LENGTH (FILTER (\i. i.inst_opcode = ALLOCA)
                (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions))) < 2 ** 90 /\
  LENGTH (FILTER (\i. i.inst_opcode = INVOKE)
                (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions))) < 2 ** 90 /\
  ctx_dload_count (reachable_ctx C) < 2 ** 90 ==>
  o2_deploy_inliner_fmp_room_check runtime_bc immutables_len C
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_static_budget_count_bound >> strip_tac >>
  fs[o2_deploy_inliner_fmp_room_check_def, o2_dynamic_fmp_reserve_def] >>
  decide_tac
QED

Triviality o2_fmp_reserve_rounded_bound:
  venomLayout$ceil32 n + o2_dynamic_fmp_reserve < 2 ** 254 <=>
  n <= 2 ** 254 - o2_dynamic_fmp_reserve - 32
Proof
  qabbrev_tac `last_slot = 2 ** 249 - 2 ** 124 - 1` >>
  `2 ** 254 = 32 * SUC last_slot + o2_dynamic_fmp_reserve` by
    simp[Abbr `last_slot`, o2_dynamic_fmp_reserve_def] >>
  `2 ** 254 - o2_dynamic_fmp_reserve - 32 = 32 * last_slot` by
    simp[Abbr `last_slot`, o2_dynamic_fmp_reserve_def] >>
  `venomLayout$ceil32 n = 32 * ((n + 31) DIV 32)` by
    simp[ceil32_div_mul, MULT_COMM] >>
  `venomLayout$ceil32 n + o2_dynamic_fmp_reserve < 2 ** 254 <=>
   venomLayout$ceil32 n <= 2 ** 254 - o2_dynamic_fmp_reserve - 32` by
    (qpat_assum `2 ** 254 - _ - 32 = _` (fn th => REWRITE_TAC[th]) >>
     qpat_assum `2 ** 254 = _` (fn th => REWRITE_TAC[th]) >>
     asm_rewrite_tac[LT_ADD_RCANCEL, LT_MULT_LCANCEL, LE_MULT_LCANCEL,
                     LESS_EQ_IFF_LESS_SUC] >> simp[]) >>
  `n <= venomLayout$ceil32 n` by irule ceil32_ge >>
  eq_tac >> strip_tac
  >- (irule LESS_EQ_TRANS >> qexists_tac `venomLayout$ceil32 n` >> fs[]) >>
  qpat_x_assum `_ <=> _` (fn th => PURE_ONCE_REWRITE_TAC[th]) >>
  qpat_assum `2 ** 254 - _ - 32 = _` (fn th => REWRITE_TAC[th]) >>
  irule ceil32_le_multiple >> fs[]
QED

Theorem o2_plan_fmp_room_check_endpoints:
  o2_plan_fmp_room_check (cplan : context_plan) <=>
  cplan.cp_max_static_eom <= 2 ** 254 - o2_dynamic_fmp_reserve - 32 /\
  cplan.cp_initial_fmp <= 2 ** 254 - o2_dynamic_fmp_reserve - 32
Proof
  PURE_REWRITE_TAC [o2_plan_fmp_room_check_def, initial_fmp_value_def,
                    o2_fmp_reserve_rounded_bound, MAX_LE] >> REFL_TAC
QED

Theorem o2_initial_fmp_margin_from_checks:
  o2_inliner_fmp_room_check C /\ o2_plan_fmp_room_check (cplan : context_plan) ==>
  w2n (n2w (MAX (initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom)
               (unit_alloca_budget (reachable_ctx C) +
                32 * ctx_dload_count (reachable_ctx C))) : bytes32) +
    o2_dynamic_fmp_reserve < 2 ** 254
Proof
  PURE_REWRITE_TAC [o2_inliner_fmp_room_check_def, o2_plan_fmp_room_check_def,
                    o2_dynamic_fmp_reserve_def] >>
  ONCE_REWRITE_TAC[CONJ_COMM] >>
  ACCEPT_TAC (Q.INST
    [`plan_fmp` |-> `initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom`,
     `static_budget` |-> `unit_alloca_budget (reachable_ctx C) +
                          32 * ctx_dload_count (reachable_ctx C)`]
    inl_initial_fmp_max_seed_margin)
QED
