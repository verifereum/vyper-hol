Theory o2FmpRoomChecks
Ancestors
  o2FmpRoomCheckDefs vyperCompiler lowerDloadDefs fcgReachableContext
  venomInst list arithmetic

Triviality inl_static_alloca_sum_bound:
  !insts.
    EVERY (\i. alloca_size i < 2 ** 64) insts ==>
    SUM (MAP alloca_size insts) <= LENGTH insts * 2 ** 64
Proof
  Induct >> simp[MULT_CLAUSES] >> rpt strip_tac >>
  res_tac >> fs[] >> decide_tac
QED

Triviality inl_static_budget_count_bound:
  (!i. MEM i (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions)) /\
       i.inst_opcode = ALLOCA ==> alloca_size i < 2 ** 64) /\
  LENGTH (FILTER (\i. i.inst_opcode = ALLOCA)
                (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions))) < 2 ** 90 /\
  LENGTH (FILTER (\i. i.inst_opcode = INVOKE)
                (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions))) < 2 ** 90 /\
  ctx_dload_count C < 2 ** 90 ==>
  unit_alloca_budget (reachable_ctx C) + 32 * ctx_dload_count C <=
    2 ** 244 + 2 ** 95
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `insts = FLAT (MAP fn_insts (reachable_ctx C).ctx_functions)` >>
  qabbrev_tac `allocs = FILTER (\i. i.inst_opcode = ALLOCA) insts` >>
  qabbrev_tac `calls = FILTER (\i. i.inst_opcode = INVOKE) insts` >>
  `SUM (MAP alloca_size allocs) <= 2 ** 90 * 2 ** 64` by
    (irule LESS_EQ_TRANS >>
     qexists_tac `LENGTH allocs * 2 ** 64` >>
     conj_tac >- (irule inl_static_alloca_sum_bound >>
                  simp[EVERY_MEM, Abbr `allocs`, MEM_FILTER] >> metis_tac[]) >>
     irule LESS_MONO_MULT2 >> fs[Abbr `allocs`] >> decide_tac) >>
  `(1 + LENGTH calls) * SUM (MAP alloca_size allocs) <=
     2 ** 90 * (2 ** 90 * 2 ** 64)` by
    (irule LESS_MONO_MULT2 >> fs[Abbr `calls`] >> decide_tac) >>
  `unit_alloca_budget (reachable_ctx C) =
    (1 + LENGTH calls) * SUM (MAP alloca_size allocs)` by
    simp[unit_alloca_budget_def, LET_THM, Abbr `calls`, Abbr `allocs`, Abbr `insts`] >>
  fs[] >> decide_tac
QED

Theorem inl_static_budget_count_margin:
  (!i. MEM i (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions)) /\
       i.inst_opcode = ALLOCA ==> alloca_size i < 2 ** 64) /\
  LENGTH (FILTER (\i. i.inst_opcode = ALLOCA)
                (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions))) < 2 ** 90 /\
  LENGTH (FILTER (\i. i.inst_opcode = INVOKE)
                (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions))) < 2 ** 90 /\
  ctx_dload_count C < 2 ** 90 ==>
  o2_inliner_fmp_room_check C
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_static_budget_count_bound >> strip_tac >>
  fs[o2_inliner_fmp_room_check_def, o2_dynamic_fmp_reserve_def] >>
  decide_tac
QED

Theorem o2_deploy_inliner_fmp_room_check_exclusion:
  LENGTH runtime_bc + immutables_len < 2 ** 65 /\
  (!i. MEM i (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions)) /\
       i.inst_opcode = ALLOCA ==> alloca_size i < 2 ** 64) /\
  LENGTH (FILTER (\i. i.inst_opcode = ALLOCA)
                (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions))) < 2 ** 90 /\
  LENGTH (FILTER (\i. i.inst_opcode = INVOKE)
                (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions))) < 2 ** 90 /\
  ctx_dload_count C < 2 ** 90 ==>
  o2_deploy_inliner_fmp_room_check runtime_bc immutables_len C
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_static_budget_count_bound >> strip_tac >>
  fs[o2_deploy_inliner_fmp_room_check_def, o2_dynamic_fmp_reserve_def] >>
  decide_tac
QED
