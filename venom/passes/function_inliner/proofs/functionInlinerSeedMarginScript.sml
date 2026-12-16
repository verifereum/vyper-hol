Theory functionInlinerSeedMargin
Ancestors
  vyperCompiler lowerDloadDefs functionInlinerDecodeHeadroom
  functionInlinerContract venomInst venomState list arithmetic words

Triviality inl_static_alloca_sum_bound:
  !insts.
    EVERY (\i. alloca_size i < 2 ** 64) insts ==>
    SUM (MAP alloca_size insts) <= LENGTH insts * 2 ** 64
Proof
  Induct >> simp[MULT_CLAUSES] >> rpt strip_tac >>
  res_tac >> fs[] >> decide_tac
QED

Theorem inl_static_budget_count_bound:
  (!i. MEM i (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions)) /\
       i.inst_opcode = ALLOCA ==> alloca_size i < 2 ** 64) /\
  LENGTH (FILTER (\i. i.inst_opcode = ALLOCA)
                (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions))) < 2 ** 90 /\
  LENGTH (FILTER (\i. i.inst_opcode = INVOKE)
                (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions))) < 2 ** 90 /\
  ctx_dload_count (reachable_ctx C) < 2 ** 90 ==>
  unit_alloca_budget (reachable_ctx C) + 32 * ctx_dload_count (reachable_ctx C) <=
    2 ** 244 + 2 ** 95
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `insts = FLAT (MAP fn_insts (reachable_ctx C).ctx_functions)` >>
  qabbrev_tac `allocs = FILTER (\i. i.inst_opcode = ALLOCA) insts` >>
  qabbrev_tac `calls = FILTER (\i. i.inst_opcode = INVOKE) insts` >>
  qabbrev_tac `loads = ctx_dload_count (reachable_ctx C)` >>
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
  `loads < 2 ** 90` by fs[Abbr `loads`] >>
  fs[] >> decide_tac
QED

Theorem inl_static_budget_count_margin:
  (!i. MEM i (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions)) /\
       i.inst_opcode = ALLOCA ==> alloca_size i < 2 ** 64) /\
  LENGTH (FILTER (\i. i.inst_opcode = ALLOCA)
                (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions))) < 2 ** 90 /\
  LENGTH (FILTER (\i. i.inst_opcode = INVOKE)
                (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions))) < 2 ** 90 /\
  ctx_dload_count (reachable_ctx C) < 2 ** 90 ==>
  unit_alloca_budget (reachable_ctx C) + 32 * ctx_dload_count (reachable_ctx C) +
    (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254
Proof
  strip_tac >> drule_all inl_static_budget_count_bound >> strip_tac >>
  fs[] >> decide_tac
QED

Theorem inl_decoder_room_from_seed_margin:
  (seed:num) + (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254 /\
  ncompleted <= 2 ** 64 /\ completed_growth <= ncompleted * 2 ** 64 /\
  pending_extend <= 2 ** 128 /\
  fmp_end <= seed + completed_growth + pending_extend ==>
  fmp_end < 2 ** 254
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `ncompleted * 2 ** 64 <= 2 ** 64 * 2 ** 64` by
    (irule LESS_MONO_MULT2 >> simp[]) >>
  decide_tac
QED

Theorem inl_initial_fmp_max_seed_margin:
  (plan_fmp:num) + (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254 /\
  static_budget + (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254 ==>
  w2n (n2w (MAX plan_fmp static_budget) : bytes32) +
    (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254
Proof
  strip_tac >>
  qabbrev_tac `seed_top = MAX plan_fmp static_budget` >>
  `seed_top + (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254` by
    (simp[Abbr `seed_top`, MAX_DEF] >> IF_CASES_TAC >> fs[]) >>
  `seed_top < dimword (:256)` by (fs[dimword_def] >> decide_tac) >>
  fs[w2n_n2w]
QED

Theorem inl_decode_span_room_from_seed_margin:
  (seed:num) + (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254 /\
  ncompleted <= 2 ** 64 /\ completed_growth <= ncompleted * 2 ** 64 /\
  pending_extend <= 2 ** 128 /\
  w2n t.vs_fmp <= seed + completed_growth + pending_extend /\
  c + z <= w2n t.vs_fmp ==>
  inl_decode_span_room b c z
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `c + z <= seed + completed_growth + pending_extend` by decide_tac >>
  mp_tac (Q.INST [`fmp_end` |-> `c + z`]
    inl_decoder_room_from_seed_margin) >>
  asm_rewrite_tac[] >>
  metis_tac[inl_decode_span_room_small]
QED
