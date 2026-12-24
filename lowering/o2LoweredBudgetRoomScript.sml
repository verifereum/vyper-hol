Theory o2LoweredBudgetRoom
Ancestors
  arithmetic list combinatorics venomInst vyperCompiler

Theorem o2_lowered_budget_room_exclusion:
  insts = FLAT (MAP fn_insts ctx.ctx_functions) /\
  LENGTH (FILTER (\i. i.inst_opcode = ALLOCA) insts) < 2 ** 90 /\
  LENGTH (FILTER (\i. i.inst_opcode = INVOKE) insts) < 2 ** 90 /\
  LENGTH (FILTER (\i. i.inst_opcode = DLOAD) insts) < 2 ** 90 /\
  (!i. MEM i insts /\ i.inst_opcode = ALLOCA ==> alloca_size i < 2 ** 65) /\
  r < 2 ** 128 ==>
  r + unit_alloca_budget ctx +
    32 * LENGTH (FILTER (\i. i.inst_opcode = DLOAD) insts) +
    2 ** 128 < 2 ** 254
Proof
  strip_tac >>
  qabbrev_tac `allocs = FILTER (\i. i.inst_opcode = ALLOCA) insts` >>
  qabbrev_tac `calls = FILTER (\i. i.inst_opcode = INVOKE) insts` >>
  `SUM (MAP alloca_size allocs) <= 2 ** 65 * LENGTH allocs` by
    (ONCE_REWRITE_TAC[GSYM SUM_MAP_K] >> irule SUM_MAP_LE >>
     rw[EVERY_MEM, Abbr `allocs`, MEM_FILTER] >> res_tac >> fs[] >> decide_tac) >>
  `SUM (MAP alloca_size allocs) <= 2 ** 65 * 2 ** 90` by
    (irule LESS_EQ_TRANS >> qexists_tac `2 ** 65 * LENGTH allocs` >>
     asm_rewrite_tac[] >> irule LESS_MONO_MULT2 >> fs[] >> decide_tac) >>
  `unit_alloca_budget ctx = (1 + LENGTH calls) * SUM (MAP alloca_size allocs)` by
    simp[unit_alloca_budget_def, LET_THM, Abbr `calls`, Abbr `allocs`] >>
  `unit_alloca_budget ctx <= 2 ** 90 * (2 ** 65 * 2 ** 90)` by
    (asm_rewrite_tac[] >> irule LESS_MONO_MULT2 >> fs[] >> decide_tac) >>
  qpat_x_assum `unit_alloca_budget ctx = _` kall_tac >>
  qpat_x_assum `insts = _` kall_tac >>
  fs[] >> decide_tac
QED
