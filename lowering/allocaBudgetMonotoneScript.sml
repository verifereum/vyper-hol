Theory allocaBudgetMonotone
Ancestors
  allocaFrontierBound allocaBudgetProps venomExecSemantics venomState
  venomInst finite_map list pred_set arithmetic

Theorem actual_alloca_frontier_member_preserved:
  MEM ins (fn_insts fn) /\ ins.inst_opcode = ALLOCA /\
  step_inst_base ins s = OK t /\ alloca_frontier_inv ctx fn site s ==>
  alloca_frontier_inv ctx fn site' t
Proof
  rpt strip_tac >>
  `t.vs_alloca_next + remaining_alloca_budget (fn_insts fn) t <=
   s.vs_alloca_next + remaining_alloca_budget (fn_insts fn) s` by
    (irule step_inst_base_alloca_budget_le >> qexists `ins` >> simp[]) >>
  fs[alloca_frontier_inv_def] >> decide_tac
QED
