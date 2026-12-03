Theory allocaBudgetMonotone
Ancestors
  allocaFrontierBound allocaBudgetProps venomExecSemantics venomState
  venomInst finite_map list pred_set arithmetic

Theorem actual_alloca_frontier_member_preserved:
  MEM ins (fn_insts fn) /\ ins.inst_opcode = ALLOCA /\
  step_inst_base ins s = OK t /\ alloca_frontier_inv ctx fn site s ==>
  alloca_frontier_inv ctx fn site' t
Proof
  rpt strip_tac >> drule_all step_inst_base_alloca_effect >>
  Cases_on `ins.inst_id IN FDOM s.vs_allocas` >> simp[] >> strip_tac
  >- (`remaining_alloca_budget (fn_insts fn) t =
       remaining_alloca_budget (fn_insts fn) s` by
        (irule remaining_alloca_budget_domain_cong >> simp[]) >>
      gvs[alloca_frontier_inv_def]) >>
  drule_all remaining_alloca_budget_member_debit >> strip_tac >>
  gvs[alloca_frontier_inv_def] >> decide_tac
QED
