Theory o2FmpRoomCheckDefs
Ancestors
  vyperCompiler lowerDloadDefs fcgReachableContext stackPlanTypes venomLayout
  arithmetic list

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
