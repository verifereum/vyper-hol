(* Source cuts for linked Append: support uses the main module, while
   allocation and type information use the active compile environment. *)
Theory bodyAppendMainSource
Ancestors
  bodyExprPreFacts bodyAppendStorageFacts bodyInvCodeProps bodyInvMetadataProps
  bodyPlaceWriteRootReadyMods targetPlaceSim targetPlaceLive targetPlaceSimCasesBase popTargetPre
  supportedStmtTraverse supportedExprTraverse supportedExprs supportedStmts
  allocLimits allocLimitsProps exprSimHypsDefs bodySim bodyCallSupport
  vyperSubscriptOverlap vyperTypeCallGraph vyperTypeCallStackSoundness
  vyperTypeInvariants vyperTypeSystem list finite_map

Theorem append_main_rhs_pre:
  contract_inv mods exps ctx cenv cx /\
  supported_stmt (main_module mods) bindings (Append t e) /\
  type_stmt env ret_ty (Append t e) = SOME env' /\ stmt_exprs_ok cenv (Append t e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (Append t e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target) (Append t e) ==>
     EXISTS (occurs_abi_decode_target target o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (Append t e)) ==>
  !s. expr_sim_inv_mods mods cenv cx env s ==> expr_body_pre_mods mods cenv cx env e s
Proof
  strip_tac >> gen_tac >> strip_tac >>
  drule_then strip_assume_tac append_typing_target >>
  `supported_expr (main_module mods) e` by
    fs[Once supported_stmt_def, supported_expr_def] >>
  drule_all_then strip_assume_tac supported_expr_body_calls_mods >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_then assume_tac contract_inv_type_env >>
  `call_evaluation_safe cx (int_calls_expr e)` by
    (fs[int_calls_stmt_def] >> metis_tac[call_evaluation_safe_append_right]) >>
  irule stmt_expr_body_pre_mods >>
  fs[stmt_exprs_ok_def, supported_stmt_expr_exists_def, alloc_limits_stmt_def] >>
  drule_then assume_tac (cj 1 alloc_limits_expr_exists) >>
  drule_then assume_tac alloc_limits_expr_not_extcode >>
  simp[DE_MORGAN_THM, LEFT_AND_OVER_OR, supported_expr_exists_disj] >>
  qexists_tac `[]` >> simp[]
QED

Theorem append_main_target_pre:
  (contract_inv mods exps ctx cenv cx /\ module_body_inv mods cenv.ce_module tops cenv cx) /\
  supported_stmt (main_module mods) bindings (Append t e) /\
  expr_sim_inv_mods mods cenv cx env es /\ type_stmt env ret_ty (Append t e) = SOME env' /\
  stmt_exprs_ok cenv (Append t e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (Append t e) /\
  (!key. MEM (WriteAcc (StateRef key)) (accesses_stmt (Append t e)) /\
       IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
       IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target) (Append t e) ==>
    EXISTS (occurs_abi_decode_target target o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (Append t e)) ==>
  target_pre_mods mods cenv cx env t es
Proof
  strip_tac >> drule_then strip_assume_tac append_typing_target >>
  rename1 `type_place_target env t = SOME (Type (ArrayT elem (Dynamic cap)))` >>
  `~immutable_root cx t` by
    (strip_tac >>
     mp_tac (Q.INST [`s` |-> `Append t e`, `bt` |-> `t`]
       place_write_immutable_root_ready_mods) >>
     simp[] >> strip_tac >>
     fs[stmt_exprs_ok_def, alloc_limits_stmt_def, target_in_immutables_root] >>
     metis_tac[]) >>
  simp[target_pre_mods_def] >>
  drule_all_then (assume_tac o cj 1) supported_stmts_main_calls_mods >>
  `EVERY (source_body_call_supported cx) (int_calls_stmt (Append t e))` by
    (first_assum (drule_then drule) >> simp[]) >>
  drule_then assume_tac supported_stmt_body_safe >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_then assume_tac contract_inv_type_env >>
  suspend "indices"
QED

Resume append_main_target_pre[indices]:
  `alloc_limits_target cenv t` by fs[stmt_exprs_ok_def, alloc_limits_stmt_def] >>
  `EVERY byte_widths_expr (target_indices t)` by
    (drule_then assume_tac alloc_limits_target_indices_not_extcode >>
     simp[EVERY_MEM] >> qx_gen_tac `ix` >> strip_tac >>
     `~is_extcode ix` by fs[EVERY_MEM] >> CCONTR_TAC >>
     `supported_expr_exists (\x. ~is_extcode x /\ ~byte_widths_expr x) ix` by
       (irule supported_expr_exists_root >> simp[]) >>
     fs[stmt_exprs_ok_def, supported_stmt_expr_exists_def,
        supported_target_exists_indices, EXISTS_MEM] >> metis_tac[]) >>
  `byte_widths_target t ==>
   !ix st. MEM ix (target_indices t) /\ expr_sim_inv_mods mods cenv cx env st ==>
       expr_body_pre_mods mods cenv cx env ix st` by
    (strip_tac >>
     qspecl_then [`t`,`Type (ArrayT elem (Dynamic cap))`,`mods`,`cenv`,`cx`,`env`]
       match_mp_tac target_indices_pre_of_body_mods >>
     fs[body_stmt_safe_def, int_calls_stmt_def, EVERY_APPEND, supported_stmt_expr_exists_def] >>
     drule_then assume_tac stmt_exprs_ok_module_const_name_free >>
     fs[supported_stmt_expr_exists_def] >>
     metis_tac[call_evaluation_safe_append_left]) >>
  (* Fold the index widths and readiness together.  The callback needs
     the width check for the entire target, including the last index. *)
  `!bt. alloc_limits_target cenv bt /\
        EVERY byte_widths_expr (target_indices bt) /\
        (byte_widths_target bt ==>
         !ix st. MEM ix (target_indices bt) /\ expr_sim_inv_mods mods cenv cx env st ==>
                 expr_body_pre_mods mods cenv cx env ix st) ==>
        byte_widths_target bt /\ target_indices_pre_mods mods cenv cx env bt` by
    (POP_ASSUM_LIST kall_tac >> recInduct base_assignment_target_induct >>
     simp[byte_widths_expr_def, target_indices_pre_mods_def, target_indices_def,
          alloc_limits_expr_def] >> rpt strip_tac >> FAIL_TAC "inspect fold") >>
  first_x_assum (qspec_then `t` mp_tac) >> simp[]
QED
Finalise append_main_target_pre
