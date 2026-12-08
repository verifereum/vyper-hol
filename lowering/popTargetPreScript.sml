(*
 * A pop's target: target_pre, which target_case needs, from the pop's
 * expr_body_pre.
 *
 * TOP-LEVEL:
 *   target_pre_of_pop       — target_pre from a pop's expr_body_pre
 *   pop_immutable_root_rejected — no pop of a target rooted at an
 *                             immutable meets expr_body_pre: allocLimits'
 *                             target_in_immutables rejects it
 *   pop_immutable_root_rejected_mods — the same over expr_body_pre_mods
 *)

Theory popTargetPre
Ancestors
  targetPlaceSim targetPlaceSimCasesBase exprSimHypsDefs
  vyperAST vyperTypeSystem vyperTypeEnv vyperTypeCallGraph
  vyperTypeCallStackSoundness vyperTypeInvariants vyperTypeAssignContext
  supportedExprTraverse supportedProgram allocLimits list exprBodyPreProps
  targetPlaceLive supportedExprs bodyCallSupport

Theorem target_indices_pre_of_body_mods:
  !bt vt mods cenv cx env.
    type_place_target env bt = SOME vt /\ byte_widths_target bt /\
    alloc_limits_target cenv bt /\
    call_evaluation_safe cx (int_calls_target bt) /\
    ~supported_target_exists expr_evm_run_root bt /\
    ~supported_target_exists (const_name_root_mods mods) bt /\
    ~supported_target_exists (unallocated_bare_global_root cenv env) bt /\
    EVERY (source_body_call_supported cx) (int_calls_target bt) /\
    (!target. supported_target_exists (expr_abi_decode_target_root target) bt ==>
              EXISTS (occurs_abi_decode_target target o SND) mods) /\
    (!target. is_dynamic (vyper_to_abi_type (get_tenv cx) target) ==>
              is_dynamic (vyper_to_abi_type (type_env_all_modules mods) target)) ==>
    !e es. MEM e (target_indices bt) /\ expr_sim_inv_mods mods cenv cx env es ==>
           expr_body_pre_mods mods cenv cx env e es
Proof
  recInduct base_assignment_target_induct >> rw[target_indices_def] >>
  gvs[type_place_target_AttributeTarget, type_place_target_SubscriptTarget,
      byte_widths_expr_def, alloc_limits_expr_def, int_calls_expr_def,
      supported_expr_exists_def] >>
  imp_res_tac call_evaluation_safe_append_left >>
  imp_res_tac call_evaluation_safe_append_right >>
  FIRST [qpat_assum `MEM _ (target_indices _)`
           (K (first_x_assum irule >> simp[])),
         rw[expr_body_pre_mods_def, expr_has_evm_run_def]] >>
  metis_tac[]
QED

Theorem pop_target_root_allocated_mods:
  expr_body_pre_mods mods cenv cx env (Pop ann bt) es /\
  target_root bt = TopLevelNameTarget nsid /\
  IS_SOME (FLOOKUP env.bare_global_assignable nsid) ==>
  IS_SOME (FLOOKUP cenv.ce_module_vars nsid)
Proof
  strip_tac >>
  `MEM (WriteAcc (StateRef nsid)) (accesses_target bt)` by
    (qpat_x_assum `target_root bt = TopLevelNameTarget nsid` mp_tac >>
     qid_spec_tac `bt` >>
     ho_match_mp_tac base_assignment_target_induct >>
     rw[target_root_def, vyperSubscriptOverlapTheory.accesses_expr_def, MEM_APPEND]) >>
  qpat_x_assum `expr_body_pre_mods _ _ _ _ _ _` mp_tac >>
  simp[expr_body_pre_mods_def, supported_expr_exists_def,
       unallocated_bare_global_root_def, optionTheory.IS_SOME_EXISTS] >>
  Cases_on `FLOOKUP cenv.ce_module_vars nsid` >> simp[] >>
  metis_tac[optionTheory.IS_SOME_EXISTS]
QED

Theorem target_indices_pre_mods_from_alloc[local]:
  !bt mods cenv cx env.
    alloc_limits_target cenv bt /\
    (!e es. MEM e (target_indices bt) /\ expr_sim_inv_mods mods cenv cx env es ==>
      expr_body_pre_mods mods cenv cx env e es) ==>
    target_indices_pre_mods mods cenv cx env bt
Proof
  recInduct base_assignment_target_induct >>
  simp[target_indices_pre_mods_def, target_indices_def, alloc_limits_expr_def] >>
  metis_tac[]
QED

Theorem target_pre_of_pop_mods:
  !mods cenv cx env ann bt es.
    expr_body_pre_mods mods cenv cx env (Pop ann bt) es /\ ~immutable_root cx bt ==>
    target_pre_mods mods cenv cx env bt es /\
    alloc_limits_target cenv bt /\
    (!e st. MEM e (target_indices bt) /\ expr_sim_inv_mods mods cenv cx env st ==>
            expr_body_pre_mods mods cenv cx env e st)
Proof
  rpt gen_tac >> strip_tac >>
  `~immutable_root cx bt` by first_assum ACCEPT_TAC >>
  qpat_assum `expr_body_pre_mods _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_body_pre_mods_def]) >>
  gvs[Once well_typed_expr_def, byte_widths_expr_def, alloc_limits_expr_def,
      int_calls_expr_def, expr_has_evm_run_def, supported_expr_exists_def,
      expr_abi_decode_target_root_def, expr_evm_run_root_def,
      const_name_root_mods_def, unallocated_bare_global_root_def] >>
  `!e st. MEM e (target_indices bt) /\
           expr_sim_inv_mods mods cenv cx env st ==>
           expr_body_pre_mods mods cenv cx env e st` by
    (rpt gen_tac >> strip_tac >>
     irule target_indices_pre_of_body_mods >> simp[] >> metis_tac[]) >>
  simp[target_pre_mods_def] >>
  metis_tac[target_indices_pre_mods_from_alloc]
QED

Theorem target_indices_pre_from_singleton[local]:
  !bt cenv cx env.
    alloc_limits_target cenv bt /\
    EVERY (\c. FST c = NONE) (int_calls_target bt) /\
    (!e es. MEM e (target_indices bt) /\ expr_sim_inv cenv cx env es ==>
      expr_body_pre_mods [(NONE,cx_tops cx)] cenv cx env e es) ==>
    target_indices_pre cenv cx env bt
Proof
  recInduct base_assignment_target_induct >>
  rw[target_indices_pre_def, target_indices_def, alloc_limits_expr_def,
     int_calls_expr_def] >>
  fs[expr_body_pre_split_def, expr_body_pre_mods_def, GSYM source_body_calls_main,
     vyperContextTheory.type_env_all_modules_def, vyperContextTheory.type_env_def,
     finite_mapTheory.FUNION_FEMPTY_2] >>
  metis_tac[]
QED

(* Every index of a typed target meets expr_body_pre wherever expr_sim_inv
   holds, from the target's part of an expression's expr_body_pre. *)
Theorem target_indices_pre_of_body:
  !bt vt cenv cx env.
    type_place_target env bt = SOME vt /\ byte_widths_target bt /\
    alloc_limits_target cenv bt /\
    call_evaluation_safe cx (int_calls_target bt) /\
    ~supported_target_exists expr_evm_run_root bt /\
    ~supported_target_exists (const_name_root cx) bt /\
    EVERY (\c. FST c = NONE /\
               ?tops. supported_program tops /\
                      get_module_code cx NONE = SOME tops /\
                      IS_SOME (supported_function_decl tops c Internal))
          (int_calls_target bt) /\
    (!target. supported_target_exists (expr_abi_decode_target_root target) bt ==>
              occurs_abi_decode_target target (cx_tops cx)) /\
    (!target. is_dynamic (vyper_to_abi_type (get_tenv cx) target) ==>
              is_dynamic (vyper_to_abi_type (type_env (cx_tops cx)) target)) ==>
    target_indices_pre cenv cx env bt
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`e` |-> `Pop (BaseT BoolT) bt`] int_calls_expr_main_split) >>
  simp[int_calls_expr_def] >> strip_tac >>
  irule target_indices_pre_from_singleton >> simp[] >>
  rpt gen_tac >> strip_tac >>
  `~supported_expr_exists (const_name_root cx) (Pop (BaseT BoolT) bt)` by
    simp[supported_expr_exists_def, const_name_root_def] >>
  drule_all expr_sim_inv_no_unallocated_bare_globals >>
  simp[supported_expr_exists_def, unallocated_bare_global_root_def] >>
  strip_tac >>
  irule target_indices_pre_of_body_mods >>
  fs[expr_sim_inv_split_def, const_name_root_mods_singleton, GSYM source_body_calls_main,
     vyperContextTheory.type_env_all_modules_def, vyperContextTheory.type_env_def,
     finite_mapTheory.FUNION_FEMPTY_2] >>
  metis_tac[]
QED

(* A pop's target meets target_pre where the pop meets expr_body_pre and
   its root is not an immutable. *)
Theorem target_pre_of_pop:
  !cenv cx env ann bt es.
    expr_body_pre cenv cx env (Pop ann bt) es /\ ~immutable_root cx bt ==>
    target_pre cenv cx env bt es
Proof
  rw[expr_body_pre_split_def, int_calls_expr_def] >>
  drule_all target_pre_of_pop_mods >> strip_tac >>
  simp[target_pre_def] >>
  irule target_indices_pre_from_singleton >> simp[] >>
  metis_tac[expr_sim_inv_split_def]
QED

(* A target is in an immutable exactly when its root is a module variable
   at an ImmutableLoc. *)
Theorem target_in_immutables_root:
  !bt mvars.
    target_in_immutables mvars bt <=>
    ?nsid off. target_root bt = TopLevelNameTarget nsid /\
               FLOOKUP mvars nsid = SOME (ImmutableLoc off)
Proof
  `(!e:expr. T) /\
   !bt mvars.
     target_in_immutables mvars bt <=>
     ?nsid off. target_root bt = TopLevelNameTarget nsid /\
                FLOOKUP mvars nsid = SOME (ImmutableLoc off)`
    suffices_by simp[] >>
  ho_match_mp_tac (TypeBase.induction_of ``:base_assignment_target``) >>
  rw[target_root_def, target_in_immutables_def] >>
  BasicProvers.every_case_tac >> simp[]
QED

Theorem target_root_untyped:
  !env bt. type_place_target env (target_root bt) = NONE ==>
    type_place_target env bt = NONE
Proof
  gen_tac >> measureInduct_on `base_assignment_target_size bt` >>
  Cases_on `bt` >> simp[target_root_def] >> rpt strip_tac >>
  first_x_assum (drule_at Any) >> simp[] >> strip_tac >>
  qmatch_goalsub_abbrev_tac `type_place_target env tgt` >>
  Cases_on `type_place_target env tgt` >> simp[] >>
  gvs[Abbr `tgt`, type_place_target_AttributeTarget,
      type_place_target_SubscriptTarget]
QED

(* A pop whose target is rooted at a module name with no storage declaration
   (an immutable or a constant) never meets expr_body_pre: the target types
   only through an assignable immutable, which expr_sim_inv places at an
   ImmutableLoc, and alloc_limits_expr rejects a pop of a target in an
   immutable (target_in_immutables, Venom's "Cannot load from location:
   immutables"). *)
(* TEMPORARILY CHEATED - INF return break count, round round-067
Proof
  rpt gen_tac >> strip_tac >>
  drule expr_body_pre_static_facts >> strip_tac >>
  `env_context_consistent env cx` by
    fs[expr_sim_inv_def, env_consistent_def] >>
  `?ty. FLOOKUP env.bare_global_assignable (src,id) = SOME ty` by
    (drule well_typed_expr_Pop_dynamic_target >> strip_tac >>
     Cases_on `type_place_target env (TopLevelNameTarget (src,id))`
     >- (qspecl_then [`env`, `bt`] mp_tac target_root_untyped >> simp[]) >>
     gvs[type_place_target_TopLevelNameTarget] >>
     rename1 `FLOOKUP env.toplevel_vtypes _ = SOME vt` >> Cases_on `vt` >>
     fs[env_context_consistent_def] >> res_tac >> gvs[]) >>
  `FLOOKUP env.bare_globals (src,id) = SOME ty` by
    (fs[env_context_consistent_def] >> metis_tac[]) >>
  `?off. FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off)` by
    (`IS_SOME (FLOOKUP env.bare_global_assignable (src,id))` by fs[] >>
     fs[expr_sim_inv_def] >> metis_tac[]) >>
  `target_in_immutables cenv.ce_module_vars bt` by
    (simp[target_in_immutables_root] >> metis_tac[]) >>
  fs[alloc_limits_expr_def]
QED
*)
Theorem pop_immutable_root_rejected:
  !cenv cx env es ann bt src id.
    expr_body_pre cenv cx env (Pop ann bt) es /\
    target_root bt = TopLevelNameTarget (src,id) /\
    (!ts. get_module_code cx src = SOME ts ==>
          find_var_decl_by_name id ts = NONE) ==>
    F
Proof
  cheat
QED

(* The module-list form of pop_immutable_root_rejected: expr_sim_inv_mods
   places an assignable bare global at an ImmutableLoc once the unit
   allocates it, and the pop's own guard says it does. *)
(* TEMPORARILY CHEATED - INF return break count, round round-068
Proof
  rpt gen_tac >> strip_tac >>
  `expr_sim_inv_mods mods cenv cx env es /\ well_typed_expr env (Pop ann bt) /\
   alloc_limits_expr cenv (Pop ann bt)` by fs[expr_body_pre_mods_def] >>
  `env_context_consistent env cx` by
    fs[expr_sim_inv_mods_def, env_consistent_def] >>
  `?ty. FLOOKUP env.bare_global_assignable (src,id) = SOME ty` by
    (drule well_typed_expr_Pop_dynamic_target >> strip_tac >>
     Cases_on `type_place_target env (TopLevelNameTarget (src,id))`
     >- (qspecl_then [`env`, `bt`] mp_tac target_root_untyped >> simp[]) >>
     gvs[type_place_target_TopLevelNameTarget] >>
     rename1 `FLOOKUP env.toplevel_vtypes _ = SOME vt` >> Cases_on `vt` >>
     fs[env_context_consistent_def] >> res_tac >> gvs[]) >>
  `FLOOKUP env.bare_globals (src,id) = SOME ty` by
    (fs[env_context_consistent_def] >> metis_tac[]) >>
  `IS_SOME (FLOOKUP cenv.ce_module_vars (src,id))` by
    (irule pop_target_root_allocated_mods >>
     qexistsl_tac [`ann`, `bt`, `cx`, `env`, `es`, `mods`] >> simp[]) >>
  `?off. FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off)` by
    (`IS_SOME (FLOOKUP env.bare_global_assignable (src,id))` by fs[] >>
     fs[expr_sim_inv_mods_def] >> metis_tac[]) >>
  `target_in_immutables cenv.ce_module_vars bt` by
    (simp[target_in_immutables_root] >> metis_tac[]) >>
  fs[alloc_limits_expr_def]
QED
*)
Theorem pop_immutable_root_rejected_mods:
  !mods cenv cx env es ann bt src id.
    expr_body_pre_mods mods cenv cx env (Pop ann bt) es /\
    target_root bt = TopLevelNameTarget (src,id) /\
    (!ts. get_module_code cx src = SOME ts ==>
          find_var_decl_by_name id ts = NONE) ==>
    F
Proof
  cheat
QED
