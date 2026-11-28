(* The legacy invariant allocates every assignable bare global. *)
Theory bodySingletonAllocationGuards
Ancestors
  bodyExprPreFacts exprBodyPreProps exprSimHypsDefs loweringShapeSource bodySim
  vyperTypeInvariants vyperAST vyperSubscriptOverlap[qualified]
  finite_map option pair

Theorem expr_sim_inv_bare_global_allocated:
  expr_sim_inv cenv cx env es /\
  IS_SOME (FLOOKUP env.bare_globals (src,id)) /\
  (~cx_const_name cx (src,id) \/
   IS_SOME (FLOOKUP env.bare_global_assignable (src,id))) ==>
  IS_SOME (FLOOKUP cenv.ce_module_vars (src,id))
Proof
  simp[expr_sim_inv_split_def, IS_SOME_EXISTS] >> metis_tac[]
QED

Theorem expr_sim_inv_assignable_global_allocated:
  expr_sim_inv cenv cx env es /\
  IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
  IS_SOME (FLOOKUP cenv.ce_module_vars key)
Proof
  PairCases_on `key` >> strip_tac >>
  `env_context_consistent env cx` by
    (imp_res_tac (iffLR expr_sim_inv_split_def) >>
     drule expr_sim_inv_mods_env >> simp[env_consistent_def]) >>
  `IS_SOME (FLOOKUP env.bare_globals (key0,key1))` by
    (qpat_x_assum `env_context_consistent _ _`
       (strip_assume_tac o REWRITE_RULE [env_context_consistent_def]) >>
     qpat_x_assum `!src id ty. FLOOKUP env.bare_global_assignable (src,id) = SOME ty ==> _`
       (qspecl_then [`key0`, `key1`] mp_tac) >>
     Cases_on `FLOOKUP env.bare_global_assignable (key0,key1)` >> gvs[] >>
     metis_tac[IS_SOME_EXISTS]) >>
  metis_tac[expr_sim_inv_bare_global_allocated]
QED

Theorem expr_sim_inv_unallocated_root_const:
  expr_sim_inv cenv cx env es ==>
  !e. unallocated_bare_global_root cenv env e ==> const_name_root cx e
Proof
  strip_tac >> Cases >>
  simp[unallocated_bare_global_root_def, const_name_root_def]
  >- (rename1 `cx_const_name cx key` >> PairCases_on `key` >>
      CCONTR_TAC >> gvs[] >>
      `IS_SOME (FLOOKUP cenv.ce_module_vars (key0,key1))` by
        metis_tac[expr_sim_inv_bare_global_allocated] >> gvs[]) >>
  qx_gen_tac `key` >> disch_tac >> disj2_tac >>
  Cases_on `FLOOKUP env.bare_global_assignable key` >> simp[] >>
  `IS_SOME (FLOOKUP env.bare_global_assignable key)` by simp[] >>
  drule_all expr_sim_inv_assignable_global_allocated >> simp[]
QED

Theorem legacy_stmt_allocation_guards:
  cenv.ce_modules = [(NONE,cx_tops cx)] /\
  expr_sim_inv cenv cx env es /\ stmt_exprs_ok cenv s ==>
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) s /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
             (vyperSubscriptOverlap$accesses_stmt s) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP cenv.ce_module_vars key))
Proof
  strip_tac >> conj_tac
  >- (drule stmt_exprs_ok_module_const_name_free >>
      simp[const_name_root_mods_singleton] >>
      drule expr_sim_inv_unallocated_root_const >>
      metis_tac[CONJUNCT1 supported_stmt_expr_exists_mono]) >>
  metis_tac[expr_sim_inv_assignable_global_allocated]
QED
Theorem singleton_stmts_no_unallocated_globals:
  cenv.ce_modules = [(NONE,cx_tops cx)] /\
  expr_sim_inv cenv cx env es /\ stmts_exprs_ok cenv ss ==>
  ~supported_stmts_expr_exists (unallocated_bare_global_root cenv env) ss
Proof
  strip_tac >>
  `~supported_stmts_expr_exists (const_name_root cx) ss` by
    (qpat_x_assum `stmts_exprs_ok _ _` mp_tac >>
     simp[stmts_exprs_ok_thm] >> strip_tac >>
     fs[const_name_root_mods_singleton]) >>
  `!e. unallocated_bare_global_root cenv env e ==> const_name_root cx e` by
    (drule expr_sim_inv_unallocated_root_const >> simp[]) >>
  metis_tac[supported_stmt_expr_exists_mono]
QED
