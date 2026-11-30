(* For-only typing and support projections for the full body proof. *)
Theory bodyFullForFacts
Ancestors
  vyperTypeSystem supportedStmts finite_map list
  exprSimHypsDefs supportedStmtTraverse vyperSubscriptOverlap[qualified]
  bodySim bodySingletonStmtGuards vyperTypeInvariants option pair

val _ = Parse.hide "body";

Theorem type_stmt_for_projection:
  type_stmt env ret_ty (For id typ it n body) = SOME env' ==>
  env' = env /\
  assignable_type env.type_defs typ /\
  well_typed_iterator env typ it /\
  id NOTIN FDOM env.var_types /\
  iterator_unmodified it body /\
  IS_SOME (type_stmts (extend_local env id typ F) ret_ty body)
Proof
  simp[Once type_stmt_def] >> IF_CASES_TAC >> gvs[]
QED

Theorem supported_stmt_for_projection:
  supported_stmt tops bindings (For id typ it n body) ==>
  supported_iterator tops typ it n
Proof
  simp[Once supported_stmt_def]
QED

(* Declaring the loop variable leaves bare globals and their allocation
   table unchanged. The For traversal includes the entire body. *)
Theorem for_body_allocation_guards:
  bc.ce_module_vars = cenv.ce_module_vars /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (For id typ it n body) /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
              (vyperSubscriptOverlap$accesses_stmt (For id typ it n body)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP cenv.ce_module_vars key)) ==>
  ~supported_stmts_expr_exists
    (unallocated_bare_global_root bc (extend_local env id typ F)) body /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
              (vyperSubscriptOverlap$accesses_stmts body) /\
         IS_SOME (FLOOKUP (extend_local env id typ F).bare_global_assignable key) ==>
         IS_SOME (FLOOKUP bc.ce_module_vars key))
Proof
  strip_tac >>
  `unallocated_bare_global_root bc (extend_local env id typ F) =
    unallocated_bare_global_root cenv env` by
    (simp[FUN_EQ_THM] >> Cases >>
     simp[unallocated_bare_global_root_def, extend_local_def]) >>
  fs[supported_stmt_expr_exists_def, vyperSubscriptOverlapTheory.accesses_stmt_def,
     extend_local_def] >> metis_tac[]
QED

(* Single-file prefix callers get both guards from their stronger invariant. *)
Theorem singleton_for_allocation_guards:
  body_inv tops ctx cenv cx /\ expr_sim_inv cenv cx env es /\
  supported_stmt tops bindings (For id typ it n body) /\
  type_stmt env ret (For id typ it n body) = SOME env' /\
  stmt_exprs_ok cenv (For id typ it n body) ==>
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (For id typ it n body) /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
              (vyperSubscriptOverlap$accesses_stmt (For id typ it n body)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP cenv.ce_module_vars key))
Proof
  strip_tac >> conj_tac
  >- drule_all_then (ACCEPT_TAC o CONJUNCT1) singleton_stmt_expr_guards >>
  Cases >> rename1 `IS_SOME (FLOOKUP env.bare_global_assignable (src,name))` >>
  simp[IS_SOME_EXISTS] >> rpt strip_tac >>
  qpat_assum `expr_sim_inv _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_sim_inv_split_def]) >>
  qpat_assum `expr_sim_inv_mods _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE
      [expr_sim_inv_mods_def, env_consistent_def, env_context_consistent_def]) >>
  qpat_assum `!src id ty. FLOOKUP env.bare_global_assignable _ = SOME ty ==> _`
    (drule_then strip_assume_tac) >>
  qpat_assum `!src id ty. FLOOKUP env.bare_globals (src,id) = SOME ty /\
       (~cx_const_name cx (src,id) \/ _) ==> _` (drule_then mp_tac) >>
  qpat_assum `FLOOKUP env.bare_global_assignable (src,name) = SOME _`
    (fn assigned => simp[NoAsms, assigned, IS_SOME_EXISTS])
QED
