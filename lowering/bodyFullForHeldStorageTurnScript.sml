Theory bodyFullForHeldStorageTurn
Ancestors
  compileUnit forIterCondition forCapturedStorageContinue forNestedArrayCapture bodyInvCodeProps
  bodyInvSplit bodyFullForExprCut bodyFullPredsMods bodyFullPostsMods
  bodyFullShadowBodyInv exprSimHypsDefs stmtSimDefs bodySim
  gasOutcomeFullMods gasExplicitSites gasShadowUnit
  vyperInterpreter vyperState vyperAST vyperStorageFootprint vyperTypeValues
  vyperTypeContract[qualified,ignore_grammar] vyperSubscriptOverlap[qualified]
  supportedStmts compileEnv stmtLowering context ptrDiscipline alist finite_map
Libs monadsyntax

(* A held storage subplace either produced a copied value or can run the
   live-storage continuation directly from the reached iterator endpoint. *)
Theorem for_held_storage_turn_kept:
  compile_stmt c lctx ret_ty (For id typ (Array e) n loop_body) sa = ((),sb) /\
  compile_stmt (gas_shadow_env T c) lctx ret_ty (gas_shadow_stmt (For id typ (Array e) n loop_body))
    sha = ((),shb) /\
  compile_expr c (expr_type e) e sa = (vv,se) /\
  gas_shadow_state sa sha /\ fn_has_code sa sb func /\ fn_has_code sha shb shadow_func /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
  MEM shadow_func shadow_ctx.ctx_functions /\ fn_inst_ids_distinct func /\
  (contract_inv mods exps ctx c cx /\ module_body_inv mods c.ce_module tops c cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (For id typ (Array e) n loop_body) /\
  type_stmt env ret_ty (For id typ (Array e) n loop_body) = SOME env' /\
  stmt_exprs_ok c (For id typ (Array e) n loop_body) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (For id typ (Array e) n loop_body) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  ~supported_stmt_expr_exists
    (unallocated_bare_global_root c env) (For id typ (Array e) n loop_body) /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
              (vyperSubscriptOverlap$accesses_stmt (For id typ (Array e) n loop_body)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP c.ce_module_vars key)) /\
  call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n loop_body)) /\
  frame_ret_ok_full_mods F mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ c ret_ty /\
  c.ce_alloca_locals /\ local_ptrs_reserved c sa /\
  ret_pc_ok c sa s0 /\ return_buf_frame d c sa s0 /\ return_buf_sep d c em u /\
  ghost_sites_placed ctx Gu u /\
  (!H. dead_lo_ok H (DF H) lo c cx) /\
  (!fn inst t. frag_reachable ctx func u fn inst t ==> dalloca_fmp_headroom inst t) /\
  ce_locals_declared c env /\ locals_alloc_ok c env /\ expr_body_pre_mods mods c cx env e es /\
  body_const_cells_agree mods cx env es /\
  expr_type e = ArrayT sty bd /\ bound_length bd <= n /\
  evaluate_type (get_tenv cx) typ = SOME tyv /\
  evaluate_type (get_tenv cx) sty = SOME stv /\
  storage_trace_domain cx st0 em.storage_trace /\
  (!tail. eval_expr cx e (es with gas_obs := obs ++ tail) =
     (INL rv,em with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
     for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e (es,sa,s0,G0,tn0)
       (vv,se) H rv em Gu tu u) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     storage_well_formed_on cx es (FST H)) /\
  alloca_frame c es sa s0 c em u /\
  loop_iterator_place e = SOME tgt /\ target_root tgt = TopLevelNameTarget (src,name) /\
  ~(?ty i. e = TopLevelName ty i) /\
  ALOOKUP mods src = SOME ts /\ IS_SOME (find_var_decl_by_name name ts) /\
  (!tr slot vs cur. rv = PlaceR (StoragePlace tr slot (ArrayTV stv bd)) /\
    cur = (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
       SOME (rv,LENGTH vs) else NONE) /\
    (!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
                  (INL vs,em with gas_obs := tail)) /\
    check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" em = (INL (),em) ==>
    body_for_full_ok_mods F mods exps cx tyv id loop_body vs /\
    gas_admissible (eval_for cx tyv id loop_body cur vs) (stmt_res_ok lctx) em) /\
  expr_body_pre_mods mods c cx env e (es with gas_obs := obs) /\
  eval_expr cx e (es with gas_obs := obs) = (INL rv,em) ==>
  (?av. rv = Value (ArrayV av)) \/
  (?tr slot. rv = PlaceR (StoragePlace tr slot (ArrayTV stv bd)) /\
    gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      c.ce_modules cx st0
      (bind (array_iterator_results cx (expr_type e) rv)
        (λitems. ignore_bind (check (compatible_bound (Dynamic n) (LENGTH items)) "For too long")
                           (eval_for cx tyv id loop_body
                             (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
                                SOME (rv,LENGTH items) else NONE) items)))
      (em,u,Gu,tu)
      (\H res ee GG tt t. for_array_loop_post (DF,lo,d,ctx,func) c cx lctx
        (es,sa,s0,G0,tn0) sb H res ee GG tt t /\
        ghost_sites_placed ctx GG t /\
        ctor_immutable_kept lo (stmts_accesses c.ce_modules [For id typ (Array e) n loop_body])
          c cx s0 tn0 t tt)
      (\H res ee gt r. for_array_loop_exit ctx cx RetQ H res ee gt r /\
        (!ir t. r = IntRet ir t ==>
          ctor_immutable_kept lo (stmts_accesses c.ce_modules [For id typ (Array e) n loop_body])
            c cx s0 tn0 t (SND gt))))
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule_at_then (Pat `eval_expr cx e _ = _`) drule_all
    (Q.INST [`typ` |-> `sty`, `tyv` |-> `stv`] nested_storage_array_capture_mods) >>
  disch_then (DISJ_CASES_THEN2 assume_tac
    (qx_choosel_then [`tr`,`loc`] SUBST_ALL_TAC))
  >- (disj1_tac >> first_assum ACCEPT_TAC) >>
  disj2_tac >> qexistsl [`tr`,`loc`] >> conj_tac >- REFL_TAC >>
  drule_then (fn eq => pure_once_rewrite_tac[eq]) contract_inv_cenv_modules >>
  `!vs cur. cur = (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
       SOME (PlaceR (StoragePlace tr loc (ArrayTV stv bd)),LENGTH vs) else NONE) /\
    (!tail. array_iterator_results cx (expr_type e)
      (PlaceR (StoragePlace tr loc (ArrayTV stv bd))) (em with gas_obs := tail) =
        (INL vs,em with gas_obs := tail)) /\
    check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" em = (INL (),em) ==>
    body_for_full_ok_mods F mods exps cx tyv id loop_body vs /\
    gas_admissible (eval_for cx tyv id loop_body cur vs) (stmt_res_ok lctx) em` by
    (rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `!tr slot vs cur. _ ==> _` (qspecl_then [`tr`,`loc`,`vs`,`cur`] mp_tac) >>
     (impl_tac >- (rpt conj_tac >> (REFL_TAC ORELSE first_assum ACCEPT_TAC))) >>
     disch_then ACCEPT_TAC) >>
  irule (PURE_REWRITE_RULE [IMP_CLAUSES]
    (Q.INST [`c` |-> `c`, `mods` |-> `mods`, `e` |-> `e`,
             `loop_body` |-> `loop_body`, `keep_ctor` |-> `T`]
      for_captured_storage_continue_full_mods_kept)) >>
  (rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC))
  >- (qexists_tac `obs` >> first_assum ACCEPT_TAC)
  >- (qexists_tac `sty` >> conj_tac >> first_assum ACCEPT_TAC)
  >- (qexistsl [`se`,`vv`] >>
      (rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC)) >>
      disj2_tac >> qexistsl [`tgt`,`(src,name)`] >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >- (qexists_tac `bindings` >> first_assum ACCEPT_TAC)
  >- (qexists_tac `exps` >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >- (qexists_tac `tops` >> first_assum ACCEPT_TAC) >>
  qexistsl [`env`,`env'`,`ret_ty`,`sha`,`shadow_func`,`shb`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem for_held_storage_turn:
  compile_stmt c lctx ret_ty (For id typ (Array e) n loop_body) sa = ((),sb) /\
  compile_stmt (gas_shadow_env T c) lctx ret_ty (gas_shadow_stmt (For id typ (Array e) n loop_body))
    sha = ((),shb) /\
  compile_expr c (expr_type e) e sa = (vv,se) /\
  gas_shadow_state sa sha /\ fn_has_code sa sb func /\ fn_has_code sha shb shadow_func /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
  MEM shadow_func shadow_ctx.ctx_functions /\ fn_inst_ids_distinct func /\
  (contract_inv mods exps ctx c cx /\ module_body_inv mods c.ce_module tops c cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (For id typ (Array e) n loop_body) /\
  type_stmt env ret_ty (For id typ (Array e) n loop_body) = SOME env' /\
  stmt_exprs_ok c (For id typ (Array e) n loop_body) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (For id typ (Array e) n loop_body) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  ~supported_stmt_expr_exists
    (unallocated_bare_global_root c env) (For id typ (Array e) n loop_body) /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
              (vyperSubscriptOverlap$accesses_stmt (For id typ (Array e) n loop_body)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP c.ce_module_vars key)) /\
  call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n loop_body)) /\
  frame_ret_ok_full_mods F mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ c ret_ty /\
  c.ce_alloca_locals /\ local_ptrs_reserved c sa /\
  ret_pc_ok c sa s0 /\ return_buf_frame d c sa s0 /\ return_buf_sep d c em u /\
  ghost_sites_placed ctx Gu u /\
  (!H. dead_lo_ok H (DF H) lo c cx) /\
  (!fn inst t. frag_reachable ctx func u fn inst t ==> dalloca_fmp_headroom inst t) /\
  ce_locals_declared c env /\ locals_alloc_ok c env /\ expr_body_pre_mods mods c cx env e es /\
  body_const_cells_agree mods cx env es /\
  expr_type e = ArrayT sty bd /\ bound_length bd <= n /\
  evaluate_type (get_tenv cx) typ = SOME tyv /\
  evaluate_type (get_tenv cx) sty = SOME stv /\
  storage_trace_domain cx st0 em.storage_trace /\
  (!tail. eval_expr cx e (es with gas_obs := obs ++ tail) =
     (INL rv,em with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
     for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e (es,sa,s0,G0,tn0)
       (vv,se) H rv em Gu tu u) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     storage_well_formed_on cx es (FST H)) /\
  alloca_frame c es sa s0 c em u /\
  loop_iterator_place e = SOME tgt /\ target_root tgt = TopLevelNameTarget (src,name) /\
  ~(?ty i. e = TopLevelName ty i) /\
  ALOOKUP mods src = SOME ts /\ IS_SOME (find_var_decl_by_name name ts) /\
  (!tr slot vs cur. rv = PlaceR (StoragePlace tr slot (ArrayTV stv bd)) /\
    cur = (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
       SOME (rv,LENGTH vs) else NONE) /\
    (!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
                  (INL vs,em with gas_obs := tail)) /\
    check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" em = (INL (),em) ==>
    body_for_full_ok_mods F mods exps cx tyv id loop_body vs /\
    gas_admissible (eval_for cx tyv id loop_body cur vs) (stmt_res_ok lctx) em) /\
  expr_body_pre_mods mods c cx env e (es with gas_obs := obs) /\
  eval_expr cx e (es with gas_obs := obs) = (INL rv,em) ==>
  (?av. rv = Value (ArrayV av)) \/
  (?tr slot. rv = PlaceR (StoragePlace tr slot (ArrayTV stv bd)) /\
    gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      c.ce_modules cx st0
      (bind (array_iterator_results cx (expr_type e) rv)
        (λitems. ignore_bind (check (compatible_bound (Dynamic n) (LENGTH items)) "For too long")
                           (eval_for cx tyv id loop_body
                             (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
                                SOME (rv,LENGTH items) else NONE) items)))
      (em,u,Gu,tu) (for_array_loop_post (DF,lo,d,ctx,func) c cx lctx (es,sa,s0,G0,tn0) sb)
      (for_array_loop_exit ctx cx RetQ))
Proof
  disch_tac >>
  qpat_assum `compile_stmt _ _ _ _ _ = _ /\ _`
    (strip_assume_tac o MATCH_MP for_held_storage_turn_kept)
  >- (disj1_tac >> qexists `av` >> first_assum ACCEPT_TAC)
  >- (disj2_tac >> qexistsl [`tr`,`slot`] >> conj_tac >- first_assum ACCEPT_TAC >>
      irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
      simp[])
QED
