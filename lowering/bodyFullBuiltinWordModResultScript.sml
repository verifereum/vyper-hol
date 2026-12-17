(* Parent post at the particular result chosen by the modular suffix. *)
Theory bodyFullBuiltinWordModResult
Ancestors
  bodyFullBuiltinWordModPost exprSimFullBundleProps bodyFullHashKeccakFixed
  gasOutcomeFull exprSimWordArgs wordArgsPtr vyperStorageTrace builtinMath
  loweringPosts valueEncoding integer_word exprSimDefs compileEnv bodyPtrDefs exprSimMemDefs
Libs
  horizonTypeLib

Theorem modular_read_scope_frame[local]:
  expr_post H ctx func cenv cx e es sa sb s mid v x t ==>
    MAP FDOM es.scopes = MAP FDOM mid.scopes
Proof
  simp[expr_post_def, locals_kept_def] >> metis_tac[]
QED

Theorem modular_parent_ghost[local]:
  expr_post H1 ctx func cenv cx e1 es sa s1 s0 ee1 v1 x t1 /\
  expr_post H2 ctx func cenv cx e2 ee1 s1 s2 t1 ee2 v2 y t2 /\
  expr_post H3 ctx func cenv cx e3 ee2 s2 s3 t2 fin v3 z t3 /\
  stmt_state_rel (H0 : (bool # 256 word # type_value) list # num list) ctx func cenv cx es s0 /\
  local_ptrs_reserved cenv sa /\
  sa.cs_next_var <= s1.cs_next_var /\ sa.cs_next_id <= s1.cs_next_id /\
  sa.cs_next_var <= s2.cs_next_var /\ sa.cs_next_id <= s2.cs_next_id /\
  sa.cs_next_var <= s3.cs_next_var /\ sa.cs_next_id <= s3.cs_next_id /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
  ghost_kept_at lo cenv ee1 s1 G1 tn1 t1 G2 tn2 /\
  ghost_kept_at lo cenv ee2 s2 G2 tn2 t2 G3 tn3 /\
  ghost_kept_at lo cenv fin s3 G3 tn3 t3 G4 tn4 ==>
  ghost_kept_at lo cenv es sa G0 tn0 s0 G4 tn4
Proof
  strip_tac >>
  imp_res_tac modular_read_scope_frame >>
  imp_res_tac expr_post_frame >>
  `MAP FDOM es.scopes = MAP FDOM ee2.scopes /\
   MAP FDOM es.scopes = MAP FDOM fin.scopes` by metis_tac[] >>
  `wb_frame cenv es ee2 sa s0 t2` by
    (irule (INST_TYPE [alpha |-> ``:256``] wb_frame_trans) >> simp[] >> conj_tac
     >- (qexistsl [`ee1`,`s1`,`t1`] >> simp[]) >> goal_assum (drule_at Any)) >>
  `wb_frame cenv es fin sa s0 t3` by
    (irule (INST_TYPE [alpha |-> ``:256``] wb_frame_trans) >> simp[] >> conj_tac
     >- (qexistsl [`ee2`,`s2`,`t2`] >> simp[]) >> goal_assum (drule_at Any)) >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 G2 tn2` by
    (irule (horizonTypeLib.at_horizon_named "H" ghost_kept_at_wb_trans) >> metis_tac[]) >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 G3 tn3` by
    (irule (horizonTypeLib.at_horizon_named "H" ghost_kept_at_wb_trans) >> metis_tac[]) >>
  irule (horizonTypeLib.at_horizon_named "H" ghost_kept_at_wb_trans) >> metis_tac[]
QED

Theorem modular_read_trace_prefix[local]:
  bind (eval_expr cx e) (read_result cx) (es with gas_obs := obs) =
    (INL v,mid with gas_obs := obs') ==>
  ?delta. mid.storage_trace = es.storage_trace ++ delta
Proof
  disch_then (mp_then Any mp_tac vyperStorageTraceTheory.storage_trace_frame_prefix) >>
  simp[stmtSimAugAssignTheory.augassign_rhs_trace_frame]
QED

Theorem modular_parent_result_at:
  expr_sim_full_post (DF,lo,d,ctx,func) cenv cx e1 (es,sa,s1,s0,x,G0,tn0)
    H1 (INL v1) ee1 G1 tn1 t1 ==>
  expr_sim_full_post (DF,lo,d,ctx,func) cenv cx e2 (ee1,s1,s2,t1,y,G1,tn1)
    H2 (INL v2) ee2 G2 tn2 t2 ==>
  expr_sim_full_post (DF,lo,d,ctx,func) cenv cx e3 (ee2,s2,s3,t2,z,G2,tn2)
    H (INL v3) fin G3 tn3 t3 ==>
  valid_horizon cx st0 H fin.storage_trace ==>
  valid_horizon cx st0 H1 ee1.storage_trace /\
  valid_horizon cx st0 H2 ee2.storage_trace /\
  (?obs obs'. bind (eval_expr cx e1) (read_result cx) (es with gas_obs := obs) =
      (INL v1,ee1 with gas_obs := obs')) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel H ctx func cenv cx es s0) /\
  local_ptrs_reserved cenv sa /\
  sa.cs_next_var <= s1.cs_next_var /\ sa.cs_next_id <= s1.cs_next_id /\
  s1.cs_next_var <= s2.cs_next_var /\ s1.cs_next_id <= s2.cs_next_id /\
  s2.cs_next_var <= s3.cs_next_var /\ s2.cs_next_id <= s3.cs_next_id /\
  v1 = IntV (&w2n (va:bytes32)) /\ v2 = IntV (&w2n (vb:bytes32)) /\
  v3 = IntV (&w2n (vc:bytes32)) /\
  (vc = 0w ==>
    r = Abort Revert_abort u /\ exit_result r /\
    builtin_result cx fin.accounts (BaseT (UintT 256)) bt
      [BaseT (UintT 256);BaseT (UintT 256);BaseT (UintT 256)]
      [IntV (&w2n va);IntV (&w2n vb);IntV (&w2n vc)] =
      INR (Error (RuntimeError (if bt = AddMod then
        "AddMod division by zero" else "MulMod division by zero"))) /\
    expr_exit (builtin_result cx fin.accounts (BaseT (UintT 256)) bt
      [BaseT (UintT 256);BaseT (UintT 256);BaseT (UintT 256)]
      [IntV (&w2n va);IntV (&w2n vb);IntV (&w2n vc)]) r) /\
  (vc <> 0w ==>
    r = OK u /\
    builtin_result cx fin.accounts (BaseT (UintT 256)) bt
      [BaseT (UintT 256);BaseT (UintT 256);BaseT (UintT 256)]
      [IntV (&w2n va);IntV (&w2n vb);IntV (&w2n vc)] =
      INL (IntV (&w2n ((if bt = AddMod then addmod else mulmod) va vb vc))) /\
    eval_operand op u = SOME ((if bt = AddMod then addmod else mulmod) va vb vc) /\
    op_taint tn4 op = {} /\ op_prov G4 op = NONE /\
    u.vs_current_bb = sb.cs_current_bb /\ u.vs_inst_idx = LENGTH sb.cs_current_insts /\
    alloca_history func u /\ u.vs_alloca_next = t3.vs_alloca_next /\
    u.vs_allocas = t3.vs_allocas /\ u.vs_memory = t3.vs_memory /\
    (!q. not_fresh_at s3 q ==> lookup_var q u = lookup_var q t3) /\
    ghost_sites_placed ctx G4 u /\
    ghost_kept_at lo cenv fin s3 G3 tn3 t3 G4 tn4 /\
    ctor_immutable_kept lo [] cenv cx t3 tn3 u tn4) /\
  (!H. valid_horizon cx st0 H fin.storage_trace ==> vc <> 0w ==>
    stmt_state_rel H ctx func cenv cx fin u /\ ghost_inv_at (DF H) lo d cenv cx fin G4 tn4 u) /\
  res = builtin_result cx fin.accounts (BaseT (UintT 256)) bt
    [BaseT (UintT 256);BaseT (UintT 256);BaseT (UintT 256)] [v1;v2;v3] ==>
    (r = OK u /\
     expr_sim_full_post (DF,lo,d,ctx,func) cenv cx (Builtin (BaseT (UintT 256)) bt [e1;e2;e3])
       (es,sa,sb,s0,op,G0,tn0) H res fin G4 tn4 u) \/
    (r = Abort Revert_abort u /\ exit_result r /\ expr_exit res r /\ halt_exit H cx fin res r)
Proof
  ntac 5 strip_tac >> simp[] >>
  Cases_on `vc = 0w`
  >- (disj2_tac >> fs[] >> gvs[halt_exit_def, expr_exit_def]) >>
  disj1_tac >> gvs[] >>
  drule_all_then strip_assume_tac modular_read_trace_prefix >>
  `stmt_state_rel H1 ctx func cenv cx es s0` by
    metis_tac[valid_horizon_append] >>
  `sa.cs_next_var <= s2.cs_next_var /\ sa.cs_next_id <= s2.cs_next_id /\
   sa.cs_next_var <= s3.cs_next_var /\ sa.cs_next_id <= s3.cs_next_id` by decide_tac >>
  fs[expr_sim_full_post_def, expr_sim_full_endpoint_def] >>
  simp[vyperASTTheory.expr_type_def, post_value_type_word, is_word_type_def,
       ptr_val_ok_def, expr_store_bound_word] >>
  `s0.vs_alloca_next <= t3.vs_alloca_next` by decide_tac >> simp[] >>
  `stmt_state_rel H ctx func cenv cx fin u /\ ghost_inv_at (DF H) lo d cenv cx fin G4 tn4 u` by
    (first_x_assum irule >> simp[]) >>
  drule stmt_state_rel_allocas_below_fmp >> strip_tac >> simp[] >>
  conj_tac
  >- (`storage_well_formed_on cx fin (FST H)` by
        (qpat_assum `expr_post H _ _ _ _ e3 _ _ _ _ _ _ _ _`
          (ACCEPT_TAC o MATCH_MP (cj 2 (iffLR expr_post_def)))) >>
      irule (foldl (fn (n,th) => horizonTypeLib.at_horizon_named n th)
        modular_parent_post ["H0","H1","H2","H3"]) >>
      qpat_assum `expr_post H1 _ _ _ _ e1 _ _ _ _ _ _ _ _` (irule_at Any) >>
      qpat_assum `expr_post H2 _ _ _ _ e2 _ _ _ _ _ _ _ _` (irule_at Any) >>
      qpat_assum `expr_post H _ _ _ _ e3 _ _ _ _ _ _ _ _` (irule_at Any) >>
      qpat_assum `stmt_state_rel H1 _ _ _ _ es s0` (irule_at Any) >>
      simp[is_word_type_def, loweringSliceTheory.word_value_def,
        val_to_w256_def, i2w_pos] >> metis_tac[modular_read_scope_frame]) >>
  conj_tac
  >- (irule (foldl (fn (n,th) => horizonTypeLib.at_horizon_named n th)
         modular_parent_ghost ["H1","H2","H3"]) >>
      qpat_assum `expr_post H1 _ _ _ _ e1 _ _ _ _ _ _ _ _` (irule_at Any) >>
      qpat_assum `expr_post H2 _ _ _ _ e2 _ _ _ _ _ _ _ _` (irule_at Any) >>
      qpat_assum `expr_post H _ _ _ _ e3 _ _ _ _ _ _ _ _` (irule_at Any) >>
      qpat_assum `stmt_state_rel H1 _ _ _ _ es s0` (irule_at Any) >>
      qpat_assum `ghost_kept_at lo cenv fin s3 G3 tn3 t3 G4 tn4` (irule_at Any) >>
      qpat_assum `ghost_kept_at lo cenv ee2 s2 G2 tn2 t2 G3 tn3` (irule_at Any) >>
      qpat_assum `ghost_kept_at lo cenv ee1 s1 G1 tn1 t1 G2 tn2` (irule_at Any) >> simp[]) >>
  simp[ctor_immutable_kept_def] >>
  qx_genl_tac [`src`,`id`,`off`,`ty`,`itv`] >> strip_tac >>
  `!a. MEM a (expr_accesses cenv.ce_modules e1) \/
       MEM a (expr_accesses cenv.ce_modules e2) \/
       MEM a (expr_accesses cenv.ce_modules e3) ==>
       MEM a (expr_accesses cenv.ce_modules (Builtin (BaseT (UintT 256)) bt [e1;e2;e3]))` by
    (simp[vyperSubscriptOverlapTheory.expr_accesses_def,
          vyperSubscriptOverlapTheory.accesses_expr_def,
          vyperSubscriptOverlapTheory.reached_functions_def,
          vyperTypeCallGraphTheory.int_calls_expr_def, listTheory.MEM_FLAT,
          listTheory.MEM_MAP, listTheory.MEM_nub, boolTheory.PULL_EXISTS] >>
     metis_tac[]) >>
  `~MEM (WriteAcc (StateRef (src,id))) (expr_accesses cenv.ce_modules e1) /\
   ~MEM (WriteAcc (StateRef (src,id))) (expr_accesses cenv.ce_modules e2) /\
   ~MEM (WriteAcc (StateRef (src,id))) (expr_accesses cenv.ce_modules e3)` by
    (first_x_assum (qspec_then `WriteAcc (StateRef (src,id))` mp_tac) >> simp[]) >>
  ntac 4 (qpat_x_assum `ctor_immutable_kept _ _ _ _ _ _ _ _`
    (mp_tac o Q.SPECL [`src`,`id`,`off`,`ty`,`itv`] o
     REWRITE_RULE [ctor_immutable_kept_def])) >>
  simp[] >> metis_tac[]
QED
