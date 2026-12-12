Theory bodyFullExtendSource
Ancestors
  bodyExprPreFacts bodyInvCodeProps bodyInvMetadataProps
  bodyFlatTargetIndexPreMods bodySimAugPlaceLoad targetPlaceSim
  targetPlaceLive targetPlaceSimCasesBase popTargetPre
  supportedStmtTraverse supportedExprTraverse supportedExprs supportedStmts
  allocLimits allocLimitsProps exprSimHypsDefs exprBodyPreProps bodySim bodyCallSupport
  exprLowering vyperAST vyperTypeCallGraph vyperTypeCallStackSoundness
  vyperTypeInvariants vyperTypeSystem vyperState vyperInterpreter vyperStorageTrace
  vyperExprNoControl gasContext stmtSimDefs targetPlaceSimDefs list
  vyperStorageBackend vyperStorage integer_word combin vfmState arithmetic

Theorem extend_typing_target:
  type_stmt env ret_ty (Extend target e) = SOME env' ==>
  ?elem cap src_ty src_cap.
    type_place_target env target = SOME (Type (ArrayT elem (Dynamic cap))) /\
    expr_type e = ArrayT src_ty (Dynamic src_cap) /\
    well_typed_expr env e /\ type_widens_to env.type_defs src_ty elem /\
    assignable_type env.type_defs elem
Proof
  simp[Once type_stmt_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem extend_main_rhs_pre:
  contract_inv mods exps ctx cenv cx /\
  supported_stmt (main_module mods) bindings (Extend target e) /\
  type_stmt env ret_ty (Extend target e) = SOME env' /\
  stmt_exprs_ok cenv (Extend target e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (Extend target e) /\
  (!ty. supported_stmt_expr_exists (expr_abi_decode_target_root ty) (Extend target e) ==>
    EXISTS (occurs_abi_decode_target ty o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (Extend target e)) ==>
  !es. expr_sim_inv_mods mods cenv cx env es ==> expr_body_pre_mods mods cenv cx env e es
Proof
  strip_tac >> gen_tac >> strip_tac >>
  drule_then strip_assume_tac extend_typing_target >>
  `supported_expr (main_module mods) e` by fs[Once supported_stmt_def, supported_expr_def] >>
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

Theorem extend_main_target_indices_pre:
  contract_inv mods exps ctx cenv cx /\
  supported_stmt (main_module mods) bindings (Extend target e) /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (Extend target e) = SOME env' /\
  stmt_exprs_ok cenv (Extend target e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (Extend target e) /\
  (!ty. supported_stmt_expr_exists (expr_abi_decode_target_root ty) (Extend target e) ==>
    EXISTS (occurs_abi_decode_target ty o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (Extend target e)) ==>
  target_indices_pre_mods mods cenv cx env target
Proof
  strip_tac >> drule_then strip_assume_tac extend_typing_target >>
  rename1 `type_place_target env target = SOME (Type (ArrayT elem (Dynamic cap)))` >>
  drule_all_then (assume_tac o cj 1) supported_stmts_main_calls_mods >>
  `EVERY (source_body_call_supported cx) (int_calls_stmt (Extend target e))` by
    (first_assum (drule_then drule) >> simp[]) >>
  drule_then assume_tac supported_stmt_body_safe >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_then assume_tac contract_inv_type_env >>
  `alloc_limits_target cenv target /\
   ~supported_target_exists (\x. ~is_extcode x /\ ~byte_widths_expr x) target` by
    fs[stmt_exprs_ok_def, alloc_limits_stmt_def, supported_stmt_expr_exists_def] >>
  irule target_indices_pre_mods_from_flat_checks >> simp[] >>
  strip_tac >>
  qspecl_then [`target`,`Type (ArrayT elem (Dynamic cap))`]
    match_mp_tac target_indices_pre_of_body_mods >>
  fs[body_stmt_safe_def, int_calls_stmt_def, EVERY_APPEND, supported_stmt_expr_exists_def] >>
  drule_then assume_tac stmt_exprs_ok_module_const_name_free >>
  fs[supported_stmt_expr_exists_def] >>
  metis_tac[call_evaluation_safe_append_left]
QED

Theorem extend_rhs_pre_after_target:
  expr_sim_inv_mods mods cenv cx env es /\
  target_indices_pre_mods mods cenv cx env target /\
  eval_target_place cx target es = (INL p,mid) /\
  (!s. expr_sim_inv_mods mods cenv cx env s ==> expr_body_pre_mods mods cenv cx env e s) ==>
  expr_body_pre_mods mods cenv cx env e mid
Proof
  strip_tac >> first_x_assum irule >> irule aug_place_target_inv_mods >>
  goal_assum (drule_at (Pat `eval_target_place _ _ _ = _`)) >> simp[]
QED

Theorem extend_source_splice:
  eval_stmt cx (Extend t e) =
    bind (eval_target_reference cx t)
      (\(pv,ancestors). bind (get_place pv) (\p.
        bind (bind (eval_expr cx e) (read_result cx)) (\v.
          ignore_bind
            (if target_argument_rechecks cx t e then recheck_target_indices cx ancestors
             else return ()) (extend_array_place cx p v)))) /\
  (!s pv ancestors mid. eval_target_reference cx t s = (INL (pv,ancestors),mid) ==>
    eval_target_place cx t s = get_place pv mid) /\
  (!s ex mid. eval_target_place cx t s = (INR ex,mid) ==>
    eval_stmt cx (Extend t e) s = (INR ex,mid))
Proof
  conj_asm1_tac
  >- simp[Once evaluate_def, bind_assoc] >>
  conj_tac
  >- simp[eval_target_place_eq, eval_base_place_def, bind_def, return_def] >>
  rpt gen_tac >>
  Cases_on `eval_base_place cx t s` >> rename1 `_ = (res,base_mid)` >>
  Cases_on `res`
  >- (rename1 `_ = (INL pv,base_mid)` >>
      drule_then (qx_choose_then `ancestors` assume_tac)
        (iffLR (cj 1 eval_base_place_reference_bridge)) >>
      simp[eval_target_place_eq, bind_def] >>
      Cases_on `pv` >> simp[get_place_def, return_def, raise_def]) >>
  drule_then assume_tac (iffLR (cj 2 eval_base_place_reference_bridge)) >>
  simp[eval_target_place_eq, bind_def]
QED

Theorem extend_nonstorage_place_update:
  (!tr slot tyv. p <> StoragePlace tr slot tyv) /\
  place_type_value cx p st = (INL (ArrayTV tv (Dynamic cap)),st) /\
  read_place cx p st = (INL (ArrayV (DynArrayV xs)),st) ==>
  extend_array_place cx p (ArrayV (DynArrayV ys)) st =
    if LENGTH xs + LENGTH ys <= cap then
      write_place cx p (ArrayV (DynArrayV (xs ++ ys))) st
    else (INR (Error (RuntimeError "extend full array")),st)
Proof
  Cases_on `p` >> simp[extend_array_place_def, bind_def, ignore_bind_def,
                       check_def, assert_def, return_def, raise_def] >>
  strip_tac >> simp[COND_RAND, COND_RATOR]
QED

Theorem extend_target_reference_admissible:
  gas_admissible (eval_stmt cx (Extend t e)) (stmt_res_ok lctx) es ==>
  gas_admissible (eval_target_reference cx t)
    (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR ex => INR ex)) es
Proof
  disch_tac >> rw[gas_admissible_def] >> Cases_on `res`
  >- simp[target_res_ok_def] >>
  rename1 `eval_target_reference cx t (es with gas_obs := gs) = (INR ex,ee)` >>
  `eval_target_place cx t (es with gas_obs := gs) = (INR ex,ee)` by
    (dxrule_then assume_tac (iffRL (cj 2 eval_base_place_reference_bridge)) >>
     simp[eval_target_place_eq,bind_def]) >>
  drule_then assume_tac (cj 3 extend_source_splice) >>
  `stmt_res_ok lctx (INR ex)` by metis_tac[gas_admissible_def] >>
  drule_then assume_tac eval_target_place_no_control >>
  gvs[stmt_res_ok_def,target_res_ok_def,no_control_exc_def]
QED

Theorem extend_conditional_tail_frame:
  storage_trace_frame
    (ignore_bind
      (if target_argument_rechecks cx t e then recheck_target_indices cx ancestors
       else return ()) (extend_array_place cx p v))
Proof
  irule storage_trace_frame_ignore_bind >>
  Cases_on `target_argument_rechecks cx t e` >>
  simp[storage_trace_frame_recheck_target_indices,storage_trace_frame_return,
       storage_trace_frame_extend_array_place]
QED

Theorem extend_reference_tail_frame:
  !ref. storage_trace_frame
    ((\(pv,ancestors). bind (get_place pv) (\p.
      bind (bind (eval_expr cx e) (read_result cx)) (\v.
        ignore_bind
          (if target_argument_rechecks cx t e then recheck_target_indices cx ancestors
           else return ()) (extend_array_place cx p v)))) ref)
Proof
  Cases >> simp[] >>
  irule storage_trace_frame_bind_all >> simp[storage_trace_frame_get_place] >>
  gen_tac >> irule storage_trace_frame_bind_all >>
  simp[evaluate_storage_trace_frame,storage_trace_frame_read_result,
       storage_trace_frame_bind] >>
  simp[extend_conditional_tail_frame]
QED

Triviality extend_set_storage_same:
  set_storage cx st tr (get_storage cx st tr) = st
Proof
  Cases_on `tr` >>
  simp[set_storage_def,get_storage_def,APPLY_UPDATE_ID,FUN_EQ_THM,
       APPLY_UPDATE_THM,evaluation_state_component_equality,account_state_component_equality]
QED

Triviality extend_set_storage_overwrite:
  set_storage cx (set_storage cx st tr prev) tr next = set_storage cx st tr next
Proof
  Cases_on `tr` >> simp[set_storage_def,APPLY_UPDATE_THM,UPDATE_EQ]
QED

Triviality extend_storage_array_source_fold:
  !ys payload slot st.
    ~cx.txn.is_static /\ LIST_REL (\y ws. encode_value tv y = SOME ws) ys payload ==>
    extend_storage_array cx tr slot tv ys st =
      (INL (),set_storage cx st tr
        (FST (FOLDL (\(q,k) ws. (apply_writes k ws q,k+n2w (type_slot_size tv)))
          (get_storage cx st tr,slot) payload)))
Proof
  Induct >> simp[extend_storage_array_def,return_def,extend_set_storage_same] >>
  gen_tac >> Cases >> simp[] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `encode_value tv y = SOME ws` >>
  rename1 `LIST_REL _ ys rest` >>
  simp[write_storage_slot_eq] >>
  qpat_assum `!payload slot st. _` (qspecl_then
    [`rest`,`slot+n2w (type_slot_size tv)`,
     `set_storage cx st tr (apply_writes slot ws (get_storage cx st tr))`]
    (fn ih => qpat_assum `~cx.txn.is_static` (fn dynamic =>
      qpat_assum `LIST_REL _ ys rest` (fn enc =>
        MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss())
          [get_storage_after_set,extend_set_storage_overwrite] (MP ih (CONJ dynamic enc)))))))
QED

Theorem extend_array_storage_source:
  LIST_REL (\y ws. encode_value tv y = SOME ws) ys payload /\
  len = w2n (lookup_storage slot (get_storage cx st tr)) ==>
  extend_array_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap)))
    (ArrayV (DynArrayV ys)) st =
  if cap < len + LENGTH ys then (INR (Error (RuntimeError "extend full storage array")),st)
  else if cx.txn.is_static then (INR (Error (RuntimeError "write in static context")),st)
  else
    (INL (),set_storage cx st tr (update_storage slot (n2w (len+LENGTH ys))
      (FST (FOLDL (\(q,k) ws. (apply_writes k ws q,k+n2w (type_slot_size tv)))
        (get_storage cx st tr,slot+n2w (1+len*type_slot_size tv)) payload))))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  simp[Once extend_array_place_def,get_storage_backend_eq,bind_def,
       ignore_bind_def,check_def,assert_def,return_def,GSYM NOT_LESS] >>
  Cases_on `cap < len + LENGTH ys` >> simp[] >>
  Cases_on `cx.txn.is_static`
  >- (Cases_on `ys` >> simp[extend_storage_array_def,return_def,write_storage_slot_eq]) >>
  drule_all_then (fn th => PURE_ONCE_REWRITE_TAC[th])
    (Q.SPECL [`ys`,`payload`,
      `slot+n2w (type_slot_size tv*w2n (lookup_storage slot (get_storage cx st tr))+1)`,
      `st`] extend_storage_array_source_fold) >>
  simp[write_storage_slot_eq,encode_value_def,encode_base_to_slot_def,apply_writes_def,
       i2w_pos,get_storage_after_set,extend_set_storage_overwrite]
QED
