(* Statement-level constant inlining: a body and its subst_consts_stmts image
   evaluate identically from every state that agrees on the constant cells.
   The source semantics never runs substituted code (internal calls look up
   the raw callee), so both sides run in the same context. *)
Theory constSubstStmts
Ancestors
  constSubstCorrect constSubst vyperAST vyperState vyperContext
  vyperInterpreter vyperTypeSystem vyperTypeEnvExtension
  vyperTypeContract vyperCallOutcomeFrame vyperLookupStorage
  vyperTypeContractStaticMaps vyperTypeConstantFold vyperTypeContractContext
  finite_map alist list vyperSubscriptOverlap vyperTypeCallGraph vyperStatePreservation

(* ===== Typing environments ===== *)

Theorem const_subst_context_static:
  const_subst_context roots cx env E mods art /\
  env'.type_defs = env.type_defs /\ env'.bare_globals = env.bare_globals /\
  env'.bare_global_assignable = env.bare_global_assignable /\
  env'.toplevel_vtypes = env.toplevel_vtypes /\ env'.fn_sigs = env.fn_sigs /\
  env'.event_fields = env.event_fields ==>
  const_subst_context roots cx env' E mods art
Proof
  simp[const_subst_context_def, checked_frame_context_def, frame_maps_def] >>
  strip_tac >> rpt conj_tac >> rpt strip_tac >> res_tac >> fs[] >>
  goal_assum (drule_at Any)
QED

Theorem const_subst_context_checked_artifact:
  const_subst_context roots cx env E mods art /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  check_contract mode cx.layouts cx.txn.target mods = SOME art' /\
  frame_maps env' art' /\
  env'.type_defs = env.type_defs /\
  env'.bare_globals = env.bare_globals /\
  env'.toplevel_vtypes = env.toplevel_vtypes ==>
  const_subst_context roots cx env' E mods art'
Proof
  rw[const_subst_context_def, checked_frame_context_def] >> metis_tac[]
QED

Theorem const_subst_context_type_stmt:
  const_subst_context roots cx env E mods art /\
  type_stmt env ret s = SOME env' ==>
  const_subst_context roots cx env' E mods art
Proof
  strip_tac >> drule type_stmt_env_preserved_static >> strip_tac >>
  drule type_stmt_preserves_event_fields >> strip_tac >>
  irule const_subst_context_static >> simp[] >> metis_tac[]
QED

Theorem const_subst_context_extend_local:
  const_subst_context roots cx env E mods art ==>
  const_subst_context roots cx (extend_local env nm ty b) E mods art
Proof
  strip_tac >> irule const_subst_context_static >>
  simp[extend_local_def] >> metis_tac[]
QED

(* ===== Constant cells across state steps ===== *)

Theorem const_cells_agree_scopes:
  const_cells_agree roots (st with scopes := sc) = const_cells_agree roots st
Proof
  simp[const_cells_agree_def]
QED

Theorem const_subst_context_frames[local]:
  const_subst_context roots cx env E mods art ==>
  !addr src id tv root. MEM (addr,src,id,tv,root) roots ==>
    checked_frame_context cx mods art src id env
Proof
  rw[const_subst_context_def]
QED

Theorem const_subst_context_target_frame[local]:
  const_subst_context roots cx env E mods art /\
  IS_SOME (type_place_target env bt) /\ const_cells_agree roots st /\
  bind (eval_base_place cx bt) (\pv. get_place pv) st = (res,st') ==>
  const_cells_agree roots st'
Proof
  strip_tac >>
  `eval_target_place cx bt st = (res,st')` by
    (qpat_x_assum `bind (eval_base_place _ _) _ _ = _` mp_tac >>
     simp[eval_target_place_eq, ETA_AX]) >>
  irule protected_cell_frame_cells_agree >>
  qexists `st` >> simp[] >> rpt strip_tac >>
  drule_all const_subst_context_frames >> strip_tac >>
  drule_all checked_eval_target_place_protected_cell_frame >>
  simp[state_rel_frame_result] >> metis_tac[]
QED

Theorem const_subst_context_iterator_frame[local]:
  const_subst_context roots cx env E mods art /\
  well_typed_iterator env ty it /\ const_cells_agree roots st /\
  eval_iterator cx it st = (res,st') ==>
  const_cells_agree roots st'
Proof
  strip_tac >> irule protected_cell_frame_cells_agree >>
  qexists `st` >> simp[] >> rpt strip_tac >>
  drule_all const_subst_context_frames >> strip_tac >>
  drule_all checked_eval_iterator_protected_cell_frame >>
  simp[state_rel_frame_result] >> metis_tac[]
QED

Theorem const_subst_context_stmt_frame[local]:
  const_subst_context roots cx env E mods art /\
  IS_SOME (type_stmt env ret s) /\ const_cells_agree roots st /\
  eval_stmt cx s st = (res,st') ==>
  const_cells_agree roots st'
Proof
  strip_tac >> irule protected_cell_frame_cells_agree >>
  qexists `st` >> simp[] >> rpt strip_tac >>
  drule_all const_subst_context_frames >> strip_tac >>
  drule_all checked_eval_stmt_protected_cell_frame >>
  simp[state_rel_frame_result] >> metis_tac[]
QED

Theorem const_subst_context_stmts_frame[local]:
  const_subst_context roots cx env E mods art /\
  IS_SOME (type_stmts env ret ss) /\ const_cells_agree roots st /\
  eval_stmts cx ss st = (res,st') ==>
  const_cells_agree roots st'
Proof
  strip_tac >> irule checked_eval_stmts_const_cells_agree >>
  metis_tac[const_subst_context_frames]
QED

Theorem const_subst_context_tuple_frame:
  const_subst_context roots cx env E mods art /\
  writable_atarget env g /\ const_cells_agree roots st /\
  assign_tuple_targets cx g v st = (res,st') ==>
  const_cells_agree roots st'
Proof
  strip_tac >> irule protected_cell_frame_cells_agree >>
  qexists `st` >> simp[] >> rpt strip_tac >>
  drule_all const_subst_context_frames >> strip_tac >>
  drule_all checked_assign_tuple_targets_protected_cell_frame >>
  simp[state_rel_frame_result] >> metis_tac[]
QED

(* ===== Composition helpers ===== *)

Theorem const_subst_expr_or_place_then[local]:
  const_subst_context roots cx env E mods art /\
  (well_typed_expr env e \/ IS_SOME (type_place_expr env e)) /\
  const_cells_agree roots st /\
  (!p q s. const_results_related roots cx (expr_type e) p q /\
     const_cells_agree roots s ==>
     const_computations_related Rel (k p) (l q) s) ==>
  const_computations_related Rel (bind (eval_expr cx e) k)
    (bind (eval_expr cx (subst_consts_expr E e)) l) st
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  irule const_computations_related_bind >>
  qexists `const_results_related roots cx (expr_type e)` >>
  `const_subst_expr_ok roots cx env E e` by
    metis_tac[cj 1 const_subst_structural] >>
  reverse conj_tac >- gvs[const_subst_expr_ok_def] >>
  rpt strip_tac >> drule_all const_subst_context_expr_frame >> strip_tac >>
  qpat_x_assum `!p q s. _` (qspecl_then [`x`,`y`,`s`] mp_tac) >> simp[]
QED

(* irule cannot use the disjunctive premise above *)
Theorem const_subst_expr_then[local]:
  const_subst_context roots cx env E mods art /\ well_typed_expr env e /\
  const_cells_agree roots st /\
  (!p q s. const_results_related roots cx (expr_type e) p q /\
     const_cells_agree roots s ==>
     const_computations_related Rel (k p) (l q) s) ==>
  const_computations_related Rel (bind (eval_expr cx e) k)
    (bind (eval_expr cx (subst_consts_expr E e)) l) st
Proof
  strip_tac >> drule const_subst_expr_or_place_then >>
  disch_then (qspecl_then [`st`,`l`,`k`,`e`,`Rel`] mp_tac) >>
  impl_tac >- gvs[] >> simp[]
QED

Theorem const_subst_read_then[local]:
  const_results_related roots cx ty p q /\ const_cells_agree roots s /\
  (!v. const_computations_related Rel (k v) (l v) s) ==>
  const_computations_related Rel (bind (read_result cx p) k)
    (bind (read_result cx q) l) s
Proof
  strip_tac >> match_mp_tac const_computations_related_prefix >>
  conj_tac >- (irule const_computations_related_read >> metis_tac[]) >>
  rpt strip_tac >> drule read_result_state >> strip_tac >> gvs[]
QED

Theorem const_subst_exprs_eq[local]:
  const_subst_context roots cx env E mods art /\ well_typed_exprs env es /\
  const_cells_agree roots st ==>
  eval_exprs cx es st = eval_exprs cx (subst_consts_exprs E es) st
Proof
  strip_tac >>
  `const_subst_exprs_ok roots cx env E es` by
    (irule const_subst_exprs_from_elements >>
     metis_tac[cj 3 const_subst_structural]) >>
  gvs[const_subst_exprs_ok_def]
QED

Theorem const_subst_target_place_eq[local]:
  const_subst_context roots cx env E mods art /\
  IS_SOME (type_place_target env bt) /\ const_cells_agree roots st ==>
  eval_target_place cx bt st =
  eval_target_place cx (subst_consts_btarget E bt) st
Proof
  strip_tac >>
  `const_subst_btarget_ok roots cx env E bt` by
    metis_tac[cj 2 const_subst_structural] >>
  gvs[const_subst_btarget_ok_def]
QED

Theorem const_results_related_hashmap_ref[local]:
  const_results_related roots cx ty p q ==>
  is_HashMapRef p = is_HashMapRef q
Proof
  rw[const_results_related_def, const_result_at_def] >> gvs[]
QED

Theorem const_results_related_array_iterator:
  const_results_related roots cx ty p q /\ const_cells_agree roots s ==>
  array_iterator_results cx t p s = array_iterator_results cx t q s
Proof
  `!r. (?v. r = Value v) \/ (?src id path. r = PlaceR (ImmutablePlace src id path)) ==>
     array_iterator_results cx t r =
     bind (read_result cx r) (\v. do
       arr_tv <- lift_option_type (evaluate_type (get_tenv cx) t) "For array type";
       vs <- lift_option_type (extract_elements arr_tv v) "For not ArrayV";
       return (MAP Value vs) od)` by
    (rw[] >> simp[array_iterator_results_def]) >>
  rw[const_results_related_def] >> simp[] >>
  `read_result cx p s = read_result cx q s` by
    (irule const_results_related_read >> simp[const_results_related_def] >>
     metis_tac[]) >>
  gvs[const_result_at_def] >> simp[bind_def]
QED

Theorem const_results_related_iterator_source:
  const_results_related roots cx ty p q ==>
  storage_dynarray_source p = storage_dynarray_source q
Proof
  simp[const_results_related_def, const_result_at_def] >>
  strip_tac >> gvs[storage_dynarray_source_def]
QED

Theorem const_subst_finally_eq[local]:
  m s = m' s ==> finally m g s = finally m' g s
Proof
  simp[finally_def]
QED

(* ===== Custom errors and assertion reasons ===== *)

Theorem order_custom_error_kwargs_subst[local]:
  !params kw.
    order_custom_error_kwargs params (subst_consts_fields E kw) =
    OPTION_MAP (subst_consts_exprs E) (order_custom_error_kwargs params kw)
Proof
  Induct_on `kw`
  >- (Cases >> simp[order_custom_error_kwargs_def, subst_consts_expr_def]) >>
  rpt gen_tac >> PairCases_on `h` >>
  Cases_on `params` >- simp[order_custom_error_kwargs_def, subst_consts_expr_def] >>
  rename1 `order_custom_error_kwargs (p::ps)` >> PairCases_on `p` >>
  rw[order_custom_error_kwargs_def, subst_consts_expr_def] >>
  gvs[optionTheory.OPTION_MAP_COMPOSE, combinTheory.o_DEF, subst_consts_expr_def]
QED

Theorem order_custom_error_args_subst:
  order_custom_error_args params
    (CustomError id (subst_consts_exprs E pos) (subst_consts_fields E kw)) =
  OPTION_MAP (subst_consts_exprs E)
    (order_custom_error_args params (CustomError id pos kw))
Proof
  `NULL (subst_consts_fields E kw) = NULL kw` by
    (Cases_on `kw` >> TRY (PairCases_on `h`) >> simp[subst_consts_expr_def]) >>
  simp[order_custom_error_args_def, order_custom_error_kwargs_subst,
       subst_consts_exprs_map] >>
  rw[subst_consts_exprs_map]
QED

Theorem const_subst_raise[local]:
  const_subst_context roots cx env E mods art /\
  IS_SOME (type_stmt env ret (Raise r)) /\ const_cells_agree roots st ==>
  const_computations_related $= (eval_stmt cx (Raise r))
    (eval_stmt cx (Raise (subst_consts_rreason E r))) st
Proof
  strip_tac >> Cases_on `r` >>
  simp[subst_consts_rreason_def]
  >~ [`RaiseReason e`]
  >- (simp[evaluate_def] >> drule_then irule const_subst_expr_then >>
      gvs[type_stmt_def, AllCaseEqs()] >>
      rpt strip_tac >> drule_then (drule_then irule) const_subst_read_then >>
      simp[const_computations_related_eq])
  >~ [`RaiseCustomError err`]
  >- (Cases_on `err` >> rename1 `CustomError ns pos kw` >>
      simp[subst_consts_error_def, evaluate_def, order_custom_error_args_subst] >>
      rpt (CASE_TAC >> simp[const_computations_related_refl]) >>
      match_mp_tac const_computations_related_prefix >> conj_tac
      >- (simp[const_computations_related_eq] >>
          irule const_subst_exprs_eq >> simp[] >>
          qexistsl [`art`,`env`,`mods`,`roots`] >> asm_rewrite_tac[] >>
          gvs[type_stmt_def, AllCaseEqs()] >>
          drule_all frame_ordered_custom_error_typing >> simp[]) >>
      rpt strip_tac >> simp[const_computations_related_refl]) >>
  simp[const_computations_related_refl]
QED

Theorem eval_stmt_assert_raise[local]:
  eval_stmt cx (Assert e AssertBare) =
    bind (eval_expr cx e) (\tv. switch_BoolV cx tv (return ())
      (eval_stmt cx (Raise RaiseBare))) /\
  eval_stmt cx (Assert e AssertUnreachable) =
    bind (eval_expr cx e) (\tv. switch_BoolV cx tv (return ())
      (eval_stmt cx (Raise RaiseUnreachable))) /\
  eval_stmt cx (Assert e (AssertReason se)) =
    bind (eval_expr cx e) (\tv. switch_BoolV cx tv (return ())
      (eval_stmt cx (Raise (RaiseReason se)))) /\
  eval_stmt cx (Assert e (AssertCustomError err)) =
    bind (eval_expr cx e) (\tv. switch_BoolV cx tv (return ())
      (eval_stmt cx (Raise (RaiseCustomError err))))
Proof
  simp[evaluate_def]
QED

Theorem const_subst_assert[local]:
  const_subst_context roots cx env E mods art /\
  IS_SOME (type_stmt env ret (Assert e r)) /\ const_cells_agree roots st ==>
  const_computations_related $= (eval_stmt cx (Assert e r))
    (eval_stmt cx (subst_consts_stmt E (Assert e r))) st
Proof
  strip_tac >>
  `well_typed_expr env e` by (Cases_on `r` >> gvs[type_stmt_def, AllCaseEqs()]) >>
  `?r'. IS_SOME (type_stmt env ret (Raise r')) /\
     subst_consts_rreason E r' = (case subst_consts_areason E r of
       AssertBare => RaiseBare | AssertUnreachable => RaiseUnreachable
     | AssertReason x => RaiseReason x | AssertCustomError x => RaiseCustomError x) /\
     !cx. eval_stmt cx (Assert e r) =
       bind (eval_expr cx e) (\tv. switch_BoolV cx tv (return ())
         (eval_stmt cx (Raise r')))` by
    (Cases_on `r` >> gvs[type_stmt_def, AllCaseEqs(), eval_stmt_assert_raise,
       subst_consts_areason_def, subst_consts_rreason_def]
     >- (qexists `RaiseBare` >> simp[type_stmt_def, subst_consts_rreason_def])
     >- (qexists `RaiseUnreachable` >> simp[type_stmt_def, subst_consts_rreason_def])
     >- (qexists `RaiseReason e'` >> simp[type_stmt_def, subst_consts_rreason_def])
     >> qexists `RaiseCustomError c` >> simp[type_stmt_def, subst_consts_rreason_def]) >>
  `?r''. subst_consts_rreason E r' = r'' /\
     eval_stmt cx (subst_consts_stmt E (Assert e r)) =
       bind (eval_expr cx (subst_consts_expr E e)) (\tv. switch_BoolV cx tv
         (return ()) (eval_stmt cx (Raise r'')))` by
    (Cases_on `r` >> gvs[subst_consts_stmt_def, subst_consts_areason_def,
       eval_stmt_assert_raise]) >>
  gvs[] >> drule_then irule const_subst_expr_then >>
  gvs[type_stmt_def, AllCaseEqs()] >> rpt strip_tac >>
  `const_computations_related $= (eval_stmt cx (Raise r'))
     (eval_stmt cx (Raise (subst_consts_rreason E r'))) s` by
    (irule const_subst_raise >> metis_tac[]) >>
  gvs[] >> irule const_computations_related_switch >>
  simp[const_computations_related_refl] >> metis_tac[]
QED

(* ===== Tuple assignment ===== *)

Theorem const_subst_assign_tuple:
  (!E g roots cx env mods art v st.
     const_subst_context roots cx env E mods art /\ writable_atarget env g /\
     const_cells_agree roots st ==>
     assign_tuple_targets cx (subst_consts_target E g) v st =
     assign_tuple_targets cx g v st) /\
  (!E gs roots cx env mods art vs st.
     const_subst_context roots cx env E mods art /\
     EVERY (writable_atarget env) gs /\ const_cells_agree roots st ==>
     assign_tuple_target_list cx (subst_consts_targets E gs) vs st =
     assign_tuple_target_list cx gs vs st)
Proof
  ho_match_mp_tac subst_consts_target_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac
  >- (simp[subst_consts_target_def, evaluate_def, bind_def] >>
      drule_all writable_atarget_base >> strip_tac >>
      drule_all const_subst_target_place_eq >> simp[evaluate_def, bind_def])
  >- (simp[subst_consts_target_def, evaluate_def] >>
      CASE_TAC >> simp[] >> CASE_TAC >> simp[] >>
      first_x_assum irule >> metis_tac[writable_atarget_tuple])
  >- (Cases_on `vs` >> simp[subst_consts_target_def, evaluate_def])
  >> Cases_on `vs` >> simp[subst_consts_target_def, evaluate_def] >>
  gvs[] >> simp[ignore_bind_def, bind_def] >>
  `assign_tuple_targets cx (subst_consts_target E g) h st =
   assign_tuple_targets cx g h st` by
    (qpat_x_assum `!roots cx env mods art v st. _ ==> assign_tuple_targets _ _ _ _ = _`
       drule_all >> simp[]) >>
  simp[] >> Cases_on `assign_tuple_targets cx g h st` >> Cases_on `q` >> simp[] >>
  first_x_assum irule >> simp[] >> goal_assum (drule_at Any) >>
  metis_tac[const_subst_context_tuple_frame]
QED

Theorem subst_consts_error_exprs:
  custom_error_exprs (subst_consts_error env err) =
  MAP (subst_consts_expr env) (custom_error_exprs err)
Proof
  Cases_on `err` >>
  simp[subst_consts_error_def, custom_error_exprs_def, subst_consts_fields_maps,
       subst_consts_exprs_map]
QED

(* ===== Internal calls ===== *)

Theorem int_calls_expr_when_empty:
  (!u e. int_calls_expr e = [] ==> int_calls_expr_when u e = []) /\
  (!u t. int_calls_target t = [] ==> int_calls_target_when u t = []) /\
  (!u es. int_calls_exprs es = [] ==> int_calls_exprs_when u es = []) /\
  (!u opt. int_calls_opt opt = [] ==> int_calls_opt_when u opt = []) /\
  (!u fs. int_calls_named_exprs fs = [] ==>
          int_calls_named_exprs_when u fs = [])
Proof
  ho_match_mp_tac int_calls_expr_when_ind >>
  simp[int_calls_expr_def, int_calls_expr_when_def] >> rpt strip_tac >>
  rename1 `Call _ ct _ _` >> Cases_on `ct` >>
  gvs[int_calls_expr_def, int_calls_expr_when_def]
QED

Theorem subst_consts_expr_int_calls_when:
  (!env e.
    (!id r. ALOOKUP env id = SOME r ==> int_calls_expr_when u r = []) ==>
    int_calls_expr_when u (subst_consts_expr env e) = int_calls_expr_when u e) /\
  (!env t.
    (!id r. ALOOKUP env id = SOME r ==> int_calls_expr_when u r = []) ==>
    int_calls_target_when u (subst_consts_btarget env t) = int_calls_target_when u t) /\
  (!env es.
    (!id r. ALOOKUP env id = SOME r ==> int_calls_expr_when u r = []) ==>
    int_calls_exprs_when u (subst_consts_exprs env es) = int_calls_exprs_when u es) /\
  (!env opt.
    (!id r. ALOOKUP env id = SOME r ==> int_calls_expr_when u r = []) ==>
    int_calls_opt_when u (subst_consts_opt env opt) = int_calls_opt_when u opt) /\
  (!env fs.
    (!id r. ALOOKUP env id = SOME r ==> int_calls_expr_when u r = []) ==>
    int_calls_named_exprs_when u (subst_consts_fields env fs) =
    int_calls_named_exprs_when u fs)
Proof
  ho_match_mp_tac subst_consts_expr_ind >>
  rpt strip_tac >> res_tac >>
  gvs[subst_consts_expr_def, int_calls_expr_when_def]
  >~ [`Call`] >- (Cases_on `ct` >> gvs[int_calls_expr_when_def])
  >> rpt CASE_TAC >> gvs[int_calls_expr_when_def] >> res_tac
QED

Theorem subst_consts_expr_int_calls =
  INST [``u:bool`` |-> ``T``] subst_consts_expr_int_calls_when


Theorem subst_consts_int_calls_when_all[local]:
  (!id r. ALOOKUP env id = SOME r ==> int_calls_expr_when u r = []) ==>
  (!e. int_calls_expr_when u (subst_consts_expr env e) = int_calls_expr_when u e) /\
  (!t. int_calls_target_when u (subst_consts_btarget env t) = int_calls_target_when u t) /\
  (!es. int_calls_exprs_when u (subst_consts_exprs env es) = int_calls_exprs_when u es) /\
  (!opt. int_calls_opt_when u (subst_consts_opt env opt) = int_calls_opt_when u opt)
Proof
  metis_tac[subst_consts_expr_int_calls_when]
QED

Theorem subst_consts_target_int_calls_when:
  (!env t.
    (!id r. ALOOKUP env id = SOME r ==> int_calls_expr_when u r = []) ==>
    int_calls_atarget_when u (subst_consts_target env t) = int_calls_atarget_when u t) /\
  (!env ts.
    (!id r. ALOOKUP env id = SOME r ==> int_calls_expr_when u r = []) ==>
    int_calls_atargets_when u (subst_consts_targets env ts) = int_calls_atargets_when u ts)
Proof
  ho_match_mp_tac subst_consts_target_ind >>
  rpt strip_tac >> res_tac >>
  drule_then strip_assume_tac subst_consts_int_calls_when_all >>
  gvs[subst_consts_target_def, int_calls_atarget_when_def]
QED

Theorem subst_consts_target_int_calls =
  INST [``u:bool`` |-> ``T``] subst_consts_target_int_calls_when


Theorem subst_consts_stmt_int_calls_when:
  (!env s.
    (!id r. ALOOKUP env id = SOME r ==> int_calls_expr_when u r = []) ==>
    int_calls_stmt_when u (subst_consts_stmt env s) = int_calls_stmt_when u s) /\
  (!env ss.
    (!id r. ALOOKUP env id = SOME r ==> int_calls_expr_when u r = []) ==>
    int_calls_stmts_when u (subst_consts_stmts env ss) = int_calls_stmts_when u ss)
Proof
  ho_match_mp_tac subst_consts_stmt_ind >>
  rpt strip_tac >> res_tac >>
  drule_then strip_assume_tac subst_consts_int_calls_when_all >>
  drule_then assume_tac (cj 1 subst_consts_target_int_calls_when) >>
  gvs[subst_consts_stmt_def, int_calls_stmt_when_def]
  >~ [`subst_consts_iter`]
  >- (Cases_on `it` >> gvs[subst_consts_iter_def, int_calls_iterator_when_def])
  >~ [`subst_consts_areason`]
  >- (Cases_on `r` >>
      gvs[subst_consts_areason_def, int_calls_assert_reason_when_def,
          subst_consts_error_exprs, GSYM subst_consts_exprs_map])
  >~ [`subst_consts_rreason`]
  >- (Cases_on `r` >>
      gvs[subst_consts_rreason_def, int_calls_raise_reason_when_def,
          subst_consts_error_exprs, GSYM subst_consts_exprs_map])
QED

Theorem subst_consts_stmt_int_calls =
  INST [``u:bool`` |-> ``T``] subst_consts_stmt_int_calls_when


Theorem constant_expr_no_internal_calls_when:
  (!e. constant_expr mods e ==> int_calls_expr_when u e = []) /\
  (!es. EVERY (constant_expr mods) es ==> int_calls_exprs_when u es = []) /\
  (!fs. EVERY (constant_expr mods) (MAP SND fs) ==> int_calls_named_exprs_when u fs = [])
Proof
  ho_match_mp_tac const_local_refs_ind >>
  simp[constant_expr_def, int_calls_expr_when_def, SF ETA_ss] >>
  rpt strip_tac >> gvs[SF ETA_ss]
QED

Theorem constant_expr_no_internal_calls =
  INST [``u:bool`` |-> ``T``] constant_expr_no_internal_calls_when


Theorem subst_consts_expr_writeable_calls[local]:
  (!env e.
    (!id r. ALOOKUP env id = SOME r ==> ~emits_writeable_call T r) ==>
    emits_writeable_call T (subst_consts_expr env e) = emits_writeable_call T e) /\
  (!env t.
    (!id r. ALOOKUP env id = SOME r ==> ~emits_writeable_call T r) ==>
    emits_writeable_call_target T (subst_consts_btarget env t) = emits_writeable_call_target T t) /\
  (!env es.
    (!id r. ALOOKUP env id = SOME r ==> ~emits_writeable_call T r) ==>
    emits_writeable_calls T (subst_consts_exprs env es) = emits_writeable_calls T es) /\
  (!env opt.
    (!id r. ALOOKUP env id = SOME r ==> ~emits_writeable_call T r) ==>
    emits_writeable_call_opt T (subst_consts_opt env opt) = emits_writeable_call_opt T opt) /\
  (!env fs.
    (!id r. ALOOKUP env id = SOME r ==> ~emits_writeable_call T r) ==>
    emits_writeable_call_named T (subst_consts_fields env fs) =
    emits_writeable_call_named T fs)
Proof
  ho_match_mp_tac subst_consts_expr_ind >>
  rpt strip_tac >> res_tac >>
  gvs[subst_consts_expr_def, emits_writeable_call_def]
  >> rpt CASE_TAC >> gvs[emits_writeable_call_def] >> res_tac
QED

Theorem subst_consts_writeable_calls_all[local]:
  (!id r. ALOOKUP env id = SOME r ==> ~emits_writeable_call T r) ==>
  (!e. emits_writeable_call T (subst_consts_expr env e) = emits_writeable_call T e) /\
  (!t. emits_writeable_call_target T (subst_consts_btarget env t) = emits_writeable_call_target T t) /\
  (!es. emits_writeable_calls T (subst_consts_exprs env es) = emits_writeable_calls T es) /\
  (!opt. emits_writeable_call_opt T (subst_consts_opt env opt) = emits_writeable_call_opt T opt)
Proof
  metis_tac[subst_consts_expr_writeable_calls]
QED

Theorem subst_consts_target_writeable_calls[local]:
  (!env t.
    (!id r. ALOOKUP env id = SOME r ==> ~emits_writeable_call T r) ==>
    atarget_emits_writeable_call T (subst_consts_target env t) = atarget_emits_writeable_call T t) /\
  (!env ts.
    (!id r. ALOOKUP env id = SOME r ==> ~emits_writeable_call T r) ==>
    atargets_emit_writeable_call T (subst_consts_targets env ts) = atargets_emit_writeable_call T ts)
Proof
  ho_match_mp_tac subst_consts_target_ind >>
  rpt strip_tac >> res_tac >>
  drule_then strip_assume_tac subst_consts_writeable_calls_all >>
  gvs[subst_consts_target_def, atarget_emits_writeable_call_def]
QED

Theorem subst_consts_stmt_writeable_calls[local]:
  (!env s.
    (!id r. ALOOKUP env id = SOME r ==> ~emits_writeable_call T r) ==>
    stmt_emits_writeable_call T (subst_consts_stmt env s) = stmt_emits_writeable_call T s) /\
  (!env ss.
    (!id r. ALOOKUP env id = SOME r ==> ~emits_writeable_call T r) ==>
    stmts_emit_writeable_call T (subst_consts_stmts env ss) = stmts_emit_writeable_call T ss)
Proof
  ho_match_mp_tac subst_consts_stmt_ind >>
  rpt strip_tac >> res_tac >>
  drule_then strip_assume_tac subst_consts_writeable_calls_all >>
  drule_then assume_tac (cj 1 subst_consts_target_writeable_calls) >>
  gvs[subst_consts_stmt_def, stmt_emits_writeable_call_def]
  >~ [`subst_consts_iter`]
  >- (Cases_on `it` >> gvs[subst_consts_iter_def, iterator_emits_writeable_call_def])
  >~ [`subst_consts_areason`]
  >- (Cases_on `r` >>
      gvs[subst_consts_areason_def, assert_reason_emits_writeable_call_def,
          subst_consts_error_exprs, GSYM subst_consts_exprs_map])
  >~ [`subst_consts_rreason`]
  >- (Cases_on `r` >>
      gvs[subst_consts_rreason_def, raise_reason_emits_writeable_call_def,
          subst_consts_error_exprs, GSYM subst_consts_exprs_map])
QED

Theorem constant_expr_no_writeable_calls:
  (!e. constant_expr mods e ==> ~emits_writeable_call T e) /\
  (!es. EVERY (constant_expr mods) es ==> ~emits_writeable_calls T es) /\
  (!fs. EVERY (constant_expr mods) (MAP SND fs) ==> ~emits_writeable_call_named T fs)
Proof
  ho_match_mp_tac const_local_refs_ind >>
  simp[constant_expr_def, emits_writeable_call_def, SF ETA_ss] >>
  rpt strip_tac >> gvs[SF ETA_ss]
QED

Theorem subst_consts_stmts_contain_writeable_call[local]:
  const_subst_context roots cx env E mods art ==>
  stmts_contain_writeable_call ms (subst_consts_stmts E ss) =
  stmts_contain_writeable_call ms ss
Proof
  simp[const_subst_context_def] >> strip_tac >>
  `!id r. ALOOKUP E id = SOME r ==> int_calls_expr r = []` by
    metis_tac[constant_expr_no_internal_calls] >>
  `!id r. ALOOKUP E id = SOME r ==> ~emits_writeable_call T r` by
    metis_tac[constant_expr_no_writeable_calls] >>
  rewrite_tac[stmts_contain_writeable_call_def] >>
  drule_then (fn eq => rewrite_tac[eq]) (cj 2 subst_consts_stmt_int_calls) >>
  drule_then (fn eq => rewrite_tac[eq]) (cj 2 subst_consts_stmt_writeable_calls)
QED

(* ===== Iterators and loops ===== *)

Theorem const_subst_eval_iterator:
  const_subst_context roots cx env E mods art /\
  well_typed_iterator env ty it /\ const_cells_agree roots st ==>
  eval_iterator cx (subst_consts_iter E it) st = eval_iterator cx it st
Proof
  strip_tac >> once_rewrite_tac[EQ_SYM_EQ] >>
  rewrite_tac[GSYM const_computations_related_eq] >>
  Cases_on `it` >> gvs[subst_consts_iter_def, well_typed_iterator_def] >>
  simp[evaluate_def]
  >- (`expr_type (subst_consts_expr E e) = expr_type e` by
        metis_tac[const_subst_typed_annotation] >>
      simp[] >> drule_then irule const_subst_expr_then >> simp[] >>
      rpt strip_tac >> simp[const_computations_related_eq] >>
      drule_then (fn eq => rewrite_tac[eq]) const_results_related_iterator_source >>
      drule_all const_results_related_array_iterator >>
      simp[bind_def]) >>
  drule_then irule const_subst_expr_then >> simp[] >>
  rpt strip_tac >> drule_then (drule_then irule) const_subst_read_then >>
  simp[] >> gen_tac >> drule_then irule const_subst_expr_then >>
  simp[] >> rpt strip_tac >>
  drule_then (drule_then irule) const_subst_read_then >>
  simp[const_computations_related_refl]
QED

Theorem const_subst_eval_for:
  !vs s.
    (!s. const_cells_agree roots s ==>
       eval_stmts cx lbody' s = eval_stmts cx lbody s) /\
    (!s res s'. const_cells_agree roots s /\ eval_stmts cx lbody s = (res,s') ==>
       const_cells_agree roots s') /\
    const_cells_agree roots s ==>
    eval_for cx tyv nm lbody' cur vs s = eval_for cx tyv nm lbody cur vs s
Proof
  Induct >- simp[evaluate_def] >>
  rpt strip_tac >>
  simp[evaluate_def, bind_def] >>
  Cases_on `for_index_in_bounds cx cur (LENGTH vs) s` >>
  rename1 `for_index_in_bounds cx cur (LENGTH vs) s = (test,mid)` >>
  `mid = s` by metis_tac[for_index_in_bounds_state] >>
  qpat_x_assum `mid = s` SUBST_ALL_TAC >>
  Cases_on `test` >> simp[] >> rename1 `INL go` >>
  Cases_on `go` >> simp[bind_def] >>
  Cases_on `read_result cx h s` >> drule read_result_state >> strip_tac >>
  gvs[] >> Cases_on `q` >> simp[] >>
  simp[ignore_bind_def, bind_def, push_scope_with_var_def, return_def,
       finally_def, try_def] >>
  qmatch_goalsub_abbrev_tac `eval_stmts cx lbody' s2` >>
  `const_cells_agree roots s2` by gvs[Abbr `s2`, const_cells_agree_def] >>
  `eval_stmts cx lbody' s2 = eval_stmts cx lbody s2` by metis_tac[] >>
  simp[finally_def, try_def, ignore_bind_def, bind_def] >>
  Cases_on `eval_stmts cx lbody s2` >>
  rename1 `eval_stmts cx lbody s2 = (res2,s3)` >>
  `const_cells_agree roots s3` by metis_tac[] >>
  Cases_on `res2` >> simp[return_def]
  >- (simp[pop_scope_def] >> CASE_TAC >> simp[return_def, raise_def] >>
      first_x_assum irule >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      simp[const_cells_agree_scopes]) >>
  simp[handle_loop_exception_def] >>
  rw[return_def, raise_def, pop_scope_def] >>
  CASE_TAC >> simp[return_def, raise_def] >>
  first_x_assum irule >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  simp[const_cells_agree_scopes]
QED

(* ===== Statements ===== *)

Theorem const_subst_stmt_related[local]:
  (!E s roots cx env mods art ret st.
     const_subst_context roots cx env E mods art /\
     IS_SOME (type_stmt env ret s) /\ const_cells_agree roots st ==>
     const_computations_related $= (eval_stmt cx s)
       (eval_stmt cx (subst_consts_stmt E s)) st) /\
  (!E ss roots cx env mods art ret st.
     const_subst_context roots cx env E mods art /\
     IS_SOME (type_stmts env ret ss) /\ const_cells_agree roots st ==>
     const_computations_related $= (eval_stmts cx ss)
       (eval_stmts cx (subst_consts_stmts E ss)) st)
Proof
  `!bt E roots cx env mods art st. const_subst_context roots cx env E mods art /\
    IS_SOME (type_place_target env bt) /\ const_cells_agree roots st ==>
    eval_target_reference cx bt st =
    eval_target_reference cx (subst_consts_btarget E bt) st` by
    (recInduct base_target_root_ind >>
     simp[subst_consts_expr_def] >> rpt conj_tac >> rpt gen_tac >> rpt strip_tac
     >~ [`eval_target_reference cx (SubscriptTarget inner idx) st`]
     >- (rename1 `IS_SOME (type_place_target env (SubscriptTarget inner idx))` >>
         drule type_place_target_subscript_child >> strip_tac >>
         simp_tac bool_ss [Ntimes evaluate_def 2] >>
         rewrite_tac[GSYM const_computations_related_eq] >>
         irule const_computations_related_prefix >> reverse conj_tac
         >- (simp[const_computations_related_eq] >> metis_tac[]) >>
         rpt strip_tac >> pairarg_tac >> gvs[] >>
         rename1 `eval_target_reference cx inner st = (INL (pv,ancestors),mid)` >>
         `eval_base_place cx inner st = (INL pv,mid)` by
           (simp[cj 1 eval_base_place_reference_bridge] >> goal_assum drule) >>
         `const_cells_agree roots mid` by metis_tac[const_subst_context_base_frame] >>
         simp_tac bool_ss [GSYM bind_assoc] >>
         irule const_computations_related_prefix >> reverse conj_tac
         >- (simp[const_computations_related_eq] >>
             metis_tac[const_subst_expr_observe, cj 1 const_subst_structural]) >>
         simp[const_computations_related_refl]) >>
     drule type_place_target_attribute_child >> strip_tac >>
     simp_tac bool_ss [Ntimes evaluate_def 2] >>
     rewrite_tac[GSYM const_computations_related_eq] >>
     irule const_computations_related_prefix >>
     simp[const_computations_related_eq, const_computations_related_refl] >>
     metis_tac[]) >>
  ho_match_mp_tac subst_consts_stmt_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac
  >~ [`Assert e r`] >- metis_tac[const_subst_assert]
  >~ [`Raise r`] >- (simp[subst_consts_stmt_def] >> metis_tac[const_subst_raise])
  >~ [`Expr e`]
  >- (simp[subst_consts_stmt_def, evaluate_def] >>
      drule_then irule const_subst_expr_then >>
      gvs[type_stmt_def, AllCaseEqs()] >> rpt strip_tac >>
      drule const_results_related_hashmap_ref >>
      simp[const_computations_related_refl])
  >~ [`Return opt`]
  >- (Cases_on `opt` >>
      simp[subst_consts_stmt_def, subst_consts_expr_def, evaluate_def,
           const_computations_related_refl] >>
      drule_then irule const_subst_expr_then >>
      gvs[type_stmt_def, AllCaseEqs()] >> rpt strip_tac >>
      drule_then (drule_then irule) const_subst_read_then >>
      simp[const_computations_related_refl])
  >~ [`Log ns es`]
  >- (simp[subst_consts_stmt_def, evaluate_def] >>
      match_mp_tac const_computations_related_prefix >>
      simp[const_computations_related_refl, const_computations_related_eq] >>
      drule_then irule const_subst_exprs_eq >>
      gvs[type_stmt_def, optionTheory.IS_SOME_EXISTS, AllCaseEqs()])
  >~ [`AnnAssign nm ty e`]
  >- (simp[subst_consts_stmt_def, evaluate_def] >>
      match_mp_tac const_computations_related_prefix >>
      simp[const_computations_related_refl] >> rpt strip_tac >>
      `s = st` by
        (qpat_x_assum `lift_option_type _ _ _ = _` mp_tac >>
         rewrite_tac[lift_option_type_def] >> CASE_TAC >>
         simp[return_def, raise_def]) >>
      gvs[] >> drule_then irule const_subst_expr_then >>
      gvs[type_stmt_def, optionTheory.IS_SOME_EXISTS, AllCaseEqs()] >> rpt strip_tac >>
      drule_then (drule_then irule) const_subst_read_then >>
      simp[const_computations_related_refl])
  >~ [`AugAssign ty bt bop e`]
  >- (simp[subst_consts_stmt_def, evaluate_def] >>
      drule_all typed_augassign_target >> strip_tac >>
      match_mp_tac const_computations_related_prefix >> conj_tac
      >- (simp[const_computations_related_eq] >>
          drule_all const_subst_target_place_eq >> simp[evaluate_def]) >>
      rpt strip_tac >>
      `const_cells_agree roots s` by
        (irule const_subst_context_target_frame >>
         simp[ETA_AX, GSYM eval_target_place_eq, Once evaluate_def] >> metis_tac[]) >>
      BETA_TAC >> match_mp_tac const_computations_related_prefix >>
      simp[const_computations_related_refl] >> rpt strip_tac >>
      drule read_place_state >> strip_tac >> gvs[] >>
      match_mp_tac const_computations_related_prefix >>
      simp[const_computations_related_refl] >> rpt strip_tac >>
      drule place_type_value_state >> strip_tac >> gvs[] >>
      drule_then irule const_subst_expr_then >>
      gvs[type_stmt_def, optionTheory.IS_SOME_EXISTS, AllCaseEqs()] >> rpt strip_tac >>
      drule_then (drule_then irule) const_subst_read_then >>
      simp[const_computations_related_refl])
  >~ [`Assign tgt e`]
  >- (drule_all typed_assign_target >> strip_tac >>
      `well_typed_expr env e` by gvs[type_stmt_def, AllCaseEqs()] >>
      Cases_on `tgt` >>
      simp[subst_consts_stmt_def, subst_consts_target_def, evaluate_def] >>
      drule_then irule const_subst_expr_then >> simp[] >>
      rpt strip_tac >>
      drule_then (drule_then irule) const_subst_read_then >> simp[] >> gen_tac
      >- (match_mp_tac const_computations_related_prefix >>
          simp[const_computations_related_refl, const_computations_related_eq] >>
          drule typed_base_atarget >> strip_tac >>
          drule_all const_subst_target_place_eq >> simp[evaluate_def]) >>
      simp[const_computations_related_eq] >>
      `writable_atarget env (TupleTarget l)` by
        metis_tac[writable_atarget_def] >>
      drule writable_atarget_tuple >> strip_tac >>
      `!vs. assign_tuple_target_list cx (subst_consts_targets E l) vs s =
            assign_tuple_target_list cx l vs s` by
        (gen_tac >> irule (cj 2 const_subst_assign_tuple) >> metis_tac[]) >>
      Cases_on `v` >~ [`ArrayV av`] >- (Cases_on `av` >> simp[]) >> simp[])
  >~ [`If e ss1 ss2`]
  >- (simp[subst_consts_stmt_def, evaluate_def] >>
      drule_then irule const_subst_expr_then >>
      gvs[type_stmt_def, AllCaseEqs()] >> rpt strip_tac >>
      simp[const_computations_related_eq, bind_def, ignore_bind_def,
           push_scope_def, return_def] >>
      irule const_subst_finally_eq >>
      qmatch_goalsub_abbrev_tac `switch_BoolV cx p _ _ s2` >>
      `const_cells_agree roots s2` by gvs[Abbr `s2`, const_cells_agree_def] >>
      rewrite_tac[GSYM const_computations_related_eq] >>
      irule const_computations_related_switch >> simp[] >> metis_tac[])
  >~ [`For nm ty it n lbody`]
  >- (simp[subst_consts_stmt_def, evaluate_def] >>
      `well_typed_iterator env ty it /\
       IS_SOME (type_stmts (extend_local env nm ty F) ret lbody)` by
        gvs[type_stmt_def, AllCaseEqs()] >>
      match_mp_tac const_computations_related_prefix >>
      simp[const_computations_related_refl] >> rpt strip_tac >>
      `s = st` by
        (qpat_x_assum `lift_option_type _ _ _ = _` mp_tac >>
         rewrite_tac[lift_option_type_def] >> CASE_TAC >>
         simp[return_def, raise_def]) >>
      gvs[] >>
      match_mp_tac const_computations_related_prefix >> conj_tac
      >- (simp[const_computations_related_eq] >>
          metis_tac[const_subst_eval_iterator]) >>
      rpt strip_tac >>
      rename1 `eval_iterator cx it _ = (INL iv,s1)` >>
      `const_cells_agree roots s1` by
        (drule_all const_subst_context_iterator_frame >> simp[]) >>
      `for_rereads_length cx (subst_consts_stmts E lbody) =
       for_rereads_length cx lbody` by
        (simp[for_rereads_length_def] >> irule subst_consts_stmts_contain_writeable_call >>
         metis_tac[]) >>
      `const_subst_context roots cx (extend_local env nm ty F) E mods art` by
        metis_tac[const_subst_context_extend_local] >>
      `!s. const_cells_agree roots s ==>
         eval_stmts cx (subst_consts_stmts E lbody) s = eval_stmts cx lbody s` by
        metis_tac[const_computations_related_eq] >>
      `!s res s'. const_cells_agree roots s /\ eval_stmts cx lbody s = (res,s') ==>
         const_cells_agree roots s'` by metis_tac[const_subst_context_stmts_frame] >>
      Cases_on `iv` >>
      simp[pairTheory.UNCURRY, const_computations_related_eq, ignore_bind_def, bind_def,
           check_def, assert_def] >>
      rw[return_def, raise_def] >>
      CONV_TAC SYM_CONV >> irule const_subst_eval_for >> qexists `roots` >>
      asm_simp_tac bool_ss [] >> first_assum ACCEPT_TAC)
  >~ [`eval_stmts cx []`]
  >- simp[subst_consts_stmt_def, const_computations_related_refl]
  >~ [`eval_stmts cx (s::ss)`]
  >- (simp[subst_consts_stmt_def, evaluate_def] >>
      gvs[type_stmt_def, optionTheory.IS_SOME_EXISTS, AllCaseEqs()] >>
      simp[ignore_bind_def] >>
      match_mp_tac const_computations_related_prefix >> conj_tac
      >- (first_x_assum irule >>
          qexistsl [`art`,`env`,`mods`,`ret`,`roots`] >> simp[]) >>
      rpt strip_tac >> BETA_TAC >>
      qmatch_asmsub_rename_tac `eval_stmt cx s st = (_, s1)` >>
      `IS_SOME (type_stmt env ret s)` by simp[] >>
      drule_all const_subst_context_stmt_frame >> strip_tac >>
      drule_all const_subst_context_type_stmt >> strip_tac >>
      first_x_assum irule >>
      qexistsl [`art`,`env'`,`mods`,`ret`,`roots`] >> simp[]) >>
  simp[subst_consts_stmt_def, const_computations_related_refl] >>
  rename1 `IS_SOME (type_stmt env ret (_ bt e))` >>
  `well_typed_expr env e /\ IS_SOME (type_place_target env bt)` by
    (qpat_x_assum `IS_SOME (type_stmt _ _ _)` mp_tac >>
     simp[type_stmt_def, optionTheory.IS_SOME_EXISTS, AllCaseEqs()] >>
     rpt strip_tac >> gvs[]) >>
  drule_all_then assume_tac
    (Q.INST [`bt` |-> `bt`, `e` |-> `e`] const_subst_target_argument_rechecks) >>
  `const_computations_related $= (eval_target_reference cx bt)
     (eval_target_reference cx (subst_consts_btarget E bt)) st` by
    (simp[const_computations_related_eq] >> metis_tac[]) >>
  simp_tac bool_ss [subst_consts_stmt_def, Ntimes evaluate_def 2] >>
  irule const_computations_related_prefix >> simp[] >>
  rpt strip_tac >>
  rename1 `eval_target_reference cx bt st = (INL target_ref,_)` >>
  PairCases_on `target_ref` >> gvs[] >>
  rename1 `eval_target_reference cx bt st = (INL (pv,ancestors),mid)` >>
  `eval_base_place cx bt st = (INL pv,mid)` by
    (simp[cj 1 eval_base_place_reference_bridge] >> goal_assum drule) >>
  `const_cells_agree roots mid` by metis_tac[const_subst_context_base_frame] >>
  irule const_computations_related_prefix >> simp[const_computations_related_refl] >>
  rpt strip_tac >> drule vyperPlaceFramesTheory.get_place_state >> strip_tac >> gvs[] >>
  drule_then irule const_subst_expr_then >> simp[] >> rpt strip_tac >>
  drule_then (drule_then irule) const_subst_read_then >>
  simp[const_computations_related_refl]
QED

Theorem const_subst_eval_stmt:
  const_subst_context roots cx env E mods art /\
  IS_SOME (type_stmt env ret s) /\ const_cells_agree roots st ==>
  eval_stmt cx (subst_consts_stmt E s) st = eval_stmt cx s st
Proof
  strip_tac >> drule_all (cj 1 const_subst_stmt_related) >>
  simp[const_computations_related_eq]
QED

Theorem const_subst_eval_stmts:
  const_subst_context roots cx env E mods art /\
  IS_SOME (type_stmts env ret ss) /\ const_cells_agree roots st ==>
  eval_stmts cx (subst_consts_stmts E ss) st = eval_stmts cx ss st
Proof
  strip_tac >> drule_all (cj 2 const_subst_stmt_related) >>
  simp[const_computations_related_eq]
QED

Theorem const_subst_eval_exprs:
  const_subst_context roots cx env E mods art /\ well_typed_exprs env es /\
  const_cells_agree roots st ==>
  eval_exprs cx (subst_consts_exprs E es) st = eval_exprs cx es st
Proof
  metis_tac[const_subst_exprs_eq]
QED

Theorem const_subst_external_defaults:
  const_subst_context roots cx env E mods art /\ well_typed_exprs env es /\
  const_cells_agree roots st ==>
  eval_external_defaults cx (subst_consts_exprs E es) st =
  eval_external_defaults cx es st
Proof
  strip_tac >> simp[eval_external_defaults_run] >>
  `const_cells_agree roots (st with scopes := [FEMPTY])` by
    simp[const_cells_agree_scopes] >>
  drule_all const_subst_eval_exprs >> simp[]
QED

(* ===== Internal calls: the callee frame ===== *)

Theorem stk_state_funs[local]:
  get_storage_backend (cx with stk := s) = get_storage_backend cx /\
  get_immutables (cx with stk := s) = get_immutables cx /\
  read_storage_slot (cx with stk := s) = read_storage_slot cx
Proof
  simp[FUN_EQ_THM, get_storage_backend_stk, get_immutables_stk,
       read_storage_slot_stk]
QED

Theorem resolve_array_element_stk[local]:
  !cx tr slot tv subs.
    resolve_array_element (cx with stk := s) tr slot tv subs =
    resolve_array_element cx tr slot tv subs
Proof
  ho_match_mp_tac resolve_array_element_ind >>
  rw[resolve_array_element_def, stk_state_funs]
QED

Theorem resolve_array_element_stk_fun[local]:
  resolve_array_element (cx with stk := s) = resolve_array_element cx
Proof
  simp[FUN_EQ_THM, resolve_array_element_stk]
QED

Theorem read_result_stk[local]:
  read_result (cx with stk := s) = read_result cx
Proof
  simp[FUN_EQ_THM, oneline read_result_def, oneline read_place_def,
       stk_state_funs]
QED

Theorem select_result_stk[local]:
  select_result (cx with stk := s) = select_result cx
Proof
  simp[FUN_EQ_THM, oneline select_result_def, oneline extend_place_def,
       oneline extend_storage_place_def, oneline place_type_value_def,
       oneline read_place_def, get_tenv_stk, stk_state_funs,
       resolve_array_element_stk_fun]
QED

Theorem result_array_length_stk[local]:
  result_array_length (cx with stk := s) = result_array_length cx
Proof
  simp[FUN_EQ_THM, oneline result_array_length_def, stk_state_funs,
       read_result_stk]
QED

Theorem evaluate_builtin_stk[local]:
  evaluate_builtin (cx with stk := s) = evaluate_builtin cx
Proof
  simp[FUN_EQ_THM, evaluate_builtin_def, get_tenv_stk]
QED

Theorem evaluate_self_codesize_stk[local]:
  evaluate_self_codesize (cx with stk := s) = evaluate_self_codesize cx
Proof
  simp[FUN_EQ_THM] >> gen_tac >> Cases_on `x` >>
  TRY (Cases_on `t`) >> TRY (Cases_on `h`) >>
  simp[vyperContextTheory.evaluate_self_codesize_def]
QED

Theorem evaluate_type_builtin_oneline[local] =
  oneline evaluate_type_builtin_def

Theorem evaluate_type_builtin_stk[local]:
  evaluate_type_builtin (cx with stk := s) = evaluate_type_builtin cx
Proof
  simp[FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC[evaluate_type_builtin_oneline] >>
  REWRITE_TAC[get_tenv_stk]
QED

Theorem eval_exprs_stk_from_elements[local]:
  !es. (!e. MEM e es ==> !st. eval_expr (cx with stk := s) e st = eval_expr cx e st) ==>
  !st. eval_exprs (cx with stk := s) es st = eval_exprs cx es st
Proof
  Induct >> simp[evaluate_def] >> rpt strip_tac >>
  simp[bind_def, read_result_stk] >>
  Cases_on `eval_expr cx h st` >> Cases_on `q` >> simp[] >>
  Cases_on `read_result cx x r` >> Cases_on `q` >> simp[]
QED

Theorem subscript_reads_base_stk[local]:
  subscript_reads_base (cx with stk := s) = subscript_reads_base cx
Proof
  simp[FUN_EQ_THM, subscript_reads_base_def]
QED

Theorem constant_builtin_code_slice_source[local]:
  constant_builtin bt ==> code_slice_source bt es = NONE
Proof
  Cases_on `code_slice_source bt es` >> simp[] >> rename1 `SOME p` >>
  PairCases_on `p` >> gvs[code_slice_source_SOME, constant_builtin_def]
QED

Theorem constant_expr_eval_stk:
  !mods e. constant_expr mods e ==>
    !st. eval_expr (cx with stk := s) e st = eval_expr cx e st
Proof
  ho_match_mp_tac constant_expr_ind >>
  rw[constant_expr_def] >> simp[evaluate_def]
  >~ [`lookup_global`] >- simp[lookup_global_stk]
  >~ [`lookup_flag_mem _ key _`] >-
    (PairCases_on `key` >> simp[lookup_flag_mem_def, get_module_code_def])
  >~ [`conditional_result`]
  >- (`conditional_result (cx with stk := s) = conditional_result cx` by
        simp[FUN_EQ_THM, oneline conditional_result_def, oneline read_place_def,
             oneline place_type_value_def, get_tenv_stk, stk_state_funs] >>
      gvs[switch_BoolV_def, read_result_stk, bind_def, COND_RATOR])
  >~ [`StructLit`]
  >- (rename1 `StructLit _ ns kes` >> PairCases_on `ns` >> simp[evaluate_def, bind_def] >>
      `!st. eval_exprs (cx with stk := s) (MAP SND kes) st =
            eval_exprs cx (MAP SND kes) st` by
        (irule eval_exprs_stk_from_elements >> gvs[EVERY_MEM]) >>
      simp[])
  >~ [`ValueSubscript`]
  >- gvs[bind_def, read_result_stk, select_result_stk, subscript_reads_base_stk]
  >~ [`AttrSubscript`]
  >- gvs[bind_def, select_result_stk]
  >~ [`builtin_args_length_ok`]
  >- (`!st. eval_exprs (cx with stk := s) es st = eval_exprs cx es st` by
        (irule eval_exprs_stk_from_elements >> gvs[EVERY_MEM]) >>
      drule_then (qspec_then `es` assume_tac) constant_builtin_code_slice_source >>
      Cases_on `bt = Len`
      >- (Cases_on `es` >>
          gvs[builtin_args_length_ok_def, type_check_def, assert_def,
              bind_def, ignore_bind_def, result_array_length_stk]) >>
      Cases_on `is_self_codesize bt es` >>
      gvs[bind_def, ignore_bind_def, COND_RATOR, get_tenv_stk, evaluate_builtin_stk,
          vyperContextTheory.is_self_codesize_def,
          vyperContextTheory.evaluate_self_codesize_def,
          evaluate_self_codesize_stk])
  >~ [`evaluate_type_builtin`]
  >- (`!st. eval_exprs (cx with stk := s) es st = eval_exprs cx es st` by
        (irule eval_exprs_stk_from_elements >> gvs[EVERY_MEM]) >>
      gvs[bind_def, ignore_bind_def, evaluate_type_builtin_stk])
QED

Theorem const_results_related_stk[local]:
  const_results_related roots (cx with stk := s) = const_results_related roots cx
Proof
  simp[FUN_EQ_THM, const_results_related_def, const_result_at_def, get_tenv_stk]
QED

Theorem const_subst_context_stk:
  const_subst_context roots cx env E mods art /\
  (!id r. ALOOKUP E id = SOME r ==> constant_expr mods r) ==>
  const_subst_context roots (cx with stk := s) env E mods art
Proof
  simp[const_subst_context_def, get_module_code_stk, get_tenv_stk, const_results_related_stk,
       lookup_global_stk] >>
  rpt strip_tac >> res_tac >> simp[] >>
  qexists `pv` >> simp[] >> rpt strip_tac >>
  drule constant_expr_eval_stk >> simp[]
QED

Theorem const_subst_context_function_entry:
  const_subst_context roots cx env E mods art /\
  check_contract mode cx.layouts cx.txn.target mods = SOME art /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\ frame_maps env art ==>
  !src vis args.
    const_subst_context roots cx (function_entry_env art mods src vis args) E mods art
Proof
  strip_tac >> rpt gen_tac >> gvs[const_subst_context_def, frame_maps_def] >>
  `(function_entry_env art mods src vis args).toplevel_vtypes =
     art.cta_toplevel_vtypes /\
   (function_entry_env art mods src vis args).type_defs =
     type_env_all_modules mods` by
    simp[function_entry_env_def, artifact_env_def,
         vyperTypeContractContextTheory.FOLDL_extend_local_args_static] >>
  simp[function_entry_constant_maps] >> rpt conj_tac
  >- (drule get_tenv_sources >> simp[])
  >- (rpt strip_tac >> irule checked_frame_context_transport >>
      simp[frame_maps_def, function_entry_constant_maps] >> metis_tac[])
  >> rpt strip_tac >> res_tac >> gvs[] >>
  `FLOOKUP art.cta_bare_globals (NONE,id) = SOME (expr_type r)` by
    (first_x_assum drule >> simp[]) >>
  drule check_contract_bare_globals_consistent_checked >>
  disch_then (qspecl_then [`cx.txn`,`cx.sources`,`cx.layouts`,`NONE`,`id`,
                           `expr_type r`] mp_tac) >>
  simp[] >> strip_tac >> simp[]
QED

Theorem const_subst_intcall_body:
  const_subst_context roots cx env E mods art /\
  (!id r. ALOOKUP E id = SOME r ==> constant_expr mods r) /\
  check_contract mode cx.layouts cx.txn.target mods = SOME art /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\ frame_maps env art /\
  IS_SOME (type_stmts (function_entry_env art mods NONE vis args) ret ss) /\
  const_cells_agree roots st ==>
  eval_stmts (cx with stk updated_by CONS (NONE,fn)) (subst_consts_stmts E ss) st =
  eval_stmts (cx with stk updated_by CONS (NONE,fn)) ss st
Proof
  strip_tac >>
  `cx with stk updated_by CONS (NONE,fn) = cx with stk := (NONE,fn)::cx.stk` by
    simp[vyperContextTheory.evaluation_context_component_equality] >>
  pop_assum SUBST1_TAC >>
  irule const_subst_eval_stmts >> goal_assum (drule_at Any) >>
  qexistsl [`art`,`function_entry_env art mods NONE vis args`,`mods`,`ret`] >>
  simp[] >>
  drule_all const_subst_context_function_entry >>
  disch_then (qspecl_then [`NONE`,`vis`,`args`] assume_tac) >>
  drule const_subst_context_stk >> impl_tac >- metis_tac[] >> simp[]
QED

Theorem module_consts_env_constant_expr:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods NONE = SOME tops /\
  constants_fold_module mods imms NONE tops FEMPTY = SOME A /\
  ALOOKUP (module_consts_env tops []) id = SOME r ==>
  constant_expr mods r
Proof
  strip_tac >> drule_all checked_module_consts_env_agrees >>
  simp[const_acc_agrees_def] >> metis_tac[]
QED

Theorem module_consts_intcall_body:
  const_subst_context roots cx env (module_consts_env tops []) mods art /\
  check_contract cx.in_deploy cx.layouts cx.txn.target mods = SOME art /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  ALOOKUP mods NONE = SOME tops /\
  constants_fold_module mods imms NONE tops FEMPTY = SOME A /\
  frame_maps env art /\
  well_typed_expr env (Call ty (IntCall abstract (NONE,fn)) es drv) /\
  get_module_code cx NONE = SOME ts /\
  lookup_callable_function cx.in_deploy fn ts = SOME (mut,nr,args,dflts,ret,ss) /\
  const_cells_agree roots st ==>
  eval_stmts (cx with stk updated_by CONS (NONE,fn))
    (subst_consts_stmts (module_consts_env tops []) ss) st =
  eval_stmts (cx with stk updated_by CONS (NONE,fn)) ss st
Proof
  strip_tac >>
  mp_tac (Q.INST [`mode` |-> `cx.in_deploy`, `call_src` |-> `NONE`]
    (SPEC_ALL checked_intcall_static)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  irule const_subst_intcall_body >>
  qexistsl [`args`,`art`,`env`,`cx.in_deploy`,`mods`,`ret`,`roots`,`vis`] >>
  simp[] >> metis_tac[module_consts_env_constant_expr]
QED
Theorem module_consts_intcall_defaults:
  const_subst_context roots cx env (module_consts_env tops []) mods art /\
  check_contract cx.in_deploy cx.layouts cx.txn.target mods = SOME art /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  ALOOKUP mods NONE = SOME tops /\
  constants_fold_module mods imms NONE tops FEMPTY = SOME A /\
  frame_maps env art /\
  well_typed_expr env (Call ty (IntCall abstract (NONE,fn)) es drv) /\
  get_module_code cx NONE = SOME ts /\
  lookup_callable_function cx.in_deploy fn ts = SOME (mut,nr,args,dflts,ret,ss) /\
  const_cells_agree roots st ==>
  eval_exprs (cx with stk updated_by CONS (NONE,fn))
    (DROP n (subst_consts_exprs (module_consts_env tops []) dflts)) st =
  eval_exprs (cx with stk updated_by CONS (NONE,fn)) (DROP n dflts) st
Proof
  strip_tac >>
  mp_tac (Q.INST [`mode` |-> `cx.in_deploy`, `call_src` |-> `NONE`]
    (SPEC_ALL checked_intcall_static)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  drule_all const_subst_context_function_entry >>
  disch_then (qspecl_then [`NONE`,`vis`,`args`] assume_tac) >>
  qabbrev_tac `denv = defaults_env (function_entry_env art mods NONE vis args)` >>
  `const_subst_context roots cx denv (module_consts_env tops []) mods art` by
    (irule const_subst_context_static >>
     qpat_assum `const_subst_context roots cx (function_entry_env _ _ _ _ _) _ _ _`
       (irule_at Any) >>
     simp[Abbr `denv`, defaults_env_def]) >>
  `const_subst_context roots (cx with stk updated_by CONS (NONE,fn))
     denv (module_consts_env tops []) mods art` by
    (`cx with stk updated_by CONS (NONE,fn) = cx with stk := (NONE,fn)::cx.stk` by
       simp[vyperContextTheory.evaluation_context_component_equality] >>
     pop_assum SUBST1_TAC >> irule const_subst_context_stk >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
       rpt strip_tac >> drule_all_then ACCEPT_TAC module_consts_env_constant_expr]) >>
  `well_typed_exprs denv (DROP n dflts)` by
    (irule (cj 2 frame_well_typed_exprs_slices) >> simp[]) >>
  `DROP n (subst_consts_exprs (module_consts_env tops []) dflts) =
     subst_consts_exprs (module_consts_env tops []) (DROP n dflts)` by
    simp[subst_consts_exprs_map, MAP_DROP] >>
  pop_assum SUBST1_TAC >>
  metis_tac[const_subst_eval_exprs]
QED
