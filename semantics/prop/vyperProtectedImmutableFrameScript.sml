(* Pointwise immutable-cell frames, including constructor execution. *)
Theory vyperProtectedImmutableFrame
Ancestors
  list pair option finite_map alist vyperState vyperContext
  vyperInterpreter vyperBareGlobalName vyperPlaceFrames
  vyperScopePreservation vyperImmutablesPreservation
  vyperRuntimeWriteSafety vyperMachineFrame
  vyperStoragePlaceProvenance vyperCallOutcomeFrame vyperAST
  vyperTypeSystem vyperMisc vyperEvalFrame vyperStatePreservation
  vyperCreateFrame vyperLookupStorage
Libs evalWalkLib

Theorem write_place_protected_cell:
  write_place cx pl v st = (res,st') /\
  (!src id path. pl = ImmutablePlace src id path ==> ~protected src id) ==>
  !sid nm. protected sid nm ==>
  lookup_immutable cx st' sid nm = lookup_immutable cx st sid nm
Proof
  rpt strip_tac >>
  irule vyperBareGlobalNameTheory.lookup_immutable_write_other >>
  goal_assum (drule_at Any) >> metis_tac[pairTheory.PAIR_EQ]
QED

Theorem pop_place_protected_cell:
  pop_place cx pl st = (res,st') /\
  (!src id path. pl = ImmutablePlace src id path ==> ~protected src id) ==>
  !sid nm. protected sid nm ==>
  lookup_immutable cx st' sid nm = lookup_immutable cx st sid nm
Proof
  rpt strip_tac >>
  irule vyperBareGlobalNameTheory.pop_place_immutable_other >>
  goal_assum (drule_at Any) >> metis_tac[pairTheory.PAIR_EQ]
QED

Theorem eval_name_target_memory_root:
  eval_base_place cx (NameTarget id) st = (INL operand,st') ==>
  operand = PlaceR (MemoryPlace id [])
Proof
  simp[Once eval_base_place_eqs, Once evaluate_def, bind_def, ignore_bind_def, get_scopes_def,
       type_check_def, assert_def, check_def, return_def, raise_def,
       AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
QED

(* Stack changes select a caller but do not change the immutable address. *)
Theorem lookup_immutable_stk[simp]:
  lookup_immutable (cx with stk := stk) st sid nm =
  lookup_immutable cx st sid nm
Proof
  simp[lookup_immutable_def]
QED

(* A frame is address-local: internal calls may change the stack, never txn. *)
val protected_relation = ``\(s:evaluation_state) (t:evaluation_state).
  !sid nm. protected sid nm ==>
    lookup_immutable cx t sid nm = lookup_immutable cx s sid nm``;
Theorem protected_machine_frame_storage_backend[local]:
  state_rel_frame machine_frame (get_storage_backend cx tr)
Proof
  simp[state_rel_frame_result] >> rpt strip_tac >>
  drule vyperStorageBackendTheory.get_storage_backend_state >> simp[machine_frame_def]
QED

val protected_frame_net =
  let
    val leaves = [machine_frame_primitives, machine_frame_read_result,
      machine_frame_read_results, machine_frame_reads, machine_frame_select_result,
      machine_frame_extend_place, machine_frame_get_place, machine_frame_read_place,
      machine_frame_place_type_value, machine_frame_new_variable,
      machine_frame_next_gas_reading, machine_frame_precompile_call_success,
      machine_frame_handlers, machine_frame_push_function,
      machine_frame_pop_function, machine_frame_unchanged_reads,
      machine_frame_array_iterator_results, machine_frame_for_index_in_bounds,
      machine_frame_recheck_target_indices, protected_machine_frame_storage_backend]
    fun leaf th = (subst [``machine_frame`` |-> protected_relation] (concl th),
      irule state_rel_frame_machine >> conj_tac
      >- simp[machine_frame_def, lookup_immutable_def] >> MATCH_ACCEPT_TAC th)
  in evalWalkLib.walk_net
    (map SPEC_ALL [state_rel_frame_bind_guarded, state_rel_frame_try,
      state_rel_frame_finally, state_rel_frame_finally_unless_halt])
    (map leaf (List.concat (map (CONJUNCTS o SPEC_ALL) leaves))) end;
val protected_frame_result = BETA_RULE
  (ISPEC protected_relation (Q.GEN `R` state_rel_frame_result));
val PROTECTED_GUARDS =
  qpat_assum `!sid fn ts mut nr args ds rt body.
    get_module_code cx sid = SOME ts /\ _ ==> _`
    (fn th => RULE_ASSUM_TAC (REWRITE_RULE [EQT_INTRO th]) >> assume_tac th);
val PROTECTED_IH =
  PROTECTED_GUARDS >>
  RULE_ASSUM_TAC (REWRITE_RULE [GSYM protected_frame_result]) >>
  evalWalkLib.IH_TAC {stop = K false, normalise = SIMP_RULE bool_ss
    [oneTheory.one, ignore_bind_def, FST, SND, pair_case_thm, UNCURRY,
     lock_if_nr_def, unlock_if_nr_def, lookup_immutable_stk, get_module_code_stk]};
val PROTECTED_FORWARD_IH =
  RULE_ASSUM_TAC (REWRITE_RULE [GSYM protected_frame_result]) >>
  evalWalkLib.FORWARD_IH_TAC {normalise = SIMP_RULE (srw_ss())
    [oneTheory.one, FST, SND, lock_if_nr_def, is_view_mut_def, ignore_bind_def,
     lookup_immutable_stk, get_module_code_stk, lookup_immutable_def]};
(* Close transitivity without scanning unrelated execution hypotheses. *)
val PROTECTED_TRANSITIVITY =
  let
    fun beta tm = rhs (concl (QCONV (DEPTH_CONV BETA_CONV) tm))
    val key = beta ``!s t u. ^protected_relation s t /\
      ^protected_relation t u ==> ^protected_relation s u``
  in fn g as (_,w) =>
    if can (match_term key) (beta w) then
      (POP_ASSUM_LIST (K all_tac) >> BETA_TAC >>
       rpt strip_tac >> metis_tac[]) g
    else NO_TAC g
  end;
val PROTECTED_STEP = evalWalkLib.STEP
  {net = protected_frame_net, at = RAND_CONV,
   unfolds = [switch_BoolV_def, ignore_bind_def,
     vyperCreateTheory.eval_create_operands_def],
   intros = [PROTECTED_TRANSITIVITY,
     CONV_TAC (HO_REWR_CONV FORALL_PROD), gen_tac, strip_tac,
     conj_tac, CONV_TAC (RAND_CONV ETA_CONV)],
   fallbacks = [PROTECTED_IH, evalWalkLib.NORMALISE_IH_TAC PROTECTED_IH,
     first_assum (fn th => irule th >> rpt conj_tac >>
       first_assum MATCH_ACCEPT_TAC)]};
val PROTECTED_CASE = evalWalkLib.EVAL_CASE all_tac PROTECTED_STEP;

Theorem protected_base_reference[local]:
  (!st res st'. eval_base_place cx t st = (res,st') ==>
      ^protected_relation st st' /\
      (!sid nm path. res = INL (PlaceR (ImmutablePlace sid nm path)) ==>
        ~protected sid nm)) <=>
  (!st res st'. eval_target_reference cx t st = (res,st') ==>
      ^protected_relation st st' /\
      (!sid nm path anc. res = INL (PlaceR (ImmutablePlace sid nm path),anc) ==>
        ~protected sid nm))
Proof
  iff_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- (Cases_on `res` >- (PairCases_on `x` >>
        metis_tac[eval_base_place_reference_bridge]) >>
      metis_tac[eval_base_place_reference_bridge, sumTheory.sum_distinct]) >>
  Cases_on `res` >>
  metis_tac[eval_base_place_reference_bridge, sumTheory.sum_distinct]
QED

Theorem protected_reference_frame[local]:
  (!st res st'. eval_target_reference cx t st = (res,st') ==>
      ^protected_relation st st' /\
      (!sid nm path anc. res = INL (PlaceR (ImmutablePlace sid nm path),anc) ==>
        ~protected sid nm)) ==>
  state_rel_frame ^protected_relation (eval_target_reference cx t)
Proof
  simp[protected_frame_result]
QED

Theorem protected_get_place_success[local]:
  get_place pv st = (INL p,st') ==> pv = PlaceR p
Proof
  Cases_on `pv` >> simp[get_place_def, return_def, raise_def]
QED

Theorem protected_extend_reference[local]:
  bind (extend_place cx pv sb) (\p. return (p,ancestors)) st = (res,st') /\
  (!sid nm path. pv = PlaceR (ImmutablePlace sid nm path) ==> ~protected sid nm) ==>
  ^protected_relation st st' /\
  (!sid nm path anc. res = INL (PlaceR (ImmutablePlace sid nm path),anc) ==>
    ~protected sid nm)
Proof
  simp[bind_def, return_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  metis_tac[state_rel_frame_at, machine_frame_extend_place, machine_frame_def,
            lookup_immutable_def, extend_place_immutable_root]
QED

Theorem protected_write_frame[local]:
  (!sid nm path. p = ImmutablePlace sid nm path ==> ~protected sid nm) ==>
  state_rel_frame ^protected_relation (write_place cx p v)
Proof
  simp[protected_frame_result] >> metis_tac[write_place_protected_cell]
QED

Theorem protected_append_frame[local]:
  (!sid nm path. p = ImmutablePlace sid nm path ==> ~protected sid nm) ==>
  state_rel_frame ^protected_relation (append_place cx p v)
Proof
  strip_tac >> Cases_on `p`
  >- (simp[protected_frame_result] >>
      metis_tac[append_storage_place_scopes_immutables, lookup_immutable_def]) >>
  simp_tac bool_ss [Once append_place_def] >> rpt PROTECTED_STEP >>
  irule protected_write_frame >> simp[]
QED

Theorem protected_extend_storage_array_immutables:
  extend_storage_array cx tr slot tv vs st = (res,st') ==>
  st'.immutables = st.immutables
Proof
  map_every qid_spec_tac [`st'`, `res`, `st`, `slot`] >> Induct_on `vs`
  >- simp[extend_storage_array_def, return_def] >>
  rpt gen_tac >> simp[extend_storage_array_def, AllCaseEqs()] >>
  metis_tac[write_storage_slot_immutables]
QED

Theorem protected_extend_array_frame[local]:
  (!sid nm path. p = ImmutablePlace sid nm path ==> ~protected sid nm) ==>
  state_rel_frame ^protected_relation (extend_array_place cx p v)
Proof
  map_every qid_spec_tac [`v`, `p`, `cx`] >>
  ho_match_mp_tac extend_array_place_ind >> rpt conj_tac >> rpt strip_tac >>
  simp_tac bool_ss [Once extend_array_place_def, LET_THM] >>
  rpt PROTECTED_STEP
  >>~- ([`state_rel_frame _ (write_place _ _ _)`],
    irule protected_write_frame >> simp[]) >>
  simp[protected_frame_result] >>
  metis_tac[protected_extend_storage_array_immutables,
            write_storage_slot_immutables, lookup_immutable_def]
QED

(* Append and Extend share the reference/read/recheck prefix.  Its two
   successful target equations identify the place passed to the mutation. *)
fun PROTECTED_ARRAY_CASE mutation =
  PROTECTED_GUARDS >> fs[] >>
  drule_then assume_tac (BETA_RULE protected_reference_frame) >>
  PROTECTED_CASE >> irule mutation >>
  rpt gen_tac >> strip_tac >>
  drule protected_get_place_success >> strip_tac >> gvs[] >>
  qpat_x_assum `!st res st'. eval_target_reference _ _ _ = _ ==> _`
    (drule_then strip_assume_tac) >> metis_tac[];

Theorem protected_target_place_from_reference[local]:
  (!st res st'. eval_target_reference cx t st = (res,st') ==>
      ^protected_relation st st' /\
      (!sid nm path anc. res = INL (PlaceR (ImmutablePlace sid nm path),anc) ==>
        ~protected sid nm)) ==>
  !st res st'. eval_target_place cx t st = (res,st') ==>
    ^protected_relation st st' /\
    (!sid nm path. res = INL (ImmutablePlace sid nm path) ==> ~protected sid nm)
Proof
  strip_tac >> rpt gen_tac >> simp_tac bool_ss [Once evaluate_def] >>
  Cases_on `eval_target_reference cx t st` >>
  rename1 `eval_target_reference cx t st = (answer,mid)` >>
  first_x_assum (drule_then strip_assume_tac) >>
  reverse (Cases_on `answer`) >> simp[bind_def]
  >- (rpt strip_tac >> gvs[]) >>
  rename1 `FST pair` >> PairCases_on `pair` >> simp[] >>
  rename1 `get_place pv mid` >> Cases_on `pv` >>
  simp[get_place_def, return_def, raise_def] >> rpt strip_tac >> gvs[] >>
  metis_tac[]
QED

Theorem protected_writes_frame_mutual:
  (!sid nm. R sid nm ==> ~protected sid nm) ==>
  (!cx s.
    (!sid fn ts mut nr args dflts ret body.
      get_module_code cx sid = SOME ts /\
      lookup_callable_function cx.in_deploy fn ts = SOME (mut,nr,args,dflts,ret,body) ==>
      EVERY (expr_writes_ok (runtime_write_root R)) dflts /\
      stmts_writes_ok (runtime_write_root R) body) /\
    stmt_writes_ok (runtime_write_root R) s ==>
    !st res st'. eval_stmt cx s st = (res,st') ==>
      !sid nm. protected sid nm ==> lookup_immutable cx st' sid nm = lookup_immutable cx st sid nm) /\
  (!cx ss.
    (!sid fn ts mut nr args dflts ret body.
      get_module_code cx sid = SOME ts /\
      lookup_callable_function cx.in_deploy fn ts = SOME (mut,nr,args,dflts,ret,body) ==>
      EVERY (expr_writes_ok (runtime_write_root R)) dflts /\
      stmts_writes_ok (runtime_write_root R) body) /\
    stmts_writes_ok (runtime_write_root R) ss ==>
    !st res st'. eval_stmts cx ss st = (res,st') ==>
      !sid nm. protected sid nm ==> lookup_immutable cx st' sid nm = lookup_immutable cx st sid nm) /\
  (!cx it.
    (!sid fn ts mut nr args dflts ret body.
      get_module_code cx sid = SOME ts /\
      lookup_callable_function cx.in_deploy fn ts = SOME (mut,nr,args,dflts,ret,body) ==>
      EVERY (expr_writes_ok (runtime_write_root R)) dflts /\
      stmts_writes_ok (runtime_write_root R) body) /\
    (case it of Array e => expr_writes_ok (runtime_write_root R) e
      | Range x y => expr_writes_ok (runtime_write_root R) x /\ expr_writes_ok (runtime_write_root R) y) ==>
    !st res st'. eval_iterator cx it st = (res,st') ==>
      !sid nm. protected sid nm ==> lookup_immutable cx st' sid nm = lookup_immutable cx st sid nm) /\
  (!cx tyv nm body cur vs.
    (!sid fn ts mut nr args dflts ret body.
      get_module_code cx sid = SOME ts /\
      lookup_callable_function cx.in_deploy fn ts = SOME (mut,nr,args,dflts,ret,body) ==>
      EVERY (expr_writes_ok (runtime_write_root R)) dflts /\
      stmts_writes_ok (runtime_write_root R) body) /\
    stmts_writes_ok (runtime_write_root R) body ==>
    !st res st'. eval_for cx tyv nm body cur vs st = (res,st') ==>
      !sid nm. protected sid nm ==> lookup_immutable cx st' sid nm = lookup_immutable cx st sid nm) /\
  (!cx e.
    (!sid fn ts mut nr args dflts ret body.
      get_module_code cx sid = SOME ts /\
      lookup_callable_function cx.in_deploy fn ts = SOME (mut,nr,args,dflts,ret,body) ==>
      EVERY (expr_writes_ok (runtime_write_root R)) dflts /\
      stmts_writes_ok (runtime_write_root R) body) /\
    expr_writes_ok (runtime_write_root R) e ==>
    !st res st'. eval_expr cx e st = (res,st') ==>
      !sid nm. protected sid nm ==> lookup_immutable cx st' sid nm = lookup_immutable cx st sid nm) /\
  (!cx es.
    (!sid fn ts mut nr args dflts ret body.
      get_module_code cx sid = SOME ts /\
      lookup_callable_function cx.in_deploy fn ts = SOME (mut,nr,args,dflts,ret,body) ==>
      EVERY (expr_writes_ok (runtime_write_root R)) dflts /\
      stmts_writes_ok (runtime_write_root R) body) /\
    EVERY (expr_writes_ok (runtime_write_root R)) es ==>
    !st res st'. eval_exprs cx es st = (res,st') ==>
      !sid nm. protected sid nm ==> lookup_immutable cx st' sid nm = lookup_immutable cx st sid nm) /\
  (!cx t.
    (!sid fn ts mut nr args dflts ret body.
      get_module_code cx sid = SOME ts /\
      lookup_callable_function cx.in_deploy fn ts = SOME (mut,nr,args,dflts,ret,body) ==>
      EVERY (expr_writes_ok (runtime_write_root R)) dflts /\
      stmts_writes_ok (runtime_write_root R) body) /\
    runtime_write_root R t /\ target_writes_ok (runtime_write_root R) t ==>
    !st res st'. eval_base_place cx t st = (res,st') ==>
      (!sid nm. protected sid nm ==> lookup_immutable cx st' sid nm = lookup_immutable cx st sid nm) /\
      (!sid nm path. res = INL (PlaceR (ImmutablePlace sid nm path)) ==> ~protected sid nm)) /\
  (!cx t.
    (!sid fn ts mut nr args dflts ret body.
      get_module_code cx sid = SOME ts /\
      lookup_callable_function cx.in_deploy fn ts = SOME (mut,nr,args,dflts,ret,body) ==>
      EVERY (expr_writes_ok (runtime_write_root R)) dflts /\
      stmts_writes_ok (runtime_write_root R) body) /\
    runtime_write_root R t /\ target_writes_ok (runtime_write_root R) t ==>
    !st res st'. eval_target_place cx t st = (res,st') ==>
      (!sid nm. protected sid nm ==> lookup_immutable cx st' sid nm = lookup_immutable cx st sid nm) /\
      (!sid nm path. res = INL (ImmutablePlace sid nm path) ==> ~protected sid nm)) /\
  (!cx g v.
    (!sid fn ts mut nr args dflts ret body.
      get_module_code cx sid = SOME ts /\
      lookup_callable_function cx.in_deploy fn ts = SOME (mut,nr,args,dflts,ret,body) ==>
      EVERY (expr_writes_ok (runtime_write_root R)) dflts /\
      stmts_writes_ok (runtime_write_root R) body) /\
    atarget_writes_ok (runtime_write_root R) g ==>
    !st res st'. assign_tuple_targets cx g v st = (res,st') ==>
      !sid nm. protected sid nm ==> lookup_immutable cx st' sid nm = lookup_immutable cx st sid nm) /\
  (!cx gs vs.
    (!sid fn ts mut nr args dflts ret body.
      get_module_code cx sid = SOME ts /\
      lookup_callable_function cx.in_deploy fn ts = SOME (mut,nr,args,dflts,ret,body) ==>
      EVERY (expr_writes_ok (runtime_write_root R)) dflts /\
      stmts_writes_ok (runtime_write_root R) body) /\
    EVERY (atarget_writes_ok (runtime_write_root R)) gs ==>
    !st res st'. assign_tuple_target_list cx gs vs st = (res,st') ==>
      !sid nm. protected sid nm ==> lookup_immutable cx st' sid nm = lookup_immutable cx st sid nm)
Proof
  disch_tac >> PURE_REWRITE_TAC[BETA_RULE protected_base_reference] >>
  ho_match_mp_tac evaluate_ind >> rpt conj_tac >> rpt gen_tac
  >~ [`eval_target_reference cx (TopLevelNameTarget _)`]
  >- (simp[runtime_write_root_def] >> strip_tac >> rpt gen_tac >>
      simp[Once evaluate_def, bind_def, return_def, AllCaseEqs()] >>
      rpt strip_tac >> gvs[] >>
      metis_tac[lookup_global_immutables, lookup_immutable_def,
                lookup_global_immutable_root])
  >~ [`eval_target_reference cx (NameTarget _)`]
  >- (simp[Once evaluate_def, bind_def, ignore_bind_def, get_scopes_def,
           type_check_def, assert_def, check_def, return_def, raise_def,
           AllCaseEqs()] >> rpt strip_tac >> gvs[])
  >~ [`eval_target_reference cx (AttributeTarget _ _)`]
  >- suspend "attribute_target"
  >~ [`eval_target_reference cx (SubscriptTarget _ _)`]
  >- suspend "subscript_target"
  >> PURE_REWRITE_TAC[GSYM protected_frame_result,
       stmt_writes_ok_def, expr_writes_ok_def, atarget_writes_ok_def,
       runtime_write_root_def, EVERY_DEF] >> rpt strip_tac
  >~ [`eval_stmt cx Pass`]
  >- (simp[protected_frame_result, Once evaluate_def, return_def])
  >~ [`eval_stmt cx Continue`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_stmt cx Break`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_stmt cx (Return NONE)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_stmt cx (Return (SOME _))`]
  >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_stmt cx (Raise RaiseBare)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_stmt cx (Raise RaiseUnreachable)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_stmt cx (Raise (RaiseReason _))`] >- (fs[] >> PROTECTED_CASE)
  >~ [`eval_stmt cx (Assert _ AssertBare)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_stmt cx (Assert _ AssertUnreachable)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_stmt cx (Assert _ (AssertReason _))`]
  >- (fs[] >> PROTECTED_CASE >> metis_tac[])
  >~ [`eval_expr cx (Builtin _ _ _)`]
  >- (PROTECTED_CASE
      >- (gvs[type_check_def, assert_def, check_def, return_def, raise_def] >>
          Cases_on `es` >> fs[builtin_args_length_ok_def] >> metis_tac[]) >>
      gvs[type_check_def, assert_def, check_def, return_def, raise_def,
          code_slice_source_SOME, expr_writes_ok_def, EVERY_MEM,
          DISJ_IMP_THM, FORALL_AND_THM, AllCaseEqs()] >>
      PROTECTED_GUARDS >> fs[] >> PROTECTED_IH)
  >~ [`eval_stmts cx []`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_stmts cx (_::_)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_exprs cx []`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_exprs cx (_::_)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_expr cx (Literal _ _)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_expr cx (Name _ _)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_expr cx (TopLevelName _ _)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_expr cx (FlagMember _ _ _)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_expr cx (IfExp _ _ _ _)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_expr cx (Subscript _ _ _)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_expr cx (Attribute _ _ _)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_stmt cx (Expr _)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_stmt cx (AnnAssign _ _ _)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_stmt cx (If _ _ _)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_stmt cx (Raise (RaiseCustomError _))`]
  >- (fs[] >> PROTECTED_CASE >> first_x_assum irule >>
      simp[] >> drule order_custom_error_args_perm >>
      metis_tac[sortingTheory.PERM_EVERY])
  >~ [`eval_stmt cx (Assert _ (AssertCustomError _))`]
  >- (fs[] >> PROTECTED_CASE >> first_x_assum irule >>
      simp[] >> drule order_custom_error_args_perm >>
      metis_tac[sortingTheory.PERM_EVERY])
  >~ [`eval_iterator cx (Array _)`] >- (fs[] >> PROTECTED_CASE >> metis_tac[])
  >~ [`eval_iterator cx (Range _ _)`] >- (fs[] >> PROTECTED_CASE >> metis_tac[])
  >~ [`eval_for cx _ _ _ _ []`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_for cx _ _ _ _ (_::_)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_stmt cx (For _ _ _ _ _)`]
  >- (PROTECTED_CASE >> gvs[] >> metis_tac[])
  >~ [`eval_expr cx (StructLit _ _ _)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_stmt cx (Assign (TupleTarget _) _)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`assign_tuple_targets cx (TupleTarget _) _`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`assign_tuple_target_list cx [] []`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`assign_tuple_target_list cx (_::_) (_::_)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`assign_tuple_target_list cx _ _`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_stmt cx (Log _ _)`]
  >- (PROTECTED_CASE >> simp[protected_frame_result] >>
      metis_tac[push_log_immutables, lookup_immutable_def])
  >~ [`eval_expr cx (TypeBuiltin _ _ _ _)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_expr cx (Call _ (Send _) _ _)`]
  >- (PROTECTED_CASE >- metis_tac[] >> simp[protected_frame_result] >>
      metis_tac[eval_send_preserves_non_accounts, lookup_immutable_def])
  >~ [`eval_expr cx (Call _ (ExtCall _ _ _ _) _ _)`]
  >- (PROTECTED_CASE
      >- metis_tac[rich_listTheory.EVERY_TAKE]
      >- metis_tac[rich_listTheory.EVERY_TAKE, rich_listTheory.EVERY_DROP]
      >- metis_tac[rich_listTheory.EVERY_DROP] >>
      simp[protected_frame_result] >>
      metis_tac[eval_ext_call_preserves_non_accounts, lookup_immutable_def])
  >~ [`eval_expr cx (Call _ (RawCallTarget _) _ _)`]
  >- (PROTECTED_CASE >- metis_tac[] >> simp[protected_frame_result] >>
      metis_tac[eval_raw_call_preserves_non_accounts, lookup_immutable_def])
  >~ [`eval_expr cx (Call _ (RawCallCalldataTarget _) _ _)`]
  >- (PROTECTED_CASE >- metis_tac[] >> simp[protected_frame_result] >>
      metis_tac[eval_raw_call_preserves_non_accounts, lookup_immutable_def])
  >~ [`eval_expr cx (Call _ RawRevert _ _)`] >- (PROTECTED_CASE >> metis_tac[])
  >~ [`eval_stmt cx (Assign (BaseTarget _) _)`]
  >- (PROTECTED_CASE
      >- (simp[protected_frame_result] >>
          qpat_x_assum `!s pv t s2 v t2. _` drule >>
          disch_then drule >> simp[] >> metis_tac[]) >>
      qpat_x_assum `!s pv t s2 v t2. _` drule >>
      disch_then drule >> simp[] >> strip_tac >>
      qpat_x_assum `!st res st'. _` drule >>
      disch_then drule >> strip_tac >>
      simp[protected_frame_result] >> rpt strip_tac >>
      drule write_place_protected_cell >>
      disch_then (qspec_then `protected` mp_tac) >> simp[] >> metis_tac[])
  >~ [`eval_stmt cx (AugAssign _ _ _ _)`]
  >- (PROTECTED_GUARDS >> fs[] >> PROTECTED_CASE
      >- (simp[protected_frame_result] >> metis_tac[]) >>
      simp[protected_frame_result] >> rpt strip_tac >>
      drule write_place_protected_cell >>
      disch_then (qspec_then `protected` mp_tac) >> simp[] >> metis_tac[])
  >~ [`assign_tuple_targets cx (BaseTarget _) _`]
  >- (PROTECTED_GUARDS >> fs[] >> PROTECTED_CASE
      >- (simp[protected_frame_result] >> metis_tac[]) >>
      simp[protected_frame_result] >> rpt strip_tac >>
      drule write_place_protected_cell >>
      disch_then (qspec_then `protected` mp_tac) >> simp[] >> metis_tac[])
  >~ [`eval_expr cx (Pop _ _)`]
  >- (PROTECTED_GUARDS >> fs[] >> PROTECTED_CASE
      >- (simp[protected_frame_result] >> metis_tac[]) >>
      simp[protected_frame_result] >> rpt strip_tac >>
      drule pop_place_protected_cell >>
      disch_then (qspec_then `protected` mp_tac) >> simp[] >> metis_tac[])
  >~ [`eval_stmt cx (Append _ _)`] >- suspend "append"
  >~ [`eval_stmt cx (Extend _ _)`] >- suspend "extend"
  >~ [`eval_expr cx (Call _ SelfDestructTarget _ _)`]
  >- (PROTECTED_CASE >- metis_tac[]
      >- (simp[protected_frame_result] >>
          metis_tac[transfer_value_immutables, lookup_immutable_def])
      >- simp[protected_frame_result, update_accounts_def, return_def,
              lookup_immutable_def] >>
      simp[protected_frame_result, update_pending_deletions_def, return_def,
           lookup_immutable_def])
  >~ [`eval_expr cx (Call _ (CreateTarget _ _ _ _) _ _)`]
  >- (PROTECTED_CASE
      >>~- ([`state_rel_frame _ (eval_create _ _ _ _ _ _ _)`],
        simp[protected_frame_result] >>
        metis_tac[eval_create_preserves_scopes_immutables, lookup_immutable_def]) >>
      PROTECTED_GUARDS >> fs[ETA_THM] >>
      Cases_on `kind` >> Cases_on `es` >>
      gvs[vyperCreateTheory.create_operand_order_def, rich_listTheory.EVERY_TAKE,
          rich_listTheory.EVERY_DROP] >>
      rename1 `EVERY _ rest` >> Cases_on `rest` >>
      gvs[vyperCreateTheory.create_operand_order_def, rich_listTheory.EVERY_TAKE,
          rich_listTheory.EVERY_DROP] >>
      first_x_assum irule >> fs[EVERY_MEM] >>
      metis_tac[MEM, rich_listTheory.MEM_TAKE, rich_listTheory.MEM_DROP_IMP])
  >~ [`eval_expr cx (Call _ RawLog _ _)`]
  >- (simp_tac bool_ss [Once evaluate_def] >>
      MATCH_MP_TAC state_rel_frame_bind_guarded >> conj_tac
      >- simp[] >> conj_tac >- metis_tac[] >> rpt gen_tac >> strip_tac >>
      simp[protected_frame_result, bind_def, ignore_bind_def, type_check_def,
           assert_def, check_def, return_def, raise_def, lift_option_type_def,
           lift_option_def, check_not_static_def, push_log_def, AllCaseEqs()] >>
      rpt strip_tac >>
      Cases_on `dest_ArrayV (HD v)` >> gvs[return_def, raise_def] >>
      Cases_on `dest_BytesV (EL 1 v)` >> gvs[return_def, raise_def] >>
      simp[lookup_immutable_def])
  >~ [`eval_expr cx (Call _ (IntCall abstract _) _ _)`] >- suspend "internal_call"
  >~ [`assign_tuple_target_list cx (_::_) []`] >- (PROTECTED_CASE >> metis_tac[])
  >> PROTECTED_GUARDS >> fs[] >>
  drule_then (drule_then strip_assume_tac)
    (BETA_RULE protected_target_place_from_reference) >> metis_tac[]
QED

Resume protected_writes_frame_mutual[attribute_target]:
  strip_tac >> simp[runtime_write_root_def, expr_writes_ok_def] >>
  strip_tac >> PROTECTED_GUARDS >> fs[] >> rpt gen_tac >>
  simp_tac bool_ss [Once evaluate_def] >>
  Cases_on `eval_target_reference cx t st` >>
  rename1 `eval_target_reference cx t st = (answer,mid)` >>
  qpat_x_assum `!st res st'. eval_target_reference _ _ _ = _ ==> _`
    (drule_then strip_assume_tac) >>
  Cases_on `answer` >> simp[Once bind_def]
  >- (rename1 `INL pair` >> PairCases_on `pair` >> simp[] >>
      disch_tac >> drule protected_extend_reference >>
      disch_then (qspec_then `protected` mp_tac) >> simp[] >> metis_tac[]) >>
  rpt strip_tac >> gvs[]
QED

Resume protected_writes_frame_mutual[subscript_target]:
  strip_tac >> simp[runtime_write_root_def, expr_writes_ok_def] >>
  strip_tac >> PROTECTED_GUARDS >> fs[] >> rpt gen_tac >>
  simp_tac bool_ss [Once evaluate_def] >>
  Cases_on `eval_target_reference cx t st` >>
  rename1 `eval_target_reference cx t st = (answer,mid)` >>
  qpat_x_assum `!st res st'. eval_target_reference _ _ _ = _ ==> _`
    (drule_then strip_assume_tac) >>
  reverse (Cases_on `answer`) >> simp[Once bind_def]
  >- (rpt strip_tac >> gvs[]) >>
  rename1 `INL pair` >> PairCases_on `pair` >> simp[] >>
  qpat_x_assum `!s pv anc t. _ ==> !st res st'. _` (drule_then assume_tac) >>
  Cases_on `eval_expr cx e mid` >>
  rename1 `eval_expr cx e mid = (ea,emid)` >>
  qpat_x_assum `!st res st' sid nm. eval_expr _ _ _ = _ /\ _ ==> _`
    (drule_then assume_tac) >>
  reverse (Cases_on `ea`) >> simp[Once bind_def]
  >- (rpt strip_tac >> gvs[] >> metis_tac[]) >>
  rename1 `eval_expr cx e mid = (INL operand,emid)` >>
  Cases_on `read_result cx operand emid` >>
  rename1 `read_result cx _ emid = (ra,rmid)` >>
  `!sid nm. lookup_immutable cx rmid sid nm = lookup_immutable cx emid sid nm` by
    metis_tac[machine_frame_read_result, state_rel_frame_at,
              machine_frame_def, lookup_immutable_def] >>
  reverse (Cases_on `ra`) >> simp[Once bind_def]
  >- (rpt strip_tac >> gvs[] >> metis_tac[]) >>
  disch_tac >> drule protected_extend_reference >>
  disch_then (qspec_then `protected` mp_tac) >> simp[] >> metis_tac[]
QED

Resume protected_writes_frame_mutual[internal_call]:
  simp_tac bool_ss [Once evaluate_def] >>
  PROTECTED_STEP >> PROTECTED_STEP >> PROTECTED_STEP >>
  PROTECTED_STEP >> PROTECTED_STEP >>
  ntac 5 PROTECTED_STEP >> ntac 5 PROTECTED_STEP >>
  ntac 5 PROTECTED_STEP >> ntac 5 PROTECTED_STEP >>
  rpt gen_tac >> strip_tac >>
  simp_tac bool_ss [LET_THM, FST, SND] >>
  rename1 `INL (imut,inr,iargs,idflts,iretty,ibody)` >>
  qmatch_asmsub_rename_tac `lookup_callable_function cx.in_deploy fn ts` >>
  `get_module_code cx src_id_opt = SOME ts` by
    (qpat_x_assum `lift_option_type (get_module_code _ _) _ _ = _` mp_tac >>
     Cases_on `get_module_code cx src_id_opt` >>
     simp[lift_option_type_def, return_def, raise_def]) >>
  `lookup_callable_function cx.in_deploy fn ts = SOME (imut,inr,iargs,idflts,iretty,ibody)` by
    (qpat_x_assum `lift_option_type (lookup_callable_function _ _ _) _ _ = _` mp_tac >>
     Cases_on `lookup_callable_function cx.in_deploy fn ts` >>
     simp[lift_option_type_def, return_def, raise_def]) >>
  `EVERY (expr_writes_ok (runtime_write_root R)) idflts /\
   stmts_writes_ok (runtime_write_root R) ibody` by
    (qpat_x_assum `!sid fn ts mut nr args ds rt body. get_module_code _ _ = _ /\ _ ==> _`
       (drule_then drule) >> simp[]) >>
  PROTECTED_GUARDS >>
  ntac 5 PROTECTED_STEP >>
  strip_tac >> PROTECTED_STEP >>
  PROTECTED_STEP >- metis_tac[]
  >- (fs[] >> metisTools.METIS_TAC []) >>
  ntac 5 PROTECTED_STEP >> ntac 5 PROTECTED_STEP >>
  ntac 5 PROTECTED_STEP >> ntac 3 PROTECTED_STEP
  >- (strip_tac >>
      `!sid func ts mut nr args ds rt body.
         get_module_code (cx with stk updated_by CONS (src_id_opt,fn)) sid = SOME ts /\
         lookup_callable_function (cx with stk updated_by CONS (src_id_opt,fn)).in_deploy func ts =
           SOME (mut,nr,args,ds,rt,body) ==>
         EVERY (expr_writes_ok (runtime_write_root R)) ds /\
         stmts_writes_ok (runtime_write_root R) body` by
        (qpat_x_assum `!sid fn ts mut nr args ds rt body. get_module_code cx sid = _ /\ _ ==> _`
           mp_tac >> simp[get_module_code_def]) >>
      fs[] >>
      qpat_assum `!sid func ts mut nr args ds rt body. get_module_code (cx with stk updated_by _) sid = _ /\ _ ==> _`
        (fn th => RULE_ASSUM_TAC (REWRITE_RULE [EQT_INTRO th])) >>
      `EVERY (expr_writes_ok (runtime_write_root R))
         (DROP (LENGTH idflts - (LENGTH iargs - LENGTH es)) idflts)` by
        metis_tac[rich_listTheory.EVERY_DROP] >>
      fs[lookup_immutable_def] >> PROTECTED_FORWARD_IH) >>
  rpt (CHANGED_TAC PROTECTED_STEP) >>
  simp_tac bool_ss [lock_if_nr_def, unlock_if_nr_def]
  >- (POP_ASSUM_LIST (K all_tac) >>
      rewrite_tac[protected_frame_result] >> rpt gen_tac >> strip_tac >>
      Cases_on `inr` >> Cases_on `cx.nonreentrant_slot` >>
      gvs[return_def, raise_def] >>
      rename1 `acquire_nonreentrant_lock _ slot _` >>
      Cases_on `acquire_nonreentrant_lock cx.txn.target slot
        (is_view_mut imut \/ cx.txn.is_static) st` >>
      drule acquire_nonreentrant_lock_immutables >>
      Cases_on `imut = View \/ imut = Pure` >>
      gvs[is_view_mut_def, ignore_bind_def, bind_def, check_not_static_def,
          type_check_def, assert_def, check_def, return_def, raise_def,
          AllCaseEqs()] >>
      strip_tac >> simp[lookup_immutable_def])
  >- (qmatch_asmsub_rename_tac `push_function (src_id_opt,fn) env cx ps = (INL cxf,pt)` >>
  `cxf = cx with stk updated_by CONS (src_id_opt,fn)` by
    (qpat_x_assum `push_function _ _ _ _ = _` mp_tac >>
     simp[push_function_def, return_def]) >>
  fs[] >>
  `!sid func ts mut nr args ds rt body.
     get_module_code cxf sid = SOME ts /\
     lookup_callable_function cxf.in_deploy func ts = SOME (mut,nr,args,ds,rt,body) ==>
     EVERY (expr_writes_ok (runtime_write_root R)) ds /\
     stmts_writes_ok (runtime_write_root R) body` by
    (qpat_x_assum `cxf = _` (fn th => rewrite_tac[th]) >>
     qpat_x_assum `!sid fn ts mut nr args ds rt body. get_module_code cx sid = _ /\ _ ==> _`
       mp_tac >> simp[get_module_code_def]) >>
  `state_rel_frame (\s t. !sid nm. protected sid nm ==>
      lookup_immutable cxf t sid nm = lookup_immutable cxf s sid nm)
     (eval_stmts cxf ibody)` by
    (qpat_x_assum `cxf = _` SUBST_ALL_TAC >>
     simp_tac (srw_ss()) [lookup_immutable_stk, lookup_immutable_def] >>
     PROTECTED_FORWARD_IH) >>
  qpat_x_assum `cxf = _` SUBST_ALL_TAC >>
  qpat_x_assum `state_rel_frame _ (eval_stmts _ _)`
    (fn th => POP_ASSUM_LIST (K all_tac) >>
      simp_tac bool_ss [lookup_immutable_def] >>
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [lookup_immutable_stk, lookup_immutable_def] th))) >>
  POP_ASSUM_LIST (K all_tac) >>
  simp[protected_frame_result] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `inr /\ imut <> View /\ imut <> Pure` >>
  Cases_on `cx.nonreentrant_slot` >> gvs[return_def] >>
  drule release_nonreentrant_lock_immutables >>
  simp[lookup_immutable_def]
QED

Resume protected_writes_frame_mutual[append]:
  PROTECTED_ARRAY_CASE protected_append_frame
QED

Resume protected_writes_frame_mutual[extend]:
  PROTECTED_ARRAY_CASE protected_extend_array_frame
QED

Finalise protected_writes_frame_mutual
