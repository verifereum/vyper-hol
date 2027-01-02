(*
 * Source evaluation of aggregate literals (#636)
 *
 * eval_exprs evaluates and materialises each child before the next, the
 * order the lowering stores them in, so a literal's value is the list of
 * its children's.  Also the typing of a materialised child, and the
 * induction hypothesis restricted to the children.
 *
 * TOP-LEVEL:
 *   aggregate_eval_exprs_cons — eval_exprs on e::args
 *   aggregate_eval_struct, aggregate_eval_make_tuple,
 *   aggregate_eval_make_array — a literal's value from its children's
 *   storage_holds_materialised, vv_post_materialises — a child's result
 *     materialises
 *   aggregate_materialised_child_typed, aggregate_materialised_child_wf,
 *   aggregate_child_res_ok — the materialised value is typed and val_wf
 *   expr_sim_pre_struct_field, expr_body_pre_struct_field,
 *   expr_sim_below_struct_fields, expr_sim_below_args — the children's
 *   preconditions and expr_ok
 *
 * Helper: aggregate_named_child_body_syntax.
 *)
Theory exprSimAggregateSource
Ancestors
  valueInfMemory[qualified] exprSimCopy[qualified] memoryValueTyping[qualified] compileEnv vyperValue
  valueEncodingTyping[qualified]
  exprSimSource
  exprSimProps
  exprSimHypsDefs
  loweringPosts
  allocLimits
   exprSimAggregateChildren exprSimHyps
  vyperInterpreter vyperValueOperation vyperState vyperTyping
  valueEncoding valueEncodingDefs valueEncodingProofs vyperStatePreservation
  vyperTypeSystem vyperTypeCallGraph list exprCallBounds
  vyperTypeEvalSoundness vyperTypeInvariants vyperExprNoControl
  vyperTypeExprSoundness vyperTypeExprResult vyperReadOnlyEval[qualified]

Theorem make_array_arg_accesses:
  MEM a (FLAT (MAP (expr_accesses mods) args)) ==>
  MEM a (expr_accesses mods (Builtin ann (MakeArray elem n) args))
Proof
  simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  gen_tac >> strip_tac >>
  `!xs e. MEM e xs ==> !acc. MEM acc (accesses_expr e) ==>
     MEM acc (accesses_exprs xs)` by
    (Induct >> simp[vyperSubscriptOverlapTheory.accesses_expr_def, MEM_APPEND] >>
     metis_tac[]) >>
  qpat_x_assum `MEM _ (expr_accesses _ _)` mp_tac >>
  simp[vyperSubscriptOverlapTheory.expr_accesses_def,
       vyperSubscriptOverlapTheory.accesses_expr_def,
       vyperSubscriptOverlapTheory.risky_builtin_def,
       vyperSubscriptOverlapTheory.reached_functions_def,
       vyperTypeCallGraphTheory.int_calls_expr_def,
       vyperReadOnlyEvalTheory.int_calls_exprs_FLAT_MAP,
       listTheory.MEM_nub, MEM_APPEND, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[]
QED

(* A captured storage place accepted by storage_holds reads to a value. *)
Theorem storage_holds_materialised:
  storage_holds cx trans t tv w es s ==>
  ?v. read_result cx tv es = (INL v, es)
Proof
  simp[storage_holds_def] >> metis_tac[]
QED

Theorem aggregate_eval_exprs_cons:
  eval_exprs cx (e::args) es = (res,es') ==>
  (?exc. eval_expr cx e es = (INR exc,es') /\ res = INR exc) \/
  (?tv es1 exc. eval_expr cx e es = (INL tv,es1) /\
    read_result cx tv es1 = (INR exc,es') /\ res = INR exc) \/
  (?tv es1 v rr. eval_expr cx e es = (INL tv,es1) /\
    read_result cx tv es1 = (INL v,es1) /\
    eval_exprs cx args es1 = (rr,es') /\
    res = (case rr of INL vs => INL (v::vs) | INR exc => INR exc))
Proof
  simp[Once evaluate_def, bind_def, return_def] >>
  Cases_on `eval_expr cx e es` >> rename1 `eval_expr cx e es = (rr,es1)` >>
  Cases_on `rr` >> simp[] >> rename1 `read_result cx tv es1` >>
  Cases_on `read_result cx tv es1` >>
  rename1 `read_result cx tv es1 = (mr,es2)` >>
  `es2 = es1` by metis_tac[read_result_state] >> gvs[] >>
  Cases_on `mr` >> simp[] >>
  Cases_on `eval_exprs cx args es1` >>
  rename1 `eval_exprs cx args es1 = (rr,es3)` >>
  Cases_on `rr` >> simp[] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem vv_post_materialises:
  vv_post H ctx func ce cx e es sa sb s0 es' tv vv r ==>
  ?v. read_result cx tv es' = (INL v,es')
Proof
  simp[vv_post_def] >> strip_tac >> Cases_on `vv` >>
  gvs[vv_holds_def] >>
  rename1 `LocatedValue ty p` >> Cases_on `p.ptr_location` >>
  gvs[vv_holds_def, immutable_holds_def, storage_holds_def] >>
  metis_tac[]
QED

Theorem aggregate_materialised_child_typed:
  expr_body_pre ce cx env e es /\ eval_expr cx e es = (INL tv,es') /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME tyv /\
  read_result cx tv es' = (INL v,es') ==>
  value_has_type tyv v
Proof
  strip_tac >>
  `(do r <- eval_expr cx e; read_result cx r od) es = (INL v,es')` by
    simp[bind_def] >>
  drule_all expr_body_pre_eval >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    gvs[expr_sim_inv_def, env_consistent_def, env_context_consistent_def] >>
  gvs[expr_result_typed_def, expr_runtime_typed_def,
      value_result_typed_def, value_runtime_typed_def]
QED

Theorem aggregate_child_res_ok:
  expr_body_pre ce cx env e es /\ eval_expr cx e es = (res,es') ==>
  expr_vv_res_ok res
Proof
  metis_tac[expr_body_pre_vv_res_ok]
QED


Theorem aggregate_materialised_child_wf:
  expr_body_pre ce cx env e es /\ eval_expr cx e es = (INL tv,es') /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME tyv /\
  read_result cx tv es' = (INL v,es') /\ value_no_inf tyv v ==>
  val_wf tyv v
Proof
  strip_tac >> drule_all aggregate_materialised_child_typed >>
  metis_tac[cj 1 valueEncodingTypingTheory.value_has_type_val_wf]
QED

Theorem vv_post_materialised_wf:
  vv_post H ctx func ce cx e es sa sb s0 es' raw vv s /\
  expr_body_pre ce cx env e start /\ eval_expr cx e start = (INL raw,es') /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\
  read_result cx raw es' = (INL v,es') ==>
  val_wf tv v
Proof
  strip_tac >>
  `(do r <- eval_expr cx e; read_result cx r od) start = (INL v,es')` by
    simp[bind_def] >>
  `env.type_defs = get_tenv cx` by
    gvs[expr_body_pre_def, expr_sim_inv_def,
        vyperTypeInvariantsTheory.env_consistent_def,
        vyperTypeInvariantsTheory.env_context_consistent_def] >>
  drule_all memory_rhs_read_post_typed >>
  simp[vyperTypeExprSoundnessTheory.value_runtime_typed_def] >> strip_tac >>
  rename1 `evaluate_type _ (post_value_type ce e) = SOME ptv` >>
  `val_wf ptv v` by
    (Cases_on `is_word_type (post_value_type ce e)`
     >- (irule (cj 1 valueEncodingTypingTheory.value_has_type_val_wf) >> simp[] >>
         Cases_on `post_value_type ce e` >> gvs[is_word_type_def]
         >~ [`BaseT bt`] >-
           (Cases_on `bt` >> gvs[is_word_type_def, evaluate_type_def] >>
            TRY (rename1 `BytesT bd` >> Cases_on `bd`) >>
            gvs[is_word_type_def, evaluate_type_def, AllCaseEqs()] >>
            Cases_on `v` >> simp[inf_leaves_ok_def]) >>
         gvs[evaluate_type_def, AllCaseEqs()] >> Cases_on `v` >> simp[inf_leaves_ok_def]) >>
     drule_all exprSimCopyTheory.vv_post_nonword_memory >> strip_tac >>
     metis_tac[cj 1 valueInfMemoryTheory.typed_value_in_memory_wf]) >>
  `type_widens_to (get_tenv cx) (post_value_type ce e) (expr_type e)` by
    (fs[expr_body_pre_def] >> drule_all post_value_type_widens >> simp[]) >>
  fs[type_widens_to_def] >- gvs[] >>
  metis_tac[cj 1 memoryValueTypingTheory.arg_type_fits_val_wf]
QED

Theorem aggregate_eval_struct:
  eval_exprs cx (MAP SND fields) es = (res,es') ==>
  eval_expr cx (StructLit ann nsid fields) es =
    ((case res of
        INL vs => INL (Value (StructV (ZIP (MAP FST fields,vs))))
      | INR exc => INR exc),es')
Proof
  PairCases_on `nsid` >>
  simp[Once evaluate_def, bind_def, return_def] >>
  strip_tac >> simp[] >> Cases_on `res` >> simp[return_def]
QED

Theorem aggregate_named_child_body_syntax:
  !fields env ce e.
    well_typed_named_exprs env fields /\ byte_widths_named_exprs fields /\
    alloc_limits_named_exprs ce fields /\ MEM e (MAP SND fields) ==>
    well_typed_expr env e /\ byte_widths_expr e /\ alloc_limits_expr ce e /\
    !c. MEM c (int_calls_expr e) ==> MEM c (int_calls_named_exprs fields)
Proof
  Induct_on `fields`
  >- simp[] >>
  Cases_on `h` >>
  simp[well_typed_expr_def, byte_widths_expr_def, alloc_limits_expr_def,
       int_calls_expr_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* A field meets expr_body_pre wherever expr_sim_inv holds, and has no
   internal call where the literal has none. *)
Theorem expr_body_pre_struct_field:
  !ce cx env ann nsid fields e es es'.
    expr_body_pre ce cx env (StructLit ann nsid fields) es /\
    MEM e (MAP SND fields) /\ expr_sim_inv ce cx env es' ==>
    expr_body_pre ce cx env e es' /\
    (int_calls_expr (StructLit ann nsid fields) = [] ==>
     int_calls_expr e = [])
Proof
  rpt gen_tac >>
  simp[expr_body_pre_def, well_typed_expr_def, byte_widths_expr_def,
       alloc_limits_expr_def, int_calls_expr_def,
       supportedExprTraverseTheory.expr_has_evm_run_thm] >>
  strip_tac >> drule_all aggregate_named_child_body_syntax >> strip_tac >>
  `~expr_has_evm_run e` by
    (gvs[listTheory.EVERY_MEM, listTheory.MEM_MAP] >> res_tac >> gvs[]) >>
  simp[] >> rpt conj_tac
  >~ [`call_evaluation_safe cx (int_calls_expr e)`]
  >- (irule vyperTypeCallStackSoundnessTheory.call_evaluation_safe_mono >>
      metis_tac[])
  >~ [`EVERY _ (int_calls_expr e)`]
  >- (fs[listTheory.EVERY_MEM] >> metis_tac[])
  >~ [`~supported_expr_exists (const_name_root cx) e`]
  >- (strip_tac >>
       qpat_x_assum `~supported_expr_exists (const_name_root _) (StructLit _ _ _)`
         mp_tac >>
       simp[supportedExprTraverseTheory.supported_expr_exists_def,
            supportedExprTraverseTheory.supported_fields_exists_every,
            listTheory.EXISTS_MEM] >>
       fs[listTheory.MEM_MAP] >> metis_tac[])
  >~ [`!target. supported_expr_exists (expr_abi_decode_target_root target) e ==>
                occurs_abi_decode_target target (cx_tops cx)`]
  >- (rpt strip_tac >>
       qpat_x_assum `!target. supported_expr_exists _ (StructLit _ _ _) ==> _`
         (qspec_then `target` irule) >>
       simp[supportedExprTraverseTheory.supported_expr_exists_def,
            supportedExprTraverseTheory.supported_fields_exists_every,
            listTheory.EXISTS_MEM] >>
       disj2_tac >> fs[listTheory.MEM_MAP] >> metis_tac[]) >>
  strip_tac >> gvs[] >> Cases_on `int_calls_expr e` >> gvs[] >>
  metis_tac[MEM]
QED

Theorem expr_sim_pre_struct_field:
  !ce cx env ann nsid fields e es es'.
    expr_sim_pre ce cx env (StructLit ann nsid fields) es /\
    MEM e (MAP SND fields) /\ expr_sim_inv ce cx env es' ==>
    expr_sim_pre ce cx env e es'
Proof
  rw[expr_sim_pre_body] >> metis_tac[expr_body_pre_struct_field]
QED

Theorem expr_sim_below_struct_fields:
  expr_sim_below ce (expr_size (StructLit ann nsid fields)) ==>
  EVERY (expr_ok ce) (MAP SND fields)
Proof
  rw[EVERY_MEM, MEM_MAP] >> Cases_on `y` >> gvs[] >>
  drule exprCallBoundsTheory.expr_struct_field_bound >>
  disch_then (qspecl_then [`nsid`,`ann`] mp_tac) >>
  gvs[expr_sim_below_def, vyperASTTheory.expr_size_def]
QED

Theorem expr_sim_below_args:
  expr_sim_below ce (list_size expr_size args) ==>
  EVERY (expr_ok ce) args
Proof
  simp[EVERY_MEM] >> metis_tac[expr_sim_below_mem]
QED

Theorem aggregate_eval_make_tuple:
  compatible_bound bnd (LENGTH args) /\
  eval_exprs cx args es = (rr,es') ==>
  eval_expr cx (Builtin ann (MakeArray NONE bnd) args) es =
    ((case rr of INL vs => INL (Value (ArrayV (TupleV vs)))
      | INR exc => INR exc),es')
Proof
  strip_tac >>
  simp[Once evaluate_def, vyperContextTheory.builtin_args_length_ok_def, type_check_def,
    assert_def, ignore_bind_def, bind_def, return_def] >>
  Cases_on `rr` >>
  simp[get_accounts_def, lift_sum_def, vyperContextTheory.evaluate_builtin_def,
    vyperContextTheory.is_self_codesize_def,
    vyperContextTheory.evaluate_self_codesize_def,
    return_def, raise_def, bind_def]
QED

Theorem aggregate_eval_make_array:
  compatible_bound bnd (LENGTH args) /\
  evaluate_type (get_tenv cx) et = SOME tv /\
  eval_exprs cx args es = (rr,es') ==>
  eval_expr cx (Builtin ann (MakeArray (SOME et) bnd) args) es =
    ((case rr of INL vs => INL (Value (ArrayV (make_array_value tv bnd vs)))
      | INR exc => INR exc),es')
Proof
  strip_tac >>
  simp[Once evaluate_def, vyperContextTheory.builtin_args_length_ok_def, type_check_def,
    assert_def, ignore_bind_def, bind_def, return_def] >>
  Cases_on `rr` >>
  simp[get_accounts_def, lift_sum_def, vyperContextTheory.evaluate_builtin_def,
    vyperContextTheory.is_self_codesize_def,
    vyperContextTheory.evaluate_self_codesize_def,
    return_def, raise_def, bind_def]
QED
