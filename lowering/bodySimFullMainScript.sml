(*
 * Single-file corollaries of the module-list body simulation.
 *
 * TOP-LEVEL:
 *   body_sim_full_mutual -- the guarded single-file body predicates
 *   body_stmts_sim_full -- the statement-list judgment it gives
 *)
Theory bodySimFullMain
Ancestors compileUnit bodySingletonStmtGuards[qualified] bodyFullShadowBodyInv bodyFullRaiseCustomError bodyFullAssertCustomError
  bodyFullCases bodyFullExtend bodyFullCreateHeld bodyFullIf bodyFullPreds bodySimFull gasShadow bodySim supportedStmts
  vyperAST vyperInterpreter vyperState vyperTypeCallGraph typedCopyMetadata alist list
  vyperTypeContract[qualified,ignore_grammar] constSubst constSubstMods bodyLoopCalls
  contractInvContextProps bodyFullPredsMods bodyFullPostsMods bodyInvSplit[qualified]
  bodyCallLiveness s1PrefixSyntaxCalls bodyStorageCases[qualified] vyperCreate[qualified]
  vyperTypeEvalProofs[qualified] vyperContext[qualified]
  bodySimFullMainWidenedFacts forInitialGuard
  bodyExprPreFacts[qualified]
  gasOutcomeExprStmtSourceMods[qualified]

val _ = Parse.hide "body";

Theorem body_raise_custom_case_full:
  !cx err.
    (!id positional kwargs tops params es.
       err = CustomError id positional kwargs /\
       get_module_code cx (FST id) = SOME tops /\
       lookup_custom_error_args_in (SND id) tops = SOME params /\
       order_custom_error_args params err = SOME es ==>
       body_exprs_full_ok cx es) ==>
    body_stmt_full_ok cx (Raise (RaiseCustomError err))
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[body_stmt_full_ok_def] >> rpt gen_tac >> strip_tac >>
  drule_all_then strip_assume_tac
    bodySingletonStmtGuardsTheory.singleton_stmt_expr_guards >>
  `contract_inv [(NONE,tops)] [] ctx cenv cx /\
   module_body_inv [(NONE,tops)] NONE tops cenv cx /\
   cenv.ce_module = NONE` by
    fs[body_inv_split_def, bodyInvSplitTheory.module_body_inv_def,
       alistTheory.ALOOKUP_def] >>
  drule_then assume_tac contract_inv_singleton_source_modules >>
  drule_then assume_tac bodyInvCodePropsTheory.contract_inv_cenv_modules >>
  drule_then assume_tac bodyInvSplitTheory.contract_inv_immutable_section_layout >>
  `!id pos kw ts params args.
     err = CustomError id pos kw /\ get_module_code cx (FST id) = SOME ts /\
     lookup_custom_error_args_in (SND id) ts = SOME params /\
     order_custom_error_args params err = SOME args ==>
     body_exprs_full_ok_mods [(NONE,tops)] [] cx args` by
    (drule_then (fn th => simp[th])
       bodyFullPredsModsTheory.body_expr_full_ok_mods_singleton >> gvs[]) >>
  qpat_assum `cenv.ce_modules = [(NONE,tops)]`
    (PURE_REWRITE_TAC o single o SYM) >>
  irule compile_raise_custom_frag_full >> simp[] >>
  qexistsl_tac [`bindings`,`env`,`env'`,`[]`,`[(NONE,tops)]`,`tops`] >>
  simp[GSYM shadow_body_inv_split_def,
       bodyFullPostsModsTheory.expr_sim_inv_mods_singleton,
       bodyFullPostsModsTheory.frame_ret_ok_full_mods_singleton] >>
  first_assum ACCEPT_TAC
QED



Theorem callable_body_loop_calls_ok:
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  get_module_code cx src = SOME ts /\
  lookup_callable_function cx.in_deploy name ts = SOME (mut,nr,args,dflts,ret,ss) /\
  (!sid tops vis fm fr raw fn fa fd ft body.
     ALOOKUP mods sid = SOME tops /\
     MEM (FunctionDecl vis fm fr raw fn fa fd ft body) tops ==>
     stmts_loop_calls_ok mods
       (subst_consts_stmts_mods (consts_env_mods mods) body)) ==>
  stmts_loop_calls_ok mods (subst_consts_stmts_mods (consts_env_mods mods) ss)
Proof
  strip_tac >>
  qpat_assum `ALOOKUP cx.sources cx.txn.target = SOME mods` (fn code =>
    qpat_x_assum `get_module_code cx src = SOME ts`
      (assume_tac o SIMP_RULE bool_ss
        [vyperContextTheory.get_module_code_def,code,optionTheory.option_case_def])) >>
  drule vyperTypeCallStackSoundnessTheory.lookup_callable_function_SOME_decompose >> strip_tac
  >- simp[subst_consts_stmt_mods_def, vyperTypeContractTheory.stmt_loop_calls_ok_def] >>
  res_tac
QED

Theorem callable_body_loop_calls_ok_singleton:
  ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] /\
  get_module_code cx src = SOME ts /\
  lookup_callable_function cx.in_deploy name ts = SOME (mut,nr,args,dflts,ret,ss) /\
  (!vis fm fr raw fn fa fd ft body.
     MEM (FunctionDecl vis fm fr raw fn fa fd ft body) tops ==>
     stmts_loop_calls_ok [(NONE,tops)]
       (subst_consts_stmts (module_consts_env tops []) body)) ==>
  stmts_loop_calls_ok [(NONE,tops)]
    (subst_consts_stmts (module_consts_env tops []) ss)
Proof
  strip_tac >>
  mp_tac (Q.INST [`mods` |-> `[(NONE,tops)]`] callable_body_loop_calls_ok) >>
  impl_tac >-
    (asm_rewrite_tac[] >> rpt gen_tac >> Cases_on `sid` >>
     simp[alistTheory.ALOOKUP_def, consts_env_mods_singleton, subst_consts_mods_singleton] >>
     strip_tac >> gvs[] >> res_tac) >>
  simp[consts_env_mods_singleton, subst_consts_mods_singleton]
QED

Theorem callable_remcode_decreases:
  ~MEM (src,fn) cx.stk /\
  get_module_code cx src = SOME ts /\
  lookup_callable_function cx.in_deploy fn ts = SOME (mut,nr,args,dflts,ret,ss) /\
  (dflts,ss) <> ([],[]) ==>
  LENGTH (remcode (cx with stk updated_by CONS (src,fn))) < LENGTH (remcode cx)
Proof
  strip_tac >>
  drule_all_then (qspec_then `src` assume_tac) lookup_callable_function_eq_ALOOKUP_module_fns >>
  fs[vyperContextTheory.get_module_code_def, AllCaseEqs()] >>
  drule_all ALOOKUP_FLAT_MAP_module_fns >> strip_tac >>
  qabbrev_tac `all_fns = FLAT (MAP (\(sid,tl). module_fns sid tl) mods)` >>
  `MEM ((src,fn),(dflts,ss)) all_fns` by
    (irule alistTheory.ALOOKUP_MEM >> first_assum ACCEPT_TAC) >>
  `FILTER (\((sid,f),ss). ~MEM (sid,f) ((src,fn)::cx.stk)) all_fns =
     FILTER (\(k,ss). k <> (src,fn))
       (FILTER (\((sid,f),ss). ~MEM (sid,f) cx.stk) all_fns)` by
    (simp[rich_listTheory.FILTER_FILTER] >> AP_THM_TAC >> AP_TERM_TAC >>
     simp[FUN_EQ_THM, pairTheory.FORALL_PROD]) >>
  simp[remcode_def, GSYM markerTheory.Abbrev_def] >>
  qpat_assum `FILTER _ all_fns = FILTER _ (FILTER _ all_fns)`
    (once_rewrite_tac o single o SIMP_RULE (srw_ss()) []) >>
  irule rich_listTheory.LENGTH_FILTER_LESS >>
  simp[EXISTS_MEM, MEM_FILTER] >>
  qexists_tac `((src,fn),(dflts,ss))` >> simp[]
QED

(* ===== The module-list induction ===== *)

(* The ranked linked induction: each case carries the linked contract guard,
   the liveness of the calls it makes and, for statements, its loop calls. *)
val linked_body_guard_wide =
  ``ALOOKUP cx.sources cx.txn.target = SOME mods /\
    vyperTypeContract$exports_ok cx.layouts cx.txn.target mods exps /\
    IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target mods) /\
    EVERY (struct_args_unique o SND) mods /\
    (!src tops vis mut nr raw fn args dflts ret ss.
       ALOOKUP mods src = SOME tops /\
       MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
       stmts_loop_calls_ok mods
         (subst_consts_stmts_mods (consts_env_mods mods) ss))``;
val linked_calls_live_wide =
  ``\calls. EVERY (\k. MEM k
      (vyperTypeContract$linked_live_functions mods exps)) calls``;
fun linked_body_ind_wide rank_guard =
  evaluate_ind |> Q.SPECL [
    `\cx s. ^rank_guard /\ ^linked_body_guard_wide /\
       ^linked_calls_live_wide (int_calls_stmt s) /\ stmt_loop_calls_ok mods s ==>
       body_stmt_full_ok_mods mods exps cx s`,
    `\cx ss. ^rank_guard /\ ^linked_body_guard_wide /\
       ^linked_calls_live_wide (int_calls_stmts ss) /\ stmts_loop_calls_ok mods ss ==>
       body_stmts_full_ok_mods F mods exps cx ss`,
    `\cx it. ^rank_guard /\ ^linked_body_guard_wide /\
       ^linked_calls_live_wide (int_calls_iterator it) ==>
       body_iterator_full_ok_mods mods exps cx it`,
    `\cx tyv nm body cur vs.
       (vs = [] \/ ?st. FST (for_index_in_bounds cx cur (PRE (LENGTH vs)) st) = INL T) ==>
       ^rank_guard /\ ^linked_body_guard_wide /\
       ^linked_calls_live_wide (int_calls_stmts body) /\ stmts_loop_calls_ok mods body ==>
       body_for_full_ok_mods F mods exps cx tyv nm body vs`,
    `\cx e. ^rank_guard /\ ^linked_body_guard_wide /\
       ^linked_calls_live_wide (int_calls_expr e) ==>
       body_expr_full_ok_mods mods exps cx e`,
    `\cx es. ^rank_guard /\ ^linked_body_guard_wide /\
       ^linked_calls_live_wide (int_calls_exprs es) ==>
       body_exprs_full_ok_mods mods exps cx es`,
    `\cx t. ^rank_guard /\ ^linked_body_guard_wide /\
       ^linked_calls_live_wide (int_calls_target t) ==>
       body_base_target_full_ok_mods mods exps cx t`,
    `\cx t. ^rank_guard /\ ^linked_body_guard_wide /\
       ^linked_calls_live_wide (int_calls_target t) ==>
       body_base_target_full_ok_mods mods exps cx t`,
    `\cx g v. ^rank_guard /\ ^linked_body_guard_wide /\
       ^linked_calls_live_wide (int_calls_atarget g) ==>
       body_tuple_target_full_ok_mods mods exps cx g v`,
    `\cx gs vs. ^rank_guard /\ ^linked_body_guard_wide /\
       ^linked_calls_live_wide (int_calls_atargets gs) ==>
       body_tuple_targets_full_ok_mods mods exps cx gs vs`]
  |> CONV_RULE (DEPTH_CONV BETA_CONV);
val ranked_linked_body_ind_wide = linked_body_ind_wide ``LENGTH (remcode cx) <= rank``;

Theorem body_raise_custom_case_full_mods:
  !cx err.
    (!id positional kwargs tops params es.
       err = CustomError id positional kwargs /\
       get_module_code cx (FST id) = SOME tops /\
       lookup_custom_error_args_in (SND id) tops = SOME params /\
       order_custom_error_args params err = SOME es ==>
       body_exprs_full_ok_mods mods exps cx es) ==>
    body_stmt_full_ok_mods mods exps cx (Raise (RaiseCustomError err))
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[body_stmt_full_ok_mods_def, stmt_frag_full_mods_widened] >>
  rpt gen_tac >> strip_tac >>
  `src = cenv.ce_module` by fs[bodyInvSplitTheory.module_body_inv_def] >>
  pop_assum SUBST_ALL_TAC >>
  drule_then (PURE_REWRITE_TAC o single o SYM)
    bodyInvCodePropsTheory.contract_inv_cenv_modules >>
  `EVERY (source_body_call_supported cx)
     (int_calls_stmt (Raise (RaiseCustomError err)))` by
    (drule_all_then (mp_tac o CONJUNCT1)
       bodyExprPreFactsTheory.supported_stmts_main_calls_mods >>
     disch_then (qspecl_then [`bindings`, `Raise (RaiseCustomError err)`,
       `ret_ty`, `env'`] mp_tac) >> simp[]) >>
  irule (Q.SPEC `main_module (mods : (num option # toplevel list) list)`
    bodyFullRaiseCustomErrorTheory.compile_raise_custom_frag_full_at_support) >>
  asm_rewrite_tac[] >>
  qexistsl_tac [`bindings`, `env`, `env'`, `exps`, `mods`, `tops`] >>
  asm_rewrite_tac[]
QED

Theorem body_assert_custom_case_full_mods:
  !cx e err.
    (!s tv t id positional kwargs tops params es.
       eval_expr cx e s = (INL tv,t) /\
       err = CustomError id positional kwargs /\
       get_module_code cx (FST id) = SOME tops /\
       lookup_custom_error_args_in (SND id) tops = SOME params /\
       order_custom_error_args params err = SOME es ==>
       body_exprs_full_ok_mods mods exps cx es) /\
    body_expr_full_ok_mods mods exps cx e ==>
    body_stmt_full_ok_mods mods exps cx (Assert e (AssertCustomError err))
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[body_stmt_full_ok_mods_def, stmt_frag_full_mods_widened] >>
  rpt gen_tac >> strip_tac >>
  `src = cenv.ce_module` by fs[bodyInvSplitTheory.module_body_inv_def] >>
  pop_assum SUBST_ALL_TAC >>
  drule_then (PURE_REWRITE_TAC o single o SYM)
    bodyInvCodePropsTheory.contract_inv_cenv_modules >>
  match_mp_tac (Q.SPECL [`cx`,`e`,`err`,`DF`,`lo`,`d`,`PG`,
    `tops`,`bindings`,`ctx`,`shadow_ctx`,`func`,`shadow_func`,`cenv`,
    `env`,`env'`,`ret_ty`,`lctx`,`RetQ`,`es`]
    compile_assert_custom_frag_full_from_raise) >>
  asm_rewrite_tac[] >>
  rpt strip_tac >> irule body_raise_custom_case_full_mods >> metis_tac[]
QED

Theorem struct_args_unique_alookup[local]:
  EVERY (struct_args_unique o SND) mods /\ ALOOKUP mods src = SOME tops ==>
  struct_args_unique tops
Proof
  rw[EVERY_MEM] >> drule ALOOKUP_MEM >> strip_tac >>
  first_x_assum drule >> simp[]
QED

Theorem int_calls_window:
  EVERY P (int_calls_exprs xs) ==>
  EVERY P (int_calls_exprs (TAKE n xs)) /\
  EVERY P (int_calls_exprs (DROP n xs)) /\
  EVERY P (int_calls_exprs (TAKE m (DROP n xs)))
Proof
  simp[int_calls_exprs_members] >> metis_tac[rich_listTheory.MEM_TAKE, rich_listTheory.MEM_DROP_IMP]
QED

Theorem int_calls_create_operands:
  EVERY P (int_calls_exprs es) ==>
  EVERY P (int_calls_exprs (create_operand_order kind has_salt es))
Proof
  Cases_on `kind` >> Cases_on `es` >>
  simp[vyperCreateTheory.create_operand_order_def,
       bodyStorageCasesTheory.body_exprs_main_calls_every,
       EVERY_APPEND, rich_listTheory.EVERY_TAKE, rich_listTheory.EVERY_DROP] >>
  Cases_on `t` >> simp[vyperCreateTheory.create_operand_order_def,
       EVERY_APPEND, rich_listTheory.EVERY_TAKE, rich_listTheory.EVERY_DROP]
QED

val mods_case_simps =
  [push_function_def, return_def, vyperContextTheory.evaluation_context_accfupds,
   pairTheory.PAIR_EQ, sumTheory.INL_11];

val syntax_calls =
  [int_calls_stmt_def, int_calls_expr_def, int_calls_iterator_def,
   int_calls_atarget_def, int_calls_assert_reason_def, int_calls_raise_reason_def,
   GSYM vyperTypeEvalProofsTheory.int_calls_exprs_MAP_SND, EVERY_APPEND];

val operand_calls =
  int_calls_create_operands ::
  map (DISCH (lhand (concl int_calls_window))) (CONJUNCTS (UNDISCH int_calls_window));

val inherited_operand_calls =
  FIRST (map (fn th => match_mp_tac (GEN_ALL th) >> first_assum ACCEPT_TAC >> NO_TAC)
    operand_calls);

(* A guard conjunct of a child: the parent's guard, its calls or loop calls. *)
val from_guard =
  fs (vyperTypeContractTheory.stmt_loop_calls_ok_def :: syntax_calls) >>
  rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  TRY inherited_operand_calls >>
  TRY (qpat_assum `eval_iterator _ _ _ = (INL _,_)`
         (MATCH_ACCEPT_TAC o MATCH_MP eval_iterator_initial_guard) >> NO_TAC) >>
  TRY (drule_all_then (fn th => ACCEPT_TAC (CONJUNCT1 th) ORELSE
      ACCEPT_TAC (CONJUNCT2 th)) code_slice_source_calls >> NO_TAC) >>
  TRY (drule_all_then ACCEPT_TAC struct_args_unique_alookup >> NO_TAC) >>
  drule_all_then ACCEPT_TAC ordered_custom_error_calls;

(* A child predicate, by the induction hypothesis that names it. *)
val ih_child =
  TRY (qpat_x_assum `err = CustomError _ _ _` SUBST_ALL_TAC) >>
  first_assum (fn ih =>
    irule ih >> asm_rewrite_tac[] >> rpt conj_tac >>
    TRY (from_guard >> NO_TAC) >>
    rpt (goal_assum (drule_at Any)) >> asm_rewrite_tac[] >> from_guard >> NO_TAC);

fun mods_case th =
  rpt strip_tac >> full_simp_tac bool_ss mods_case_simps >>
  irule (SIMP_RULE bool_ss mods_case_simps th) >>
  asm_rewrite_tac[] >> rpt conj_tac >> rpt strip_tac >>
  FIRST [ih_child, from_guard];

fun mods_placed_rhs_case th =
  rpt strip_tac >> irule th >> conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `eval_target_place cx t _ = _`
        (strip_assume_tac o SIMP_RULE (srw_ss())
          [eval_target_place_eq, bind_def, AllCaseEqs()]) >>
      qpat_x_assum `eval_base_place cx t _ = _` mp_tac >>
      simp[eval_base_place_reference_bridge] >> strip_tac >> ih_child)
  >- ih_child;

fun without_smaller_rank_mods tac =
  qpat_x_assum `!m:num. m < rank ==> _` kall_tac >> tac;

Theorem body_sim_full_mutual_ranked_mods_widened:
  !mods exps rank:num.
    ^(rhs (concl (SIMP_CONV bool_ss [forall_initial_guard]
         (snd (dest_imp (concl ranked_linked_body_ind_wide))))))
Proof
  gen_tac >> gen_tac >> completeInduct_on `rank` >>
  mp_tac ranked_linked_body_ind_wide >> impl_tac
  >- (rpt conj_tac
      >- without_smaller_rank_mods (mods_case body_pass_case_full)
      >- without_smaller_rank_mods (mods_case bodyFullCtrlCasesTheory.continue_stmt_full_ok)
      >- without_smaller_rank_mods (mods_case bodyFullCtrlCasesTheory.break_stmt_full_ok)
      >- without_smaller_rank_mods (mods_case body_return_none_case_full)
      >- without_smaller_rank_mods (mods_case body_return_case_full)
      >- without_smaller_rank_mods (mods_case bodyFullCtrlCasesTheory.raise_bare_stmt_full_ok)
      >- without_smaller_rank_mods (mods_case bodyFullCtrlCasesTheory.raise_unreachable_stmt_full_ok)
      >- without_smaller_rank_mods (mods_case body_raise_reason_case_full)
      >- without_smaller_rank_mods (mods_case body_raise_custom_case_full_mods)
      >- without_smaller_rank_mods (mods_case bodyFullCtrlCasesTheory.assert_bare_stmt_full_ok)
      >- without_smaller_rank_mods (mods_case bodyFullCtrlCasesTheory.assert_unreachable_stmt_full_ok)
      >- without_smaller_rank_mods (mods_case body_assert_reason_case_full)
      >- without_smaller_rank_mods (mods_case body_assert_custom_case_full_mods)
      >- without_smaller_rank_mods (mods_case body_log_case_full)
      >- without_smaller_rank_mods (mods_case body_annassign_case_full)
      >- without_smaller_rank_mods (mods_placed_rhs_case body_append_case_full)
      >- without_smaller_rank_mods (mods_placed_rhs_case body_extend_case_full)
      >- without_smaller_rank_mods (mods_case body_assign_case_full)
      >- without_smaller_rank_mods (mods_case body_assign_tuple_case_full)
      >- without_smaller_rank_mods (mods_case body_augassign_case_full)
      >- without_smaller_rank_mods (mods_case bodyFullCtrlCasesTheory.if_stmt_full_ok)
      >- without_smaller_rank_mods (mods_case body_for_case_full)
      >- without_smaller_rank_mods (mods_case bodyFullCtrlCasesTheory.expr_stmt_full_ok)
      >- without_smaller_rank_mods (mods_case body_stmts_nil_case_full)
      >- without_smaller_rank_mods (mods_case bodyFullCtrlCasesTheory.stmts_cons_full_ok)
      >- without_smaller_rank_mods
           (simp[body_iterator_full_ok_mods_def, int_calls_iterator_def] >> metis_tac[])
      >- without_smaller_rank_mods
           (rpt strip_tac >> fs[] >> rw[body_iterator_full_ok_mods_def] >>
            metis_tac[int_calls_iterator_def, EVERY_APPEND])
      >- without_smaller_rank_mods (simp[body_for_full_ok_mods_def])
      >- without_smaller_rank_mods (suspend "for_round")
      >- without_smaller_rank_mods (rpt strip_tac >> irule body_expr_full_ok_leaf >> simp[])
      >- without_smaller_rank_mods (rpt strip_tac >> irule body_expr_full_ok_leaf >> simp[])
      >- without_smaller_rank_mods (rpt strip_tac >> irule body_expr_full_ok_leaf >> simp[])
      >- without_smaller_rank_mods (mods_case bodyFullIfExpTheory.ifexp_expr_full_ok)
      >- without_smaller_rank_mods (rpt strip_tac >> irule body_expr_full_ok_leaf >> simp[])
      >- without_smaller_rank_mods (mods_case bodyFullStructLitTheory.structlit_expr_full_ok)
      >- without_smaller_rank_mods (mods_case body_subscript_case_full)
      >- without_smaller_rank_mods (mods_case bodyFullAttributeTheory.attribute_expr_full_ok)
      >- suspend "builtin"
      >- without_smaller_rank_mods (mods_case bodyFullPopTheory.pop_expr_full_ok)
      >- without_smaller_rank_mods (mods_case body_type_builtin_case_full)
      >- without_smaller_rank_mods (mods_case bodyFullSendTheory.body_send_case_full)
      >- without_smaller_rank_mods (mods_case body_extcall_case_full)
      >- suspend "intcall"
      >- without_smaller_rank_mods (mods_case body_raw_call_case_full)
      >- without_smaller_rank_mods (mods_case bodyFullRawCallCalldataTheory.raw_call_calldata_expr_full_ok)
      >- without_smaller_rank_mods (mods_case body_raw_log_case_full)
      >- without_smaller_rank_mods (mods_case body_raw_revert_case_full)
      >- without_smaller_rank_mods (mods_case body_selfdestruct_case_full)
      >- suspend "create"
      >- without_smaller_rank_mods (simp[body_exprs_full_ok_mods_def])
      >- without_smaller_rank_mods
           (simp[body_exprs_full_ok_mods_def, int_calls_expr_def, EVERY_APPEND] >>
            rpt strip_tac >> metis_tac[])
      >- without_smaller_rank_mods (simp[body_base_target_full_ok_mods_def])
      >- without_smaller_rank_mods (simp[body_base_target_full_ok_mods_def])
      >- without_smaller_rank_mods
           (simp[body_base_target_full_ok_mods_def, int_calls_expr_def] >> metis_tac[])
      >- without_smaller_rank_mods
           (simp[body_base_target_full_ok_mods_def, int_calls_expr_def, EVERY_APPEND,
                 eval_base_place_reference_bridge] >>
            rpt strip_tac >> ih_child)
      >- without_smaller_rank_mods
           (simp[body_tuple_target_full_ok_mods_def, int_calls_atarget_def] >> metis_tac[])
      >- without_smaller_rank_mods
           (simp[body_tuple_target_full_ok_mods_def, int_calls_atarget_def] >> metis_tac[])
      >- without_smaller_rank_mods
           (simp[body_tuple_target_full_ok_mods_def, int_calls_atarget_def] >>
            rpt strip_tac >> first_x_assum irule >> asm_rewrite_tac[])
      >- without_smaller_rank_mods (simp[body_tuple_target_full_ok_mods_def])
      >- without_smaller_rank_mods
           (rpt gen_tac >> rpt strip_tac >>
            qpat_x_assum `EVERY _ (int_calls_atargets (_::_))`
              (strip_assume_tac o
               SIMP_RULE bool_ss [int_calls_atarget_def, EVERY_APPEND]) >>
            simp_tac bool_ss [body_tuple_target_full_ok_mods_def] >> conj_tac
            >- (first_x_assum irule >> asm_rewrite_tac[]) >>
            rpt strip_tac >> first_x_assum (drule_then irule) >> asm_rewrite_tac[])
      >- without_smaller_rank_mods (simp[body_tuple_target_full_ok_mods_def])
      >> without_smaller_rank_mods (simp[body_tuple_target_full_ok_mods_def])) >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [forall_initial_guard]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume body_sim_full_mutual_ranked_mods_widened[for_round]:
  rpt strip_tac >> fs[] >> rw[body_for_full_ok_mods_def] >>
  `?mid. for_index_in_bounds cx cur (LENGTH rs) st = (INL T,mid)` by
    (Cases_on `for_index_in_bounds cx cur (LENGTH rs) st` >> fs[]) >>
  first_x_assum irule >> simp[push_scope_with_var_def,return_def] >>
  metis_tac[]
QED

Resume body_sim_full_mutual_ranked_mods_widened[builtin]:
  without_smaller_rank_mods
    (rpt strip_tac >> full_simp_tac bool_ss mods_case_simps >>
     irule (SIMP_RULE bool_ss mods_case_simps body_builtin_case_full)) >>
  asm_rewrite_tac[] >> rpt conj_tac >> rpt strip_tac >>
  TRY (qpat_x_assum `(v : type # expr) = (code_ty,addr)` SUBST_ALL_TAC) >>
  TRY (qpat_assum `code_slice_source bt es = SOME (_,_)`
         (strip_assume_tac o REWRITE_RULE [code_slice_source_SOME]) >>
       gvs[code_slice_source_def, int_calls_expr_def, EVERY_APPEND]) >>
  TRY (qpat_x_assum `bt = Len` SUBST_ALL_TAC >>
       `LENGTH es = 1` by fs[type_check_def, assert_def, vyperContextTheory.builtin_args_length_ok_def] >>
       gvs[listTheory.LENGTH_EQ_1]) >>
  FIRST [ih_child, from_guard]
QED

Resume body_sim_full_mutual_ranked_mods_widened[create]:
  without_smaller_rank_mods
    (rpt gen_tac >> Cases_on `kind` >> rpt strip_tac >>
     full_simp_tac bool_ss mods_case_simps >>
     FIRST [irule create_minimal_proxy_expr_full_ok,
            irule create_copy_expr_full_ok,
            irule create_blueprint_expr_full_ok,
            irule raw_create_expr_full_ok] >>
     ih_child)
QED

Resume body_sim_full_mutual_ranked_mods_widened[intcall]:
  rpt strip_tac >> full_simp_tac bool_ss mods_case_simps >>
  irule (SIMP_RULE bool_ss mods_case_simps body_intcall_case_full) >>
  rpt conj_tac
  >~ [`body_exprs_full_ok_mods _ _ cx es`]
  >- without_smaller_rank_mods (rpt strip_tac >> ih_child)
  >~ [`lookup_callable_function _ _ _ = SOME _`]
  >- (rpt gen_tac >> strip_tac >>
      `ALOOKUP mods src_id_opt = SOME ts` by
        (qpat_assum `get_module_code _ _ = SOME _` mp_tac >>
         qpat_assum `ALOOKUP cx.sources _ = SOME _` (fn th =>
           simp_tac (srw_ss()) [vyperContextTheory.get_module_code_def, th])) >>
      `MEM (src_id_opt,fn) (vyperTypeContract$linked_live_functions mods exps)` by
        fs[int_calls_expr_def] >>
      `?art. vyperTypeContract$check_contract F cx.layouts cx.txn.target mods = SOME art` by
        fs[optionTheory.IS_SOME_EXISTS] >>
      drule_all_then strip_assume_tac callable_compiled_calls_live_mods >>
      `stmts_loop_calls_ok mods (subst_consts_stmts_mods (consts_env_mods mods) ss)` by
        (drule_all_then ACCEPT_TAC callable_body_loop_calls_ok) >>
      Cases_on `(dflts,ss) = ([],[])`
      >- gvs[subst_consts_stmt_mods_def, subst_consts_expr_mods_def,
             body_stmts_nil_case_full, body_exprs_full_ok_mods_def] >>
      `LENGTH (remcode (cx with stk updated_by CONS (src_id_opt,fn))) < rank` by
        (drule_all callable_remcode_decreases >> decide_tac) >>
      qpat_x_assum `!m:num. m < rank ==> _` (drule_then strip_assume_tac) >>
      conj_tac >> first_x_assum irule >>
      simp_tac bool_ss [vyperContextTheory.evaluation_context_accfupds,
                        arithmeticTheory.LESS_EQ_REFL] >>
      rpt conj_tac >>
      FIRST [first_assum ACCEPT_TAC, first_assum MATCH_ACCEPT_TAC]) >>
  fs[int_calls_expr_def]
QED

Finalise body_sim_full_mutual_ranked_mods_widened

val unranked_linked_body_ind_wide = linked_body_ind_wide ``T``;

Theorem body_sim_full_mutual_mods_widened:
  !mods exps. ^(simpLib.SIMP_CONV bool_ss [forall_initial_guard]
    (snd (dest_imp (concl unranked_linked_body_ind_wide))) |> concl |> rhs)
Proof
  rpt gen_tac >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  qmatch_asmsub_rename_tac `ALOOKUP cx.sources cx.txn.target` >>
  qspecl_then [`mods`, `exps`, `LENGTH (remcode cx)`] strip_assume_tac
    body_sim_full_mutual_ranked_mods_widened >>
  first_x_assum irule >> asm_rewrite_tac[arithmeticTheory.LESS_EQ_REFL]
QED

Theorem body_stmt_full_ok_singleton_wide:
  ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] /\
  IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
  EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
    (int_calls_stmt s) /\
  struct_args_unique tops /\
  (!vis mut nr raw fn args dflts ret ss.
     MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
     stmts_loop_calls_ok [(NONE,tops)]
       (subst_consts_stmts (module_consts_env tops []) ss)) /\
  stmt_loop_calls_ok [(NONE,tops)] s ==>
  body_stmt_full_ok cx s
Proof
  strip_tac >>
  `body_stmt_full_ok_mods [(NONE,tops)] [] cx s` by
    (irule (cj 1 (Q.SPECL [`[(NONE,tops)]`,`[]`]
      body_sim_full_mutual_mods_widened)) >>
     simp[alistTheory.ALOOKUP_def,
          constSubstModsTheory.consts_env_mods_singleton,
          constSubstModsTheory.subst_consts_mods_singleton] >>
     conj_tac
     >- first_assum ACCEPT_TAC
     >- metis_tac[vyperTypeContractTheory.check_contract_single_module_exports_ok,
                 optionTheory.IS_SOME_EXISTS]) >>
  `body_stmt_full_ok_mods [(NONE,tops)] [] cx s <=> body_stmt_full_ok cx s` by
    (irule body_stmt_full_ok_mods_singleton >> first_assum ACCEPT_TAC) >>
  metis_tac[]
QED

Theorem body_sim_full_mutual_guarded_wide:
  (!cx s. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_stmt s) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss)) /\
                 stmt_loop_calls_ok [(NONE,tops)] s) ==>
    body_stmt_full_ok cx s) /\
  (!cx ss. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_stmts ss) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss)) /\
                 stmts_loop_calls_ok [(NONE,tops)] ss) ==>
    body_stmts_full_ok cx ss) /\
  (!cx it. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_iterator it) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss))) ==>
    body_iterator_full_ok cx it) /\
  (!cx tyv nm body vs. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_stmts body) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss)) /\
                 stmts_loop_calls_ok [(NONE,tops)] body) ==>
    body_for_full_ok cx tyv nm body vs) /\
  (!cx e. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_expr e) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss))) ==>
    body_expr_full_ok cx e) /\
  (!cx es. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_exprs es) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss))) ==>
    body_exprs_full_ok cx es) /\
  (!cx t. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_target t) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss))) ==>
    body_base_target_full_ok cx t) /\
  (!cx t. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_target t) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss))) ==>
    body_base_target_full_ok cx t) /\
  (!cx g v. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_atarget g) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss))) ==>
    body_tuple_target_full_ok cx g v) /\
  (!cx gs vs. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_atargets gs) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss))) ==>
    body_tuple_targets_full_ok cx gs vs)
Proof
  rpt conj_tac
  >- (rpt gen_tac >> rpt strip_tac >>
      Cases_on `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]` >>
      rpt strip_tac
      >- (TRY (qpat_assum `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (strip_assume_tac)) >>
          TRY (qpat_assum `ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (qspec_then `tops` (assume_tac o SIMP_RULE bool_ss []))) >>
          `body_stmt_full_ok_mods [(NONE,tops)] [] cx s` by
            (irule (cj 1 (Q.SPECL [`[(NONE,tops)]`,`[]`]
              body_sim_full_mutual_mods_widened)) >>
             simp[alistTheory.ALOOKUP_def,
                  constSubstModsTheory.consts_env_mods_singleton,
                  constSubstModsTheory.subst_consts_mods_singleton] >>
             metis_tac[check_single_exports_from_is_some_wide]) >>
          metis_tac[body_stmt_full_ok_mods_singleton])
      >- metis_tac[body_stmt_no_singleton_source_wide])
  >- (rpt gen_tac >> rpt strip_tac >>
      Cases_on `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]` >>
      rpt strip_tac
      >- (TRY (qpat_assum `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (strip_assume_tac)) >>
          TRY (qpat_assum `ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (qspec_then `tops` (assume_tac o SIMP_RULE bool_ss []))) >>
          `body_stmts_full_ok_mods F [(NONE,tops)] [] cx ss` by
            (irule (cj 2 (Q.SPECL [`[(NONE,tops)]`,`[]`]
              body_sim_full_mutual_mods_widened)) >>
             simp[alistTheory.ALOOKUP_def,
                  constSubstModsTheory.consts_env_mods_singleton,
                  constSubstModsTheory.subst_consts_mods_singleton] >>
             metis_tac[check_single_exports_from_is_some_wide]) >>
          metis_tac[body_stmts_full_ok_mods_singleton])
      >- metis_tac[body_stmts_no_singleton_source_wide])
  >- (rpt gen_tac >> rpt strip_tac >>
      Cases_on `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]` >>
      rpt strip_tac
      >- (TRY (qpat_assum `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (strip_assume_tac)) >>
          TRY (qpat_assum `ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (qspec_then `tops` (assume_tac o SIMP_RULE bool_ss []))) >>
          `body_iterator_full_ok_mods [(NONE,tops)] [] cx it` by
            (irule (cj 3 (Q.SPECL [`[(NONE,tops)]`,`[]`]
              body_sim_full_mutual_mods_widened)) >>
             simp[alistTheory.ALOOKUP_def,
                  constSubstModsTheory.consts_env_mods_singleton,
                  constSubstModsTheory.subst_consts_mods_singleton] >>
             metis_tac[check_single_exports_from_is_some_wide]) >>
          metis_tac[body_iterator_full_ok_mods_singleton])
      >- metis_tac[body_iterator_no_singleton_source_wide])
  >- (rpt gen_tac >> rpt strip_tac >>
      Cases_on `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]` >>
      rpt strip_tac
      >- (TRY (qpat_assum `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (strip_assume_tac)) >>
          TRY (qpat_assum `ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (qspec_then `tops` (assume_tac o SIMP_RULE bool_ss []))) >>
          `body_for_full_ok_mods F [(NONE,tops)] [] cx tyv nm body vs` by
            (irule (cj 4 (Q.SPECL [`[(NONE,tops)]`,`[]`]
              body_sim_full_mutual_mods_widened)) >>
             simp[alistTheory.ALOOKUP_def,
                  constSubstModsTheory.consts_env_mods_singleton,
                  constSubstModsTheory.subst_consts_mods_singleton] >>
             metis_tac[check_single_exports_from_is_some_wide]) >>
          metis_tac[body_for_full_ok_mods_singleton])
      >- metis_tac[body_for_no_singleton_source_wide])
  >- (rpt gen_tac >> rpt strip_tac >>
      Cases_on `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]` >>
      rpt strip_tac
      >- (TRY (qpat_assum `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (strip_assume_tac)) >>
          TRY (qpat_assum `ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (qspec_then `tops` (assume_tac o SIMP_RULE bool_ss []))) >>
          `body_expr_full_ok_mods [(NONE,tops)] [] cx e` by
            (irule (cj 5 (Q.SPECL [`[(NONE,tops)]`,`[]`]
              body_sim_full_mutual_mods_widened)) >>
             simp[alistTheory.ALOOKUP_def,
                  constSubstModsTheory.consts_env_mods_singleton,
                  constSubstModsTheory.subst_consts_mods_singleton] >>
             metis_tac[check_single_exports_from_is_some_wide]) >>
          metis_tac[body_expr_full_ok_mods_singleton])
      >- metis_tac[body_expr_no_singleton_source_wide])
  >- (rpt gen_tac >> rpt strip_tac >>
      Cases_on `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]` >>
      rpt strip_tac
      >- (TRY (qpat_assum `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (strip_assume_tac)) >>
          TRY (qpat_assum `ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (qspec_then `tops` (assume_tac o SIMP_RULE bool_ss []))) >>
          `body_exprs_full_ok_mods [(NONE,tops)] [] cx es` by
            (irule (cj 6 (Q.SPECL [`[(NONE,tops)]`,`[]`]
              body_sim_full_mutual_mods_widened)) >>
             simp[alistTheory.ALOOKUP_def,
                  constSubstModsTheory.consts_env_mods_singleton,
                  constSubstModsTheory.subst_consts_mods_singleton] >>
             metis_tac[check_single_exports_from_is_some_wide]) >>
          metis_tac[body_expr_full_ok_mods_singleton])
      >- metis_tac[body_exprs_no_singleton_source_wide])
  >- (rpt gen_tac >> rpt strip_tac >>
      Cases_on `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]` >>
      rpt strip_tac
      >- (TRY (qpat_assum `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (strip_assume_tac)) >>
          TRY (qpat_assum `ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (qspec_then `tops` (assume_tac o SIMP_RULE bool_ss []))) >>
          `body_base_target_full_ok_mods [(NONE,tops)] [] cx t` by
            (irule (cj 7 (Q.SPECL [`[(NONE,tops)]`,`[]`]
              body_sim_full_mutual_mods_widened)) >>
             simp[alistTheory.ALOOKUP_def,
                  constSubstModsTheory.consts_env_mods_singleton,
                  constSubstModsTheory.subst_consts_mods_singleton] >>
             metis_tac[check_single_exports_from_is_some_wide]) >>
          metis_tac[body_base_target_full_ok_mods_singleton])
      >- metis_tac[body_base_target_no_singleton_source_wide])
  >- (rpt gen_tac >> rpt strip_tac >>
      Cases_on `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]` >>
      rpt strip_tac
      >- (TRY (qpat_assum `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (strip_assume_tac)) >>
          TRY (qpat_assum `ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (qspec_then `tops` (assume_tac o SIMP_RULE bool_ss []))) >>
          `body_base_target_full_ok_mods [(NONE,tops)] [] cx t` by
            (irule (cj 8 (Q.SPECL [`[(NONE,tops)]`,`[]`]
              body_sim_full_mutual_mods_widened)) >>
             simp[alistTheory.ALOOKUP_def,
                  constSubstModsTheory.consts_env_mods_singleton,
                  constSubstModsTheory.subst_consts_mods_singleton] >>
             metis_tac[check_single_exports_from_is_some_wide]) >>
          metis_tac[body_base_target_full_ok_mods_singleton])
      >- metis_tac[body_base_target_no_singleton_source_wide])
  >- (rpt gen_tac >> rpt strip_tac >>
      Cases_on `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]` >>
      rpt strip_tac
      >- (TRY (qpat_assum `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (strip_assume_tac)) >>
          TRY (qpat_assum `ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (qspec_then `tops` (assume_tac o SIMP_RULE bool_ss []))) >>
          `body_tuple_target_full_ok_mods [(NONE,tops)] [] cx g v` by
            (irule (cj 9 (Q.SPECL [`[(NONE,tops)]`,`[]`]
              body_sim_full_mutual_mods_widened)) >>
             simp[alistTheory.ALOOKUP_def,
                  constSubstModsTheory.consts_env_mods_singleton,
                  constSubstModsTheory.subst_consts_mods_singleton] >>
             metis_tac[check_single_exports_from_is_some_wide]) >>
          metis_tac[body_tuple_target_full_ok_mods_singleton])
      >- metis_tac[body_tuple_target_no_singleton_source_wide])
  >- (rpt gen_tac >> rpt strip_tac >>
      Cases_on `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]` >>
      rpt strip_tac
      >- (TRY (qpat_assum `?tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (strip_assume_tac)) >>
          TRY (qpat_assum `ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]`
            (qspec_then `tops` (assume_tac o SIMP_RULE bool_ss []))) >>
          `body_tuple_targets_full_ok_mods [(NONE,tops)] [] cx gs vs` by
            (irule (cj 10 (Q.SPECL [`[(NONE,tops)]`,`[]`]
              body_sim_full_mutual_mods_widened)) >>
             simp[alistTheory.ALOOKUP_def,
                  constSubstModsTheory.consts_env_mods_singleton,
                  constSubstModsTheory.subst_consts_mods_singleton] >>
             metis_tac[check_single_exports_from_is_some_wide]) >>
          metis_tac[body_tuple_target_full_ok_mods_singleton])
      >- metis_tac[body_tuple_target_no_singleton_source_wide])
QED

Theorem body_sim_full_mutual:
  (!cx s. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_stmt s) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss)) /\
                 stmt_loop_calls_ok [(NONE,tops)] s) ==>
    body_stmt_full_ok cx s) /\
  (!cx ss. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_stmts ss) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss)) /\
                 stmts_loop_calls_ok [(NONE,tops)] ss) ==>
    body_stmts_full_ok cx ss) /\
  (!cx it. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_iterator it) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss))) ==>
    body_iterator_full_ok cx it) /\
  (!cx tyv nm body vs. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_stmts body) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss)) /\
                 stmts_loop_calls_ok [(NONE,tops)] body) ==>
    body_for_full_ok cx tyv nm body vs) /\
  (!cx e. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_expr e) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss))) ==>
    body_expr_full_ok cx e) /\
  (!cx es. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_exprs es) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss))) ==>
    body_exprs_full_ok cx es) /\
  (!cx t. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_target t) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss))) ==>
    body_base_target_full_ok cx t) /\
  (!cx g v. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_atarget g) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss))) ==>
    body_tuple_target_full_ok cx g v) /\
  (!cx gs vs. (!tops. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] ==>
                 IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
                 EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
                   (int_calls_atargets gs) /\
                 struct_args_unique tops /\
                 (!vis mut nr raw fn args dflts ret ss.
                    MEM (FunctionDecl vis mut nr raw fn args dflts ret ss) tops ==>
                    stmts_loop_calls_ok [(NONE,tops)]
                      (subst_consts_stmts (module_consts_env tops []) ss))) ==>
    body_tuple_targets_full_ok cx gs vs)
Proof
  rpt conj_tac
  >- (rpt gen_tac >> rpt strip_tac >>
      irule (cj 1 body_sim_full_mutual_guarded_wide) >>
      metis_tac[])
  >- (rpt gen_tac >> rpt strip_tac >>
      irule (cj 2 body_sim_full_mutual_guarded_wide) >>
      metis_tac[])
  >- (rpt gen_tac >> rpt strip_tac >>
      irule (cj 3 body_sim_full_mutual_guarded_wide) >>
      metis_tac[])
  >- (rpt gen_tac >> rpt strip_tac >>
      irule (cj 4 body_sim_full_mutual_guarded_wide) >>
      metis_tac[])
  >- (rpt gen_tac >> rpt strip_tac >>
      irule (cj 5 body_sim_full_mutual_guarded_wide) >>
      metis_tac[])
  >- (rpt gen_tac >> rpt strip_tac >>
      irule (cj 6 body_sim_full_mutual_guarded_wide) >>
      metis_tac[])
  >- (rpt gen_tac >> rpt strip_tac >>
      irule (cj 7 body_sim_full_mutual_guarded_wide) >>
      metis_tac[])
  >- (rpt gen_tac >> rpt strip_tac >>
      irule (cj 9 body_sim_full_mutual_guarded_wide) >>
      metis_tac[])
  >- (rpt gen_tac >> rpt strip_tac >>
      irule (cj 10 body_sim_full_mutual_guarded_wide) >>
      metis_tac[])
QED

Theorem body_stmts_sim_full:
  !DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv cx env env'
   ret_ty lctx RetQ ss es.
    body_inv tops ctx cenv cx /\
    IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,tops)]) /\
    EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,tops)] []))
      (int_calls_stmts ss) /\
    shadow_body_inv tops ctx shadow_ctx /\ struct_args_unique tops /\
    supported_stmts tops bindings ss /\
    (!vis mut nr raw fn args dflts ret body.
       MEM (FunctionDecl vis mut nr raw fn args dflts ret body) tops ==>
       stmts_loop_calls_ok [(NONE,tops)] body) /\
    stmts_loop_calls_ok [(NONE,tops)] ss /\
    (!target. supported_stmts_expr_exists
       (expr_abi_decode_target_root target) ss ==>
       occurs_abi_decode_target target tops) /\
    body_const_cells_agree [(NONE,tops)] cx env es /\
    expr_sim_inv cenv cx env es /\ ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmts env ret_ty ss = SOME env' /\
    stmts_exprs_ok cenv ss /\
    call_evaluation_safe cx (int_calls_stmts ss) /\
    frame_ret_ok_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty ==>
    stmt_frag_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (bodyPtrDefs$stmts_accesses cenv.ce_modules ss) (stmts_env cenv lctx ret_ty ss)
      (stmts_env (gas_shadow_env T cenv) lctx ret_ty (MAP gas_shadow_stmt ss))
      (eval_stmts cx ss) es
Proof
  rpt strip_tac >>
  `!vis mut nr raw fn args dflts ret body.
      MEM (FunctionDecl vis mut nr raw fn args dflts ret body) tops ==>
      stmts_loop_calls_ok [(NONE,tops)] (subst_consts_stmts (module_consts_env tops []) body)` by
    (qpat_assum `body_const_cells_agree _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [body_const_cells_agree_def]) >>
     `cx_tops cx = tops` by
       (drule_then (ACCEPT_TAC o CONJUNCT2) bodyInvCodePropsTheory.body_inv_main_code) >>
     rpt strip_tac >>
     drule checked_subst_consts_loop_calls_ok >>
     simp[] >> disch_then irule >> gvs[] >> metis_tac[]) >>
  `!ts. ALOOKUP cx.sources cx.txn.target = SOME [(NONE,ts)] ==>
        IS_SOME (vyperTypeContract$check_contract F cx.layouts cx.txn.target [(NONE,ts)]) /\
        EVERY (\k. MEM k (vyperTypeContract$linked_live_functions [(NONE,ts)] []))
          (int_calls_stmts ss) /\
        struct_args_unique ts /\
        (!vis mut nr raw fn args dflts ret body.
           MEM (FunctionDecl vis mut nr raw fn args dflts ret body) ts ==>
           stmts_loop_calls_ok [(NONE,ts)]
             (subst_consts_stmts (module_consts_env ts []) body)) /\
        stmts_loop_calls_ok [(NONE,ts)] ss` by
    (qpat_assum `body_inv _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [body_inv_def]) >>
     rpt gen_tac >> strip_tac >>
     `ts = tops` by
       (qpat_x_assum `ALOOKUP _ _ = SOME [(NONE,ts)]` mp_tac >> simp[]) >>
     simp[] >> first_assum ACCEPT_TAC) >>
  drule_then (PURE_REWRITE_TAC o single o
    MATCH_MP bodyInvCodePropsTheory.contract_inv_cenv_modules) body_inv_contract >>
  metis_tac[body_sim_full_mutual, body_stmts_full_ok_def]
QED

(* The statement-list judgment of a linked contract's active module. *)
Theorem body_stmts_sim_full_mods:
  !DF lo d PG mods exps src tops bindings ctx shadow_ctx func shadow_func
    cenv cx env env' ret_ty lctx RetQ ss es.
    contract_inv mods exps ctx cenv cx /\
    module_body_inv mods src tops cenv cx /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    vyperTypeContract$exports_ok cx.layouts cx.txn.target mods exps /\
    EVERY (struct_args_unique o SND) mods /\
    (!sid ts vis mut nr raw fn args dflts ret body.
       ALOOKUP mods sid = SOME ts /\
       MEM (FunctionDecl vis mut nr raw fn args dflts ret body) ts ==>
       stmts_loop_calls_ok mods
         (subst_consts_stmts_mods (consts_env_mods mods) body)) /\
    stmts_loop_calls_ok mods ss /\
    EVERY (\k. MEM k (vyperTypeContract$linked_live_functions mods exps))
      (int_calls_stmts ss) /\
    supported_stmts (main_module mods) bindings ss /\
    (!target. supported_stmts_expr_exists
       (expr_abi_decode_target_root target) ss ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\ ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmts env ret_ty ss = SOME env' /\
    stmts_exprs_ok cenv ss /\
    ~supported_stmts_expr_exists (unallocated_bare_global_root cenv env) ss /\
    (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
                (vyperSubscriptOverlap$accesses_stmts ss) /\
           IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
           IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
    call_evaluation_safe cx (int_calls_stmts ss) /\
    frame_ret_ok_full_mods F mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty ==>
    stmt_frag_full_mods F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (bodyPtrDefs$stmts_accesses cenv.ce_modules ss) (stmts_env cenv lctx ret_ty ss)
      (stmts_env (gas_shadow_env T cenv) lctx ret_ty (MAP gas_shadow_stmt ss))
      (eval_stmts cx ss) es
Proof
  rpt gen_tac >> strip_tac >>
  `ALOOKUP cx.sources cx.txn.target = SOME mods` by
    fs[bodyInvSplitTheory.contract_inv_def] >>
  drule_then assume_tac body_const_cells_agree_runtime_check >>
  `body_stmts_full_ok_mods F mods exps cx ss` by
    (irule (cj 2 (Q.SPECL [`mods`, `exps`] body_sim_full_mutual_mods_widened)) >>
     asm_rewrite_tac[]) >>
  drule_then (PURE_REWRITE_TAC o single) bodyInvCodePropsTheory.contract_inv_cenv_modules >>
  qpat_x_assum `body_stmts_full_ok_mods F _ _ _ _`
    (mp_tac o REWRITE_RULE [body_stmts_full_ok_mods_def]) >>
  disch_then irule >> asm_rewrite_tac[] >>
  rpt conj_tac
  >- (qexists_tac `bindings` >> first_assum ACCEPT_TAC)
  >- (qexistsl_tac [`env`,`env'`] >> asm_rewrite_tac[]) >>
  qexistsl_tac [`src`,`tops`] >> first_assum ACCEPT_TAC
QED
