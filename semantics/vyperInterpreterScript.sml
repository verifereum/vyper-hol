Theory vyperInterpreter
Ancestors
  vyperCallOutcome[ignore_grammar]
  arithmetic alist combin option list finite_map pair
  rich_list sorting vfmState vfmContext
  vfmExecution[ignore_grammar] vyperAST vyperGetter vyperABI
  vyperMisc vyperValue vyperValueOperation vyperStorage vyperContext vyperState
  vyperEvent vyperEvmBoundary vyperCreate vyperRuntimeAccounts
  vyperSubscriptOverlap constSubstMods[qualified]
Libs
  wordsLib intLib monadsyntax

(* Import only the two outcome selectors used here, without EVM/crypto
   grammar shadowing source operations in existing proof consumers. *)
val () = overload_on ("call_outcome_success", Term.prim_mk_const
  {Thy = "extCallOracle", Name = "recordtype.call_outcome.seldef.co_success"});
val () = overload_on ("call_outcome_return_data", Term.prim_mk_const
  {Thy = "extCallOracle", Name = "recordtype.call_outcome.seldef.co_returnData"});

(* manipulating (internal call) function stack *)

Definition push_function_def:
  push_function src_fn sc cx st =
  return (cx with stk updated_by CONS src_fn)
    $ st with scopes := [sc]
End


Definition pop_function_def:
  pop_function prev = set_scopes prev
End


(* helper for sending ether between accounts *)

Definition transfer_value_def:
  transfer_value fromAddr toAddr amount =
  if amount = 0 ∨ fromAddr = toAddr then return () else do
    acc <- get_accounts;
    sender <<- lookup_account fromAddr acc;
    check (amount <= sender.balance) "transfer_value amount";
    recipient <<- lookup_account toAddr acc;
    check (recipient.balance + amount < 2 ** 256) "transfer_value recipient overflow";
    update_accounts (
      update_account fromAddr (sender with balance updated_by (flip $- amount)) o
      update_account toAddr (recipient with balance updated_by ($+ amount)));
  od
End


(* machinery for calls to functions in a Vyper contract, and for internal calls
* within a contract, including implicit functions associated with public
* variables *)

(* Deploy lookup deliberately synthesizes an empty payable constructor when no
   matching declaration is found.  Thus source contracts without an explicit
   __init__ use the ordinary constructor-call path; Deploy lookup on a finite
   declaration list does not return NONE. *)
Definition lookup_function_def:
  lookup_function src_id_opt name Deploy [] = SOME (Payable, F, [], [], NoneT, []) ∧
  lookup_function src_id_opt name vis [] = NONE ∧
  lookup_function src_id_opt name vis (FunctionDecl fv fm nr _ id args dflts ret body :: ts) =
  (if id = name ∧ vis = fv then SOME (fm, nr, args, dflts, ret, body)
   else lookup_function src_id_opt name vis ts) ∧
  lookup_function src_id_opt name External (VariableDecl (Public nr) mut id typ _ :: ts) =
  (if id = name then
    let ne = TopLevelName typ (src_id_opt, id) in
    if ¬is_ArrayT typ
    then SOME (View, nr, [], [], typ, [Return (SOME ne)])
    else SOME $ getter nr ne (BaseT (UintT 256)) (Type (ArrayT_type typ))
   else lookup_function src_id_opt name External ts) ∧
  lookup_function src_id_opt name External (HashMapDecl (Public nr) _ id kt vt _ :: ts) =
  (if id = name then SOME $ getter nr (TopLevelName NoneT (src_id_opt, id)) kt vt
   else lookup_function src_id_opt name External ts) ∧
  lookup_function src_id_opt name vis (_ :: ts) =
    lookup_function src_id_opt name vis ts
End


(* Lookup function callable via IntCall: Internal always, Deploy only during deployment *)
Definition lookup_callable_function_def:
  lookup_callable_function in_deploy name ts =
    case lookup_function NONE name Internal ts of
    | SOME x => SOME x
    | NONE => if in_deploy then lookup_function NONE name Deploy ts else NONE
End


(* ===== @raw_return declarations ===== *)

(* TOP-LEVEL: lookup_raw_return
   The @raw_return flag of the first FunctionDecl matching (name, vis), and NONE
   when ts declares no such function.  Same selection order as lookup_function's
   FunctionDecl case, so both lookups reach the same declaration first. *)
Definition lookup_raw_return_def:
  lookup_raw_return src_id_opt name vis [] = NONE ∧
  lookup_raw_return src_id_opt name vis
    (FunctionDecl fv fm nr rr id args dflts ret body :: ts) =
  (if id = name ∧ vis = fv then SOME rr
   else lookup_raw_return src_id_opt name vis ts) ∧
  lookup_raw_return src_id_opt name vis (_ :: ts) =
    lookup_raw_return src_id_opt name vis ts
End


(* TOP-LEVEL: lookup_raw_return_or_F
   lookup_raw_return with "no such function" folded into F. *)
Definition lookup_raw_return_or_F_def:
  lookup_raw_return_or_F src_id_opt name vis ts =
    case lookup_raw_return src_id_opt name vis ts of
      SOME rr => rr
    | NONE => F
End


(* KEY LEMMA: the reported flag comes from a declaration of that name and
   visibility, so a positive answer is justified. *)
Theorem lookup_raw_return_MEM:
  ∀src name vis ts rr.
    lookup_raw_return src name vis ts = SOME rr ==>
    ∃fv fm nr id args dflts ret body.
      MEM (FunctionDecl fv fm nr rr id args dflts ret body) ts ∧
      id = name ∧ vis = fv
Proof
  Induct_on `ts` >> TRY (Cases_on `h`) >> TRY (Cases_on `h`)
  >> rw[lookup_raw_return_def, AllCaseEqs()] >> metis_tac[]
QED

Definition bind_arguments_def:
  bind_arguments tenv ([]: argument list) [] = SOME (FEMPTY: scope) ∧
  bind_arguments tenv ((id, typ)::params) (v::vs) =
    (case evaluate_type tenv typ of NONE => NONE | SOME tv =>
     case safe_cast tv v of NONE => NONE | SOME v =>
      OPTION_MAP (λm. m |+ (id,
        <| assignable := T; type := tv; value := v; popped := [] |>))
        (bind_arguments tenv params vs)) ∧
  bind_arguments _ _ _ = NONE
End



Definition handle_function_def:
  handle_function (ReturnException v) = return v ∧
  handle_function (Error e) = raise $ Error e ∧
  handle_function (AssertException str) = raise $ AssertException str ∧
  handle_function HaltException = raise HaltException ∧
  handle_function _ = raise $ Error (TypeError "handle_function")
End


(* helpers for the termination argument for the main interpreter definition
* (evaulate_def below) *)

(* Cached helper for the callable-table part of bound_def termination. *)
Theorem callable_table_measure_ADELKEY_LE[local]:
  !key ts dflts ss.
    ALOOKUP ts key = SOME (dflts, ss) ==>
    SUM (MAP (\(k, dflts, ss). list_size expr_size dflts + list_size stmt_size ss)
             (ADELKEY key ts)) +
    (list_size expr_size dflts + list_size stmt_size ss) <=
    SUM (MAP (\(k, dflts, ss). list_size expr_size dflts + list_size stmt_size ss) ts)
Proof
  rpt strip_tac >>
  drule ALOOKUP_MEM >>
  rw[ADELKEY_def] >>
  qmatch_goalsub_abbrev_tac `MAP f (FILTER P ts)` >>
  drule_then(qspecl_then[`f`,`P`]mp_tac) SUM_MAP_FILTER_MEM_LE >>
  simp[Abbr`P`, Abbr`f`]
QED

Definition bound_def:
  stmt_bound ts Pass = 0n ∧
  stmt_bound ts Continue = 0 ∧
  stmt_bound ts Break = 0 ∧
  stmt_bound ts (Return NONE) = 0 ∧
  stmt_bound ts (Return (SOME e)) =
    1 + expr_bound ts e ∧
  stmt_bound ts (Raise RaiseBare) = 0 ∧
  stmt_bound ts (Raise RaiseUnreachable) = 0 ∧
  stmt_bound ts (Raise (RaiseReason e)) =
    1 + expr_bound ts e ∧
  stmt_bound ts (Raise (RaiseCustomError err)) =
    1 + exprs_bound ts (custom_error_exprs err) ∧
  stmt_bound ts (Assert e1 AssertBare) =
    1 + expr_bound ts e1 ∧
  stmt_bound ts (Assert e1 AssertUnreachable) =
    1 + expr_bound ts e1 ∧
  stmt_bound ts (Assert e1 (AssertReason e2)) =
    1 + expr_bound ts e1
      + expr_bound ts e2 ∧
  stmt_bound ts (Assert e1 (AssertCustomError err)) =
    1 + expr_bound ts e1
      + exprs_bound ts (custom_error_exprs err) ∧
  stmt_bound ts (Log _ es) =
    1 + exprs_bound ts es ∧
  stmt_bound ts (AnnAssign _ _ e) =
    1 + expr_bound ts e ∧
  stmt_bound ts (Append bt e) =
    1 + base_target_bound ts bt
      + expr_bound ts e ∧
  stmt_bound ts (Extend bt e) =
    1 + base_target_bound ts bt
      + expr_bound ts e ∧
  stmt_bound ts (Assign g e) =
    1 + target_bound ts g
      + expr_bound ts e ∧
  stmt_bound ts (AugAssign _ bt _ e) =
    1 + base_target_bound ts bt
      + expr_bound ts e ∧
  stmt_bound ts (If e ss1 ss2) =
    1 + expr_bound ts e +
     MAX (stmts_bound ts ss1)
         (stmts_bound ts ss2) ∧
  stmt_bound ts (For _ _ it n ss) =
    1 + iterator_bound ts it +
    1 + n + n * (stmts_bound ts ss) ∧
  stmt_bound ts (Expr e) =
    1 + expr_bound ts e ∧
  stmts_bound ts [] = 0 ∧
  stmts_bound ts (s::ss) =
    1 + stmt_bound ts s
      + stmts_bound ts ss ∧
  iterator_bound ts (Array e) =
    1 + expr_bound ts e ∧
  iterator_bound ts (Range e1 e2) =
    1 + expr_bound ts e1
      + expr_bound ts e2 ∧
  target_bound ts (BaseTarget bt) =
    1 + base_target_bound ts bt ∧
  target_bound ts (TupleTarget gs) =
    1 + targets_bound ts gs ∧
  targets_bound ts [] = 0 ∧
  targets_bound ts (g::gs) =
    1 + target_bound ts g
      + targets_bound ts gs ∧
  base_target_bound ts (NameTarget _) = 0 ∧
  base_target_bound ts (TopLevelNameTarget _) = 0 ∧
  base_target_bound ts (AttributeTarget bt _) =
    1 + base_target_bound ts bt ∧
  base_target_bound ts (SubscriptTarget bt e) =
    1 + base_target_bound ts bt
      + expr_bound ts e ∧
  expr_bound ts (Name _ _) = 0 ∧
  expr_bound ts (TopLevelName _ _) = 0 ∧
  expr_bound ts (FlagMember _ _ _) = 0 ∧
  expr_bound ts (IfExp _ e1 e2 e3) =
    1 + expr_bound ts e1
      + MAX (expr_bound ts e2)
            (expr_bound ts e3) ∧
  expr_bound ts (Subscript _ e1 e2) =
    1 + expr_bound ts e1
      + expr_bound ts e2 ∧
  expr_bound ts (Attribute _ e _) =
    1 + expr_bound ts e ∧
  expr_bound ts (Literal _ _) = 0 ∧
  expr_bound ts (StructLit _ _ kes) =
    1 + exprs_bound ts (MAP SND kes) ∧
  expr_bound ts (Builtin _ _ es) =
    1 + exprs_bound ts es ∧
  expr_bound ts (Pop _ bt) =
    1 + base_target_bound ts bt ∧
  expr_bound ts (TypeBuiltin _ _ _ es) =
    1 + exprs_bound ts es ∧
  expr_bound ts (Call _ (IntCall _ (src_id_opt, fn)) es drv) =
    1 + exprs_bound ts es
      + (case drv of NONE => 0 | SOME e => expr_bound ts e)
      + (case ALOOKUP ts (src_id_opt, fn) of
         | SOME (dflts, ss) => exprs_bound (ADELKEY (src_id_opt, fn) ts) dflts
                             + stmts_bound (ADELKEY (src_id_opt, fn) ts) ss
         | NONE => 0) ∧
  expr_bound ts (Call _ t es drv) =
    1 + exprs_bound ts es
      + (case drv of NONE => 0 | SOME e => expr_bound ts e) ∧
  exprs_bound ts [] = 0 ∧
  exprs_bound ts (e::es) =
    1 + expr_bound ts e
      + exprs_bound ts es
Termination
  WF_REL_TAC ‘measure (λx. case x of
  | INR (INR (INR (INR (INR (INR (INR (ts, es))))))) =>
      SUM (MAP (λ(k, dflts, ss). list_size expr_size dflts + list_size stmt_size ss) ts) +
      list_size expr_size es
  | INR (INR (INR (INR (INR (INR (INL (ts, e))))))) =>
      SUM (MAP (λ(k, dflts, ss). list_size expr_size dflts + list_size stmt_size ss) ts) +
      expr_size e
  | INR (INR (INR (INR (INR (INL (ts, bt)))))) =>
      SUM (MAP (λ(k, dflts, ss). list_size expr_size dflts + list_size stmt_size ss) ts) +
      base_assignment_target_size bt
  | INR (INR (INR (INR (INL (ts, gs))))) =>
      SUM (MAP (λ(k, dflts, ss). list_size expr_size dflts + list_size stmt_size ss) ts) +
      list_size assignment_target_size gs
  | INR (INR (INR (INL (ts, g)))) =>
      SUM (MAP (λ(k, dflts, ss). list_size expr_size dflts + list_size stmt_size ss) ts) +
      assignment_target_size g
  | INR (INR (INL (ts, it))) =>
      SUM (MAP (λ(k, dflts, ss). list_size expr_size dflts + list_size stmt_size ss) ts) +
      iterator_size it
  | INR (INL (ts, ss)) =>
      SUM (MAP (λ(k, dflts, ss). list_size expr_size dflts + list_size stmt_size ss) ts) +
      list_size stmt_size ss
  | INL (ts, s) =>
      SUM (MAP (λ(k, dflts, ss). list_size expr_size dflts + list_size stmt_size ss) ts) +
      stmt_size s)’
  \\ rw[MAP_MAP_o, list_size_pair_size_map]
  \\ TRY (gvs[] \\ drule callable_table_measure_ADELKEY_LE \\ simp[])
End

Theorem exprs_bound_DROP:
  ∀ts n es. exprs_bound ts (DROP n es) ≤ exprs_bound ts es
Proof
  Induct_on `es` \\ rw[bound_def, DROP_def]
  \\ Cases_on`n` \\ gvs[]
  \\ qmatch_goalsub_rename_tac`DROP n es`
  \\ first_x_assum(qspecl_then[`ts`,`n`]mp_tac)
  \\ simp[]
QED

Theorem order_custom_error_kwargs_exprs_bound:
  ∀params kwargs es ts.
    order_custom_error_kwargs params kwargs = SOME es ⇒
    exprs_bound ts es = exprs_bound ts (MAP SND kwargs)
Proof
  rpt strip_tac >> drule order_custom_error_kwargs_SOME >> simp[]
QED

Theorem order_custom_error_args_exprs_bound:
  order_custom_error_args params err = SOME es ⇒
  exprs_bound ts es = exprs_bound ts (custom_error_exprs err)
Proof
  Cases_on `err` >>
  Cases_on `l` >>
  Cases_on `l0`
  >- simp[order_custom_error_args_def, custom_error_exprs_def]
  >- (rw[order_custom_error_args_def, custom_error_exprs_def] >>
      drule order_custom_error_kwargs_exprs_bound >> simp[])
  >- simp[order_custom_error_args_def, custom_error_exprs_def]
  >- simp[order_custom_error_args_def, custom_error_exprs_def]
QED

Theorem exprs_bound_TAKE:
  ∀ts n es. exprs_bound ts (TAKE n es) ≤ exprs_bound ts es
Proof
  Induct_on `es` >> Cases_on `n` >> simp[bound_def]
QED

Theorem exprs_bound_TAKE_DROP:
  exprs_bound ts (TAKE n (DROP k es)) <= exprs_bound ts es
Proof
  irule LESS_EQ_TRANS >>
  qexists_tac `exprs_bound ts (DROP k es)` >>
  simp[exprs_bound_TAKE, exprs_bound_DROP]
QED

Theorem exprs_bound_APPEND:
  ∀xs ys. exprs_bound ts (xs ++ ys) = exprs_bound ts xs + exprs_bound ts ys
Proof
  Induct >> simp[bound_def]
QED

Theorem exprs_bound_create_operand_order:
  exprs_bound ts (create_operand_order kind has_salt es) = exprs_bound ts es
Proof
  `∀n xs. exprs_bound ts (DROP n xs) + exprs_bound ts (TAKE n xs) =
          exprs_bound ts xs`
    by metis_tac[exprs_bound_APPEND, TAKE_DROP, ADD_COMM] >>
  Cases_on `kind` >> Cases_on `es` >>
  simp[create_operand_order_def, bound_def, exprs_bound_APPEND] >>
  rename1 `_ :: t` >> Cases_on `t` >>
  simp[create_operand_order_def, bound_def, exprs_bound_APPEND] >>
  metis_tac[ADD_COMM, ADD_ASSOC]
QED

(* Extract callable functions - for termination proof *)
(* Internal and Deploy are separate so we can order Internal before Deploy *)
Definition dest_Internal_Fn_def:
  dest_Internal_Fn (FunctionDecl Internal _ _ _ fn _ dflts _ ss) = [(fn, (dflts, ss))] ∧
  dest_Internal_Fn _ = []
End

Definition dest_Deploy_Fn_def:
  dest_Deploy_Fn (FunctionDecl Deploy _ _ _ fn _ dflts _ ss) = [(fn, (dflts, ss))] ∧
  dest_Deploy_Fn _ = []
End

(* For a single module, get its callable function definitions tagged with source_id *)
(* Keys are (source_id, fn). Internal entries come before Deploy entries. *)
(* This matches lookup_callable_function which tries Internal first. *)
Definition module_fns_def:
  module_fns src_id ts =
    MAP (λ(fn, ss). ((src_id, fn), ss))
        (FLAT (MAP dest_Internal_Fn ts) ++ FLAT (MAP dest_Deploy_Fn ts))
End

(* Get all callable function definitions from all modules, keyed by (source_id, fn) *)
Definition remcode_def:
  remcode cx =
  case ALOOKUP cx.sources cx.txn.target of
    NONE => []
  | SOME mods =>
      FILTER (λ((src_id, fn), ss). ¬MEM (src_id, fn) cx.stk)
        (FLAT (MAP (λ(src_id, ts). module_fns src_id ts) mods))
End

(* Whether array subscript e1[e2] reads its base before evaluating its index:
   the index could resize a dynamic array the base was derived from. *)
Definition subscript_reads_base_def:
  subscript_reads_base cx e1 e2 =
    subscript_overlap
      (case ALOOKUP cx.sources cx.txn.target of NONE => [] | SOME mods => mods)
      e1 e2
End


Definition target_argument_rechecks_def:
  target_argument_rechecks cx t e =
    target_argument_overlap
      (case ALOOKUP cx.sources cx.txn.target of NONE => [] | SOME mods => mods)
      t e
End


Theorem subscript_reads_base_through_dynarray:
  subscript_reads_base cx e1 e2 ⇒
  is_ArrayT (expr_type e1) ∧
  (base_through_dynarray e1 ∨
   base_through_dynarray
     (constSubstMods$subst_consts_expr_mods
        (constSubstMods$consts_env_mods
           (case ALOOKUP cx.sources cx.txn.target of
              NONE => [] | SOME mods => mods)) e1))
Proof
  rw[subscript_reads_base_def] >> drule subscript_overlap_through_dynarray >>
  simp[]
QED

(* these helpers are also for termination, to enable HOL4's definition machinery
* to "see through" the state-exception monad when constructing the termination
* conditions *)

(* Keep these small monadic congruences independent of the large ambient
   interpreter simpset, and split only the result being sequenced. *)
val monad_cong_ss = bool_ss ++ rewrites
  [pairTheory.pair_case_thm, sumTheory.sum_case_def, pairTheory.PAIR_EQ,
   sumTheory.INL_11, sumTheory.INR_11, sumTheory.sum_distinct];

Theorem bind_cong_implicit[defncong]:
  (f = f') ∧
  (∀s x t. f' s = (INL x, t) ==> g x t = g' x t)
  ⇒
  bind f g = bind f' g'
Proof
  disch_then (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)
  \\ CONV_TAC FUN_EQ_CONV \\ qx_gen_tac `s`
  \\ Cases_on `f' s` \\ rename1 `f' s = (result, st)`
  \\ Cases_on `result`
  \\ asm_simp_tac monad_cong_ss [bind_def]
  \\ first_x_assum irule \\ goal_assum drule
QED

Theorem ignore_bind_cong_implicit[defncong]:
  (f = f') ∧
  (∀s x t. f' s = (INL x, t) ⇒ g t = g' t)
  ⇒
  ignore_bind f g = ignore_bind f' g'
Proof
  REWRITE_TAC [ignore_bind_def]
  \\ strip_tac \\ irule bind_cong_implicit
  \\ asm_simp_tac monad_cong_ss []
  \\ first_assum ACCEPT_TAC
QED

Theorem try_cong[defncong]:
  (f s = f' s') ∧
  (∀e t. f' s = (INR e, t) ⇒ h e t = h' e t) ∧
  (s = s')
  ⇒
  try f h s = try f' h' s'
Proof
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))
  \\ Cases_on `f' s` \\ rename1 `f' s = (result, st)`
  \\ Cases_on `result`
  \\ asm_simp_tac monad_cong_ss [try_def]
QED

Theorem try_cong_implicit[defncong]:
  (f = f') ∧
  (∀s e t. f' s = (INR e, t) ⇒ h e t = h' e t)
  ⇒
  try f h = try f' h'
Proof
  disch_then (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)
  \\ CONV_TAC FUN_EQ_CONV \\ qx_gen_tac `s`
  \\ Cases_on `f' s` \\ rename1 `f' s = (result, st)`
  \\ Cases_on `result`
  \\ asm_simp_tac monad_cong_ss [try_def]
  \\ first_x_assum irule \\ goal_assum drule
QED

Theorem bind_cong[defncong]:
  (f s = f' s') ∧
  (∀x t. f' s = (INL x, t) ==> g x t = g' x t) ∧
  (s = s')
  ⇒
  bind f g s = bind f' g' s'
Proof
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))
  \\ Cases_on `f' s` \\ rename1 `f' s = (result, st)`
  \\ Cases_on `result`
  \\ asm_simp_tac monad_cong_ss [bind_def]
QED

Theorem ignore_bind_cong[defncong]:
  (f s = f' s') ∧
  (∀x t. f' s = (INL x, t) ⇒ g t = g' t) ∧
  (s = s')
  ⇒
  ignore_bind f g s = ignore_bind f' g' s'
Proof
  REWRITE_TAC [ignore_bind_def]
  \\ strip_tac \\ irule bind_cong
  \\ asm_simp_tac monad_cong_ss []
QED

Theorem finally_cong[defncong]:
  (f s = f' s') ∧
  (∀x t. f' s = (x, t) ⇒ g t = g' t) ∧
  (s = s')
  ⇒
  finally f g s = finally f' g' s'
Proof
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))
  \\ Cases_on `f' s` \\ rename1 `f' s = (result, st)`
  \\ Cases_on `result`
  \\ asm_simp_tac monad_cong_ss [finally_def]
  \\ irule ignore_bind_cong
  \\ asm_simp_tac monad_cong_ss []
QED

Theorem finally_unless_halt_cong[defncong]:
  (f s = f' s') ∧
  (∀x t. f' s = (x, t) ⇒ g t = g' t) ∧ (s = s') ⇒
  finally_unless_halt f g s = finally_unless_halt f' g' s'
Proof
  rpt strip_tac >> gvs[] >> Cases_on `f' s` >>
  rename1 `f' s = (result, st)` >> Cases_on `result` >>
  TRY (rename1 `INR ex` >> Cases_on `ex`) >>
  simp[finally_unless_halt_def] >> irule ignore_bind_cong >>
  asm_simp_tac monad_cong_ss []
QED

(* lookup_function with Internal finds body via ALOOKUP on dest_Internal_Fn *)
Theorem lookup_function_Internal_imp_ALOOKUP:
  ∀src_id_opt fn vis ts v nr w x y z.
  lookup_function src_id_opt fn vis ts = SOME (v,nr,w,x,y,z) ∧ vis = Internal ⇒
  (x, z) = ([], []) ∨ ALOOKUP (FLAT (MAP dest_Internal_Fn ts)) fn = SOME (x, z)
Proof
  ho_match_mp_tac lookup_function_ind
  \\ rw[lookup_function_def, dest_Internal_Fn_def]
  \\ gvs[dest_Internal_Fn_def]
  \\ rename1 `FunctionDecl fv _ _ _ _ _ _ _ _`
  \\ Cases_on `fv` \\ gvs[dest_Internal_Fn_def]
QED

(* lookup_function with Deploy finds body via ALOOKUP on dest_Deploy_Fn *)
Theorem lookup_function_Deploy_imp_ALOOKUP:
  ∀src_id_opt fn vis ts v nr w x y z.
  lookup_function src_id_opt fn vis ts = SOME (v,nr,w,x,y,z) ∧ vis = Deploy ⇒
  (x, z) = ([], []) ∨ ALOOKUP (FLAT (MAP dest_Deploy_Fn ts)) fn = SOME (x, z)
Proof
  ho_match_mp_tac lookup_function_ind
  \\ rw[lookup_function_def, dest_Deploy_Fn_def]
  \\ gvs[dest_Deploy_Fn_def]
  \\ rename1 `FunctionDecl fv _ _ _ _ _ _ _ _`
  \\ Cases_on `fv` \\ gvs[dest_Deploy_Fn_def]
QED

(* If Internal lookup fails, no Internal entry in the list *)
Theorem lookup_function_Internal_NONE_imp:
  ∀src_id_opt fn vis ts.
  lookup_function src_id_opt fn vis ts = NONE ∧ vis = Internal ⇒
  ALOOKUP (FLAT (MAP dest_Internal_Fn ts)) fn = NONE
Proof
  ho_match_mp_tac lookup_function_ind
  \\ rw[lookup_function_def, dest_Internal_Fn_def]
  \\ gvs[dest_Internal_Fn_def]
  \\ rename1 `FunctionDecl fv _ _ _ _ _ _ _ _`
  \\ Cases_on `fv` \\ gvs[dest_Internal_Fn_def]
QED

(* Key lemma: lookup_callable_function finds exactly what ALOOKUP on module_fns finds *)
(* This works because module_fns orders Internal entries before Deploy entries, *)
(* matching lookup_callable_function which tries Internal first. *)
Theorem lookup_callable_function_eq_ALOOKUP_module_fns:
  ∀in_deploy fn ts src_id v nr w x y z.
  lookup_callable_function in_deploy fn ts = SOME (v,nr,w,x,y,z) ∧ (x, z) ≠ ([], []) ⇒
  ALOOKUP (module_fns src_id ts) (src_id, fn) = SOME (x, z)
Proof
  rpt gen_tac
  \\ simp[lookup_callable_function_def, module_fns_def]
  \\ gvs[CaseEq"option"]
  \\ reverse strip_tac
  (* Case 1: Internal found *)
  >- (
    drule lookup_function_Internal_imp_ALOOKUP \\ rw[]
    \\ simp[ALOOKUP_APPEND]
    \\ qmatch_goalsub_abbrev_tac`option_CASE alo`
    \\ `alo = SOME (x, z)` suffices_by simp[]
    \\ qunabbrev_tac `alo`
    \\ pop_assum $ SUBST1_TAC o SYM
    \\ qmatch_goalsub_abbrev_tac`MAP fi`
    \\ `fi = $, src_id ## I` by simp[Abbr`fi`, FUN_EQ_THM, FORALL_PROD]
    \\ pop_assum SUBST_ALL_TAC
    \\ irule ALOOKUP_MAP_KEY_INJ
    \\ simp[]
  )
  (* Case 2: Internal NONE, Deploy found *)
  \\ drule lookup_function_Deploy_imp_ALOOKUP \\ rw[]
  \\ drule lookup_function_Internal_NONE_imp \\ rw[]
  \\ simp[ALOOKUP_APPEND]
  \\ qmatch_goalsub_abbrev_tac`option_CASE alo`
  \\ qmatch_goalsub_abbrev_tac`MAP fi`
  \\ `fi = $, src_id ## I` by simp[Abbr`fi`, FUN_EQ_THM, FORALL_PROD]
  \\ pop_assum SUBST_ALL_TAC
  \\ `alo = NONE`
  by (
    qpat_x_assum`_ = NONE` $ SUBST1_TAC o SYM
    \\ qunabbrev_tac`alo`
    \\ irule ALOOKUP_MAP_KEY_INJ
    \\ simp[] )
  \\ simp[]
  \\ qpat_x_assum`_ = SOME _` $ SUBST1_TAC o SYM
  \\ irule ALOOKUP_MAP_KEY_INJ
  \\ simp[]
QED

(* Helper: ALOOKUP in module_fns is NONE when src_id doesn't match *)
Theorem ALOOKUP_module_fns_diff_src:
  ∀ts sid1 sid2 fn.
    sid1 ≠ sid2 ⇒ ALOOKUP (module_fns sid1 ts) (sid2, fn) = NONE
Proof
  rw[module_fns_def, ALOOKUP_FAILS, MEM_MAP, MEM_APPEND, PULL_EXISTS, FORALL_PROD]
QED

(* Helper for ALOOKUP in FLAT of MAPs *)
Theorem ALOOKUP_FLAT_MAP_module_fns:
  ∀mods src_id ts fn body.
    ALOOKUP mods src_id = SOME ts ∧
    ALOOKUP (module_fns src_id ts) (src_id, fn) = SOME body ⇒
    ALOOKUP (FLAT (MAP (λ(sid, tl). module_fns sid tl) mods)) (src_id, fn) = SOME body
Proof
  Induct \\ rw[]
  \\ simp[ALOOKUP_APPEND]
  \\ PairCases_on`h`
  \\ gvs[ALOOKUP_module_fns_diff_src, AllCaseEqs()]
QED

(* a few more helper functions used in the main interpreter *)

Definition handle_loop_exception_def:
  handle_loop_exception e =
  if e = ContinueException then return F
  else if e = BreakException then return T
  else raise e
End


Definition switch_BoolV_def:
  switch_BoolV cx res f g = do
    v <- read_result cx res;
    if v = BoolV T then f
    else if v = BoolV F then g
    else raise (Error (TypeError "not BoolV"))
  od
End

(* Check whether an identifier is declared Immutable (not Constant). *)
Definition is_immutable_decl_def:
  is_immutable_decl n [] = F ∧
  is_immutable_decl n (VariableDecl _ Immutable vid _ _ :: ts) =
    (if vid = n then T else is_immutable_decl n ts) ∧
  is_immutable_decl n (_ :: ts) = is_immutable_decl n ts
End


Definition get_range_limits_def:
  get_range_limits (IntV n1) (IntV n2) =
  (if n1 ≤ n2
   then INL (n1, Num (n2 - n1))
   else INR (RuntimeError "no range")) ∧
  get_range_limits _ _ = INR (TypeError "range not IntV")
End


(* ===== External Call Execution via Verifereum ===== *)

(* Build a transaction record for initial_context via the shared EVM boundary
   helpers in vyperEvmBoundary. *)
(* Build execution_state for an external call that forwards gas: as EVM
   CALL does, the callee also gets the stipend when value is sent.
   The callee starts with a fresh access set and with the accounts at the
   call as its original storage, so it pays cold-access and clean-slot
   prices where the EVM may charge warm or dirty ones. A call with limited
   gas can therefore fail here where it completes on chain. *)
Definition make_ext_call_state_def:
  make_ext_call_state caller callee code calldata value_opt gas
                      accounts tStorage txParams =
    let value = (case value_opt of NONE => 0 | SOME v => v) in
    let gas_limit = gas + (if value = 0 then 0 else call_stipend) in
    let is_static = IS_NONE value_opt in
    let tx = make_evm_tx caller callee value calldata gas_limit in
    let ctxt = initial_context callee code is_static empty_return_destination tx in
    (* Transfer value from caller to callee, mirroring EVM CALL behavior.
       The EVM does this in proceed_call before entering the sub-context. *)
    let accounts = vfmExecution$transfer_value caller callee value accounts in
    let accesses = <| addresses := fINSERT caller (fINSERT callee fEMPTY)
                    ; storageKeys := fEMPTY |> in
    let rollback = <| accounts := accounts
                    ; tStorage := tStorage
                    ; accesses := accesses
                    ; toDelete := [] |> in
    <| contexts := [(ctxt, rollback)]
     ; txParams := txParams
     ; rollback := rollback
     ; originalAccounts := accounts
     ; msdomain := Collect empty_domain
     |>
End


(* Extract results from verifereum execution.
   On success: return updated accounts/tStorage.
   On any other halt: a failed call, as EVM CALL pushes 0; callee effects are
   discarded and only REVERT exposes its return bytes.
   Model/domain failures (vfm_abort) and unfinished runs return NONE. *)
Definition extract_call_result_def:
  extract_call_result orig_accounts orig_tStorage
    (result: unit + vfmExecution$exception option, final_state) =
    case final_state.contexts of
    | [(ctxt, _)] =>
        (case result of
         | INR NONE =>  (* success - no exception *)
             SOME (T, ctxt.returnData,
                   final_state.rollback.accounts,
                    final_state.rollback.tStorage, ctxt.logs,
                    final_state.rollback.toDelete)
         | INR (SOME Reverted) =>  (* revert - discard callee effects *)
              SOME (F, ctxt.returnData, orig_accounts, orig_tStorage, [], [])
         | INR (SOME ex) =>  (* exceptional halt - no return data *)
             if vfmExecution$vfm_abort (SOME ex) then NONE
              else SOME (F, [], orig_accounts, orig_tStorage, [], [])
         | _ => NONE)  (* still running *)
    | _ => NONE  (* shouldn't happen for single-context call *)
End


Definition ext_call_value_transfer_ok_def:
  ext_call_value_transfer_ok caller callee value_opt accounts =
    case value_opt of
    | NONE => T
    | SOME amount =>
        let sender = lookup_account caller accounts in
        let recipient = lookup_account callee accounts in
          amount <= sender.balance /\
          recipient.balance + amount < 2 ** 256
End


(* Account bounds and their CV representation live in vyperRuntimeAccounts,
   below the interpreter so oracle helpers can be evaluator parents. *)

Definition ext_call_success_accounts_ok_aux_def:
  ext_call_success_accounts_ok_aux
    (result : unit + vfmExecution$exception option) accounts =
    case result of
    | INR NONE => accounts_runtime_well_typed accounts
    | _ => T
End


Definition ext_call_success_accounts_ok_def:
  ext_call_success_accounts_ok
    (outcome : (unit + vfmExecution$exception option) # vfmContext$execution_state) =
    ext_call_success_accounts_ok_aux (FST outcome) (SND outcome).rollback.accounts
End


(* Run external call via verifereum.

   Parameters:
   - caller: address of the calling contract (becomes msg.sender)
   - callee: address being called
   - calldata: encoded function call (from build_ext_calldata)
   - value_opt: ETH to send (becomes msg.value); NONE for staticcall
   - gas: gas forwarded to the callee (forwarded_gas)
   - accounts: current account states
   - tStorage: current transient storage
   - txParams: transaction parameters (preserves tx.origin, block info)

   Returns SOME (success, returnData, accounts', tStorage', emitted_logs, deletions),
   or NONE on a model/domain failure. Failed calls (a value the caller can't
   pay, REVERT or another exceptional halt) give success = F, the original
   accounts and transient storage, and empty log/deletion lists.
   Calldata of 2 ** 256 bytes or more is a model failure: the EVM's CALL
   takes the input size as a stack word, so no real call carries it. *)
Definition run_ext_call_def:
  run_ext_call caller callee calldata value_opt gas
               accounts tStorage txParams =
    if 2 ** 256 <= LENGTH calldata then NONE else
    if ext_call_value_transfer_ok caller callee value_opt accounts then
      let code = (lookup_account callee accounts).code in
      let s0 = make_ext_call_state caller callee code calldata value_opt gas
                                   accounts tStorage txParams in
      if fIN callee precompile_addresses then
        let outcome = vfmExecution$dispatch_precompiles callee s0 in
          if ext_call_success_accounts_ok outcome then
            extract_call_result accounts tStorage outcome
          else NONE
      else
        case vfmExecution$run_call s0 of
        | SOME outcome =>
            if ext_call_success_accounts_ok outcome then
              extract_call_result accounts tStorage outcome
            else NONE
        | NONE => NONE
    else
      (* The EVM fails the call softly when the caller can't pay; a recipient
         balance overflow is outside the model. *)
      case value_opt of
      | SOME amount =>
          if (lookup_account caller accounts).balance < amount
          then SOME (F, [], accounts, tStorage, [], [])
          else NONE
      | NONE => NONE
End


(* The gas an external call forwards: the value of its gas= operand, capped
   at the model's gas limit, or the call's default without one (all gas for
   extcall/staticcall, none for send, as in Vyper's lower_send).  The type
   checker makes the operand a uint256; any other value forwards the
   default. *)
Definition forwarded_gas_def:
  forwarded_gas default_gas gas_opt =
    case OPTION_BIND gas_opt dest_NumV of
    | SOME g => MIN g default_evm_gas_limit
    | NONE => default_gas
End


(* DELEGATECALL loads code from target_addr but retains the current message's
   address, caller and value. In particular there is no entry value transfer. *)
Definition make_delegate_call_state_def:
  make_delegate_call_state cx target_addr calldata gas accounts tStorage =
    let tx = make_evm_tx cx.txn.sender cx.txn.target cx.txn.value calldata
                         gas in
    let accesses =
      <| addresses := fINSERT cx.txn.target (fINSERT target_addr fEMPTY);
         storageKeys := fEMPTY |> in
    (* Native EIP-7702 resolution is one hop and warms the designated address.
       Only code lookup uses the target; the message still belongs to the proxy. *)
    let (code, accesses) =
      code_from_tx accounts accesses (tx with to := SOME target_addr) in
    let ctxt = initial_context cx.txn.target code cx.txn.is_static
                 empty_return_destination tx in
    let rollback =
      <| accounts := accounts; tStorage := tStorage; accesses := accesses;
         toDelete := [] |> in
    <| contexts := [(ctxt, rollback)];
       txParams := vyper_to_tx_params cx.txn; rollback := rollback;
       originalAccounts := accounts; msdomain := Collect empty_domain |>
End


(* As in run_ext_call, calldata of 2 ** 256 bytes or more is a model
   failure. *)
Definition run_delegate_call_def:
  run_delegate_call cx target_addr calldata gas accounts tStorage =
    if 2 ** 256 <= LENGTH calldata then NONE else
    let s0 = make_delegate_call_state cx target_addr calldata gas accounts tStorage in
    let outcome =
      if fIN target_addr precompile_addresses then
        SOME (vfmExecution$dispatch_precompiles target_addr s0)
      else vfmExecution$run_call s0 in
    case outcome of
    | NONE => NONE
    | SOME result =>
        if ext_call_success_accounts_ok result then
          extract_call_result accounts tStorage result
        else NONE
End


Definition run_raw_call_def:
  run_raw_call cx flags target_addr calldata amount gas accounts tStorage =
    if flags.rcf_is_delegate then
      run_delegate_call cx target_addr calldata gas accounts tStorage
    else run_ext_call cx.txn.target target_addr calldata
      (if flags.rcf_is_static \/ cx.txn.is_static then NONE else SOME amount)
      gas accounts tStorage (vyper_to_tx_params cx.txn)
End


(* Every frame the interpreter starts for an external call has calldata
   shorter than 2 ** 256 bytes, the bound call_tx_well_typed asks of a
   transaction: run_ext_call and run_delegate_call build their frame
   (make_ext_call_state, make_delegate_call_state) only past the guard on
   LENGTH calldata, and that frame's message data is the calldata. The
   *_calldata_bound theorems give the bound from a completed call. *)
Theorem make_ext_call_state_calldata:
  ?ctxt rb.
    (make_ext_call_state caller callee code calldata value_opt gas accounts
       tStorage txParams).contexts = [(ctxt,rb)] /\
    buffer_to_list ctxt.msgParams.data = calldata
Proof
  simp[make_ext_call_state_def, initial_context_def, initial_msg_params_def,
       make_evm_tx_def]
QED

Theorem make_delegate_call_state_calldata:
  ?ctxt rb.
    (make_delegate_call_state cx target_addr calldata gas accounts
       tStorage).contexts = [(ctxt,rb)] /\
    buffer_to_list ctxt.msgParams.data = calldata
Proof
  simp[make_delegate_call_state_def] >> pairarg_tac >>
  simp[initial_context_def, initial_msg_params_def, make_evm_tx_def]
QED

Theorem run_ext_call_calldata_bound:
  run_ext_call caller callee calldata value_opt gas accounts tStorage
    txParams = SOME result ==>
  LENGTH calldata < 2 ** 256
Proof
  simp[run_ext_call_def] >> IF_CASES_TAC >> simp[]
QED

Theorem run_delegate_call_calldata_bound:
  run_delegate_call cx target_addr calldata gas accounts tStorage =
    SOME result ==>
  LENGTH calldata < 2 ** 256
Proof
  simp[run_delegate_call_def] >> IF_CASES_TAC >> simp[]
QED

Theorem run_raw_call_calldata_bound:
  run_raw_call cx flags target_addr calldata amount gas accounts tStorage =
    SOME result ==>
  LENGTH calldata < 2 ** 256
Proof
  Cases_on `flags.rcf_is_delegate` >> simp[run_raw_call_def] >> strip_tac
  >- (drule run_delegate_call_calldata_bound >> simp[])
  >- (drule run_ext_call_calldata_bound >> simp[])
QED

(* Vyper's EXTCODESIZE check (vyper/codegen/external_call.py): before the
   call only when no return data is expected; calls with a return type rely
   on the returndatasize check instead.  skip_contract_check disables it. *)
Definition ext_call_has_code_def:
  ext_call_has_code target accounts ⇔
    ¬NULL (lookup_account target accounts).code
End


Definition ext_call_precheck_ok_def:
  ext_call_precheck_ok skip_check ret_type target accounts ⇔
    case ret_type of
      NoneT => skip_check ∨ ext_call_has_code target accounts
    | _ => T
End


(* A static frame may call only without value, and every call it makes is
   static: NONE stands for a static call (call_outcome_request,
   make_ext_call_state). *)
Definition frame_call_value_def:
  frame_call_value cx value_opt =
    if cx.txn.is_static then do
      check (value_opt = NONE \/ value_opt = SOME 0)
        "write in static context";
      return NONE
    od else return value_opt
End


Theorem frame_call_value_state:
  frame_call_value cx value_opt st = (res, st') ==> st' = st
Proof
  rw[frame_call_value_def, ignore_bind_def, bind_def, check_def, assert_def,
     return_def] >> gvs[AllCaseEqs()]
QED

(* Shared execution after raw_call operands have been evaluated and decoded.
   Both input forms retain the same static/revert/output and state effects.
   Every raw call, delegate or not, takes its outcome from the external-call
   oracle when st.outcomes is SOME, as extcall does (eval_ext_call_effects),
   its request recording the gas= operand gas_opt; without the oracle it runs
   the callee with the gas forwarded_gas gives. *)
Definition eval_raw_call_def:
  eval_raw_call cx flags target_addr calldata amount gas_opt = do
    type_check
      (¬(flags.rcf_is_delegate ∧ flags.rcf_is_static) ∧
       ((flags.rcf_is_delegate ∨ flags.rcf_is_static) ⇒ amount = 0))
      "raw_call flags/value";
    value_opt <- frame_call_value cx
      (if flags.rcf_is_static then NONE else SOME amount);
    outcomes <- (λst. return st.outcomes st);
    (success, returnData) <-
      if IS_SOME outcomes then do
        (rq, outcome) <-
          if flags.rcf_is_delegate then
            vyperCallOutcome$take_delegate_outcome (OPTION_BIND gas_opt dest_NumV)
              target_addr calldata value_opt
          else vyperCallOutcome$take_call_outcome (OPTION_BIND gas_opt dest_NumV)
                 target_addr calldata value_opt;
        vyperCallOutcome$adopt_call_outcome rq outcome;
        return (call_outcome_success outcome, call_outcome_return_data outcome)
      od else do
        accounts <- get_accounts;
        tStorage <- get_transient_storage;
        result <- lift_option
          (run_raw_call cx flags target_addr calldata amount
             (forwarded_gas default_evm_gas_limit gas_opt) accounts tStorage)
          "raw_call run failed";
        success <<- FST result; result1 <<- SND result;
        returnData <<- FST result1; result2 <<- SND result1;
        accounts' <<- FST result2; result3 <<- SND result2;
        tStorage' <<- FST result3; result4 <<- SND result3;
        emitted_logs <<- FST result4; deletions <<- SND result4;
        update_accounts (K accounts');
        update_transient (K tStorage');
        (if success /\ ~flags.rcf_is_static then record_storage_backend
         else return ());
        append_logs emitted_logs;
        update_pending_deletions (APPEND deletions);
        return (success, returnData)
      od;
    if flags.rcf_revert_on_failure then do
      (* Vyper re-raises the callee's whole returndata (lower_raw_call) *)
      if success then return () else raise $ Error $ RevertData returnData;
      if flags.rcf_max_outsize = 0 then return $ Value NoneV
      else return $ Value $ BytesV (TAKE flags.rcf_max_outsize returnData)
    od else
      if flags.rcf_max_outsize = 0 then return $ Value $ BoolV success
      else return $ Value $ ArrayV $ TupleV [BoolV success;
             BytesV (TAKE flags.rcf_max_outsize returnData)]
  od
End


val raw_call_frame_rewrites =
  [eval_raw_call_def, bind_def, ignore_bind_def, type_check_def,
   assert_def, return_def, raise_def, get_accounts_def,
   get_transient_storage_def, lift_option_def, update_accounts_def,
   update_transient_def, append_logs_def, update_pending_deletions_def,
   record_storage_backend_def, record_storage_event_def,
   UNCURRY, COND_RATOR,
   option_CASE_rator, prod_CASE_rator, sum_CASE_rator, AllCaseEqs()];

Theorem eval_raw_call_preserves_non_accounts:
  eval_raw_call cx flags target_addr calldata amount gas st = (res, st') ==>
  st'.scopes = st.scopes /\ st'.immutables = st.immutables
Proof
  Cases_on `flags.rcf_is_delegate` >-
   (Cases_on `flags.rcf_revert_on_failure` >-
     (simp raw_call_frame_rewrites >> rpt strip_tac >> gvs[] >>
      imp_res_tac frame_call_value_state >>
      imp_res_tac take_delegate_outcome_frame >>
      imp_res_tac adopt_call_outcome_frame >>
      gvs[evaluation_state_component_equality]) >>
    simp raw_call_frame_rewrites >> rpt strip_tac >> gvs[] >>
    imp_res_tac frame_call_value_state >>
    imp_res_tac take_delegate_outcome_frame >>
    imp_res_tac adopt_call_outcome_frame >>
    gvs[evaluation_state_component_equality]) >>
  Cases_on `flags.rcf_revert_on_failure` >-
   (simp raw_call_frame_rewrites >> rpt strip_tac >> gvs[] >>
    imp_res_tac frame_call_value_state >>
    imp_res_tac take_call_outcome_frame >>
    imp_res_tac adopt_call_outcome_frame >>
    gvs[evaluation_state_component_equality]) >>
  simp raw_call_frame_rewrites >> rpt strip_tac >> gvs[] >>
  imp_res_tac frame_call_value_state >>
  imp_res_tac take_call_outcome_frame >>
  imp_res_tac adopt_call_outcome_frame >>
  gvs[evaluation_state_component_equality]
QED

(* ===== extcall / staticcall / send after operand evaluation ===== *)

(* The value of the keyword argument of kind kw; opts lists the kinds of
   the keyword values kw_vals, both in source order. *)
Definition ext_call_kwarg_def:
  ext_call_kwarg kw (k::ks) (v::vs) =
    (if k = kw then SOME v else ext_call_kwarg kw ks vs) ∧
  ext_call_kwarg kw _ _ = NONE
End


(* A raw_call's value= (default 0) from the keyword operands, whose kinds kws
   lists in source order. *)
Definition raw_call_value_def:
  raw_call_value kws kw_vals =
    case ext_call_kwarg EKValue kws kw_vals of
    | NONE => SOME 0
    | SOME v => dest_NumV v
End


(* Each keyword argument at most once; staticcall sends no value. *)
Definition ext_call_opts_ok_def:
  ext_call_opts_ok is_static opts ⇔
    ALL_DISTINCT opts ∧ (is_static ⇒ ¬MEM EKValue opts)
End


(* extcall/staticcall once all operands are values.  vs is the operand list
   of ExtCall, evaluated in Vyper's order (expr.py _lower_external_call and
   _parse_external_call_kwargs): the target, the positional arguments, then
   the keyword arguments in source order, so default_return_value is
   evaluated before the call whether or not it is used.
   Vyper checks EXTCODESIZE before the call when no return data is expected
   (ext_call_precheck_ok), reverts with the callee's return data when the
   call fails, and checks EXTCODESIZE again on the default_return_value path,
   unless skip_contract_check.  The outcome comes from the external-call
   oracle when st.outcomes is SOME, otherwise from running the callee. *)
(* Call effects after calldata and keyword evaluation; the account snapshot
   is the one used by the caller's preceding code-presence check. *)
Definition eval_ext_call_effects_def:
  eval_ext_call_effects cx target_addr calldata value_opt gas_opt accounts = do
    outcomes <- (λst. return st.outcomes st);
    case outcomes of
      | SOME _ => do
          (rq, outcome) <- vyperCallOutcome$take_call_outcome
                             (OPTION_BIND gas_opt dest_NumV) target_addr calldata value_opt;
          (if call_outcome_success outcome then return ()
           else raise $ Error $ RevertData $ call_outcome_return_data outcome);
          vyperCallOutcome$adopt_call_outcome rq outcome;
          return (call_outcome_return_data outcome)
        od
      | NONE => do
          tStorage <- get_transient_storage;
          result <- lift_option
            (run_ext_call cx.txn.target target_addr calldata value_opt
                          (forwarded_gas default_evm_gas_limit gas_opt)
                          accounts tStorage (vyper_to_tx_params cx.txn))
            "ExtCall run failed";
          success <<- FST result; result1 <<- SND result;
          returnData <<- FST result1; result2 <<- SND result1;
          accounts' <<- FST result2; result3 <<- SND result2;
          tStorage' <<- FST result3; result4 <<- SND result3;
          emitted_logs <<- FST result4; deletions <<- SND result4;
          (if success then return () else raise $ Error $ RevertData returnData);
          update_accounts (K accounts');
          update_transient (K tStorage');
          (if IS_SOME value_opt then record_storage_backend else return ());
          append_logs emitted_logs;
          update_pending_deletions (APPEND deletions);
          return returnData
        od
  od
End


Definition eval_ext_call_def:
  eval_ext_call cx is_static skip_check (func_name, arg_types, ret_type) opts [] =
    raise (Error (TypeError "ExtCall operands")) ∧
  eval_ext_call cx is_static skip_check (func_name, arg_types, ret_type) opts
                (target_v :: rest) = do
    type_check (LENGTH rest = LENGTH arg_types + LENGTH opts ∧
                ext_call_opts_ok is_static opts) "ExtCall operands";
    target_addr <- lift_option_type (dest_AddressV target_v) "ExtCall target not address";
    arg_vals <<- TAKE (LENGTH arg_types) rest;
    kw_vals <<- DROP (LENGTH arg_types) rest;
    value_opt <- (if is_static then return NONE else
      case ext_call_kwarg EKValue opts kw_vals of
      | NONE => return (SOME 0)
      | SOME v => do
          n <- lift_option_type (dest_NumV v) "ExtCall value not int";
          return (SOME n)
        od);
    gas_opt <<- ext_call_kwarg EKGas opts kw_vals;
    default_opt <<- ext_call_kwarg EKDefault opts kw_vals;
    tenv <<- get_tenv cx;
    calldata <- lift_option_type (build_ext_calldata tenv func_name arg_types arg_vals)
                                 "ExtCall build_calldata";
    accounts <- get_accounts;
    check (ext_call_precheck_ok skip_check ret_type target_addr accounts)
          "ExtCall target has no code";
    value_opt <- frame_call_value cx value_opt;
    returnData <- eval_ext_call_effects cx target_addr calldata value_opt
      gas_opt accounts;
    case (if returnData = [] then default_opt else NONE) of
    | SOME default_v => do
        accounts' <- get_accounts;
        check (skip_check ∨ ext_call_has_code target_addr accounts')
              "ExtCall target has no code";
        return $ Value default_v
      od
    | NONE => do
        ret_val <- lift_sum_runtime (evaluate_abi_decode_return tenv ret_type returnData);
        return $ Value ret_val
      od
  od
End


(* send(to, value[, gas=...]); vs = [to; value] ++ (if has_gas then [gas] else []),
   evaluated in Vyper's order (lower_send).  Without the outcome oracle the
   recipient's code runs, with the given gas (none without gas=) plus the
   stipend when value is sent; send fails when that call fails. *)
Definition eval_send_def:
  eval_send cx has_gas (to_v :: amount_v :: gas_vs) = do
    type_check (LENGTH gas_vs = if has_gas then 1 else 0) "Send args";
    toAddr <- lift_option_type (dest_AddressV to_v) "Send not AddressV";
    amount <- lift_option_type (dest_NumV amount_v) "Send not NumV";
    (* the gas operand is send's only keyword argument *)
    gas_opt <<- ext_call_kwarg EKGas [EKGas] gas_vs;
    value_opt <- frame_call_value cx (SOME amount);
    outcomes <- (λst. return st.outcomes st);
    case outcomes of
    | SOME _ => do
      (rq, outcome) <- vyperCallOutcome$take_call_outcome
        (SOME (case OPTION_BIND gas_opt dest_NumV of NONE => 0 | SOME g => g))
        toAddr [] value_opt;
      check (call_outcome_success outcome) "send failed";
      vyperCallOutcome$adopt_call_outcome rq outcome;
      return $ Value $ NoneV
    od
    | NONE => do
      accounts <- get_accounts;
      tStorage <- get_transient_storage;
      result <- lift_option
        (run_ext_call cx.txn.target toAddr [] value_opt
                      (forwarded_gas 0 gas_opt)
                      accounts tStorage (vyper_to_tx_params cx.txn))
        "send run failed";
      success <<- FST result; result1 <<- SND result;
      result2 <<- SND result1;
      accounts' <<- FST result2; result3 <<- SND result2;
      tStorage' <<- FST result3; result4 <<- SND result3;
      emitted_logs <<- FST result4; deletions <<- SND result4;
      check success "send failed";
      update_accounts (K accounts');
      update_transient (K tStorage');
      record_storage_backend;
      append_logs emitted_logs;
      update_pending_deletions (APPEND deletions);
      return $ Value $ NoneV
    od
  od ∧
  eval_send cx has_gas _ = raise (Error (TypeError "Send args"))
End


(* ===== Reentrancy Lock Helpers ===== *)
(* Vyper's @nonreentrant uses transient storage (EIP-1153 on Cancun+).
   Lock values: 0 = unlocked (final), 1 = locked (temp).
   On entry: assert TLOAD(slot) ≠ 1, then TSTORE(slot, 1).
   On exit: TSTORE(slot, 0).
   For view functions: only check, don't acquire/release. *)

(* Check and acquire the reentrancy lock.
   Uses monadic transient storage accessors for cv_auto_trans compatibility. *)
Definition acquire_nonreentrant_lock_def:
  acquire_nonreentrant_lock (addr : address) (slot : num) (is_view : bool) = do
    record_storage_event (StorageLock slot);
    tStore <- get_transient_storage;
    current <<- vfmState$lookup_storage (n2w slot)
                  (vfmExecution$lookup_transient_storage addr tStore);
    if current = 1w then raise (Error (RuntimeError "nonreentrant lock"))
    else if is_view then return ()
    else update_transient
      (vfmExecution$update_transient_storage addr
         (vfmState$update_storage (n2w slot) 1w
            (vfmExecution$lookup_transient_storage addr tStore)))
  od
End


(* Release the reentrancy lock *)
Definition release_nonreentrant_lock_def:
  release_nonreentrant_lock (addr : address) (slot : num) = do
    record_storage_event (StorageLock slot);
    tStore <- get_transient_storage;
    update_transient
      (vfmExecution$update_transient_storage addr
         (vfmState$update_storage (n2w slot) 0w
            (vfmExecution$lookup_transient_storage addr tStore)))
  od
End


(* msg.gas: the next reading of the frame's gas observations, in execution
   order.  Readings are never rolled back; running out is a runtime error. *)
Definition next_gas_reading_def:
  next_gas_reading st =
    case st.gas_obs of
    | [] => raise (Error (RuntimeError "msg.gas: no gas reading")) st
    | w::ws => return (IntV (&w2n (w:bytes32))) (st with gas_obs := ws)
End


(* sha256, ecrecover, ecadd and ecmul compile to an asserted STATICCALL of
   a computed precompile (2, 1, 6, 7), which the EVM can fail for lack of
   gas. With the oracle, that call takes the next outcome as a request,
   recorded like any other call; its success is the outcome's, as in
   take_outcome, and the value is still computed. *)
Definition precompile_builtin_def[simp]:
  precompile_builtin Sha256 = T ∧
  precompile_builtin ECRecover = T ∧
  precompile_builtin ECAdd = T ∧
  precompile_builtin ECMul = T ∧
  precompile_builtin _ = F
End


Definition precompile_address_def:
  precompile_address Sha256 = (2w:address) ∧
  precompile_address ECRecover = 1w ∧
  precompile_address ECAdd = 6w ∧
  precompile_address ECMul = 7w ∧
  precompile_address _ = 0w
End

(* The precompile's input, as the lowering lays it out from the builtin's
   arguments: sha256 hashes the bytes themselves; the others take 32-byte
   big-endian words. *)
Definition precompile_input_def:
  precompile_input Sha256 [BytesV bs] = bs ∧
  precompile_input Sha256 [StringV s] = string_to_bytes s ∧
  precompile_input ECRecover [h; v; r; s] =
    FLAT (MAP (λa. case ecrecover_arg_to_num a of
                     SOME n => word_to_bytes (n2w n : bytes32) T
                   | NONE => []) [h; v; r; s]) ∧
  precompile_input ECAdd [p1; p2] =
    (case (extract_ec_point p1, extract_ec_point p2) of
       (SOME (x1, y1), SOME (x2, y2)) =>
         FLAT (MAP (λn. word_to_bytes (n2w n : bytes32) T)
                 [Num x1; Num y1; Num x2; Num y2])
     | _ => []) ∧
  precompile_input ECMul [p; IntV k] =
    (case extract_ec_point p of
       SOME (x, y) =>
         FLAT (MAP (λn. word_to_bytes (n2w n : bytes32) T)
                 [Num x; Num y; Num k])
     | NONE => []) ∧
  precompile_input _ _ = []
End

Definition precompile_call_success_def:
  precompile_call_success bt vs st =
    if ¬precompile_builtin bt then return () st else
    case st.outcomes of
    | NONE => return () st
    | SOME [] => check F "precompile failed" st
    | SOME _ =>
        (do
           (rq, outcome) <- vyperCallOutcome$take_call_outcome NONE
                              (precompile_address bt) (precompile_input bt vs) NONE;
           check (call_outcome_success outcome) "precompile failed"
         od) st
End


Theorem precompile_call_success_not_builtin[simp]:
  ~precompile_builtin bt ==> precompile_call_success bt vs = return ()
Proof
  simp[FUN_EQ_THM, precompile_call_success_def]
QED

(* The x.code source of slice(x.code, start, len): its type and address x.
   Such a slice evaluates start and len before x (see evaluate_def). *)
Definition code_slice_source_def[simp]:
  code_slice_source (Slice n) [Builtin ct (Acc Code) [addr]; start; len] =
    SOME (ct, addr) ∧
  code_slice_source _ _ = NONE
End


Theorem code_slice_source_SOME:
  code_slice_source bt es = SOME (ct, addr) ⇔
  ∃n start len. bt = Slice n ∧ es = [Builtin ct (Acc Code) [addr]; start; len]
Proof
  qid_spec_tac ‘es’ >> qid_spec_tac ‘bt’ >>
  ho_match_mp_tac code_slice_source_ind >> simp[]
QED

Theorem code_slice_source_NONE[simp]:
  LENGTH es ≠ 3 ⇒ code_slice_source bt es = NONE
Proof
  qid_spec_tac ‘es’ >> qid_spec_tac ‘bt’ >>
  ho_match_mp_tac code_slice_source_ind >> simp[]
QED

Definition is_view_mut_def[simp]:
  is_view_mut mut ⇔ mut = View ∨ mut = Pure
End


(* Take the reentrancy lock of a nonreentrant function, and release it again;
   a view function only checks the lock and so leaves it untouched. *)
Definition lock_if_nr_def:
  lock_if_nr cx nr is_view =
    if nr then
      case cx.nonreentrant_slot of
      | NONE => raise (Error (TypeError "nonreentrant slot missing"))
      | SOME slot => do
          (* A static frame checks the lock and then fails before taking
             it, as the compiled TLOAD, ASSERT, TSTORE does. *)
          acquire_nonreentrant_lock cx.txn.target slot
            (is_view \/ cx.txn.is_static);
          if is_view then return () else check_not_static cx
        od
    else return ()
End


Definition unlock_if_nr_def:
  unlock_if_nr cx nr is_view =
    if nr ∧ ¬is_view then
      case cx.nonreentrant_slot of
      | NONE => return ()
      | SOME slot => release_nonreentrant_lock cx.txn.target slot
    else return ()
End


(* Unfolded by simp, so proofs about evaluate_def see the lock code inline. *)
val () = export_rewrites ["lock_if_nr_def", "unlock_if_nr_def"];

(* A storage or transient array is iterated in place, as the compiler does:
   its length is read at loop entry, and each element is a location read at
   the start of its own iteration. Other iterables are copied.  A DynArray
   whose loop body can reach a state-changing call has its length re-read
   before each iteration too (for_index_in_bounds). *)
(* The storage or transient DynArray a For iterates in place, whose length
   the loop may re-read. *)
Definition storage_dynarray_source_def:
  storage_dynarray_source res =
    case res of
    | PlaceR (StoragePlace _ _ (ArrayTV _ (Dynamic _))) => SOME res
    | _ => NONE
End

(* Whether a For re-reads its storage or transient DynArray's length before
   each iteration: its body can reach a state-changing call, which may
   re-enter and shrink the array.
   Mirrors Python: codegen_venom/stmt.py _lower_iter_loop (GH 3185,
   vyperlang/vyper#5346) *)
Definition for_rereads_length_def:
  for_rereads_length cx body =
    stmts_contain_writeable_call
      (case ALOOKUP cx.sources cx.txn.target of NONE => [] | SOME mods => mods)
      body
End

(* Whether the next iteration may run: with SOME (arr, len), arr's current
   length exceeds the index len - SUC rest of the next element (rest elements
   follow it).  The end of the list is the entry length.
   Mirrors Python: _lower_iter_loop's cond block,
   or(eq(i, len), iszero(lt(i, cur_len))) *)
Definition for_index_in_bounds_def:
  for_index_in_bounds cx NONE rest = return T ∧
  for_index_in_bounds cx (SOME (arr, len)) rest = do
    cur <- result_array_length cx arr;
    return (len - SUC rest < cur)
  od
End

Definition array_iterator_results_def:
  array_iterator_results cx arr_typ res =
    case res of
    | PlaceR (StoragePlace tr slot (ArrayTV etv bd)) => do
        len <- result_array_length cx res;
        check (compatible_bound bd len) "For storage array length";
        first <<- (case bd of Fixed _ => slot | Dynamic _ => slot + 1w);
        return (GENLIST (λi. PlaceR (StoragePlace tr
                  (first + n2w (i * type_slot_size etv)) etv)) len)
      od
    | _ => do
        v <- read_result cx res;
        arr_tv <- lift_option_type (evaluate_type (get_tenv cx) arr_typ)
                    "For array type";
        vs <- lift_option_type (extract_elements arr_tv v) "For not ArrayV";
        return (MAP Value vs)
      od
End


Theorem array_iterator_results_storage:
  array_iterator_results cx ty (PlaceR (StoragePlace tr slot (ArrayTV etv bd))) =
  do
    len <- result_array_length cx (PlaceR (StoragePlace tr slot (ArrayTV etv bd)));
    check (compatible_bound bd len) "For storage array length";
    first <<- (case bd of Fixed _ => slot | Dynamic _ => slot + 1w);
    return (GENLIST (λi. PlaceR (StoragePlace tr
              (first + n2w (i * type_slot_size etv)) etv)) len)
  od
Proof
  simp[array_iterator_results_def]
QED

Theorem array_iterator_results_copy:
  (!tr slot etv bd. res <> PlaceR (StoragePlace tr slot (ArrayTV etv bd))) ==>
  array_iterator_results cx ty res =
  do
    v <- read_result cx res;
    arr_tv <- lift_option_type (evaluate_type (get_tenv cx) ty) "For array type";
    vs <- lift_option_type (extract_elements arr_tv v) "For not ArrayV";
    return (MAP Value vs)
  od
Proof
  Cases_on `res` >>
  TRY (rename1 `PlaceR p` >> Cases_on `p` >>
       TRY (rename1 `StoragePlace tr slot tv` >> Cases_on `tv`)) >>
  simp[array_iterator_results_def]
QED

(* Building the iteration list reads but never writes. *)
Theorem array_iterator_results_state:
  array_iterator_results cx ty res st = (r,st') ==> st' = st
Proof
  Cases_on `res` >>
  TRY (rename1 `PlaceR p` >> Cases_on `p` >>
       TRY (rename1 `StoragePlace tr slot tv` >> Cases_on `tv` >>
            TRY (rename1 `ArrayTV etv bd` >> Cases_on `bd` >> Cases_on `tr`))) >>
  simp[array_iterator_results_def, bind_def, ignore_bind_def,
       result_array_length_def, get_storage_backend_def,
       get_transient_storage_def, get_accounts_def, check_def, assert_def,
       return_def, raise_def, lift_option_type_def, option_CASE_rator,
       LET_THM, AllCaseEqs()] >>
  rw[] >> imp_res_tac read_result_state >> gvs[]
QED

(* top-level definition of the Vyper interpreter *)

Definition evaluate_def:
  eval_stmt cx Pass = return () ∧
  eval_stmt cx Continue = raise ContinueException ∧
  eval_stmt cx Break = raise BreakException ∧
  eval_stmt cx (Return NONE) = raise $ ReturnException NoneV ∧
  eval_stmt cx (Return (SOME e)) = do
    tv <- eval_expr cx e;
    v <- read_result cx tv;
    raise $ ReturnException v
  od ∧
  eval_stmt cx (Raise RaiseBare) =
    raise $ AssertException "" ∧
  eval_stmt cx (Raise RaiseUnreachable) =
    raise $ AssertException "UNREACHABLE" ∧
  eval_stmt cx (Raise (RaiseReason e)) = do
    tv <- eval_expr cx e;
    v <- read_result cx tv;
    s <- lift_option_type (dest_StringV v) "not StringV";
    raise $ AssertException s
  od ∧
  eval_stmt cx (Raise (RaiseCustomError err)) =
    (case err of CustomError id positional kwargs =>
       case get_module_code cx (FST id) of
       | NONE => raise $ Error (RuntimeError "custom error declaration")
       | SOME tops =>
           case lookup_custom_error_args_in (SND id) tops of
           | NONE => raise $ Error (RuntimeError "custom error declaration")
           | SOME params =>
               case order_custom_error_args params err of
               | NONE => raise $ Error (RuntimeError "custom error arguments")
               | SOME es => do
                   vs <- eval_exprs cx es;
                   data <- lift_option
                     (build_custom_error_data (get_tenv cx) (SND id)
                       (MAP SND params) vs)
                     "custom error encoding";
                   raise $ Error (RevertData data)
                 od) ∧
  eval_stmt cx (Assert e AssertBare) = do
    tv <- eval_expr cx e;
    switch_BoolV cx tv
      (return ())
      (raise $ AssertException "")
  od ∧
  eval_stmt cx (Assert e AssertUnreachable) = do
    tv <- eval_expr cx e;
    switch_BoolV cx tv
      (return ())
      (raise $ AssertException "UNREACHABLE")
  od ∧
  eval_stmt cx (Assert e (AssertReason se)) = do
    tv <- eval_expr cx e;
    switch_BoolV cx tv
      (return ())
      (do
         stv <- eval_expr cx se;
         sv <- read_result cx stv;
         s <- lift_option_type (dest_StringV sv) "not StringV";
         raise $ AssertException s
       od)
  od ∧
  eval_stmt cx (Assert e (AssertCustomError err)) = do
    tv <- eval_expr cx e;
    switch_BoolV cx tv
      (return ())
      (case err of CustomError id positional kwargs =>
         case get_module_code cx (FST id) of
         | NONE => raise $ Error (RuntimeError "custom error declaration")
         | SOME tops =>
             case lookup_custom_error_args_in (SND id) tops of
             | NONE => raise $ Error (RuntimeError "custom error declaration")
             | SOME params =>
                 case order_custom_error_args params err of
                 | NONE => raise $ Error (RuntimeError "custom error arguments")
                 | SOME es => do
                     vs <- eval_exprs cx es;
                     data <- lift_option
                       (build_custom_error_data (get_tenv cx) (SND id)
                         (MAP SND params) vs)
                       "custom error encoding";
                     raise $ Error (RevertData data)
                   od)
  od ∧
  eval_stmt cx (Log id es) = do
    (* Checked programs guarantee that the declaration exists and that its
       evaluated arguments can be encoded using the declared types. *)
    vs <- eval_exprs cx es;
    event <- lift_option
      (encode_source_event (get_tenv cx) cx.sources cx.txn.target id vs)
      "Log encode event";
    check_not_static cx;
    push_log event
  od ∧
  eval_stmt cx (AnnAssign id typ e) = do
    tenv <<- get_tenv cx;
    tyv <- lift_option_type (evaluate_type tenv typ) "AnnAssign evaluate_type";
    tv <- eval_expr cx e;
    v <- read_result cx tv;
    new_variable id tyv v
  od ∧
  eval_stmt cx (Append t e) = do
    (pv, ancestors) <- eval_target_reference cx t;
    p <- get_place pv;
    tv <- eval_expr cx e;
    v <- read_result cx tv;
    (if target_argument_rechecks cx t e then
       recheck_target_indices cx ancestors else return ());
    append_place cx p v
  od ∧
  eval_stmt cx (Extend t e) = do
    (pv, ancestors) <- eval_target_reference cx t;
    p <- get_place pv;
    tv <- eval_expr cx e;
    v <- read_result cx tv;
    (if target_argument_rechecks cx t e then
       recheck_target_indices cx ancestors else return ());
    extend_array_place cx p v
  od ∧
  eval_stmt cx (Assign (BaseTarget t) e) = do
    pv <- eval_expr cx e;
    v <- read_result cx pv;
    p <- eval_target_place cx t;
    write_place cx p v
  od ∧
  eval_stmt cx (Assign (TupleTarget gs) e) = do
    tv <- eval_expr cx e;
    v <- read_result cx tv;
    assign_tuple_targets cx (TupleTarget gs) v
  od ∧
  eval_stmt cx (AugAssign ty t bop e) = do
    p <- eval_target_place cx t;
    cur <- read_place cx p;
    ptv <- place_type_value cx p;
    tv <- eval_expr cx e;
    v <- read_result cx tv;
    u <<- (case type_to_int_bound ty of SOME u => u | NONE => Unsigned 0);
    res <- lift_sum (evaluate_binop u ptv bop cur v);
    write_place cx p res
  od ∧
  eval_stmt cx (If e ss1 ss2) = do
    tv <- eval_expr cx e;
    push_scope;
    finally (
      switch_BoolV cx tv
        (eval_stmts cx ss1)
        (eval_stmts cx ss2)
    ) pop_scope
  od ∧
  eval_stmt cx (For id typ it n body) = do
    tenv <<- get_tenv cx;
    tyv <- lift_option_type (evaluate_type tenv typ) "For evaluate_type";
    (arr, vs) <- eval_iterator cx it;
    check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long";
    eval_for cx tyv id body
      (if for_rereads_length cx body then OPTION_MAP (λa. (a, LENGTH vs)) arr
       else NONE) vs
  od ∧
  eval_stmt cx (Expr e) = do
    tv <- eval_expr cx e;
    type_check (¬is_HashMapRef tv) "Expr HashMapRef"
  od ∧
  eval_stmts cx [] = return () ∧
  eval_stmts cx (s::ss) = do
    eval_stmt cx s; eval_stmts cx ss
  od ∧
  eval_iterator cx (Array e) = do
    tv <- eval_expr cx e;
    vs <- array_iterator_results cx (expr_type e) tv;
    return (storage_dynarray_source tv, vs)
  od ∧
  eval_iterator cx (Range e1 e2) = do
    tv1 <- eval_expr cx e1;
    v1 <- read_result cx tv1;
    tv2 <- eval_expr cx e2;
    v2 <- read_result cx tv2;
    rl <- lift_sum $ get_range_limits v1 v2;
    n1 <<- FST rl; n2 <<- SND rl;
    return (NONE, GENLIST (λn. Value (IntV (n1 + &n))) n2)
  od ∧
  eval_for cx tyv nm body cur [] = return () ∧
  eval_for cx tyv nm body cur (r::rs) = do
    more <- for_index_in_bounds cx cur (LENGTH rs);
    if ¬more then return () else do
      v <- read_result cx r;
      push_scope_with_var nm tyv v;
      broke <- finally
        (try (do eval_stmts cx body; return F od) handle_loop_exception)
        pop_scope ;
      if broke then return () else eval_for cx tyv nm body cur rs
    od
  od ∧
  eval_expr cx (Name _ id) = do
    sc <- get_scopes;
    type_check (IS_SOME (lookup_scopes id sc)) "Name not in scope";
    return (PlaceR (MemoryPlace id []))
  od ∧
  eval_expr cx (TopLevelName _ (src_id_opt, id)) =
    lookup_global cx src_id_opt id ∧
  eval_expr cx (FlagMember _ nsid mid) = lookup_flag_mem cx nsid mid ∧
  eval_expr cx (IfExp ty e1 e2 e3) = do
    tv <- eval_expr cx e1;
    switch_BoolV cx tv
      (do res <- eval_expr cx e2;
          if expr_type e2 = ty then conditional_result cx res
          else do v <- read_result cx res; return (Value v) od
       od)
      (do res <- eval_expr cx e3;
          if expr_type e3 = ty then conditional_result cx res
          else do v <- read_result cx res; return (Value v) od
       od)
  od ∧
  eval_expr cx (Literal _ l) = return $ Value $ evaluate_literal l ∧
  eval_expr cx (StructLit _ (src_id_opt, id) kes) = do
    (* TODO(semantic-limitation): struct literals currently trust
       frontend/type-system checks; validate fields against the src_id_opt
       struct definition when full type checking is formalized. *)
    ks <<- MAP FST kes;
    vs <- eval_exprs cx (MAP SND kes);
    return $ Value $ StructV $ ZIP (ks, vs)
  od ∧
  eval_expr cx (Subscript _ e1 e2) = do
    res <- eval_expr cx e1;
    res <- (if subscript_reads_base cx e1 e2 then do
              v <- read_result cx res;
              return (Value v)
            od else return res);
    idx <- eval_expr cx e2;
    v <- read_result cx idx;
    select_result cx (expr_type e1) res (ValueSubscript v)
  od ∧
  eval_expr cx (Attribute _ e id) = do
    res <- eval_expr cx e;
    select_result cx (expr_type e) res (AttrSubscript id)
  od ∧
  eval_expr cx (Builtin ty bt es) = do
    type_check (builtin_args_length_ok bt (LENGTH es)) "Builtin args";
    v <- if bt = Len then do
      tv <- eval_expr cx (HD es);
      len <- result_array_length cx tv;
      return $ IntV (&len)
    od else if bt = Env MsgGas then next_gas_reading
    else do
      vs <- (case code_slice_source bt es of
        SOME (code_ty, addr) => do
          tail_vs <- eval_exprs cx (TL es);
          addr_vs <- eval_exprs cx [addr];
          code_acc <- get_accounts;
          code_v <- lift_sum $ evaluate_code_source cx code_acc
                                 (is_self_addr addr) code_ty (expr_type addr)
                                 addr_vs;
          return (code_v :: tail_vs)
        od
      | NONE => eval_exprs cx es);
      acc <- get_accounts;
      v <- if is_self_codesize bt es then
             lift_sum $ evaluate_self_codesize cx vs
           else lift_sum $ evaluate_builtin cx acc ty bt (MAP expr_type es) vs;
      precompile_call_success bt vs;
      return v
    od;
    return $ Value v
  od ∧
  eval_expr cx (Pop _ bt) = do
    p <- eval_target_place cx bt;
    pop_place cx p
  od ∧
  eval_expr cx (TypeBuiltin _ tb typ es) = do
    type_check (type_builtin_args_length_ok tb (LENGTH es)) "TypeBuiltin args";
    vs <- eval_exprs cx es;
    v <- lift_sum $ evaluate_type_builtin cx tb typ (MAP expr_type es) vs;
    return $ Value v
  od ∧
  eval_expr cx (Call _ (Send has_gas) es _) = do
    type_check (LENGTH es = if has_gas then 3 else 2) "Send args";
    vs <- eval_exprs cx es;
    eval_send cx has_gas vs
  od ∧
  eval_expr cx (Call _ (ExtCall is_static skip_check sig opts) es _) = do
    target <- eval_exprs cx (TAKE 1 es);
    nargs <<- LENGTH (FST (SND sig));
    (* Each argument is read as it is evaluated, before later arguments and
       the keyword operands run (snapshot_value_for_delayed_use in the pinned compiler). *)
    vs <- eval_exprs cx (TAKE nargs (DROP 1 es));
    kwargs <- eval_exprs cx (DROP (1 + nargs) es);
    eval_ext_call cx is_static skip_check sig opts (target ++ vs ++ kwargs)
  od ∧
  eval_expr cx (Call _ (IntCall _ (src_id_opt, fn)) es _) = do
    type_check (¬MEM (src_id_opt, fn) cx.stk) "recursion";
    ts <- lift_option_type (get_module_code cx src_id_opt) "IntCall get_module_code";
    tup <- lift_option_type (lookup_callable_function cx.in_deploy fn ts) "IntCall lookup_function";
    (* tup = (mut, nr, args, dflts, ret, body) *)
    mut <<- FST tup; stup <<- SND tup; nr <<- FST stup; stup2 <<- SND stup;
    args <<- FST stup2; sstup <<- SND stup2;
    dflts <<- FST sstup; sstup2 <<- SND sstup;
    ret <<- FST $ sstup2; body <<- SND $ sstup2;
    type_check (LENGTH es ≤ LENGTH args ∧
           LENGTH args - LENGTH es ≤ LENGTH dflts) "IntCall args length";
    (* Each argument is read as it is evaluated, before later arguments run
       (snapshot_value_for_delayed_use in the pinned compiler). *)
    vs <- eval_exprs cx es;
    needed_dflts <<- DROP (LENGTH dflts - (LENGTH args - LENGTH es)) dflts;
    cxd <<- cx with stk updated_by CONS (src_id_opt, fn);
    prev <- get_scopes;
    dflt_vs <- finally
      (do set_scopes [FEMPTY];
          eval_exprs cxd needed_dflts
       od)
      (set_scopes prev);
    (* Use combined type env (may reference types from other modules) *)
    all_tenv <<- get_tenv cx;
    env <- lift_option_type (bind_arguments all_tenv args (vs ++ dflt_vs)) "IntCall bind_arguments";
    rtv <- lift_option_type (evaluate_type all_tenv ret) "IntCall eval ret";
    is_view <<- is_view_mut mut;
    (* Acquire reentrancy lock BEFORE push_function so scopes are
       unmodified if lock acquire fails (preserves scopes_dom property).
       Lock operates only on transient storage, independent of scopes. *)
    lock_if_nr cx nr is_view;
    cxf <- push_function (src_id_opt, fn) env cx;
    rv <- finally_unless_halt
      (finally
        (try (do eval_stmts cxf body; return NoneV od) handle_function)
        (pop_function prev))
      (* Release the lock on return and failure; a halt leaves it set. *)
      (unlock_if_nr cx nr is_view);
    crv <- lift_option_type (safe_cast rtv rv) "IntCall cast ret";
    return $ Value crv
  od ∧
  (* ===== Chain interaction builtins ===== *)
  (* raw_call(to, data, max_outsize=0, gas=gas, value=0, is_delegate_call=F,
              is_static_call=F, revert_on_failure=T)
     args = [to_addr; data_bytes] ++ value=/gas= operands in source order *)
  eval_expr cx (Call ty (RawCallTarget flags) es _) = do
    vs <- eval_exprs cx es;
    type_check (LENGTH vs = 2 + LENGTH flags.rcf_kws) "raw_call args";
    target_addr <- lift_option_type (dest_AddressV (EL 0 vs)) "raw_call target";
    calldata <- lift_option_type (dest_BytesV (EL 1 vs)) "raw_call data";
    amount <- lift_option_type (raw_call_value flags.rcf_kws (DROP 2 vs))
                "raw_call value";
    eval_raw_call cx flags target_addr calldata amount
      (ext_call_kwarg EKGas flags.rcf_kws (DROP 2 vs))
  od ∧
  eval_expr cx (Call ty (RawCallCalldataTarget flags) es _) = do
    vs <- eval_exprs cx es;
    type_check (LENGTH vs = 1 + LENGTH flags.rcf_kws) "raw_call calldata args";
    target_addr <- lift_option_type (dest_AddressV (EL 0 vs)) "raw_call target";
    amount <- lift_option_type (raw_call_value flags.rcf_kws (DROP 1 vs))
                "raw_call value";
    eval_raw_call cx flags target_addr cx.txn.calldata amount
      (ext_call_kwarg EKGas flags.rcf_kws (DROP 1 vs))
  od ∧
  (* raw_log(topics_list, data)
     args = [topics_array; data_bytes] *)
  eval_expr cx (Call _ RawLog es _) = do
    vs <- eval_exprs cx es;
    type_check (LENGTH vs = 2) "raw_log args";
    topics <- lift_option_type (dest_ArrayV (EL 0 vs)) "raw_log topics";
    data <- lift_option_type (dest_BytesV (EL 1 vs)) "raw_log data";
    topic_vals <<- (case topics of
       TupleV vs => vs | DynArrayV vs => vs | _ => []);
    type_check (LENGTH topic_vals ≤ 4) "raw_log too many topics";
    check_not_static cx;
    push_log (encode_raw_event_values cx.txn.target topic_vals data);
    return $ Value NoneV
  od ∧
  (* raw_revert(data) — terminus *)
  eval_expr cx (Call _ RawRevert es _) = do
    vs <- eval_exprs cx es;
    type_check (LENGTH vs = 1) "raw_revert args";
    data <- lift_option_type (dest_BytesV (EL 0 vs)) "raw_revert data";
    raise (Error (RevertData data))
  od ∧
  (* selfdestruct(to) — terminus *)
  eval_expr cx (Call _ SelfDestructTarget es _) = do
    vs <- eval_exprs cx es;
    type_check (LENGTH vs = 1) "selfdestruct args";
    target_addr <- lift_option_type (dest_AddressV (EL 0 vs)) "selfdestruct target";
    check_not_static cx;
    accounts <- get_accounts;
    self <<- cx.txn.target;
    balance <<- (lookup_account self accounts).balance;
    transfer_value self target_addr balance;
    if cx.txn.created_in_tx then do
      update_accounts (λacc. update_account self
        (lookup_account self acc with balance := 0) acc);
      update_pending_deletions (CONS self)
    od else return ();
    raise HaltException
  od ∧
  (* Each operand is read as it is evaluated, in the pinned compiler's order:
     constructor arguments before value=, salt= and code_offset=, and a
     blueprint's code checked after them all. *)
  eval_expr cx (Call ty (CreateTarget kind has_salt rof _) es _) = do
    vs <- eval_exprs cx (create_operand_order kind has_salt es);
    eval_create_operands cx kind has_salt rof (MAP expr_type es)
      (blueprint_literal_offset cx has_salt es) vs
  od ∧
  eval_exprs cx [] = return [] ∧
  eval_exprs cx (e::es) = do
    tv <- eval_expr cx e;
    v <- read_result cx tv;
    vs <- eval_exprs cx es;
    return $ v::vs
  od ∧
  eval_target_reference cx (NameTarget id) = do
    sc <- get_scopes;
    type_check (IS_SOME (lookup_scopes id sc)) "NameTarget not in scope";
    return (PlaceR (MemoryPlace id []), [])
  od ∧
  eval_target_reference cx (TopLevelNameTarget (src,id)) = do
    pv <- lookup_global cx src id;
    return (pv, [])
  od ∧
  eval_target_reference cx (AttributeTarget t id) = do
    (pv, ancestors) <- eval_target_reference cx t;
    field <- extend_place cx pv (AttrSubscript id);
    return (field, ancestors)
  od ∧
  eval_target_reference cx (SubscriptTarget t e) = do
    (pv, ancestors) <- eval_target_reference cx t;
    tv <- eval_expr cx e;
    v <- read_result cx tv;
    let sb = ValueSubscript v in
    do elem <- extend_place cx pv sb;
       return (elem, ancestors ++ [(pv,sb)])
    od
  od ∧
  eval_target_place cx t = do
    r <- eval_target_reference cx t;
    get_place (FST r)
  od ∧
  assign_tuple_targets cx (BaseTarget t) v = do
    p <- eval_target_place cx t;
    write_place cx p v
  od ∧
  assign_tuple_targets cx (TupleTarget gs) v =
    (case v of
     | ArrayV (TupleV vs) => assign_tuple_target_list cx gs vs
     | _ => raise (Error (TypeError "TupleTarget value"))) ∧
  assign_tuple_target_list cx [] [] = return () ∧
  assign_tuple_target_list cx (g::gs) (v::vs) = do
    assign_tuple_targets cx g v;
    assign_tuple_target_list cx gs vs
  od ∧
  assign_tuple_target_list cx gs vs = raise (Error (TypeError "TupleTarget length"))
Termination
  qexists_tac `measure (λx. case x of
    INL (cx,s) => 4 * stmt_bound (remcode cx) s
  | INR (INL (cx,ss)) => 4 * stmts_bound (remcode cx) ss
  | INR (INR (INL (cx,it))) => 4 * iterator_bound (remcode cx) it
  | INR (INR (INR (INL (cx,tyv,nm,body,cur,vs)))) =>
      4 * (1 + LENGTH vs + LENGTH vs * stmts_bound (remcode cx) body)
  | INR (INR (INR (INR (INL (cx,e))))) => 4 * expr_bound (remcode cx) e
  | INR (INR (INR (INR (INR (INL (cx,es)))))) => 4 * exprs_bound (remcode cx) es
  | INR (INR (INR (INR (INR (INR (INL (cx,t))))))) => 4 * base_target_bound (remcode cx) t
  | INR (INR (INR (INR (INR (INR (INR (INL (cx,t)))))))) => 4 * base_target_bound (remcode cx) t + 1
  | INR (INR (INR (INR (INR (INR (INR (INR (INL (cx,g,v))))))))) => 4 * target_bound (remcode cx) g + 2
  | INR (INR (INR (INR (INR (INR (INR (INR (INR (cx,gs,vs))))))))) => 4 * targets_bound (remcode cx) gs + 2)`
  \\ conj_tac >- simp[prim_recTheory.WF_measure]
  \\ rpt conj_tac
  \\ simp_tac pure_ss [prim_recTheory.measure_def, relationTheory.inv_image_def,
                sumTheory.sum_case_def, pairTheory.pair_case_def]
  \\ rw[bound_def, MAX_DEF, MULT, IS_SOME_EXISTS] \\ gvs[custom_error_exprs_size]
  (* Discharge each non-structural call class independently.  Selection is by
     the bound or premise that justifies that class, rather than repeated
     speculative simplification of every remaining call. *)
  >>~- ([`order_custom_error_args params err = SOME es`],
    drule_all order_custom_error_args_exprs_bound >> gvs[])
  >>~- ([`compatible_bound`],
    gvs[compatible_bound_def, check_def, type_check_def, assert_def]
    >> qmatch_goalsub_abbrev_tac `(LENGTH vs) * x`
    >> irule LESS_EQ_LESS_TRANS
    >> qexists_tac `LENGTH vs + n * x + 1` >> simp[]
    >> PROVE_TAC[MULT_COMM, LESS_MONO_MULT])
  >>~- ([`code_slice_source _ _ = SOME _`],
    gvs[code_slice_source_SOME, bound_def])
  >>~- ([`builtin_args_length_ok`],
    gvs[builtin_args_length_ok_def, check_def, type_check_def, assert_def,
        LENGTH_EQ_NUM_compute, bound_def])
  >>~- ([`type_builtin_args_length_ok`],
    gvs[type_builtin_args_length_ok_def, check_def, type_check_def, assert_def,
        LENGTH_EQ_NUM_compute, bound_def])
  >>~- ([`lift_option_type (lookup_callable_function _ _ _) _ _ = (INL callable,_)`],
    PairCases_on `callable`
    >> gvs[check_def, type_check_def, assert_def]
    >> gvs[push_function_def, return_def]
    >> gvs[lift_option_def, lift_option_type_def, CaseEq "option", CaseEq "prod",
           option_CASE_rator, raise_def, return_def]
    >> gvs[remcode_def, get_module_code_def, ADELKEY_def]
    >> rpt (qpat_x_assum `OUTR _ _ = _` kall_tac)
    >> gvs[CaseEq "option"]
    >> simp[bound_def]
    >> qmatch_asmsub_rename_tac
         `lookup_callable_function _ fn ts = SOME (_, _, args, dflts, ret, bdy)`
    >> Cases_on `(dflts, bdy) = ([], [])`
    >- gvs[bound_def]
    >> `(dflts, bdy) <> ([], [])` by (strip_tac >> gvs[])
    >> drule_all_then (qspec_then `src_id_opt` strip_assume_tac)
         lookup_callable_function_eq_ALOOKUP_module_fns
    >> drule_at_then Any drule ALOOKUP_FLAT_MAP_module_fns
    >> qmatch_goalsub_abbrev_tac `ALOOKUP (FILTER P ls) k`
    >> `P = \(k,v). ~MEM k cx.stk` by simp[Abbr `P`, FUN_EQ_THM, FORALL_PROD]
    >> pop_assum SUBST_ALL_TAC
    >> simp[ALOOKUP_FILTER]
    >> rw[FILTER_FILTER, UNCURRY, Abbr `k`]
    >> simp[LAMBDA_PROD]
    >> qmatch_goalsub_abbrev_tac `exprs_bound fts (DROP n dflts)`
    >> qspecl_then [`fts`, `n`, `dflts`] mp_tac exprs_bound_DROP
    >> simp[])
  (* All remaining calls consume a slice of the original operands. *)
  >> irule LESS_EQ_LESS_TRANS
  >> qexists_tac `exprs_bound (remcode cx) es`
  >> simp[exprs_bound_TAKE_DROP, exprs_bound_TAKE, exprs_bound_DROP, DROP_DROP_T,
          exprs_bound_create_operand_order]
End

Definition eval_base_place_def:
  eval_base_place cx t = do
    r <- eval_target_reference cx t;
    return (FST r)
  od
End

Theorem eval_base_place_eqs:
  eval_base_place cx (NameTarget id) = do
    sc <- get_scopes;
    type_check (IS_SOME (lookup_scopes id sc)) "NameTarget not in scope";
    return (PlaceR (MemoryPlace id []))
  od ∧
  eval_base_place cx (TopLevelNameTarget (src,id)) = lookup_global cx src id ∧
  eval_base_place cx (AttributeTarget t id) = do
    pv <- eval_base_place cx t;
    extend_place cx pv (AttrSubscript id)
  od ∧
  eval_base_place cx (SubscriptTarget t e) = do
    pv <- eval_base_place cx t;
    tv <- eval_expr cx e;
    v <- read_result cx tv;
    extend_place cx pv (ValueSubscript v)
  od
Proof
  rpt conj_tac >>
  simp[eval_base_place_def, Once evaluate_def, ignore_bind_def, bind_assoc,
       bind_return, LET_THM, FUN_EQ_THM, bind_def, return_def, pairTheory.UNCURRY] >>
  rpt gen_tac >>
  rpt (CASE_TAC >> gvs[return_def])
QED

Theorem eval_target_place_eq:
  eval_target_place cx t = bind (eval_base_place cx t) get_place
Proof
  simp[Once evaluate_def, eval_base_place_def, bind_assoc, bind_return]
QED

Theorem eval_base_place_reference_bridge:
  (eval_base_place cx t st = (INL pv,st') ⇔
    ∃anc. eval_target_reference cx t st = (INL (pv,anc),st')) ∧
  (eval_base_place cx t st = (INR err,st') ⇔
    eval_target_reference cx t st = (INR err,st')) ∧
  SND (eval_target_reference cx t st) = SND (eval_base_place cx t st)
Proof
  Cases_on `eval_target_reference cx t st` >>
  rename1 `eval_target_reference cx t st = (res,mid)` >>
  Cases_on `res` >> simp[eval_base_place_def, bind_def, return_def] >>
  rename1 `FST result` >> PairCases_on `result` >> simp[]
QED

Theorem eval_base_place_success_ref = iffLR (CONJUNCT1 eval_base_place_reference_bridge)

Theorem eval_exprs_length:
  ∀es cx st vs rt.
  eval_exprs cx es st = (INL vs, rt)
  ⇒ LENGTH vs = LENGTH es
Proof
  Induct \\ rw[evaluate_def, return_def, bind_def]
  \\ gvs[CaseEq"prod", CaseEq"sum"]
  \\ first_x_assum irule
  \\ goal_assum drule
QED

(* An iteration reads its element before binding the loop variable. *)
Theorem eval_for_cons_read:
  read_result cx r st = (INL v,st') ==>
  for_index_in_bounds cx cur (LENGTH rs) st = (INL T,st) ==>
  eval_for cx tyv nm body cur (r::rs) st =
  do
    push_scope_with_var nm tyv v;
    broke <- finally
      (try (do eval_stmts cx body; return F od) handle_loop_exception)
      pop_scope ;
    if broke then return () else eval_for cx tyv nm body cur rs
  od st
Proof
  rpt strip_tac >> imp_res_tac read_result_state >> gvs[] >>
  simp[Once evaluate_def, bind_def, ignore_bind_def]
QED

Theorem eval_for_cons_read_error:
  read_result cx r st = (INR e,st') ==>
  for_index_in_bounds cx cur (LENGTH rs) st = (INL T,st) ==>
  eval_for cx tyv nm body cur (r::rs) st = (INR e,st')
Proof
  simp[Once evaluate_def, bind_def]
QED

(* Semantics of initial state of a contract after deployment *)

(* Initialize immutables for a single module's toplevels *)
Definition initial_immutables_module_def:
  initial_immutables_module env src_id_opt [] acc = SOME acc ∧
  initial_immutables_module env src_id_opt (VariableDecl _ Immutable id typ _ :: ts) acc =
  (case evaluate_type env typ of
   | NONE => NONE
   | SOME tv =>
     let iv = default_value tv in
       initial_immutables_module env src_id_opt ts
         (update_immutable src_id_opt id tv iv acc)) ∧
  initial_immutables_module env src_id_opt (_ :: ts) acc =
    initial_immutables_module env src_id_opt ts acc
End


(* Initialize immutables for all modules *)
Definition initial_immutables_def:
  initial_immutables env [] = SOME empty_immutables ∧
  initial_immutables env ((src_id_opt, ts) :: rest) =
    case initial_immutables env rest of
    | NONE => NONE
    | SOME acc => initial_immutables_module env src_id_opt ts acc
End


(* Look up the nonreentrant key slot from the transient storage layout.
   In Python, this is the entry with key (NONE, "$.nonreentrant_key"). *)
Definition lookup_nonreentrant_slot_def:
  lookup_nonreentrant_slot layouts addr =
    case ALOOKUP layouts addr of
    | NONE => NONE
    | SOME (_, transient_layout) =>
        ALOOKUP transient_layout (NONE, "$.nonreentrant_key")
End


Definition initial_evaluation_context_def:
  initial_evaluation_context srcs layouts tx src_id_opt =
  <| sources := srcs
   ; layouts := layouts
   ; txn := tx
   ; stk := [(src_id_opt, tx.function_name)]
   ; in_deploy := F
   ; nonreentrant_slot := lookup_nonreentrant_slot layouts tx.target
   |>
End


Datatype:
  abstract_machine = <|
    sources: (address, (num option, toplevel list) alist) alist
  ; exports: (address, (string, num) alist) alist  (* address -> (func_name -> source_id) *)
  ; immutables: (address, module_immutables) alist
  ; accounts: evm_accounts
  ; layouts: (address, storage_layout # storage_layout) alist  (* (storage, transient) *)
  ; tStorage: transient_storage
  ; logs: log list
  ; pending_deletions: address list
  |>
End

Definition initial_machine_state_def:
  initial_machine_state : abstract_machine = <|
    sources := []
  ; exports := []
  ; immutables := []
  ; accounts := empty_accounts
  ; layouts := []
  ; tStorage := empty_transient_storage
  ; logs := []
  ; pending_deletions := []
  |>
End

Definition initial_state_def:
  initial_state (am: abstract_machine) scs : evaluation_state =
  <| accounts := am.accounts
   ; immutables := am.immutables
   ; logs := am.logs
   ; scopes := scs
   ; tStorage := am.tStorage
   ; pending_deletions := am.pending_deletions
   ; outcomes := NONE
   ; requests := []
   ; gas_obs := []
   ; storage_trace := []
   |>
End


Definition abstract_machine_from_state_def:
  abstract_machine_from_state srcs exps layouts (st: evaluation_state) =
  <| sources := srcs
   ; exports := exps
   ; immutables := st.immutables
   ; accounts := st.accounts
   ; layouts := layouts
   ; tStorage := st.tStorage
   ; logs := st.logs
   ; pending_deletions := st.pending_deletions
   |> : abstract_machine
End


Theorem abstract_machine_from_state_gas_obs:
  abstract_machine_from_state srcs exps layouts (st with gas_obs := readings) =
  abstract_machine_from_state srcs exps layouts st
Proof
  simp[abstract_machine_from_state_def]
QED

(* Top-level entry-points into the semantics: loading (deploying) a contract,
* and calling its external functions *)

(* Merge a constants fmap into the immutables for a given module *)
Definition merge_constants_def:
  merge_constants addr src_id_opt cenv (am: abstract_machine) =
    let imms = case ALOOKUP am.immutables addr of
                 SOME m => m | NONE => empty_immutables in
    let src_imms = get_source_immutables src_id_opt imms in
    let merged = FUNION cenv src_imms in
    let imms' = set_source_immutables src_id_opt merged imms in
    am with immutables updated_by
      (λal. (addr, imms') :: ADELKEY addr al)
End


(* Evaluate constant expressions in a module's toplevels.
   Previously-evaluated constants are merged into am.immutables so that
   top-level lookups find them (constants and immutables share the same
   runtime storage). *)
Definition constants_env_trace_def:
  constants_env_trace _ _ _ _ [] acc = (SOME acc, []) ∧
  constants_env_trace cx am addr src_id_opt ((VariableDecl vis (Constant e) id typ _)::ts) acc =
    (case evaluate_type (get_tenv cx) typ of
     | NONE => (NONE, [])
     | SOME tv =>
       let (res, st) = (do res <- eval_expr cx e; read_result cx res od)
         (initial_state (merge_constants addr src_id_opt acc am) [FEMPTY]) in
       case res of
       | INL v =>
           let (result, observations) = constants_env_trace cx am addr src_id_opt ts
                 (acc |+ (id, (tv, v))) in
           (result, st.storage_trace ++ observations)
       | _ => (NONE, st.storage_trace)) ∧
  constants_env_trace cx am addr src_id_opt (t::ts) acc =
    constants_env_trace cx am addr src_id_opt ts acc
End

Definition constants_env_def:
  constants_env cx am addr src_id_opt ts acc =
    FST (constants_env_trace cx am addr src_id_opt ts acc)
End

(* Set current_module to a given src_id_opt while evaluating constant
   expressions. *)
Definition set_current_module_def:
  set_current_module cx src_id_opt = cx with stk := [(src_id_opt, "")]
End


(* The order in which modules' constants are evaluated: imported modules
   first, the main module (source NONE) last, so a main-module constant can
   read an imported module's constant, as Vyper allows.  The frontend lists
   the main module first and the imports in dependency order
   (imports_topsorted), so the result is in dependency order. *)
Definition constants_order_def:
  constants_order [] = [] ∧
  constants_order ((src_id_opt, ts) :: rest) =
    if IS_SOME src_id_opt then (src_id_opt, ts) :: constants_order rest
    else constants_order rest ++ [(src_id_opt, ts)]
End

Theorem consts_env_modules_order_eq:
  consts_env_modules_order mods = constants_order mods
Proof
  Induct_on `mods` >- simp[constSubstModsTheory.consts_env_modules_order_def,
                           constants_order_def] >>
  Cases >> simp[constSubstModsTheory.consts_env_modules_order_def, constants_order_def]
QED


(* constants_order only reorders the modules. *)
Theorem PERM_constants_order:
  !mods. PERM (constants_order mods) mods
Proof
  Induct >- simp[constants_order_def] >>
  Cases >> rename1 `(sid,ts)` >>
  Cases_on `IS_SOME sid` >> gvs[constants_order_def] >>
  once_rewrite_tac[PERM_FUN_APPEND_CONS] >> simp[]
QED

Theorem MEM_constants_order:
  !mods x. MEM x (constants_order mods) <=> MEM x mods
Proof
  rpt gen_tac >> irule MEM_PERM >> simp[PERM_constants_order]
QED

(* Evaluate the constants of the given modules, in list order, and merge
   them into am.immutables. *)
Definition evaluate_module_constants_trace_def:
  evaluate_module_constants_trace cx am addr [] = (SOME am, []) ∧
  evaluate_module_constants_trace cx am addr ((src_id_opt, ts) :: rest) =
    let (result, observations) = constants_env_trace (set_current_module cx src_id_opt)
                                  am addr src_id_opt ts FEMPTY in
    case result of
    | NONE => (NONE, observations)
    | SOME cenv =>
        let am' = merge_constants addr src_id_opt cenv am in
        let (result', observations') = evaluate_module_constants_trace cx am' addr rest in
        (result', observations ++ observations')
End

Definition evaluate_module_constants_def:
  evaluate_module_constants cx am addr mods =
    FST (evaluate_module_constants_trace cx am addr mods)
End

(* Evaluate constants for all modules, imports first (constants_order), and
   merge them into am.immutables. *)
Definition evaluate_all_constants_def:
  evaluate_all_constants cx am addr mods =
    evaluate_module_constants cx am addr (constants_order mods)
End

Definition send_call_value_def:
  send_call_value mut cx =
  let n = cx.txn.value in
  if n = 0 then return () else do
    check (mut = Payable) "not Payable";
    if cx.txn.is_delegate then return ()
    else transfer_value cx.txn.sender cx.txn.target n
  od
End


Theorem send_call_value_delegate:
  cx.txn.is_delegate ==>
  send_call_value mut cx = check (cx.txn.value = 0 \/ mut = Payable) "not Payable"
Proof
  strip_tac >>
  Cases_on `cx.txn.value = 0` >> Cases_on `mut = Payable` >>
  simp[send_call_value_def, FUN_EQ_THM, check_def, assert_def,
       ignore_bind_def, bind_def, return_def]
QED

(* External defaults run after value transfer, before formal argument binding.
   Like internal-call defaults, they share one empty local scope, thread every
   state effect and propagate the original exception.  Restore only the caller's
   scopes; accounts, transient storage, outcomes, requests and gas readings are not reset. *)
Definition eval_external_defaults_def:
  eval_external_defaults cx es = do
    prev <- get_scopes;
    finally
      (do set_scopes [FEMPTY]; eval_exprs cx es od)
      (set_scopes prev)
  od
End

Theorem eval_external_defaults_run:
  eval_external_defaults cx es st =
    let (res, rt) = eval_exprs cx es (st with scopes := [FEMPTY]) in
    (res, rt with scopes := st.scopes)
Proof
  simp[eval_external_defaults_def, bind_def, ignore_bind_def,
       get_scopes_def, set_scopes_def, finally_def, return_def, raise_def,
       AllCaseEqs()] >>
  Cases_on `eval_exprs cx es (st with scopes := [FEMPTY])` >>
  Cases_on `q` >> simp[ignore_bind_def, return_def, raise_def]
QED

Theorem eval_external_defaults_nil[simp]:
  eval_external_defaults cx [] st = (INL [], st)
Proof
  simp[eval_external_defaults_run, evaluate_def, return_def]
QED

Theorem eval_external_defaults_length:
  eval_external_defaults cx es st = (INL vs, rt) ==>
  LENGTH vs = LENGTH es
Proof
  simp[eval_external_defaults_run, LET_THM] >>
  Cases_on `eval_exprs cx es (st with scopes := [FEMPTY])` >>
  simp[] >> strip_tac >> gvs[] >>
  drule eval_exprs_length >> simp[]
QED

(* A cons exposes one materialised value followed by the rest of the list,
   in the state produced by the first expression, not in the initial state. *)
Theorem eval_external_defaults_cons:
  eval_external_defaults cx (e::es) st =
    (let (res, rt) =
       (do tv <- eval_expr cx e;
           v <- read_result cx tv;
           vs <- eval_exprs cx es;
           return (v::vs) od) (st with scopes := [FEMPTY]) in
     (res, rt with scopes := st.scopes))
Proof
  simp[eval_external_defaults_run, Once evaluate_def]
QED

Theorem eval_external_defaults_cons_success:
  eval_expr cx e (st with scopes := [FEMPTY]) = (INL tv, s1) /\
  read_result cx tv s1 = (INL v, s2) /\
  eval_exprs cx es s2 = (INL vs, s3) ==>
  eval_external_defaults cx (e::es) st =
    (INL (v::vs), s3 with scopes := st.scopes)
Proof
  strip_tac >> simp[eval_external_defaults_cons, bind_def, return_def]
QED

Theorem eval_external_defaults_error:
  eval_exprs cx es (st with scopes := [FEMPTY]) = (INR ex, rt) ==>
  eval_external_defaults cx es st = (INR ex, rt with scopes := st.scopes)
Proof
  simp[eval_external_defaults_run]
QED

Theorem eval_external_defaults_scopes:
  eval_external_defaults cx es st = (res, rt) ==> rt.scopes = st.scopes
Proof
  simp[eval_external_defaults_run] >>
  Cases_on `eval_exprs cx es (st with scopes := [FEMPTY])` >> simp[] >>
  strip_tac >> gvs[]
QED


(* Retain the live entry trace before rollback or machine projection. *)
Definition call_external_function_trace_def:
  call_external_function_trace orc gobs am cx nr mut ts all_mods args dflts vals body ret =
  let all_tenv = type_env_all_modules all_mods in
  let n_provided = LENGTH vals in
  let n_expected = LENGTH args in
  let n_missing = n_expected - n_provided in
  if n_provided > n_expected ∨ n_missing > LENGTH dflts then
    (INR $ Error (RuntimeError "call args length"), am, [], [])
  else
  let needed_dflts = DROP (LENGTH dflts - n_missing) dflts in
  let (constants, constant_trace) =
    if cx.in_deploy then evaluate_module_constants_trace cx am cx.txn.target
                           (constants_order all_mods)
    else (SOME am, []) in
  (case constants
   of NONE => (INR $ Error (RuntimeError "call constants_env"), am, [], constant_trace)
    | SOME am_c =>
   let st = initial_state am_c [FEMPTY] with
              <| outcomes := orc; requests := []; gas_obs := gobs;
                 storage_trace := constant_trace |> in
   let srcs = am_c.sources in
   let exps = am_c.exports in
   let layouts = am_c.layouts in
   let is_view = is_view_mut mut in
   let lock_action = lock_if_nr cx nr is_view in
   let unlock_action = unlock_if_nr cx nr is_view in
   let (res, am_out, rqs, observations) =
     (case do
        send_call_value mut cx;
        dflt_vs <- eval_external_defaults cx needed_dflts;
        (case bind_arguments all_tenv args (vals ++ dflt_vs) of
         | NONE => raise (Error (RuntimeError "call bind_arguments"))
         | SOME env => do
             set_scopes [env]; lock_action; eval_stmts cx body
           od)
      od st
      of
       | (INL (), st) =>
           (case unlock_action st of
            | (INL (), st) => (INL NoneV, abstract_machine_from_state srcs exps layouts st,
                               st.requests, st.storage_trace)
            | (INR e, st) => (INR e, am, st.requests, st.storage_trace))
       | (INR (ReturnException v), st) =>
           (case unlock_action st of
            | (INL (), st) =>
              (let am_ret = abstract_machine_from_state srcs exps layouts st in
               case evaluate_type all_tenv ret
               of NONE => (INR (Error (TypeError "eval ret")), am, st.requests, st.storage_trace)
                | SOME tv =>
               case safe_cast tv v
               of NONE => (INR (Error (TypeError "ext cast ret")), am, st.requests, st.storage_trace)
                | SOME v => (INL v, am_ret, st.requests, st.storage_trace))
            | (INR e, st) => (INR e, am, st.requests, st.storage_trace))
       | (INR HaltException, st) =>
           (INR HaltException, abstract_machine_from_state srcs exps layouts st,
            st.requests, st.storage_trace)
       | (INR e, st) => (INR e, am, st.requests, st.storage_trace)) in
    (res, am_out, rqs, observations))
End

Definition call_external_function_def:
  call_external_function orc gobs am cx nr mut ts all_mods args dflts vals body ret =
    case call_external_function_trace orc gobs am cx nr mut ts all_mods
           args dflts vals body ret of
      (res, am_out, rqs, observations) => (res, am_out, rqs)
End

(* Lookup function, checking exports first for external calls *)
Definition lookup_exported_function_def:
  lookup_exported_function cx am func_name =
    (* First check if this function is exported from another module *)
    case ALOOKUP am.exports cx.txn.target of
      NONE => (* No exports for this contract, use main module *)
        (case get_self_code cx of
           SOME ts => lookup_function NONE func_name External ts
         | NONE => NONE)
    | SOME export_map =>
        (case ALOOKUP export_map func_name of
           SOME src_id => (* Function is exported from module src_id *)
             (case get_module_code cx (SOME src_id) of
                SOME ts => lookup_function (SOME src_id) func_name External ts
              | NONE => NONE)
         | NONE => (* Not in exports, try main module *)
             (case get_self_code cx of
                SOME ts => lookup_function NONE func_name External ts
              | NONE => NONE))
End

(* Find which module a function is in (for exported functions) *)
Definition find_function_module_def:
  find_function_module am target func_name =
    case ALOOKUP am.exports target of
      NONE => NONE  (* Use main module *)
    | SOME export_map =>
        ALOOKUP export_map func_name  (* Returns SOME src_id if exported *)
End

(* TOP-LEVEL: call_external_raw_return
   The @raw_return flag of the function call_external runs for tx, else F.
   Resolves the module as call_external does - same find_function_module, same
   get_module_code - so the flag describes the executed declaration.  A missing
   declaration (the implicit default entry) reports F. *)
Definition call_external_raw_return_def:
  call_external_raw_return am tx =
  let src_id_opt = find_function_module am tx.target tx.function_name in
  let cx = initial_evaluation_context am.sources am.layouts tx src_id_opt in
  case get_module_code cx src_id_opt of
    NONE => F
  | SOME ts => lookup_raw_return_or_F src_id_opt tx.function_name External ts
End


(* SELFDESTRUCT schedules deletion until the enclosing transaction commits. *)
Definition finalize_pending_deletions_def:
  finalize_pending_deletions am =
    am with <| accounts :=
      vfmExecution$process_deletions am.pending_deletions am.accounts;
      pending_deletions := [] |>
End


Theorem finalize_pending_deletions_metadata[simp]:
  (finalize_pending_deletions am).sources = am.sources /\
  (finalize_pending_deletions am).exports = am.exports /\
  (finalize_pending_deletions am).immutables = am.immutables /\
  (finalize_pending_deletions am).layouts = am.layouts /\
  (finalize_pending_deletions am).tStorage = am.tStorage /\
  (finalize_pending_deletions am).logs = am.logs /\
  (finalize_pending_deletions am).pending_deletions = []
Proof
  simp[finalize_pending_deletions_def]
QED

Definition call_external_trace_def:
  call_external_trace orc gobs am tx =
  (* Determine which module to use for type environment *)
  let src_id_opt = find_function_module am tx.target tx.function_name in
  let cx = initial_evaluation_context am.sources am.layouts tx src_id_opt in
  (* Get all modules for this contract (needed for combined type_env) *)
  case ALOOKUP am.sources tx.target of
    NONE => (INR $ Error (RuntimeError "call get sources"), am, [], [])
  | SOME all_mods =>
  case (case src_id_opt of
          NONE => get_self_code cx
        | SOME src_id => get_module_code cx (SOME src_id))
  of NONE => (INR $ Error (RuntimeError "call get_self_code"), am, [], [])
   | SOME ts =>
  case lookup_exported_function cx am tx.function_name
  of NONE => (INR $ Error (RuntimeError "call lookup_function"), am, [], [])
   | SOME (mut, nr, args, dflts, ret, body) =>
       case call_external_function_trace orc gobs am cx nr mut ts all_mods args dflts tx.args body ret of
         (INL value, am', rqs, observations) =>
           (INL value, finalize_pending_deletions am', rqs, observations)
       | (INR HaltException, am', rqs, observations) =>
           (INR HaltException, finalize_pending_deletions am', rqs, observations)
       | failure => failure
End

Definition call_external_def:
  call_external orc gobs am tx =
    case call_external_trace orc gobs am tx of
      (res, am_out, rqs, observations) => (res, am_out, rqs)
End

Definition source_storage_trace_def:
  source_storage_trace am tx os gobs =
    case call_external_trace (SOME os) gobs am tx of
      (res, am_out, rqs, observations) => observations
End

(* The public call and its storage contract use this exact traced execution. *)
Theorem call_external_trace_result:
  call_external_trace (SOME os) gobs am tx = (res,am',rqs,observations) ==>
  call_external (SOME os) gobs am tx = (res,am',rqs) /\
  source_storage_trace am tx os gobs = observations
Proof
  simp[call_external_def, source_storage_trace_def]
QED

(* A successful cast to a bytestring type gives a value whose content
   bytes can be returned by a well-typed @raw_return function. *)
Theorem safe_cast_bytestring_raw_return_bytes:
  ∀tv v v'.
    is_bytestring_tv tv ∧ safe_cast tv v = SOME v' ⇒
    ∃bs. raw_return_bytes v' = SOME bs
Proof
  Cases_on `tv` >> fs[is_bytestring_tv_def, safe_cast_def]
  >> TRY (Cases_on `b`) >> TRY (Cases_on `b'`)
  >> fs[is_bytestring_tv_def, safe_cast_def]
  >> TRY (Cases_on `v`) >> TRY (Cases_on `v'`)
  >> fs[raw_return_bytes_def] >> metis_tac[]
QED

(* The transaction entry resets logs; call_external commits queued
   SELFDESTRUCT deletions on a successful return. *)
Definition clear_machine_logs_def:
  clear_machine_logs (am: abstract_machine) = am with logs := []
End

Definition call_external_transaction_def:
  call_external_transaction orc gobs am tx =
    call_external orc gobs (clear_machine_logs am) tx
End

(* Vyper-level deployment abstraction.  The target address is supplied by the
   transaction rather than derived using EVM CREATE/CREATE2 rules, and successful
   deployment installs Vyper sources and exports rather than init/runtime
   bytecode.  Creator/created-account nonce updates and bytecode installation
   therefore belong to the future correspondence with Verifereum's EVM creation
   semantics.  Constructor value transfer is performed by
   call_external_function and retained on success (or rolled back on failure).
   A source contract without an explicit constructor is represented by
   lookup_function's synthetic empty payable constructor, so it follows this
   same path, including constant evaluation and deployment value transfer.  The
   NONE case below is defensive and unreachable for finite declaration lists. *)
Definition load_contract_trace_def:
  load_contract_trace orc gobs am tx mods exps =
  let addr = tx.target in
  let ts = case ALOOKUP mods NONE of SOME ts => ts | NONE => [] in
  let tenv = type_env_all_modules mods in
  case initial_immutables tenv mods of
  | NONE => (INR $ Error (TypeError "load_contract: evaluate_type failed"), [])
  | SOME imms =>
  let am = am with <| immutables updated_by CONS (addr, imms);
                      exports updated_by CONS (addr, exps) |> in
  case lookup_function NONE tx.function_name Deploy ts of
     | NONE => (INR $ Error (RuntimeError "no constructor"), [])
     | SOME (mut, nr, args, dflts, ret, body) =>
       let cx = (initial_evaluation_context ((addr,mods)::am.sources) am.layouts
                  (tx with created_in_tx := T) NONE)
                with in_deploy := T in
       case call_external_function_trace orc gobs am cx nr mut ts mods args dflts tx.args body ret
         of (INR HaltException, am', rqs, observations) =>
              (INL (finalize_pending_deletions am', rqs), observations)
          | (INR e, _, _, observations) => (INR e, observations)
          | (_, am', rqs, observations) =>
              (INL (finalize_pending_deletions
                      (am' with sources updated_by CONS (addr, mods)), rqs), observations)
End

Definition load_contract_def:
  load_contract orc gobs am tx mods exps =
    FST (load_contract_trace orc gobs am tx mods exps)
End
