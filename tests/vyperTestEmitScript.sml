(* Emit the equivalent native replay entry. *)
Theory vyperTestEmit
Ancestors
  vyperSmallStepCV
  vyperTestNative cv jsonToVyper vyperState vyperValueOperation
  jsonToVyperCV jsonToVyperExpr vfmCompute
  cv_std[qualified] bit[qualified] arithmetic
  cv_prim[qualified] cv_type[qualified] vyperMisc[qualified] int_bitwise integer
Libs
  EmitML cv_transLib cv_repLib cv_typeLib cv_miscLib cv_memLib intLib

fun holbuild_extra_deps (_ : string list) = ();
val () = holbuild_extra_deps ["emit/cvRuntime.sml"];
fun holbuild_extra_outputs (_ : string list) = ();
val () = holbuild_extra_outputs
  [".emit/RunTestML.sig", ".emit/RunTestML.sml", ".emit/RunTestML.names.tsv",
   ".emit/RunTestML.results.tsv",
   ".emit/JsonConstructors.sml", ".emit/json-libs.mlb",
   ".emit/json/JSON.sml", ".emit/json/JSONSource.sml",
   ".emit/json/JSONParser.sig", ".emit/json/JSONParser.sml",
   ".emit/json/JSONErrors.sig", ".emit/json/JSONErrors.sml",
   ".emit/json/JSONUtil.sig", ".emit/json/JSONUtil.sml",
   ".emit/json/JSONDecode.sig", ".emit/json/JSONDecode.sml"];
val () = OS.FileSys.mkDir ".emit" handle OS.SysErr _ => ();

(* Unlike cv_compute, SML evaluates function arguments eagerly. *)
Theorem cv_if_native:
  cv_if p x y = if cv$c2n p = 0 then y else x
Proof
  Cases_on `p` >| [
    rename1 `cv_if (cv$Num n) _ _` >> Cases_on `n` >>
    simp[cv_if_def, c2n_def],
    simp[cv_if_def, c2n_def]]
QED

Definition native_power_two_def:
  native_power_two n = 2 ** MIN n 4096
End

Theorem cv_exp_native_eq:
  cv_exp b e =
    if cv$c2n b = 2 /\ cv$c2n e < 4097 then cv$Num (native_power_two (cv$c2n e))
    else cv_exp b e
Proof
  Cases_on `cv$c2n e < 4096` >>
  rw[native_power_two_def, cv_exp_def, arithmeticTheory.MIN_DEF] >>
  `cv$c2n e = 4096` by decide_tac >> simp[]
QED

Theorem cv_word_lsl_native_eq:
  !width. cv_mod (cv_mul w (cv_exp (cv$Num 2) n)) (cv$Num (2 ** width)) =
    if cv$c2n n < width then
      cv_mod (cv_mul w (cv_exp (cv$Num 2) n)) (cv$Num (2 ** width))
    else cv$Num 0
Proof
  gen_tac >> Cases_on `cv$c2n n < width` >> simp[] >>
  `?d. cv$c2n n = d + width` by (qexists_tac `cv$c2n n - width` >> decide_tac) >>
  Cases_on `w` >> gvs[cv_exp_def, EXP_ADD, MULT_ASSOC, MOD_MULT]
QED

Triviality int_of_bits_false_prefix:
  int_of_bits (GENLIST (K F) n ++ bs, sign) = &(2 ** n) * int_of_bits (bs, sign)
Proof
  Induct_on `n`
  >- simp[] >>
  `GENLIST (K F) (SUC n) = F :: GENLIST (K F) n`
    by simp[listTheory.GENLIST_CONS, combinTheory.o_DEF] >>
  `!xs s. int_of_bits (F::xs,s) = 2 * int_of_bits (xs,s)` by
    (rpt gen_tac >> Cases_on `s` >> simp[int_of_bits_def, num_of_bits_def, int_not_def,
      integerTheory.INT_MUL] >> intLib.ARITH_TAC) >>
  asm_simp_tac std_ss [listTheory.APPEND, EXP, GSYM integerTheory.INT_MUL, INT_MUL_ASSOC]
QED

Triviality int_shift_left_mod_zero:
  b <= n ==> int_mod (int_shift_left n i) &(2 ** b) = 0
Proof
  rewrite_tac [LESS_EQ_EXISTS] >>
  disch_then (qx_choose_then `d` assume_tac) >>
  `!x:int. &(2 ** (b + d)) * x = (x * &(2 ** d)) * &(2 ** b)` by
    (rewrite_tac [EXP_ADD, GSYM integerTheory.INT_MUL] >>
     simp[AC INT_MUL_ASSOC INT_MUL_SYM]) >>
  Cases_on `bits_of_int i` >>
  simp[int_shift_left_def, int_of_bits_false_prefix, INT_MOD_COMMON_FACTOR]
QED

Triviality cv_bits_of_num_normalize:
  vyperMisc$cv_bits_of_num n = vyperMisc$cv_bits_of_num (cv$Num (cv$c2n n))
Proof
  Cases_on `n` >> simp[c2n_def] >>
  once_rewrite_tac [vyperMiscTheory.cv_bits_of_num_def] >> simp[]
QED

Triviality cv_bits_of_int_witness:
  ?j. vyperMisc$cv_bits_of_int i = vyperMisc$cv_bits_of_int (cv_type$from_int j)
Proof
  Cases_on `i`
  >- (rename1 `vyperMisc$cv_bits_of_int (cv$Num m)` >>
      qexists_tac `&m` >> simp[cv_primTheory.cv_int_of_num]) >>
  qmatch_goalsub_abbrev_tac `vyperMisc$cv_bits_of_int value` >>
  qabbrev_tac `k = cv$c2n (cv_prim$cv_abs (vyperMisc$cv_int_not value))` >>
  qexists_tac `int_not (&k)` >>
  `int_not (&k) < 0` by (simp[int_not_def] >> intLib.ARITH_TAC) >>
  `cv_prim$cv_int_lt (cv_type$from_int (int_not (&k))) (cv$Num 0) = cv$Num 1`
    by simp[cv_typeTheory.from_int_def, cv_primTheory.cv_int_lt_def] >>
  `vyperMisc$cv_int_not (cv_type$from_int (int_not (&k))) = cv$Num k`
    by simp[GSYM vyperMiscTheory.cv_int_not_thm, int_not_not, cv_primTheory.cv_int_of_num] >>
  simp[vyperMiscTheory.cv_bits_of_int_def] >>
  unabbrev_all_tac >>
  simp[cv_primTheory.cv_int_lt_def] >>
  simp[Once cv_bits_of_num_normalize, cv_primTheory.cv_abs_def]
QED

Triviality cv_shift_left_normalize:
  vyperMisc$cv_bits_of_int i = vyperMisc$cv_bits_of_int (cv_type$from_int j) ==>
  cv_int_shift_left n i = cv_type$from_int (int_shift_left (cv$c2n n) j)
Proof
  strip_tac >>
  simp[vyperMiscTheory.cv_int_shift_left_thm] >>
  Cases_on `n` >> simp[c2n_def] >>
  simp[vyperMiscTheory.cv_int_shift_left_def] >>
  once_rewrite_tac [vyperMiscTheory.cv_genlist_0_K_F_def] >> simp[]
QED

Triviality cv_signed_int_mod_normalize:
  cv_signed_int_mod b i = cv_signed_int_mod (cv$Num (cv$c2n b)) i
Proof
  Cases_on `b` >> simp[cv_signed_int_mod_def, cv_exp_def, c2n_def]
QED

Theorem cv_int_shift_left_native_eq:
  cv_if p
    (cv$Pair tag (cv$Pair ctor (cv_int_mod (cv_int_shift_left n i) (cv_exp (cv$Num 2) b))))
    (cv$Pair tag (cv$Pair ctor (cv_signed_int_mod b (cv_int_shift_left n i)))) =
  cv$Pair tag (cv$Pair ctor
    (if cv$c2n n < cv$c2n b then
       cv_if p (cv_int_mod (cv_int_shift_left n i) (cv_exp (cv$Num 2) b))
               (cv_signed_int_mod b (cv_int_shift_left n i))
     else cv$Num 0))
Proof
  Cases_on `cv$c2n n < cv$c2n b`
  >- (Cases_on `cv$c2n p = 0` >> simp[cv_if_native]) >>
  qspec_then `i` (qx_choose_then `j` assume_tac) (GEN_ALL cv_bits_of_int_witness) >>
  drule_then (qspec_then `n` SUBST1_TAC) (GEN_ALL cv_shift_left_normalize) >>
  `int_mod (int_shift_left (cv$c2n n) j) &(2 ** cv$c2n b) = 0`
    by (irule int_shift_left_mod_zero >> decide_tac) >>
  `signed_int_mod (cv$c2n b) (int_shift_left (cv$c2n n) j) = 0`
    by simp[signed_int_mod_def, INT_GE] >>
  `cv_signed_int_mod b (cv_type$from_int (int_shift_left (cv$c2n n) j)) = cv$Num 0` by
    (once_rewrite_tac [cv_signed_int_mod_normalize] >>
     simp[GSYM cv_signed_int_mod_thm, signed_int_mod_pre, cv_typeTheory.from_int_def]) >>
  `cv_int_mod (cv_type$from_int (int_shift_left (cv$c2n n) j))
              (cv_exp (cv$Num 2) b) = cv$Num 0` by
    (rewrite_tac [cv_exp_def, c2n_def, GSYM cv_primTheory.cv_int_of_num] >>
     simp[GSYM cv_primTheory.cv_int_mod]) >>
  simp[cv_if_native]
QED

Definition test_result_summary_def:
  test_result_summary (res : unit + vyperState$exception) =
    case res of
      INL _ => (T, "")
    | INR ex => (F,
        case ex of
          Error (RuntimeError message) => "RuntimeError: " ++ message
        | Error (TypeError message) => "TypeError: " ++ message
        | Error (RevertData _) => "RevertData"
        | AssertException message => "AssertException: " ++ message
        | BreakException => "BreakException"
        | ContinueException => "ContinueException"
        | ReturnException _ => "ReturnException"
        | HaltException => "HaltException")
End

val () = cv_auto_trans test_result_summary_def;

Definition cv_lookup_path_def:
  cv_lookup_path path tree = cv_std$cv_lookup (cv$Num (path - 1)) tree
End

Definition cv_insert_path_def:
  cv_insert_path path value tree =
    cv_std$cv_insert (cv$Num (path - 1)) value tree
End

Theorem cv_lookup_native_eq:
  cv_std$cv_lookup k tree = cv_lookup_path (SUC (cv$c2n k)) tree
Proof
  Cases_on `k` >> simp[cv_lookup_path_def, c2n_def] >>
  CONV_TAC (BINOP_CONV (REWR_CONV cv_stdTheory.cv_lookup_def)) >>
  simp[cv_if_native, c2n_def]
QED

Theorem cv_insert_native_eq:
  cv_std$cv_insert k value tree = cv_insert_path (SUC (cv$c2n k)) value tree
Proof
  Cases_on `k` >> simp[cv_insert_path_def, c2n_def] >>
  CONV_TAC (BINOP_CONV (REWR_CONV cv_stdTheory.cv_insert_def)) >>
  simp[cv_if_native, c2n_def]
QED

Triviality cv_path_root:
  (cv$c2n (cv_lt (cv$Num 0) (cv$Num (path - 1))) = 0) <=> path < 2
Proof
  simp[c2n_def] >> decide_tac
QED

Triviality cv_path_right:
  ~(path < 2) ==>
  ((cv$c2n (cv_sub (cv$Num 1) (cv_mod (cv$Num (path - 1)) (cv$Num 2))) = 0) <=>
   ~ODD path)
Proof
  strip_tac >>
  `SUC (path - 1) = path` by decide_tac >>
  `~ODD path <=> ODD (path - 1)` by metis_tac[ODD] >>
  `(path - 1) MOD 2 < 2` by simp[MOD_LESS] >>
  simp[c2n_def, bitTheory.ODD_MOD2_LEM] >> decide_tac
QED

Triviality cv_path_descend:
  cv_div (cv_sub (cv$Num (path - 1)) (cv$Num 1)) (cv$Num 2) =
  cv$Num (DIV2 path - 1)
Proof
  Cases_on `path < 2`
  >- (`path = 0 \/ path = 1` by decide_tac >> gvs[DIV2_def]) >>
  `(1 * 2 + (path - 2)) DIV 2 = 1 + (path - 2) DIV 2`
    by simp[ADD_DIV_ADD_DIV] >>
  `1 * 2 + (path - 2) = path` by decide_tac >>
  `path - 1 - 1 = path - 2` by decide_tac >>
  gvs[DIV2_def]
QED

(* Keep the original constructor cases and rewrite only the path arithmetic. *)
fun path_equation path_def stock_def =
  SPEC_ALL path_def
  |> CONV_RULE (RAND_CONV (REWR_CONV stock_def))
  |> PURE_REWRITE_RULE [cv_if_native, cv_path_descend, GSYM path_def]
  |> SIMP_RULE (bool_ss ++ boolSimps.CONG_ss) [cv_path_root, cv_path_right];

Theorem cv_lookup_path_eq = path_equation cv_lookup_path_def cv_stdTheory.cv_lookup_def;
Theorem cv_insert_path_eq = path_equation cv_insert_path_def cv_stdTheory.cv_insert_def;

Definition cv_parse_initial_code_def:
  cv_parse_initial_code code = cv_parse_code (cv$Num 0) (cv$Num 0) code
End

(* Match ApplyVal, RangeK2 and ForK in the CV representation. Small overruns
   still exercise apply_results in coverage runs. *)
Definition cv_stepk_native_def:
  cv_stepk_native ak =
    let action = cv_fst (cv_snd ak);
        state_k = cv_snd (cv_snd ak);
        range_k = cv_snd state_k
    in
      if cv_fst action = cv$Num 3 /\ cv_fst range_k = cv$Num 31 /\
         cv_fst (cv_snd (cv_snd range_k)) = cv$Num 25 then
        let limits = vyperInterpreterCV$cv_get_range_limits
                       (cv_fst (cv_snd range_k)) (cv_snd action);
            range_len = cv_snd (cv_snd limits);
            bound_body_k = cv_snd (cv_snd (cv_snd (cv_snd (cv_snd range_k))))
        in
          if cv_fst limits = cv$Num 0 /\ 64 < cv$c2n range_len /\
             cv_lt (cv_fst bound_body_k) range_len = cv$Num 1 then
            cv_apply_exc (cv_fst ak)
              (from_vyperState_exception (Error (RuntimeError "For too long")))
              (cv_fst state_k) (cv_snd (cv_snd bound_body_k))
          else cv_stepk ak
      else cv_stepk ak
End

Triviality cv_range_len_acc:
  !start index acc.
    cv_std$cv_LEN (cv_genlist_0_lam_Value_IntV_int_a (cv$Num n) start index)
      (cv$Num acc) = cv$Num (acc + n)
Proof
  Induct_on `n` >>
  simp[Once cv_genlist_0_lam_Value_IntV_int_a_def, cv_if_native,
       cv_lt_def, c2n_def, cv_sub_def] >>
  simp[Once cv_stdTheory.cv_LEN_def, cv_if_native, cv_ispair_def, cv_snd_def,
       c2n_def, cv_add_def, GSYM ADD1, ADD_CLAUSES]
QED

Triviality cv_range_length:
  cv_std$cv_LENGTH (cv_genlist_0_lam_Value_IntV_int_a range_len start index) =
    cv$Num (cv$c2n range_len)
Proof
  Cases_on `range_len`
  >- simp[cv_stdTheory.cv_LENGTH_def, cv_range_len_acc, c2n_def] >>
  simp[Once cv_genlist_0_lam_Value_IntV_int_a_def, cv_if_native, cv_lt_def, c2n_def] >>
  simp[cv_stdTheory.cv_LENGTH_def, Once cv_stdTheory.cv_LEN_def,
       cv_if_native, cv_ispair_def, c2n_def]
QED

Triviality cv_stepk_range:
  vyperInterpreterCV$cv_get_range_limits v1 v2 =
    cv$Pair (cv$Num 0) (cv$Pair start range_len) ==>
  cv_stepk (cv$Pair cx (cv$Pair (cv$Pair (cv$Num 3) v2)
      (cv$Pair st (cv$Pair (cv$Num 31) (cv$Pair v1 k))))) =
    cv$Pair cx (cv$Pair (cv$Pair (cv$Num 5)
      (cv$Pair (cv$Num 0) (cv_genlist_0_lam_Value_IntV_int_a range_len start (cv$Num 0))))
      (cv$Pair st k))
Proof
  simp[cv_stepk_def, cv_apply_val_def, cv_apply_val_range2_def, cv_if_native,
       cv_lt_def, cv_ispair_def, cv_fst_def, cv_snd_def, c2n_def,
       vyperStateTheory.cv_return'_def]
QED

val range_bound_error = EVAL
  ``from_vyperState_exception (Error (RuntimeError "For too long"))``;

Triviality cv_stepk_range_over_bound:
  cv_lt (cv_fst (cv_snd (cv_snd data))) range_len = cv$Num 1 ==>
  cv_stepk (cv$Pair cx (cv$Pair (cv$Pair (cv$Num 5)
      (cv$Pair (cv$Num 0) (cv_genlist_0_lam_Value_IntV_int_a range_len start (cv$Num 0))))
      (cv$Pair st (cv$Pair (cv$Num 25) data)))) =
    cv_apply_exc cx (from_vyperState_exception (Error (RuntimeError "For too long")))
      st (cv_snd (cv_snd (cv_snd (cv_snd data))))
Proof
  Cases_on `range_len` >> simp[cv_lt_def] >> strip_tac >>
  simp[cv_stepk_def, cv_apply_results_def, cv_if_native, cv_range_length,
       vyperValueTheory.cv_compatible_bound_def, cv_ispair_def, cv_fst_def,
       cv_snd_def, c2n_def, cv_lt_def, cv_sub_def,
       vyperStateTheory.cv_check_def, vyperStateTheory.cv_assert'_def, range_bound_error]
QED

Theorem cv_cont_native_eq:
  cv_cont ak =
    cv_if (cv_eq (cv_nextk ak) (cv$Num 58)) (cv$Pair (cv$Num 1) ak)
      (cv_cont (cv_stepk_native ak))
Proof
  CONV_TAC (LAND_CONV (REWR_CONV cv_cont_def)) >>
  simp[cv_if_native, cv_eq_def, c2n_def] >>
  IF_CASES_TAC >> simp[cv_stepk_native_def] >>
  rpt IF_CASES_TAC >> gvs[] >>
  Cases_on `ak` >> gvs[cv_fst_def, cv_snd_def] >>
  rename1 `cv_cont (cv_stepk (cv$Pair cx action_state)) = _` >>
  Cases_on `action_state` >> gvs[cv_fst_def, cv_snd_def] >>
  rename1 `cv_cont (cv_stepk (cv$Pair cx (cv$Pair action state_k))) = _` >>
  Cases_on `action` >> gvs[cv_fst_def, cv_snd_def] >>
  Cases_on `state_k` >> gvs[cv_fst_def, cv_snd_def] >>
  rename1 `cv_fst range_k = cv$Num 31` >>
  Cases_on `range_k` >> gvs[cv_fst_def, cv_snd_def] >>
  rename1 `cv_fst (cv_snd range_fields) = cv$Num 25` >>
  Cases_on `range_fields` >> gvs[cv_fst_def, cv_snd_def] >>
  rename1 `cv_fst for_k = cv$Num 25` >>
  Cases_on `for_k` >> gvs[cv_fst_def, cv_snd_def] >>
  qmatch_goalsub_rename_tac `cv_stepk (cv$Pair _ (cv$Pair (cv$Pair (cv$Num 3) v2)
    (cv$Pair _ (cv$Pair (cv$Num 31) (cv$Pair v1 (cv$Pair (cv$Num 25) data))))))` >>
  Cases_on `vyperInterpreterCV$cv_get_range_limits v1 v2` >>
  gvs[cv_fst_def, cv_snd_def, c2n_def] >>
  rename1 `vyperInterpreterCV$cv_get_range_limits v1 v2 = cv$Pair (cv$Num 0) sizes` >>
  Cases_on `sizes` >> gvs[cv_fst_def, cv_snd_def, c2n_def] >>
  drule_then (fn th => REWRITE_TAC [th]) cv_stepk_range >>
  CONV_TAC (LAND_CONV (REWR_CONV cv_cont_def)) >>
  asm_simp_tac (srw_ss()) [cv_nextk_def, cv_if_native, cv_eq_def, c2n_def,
       cv_ispair_def, cv_snd_def, cv_stepk_range_over_bound]
QED

Definition expr_has_rejection_def:
  expr_has_rejection (Name _ _) = F /\
  expr_has_rejection (Literal _ _) = F /\
  expr_has_rejection (TopLevelName _ _) = F /\
  expr_has_rejection (FlagMember _ _ _) = F /\
  expr_has_rejection (IfExp _ c a b) =
    (expr_has_rejection c \/ expr_has_rejection a \/ expr_has_rejection b) /\
  expr_has_rejection (StructLit _ _ fields) = fields_have_rejection fields /\
  expr_has_rejection (Subscript _ base key) =
    (expr_has_rejection base \/ expr_has_rejection key) /\
  expr_has_rejection (Attribute _ base _) = expr_has_rejection base /\
  expr_has_rejection (Builtin ty blt es) =
    (Builtin ty blt es = rejected_expr \/ exprs_have_rejection es) /\
  expr_has_rejection (TypeBuiltin _ _ _ es) = exprs_have_rejection es /\
  expr_has_rejection (Pop _ target) = target_has_rejection target /\
  expr_has_rejection (Call _ _ es default) =
    (exprs_have_rejection es \/ optional_expr_has_rejection default) /\
  target_has_rejection (NameTarget _) = F /\
  target_has_rejection (TopLevelNameTarget _) = F /\
  target_has_rejection (SubscriptTarget target key) =
    (target_has_rejection target \/ expr_has_rejection key) /\
  target_has_rejection (AttributeTarget target _) = target_has_rejection target /\
  exprs_have_rejection [] = F /\
  exprs_have_rejection (e::es) =
    (expr_has_rejection e \/ exprs_have_rejection es) /\
  optional_expr_has_rejection NONE = F /\
  optional_expr_has_rejection (SOME e) = expr_has_rejection e /\
  fields_have_rejection [] = F /\
  fields_have_rejection ((_,e)::fields) =
    (expr_has_rejection e \/ fields_have_rejection fields)
Termination
  WF_REL_TAC `measure (\x. case x of
      INL e => expr_size e
    | INR (INL target) => base_assignment_target_size target
    | INR (INR (INL es)) => list_size expr_size es
    | INR (INR (INR (INL opt))) => option_size expr_size opt
    | INR (INR (INR (INR fields))) =>
        list_size (pair_size (list_size char_size) expr_size) fields)` >>
  simp[vyperASTTheory.expr_size_def, listTheory.list_size_def,
       basicSizeTheory.pair_size_def, basicSizeTheory.option_size_def]
End

Definition assignment_has_rejection_def:
  assignment_has_rejection (BaseTarget target) =
    target_has_rejection target /\
  assignment_has_rejection (TupleTarget targets) =
    assignments_have_rejection targets /\
  assignments_have_rejection [] = F /\
  assignments_have_rejection (target::targets) =
    (assignment_has_rejection target \/ assignments_have_rejection targets)
Termination
  WF_REL_TAC `measure (\x. case x of
    INL t => assignment_target_size t
  | INR ts => list_size assignment_target_size ts)` >>
  simp[vyperASTTheory.assignment_target_size_def, listTheory.list_size_def]
End

Definition iterator_has_rejection_def:
  iterator_has_rejection (Array e) = expr_has_rejection e /\
  iterator_has_rejection (Range a b) =
    (expr_has_rejection a \/ expr_has_rejection b)
End

Definition assert_has_rejection_def:
  assert_has_rejection AssertBare = F /\
  assert_has_rejection AssertUnreachable = F /\
  assert_has_rejection (AssertReason e) = expr_has_rejection e /\
  assert_has_rejection (AssertCustomError err) =
    exprs_have_rejection (custom_error_exprs err)
End

Definition raise_has_rejection_def:
  raise_has_rejection RaiseBare = F /\
  raise_has_rejection RaiseUnreachable = F /\
  raise_has_rejection (RaiseReason e) = expr_has_rejection e /\
  raise_has_rejection (RaiseCustomError err) =
    exprs_have_rejection (custom_error_exprs err)
End

Definition stmt_has_rejection_def:
  stmt_has_rejection Pass = F /\
  stmt_has_rejection Break = F /\
  stmt_has_rejection Continue = F /\
  stmt_has_rejection (Expr e) = expr_has_rejection e /\
  stmt_has_rejection (Return opt) = optional_expr_has_rejection opt /\
  stmt_has_rejection (AnnAssign _ _ e) = expr_has_rejection e /\
  stmt_has_rejection (Assign target e) =
    (assignment_has_rejection target \/ expr_has_rejection e) /\
  stmt_has_rejection (AugAssign _ target _ e) =
    (target_has_rejection target \/ expr_has_rejection e) /\
  stmt_has_rejection (Append target e) =
    (target_has_rejection target \/ expr_has_rejection e) /\
  stmt_has_rejection (Extend target e) =
    (target_has_rejection target \/ expr_has_rejection e) /\
  stmt_has_rejection (Log _ es) = exprs_have_rejection es /\
  stmt_has_rejection (Assert c reason) =
    (expr_has_rejection c \/ assert_has_rejection reason) /\
  stmt_has_rejection (Raise reason) = raise_has_rejection reason /\
  stmt_has_rejection (If c yes no) =
    (expr_has_rejection c \/ stmts_have_rejection yes \/ stmts_have_rejection no) /\
  stmt_has_rejection (For _ _ iter _ body) =
    (iterator_has_rejection iter \/ stmts_have_rejection body) /\
  stmts_have_rejection [] = F /\
  stmts_have_rejection (s::ss) =
    (stmt_has_rejection s \/ stmts_have_rejection ss)
Termination
  WF_REL_TAC `measure (\x. case x of
    INL s => stmt_size s | INR ss => list_size stmt_size ss)` >>
  simp[vyperASTTheory.stmt_size_def, listTheory.list_size_def]
End

Definition has_rejected_expr_def:
  has_rejected_expr (sources : (num option # toplevel list) list) =
    EXISTS (\(_, tops). EXISTS (\top.
      case top of
      | FunctionDecl _ _ _ _ _ _ defaults _ stmts =>
          exprs_have_rejection defaults \/ stmts_have_rejection stmts
      | VariableDecl _ (Constant e guard) _ _ _ =>
          expr_has_rejection e \/ optional_expr_has_rejection guard
      | _ => F) tops) sources
End

val () = cv_auto_trans expr_has_rejection_def;
val () = cv_auto_trans assignment_has_rejection_def;
val () = cv_auto_trans stmt_has_rejection_def;
val () = cv_auto_trans has_rejected_expr_def;


val entry = prim_mk_const {Thy = "vyperTestNative", Name = "cv_run_test_native"};
val frontend = prim_mk_const
  {Thy = "jsonToVyperCV", Name = "cv_translate_annotated_ast"};
val rejected = prim_mk_const {Thy = "vyperTestEmit", Name = "cv_has_rejected_expr"};
val summary = prim_mk_const
  {Thy = "vyperTestEmit", Name = "cv_test_result_summary"};
val keccak = prim_mk_const {Thy = "keccak", Name = "cv_Keccak_256_w64"};
val parse_code = prim_mk_const {Thy = "vfmCompute", Name = "cv_parse_code"};
val initial_msg_params =
  prim_mk_const {Thy = "vfmCompute", Name = "cv_initial_msg_params"};
val binop = prim_mk_const {Thy = "vyperValueOperation", Name = "cv_evaluate_binop"};
val shift_left = prim_mk_const {Thy = "vyperMisc", Name = "cv_int_shift_left"};
val parse_initial_code = lhs (concl (SPEC_ALL cv_parse_initial_code_def)) |> rator;
val word_ops = ["cv_word_and", "cv_word_or", "cv_word_xor"];
fun cv_prim name = prim_mk_const {Thy = "cv_prim", Name = name};
fun head_of th = fst (strip_comb (lhs (concl (SPEC_ALL th))));
fun has_head constants th = List.exists (aconv (head_of th)) constants;
val omitted = map cv_prim (word_ops @ map (fn name => name ^ "_loop") word_ops);
fun add_equation (th,acc) =
  if has_head omitted th orelse List.exists (aconv (head_of th) o head_of) acc
  then acc else th :: acc;
val equations = List.foldl add_equation []
  (cv_eqs_for entry @ cv_eqs_for frontend @ cv_eqs_for summary @ cv_eqs_for rejected);
val (keccak_equations,after_keccak) =
  List.partition (has_head (map head_of (cv_eqs_for keccak))) equations;
val (parse_equations,runner_equations) =
  List.partition (has_head (map head_of (cv_eqs_for parse_code))) after_keccak;
val exponent = prim_mk_const {Thy = "cv", Name = "cv_exp"};
val () = if List.exists (has_head [exponent]) equations then ()
         else raise Fail "runner no longer emits cv_exp";
val exponent_equation =
  CONV_RULE (RAND_CONV (RAND_CONV (REWR_CONV cv_exp_eq))) cv_exp_native_eq;
val () = print ("Emitting run_test: " ^ Int.toString (length equations) ^
                " CV equations\n");

fun key c = let val {Thy,Name,...} = dest_thy_const c
  in Thy ^ "." ^ Name end;

fun result_type ty =
  case total dom_rng ty of NONE => ty | SOME (_,r) => result_type r;

fun coverage_result c = let
  val err = mk_thy_type {Thy = "vyperValueOperation", Tyop = "error", Args = []}
  val exn = mk_thy_type {Thy = "vyperState", Tyop = "exception", Args = []}
  val continuation =
    mk_thy_type {Thy = "vyperSmallStep", Tyop = "apply_continuation", Args = []}
  val ty = result_type (type_of c)
  fun right_is expected t =
    case total sumSyntax.dest_sum t of
        SOME (_,actual) => actual = expected
      | NONE => false
in
  if ty = continuation then SOME "continuation"
  else if right_is err ty then SOME "error_sum"
  else case total pairSyntax.dest_prod ty of
      SOME (outcome,_) =>
        if right_is exn outcome then SOME "exception_state" else NONE
    | NONE => NONE
end;

fun source_pair (hol,th) = let
  val source = fst (strip_comb hol)
  val cv = fst (strip_comb (cv_rep_cv_tm (concl (UNDISCH_ALL th))))
in
  if is_const source andalso is_const cv andalso
     #Name (dest_thy_const cv) = "cv_" ^ #Name (dest_thy_const source)
  then SOME (cv, source)
  else NONE
end;
fun add_source ((cv,source), names) = let
  val name = case Redblackmap.peek (names, key cv) of
      NONE => source
    | SOME previous => if aconv previous source then source else cv
in
  Redblackmap.insert (names, key cv, name)
end;
val source_names = List.foldl add_source (Redblackmap.mkDict String.compare)
  (List.mapPartial source_pair (cv_memLib.cv_rep_thms ()));
fun source_of cv = Option.getOpt (Redblackmap.peek (source_names, key cv), cv);

val names_out = TextIO.openOut ".emit/RunTestML.names.tsv";
val results_out = TextIO.openOut ".emit/RunTestML.results.tsv";
val () = TextIO.output (names_out, "sml_symbol\tcv_constant\thol_constant\n");
fun register c name = let
  val source = source_of c
  val symbol = "RunTestML." ^ name
in
  ConstMapML.prim_insert (c, (false, "RunTest", name, type_of c));
  TextIO.output (names_out, symbol ^ "\t" ^ key c ^ "\t" ^ key source ^ "\n");
  case coverage_result source of
      SOME kind => TextIO.output (results_out, symbol ^ "\t" ^ kind ^ "\n")
    | NONE => ()
end;

(* Stable distinct SML names also avoid punctuation in record accessor names. *)
fun register_equation (i,th) = let
  val c = head_of th
  val name = if aconv c keccak then #Name (dest_thy_const c)
             else "cvfun" ^ Int.toString i
in
  register c name
end;
val native_replacements =
  [(cv_lookup_native_eq, cv_lookup_path_eq), (cv_insert_native_eq, cv_insert_path_eq),
   (cv_cont_native_eq, REWRITE_RULE [range_bound_error] cv_stepk_native_def)];
val () = List.app register_equation
  (Lib.enumerate 0 (equations @ List.map snd native_replacements));
val () = register parse_initial_code "cv_parse_initial_code";
val () = TextIO.closeOut names_out;
val () = TextIO.closeOut results_out;
val () = List.app (fn (wrapper, _) =>
  if List.exists (has_head [head_of wrapper]) equations then ()
  else raise Fail ("runner no longer emits " ^ key (head_of wrapper))) native_replacements;
fun number c name =
  ConstMapML.prim_insert (c, (false, "num", name, type_of c));
val () = List.app (fn (c,n) => number c n)
  [(``$+ : num -> num -> num``, "add"),
   (``$- : num -> num -> num``, "sub"),
   (``$* : num -> num -> num``, "mul"),
   (``$DIV``, "divide"), (``$MOD``, "modulo"),
   (``$< : num -> num -> bool``, "less"), (``SUC``, "suc")];
val () = number ``native_power_two`` "power_two";
val () = number ``DIV2`` "half";
val () = number ``ODD`` "odd";

val primitives =
  [cv_fst_def, cv_snd_def, cv_ispair_def, c2n_def,
   cv_add_def, cv_sub_def, cv_mul_def, cv_div_def, cv_mod_def,
   cv_eq_def, cv_lt_def];
val normalize = REWRITE_RULE [cv_if_native, GSYM arithmeticTheory.ONE];
val cv_word_lsl_256_eq = Q.SPEC `256` cv_word_lsl_native_eq
  |> PURE_REWRITE_RULE [EVAL ``2 ** 256 : num``];
fun guard_left_shifts th =
  if has_head [binop] th then
    let
      fun guard_int tm = let
        val (_, arg) = boolSyntax.dest_let tm
      in
        if aconv (fst (strip_comb arg)) shift_left
        then (SIMP_CONV std_ss [LET_THM] THENC REWR_CONV cv_int_shift_left_native_eq) tm
        else raise UNCHANGED
      end
      val original = SPEC_ALL th
      val ints = CONV_RULE (RAND_CONV (DEPTH_CONV guard_int)) original
      val words = ONCE_REWRITE_RULE [cv_word_lsl_256_eq] ints
    in
      if aconv (concl original) (concl ints)
      then raise Fail "runner no longer emits the expected integer left shift"
      else if aconv (concl ints) (concl words)
      then raise Fail "runner no longer emits the expected word left shift"
      else words
    end
  else th;
fun cache_initial_parse th =
  if has_head [initial_msg_params] th then
    let val cached = REWRITE_RULE [GSYM cv_parse_initial_code_def] th in
      if aconv (concl th) (concl cached)
      then raise Fail "initial_msg_params no longer starts the parser with an empty map at PC zero"
      else cached
    end
  else th;
(* EmitML's DEFN path builds its nonfix declaration from HOL names, ignoring
   ConstMapML renaming. Print the private equations with its public printer
   instead, so dotted record-accessor names never enter that declaration. *)
fun register_primitive constructor c =
  ConstMapML.prim_insert
    (c, (constructor, "RunTest", #Name (dest_thy_const c), type_of c));
val () = List.app (register_primitive false o head_of)
  (List.concat (map (CONJUNCTS o SPEC_ALL) primitives));
val () = List.app (fn name => register_primitive true
  (prim_mk_const {Thy = "cv", Name = name})) ["Num","Pair"];
val () = List.app (register_primitive false o cv_prim) word_ops;
local
  open HOLPP
  fun token (PrettyString s) = s
    | token (PrettyStringWithWidth (s,_)) = s
    | token _ = ""
in
  (* Match EmitML's numeral block before it is laid out as SML text. *)
  fun typed_numerals (PrettyBlock (indent,consistent,context,parts)) =
    let
      fun descend () =
        PrettyBlock (indent,consistent,context,map typed_numerals parts)
    in
      case parts of
        [left,call,PrettyBreak (0,0),payload,right] =>
          let val s = token payload in
            if token left = "(" andalso token right = ")" andalso
               (token call = "fromString " orelse token call = "numML.fromString ") andalso
               size s > 2 andalso String.isPrefix "\"" s andalso String.isSuffix "\"" s
            then
              let val digits = String.substring (s,1,size s - 2) in
                if CharVector.all Char.isDigit digits
                then add_string ("(" ^ digits ^ " : num)")
                else descend ()
              end
            else descend ()
          end
      | _ => descend ()
    end
    | typed_numerals pretty = pretty
end;

fun print_equations equations = let
  fun native_equations th =
    if has_head [exponent] th then [exponent_equation]
    else
      case List.find (fn (wrapper, _) => has_head [head_of wrapper] th) native_replacements of
        NONE => [th]
      | SOME (wrapper, loop) => [wrapper, loop]
  val chunks = ref []
  val th = !EmitML.reshape_thm_hook
    (LIST_CONJ (map normalize (List.concat (map native_equations equations))))
  val () = PP.prettyPrint (fn s => chunks := s :: !chunks,75)
    (typed_numerals (EmitML.pp_defn_as_ML ["RunTest","num"] (concl th)))
in String.concat (List.rev (!chunks)) end;
val cv_runtime = let
  val source = TextIO.openIn "emit/cvRuntime.sml"
in TextIO.inputAll source before TextIO.closeIn source end;
val () = emitML ".emit" ("RunTest",
  [OPEN ["num"], MLSIG "type num = numML.num",
   DATATYPE `cv = Num num | Pair cv cv`] @
  map (DEFN o normalize) primitives @
  [MLSTRUCT cv_runtime,
   MLSTRUCT (print_equations keccak_equations),
   MLSTRUCT "val cv_Keccak_256_w64 = memoize_keccak cv_Keccak_256_w64",
   MLSTRUCT (print_equations parse_equations),
   MLSTRUCT ("val cv_parse_initial_code = memoize_parsed_code (" ^
             #3 (ConstMapML.apply parse_code) ^ " (Num ZERO) (Num ZERO))"),
   MLSTRUCT (print_equations (map (guard_left_shifts o cache_initial_parse) runner_equations)),
   MLSIG "val run_test : bool -> cv -> cv",
   MLSTRUCT ("fun run_test live = with_parsed_code_cache (with_keccak_cache (" ^
             #3 (ConstMapML.apply entry) ^ " (Num (if live then 1 else 0))))"),
   MLSIG "val translate_annotated_ast : cv -> cv",
   MLSTRUCT ("val translate_annotated_ast = " ^ #3 (ConstMapML.apply frontend)),
   MLSIG "val has_rejected_expr : cv -> bool",
   MLSTRUCT ("fun has_rejected_expr sources = " ^
             #3 (ConstMapML.apply rejected) ^ " sources = Num 1"),
   MLSIG "val test_result_summary : cv -> cv",
   MLSTRUCT ("val test_result_summary = " ^ #3 (ConstMapML.apply summary))]);

(* Derive constructor encoders from the actual registered CV representations.
   In particular, large records must not be encoded by guessing field order. *)
val constructors_out = TextIO.openOut ".emit/JsonConstructors.sml";
fun put s = TextIO.output (constructors_out,s);
fun quoted s = "\"" ^ String.toString s ^ "\"";
fun argument_types ty =
  case total dom_rng ty of NONE => [] | SOME (a,r) => a :: argument_types r;
fun symbolic vars value = let
  val cvs = List.map (fn (i,_) => mk_var ("cvarg" ^ Int.toString i,cvSyntax.cv))
    (Lib.enumerate 0 vars)
  (* cv_rep_for translates variables trivially, before consulting its hypotheses.
     Abstract their from-functions in the resulting kernel-derived encoding. *)
  fun assumption (v,cv) =
    ASSUME (mk_eq (mk_comb (cv_typeLib.from_term_for (type_of v),v),cv))
  val assumptions = ListPair.map assumption (vars,cvs)
  val th = CONV_RULE (cv_rep_cv_tm_conv (PURE_REWRITE_CONV assumptions))
    (cv_rep_for [] value)
  val expr = cv_rep_cv_tm (concl th)
  fun tree tm =
    List.exists (aconv tm) cvs orelse
    (cvSyntax.is_cv_num tm andalso numSyntax.is_numeral (rand tm)) orelse
    (cvSyntax.is_cv_pair tm andalso
     let val (a,b) = cvSyntax.dest_cv_pair tm in tree a andalso tree b end)
  val () = if tree expr then ()
    else raise Fail ("non-constructor CV encoding: " ^ term_to_string expr)
in (cvs,expr) end;
fun encoder (vars,expr) = (
  put ("fn [" ^ String.concatWith "," (map (fst o dest_var) vars) ^ "] => ");
  PP.prettyPrint (fn s => put s,100)
    (typed_numerals (EmitML.pp_term_as_ML ["RunTest"] RIGHT expr));
  put " | _ => raise Fail \"constructor argument count\"");
val constructors = List.filter TypeBase.is_constructor
  (List.concat (map constants
    ["jsonAST","vyperTestRunner","vyperStateCheckpoint","contractABI","vyperAST","extCallOracle"]));
val () = put "structure JsonConstructors = struct\nopen RunTestML\nval nodes = [\n";
val first_node = ref true;
fun emit_constructor c = let
  val tys = argument_types (type_of c)
  val vars = map (fn (i,ty) => mk_var ("arg" ^ Int.toString i,ty))
    (Lib.enumerate 0 tys)
  val () = ignore (cv_typeLib.from_to_thm_for (result_type (type_of c)))
  val encoded = symbolic vars (list_mk_comb (c,vars))
in
  if !first_node then first_node := false else put ",\n";
  put ("(" ^ quoted (key c) ^ ", "); encoder encoded; put ")"
end;
val () = List.app emit_constructor constructors;
val () = put "\n]\nval records = [\n";
val first_record = ref true;
fun emit_record c = let
  val ty = result_type (type_of c)
in if not (TypeBase.is_record_type ty) then () else let
  val fields = TypeBase.fields_of ty
  val vars = map (fn (i,(_,info)) =>
    mk_var ("field" ^ Int.toString i,#ty info)) (Lib.enumerate 0 fields)
  val labels = map #1 fields
  val value = TypeBase.mk_record (ty,ListPair.zip (labels,vars))
  val encoded = symbolic vars value
  val {Thy,Tyop,...} = dest_thy_type ty
in
  if !first_record then first_record := false else put ",\n";
  put ("(" ^ quoted (Thy ^ "." ^ Tyop) ^ ", [" ^
       String.concatWith "," (map quoted labels) ^ "], ");
  encoder encoded; put ")"
end end;
val () = List.app emit_record constructors;
val () = put "\n]\nend\n";
val () = TextIO.closeOut constructors_out;

(* Compile against the portable JSON implementation from the pinned HOL. *)
val () = OS.FileSys.mkDir ".emit/json" handle OS.SysErr _ => ();
val json_files =
  ["JSON.sml","JSONSource.sml","JSONParser.sig","JSONParser.sml",
   "JSONErrors.sig","JSONErrors.sml","JSONUtil.sig","JSONUtil.sml",
   "JSONDecode.sig","JSONDecode.sml"];
fun copy_json name = let
  val source = TextIO.openIn
    (OS.Path.concat (Globals.HOLDIR,"src/portableML/json/" ^ name))
  val content = TextIO.inputAll source
  val () = TextIO.closeIn source
  val dest = TextIO.openOut (".emit/json/" ^ name)
in TextIO.output (dest,content); TextIO.closeOut dest end;
val () = List.app copy_json json_files;
val json_mlb = TextIO.openOut ".emit/json-libs.mlb";
val () = TextIO.output (json_mlb,
  "$(SML_LIB)/basis/basis.mlb\n" ^
  String.concat (map (fn name => "json/" ^ name ^ "\n") json_files));
val () = TextIO.closeOut json_mlb;
