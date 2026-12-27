Theory vyperCheckContractLibTest
Ancestors
  vyperTypeContract evalCompilerSubsetAbiBuiltins vyperABI vyperContext
  vyperTypeSystem vyperTyping vyperValueOperation
Libs
  vyperCheckContractLib cv_transLib

val empty_layouts =
  ``([] : (address # (storage_layout # storage_layout)) list)``
val empty_modules =
  ``([(NONE, [])] : (num option # toplevel list) list)``
val zero_address = ``(0w : address)``

(* AddressV is twenty bytes, like a bytes20 or Bytes[20] value, but Vyper
   converts an address to bytesM (20 <= M <= 32) as an integer, left-padding
   it, while byte strings are right-padded. *)
Theorem address_bytes_conversion_boundary:
  valid_conversion (BaseT AddressT) (BaseT (BytesT bd)) <=>
  ?m. bd = Fixed m /\ 20 <= m /\ m <= 32
Proof
  Cases_on `bd` >> simp[valid_conversion_def]
QED

Theorem address_bytes_left_padded:
  value_has_type (BaseTV AddressT) (BytesV bs) /\ 20 <= m ==>
  evaluate_type_builtin cx Convert (BaseT (BytesT (Fixed m)))
    [BaseT AddressT] [BytesV bs] =
  INL (BytesV (REPLICATE (m - 20) 0w ++ bs))
Proof
  simp[value_has_type_def, evaluate_type_builtin_def,
       evaluate_convert_from_def, listTheory.PAD_LEFT,
       rich_listTheory.REPLICATE_GENLIST]
QED

Theorem address_bytes_values_eval:
  evaluate_type_builtin empty_evaluation_context Convert
    (BaseT (BytesT (Fixed 20))) [BaseT AddressT] [AddressV 1w] =
    INL (BytesV (REPLICATE 19 0w ++ [1w])) /\
  evaluate_type_builtin empty_evaluation_context Convert
    (BaseT (BytesT (Fixed 21))) [BaseT AddressT] [AddressV 1w] =
    INL (BytesV (REPLICATE 20 0w ++ [1w])) /\
  evaluate_type_builtin empty_evaluation_context Convert
    (BaseT (BytesT (Fixed 32))) [BaseT AddressT] [AddressV 0w] =
    INL (BytesV (REPLICATE 32 0w)) /\
  evaluate_type_builtin empty_evaluation_context Convert
    (BaseT (BytesT (Fixed 32))) [BaseT AddressT] [AddressV 1w] =
    INL (BytesV (REPLICATE 31 0w ++ [1w])) /\
  evaluate_type_builtin empty_evaluation_context Convert
    (BaseT (BytesT (Fixed 32))) [BaseT AddressT]
    [AddressV 1461501637330902918203684832716283019655932542975w] =
    INL (BytesV (REPLICATE 12 0w ++ REPLICATE 20 255w)) /\
  (* Byte-string sources of the same twenty bytes are right-padded. *)
  evaluate_type_builtin empty_evaluation_context Convert
    (BaseT (BytesT (Fixed 32))) [BaseT (BytesT (Fixed 20))] [AddressV 1w] =
    INL (BytesV (REPLICATE 19 0w ++ [1w] ++ REPLICATE 12 0w)) /\
  evaluate_type_builtin empty_evaluation_context Convert
    (BaseT (BytesT (Fixed 32))) [BaseT (BytesT (Dynamic 20))] [AddressV 1w] =
    INL (BytesV (REPLICATE 19 0w ++ [1w] ++ REPLICATE 12 0w))
Proof
  EVAL_TAC
QED

Theorem address_bytes_conversion_widths_eval:
  EVERY (λn. valid_conversion (BaseT AddressT) (BaseT (BytesT (Fixed n))) =
             (20 <= n)) (GENLIST SUC 32) /\
  ¬valid_conversion (BaseT AddressT) (BaseT (BytesT (Dynamic 20))) /\
  ¬valid_conversion (BaseT AddressT) (BaseT (BytesT (Dynamic 32)))
Proof
  EVAL_TAC
QED

(* ABI encoding's bound follows the evaluator's singleton wrapping mode.
   The unchanged encode_dynamic fixture has an inner bound of 192 bytes,
   plus its four-byte method id, not a 224-byte outer tuple plus method id. *)
Theorem abi_encode_dynamic_exact_bound:
  type_builtin_result_ok FEMPTY (AbiEncode ensure method_id)
    (BaseT (BytesT (Dynamic n)))
    (TupleT [TupleT [BaseT (StringT 16); BaseT (BytesT (Dynamic 16))]])
    [TupleT [BaseT (StringT 16); BaseT (BytesT (Dynamic 16))]] <=>
  (if ensure then 224 else 192) + abi_encode_method_id_size method_id <= n
Proof
  Cases_on `ensure` >>
  simp[type_builtin_result_ok_def, abi_encode_size_ok_def,
       vyper_abi_size_bound_def, vyper_is_dynamic_def, contractABITheory.ceil32_def]
QED

Theorem abi_encode_dynamic_wrapping_bounds:
  abi_encode_size_ok FEMPTY F
    (TupleT [TupleT [BaseT (StringT 16); BaseT (BytesT (Dynamic 16))]])
    (SOME [222w; 173w; 190w; 239w]) 196 /\
  ¬abi_encode_size_ok FEMPTY T
    (TupleT [TupleT [BaseT (StringT 16); BaseT (BytesT (Dynamic 16))]])
    (SOME [222w; 173w; 190w; 239w]) 196 /\
  abi_encode_size_ok FEMPTY T
    (TupleT [TupleT [BaseT (StringT 16); BaseT (BytesT (Dynamic 16))]])
    (SOME [222w; 173w; 190w; 239w]) 228 /\
  abi_encode_size_ok FEMPTY F
    (TupleT [TupleT [BaseT (StringT 16); BaseT (BytesT (Dynamic 16))]]) NONE 192 /\
  abi_encode_size_ok FEMPTY T
    (TupleT [TupleT [BaseT (StringT 16); BaseT (BytesT (Dynamic 16))]]) NONE 224
Proof
  EVAL_TAC
QED

(* All other target shapes keep their previous bound; no method-id restriction
   is smuggled into the size predicate. Argument validation remains separate. *)
Theorem abi_encode_other_targets_unchanged:
  (!ts. target_ty <> TupleT ts) ==>
  (abi_encode_size_ok tenv ensure target_ty method_id n <=>
   vyper_abi_size_bound tenv target_ty + abi_encode_method_id_size method_id <= n)
Proof
  Cases_on `target_ty` >> simp[abi_encode_size_ok_def]
QED

Theorem abi_encode_nonsingleton_tuples_unchanged:
  LENGTH ts <> 1 ==>
  (abi_encode_size_ok tenv ensure (TupleT ts) method_id n <=>
   vyper_abi_size_bound tenv (TupleT ts) + abi_encode_method_id_size method_id <= n)
Proof
  Cases_on `ts` >> simp[abi_encode_size_ok_def] >>
  strip_tac >> rename1 `rest <> []` >> Cases_on `rest` >> gvs[]
QED

(* Targeted CV translation/check of the changed checker predicate, rather than
   relying solely on its kernel computation path. *)
val () = cv_auto_trans abi_encode_method_id_size_def;
val () = cv_auto_trans abi_encode_size_ok_def;

Theorem abi_encode_dynamic_result_bound_cv:
  type_builtin_result_ok FEMPTY (AbiEncode F (SOME [222w; 173w; 190w; 239w]))
    (BaseT (BytesT (Dynamic 196)))
    (TupleT [TupleT [BaseT (StringT 16); BaseT (BytesT (Dynamic 16))]])
    [TupleT [BaseT (StringT 16); BaseT (BytesT (Dynamic 16))]] /\
  ¬type_builtin_result_ok FEMPTY (AbiEncode T (SOME [222w; 173w; 190w; 239w]))
    (BaseT (BytesT (Dynamic 196)))
    (TupleT [TupleT [BaseT (StringT 16); BaseT (BytesT (Dynamic 16))]])
    [TupleT [BaseT (StringT 16); BaseT (BytesT (Dynamic 16))]]
Proof
  simp[type_builtin_result_ok_def] >> CONV_TAC cv_eval
QED

(* Maximal well-typed dynamic inputs attain the four advertised bounds in the
   evaluator, including both method-id and wrapping choices. *)
Definition abi_encode_wrapping_cases_ok_def:
  abi_encode_wrapping_cases_ok = EVERY (λ(ensure, method_id, n).
    case evaluate_type_builtin empty_evaluation_context (AbiEncode ensure method_id)
      (TupleT [TupleT [BaseT (StringT 16); BaseT (BytesT (Dynamic 16))]])
      [TupleT [BaseT (StringT 16); BaseT (BytesT (Dynamic 16))]]
      [ArrayV (TupleV [StringV "abcdefghijklmnop"; BytesV (REPLICATE 16 1w)])] of
      INL (BytesV bs) => LENGTH bs = n
    | _ => F)
    [(F, NONE, 192); (T, NONE, 224);
     (F, SOME [222w; 173w; 190w; 239w], 196);
     (T, SOME [222w; 173w; 190w; 239w], 228)]
End
val () = cv_auto_trans abi_encode_wrapping_cases_ok_def;

Theorem abi_encode_wrapping_lengths_eval:
  abi_encode_wrapping_cases_ok
Proof
  EVAL_TAC
QED

Theorem abi_encode_wrapping_lengths_cv:
  abi_encode_wrapping_cases_ok
Proof
  CONV_TAC cv_eval
QED

Theorem abi_dynamic_fixture_runtime_checked:
  IS_SOME (check_contract F [] (0w : address)
    [(NONE, task090_abi_dynamic_program)])
Proof
  simp[task090_abi_dynamic_program_def] >>
  CONV_TAC (RAND_CONV vyperCheckContractLib.check_contract_conv) >> simp[]
QED

Theorem abi_dynamic_fixture_deployment_checked:
  IS_SOME (check_contract T [] (0w : address)
    [(NONE, task090_abi_dynamic_program)])
Proof
  simp[task090_abi_dynamic_program_def] >>
  CONV_TAC (RAND_CONV vyperCheckContractLib.check_contract_conv) >> simp[]
QED

fun assert_some th =
  if optionSyntax.is_some (rhs (concl th)) then ()
  else raise Fail "expected successful check_contract result"

(* ecrecover takes v as uint8 or uint256 only; r and s stay uint256 or bytes32. *)
Theorem ecrecover_narrow_argument_rejection_test:
  ~well_typed_builtin_app (BaseT AddressT) ECRecover
    [BaseT (BytesT (Fixed 32)); BaseT (UintT 16); BaseT (UintT 256);
     BaseT (UintT 256)] /\
  ~well_typed_builtin_app (BaseT AddressT) ECRecover
    [BaseT (BytesT (Fixed 32)); BaseT (UintT 256); BaseT (UintT 8);
     BaseT (UintT 256)] /\
  ~well_typed_builtin_app (BaseT AddressT) ECRecover
    [BaseT (BytesT (Fixed 32)); BaseT (UintT 256); BaseT (UintT 256);
     BaseT (UintT 8)]
Proof
  simp[well_typed_builtin_app_def]
QED

fun assert_none th =
  if optionSyntax.is_none (rhs (concl th)) then ()
  else raise Fail "expected rejected check_contract result"

fun check_address_bytes bd in_deploy = let
  val modules =
    ``([(NONE,
         [FunctionDecl External Pure F F "f"
            [("a", BaseT AddressT)] [] (BaseT (BytesT ^bd))
            [Return (SOME
               (TypeBuiltin (BaseT (BytesT ^bd)) Convert
                 (BaseT (BytesT ^bd)) [Name (BaseT AddressT) "a"]))]])]
        : (num option # toplevel list) list)``
in
  vyperCheckContractLib.check_contract_conv
    ``check_contract ^(if in_deploy then T else F) ^empty_layouts
        ^zero_address ^modules``
end

val () = List.app (fn in_deploy =>
  (List.app (fn bd => assert_some (check_address_bytes bd in_deploy))
     [``Fixed 20``, ``Fixed 21``, ``Fixed 32``];
   List.app (fn bd => assert_none (check_address_bytes bd in_deploy))
     [``Fixed 19``, ``Dynamic 20``, ``Dynamic 32``])) [false, true]

(* An immutable is assignable only in the constructor (Vyper's
   "Immutable value cannot be written to", local.py): the runtime check
   rejects a write to it from a nonpayable external function, as an
   assignment or an augmented assignment, and accepts the constructor's
   write with a runtime read.  (A view function would be rejected for its
   mutability whatever the immutable's assignability.) *)
fun immutable_write_modules writes =
  ``[(NONE,
      [VariableDecl Private Immutable "imm" (BaseT (UintT 256)) NONE;
       FunctionDecl Deploy Nonpayable F F "__init__" [] [] NoneT
         [Assign (BaseTarget (TopLevelNameTarget (NONE, "imm")))
            (Literal (BaseT (UintT 256)) (IntL 1))];
       FunctionDecl External Nonpayable F F "f" [] [] (BaseT (UintT 256))
         (^writes ++
          [Return (SOME (TopLevelName (BaseT (UintT 256)) (NONE, "imm")))])])]
    : (num option # toplevel list) list``

fun immutable_write_check in_deploy writes =
  vyperCheckContractLib.check_contract_conv
    ``check_contract ^(if in_deploy then T else F) ^empty_layouts
        ^zero_address ^(immutable_write_modules writes)``

val () = assert_some (immutable_write_check false ``[] : stmt list``)
val () = assert_some (immutable_write_check true ``[] : stmt list``)
val () = assert_none (immutable_write_check false
  ``[Assign (BaseTarget (TopLevelNameTarget (NONE, "imm")))
       (Literal (BaseT (UintT 256)) (IntL 2))]``)
val () = assert_none (immutable_write_check false
  ``[AugAssign (BaseT (UintT 256)) (TopLevelNameTarget (NONE, "imm")) Add
       (Literal (BaseT (UintT 256)) (IntL 3))]``)

(* Basic API and ML-Boolean construction. *)
val empty_check = vyperCheckContractLib.check_contract
  {in_deploy = false, layouts = empty_layouts,
   address = zero_address, modules = empty_modules}
val () = assert_some empty_check

(* Storage layout lookup and public getter artifact construction. *)
val storage_modules =
  ``([(NONE,
       [VariableDecl (Public F) Storage "stored" (BaseT (UintT 256)) (SOME 0);
        FunctionDecl External View F F "read" [] [] (BaseT (UintT 256))
          [Return (SOME
             (TopLevelName (BaseT (UintT 256)) (NONE, "stored")))]])]
      : (num option # toplevel list) list)``
val storage_layouts =
  ``([((0w : address),
       ([((NONE, "stored"), 0)] : storage_layout, [] : storage_layout))]
      : (address # (storage_layout # storage_layout)) list)``
val storage_check = vyperCheckContractLib.check_contract
  {in_deploy = false, layouts = storage_layouts,
   address = zero_address, modules = storage_modules}
val () = assert_some storage_check

(* This requires the checker-specific existential witness conversion, default
   argument typing, string computation, and internal call-graph evaluation. *)
val internal_modules =
  ``([(NONE,
       [FunctionDecl Internal Nonpayable F F "bar"
          [("x", BaseT (UintT 256))]
          [Literal (BaseT (UintT 256)) (IntL 7)]
          (BaseT (UintT 256))
          [Return (SOME (Name (BaseT (UintT 256)) "x"))];
        FunctionDecl External Nonpayable F F "foo" [] []
          (BaseT (UintT 256))
          [Return (SOME
             (Call (BaseT (UintT 256)) (IntCall F (NONE, "bar")) [] NONE))]])]
      : (num option # toplevel list) list)``
val internal_check = vyperCheckContractLib.check_contract
  {in_deploy = false, layouts = empty_layouts,
   address = zero_address, modules = internal_modules}
val () = assert_some internal_check
val call_graph_constant = prim_mk_const
  {Thy = "vyperTypeCallGraph", Name = "contract_call_graph_acyclic"}
val internal_graph_application = mk_comb (call_graph_constant, internal_modules)
val internal_graph_result = vyperCheckContractLib.check_contract_conv
  internal_graph_application
val () = if aconv (lhs (concl internal_graph_result)) internal_graph_application andalso
                aconv (rhs (concl internal_graph_result)) T then ()
         else raise Fail "acyclic internal-call graph was rejected"

(* Compiler-generated integer conversions require valid_conversion to compute. *)
val conversion_modules =
  ``([(NONE,
       [FunctionDecl External Pure F F "widen"
          [("x", BaseT (UintT 8))] [] (BaseT (UintT 256))
          [Return (SOME
             (TypeBuiltin (BaseT (UintT 256)) Convert
               (BaseT (UintT 256))
               [Name (BaseT (UintT 8)) "x"]))]])]
      : (num option # toplevel list) list)``
val conversion_check = vyperCheckContractLib.check_contract
  {in_deploy = false, layouts = empty_layouts,
   address = zero_address, modules = conversion_modules}
val () = assert_some conversion_check

(* len() requires sized-type classification to compute. Like Vyper, it takes
   String, Bytes and DynArray, but not fixed-size arrays or bytesM. *)
fun len_check ty = vyperCheckContractLib.check_contract_conv
  (vyperCheckContractLib.mk_check_contract
  {in_deploy = false, layouts = empty_layouts, address = zero_address,
   modules =
     ``([(NONE,
          [FunctionDecl External Pure F F "len_of" [("xs", ^ty)] []
             (BaseT (UintT 256))
             [Return (SOME
                (Builtin (BaseT (UintT 256)) Len [Name ^ty "xs"]))]])]
         : (num option # toplevel list) list)``})
val () = app (assert_some o len_check)
  [``ArrayT (BaseT AddressT) (Dynamic 4)``, ``BaseT (StringT 10)``,
   ``BaseT (BytesT (Dynamic 10))``]
val () = app (assert_none o len_check)
  [``ArrayT (BaseT AddressT) (Fixed 4)``, ``BaseT (BytesT (Fixed 32))``]

(* The conversion itself computes rejection to NONE. The success-only API must
   fail closed on that result. *)
val recursive_modules =
  ``([(NONE,
       [FunctionDecl Internal Nonpayable F F "loop" [] []
          (BaseT (UintT 256))
          [Return (SOME
             (Call (BaseT (UintT 256)) (IntCall F (NONE, "loop")) [] NONE))]])]
      : (num option # toplevel list) list)``
val recursive_application = vyperCheckContractLib.mk_check_contract
  {in_deploy = false, layouts = empty_layouts,
   address = zero_address, modules = recursive_modules}
val recursive_check =
  vyperCheckContractLib.check_contract_conv recursive_application
val () = assert_none recursive_check

(* The specialized call-graph conversion also proves longer cycles directly. *)
val two_cycle_modules =
  ``([(NONE,
       [FunctionDecl Internal Nonpayable F F "left" [] [] NoneT
          [Expr (Call NoneT (IntCall F (NONE, "right")) [] NONE)];
        FunctionDecl Internal Nonpayable F F "right" [] [] NoneT
          [Expr (Call NoneT (IntCall F (NONE, "left")) [] NONE)]])]
      : (num option # toplevel list) list)``
val two_cycle_application = mk_comb (call_graph_constant, two_cycle_modules)
val two_cycle_result = vyperCheckContractLib.check_contract_conv
  two_cycle_application
val () = if aconv (lhs (concl two_cycle_result)) two_cycle_application andalso
                aconv (rhs (concl two_cycle_result)) F then ()
         else raise Fail "two-node call cycle was not rejected"

fun fails thunk = ((thunk (); false) handle _ => true)
val () =
  if fails (fn () => ignore (vyperCheckContractLib.check_contract
       {in_deploy = false, layouts = empty_layouts,
        address = zero_address, modules = recursive_modules})) then ()
  else raise Fail "success API accepted a rejected contract"

(* Open inputs are rejected before conversion. *)
val () =
  if fails (fn () => ignore (vyperCheckContractLib.mk_check_contract
       {in_deploy = false, layouts = empty_layouts,
        address = mk_var ("address", type_of zero_address),
        modules = empty_modules})) then ()
  else raise Fail "open checker input was accepted"

(* The exported compset is cached and sealed, while copy permits functional
   caller extension without changing the library instance. *)
val checker_copy =
  vyperCheckContractLib.check_contract_compset |> computeLib.copy
val copied_empty_check = computeLib.CBV_CONV checker_copy
  (vyperCheckContractLib.mk_check_contract
    {in_deploy = false, layouts = empty_layouts,
     address = zero_address, modules = empty_modules})
val () = assert_some copied_empty_check

(* Closed list computations exercise the checker-local list fragment directly. *)
fun timed_checker_conv label tm = let
  val timer = Timer.startRealTimer ()
  val theorem = computeLib.CBV_CONV
    vyperCheckContractLib.check_contract_compset tm
  val elapsed = Time.toReal (Timer.checkRealTimer timer)
  val () = print (label ^ " duration=" ^ Real.toString elapsed ^ "s\n")
in
  (theorem, elapsed)
end

fun assert_closed_result input expected theorem = let
  val () = if null (hyp theorem) then ()
    else raise Fail "checker conversion theorem has assumptions"
  val (actual_input, actual_result) = dest_eq (concl theorem)
in
  if aconv actual_input input andalso aconv actual_result expected then ()
  else raise Fail "unexpected checker conversion result"
end

val all_distinct_input = ``ALL_DISTINCT [NONE : num option]``
val (all_distinct_result, _) =
  timed_checker_conv "ALL_DISTINCT singleton" all_distinct_input
val () = assert_closed_result all_distinct_input ``T`` all_distinct_result

val endpoint_ty = ``:num option # string``
fun mk_endpoint i = pairSyntax.mk_pair
  (optionSyntax.mk_some (numSyntax.mk_numeral (Arbnum.fromInt i)),
   stringSyntax.fromMLstring ("function_" ^ Int.toString i))
fun endpoint_indices start count = List.tabulate (count, fn i => start + i)
fun mk_endpoint_indices indices =
  listSyntax.mk_list (map mk_endpoint indices, endpoint_ty)
fun mk_endpoint_list count =
  mk_endpoint_indices (List.tabulate (count, fn i => i mod 35))
fun mk_nub_input count =
  mk_comb
    (Term.inst [alpha |-> endpoint_ty] ``list$nub``, mk_endpoint_list count)

val nub_40_input = mk_nub_input 40
val expected_nub_40 =
  mk_endpoint_indices (endpoint_indices 5 30 @ endpoint_indices 0 5)
val (nub_40_result, nub_40_elapsed) =
  timed_checker_conv "nub 40 endpoints" nub_40_input
val () = assert_closed_result nub_40_input expected_nub_40 nub_40_result

val nub_80_input = mk_nub_input 80
val expected_nub_80 =
  mk_endpoint_indices (endpoint_indices 10 25 @ endpoint_indices 0 10)
val (nub_80_result, nub_80_elapsed) =
  timed_checker_conv "nub 80 endpoints" nub_80_input
val () = assert_closed_result nub_80_input expected_nub_80 nub_80_result

val set_membership_input = ``(1 : num) IN {1; 2}``
val (set_membership_result, _) =
  timed_checker_conv "predicate-set membership" set_membership_input
val () = assert_closed_result set_membership_input ``T`` set_membership_result

(* The compset leaves INSERT chains undeduplicated, so FDOM of a map with a
   re-inserted key keeps the duplicate; membership must still decide. *)
val reinserted_fdom = ``FDOM (FEMPTY |+ ("x", 1n) |+ ("y", 2n) |+ ("x", 3n))``
val fresh_input = ``"z" NOTIN ^reinserted_fdom``
val (fresh_result, _) =
  timed_checker_conv "fresh key, re-inserted domain" fresh_input
val () = assert_closed_result fresh_input ``T`` fresh_result
val stale_input = ``"x" NOTIN ^reinserted_fdom``
val (stale_result, _) =
  timed_checker_conv "declared key, re-inserted domain" stale_input
val () = assert_closed_result stale_input ``F`` stale_result

(* One contract per builtin and type-builtin constructor, per account item,
   and per raw_create argument shape, each returning the builtin's result from
   an external function. The checker must decide each one; an unevaluated
   result means checker_defs lacks an auxiliary definition of that
   constructor's typing rule. *)
fun builtin_modules mutability params ret_ty result =
  ``[(NONE,
      [FunctionDecl External ^mutability F F "f" ^params ([] : expr list)
         ^ret_ty [Return (SOME ^result)]])]
    : (num option # toplevel list) list``

val no_params = ``[] : (string # type) list``
val u256_params = ``[("a", BaseT (UintT 256)); ("b", BaseT (UintT 256))]``
val u256x3_params =
  ``[("a", BaseT (UintT 256)); ("b", BaseT (UintT 256));
     ("c", BaseT (UintT 256))]``
val address_params = ``[("a", BaseT AddressT)]``
val bytes10_params = ``[("b", BaseT (BytesT (Dynamic 10)))]``
val point_ty = ``ArrayT (BaseT (UintT 256)) (Fixed 2)``

val builtin_cases = [
  ("Len", ``Pure``, bytes10_params, ``BaseT (UintT 256)``,
   ``Builtin (BaseT (UintT 256)) Len [Name (BaseT (BytesT (Dynamic 10))) "b"]``),
  ("CalldataLen", ``View``, no_params, ``BaseT (UintT 256)``,
   ``Builtin (BaseT (UintT 256)) CalldataLen []``),
  ("CalldataSlice", ``View``, no_params, ``BaseT (BytesT (Dynamic 4))``,
   ``Builtin (BaseT (BytesT (Dynamic 4))) (CalldataSlice 4)
       [Literal (BaseT (UintT 256)) (IntL 0)]``),
  ("Not", ``Pure``, ``[("x", BaseT BoolT)]``, ``BaseT BoolT``,
   ``Builtin (BaseT BoolT) Not [Name (BaseT BoolT) "x"]``),
  ("Neg", ``Pure``, ``[("x", BaseT (IntT 256))]``, ``BaseT (IntT 256)``,
   ``Builtin (BaseT (IntT 256)) Neg [Name (BaseT (IntT 256)) "x"]``),
  ("Abs", ``Pure``, ``[("x", BaseT (IntT 256))]``, ``BaseT (IntT 256)``,
   ``Builtin (BaseT (IntT 256)) Abs [Name (BaseT (IntT 256)) "x"]``),
  ("Keccak256", ``Pure``, bytes10_params, ``BaseT (BytesT (Fixed 32))``,
   ``Builtin (BaseT (BytesT (Fixed 32))) Keccak256
       [Name (BaseT (BytesT (Dynamic 10))) "b"]``),
  ("Sha256", ``Pure``, bytes10_params, ``BaseT (BytesT (Fixed 32))``,
   ``Builtin (BaseT (BytesT (Fixed 32))) Sha256
       [Name (BaseT (BytesT (Dynamic 10))) "b"]``),
  ("AsWeiValue", ``Pure``, ``[("x", BaseT (UintT 256))]``, ``BaseT (UintT 256)``,
   ``Builtin (BaseT (UintT 256)) (AsWeiValue Gwei) [Name (BaseT (UintT 256)) "x"]``),
  ("Concat", ``Pure``,
   ``[("a", BaseT (BytesT (Dynamic 4))); ("b", BaseT (BytesT (Dynamic 6)))]``,
   ``BaseT (BytesT (Dynamic 10))``,
   ``Builtin (BaseT (BytesT (Dynamic 10))) (Concat 10)
       [Name (BaseT (BytesT (Dynamic 4))) "a";
        Name (BaseT (BytesT (Dynamic 6))) "b"]``),
  ("Slice", ``Pure``, bytes10_params, ``BaseT (BytesT (Dynamic 2))``,
   ``Builtin (BaseT (BytesT (Dynamic 2))) (Slice 2)
       [Name (BaseT (BytesT (Dynamic 10))) "b";
        Literal (BaseT (UintT 256)) (IntL 1);
        Literal (BaseT (UintT 256)) (IntL 2)]``),
  ("Uint2Str", ``Pure``, ``[("x", BaseT (UintT 256))]``, ``BaseT (StringT 78)``,
   ``Builtin (BaseT (StringT 78)) (Uint2Str 78) [Name (BaseT (UintT 256)) "x"]``),
  ("MakeArray array", ``Pure``, ``[("x", BaseT (UintT 256))]``, point_ty,
   ``Builtin ^point_ty (MakeArray (SOME (BaseT (UintT 256))) (Fixed 2))
       [Name (BaseT (UintT 256)) "x"; Literal (BaseT (UintT 256)) (IntL 2)]``),
  ("MakeArray tuple", ``Pure``, ``[("x", BaseT (UintT 256))]``,
   ``TupleT [BaseT (UintT 256); BaseT BoolT]``,
   ``Builtin (TupleT [BaseT (UintT 256); BaseT BoolT]) (MakeArray NONE (Fixed 2))
       [Name (BaseT (UintT 256)) "x"; Literal (BaseT BoolT) (BoolL T)]``),
  ("Ceil", ``Pure``, ``[("x", BaseT DecimalT)]``, ``BaseT (IntT 256)``,
   ``Builtin (BaseT (IntT 256)) Ceil [Name (BaseT DecimalT) "x"]``),
  ("Floor", ``Pure``, ``[("x", BaseT DecimalT)]``, ``BaseT (IntT 256)``,
   ``Builtin (BaseT (IntT 256)) Floor [Name (BaseT DecimalT) "x"]``),
  ("AddMod", ``Pure``, u256x3_params, ``BaseT (UintT 256)``,
   ``Builtin (BaseT (UintT 256)) AddMod
       [Name (BaseT (UintT 256)) "a"; Name (BaseT (UintT 256)) "b";
        Name (BaseT (UintT 256)) "c"]``),
  ("MulMod", ``Pure``, u256x3_params, ``BaseT (UintT 256)``,
   ``Builtin (BaseT (UintT 256)) MulMod
       [Name (BaseT (UintT 256)) "a"; Name (BaseT (UintT 256)) "b";
        Name (BaseT (UintT 256)) "c"]``),
  ("Bop", ``Pure``, u256_params, ``BaseT (UintT 256)``,
   ``Builtin (BaseT (UintT 256)) (Bop Add)
       [Name (BaseT (UintT 256)) "a"; Name (BaseT (UintT 256)) "b"]``),
  ("BlockHash", ``View``, no_params, ``BaseT (BytesT (Fixed 32))``,
   ``Builtin (BaseT (BytesT (Fixed 32))) BlockHash
       [Builtin (BaseT (UintT 256)) (Bop Sub)
          [Builtin (BaseT (UintT 256)) (Env BlockNumber) [];
           Literal (BaseT (UintT 256)) (IntL 1)]]``),
  ("BlobHash", ``View``, no_params, ``BaseT (BytesT (Fixed 32))``,
   ``Builtin (BaseT (BytesT (Fixed 32))) BlobHash
       [Literal (BaseT (UintT 256)) (IntL 0)]``),
  ("Env", ``View``, no_params, ``BaseT AddressT``,
   ``Builtin (BaseT AddressT) (Env Sender) []``),
  ("Acc Balance", ``View``, address_params, ``BaseT (UintT 256)``,
   ``Builtin (BaseT (UintT 256)) (Acc Balance) [Name (BaseT AddressT) "a"]``),
  ("Acc Codehash", ``View``, address_params, ``BaseT (BytesT (Fixed 32))``,
   ``Builtin (BaseT (BytesT (Fixed 32))) (Acc Codehash)
       [Name (BaseT AddressT) "a"]``),
  ("Acc Codesize", ``View``, address_params, ``BaseT (UintT 256)``,
   ``Builtin (BaseT (UintT 256)) (Acc Codesize) [Name (BaseT AddressT) "a"]``),
  ("Acc IsContract", ``View``, address_params, ``BaseT BoolT``,
   ``Builtin (BaseT BoolT) (Acc IsContract) [Name (BaseT AddressT) "a"]``),
  ("Acc Code", ``View``, address_params, ``BaseT (BytesT (Dynamic 10))``,
   ``Builtin (BaseT (BytesT (Dynamic 10))) (Slice 10)
       [Builtin (BaseT (BytesT (Dynamic 24576))) (Acc Code)
          [Name (BaseT AddressT) "a"];
        Literal (BaseT (UintT 256)) (IntL 0);
        Literal (BaseT (UintT 256)) (IntL 10)]``),
  ("MethodId", ``Pure``, no_params, ``BaseT (BytesT (Dynamic 4))``,
   ``Builtin (BaseT (BytesT (Dynamic 4))) MethodId
       [Literal (BaseT (StringT 3)) (StringL "g()")]``),
  ("ECRecover", ``View``,
   ``[("h", BaseT (BytesT (Fixed 32))); ("v", BaseT (UintT 256));
      ("r", BaseT (UintT 256)); ("s", BaseT (UintT 256))]``,
   ``BaseT AddressT``,
   ``Builtin (BaseT AddressT) ECRecover
       [Name (BaseT (BytesT (Fixed 32))) "h"; Name (BaseT (UintT 256)) "v";
        Name (BaseT (UintT 256)) "r"; Name (BaseT (UintT 256)) "s"]``),
  ("ECRecover uint8 v", ``Pure``,
   ``[("h", BaseT (BytesT (Fixed 32))); ("v", BaseT (UintT 8));
      ("r", BaseT (BytesT (Fixed 32))); ("s", BaseT (BytesT (Fixed 32)))]``,
   ``BaseT AddressT``,
   ``Builtin (BaseT AddressT) ECRecover
       [Name (BaseT (BytesT (Fixed 32))) "h"; Name (BaseT (UintT 8)) "v";
        Name (BaseT (BytesT (Fixed 32))) "r"; Name (BaseT (BytesT (Fixed 32))) "s"]``),
  ("ECAdd", ``View``, ``[("a", ^point_ty); ("b", ^point_ty)]``, point_ty,
   ``Builtin ^point_ty ECAdd [Name ^point_ty "a"; Name ^point_ty "b"]``),
  ("ECMul", ``View``, ``[("a", ^point_ty); ("s", BaseT (UintT 256))]``, point_ty,
   ``Builtin ^point_ty ECMul [Name ^point_ty "a"; Name (BaseT (UintT 256)) "s"]``),
  ("PowMod256", ``Pure``, u256_params, ``BaseT (UintT 256)``,
   ``Builtin (BaseT (UintT 256)) PowMod256
       [Name (BaseT (UintT 256)) "a"; Name (BaseT (UintT 256)) "b"]``),
  ("Empty", ``Pure``, no_params, ``BaseT (UintT 256)``,
   ``TypeBuiltin (BaseT (UintT 256)) Empty (BaseT (UintT 256)) []``),
  ("MaxValue", ``Pure``, no_params, ``BaseT (UintT 256)``,
   ``TypeBuiltin (BaseT (UintT 256)) MaxValue (BaseT (UintT 256)) []``),
  ("MinValue", ``Pure``, no_params, ``BaseT (IntT 128)``,
   ``TypeBuiltin (BaseT (IntT 128)) MinValue (BaseT (IntT 128)) []``),
  ("Epsilon", ``Pure``, no_params, ``BaseT DecimalT``,
   ``TypeBuiltin (BaseT DecimalT) Epsilon (BaseT DecimalT) []``),
  ("Convert", ``Pure``, ``[("x", BaseT (UintT 8))]``, ``BaseT (UintT 256)``,
   ``TypeBuiltin (BaseT (UintT 256)) Convert (BaseT (UintT 256))
       [Name (BaseT (UintT 8)) "x"]``),
  ("Extract32", ``Pure``, ``[("b", BaseT (BytesT (Dynamic 64)))]``,
   ``BaseT (BytesT (Fixed 32))``,
   ``TypeBuiltin (BaseT (BytesT (Fixed 32))) Extract32 (BaseT (BytesT (Fixed 32)))
       [Name (BaseT (BytesT (Dynamic 64))) "b";
        Literal (BaseT (UintT 256)) (IntL 0)]``),
  ("AbiEncode", ``Pure``, ``[("x", BaseT (UintT 256))]``,
   ``BaseT (BytesT (Dynamic 64))``,
   ``TypeBuiltin (BaseT (BytesT (Dynamic 64))) (AbiEncode F NONE)
       (TupleT [BaseT (UintT 256)]) [Name (BaseT (UintT 256)) "x"]``),
  ("AbiDecode", ``Pure``, ``[("b", BaseT (BytesT (Dynamic 32)))]``,
   ``BaseT (UintT 256)``,
   ``TypeBuiltin (BaseT (UintT 256)) (AbiDecode F) (BaseT (UintT 256))
       [Name (BaseT (BytesT (Dynamic 32))) "b"]``),
  ("RawCreate", ``Nonpayable``, ``[("b", BaseT (BytesT (Dynamic 100)))]``,
   ``BaseT AddressT``,
   ``Call (BaseT AddressT) (CreateTarget RawCreate F T [])
       [Name (BaseT (BytesT (Dynamic 100))) "b";
        Literal (BaseT (UintT 256)) (IntL 0)] NONE``),
  ("RawCreate salt", ``Nonpayable``,
   ``[("b", BaseT (BytesT (Dynamic 100))); ("s", BaseT (BytesT (Fixed 32)))]``,
   ``BaseT AddressT``,
   ``Call (BaseT AddressT) (CreateTarget RawCreate T T [])
       [Name (BaseT (BytesT (Dynamic 100))) "b";
        Literal (BaseT (UintT 256)) (IntL 0);
        Name (BaseT (BytesT (Fixed 32))) "s"] NONE``),
  ("RawCreate ctor args and salt", ``Nonpayable``,
   ``[("b", BaseT (BytesT (Dynamic 100))); ("a", BaseT (UintT 256));
      ("s", BaseT (BytesT (Fixed 32)))]``,
   ``BaseT AddressT``,
   ``Call (BaseT AddressT) (CreateTarget RawCreate T T [])
       [Name (BaseT (BytesT (Dynamic 100))) "b";
        Literal (BaseT (UintT 256)) (IntL 0);
        Name (BaseT (UintT 256)) "a";
        Name (BaseT (BytesT (Fixed 32))) "s"] NONE``)]

fun check_accepts label in_deploy layouts modules =
  ignore (vyperCheckContractLib.check_contract
    {in_deploy = in_deploy, layouts = layouts,
     address = zero_address, modules = modules})
  handle e => raise Fail (label ^ ": " ^ General.exnMessage e)

val () = List.app (fn (label, mutability, params, ret_ty, result) =>
    check_accepts label false empty_layouts
      (builtin_modules mutability params ret_ty result))
  builtin_cases

(* Minimum bounds observed at VYPER_PIN, functions.py:Uint2Str.fetch_call_return.
   The annotated call takes the wider return type when its context widens it. *)
val uint2str_widths =
  [(8,3), (16,5), (24,8), (32,10), (40,13), (48,15), (56,17), (64,20),
   (72,22), (80,25), (88,27), (96,29), (104,32), (112,34), (120,37),
   (128,39), (136,41), (144,44), (152,46), (160,49), (168,51), (176,53),
   (184,56), (192,58), (200,61), (208,63), (216,66), (224,68), (232,70),
   (240,73), (248,75), (256,78)]

fun check_uint2str_width bits bound = let
  val k = numSyntax.term_of_int bits
  val n = numSyntax.term_of_int bound
  val modules = builtin_modules ``Pure`` ``[("x", BaseT (UintT ^k))]``
    ``BaseT (StringT ^n)``
    ``Builtin (BaseT (StringT ^n)) (Uint2Str ^n)
        [Name (BaseT (UintT ^k)) "x"]``
in
  vyperCheckContractLib.check_contract_conv
    ``check_contract F ^empty_layouts ^zero_address ^modules``
end

val () = List.app (fn (bits, digits) =>
  (assert_some (check_uint2str_width bits digits);
   assert_some (check_uint2str_width bits (digits + 7));
   assert_none (check_uint2str_width bits (digits - 1)))) uint2str_widths

(* Pinned Venom bytecode executed in Py-EVM returns these strings at zero
   and the largest input, both at the minimum and widened bounds. *)
Theorem uint2str_narrow_values:
  evaluate_builtin cx acc (BaseT (StringT 3)) (Uint2Str 3)
    [BaseT (UintT 8)] [IntV 0] = INL (StringV "0") /\
  evaluate_builtin cx acc (BaseT (StringT 3)) (Uint2Str 3)
    [BaseT (UintT 8)] [IntV 255] = INL (StringV "255") /\
  evaluate_builtin cx acc (BaseT (StringT 10)) (Uint2Str 10)
    [BaseT (UintT 8)] [IntV 255] = INL (StringV "255") /\
  evaluate_builtin cx acc (BaseT (StringT 10)) (Uint2Str 10)
    [BaseT (UintT 32)] [IntV 4294967295] = INL (StringV "4294967295") /\
  evaluate_builtin cx acc (BaseT (StringT 20)) (Uint2Str 20)
    [BaseT (UintT 64)] [IntV 18446744073709551615] =
      INL (StringV "18446744073709551615") /\
  evaluate_builtin cx acc (BaseT (StringT 78)) (Uint2Str 78)
    [BaseT (UintT 256)] [IntV (2 ** 256 - 1)] =
      INL (StringV "115792089237316195423570985008687907853269984665640564039457584007913129639935")
Proof
  EVAL_TAC
QED

(* An interface value has type address, so `i.address` on an interface
   parameter i is Acc Address applied to an address-typed name. *)
val () = check_accepts "Acc Address" false empty_layouts
  ``[(NONE,
      [FunctionDecl External Pure F F "f" [("i", BaseT AddressT)]
         ([] : expr list) (BaseT AddressT)
         [Return (SOME
            (Builtin (BaseT AddressT) (Acc Address)
               [Name (BaseT AddressT) "i"]))]])]
    : (num option # toplevel list) list``

(* Account items in __init__ are typed only in deployment mode. *)
val () = check_accepts "Acc Balance in __init__" true storage_layouts
  ``[(NONE,
      [VariableDecl Private Storage "stored" (BaseT (UintT 256)) (SOME 0);
       FunctionDecl Deploy Payable F F "__init__" [] [] NoneT
         [Assign (BaseTarget (TopLevelNameTarget (NONE, "stored")))
            (Builtin (BaseT (UintT 256)) (Acc Balance)
               [Builtin (BaseT AddressT) (Env SelfAddr) []])]])]
    : (num option # toplevel list) list``

(* Nested HashMap reads keyed by internal calls: typing the inner subscript
   looks up the call's signature inside the outer subscript's place type. *)
val nested_map_layouts =
  ``([((0w : address),
       ([((NONE, "m"), 0); ((NONE, "c"), 1)] : storage_layout,
        [] : storage_layout))]
      : (address # (storage_layout # storage_layout)) list)``
val nested_map_modules =
  ``[(NONE,
      [HashMapDecl Private F "m" (BaseT (UintT 256))
         (HashMapT (BaseT (UintT 256)) (Type (BaseT (UintT 256)))) (SOME 0);
       VariableDecl Private Storage "c" (BaseT (UintT 256)) (SOME 1);
       FunctionDecl Internal Nonpayable F F "g" [] [] (BaseT (UintT 256))
         [AugAssign (BaseT (UintT 256)) (TopLevelNameTarget (NONE, "c")) Add
            (Literal (BaseT (UintT 256)) (IntL 1));
          Return (SOME (TopLevelName (BaseT (UintT 256)) (NONE, "c")))];
       FunctionDecl External Nonpayable F F "f" [] [] (BaseT (UintT 256))
         [AnnAssign "x" (BaseT (UintT 256))
            (Subscript (BaseT (UintT 256))
               (Subscript NoneT (TopLevelName NoneT (NONE, "m"))
                  (Call (BaseT (UintT 256)) (IntCall F (NONE, "g")) [] NONE))
               (Literal (BaseT (UintT 256)) (IntL 1)));
          Return (SOME (Name (BaseT (UintT 256)) "x"))]])]
    : (num option # toplevel list) list``
val () = check_accepts "nested map read, runtime" false nested_map_layouts
  nested_map_modules
val () = check_accepts "nested map read, deployment" true nested_map_layouts
  nested_map_modules

val nested_map_both_keys_modules =
  ``[(NONE,
      [HashMapDecl Private F "m" (BaseT (UintT 256))
         (HashMapT (BaseT (UintT 256)) (Type (BaseT (UintT 256)))) (SOME 0);
       VariableDecl Private Storage "c" (BaseT (UintT 256)) (SOME 1);
       FunctionDecl Internal Nonpayable F F "g" [] [] (BaseT (UintT 256))
         [AugAssign (BaseT (UintT 256)) (TopLevelNameTarget (NONE, "c")) Add
            (Literal (BaseT (UintT 256)) (IntL 1));
          Return (SOME (TopLevelName (BaseT (UintT 256)) (NONE, "c")))];
       FunctionDecl External Nonpayable F F "f" [] [] (BaseT (UintT 256))
         [AnnAssign "x" (BaseT (UintT 256))
            (Subscript (BaseT (UintT 256))
               (Subscript NoneT (TopLevelName NoneT (NONE, "m"))
                  (Call (BaseT (UintT 256)) (IntCall F (NONE, "g")) [] NONE))
               (Call (BaseT (UintT 256)) (IntCall F (NONE, "g")) [] NONE));
          Return (SOME (Name (BaseT (UintT 256)) "x"))]])]
    : (num option # toplevel list) list``
val () = check_accepts "nested map read, calls in both keys" false
  nested_map_layouts nested_map_both_keys_modules

(* Constant initializers are folded at check time, as Vyper folds them at
   compile time: an initializer that fails to evaluate is rejected, and so is
   a forward reference, which the deployment fold's declaration order cannot
   evaluate. *)
val u256 = ``BaseT (UintT 256)``
fun const_lit n = ``Literal ^u256 (IntL ^(intSyntax.term_of_int (Arbint.fromInt n)))``
fun const_bop bop a b = ``Builtin ^u256 (Bop ^bop) [^a; ^b]``
fun const_name id =
  ``TopLevelName ^u256 (NONE, ^(stringSyntax.fromMLstring id))``
fun const_decl id e =
  ``VariableDecl Private (Constant ^e NONE) ^(stringSyntax.fromMLstring id) ^u256 NONE``
fun check_constants decls =
  vyperCheckContractLib.check_contract_conv
    ``check_contract F ^empty_layouts ^zero_address
        [(NONE, ^(listSyntax.mk_list (decls, ``:toplevel``)))]``
val max_u256 = ``TypeBuiltin ^u256 MaxValue ^u256 []``

val () = assert_some (check_constants
  [const_decl "A" (const_lit 1),
   const_decl "B" (const_bop ``vyperAST$Add`` (const_name "A") (const_lit 2)),
   const_decl "C" (const_bop ``vyperAST$Sub`` max_u256 (const_name "B"))])
val () = List.app (assert_none o check_constants)
  [[const_decl "X" (const_bop ``vyperAST$Div`` (const_lit 1) (const_lit 0))],
   [const_decl "X" (const_bop ``vyperAST$Sub`` (const_lit 0) (const_lit 1))],
   [const_decl "X" (const_bop ``vyperAST$Add`` max_u256 (const_lit 1))],
   [const_decl "B" (const_bop ``vyperAST$Add`` (const_name "A") (const_lit 1)),
    const_decl "A" (const_lit 1)]]


(* Every operation a constant initializer can use evaluates, rather than
   leaving check_contract stuck. *)
fun tdecl ty id e =
  ``VariableDecl Private (Constant ^e NONE) ^(stringSyntax.fromMLstring id) ^ty NONE``
fun tbop ty bop a b = ``Builtin ^ty (Bop ^bop) [^a; ^b]``
fun tname ty id = ``TopLevelName ^ty (NONE, ^(stringSyntax.fromMLstring id))``
val flag_ty = ``FlagT (NONE,"F")``
val flag_decl = ``FlagDecl "F" ["A";"B"]``
val second_flag_member = ``FlagMember ^flag_ty (NONE,"F") "B"``
val () = assert_some (check_constants
  [flag_decl, tdecl flag_ty "X" second_flag_member])
val () =
  if aconv (rhs (concl (EVAL
      ``constant_value [(NONE,[^flag_decl])] [] ^second_flag_member``)))
      ``SOME (FlagV 2)`` then ()
  else raise Fail "the second flag member must fold to bit 1"
val dec = ``BaseT DecimalT``
val b32 = ``BaseT (BytesT (Fixed 32))``
fun dlit n =
  ``Literal ^dec (DecimalL ^(intSyntax.term_of_int (Arbint.fromString n)))``
fun int_const bop a b = [const_decl "X" (const_bop bop (const_lit a) (const_lit b))]
fun dec_const bop =
  [tdecl dec "X" (tbop dec bop (dlit "15000000000") (dlit "20000000000"))]
val keccak_a =
  ``Builtin ^b32 Keccak256 [Literal (BaseT (StringT 1)) (StringL "a")]``
val u256_pair = ``ArrayT ^u256 (Fixed 2)``
val pair_lit =
  ``Builtin ^u256_pair (MakeArray (SOME ^u256) (Fixed 2))
      [^(const_lit 1); ^(const_lit 2)]``
fun member_const bop n =
  [tdecl ``BaseT BoolT`` "X" (tbop ``BaseT BoolT`` bop (const_lit n) pair_lit)]
val () = List.app (assert_some o check_constants)
  [member_const ``vyperAST$In`` 1,
   member_const ``vyperAST$In`` 3,
   member_const ``vyperAST$NotIn`` 1,
   member_const ``vyperAST$NotIn`` 3]
val () = List.app (assert_some o check_constants)
  [int_const ``vyperAST$Div`` 7 2,
   int_const ``vyperAST$Mod`` 7 3,
   int_const ``vyperAST$Exp`` 10 18,
   int_const ``vyperAST$And`` 6 3,
   int_const ``vyperAST$Or`` 6 3,
   int_const ``vyperAST$XOr`` 6 3,
   int_const ``vyperAST$ShR`` 256 4,
   [const_decl "X" (const_bop ``vyperAST$Sub``
      (const_bop ``vyperAST$ShL`` (const_lit 1) (const_lit 160)) (const_lit 1))],
   dec_const ``vyperAST$Mul``,
   dec_const ``vyperAST$Div``,
   [tdecl b32 "K" keccak_a,
    tdecl ``BaseT BoolT`` "E"
      ``Builtin (BaseT BoolT) (Bop Eq) [^(tname b32 "K"); ^(tname b32 "K")]``]]

(* a13-08 p15x: retain the exact p03 uint8 conversion/store and getter, then
   mutate only the constructor's defaults. Both baseline modes must accept. *)
val p03_constructor =
  ``FunctionDecl Deploy Nonpayable F F "__init__"
      [("a",BaseT (UintT 8))] [] NoneT
      [Assign (BaseTarget (TopLevelNameTarget (NONE,"x")))
        (TypeBuiltin (BaseT (UintT 256)) Convert (BaseT (UintT 256))
          [Name (BaseT (UintT 8)) "a"]) ]``;
val p03_constructor_modules =
  ``[(NONE,
      [VariableDecl Private Storage "x" (BaseT (UintT 256)) (SOME 0);
       ^p03_constructor;
       FunctionDecl External Nonpayable F F "get" [] [] (BaseT (UintT 256))
         [Return (SOME (TopLevelName (BaseT (UintT 256)) (NONE,"x")))]])]
    : (num option # toplevel list) list``;
val p03_constructor_layouts =
  ``[(0w : address,
      ([((NONE,"x"),0)] : storage_layout, [] : storage_layout))]``;
val p15x_constructor_modules = let
  val (head,fields) = strip_comb p03_constructor
  val changed = List.take (fields,6) @
    [``[Literal (BaseT (UintT 8)) (IntL 5)]``] @ List.drop (fields,7)
in subst [p03_constructor |-> list_mk_comb (head,changed)]
     p03_constructor_modules end;
val () = List.app (fn in_deploy => let
  fun check modules = vyperCheckContractLib.check_contract_conv
    (vyperCheckContractLib.mk_check_contract
      {in_deploy = in_deploy, layouts = p03_constructor_layouts,
       address = zero_address, modules = modules})
in assert_some (check p03_constructor_modules);
   assert_none (check p15x_constructor_modules)
end) [false,true];

(* Event declaration regressions: indexed aggregates, duplicate event names,
   duplicate field names and more than three indexed fields are rejected. *)
Theorem event_declaration_regressions:
  check_contract F [] 0w
    [(NONE,[EventDecl "E" [(("a",ArrayT (BaseT (UintT 256)) (Fixed 2)),T)]])] = NONE /\
  check_contract F [] 0w
    [(NONE,[EventDecl "E" [(("a",BaseT (UintT 256)),F)];
            EventDecl "E" [(("b",BaseT (UintT 256)),T)]])] = NONE /\
  check_contract F [] 0w
    [(NONE,[EventDecl "E" [(("a",BaseT (UintT 256)),T);
                          (("b",BaseT (UintT 256)),T);
                          (("c",BaseT (UintT 256)),T);
                          (("d",BaseT (UintT 256)),T)]])] = NONE /\
  check_contract F [] 0w
    [(NONE,[EventDecl "E" [(("a",BaseT (UintT 256)),F);
                          (("a",BaseT BoolT),F)]])] = NONE /\
  IS_SOME (check_contract F [] 0w
    [(NONE,[FlagDecl "F" ["A";"B"];
            EventDecl "E" [(("a",FlagT (NONE,"F")),T);
                          (("b",BaseT AddressT),T)]])])
Proof
  EVAL_TAC >> simp[finite_mapTheory.FLOOKUP_FUNION, finite_mapTheory.FLOOKUP_UPDATE]
QED

val event_decl_rejections =
  [``([(NONE,[EventDecl "E" [(("a",ArrayT (BaseT (UintT 256)) (Fixed 2)),T)]])]
      : (num option # toplevel list) list)``,
   ``([(NONE,[EventDecl "E" []; EventDecl "E" []])]
      : (num option # toplevel list) list)``,
   ``([(NONE,[EventDecl "E" [(("a",BaseT (UintT 256)),T);
                            (("b",BaseT (UintT 256)),T);
                            (("c",BaseT (UintT 256)),T);
                            (("d",BaseT (UintT 256)),T)]])]
      : (num option # toplevel list) list)``,
   ``([(NONE,[EventDecl "E" [(("a",BaseT (UintT 256)),F);
                            (("a",BaseT BoolT),F)]])]
      : (num option # toplevel list) list)``];
val () = List.app (fn mods =>
  let val th = vyperCheckContractLib.check_contract_conv
        ``check_contract F ^empty_layouts ^zero_address ^mods``
  in if aconv (rhs (concl th)) ``NONE : contract_type_artifact option`` then ()
     else raise Fail "event declaration should be rejected"
  end) event_decl_rejections;

Theorem event_arg_recursive_widening_eval:
  arg_type_fits (BaseT (StringT 5)) (BaseT (StringT 10)) /\
  arg_type_fits (ArrayT (BaseT (UintT 256)) (Dynamic 3))
    (ArrayT (BaseT (UintT 256)) (Dynamic 5)) /\
  arg_type_fits (ArrayT (BaseT (StringT 3)) (Dynamic 2))
    (ArrayT (BaseT (StringT 5)) (Dynamic 2)) /\
  arg_type_fits (TupleT [BaseT (UintT 256); BaseT (BytesT (Dynamic 3))])
    (TupleT [BaseT (UintT 256); BaseT (BytesT (Dynamic 5))]) /\
  arg_type_fits (ArrayT (ArrayT (BaseT (UintT 256)) (Dynamic 3)) (Fixed 2))
    (ArrayT (ArrayT (BaseT (UintT 256)) (Dynamic 5)) (Fixed 2)) /\
  ~arg_type_fits (BaseT (UintT 8)) (BaseT (UintT 256)) /\
  ~arg_type_fits (BaseT (BytesT (Dynamic 40))) (BaseT (UintT 256)) /\
  ~arg_type_fits (BaseT (StringT 5)) (BaseT (StringT 3))
Proof
  EVAL_TAC
QED

Theorem log_missing_event_eval:
  type_stmt (env with event_fields := FEMPTY) ret (Log (NONE,"missing") es) = NONE
Proof
  simp[finite_mapTheory.FLOOKUP_UPDATE, type_stmt_def]
QED

Theorem log_arity_rejected_eval:
  type_stmt (env with event_fields := FEMPTY |+ ((NONE,"E"),
    [(("a",BaseT (UintT 256)),F)])) ret (Log (NONE,"E") []) = NONE
Proof
  simp[finite_mapTheory.FLOOKUP_UPDATE, type_stmt_def]
QED

Theorem log_type_mismatch_rejected_eval:
  type_stmt (env with event_fields := FEMPTY |+ ((NONE,"E"),
    [(("a",BaseT (UintT 256)),T)])) ret
    (Log (NONE,"E") [Literal (BaseT (UintT 8)) (IntL 1)]) = NONE
Proof
  simp[finite_mapTheory.FLOOKUP_UPDATE, type_stmt_def, vyperASTTheory.expr_type_def, arg_type_fits_def]
QED

Theorem log_literal_accepted_eval:
  type_stmt (env with event_fields := FEMPTY |+ ((NONE,"E"),
    [(("a",BaseT (UintT 256)),T)])) ret
    (Log (NONE,"E") [Literal (BaseT (UintT 256)) (IntL 1)]) =
  SOME (env with event_fields := FEMPTY |+ ((NONE,"E"),
    [(("a",BaseT (UintT 256)),T)]))
Proof
  simp[finite_mapTheory.FLOOKUP_UPDATE, type_stmt_def, vyperASTTheory.expr_type_def, arg_type_fits_def,
       well_typed_expr_def, well_typed_literal_def] >> EVAL_TAC
QED

Theorem log_variable_compatibility_probe:
  FLOOKUP env.event_fields id = SOME [(("a",fty),idx)] /\
  FLOOKUP env.var_types "x" = SOME aty ==>
  (type_stmt env ret (Log id [Name aty "x"]) = SOME env <=>
   arg_type_fits aty fty)
Proof
  simp[type_stmt_def, well_typed_expr_def, vyperASTTheory.expr_type_def]
QED

(* The sealed evaluator must resolve and type-check custom errors, not just
   evaluate contracts that never mention them. Keywords must follow
   declaration order, as in Vyper; the argument types deliberately differ. *)
val custom_error_decl =
  ``ErrorDecl "Problem" [("a", ^u256); ("b", BaseT BoolT)]``
val custom_error_flag = ``Literal (BaseT BoolT) (BoolL T)``
val custom_error_positional =
  ``CustomError (NONE, "Problem") [^(const_lit 1); ^custom_error_flag] []``
val custom_error_keywords =
  ``CustomError (NONE, "Problem") []
      [("a", ^(const_lit 1)); ("b", ^custom_error_flag)]``
fun check_custom_errors decls body =
  vyperCheckContractLib.check_contract_conv
    ``check_contract F ^empty_layouts ^zero_address
        [(NONE, FunctionDecl External Pure F F "f" [] [] NoneT ^body ::
           ^(listSyntax.mk_list (decls, ``:toplevel``)))]``

val () = assert_some (check_custom_errors [custom_error_decl]
  ``[Raise (RaiseCustomError ^custom_error_keywords)]``)
val () = assert_none (check_custom_errors [custom_error_decl]
  ``[Raise (RaiseCustomError ^custom_error_positional)]``)
val () = assert_some (check_custom_errors [custom_error_decl]
  ``[Assert ^custom_error_flag (AssertCustomError ^custom_error_keywords)]``)
val () = assert_none (check_custom_errors []
  ``[Raise (RaiseCustomError ^custom_error_keywords)]``)
val () = assert_none (check_custom_errors [custom_error_decl, custom_error_decl]
  ``[Raise (RaiseCustomError ^custom_error_keywords)]``)
val () = assert_none (check_custom_errors [custom_error_decl]
  ``[Raise (RaiseCustomError
      (CustomError (NONE, "Problem") []
        [("a", ^custom_error_flag); ("b", ^(const_lit 1))]))]``)
val () = assert_none (check_custom_errors [custom_error_decl]
  ``[Assert ^custom_error_flag (AssertCustomError
      (CustomError (NONE, "Problem") []
        [("a", ^(const_lit 1)); ("a", ^(const_lit 2))]))]``)
val () = assert_none (check_custom_errors [custom_error_decl]
  ``[Assert ^custom_error_flag (AssertCustomError
      (CustomError (NONE, "Problem") []
        [("b", ^custom_error_flag); ("a", ^(const_lit 1))]))]``)
val () = assert_none (check_custom_errors [custom_error_decl]
  ``[Assert ^custom_error_flag (AssertCustomError
      (CustomError (NONE, "Problem") [] [("a", ^(const_lit 1))]))]``)
val () = assert_none (check_custom_errors [custom_error_decl]
  ``[Assert ^custom_error_flag (AssertCustomError
      (CustomError (NONE, "Problem") []
        [("a", ^(const_lit 1)); ("c", ^custom_error_flag)]))]``)

(* An error declared in an imported module resolves through its source id. *)
fun check_imported_error decl_src =
  vyperCheckContractLib.check_contract_conv
    ``check_contract F ^empty_layouts ^zero_address
        [(NONE, [FunctionDecl External Pure F F "f" [] [] NoneT
                   [Raise (RaiseCustomError
                     (CustomError (SOME 1, "Problem")
                       [] [("a", ^(const_lit 1)); ("b", ^custom_error_flag)]))]]);
         (^decl_src, [^custom_error_decl])]``
val () = assert_some (check_imported_error ``SOME 1 : num option``)
val () = assert_none (check_imported_error ``SOME 2 : num option``)

(* Implicit bound widening: a String, Bytes or DynArray value with a smaller
   bound is accepted where Vyper accepts it, as the frontend translates it. *)
val widen_return_modules =
  ``[(NONE,
      [FunctionDecl External Pure F F "f" [] [] (BaseT (StringT 20))
         [AnnAssign "x" (BaseT (StringT 10))
            (Literal (BaseT (StringT 10)) (StringL "abc"));
          Return (SOME (Name (BaseT (StringT 10)) "x"))]])]
    : (num option # toplevel list) list``
val () = check_accepts "widen return" false empty_layouts widen_return_modules

(* Narrowing, or widening across base types, is rejected in every position
   that accepts widening. *)
fun check_rejects layouts mods = assert_none
  (vyperCheckContractLib.check_contract_conv
     ``check_contract F ^layouts ^zero_address ^mods``)
fun one_fn params ret body =
  ``[(NONE, [FunctionDecl External Nonpayable F F "f" ^params [] ^ret ^body])]
    : (num option # toplevel list) list``
(* extract32 takes a dynamic Bytes source and an unsigned start, as Vyper's
   Extract32._inputs (BytesT.any(), IntegerT.unsigneds()). *)
val () = app (fn (params, expression) => check_rejects empty_layouts
  (builtin_modules ``Pure`` params ``BaseT (UintT 256)`` expression))
  [(``[("b", BaseT (BytesT (Fixed 32)))]``,
    ``TypeBuiltin (BaseT (UintT 256)) Extract32 (BaseT (UintT 256))
        [Name (BaseT (BytesT (Fixed 32))) "b";
         Literal (BaseT (UintT 256)) (IntL 0)]``),
   (``[("b", BaseT (BytesT (Dynamic 33)))]``,
    ``TypeBuiltin (BaseT (UintT 256)) Extract32 (BaseT (UintT 256))
        [Name (BaseT (BytesT (Dynamic 33))) "b";
         Literal (BaseT (IntT 256)) (IntL (-1))]``)]

(* This annotation previously passed despite disagreeing with Vyper's
   inferred slice capacity. *)
val () = check_rejects empty_layouts
  (builtin_modules ``Pure`` ``[("b", BaseT (BytesT (Dynamic 2)))]``
    ``BaseT (BytesT (Dynamic 1))``
    ``Builtin (BaseT (BytesT (Dynamic 1))) (Slice 1)
        [Name (BaseT (BytesT (Dynamic 2))) "b";
         Literal (BaseT (UintT 256)) (IntL 0);
         Literal (BaseT (UintT 256)) (IntL 2)]``)

(* Result capacities may exceed both literal lengths and source capacities. *)
val slice_params =
  ``[("b", BaseT (BytesT (Dynamic 2))); ("n", BaseT (UintT 256))]``
fun slice_expression bound start len =
  ``Builtin (BaseT (BytesT (Dynamic ^bound))) (Slice ^bound)
      [Name (BaseT (BytesT (Dynamic 2))) "b"; ^start; ^len]``
val slice_zero = ``Literal (BaseT (UintT 256)) (IntL 0)``
val slice_one = ``Literal (BaseT (UintT 256)) (IntL 1)``
val slice_two = ``Literal (BaseT (UintT 256)) (IntL 2)``
val slice_length = ``Name (BaseT (UintT 256)) "n"``
val () = app (fn (bound, start, len) => check_rejects empty_layouts
  (builtin_modules ``Pure`` slice_params
    ``BaseT (BytesT (Dynamic ^bound))`` (slice_expression bound start len)))
  [(``1 : num``, slice_zero, slice_length),
   (``1 : num``, slice_zero, slice_zero)]
val () = app (fn (bound, start, len) => check_accepts "slice inferred capacity"
  false empty_layouts (builtin_modules ``Pure`` slice_params
    ``BaseT (BytesT (Dynamic ^bound))`` (slice_expression bound start len)))
  [(``2 : num``, slice_zero, slice_length),
   (``1 : num``, slice_one, slice_one),
   (``2 : num``, slice_one, slice_two),
   (``2 : num``, ``Literal (BaseT (UintT 256)) (IntL 3)``, slice_length)]
val () = app (fn len => check_accepts "slice widened annotation" false empty_layouts
  (builtin_modules ``Pure``
    ``[("b", BaseT (BytesT (Dynamic 50))); ("n", BaseT (UintT 256))]``
    ``BaseT (BytesT (Dynamic 100))``
    ``Builtin (BaseT (BytesT (Dynamic 100))) (Slice 100)
        [Name (BaseT (BytesT (Dynamic 50))) "b"; ^slice_zero; ^len]``))
  [slice_two, slice_length]

val code_source = ``Builtin (BaseT (BytesT (Dynamic 24576))) (Acc Code)
  [Name (BaseT AddressT) "a"]``
val code_params = ``[("a", BaseT AddressT); ("n", BaseT (UintT 256))]``
fun code_slice bound len =
  ``Builtin (BaseT (BytesT (Dynamic ^bound))) (Slice ^bound)
      [^code_source; ^slice_zero; ^len]``
val () = check_accepts "code slice has unbounded source capacity" false empty_layouts
  (builtin_modules ``View`` code_params ``BaseT (BytesT (Dynamic 30000))``
    (code_slice ``30000 : num`` ``Literal (BaseT (UintT 256)) (IntL 30000)``))
val () = check_accepts "code slice widened annotation" false empty_layouts
  (builtin_modules ``View`` code_params ``BaseT (BytesT (Dynamic 100))``
    (code_slice ``100 : num`` slice_two))
val () = check_rejects empty_layouts
  (builtin_modules ``View`` code_params ``BaseT (BytesT (Dynamic 24576))``
    (code_slice ``24576 : num`` slice_length))

val s10 = ``BaseT (StringT 10)``
val s20 = ``BaseT (StringT 20)``
val () = check_rejects empty_layouts
  (one_fn ``[("s",^s20)]`` s10 ``[Return (SOME (Name ^s20 "s"))]``)
val () = check_rejects empty_layouts
  (one_fn ``[("s",^s20)]`` ``NoneT``
     ``[AnnAssign "x" ^s10 (Name ^s20 "s")]``)
val () = check_rejects empty_layouts
  (one_fn ``[("s",^s10)]`` ``NoneT``
     ``[AnnAssign "x" (BaseT (BytesT (Dynamic 20))) (Name ^s10 "s")]``)
val () = check_rejects empty_layouts
  (one_fn ``[("b",BaseT (BytesT (Fixed 10)))]`` ``NoneT``
     ``[AnnAssign "x" (BaseT (BytesT (Dynamic 20)))
          (Name (BaseT (BytesT (Fixed 10))) "b")]``)
val () = check_rejects empty_layouts
  ``[(NONE,
      [FunctionDecl Internal Pure F F "_g" [] [] ^s20
         [Return (SOME (Literal ^s20 (StringL "abc")))];
       FunctionDecl External Pure F F "f" [] [] ^s10
         [Return (SOME (Call ^s10 (IntCall F (NONE,"_g")) [] NONE))]])]
    : (num option # toplevel list) list``

(* Vyper accepts bound 0 for dynamic arrays. *)
fun array_param ty = one_fn ``[("xs", ^ty)]`` ``NoneT`` ``[Pass]``
val () = check_rejects empty_layouts
  (array_param ``ArrayT (BaseT (UintT 256)) (Fixed 0)``)
val () = check_accepts "dynamic array of bound 0" false empty_layouts
  (array_param ``ArrayT (BaseT (UintT 256)) (Dynamic 0)``)
val () = check_accepts "array of bound 1" false empty_layouts
  (array_param ``ArrayT (BaseT (UintT 256)) (Fixed 1)``)

val widen_map_layouts =
  ``([((0w : address), ([((NONE, "m"), 0)] : storage_layout,
                        [] : storage_layout))]
      : (address # (storage_layout # storage_layout)) list)``
val () = check_accepts "widen HashMap leaf" false widen_map_layouts
  ``[(NONE,
      [HashMapDecl (Public F) F "m" (BaseT (UintT 8)) (Type (BaseT (StringT 20)))
         NONE;
       FunctionDecl External Nonpayable F F "put"
         [("i",BaseT (UintT 8)); ("s",BaseT (StringT 10))] [] NoneT
         [Assign
            (BaseTarget
               (SubscriptTarget (TopLevelNameTarget (NONE,"m"))
                  (Name (BaseT (UintT 8)) "i")))
            (Name (BaseT (StringT 10)) "s")]])]
    : (num option # toplevel list) list``

val () = check_accepts "widen tuple return" false empty_layouts
  ``[(NONE,
      [VariableDecl Private
         (Constant (Literal (BaseT (StringT 15)) (StringL "Caravan")) NONE) "NAME"
         (BaseT (StringT 15)) NONE;
       VariableDecl Private
         (Constant (Literal (BaseT (StringT 12)) (StringL "1")) NONE) "VERSION"
         (BaseT (StringT 12)) NONE;
       FunctionDecl External View F F "domain" [] []
         (TupleT
            [BaseT (BytesT (Fixed 1)); BaseT (StringT 50); BaseT (StringT 20);
             BaseT (UintT 256)])
         [Return
            (SOME
               (Builtin
                  (TupleT
                     [BaseT (BytesT (Fixed 1)); BaseT (StringT 15);
                      BaseT (StringT 12); BaseT (UintT 256)])
                  (MakeArray NONE (Fixed 4))
                  [Literal (BaseT (BytesT (Fixed 1))) (BytesL [15w]);
                   TopLevelName (BaseT (StringT 15)) (NONE,"NAME");
                   TopLevelName (BaseT (StringT 12)) (NONE,"VERSION");
                   Builtin (BaseT (UintT 256)) (Env ChainId) []]))]])]
    : (num option # toplevel list) list``

val () = check_accepts "widen internal call result" false empty_layouts
  ``[(NONE,
      [FunctionDecl Internal Pure F F "_single" [("x",BaseT (UintT 256))] []
         (ArrayT (BaseT (UintT 256)) (Dynamic 1))
         [Return
            (SOME
               (Builtin (ArrayT (BaseT (UintT 256)) (Dynamic 1))
                  (MakeArray (SOME (BaseT (UintT 256))) (Dynamic 1))
                  [Name (BaseT (UintT 256)) "x"]))];
       FunctionDecl Internal Pure F F "_total"
         [("xs",ArrayT (BaseT (UintT 256)) (Dynamic 128))] []
         (BaseT (UintT 256))
         [AnnAssign "t" (BaseT (UintT 256))
            (Literal (BaseT (UintT 256)) (IntL 0));
          For "x" (BaseT (UintT 256))
            (Array (Name (ArrayT (BaseT (UintT 256)) (Dynamic 128)) "xs")) 128
            [AugAssign (BaseT (UintT 256)) (NameTarget "t") Add
               (Name (BaseT (UintT 256)) "x")];
          Return (SOME (Name (BaseT (UintT 256)) "t"))];
       FunctionDecl External Pure F F "f" [("x",BaseT (UintT 256))] []
         (BaseT (UintT 256))
         [Return
            (SOME
               (Call (BaseT (UintT 256)) (IntCall F (NONE,"_total"))
                  [Call (ArrayT (BaseT (UintT 256)) (Dynamic 128))
                     (IntCall F (NONE,"_single")) [Name (BaseT (UintT 256)) "x"]
                     NONE] NONE))]])]
    : (num option # toplevel list) list``

val () = check_accepts "widen annotated assignment and append" false
  ``([((0w : address), ([((NONE, "arr"), 0)] : storage_layout,
                        [] : storage_layout))]
      : (address # (storage_layout # storage_layout)) list)``
  ``[(NONE,
      [VariableDecl Private Storage "arr"
         (ArrayT (BaseT (StringT 20)) (Dynamic 4)) NONE;
       FunctionDecl External Nonpayable F F "f"
         [("s",BaseT (BytesT (Dynamic 10))); ("t",BaseT (StringT 10))] []
         (BaseT (UintT 256))
         [AnnAssign "x" (BaseT (BytesT (Dynamic 20)))
            (Name (BaseT (BytesT (Dynamic 10))) "s");
          Append (TopLevelNameTarget (NONE,"arr"))
            (Name (BaseT (StringT 10)) "t");
          Return (SOME (Literal (BaseT (UintT 256)) (IntL 0)))]])]
    : (num option # toplevel list) list``

val () = check_rejects widen_map_layouts
  ``[(NONE,
      [HashMapDecl (Public F) F "m" (BaseT (UintT 8)) (Type ^s10) NONE;
       FunctionDecl External Nonpayable F F "put"
         [("i",BaseT (UintT 8)); ("s",^s20)] [] NoneT
         [Assign
            (BaseTarget
               (SubscriptTarget (TopLevelNameTarget (NONE,"m"))
                  (Name (BaseT (UintT 8)) "i")))
            (Name ^s20 "s")]])]
    : (num option # toplevel list) list``
val () = check_rejects
  ``([((0w : address), ([((NONE, "arr"), 0)] : storage_layout,
                        [] : storage_layout))]
      : (address # (storage_layout # storage_layout)) list)``
  ``[(NONE,
      [VariableDecl Private Storage "arr" (ArrayT ^s10 (Dynamic 4)) NONE;
       FunctionDecl External Nonpayable F F "f" [("t",^s20)] [] NoneT
         [Append (TopLevelNameTarget (NONE,"arr")) (Name ^s20 "t")]])]
    : (num option # toplevel list) list``

(* A narrower String, Bytes or DynArray is accepted as an internal-call
   argument, a tuple- or DynArray-literal element passed to a wider parameter,
   and a struct-literal field, as pinned Vyper accepts it (compare_type);
   a wider or mismatched element is rejected, as Vyper rejects it. *)
val s5 = ``BaseT (StringT 5)``
(* An internal function g with parameter type pty, called from an external
   function f taking (x : xty) with argument arg. *)
fun intcall_modules pty xty arg =
  ``[(NONE,
      [FunctionDecl Internal Pure F F "g" [("p",^pty)] [] ^u256
         [Return (SOME (Literal ^u256 (IntL 1)))];
       FunctionDecl External Pure F F "f" [("x",^xty)] [] ^u256
         [Return (SOME (Call ^u256 (IntCall F (NONE,"g")) [^arg] NONE))]])]
    : (num option # toplevel list) list``
(* A tuple literal typed tty (Vyper types it by its context) holding
   x : sty. *)
fun tuple_lit tty sty =
  ``Builtin (TupleT [^tty; ^u256]) (MakeArray NONE (Fixed 2))
      [Name ^sty "x"; Literal ^u256 (IntL 1)]``
fun tuple_arg sty = tuple_lit sty sty
fun dyn_arg elem xty =
  ``Builtin (ArrayT ^elem (Dynamic 2)) (MakeArray (SOME ^elem) (Dynamic 2))
      [Name ^xty "x"]``
(* A struct P with fields s : fty and n : uint256, built from x : xty. *)
fun struct_modules fty xty =
  ``[(NONE,
      [StructDecl "P" [("s",^fty); ("n",^u256)];
       FunctionDecl External Pure F F "f" [("x",^xty)] [] ^u256
         [AnnAssign "p" (StructT (NONE,"P"))
            (StructLit (StructT (NONE,"P")) (NONE,"P")
               [("s",Name ^xty "x"); ("n",Literal ^u256 (IntL 1))]);
          Return (SOME (Literal ^u256 (IntL 1)))]])]
    : (num option # toplevel list) list``
val b5 = ``BaseT (BytesT (Dynamic 5))``
val b10 = ``BaseT (BytesT (Dynamic 10))``
fun dyn_u256 n = ``ArrayT ^u256 (Dynamic ^(numSyntax.term_of_int n))``
val s40 = ``BaseT (StringT 40)``
val () = List.app (fn (label, mods) =>
    check_accepts label false empty_layouts mods)
  [("narrower internal-call argument", intcall_modules s10 s5 ``Name ^s5 "x"``),
   ("narrower tuple-literal argument",
    intcall_modules ``TupleT [^s10; ^u256]`` s5 (tuple_arg s5)),
   ("narrower tuple-literal argument, String[40]",
    intcall_modules ``TupleT [^s40; ^u256]`` s5 (tuple_arg s5)),
   ("context-typed tuple literal",
    intcall_modules ``TupleT [^s10; ^u256]`` s5 (tuple_lit s10 s5)),
   ("narrower DynArray-literal element",
    intcall_modules ``ArrayT ^s10 (Dynamic 2)`` s5 (dyn_arg s10 s5)),
   ("narrower DynArray-literal Bytes element",
    intcall_modules ``ArrayT ^b10 (Dynamic 2)`` b5 (dyn_arg b10 b5)),
   ("narrower DynArray-literal DynArray element",
    intcall_modules ``ArrayT ^(dyn_u256 4) (Dynamic 2)`` (dyn_u256 2)
      (dyn_arg (dyn_u256 4) (dyn_u256 2))),
   ("narrower struct-literal field", struct_modules s10 s5),
   ("narrower struct-literal field, String[40]", struct_modules s40 s5)]
val () = List.app (check_rejects empty_layouts)
  [intcall_modules s5 s10 ``Name ^s10 "x"``,
   intcall_modules ``TupleT [^s5; ^u256]`` s10 (tuple_arg s10),
   intcall_modules ``TupleT [^s5; ^u256]`` s10 (tuple_lit s5 s10),
   intcall_modules ``ArrayT ^s5 (Dynamic 2)`` s10 (dyn_arg s5 s10),
   intcall_modules ``ArrayT ^u256 (Dynamic 2)`` ``BaseT AddressT``
     (dyn_arg u256 ``BaseT AddressT``),
   intcall_modules ``ArrayT ^(dyn_u256 2) (Dynamic 2)`` (dyn_u256 4)
     (dyn_arg (dyn_u256 2) (dyn_u256 4)),
   struct_modules s5 s10,
   struct_modules s10 b5]

(* A main-module constant initialized from an imported module's constant: the
   imports' constants are folded first (constants_order). *)
val import_constant_modules =
  ``[(NONE,
      [VariableDecl Private
         (Constant (TopLevelName (BaseT (UintT 256)) (SOME 3,"N")) NONE) "N"
         (BaseT (UintT 256)) NONE;
       FunctionDecl External Pure F F "f" [] [] (BaseT (UintT 256))
         [Return (SOME (TopLevelName (BaseT (UintT 256)) (NONE,"N")))]]);
     (SOME 3,
      [VariableDecl Private (Constant (Literal (BaseT (UintT 256)) (IntL 2)) NONE)
         "N" (BaseT (UintT 256)) NONE])]
    : (num option # toplevel list) list``

val () = check_accepts "main constant from imported constant" false
  empty_layouts import_constant_modules
val () = check_accepts "main constant from imported constant (deploy)" true
  empty_layouts import_constant_modules

(* Imports among themselves keep the frontend's dependency order: lib 2 reads
   lib 1's constant, and the main module reads lib 2's. *)
val () = check_accepts "constant chain through two imports" false
  empty_layouts
  ``[(NONE,
      [VariableDecl Private
         (Constant (TopLevelName (BaseT (UintT 256)) (SOME 2,"N")) NONE) "K"
         (BaseT (UintT 256)) NONE]);
     (SOME 1,
      [VariableDecl Private (Constant (Literal (BaseT (UintT 256)) (IntL 2)) NONE)
         "M" (BaseT (UintT 256)) NONE]);
     (SOME 2,
      [VariableDecl Private
         (Constant (TopLevelName (BaseT (UintT 256)) (SOME 1,"M")) NONE) "N"
         (BaseT (UintT 256)) NONE])]
    : (num option # toplevel list) list``

(* ===== Function mutability =====

   Each case gives a body for function f, the weakest mutability Vyper
   accepts it at and a stronger one Vyper rejects it at (checked with Vyper
   at VYPER_PIN), so a rejection here is the mutability rule, not a typing
   failure.  f takes (a : address, n : uint256). *)

val mutability_layouts =
  ``([((0w : address),
       ([((NONE, "x"), 0); ((NONE, "arr"), 1)] : storage_layout,
        [((NONE, "$.nonreentrant_key"), 0); ((NONE, "t"), 1)]
          : storage_layout))]
      : (address # (storage_layout # storage_layout)) list)``

Theorem nonreentrant_rejects_noncanonical_lock_slot:
  check_contract F
    [(0w : address, ([], [((NONE,"$.nonreentrant_key"),7)]))]
    0w [(NONE,
      [FunctionDecl External View T F "f" [] [] NoneT [Pass]])] = NONE
Proof
  CONV_TAC (LAND_CONV vyperCheckContractLib.check_contract_conv) >> simp[]
QED

val u256 = ``BaseT (UintT 256)``
fun uint n = ``Literal (BaseT (UintT 256)) (IntL ^(intSyntax.term_of_int (Arbint.fromInt n)))``
val arg_a = ``Name (BaseT AddressT) "a"``
val empty_bytes = ``Literal (BaseT (BytesT (Dynamic 0))) (BytesL [])``
fun helper mut name =
  ``FunctionDecl Internal ^mut F F ^(stringSyntax.fromMLstring name) [] []
      (BaseT (UintT 256)) [Return (SOME ^(uint 1))]``

fun mutability_modules vis mut nr dflts ret body =
  ``[(NONE,
      [VariableDecl Private Storage "x" (BaseT (UintT 256)) NONE;
       VariableDecl Private Transient "t" (BaseT (UintT 256)) NONE;
       VariableDecl Private Storage "arr"
         (ArrayT (BaseT (UintT 256)) (Dynamic 4)) NONE;
       VariableDecl Private Immutable "imm" (BaseT (UintT 256)) NONE;
       VariableDecl Private (Constant ^(uint 3) NONE) "C" (BaseT (UintT 256)) NONE;
       EventDecl "E" [];
       ^(helper ``Pure`` "pure_h"); ^(helper ``View`` "view_h");
       ^(helper ``Nonpayable`` "np_h"); ^(helper ``Payable`` "pay_h");
       FunctionDecl ^vis ^mut ^nr F ^(if aconv vis ``Deploy`` then ``"__init__"`` else ``"f"``)
         [("a", BaseT AddressT); ("n", BaseT (UintT 256))] ^dflts ^ret
         ^body])] : (num option # toplevel list) list``

fun check_mutability vis mut nr dflts ret body =
  rhs (concl (vyperCheckContractLib.check_contract_conv
    ``check_contract F ^mutability_layouts ^zero_address
        ^(mutability_modules vis mut nr dflts ret body)``))

val no_dflts = ``[] : expr list``

fun mutability_case (label, vis, nr, dflts, ret, body, ok_muts, bad_muts) = let
  fun run m = check_mutability vis m nr dflts ret body
in
  List.app (fn m =>
    if optionSyntax.is_some (run m) then ()
    else raise Fail ("mutability: expected acceptance: " ^ label ^ " at " ^
                     term_to_string m)) ok_muts;
  List.app (fn m =>
    if optionSyntax.is_none (run m) then ()
    else raise Fail ("mutability: expected rejection: " ^ label ^ " at " ^
                     term_to_string m)) bad_muts
end

fun body_case label ret body ok bad =
  mutability_case (label, ``External``, ``F``, no_dflts, ret, body, ok, bad)
fun return_case label ty e ok bad =
  body_case label ty ``[Return (SOME ^e)]`` ok bad
fun expr_case label e ok bad = body_case label ``NoneT`` ``[Expr ^e]`` ok bad

val raw_call_flags =
  ``<| rcf_max_outsize := 0; rcf_is_delegate := F; rcf_is_static := F;
       rcf_revert_on_failure := T; rcf_kws := [EKValue] |>``
val static_raw_call_flags =
  ``^raw_call_flags with <| rcf_is_static := T; rcf_kws := [] |>``
fun int_call name =
  ``Call (BaseT (UintT 256)) (IntCall F (NONE, ^(stringSyntax.fromMLstring name)))
      [] NONE``
fun toplevel name =
  ``TopLevelName (BaseT (UintT 256)) (NONE, ^(stringSyntax.fromMLstring name))``

(* Writes, logs and state-changing builtins need a nonpayable function. *)
val () = body_case "storage write" ``NoneT``
  ``[Assign (BaseTarget (TopLevelNameTarget (NONE, "x"))) ^(uint 1)]``
  [``Nonpayable``] [``View``, ``Pure``]
val () = body_case "storage subscript write" ``NoneT``
  ``[Assign (BaseTarget (SubscriptTarget (TopLevelNameTarget (NONE, "arr"))
                           ^(uint 0))) ^(uint 1)]``
  [``Nonpayable``] [``View``, ``Pure``]
val () = body_case "storage augmented assignment" ``NoneT``
  ``[AugAssign (BaseT (UintT 256)) (TopLevelNameTarget (NONE, "x")) Add
       ^(uint 1)]``
  [``Nonpayable``] [``View``]
val () = body_case "transient write" ``NoneT``
  ``[Assign (BaseTarget (TopLevelNameTarget (NONE, "t"))) ^(uint 1)]``
  [``Nonpayable``] [``View``]
val () = body_case "write inside a tuple target" ``NoneT``
  ``[AnnAssign "y" (BaseT AddressT) ^arg_a;
     Assign (TupleTarget [BaseTarget (NameTarget "y");
                          BaseTarget (TopLevelNameTarget (NONE, "x"))])
       (Builtin (TupleT [BaseT AddressT; BaseT (UintT 256)])
          (MakeArray NONE (Fixed 2)) [^arg_a; ^(uint 1)])]``
  [``Nonpayable``] [``View``]
val () = body_case "storage append" ``NoneT``
  ``[Append (TopLevelNameTarget (NONE, "arr")) ^(uint 1)]``
  [``Nonpayable``] [``View``]
val () = return_case "storage pop" u256
  ``Pop (BaseT (UintT 256)) (TopLevelNameTarget (NONE, "arr"))``
  [``Nonpayable``] [``View``]
val () = body_case "log" ``NoneT`` ``[Log (NONE, "E") []]``
  [``Nonpayable``] [``View``, ``Pure``]
val () = expr_case "raw_log"
  ``Call NoneT RawLog
      [Builtin (ArrayT (BaseT (BytesT (Fixed 32))) (Dynamic 4))
         (MakeArray (SOME (BaseT (BytesT (Fixed 32)))) (Dynamic 4)) [];
       ^empty_bytes] NONE``
  [``Nonpayable``] [``View``]
val () = expr_case "send" ``Call NoneT (Send F) [^arg_a; ^(uint 1)] NONE``
  [``Nonpayable``] [``View``]
val () = expr_case "selfdestruct" ``Call NoneT SelfDestructTarget [^arg_a] NONE``
  [``Nonpayable``] [``View``]
val () = return_case "create_minimal_proxy_to" ``BaseT AddressT``
  ``Call (BaseT AddressT) (CreateTarget CreateMinimalProxy F T [])
      [^arg_a; ^(uint 0)] NONE``
  [``Nonpayable``] [``View``]

(* Calls: extcall and non-static raw_call are nonpayable, static raw_call is
   view.  staticcall's callee may be view or pure, which ExtCall does not
   record, so it is accepted from pure functions too. *)
val () = expr_case "extcall"
  ``Call NoneT (ExtCall F F ("poke", [], NoneT) []) [^arg_a] NONE``
  [``Nonpayable``] [``View``, ``Pure``]
val () = return_case "staticcall" u256
  ``Call (BaseT (UintT 256)) (ExtCall T F ("price", [], BaseT (UintT 256)) [])
      [^arg_a] NONE``
  [``Pure``, ``View``] []
val () = return_case "staticcall with default_return_value" u256
  ``Call (BaseT (UintT 256))
      (ExtCall T F ("price", [], BaseT (UintT 256)) [EKDefault])
      [^arg_a; ^(uint 1)] NONE``
  [``Pure``, ``View``] []
(* Vyper rejects default_return_value on a call that returns nothing, at
   every mutability. *)
val () = expr_case "void extcall with default_return_value"
  ``Call NoneT (ExtCall F F ("poke", [], NoneT) [EKDefault])
      [^arg_a; Call NoneT SelfDestructTarget [^arg_a] NONE] NONE``
  [] [``Payable``, ``Nonpayable``]
val () = return_case "staticcall returning a tuple"
  ``TupleT [BaseT (UintT 256); BaseT (UintT 256)]``
  ``Call (TupleT [BaseT (UintT 256); BaseT (UintT 256)])
      (ExtCall T F ("pair", [BaseT (UintT 256)],
                    TupleT [BaseT (UintT 256); BaseT (UintT 256)]) [])
      [^arg_a; ^(uint 1)] NONE``
  [``Pure``, ``View``] []
(* Vyper can't name None in a type, so no interface returns or takes a type
   with None inside. *)
val () = expr_case "staticcall returning a tuple of None"
  ``Call (TupleT [NoneT]) (ExtCall T F ("f", [], TupleT [NoneT]) [])
      [^arg_a] NONE``
  [] [``Pure``, ``View``, ``Nonpayable``, ``Payable``]
val () = expr_case "extcall with a None parameter"
  ``Call NoneT (ExtCall F F ("poke", [NoneT], NoneT) [])
      [^arg_a; Call NoneT (Send F) [^arg_a; ^(uint 1)] NONE] NONE``
  [] [``Payable``, ``Nonpayable``]
val () = expr_case "raw_call"
  ``Call NoneT (RawCallTarget ^raw_call_flags)
      [^arg_a; ^empty_bytes; ^(uint 0)] NONE``
  [``Nonpayable``] [``View``]
val () = expr_case "raw_call with msg.data"
  ``Call NoneT (RawCallCalldataTarget ^raw_call_flags) [^arg_a; ^(uint 0)] NONE``
  [``Nonpayable``] [``View``]
val () = expr_case "static raw_call"
  ``Call NoneT (RawCallTarget ^static_raw_call_flags)
      [^arg_a; ^empty_bytes] NONE``
  [``View``] [``Pure``]

(* Internal calls need the callee's declared mutability or a weaker caller;
   nonpayable callers may call payable functions. *)
val () = return_case "call nonpayable" u256 (int_call "np_h")
  [``Nonpayable``] [``View``]
val () = return_case "call view" u256 (int_call "view_h")
  [``View``] [``Pure``]
val () = return_case "call pure" u256 (int_call "pure_h") [``Pure``] []
val () = return_case "call payable" u256 (int_call "pay_h")
  [``Nonpayable``] [``View``]

(* msg.value only in payable functions, defaults included. *)
val () = return_case "msg.value" u256 ``Builtin (BaseT (UintT 256)) (Env ValueSent) []``
  [``Payable``] [``Nonpayable``, ``View``]
val () = mutability_case ("msg.value default", ``External``, ``F``,
  ``[Builtin (BaseT (UintT 256)) (Env ValueSent) []]``, ``NoneT``, ``[Pass]``,
  [``Payable``], [``Nonpayable``])

(* Pure functions read no state, environment or address members; constants
   and .address are fine. *)
val () = return_case "storage read" u256 (toplevel "x") [``View``] [``Pure``]
val () = return_case "immutable read" u256 (toplevel "imm") [``View``] [``Pure``]
val () = return_case "constant read" u256 (toplevel "C") [``Pure``] []
val () = return_case "block.number" u256
  ``Builtin (BaseT (UintT 256)) (Env BlockNumber) []`` [``View``] [``Pure``]
val () = return_case "self" ``BaseT AddressT``
  ``Builtin (BaseT AddressT) (Env SelfAddr) []`` [``View``] [``Pure``]
val () = return_case "address balance" u256
  ``Builtin (BaseT (UintT 256)) (Acc Balance) [^arg_a]`` [``View``] [``Pure``]
val () = return_case "address of an address" ``BaseT AddressT``
  ``Builtin (BaseT AddressT) (Acc Address) [^arg_a]`` [``Pure``] []
val () = return_case "blockhash" ``BaseT (BytesT (Fixed 32))``
  ``Builtin (BaseT (BytesT (Fixed 32))) BlockHash [^(uint 1)]``
  [``View``] [``Pure``]
val () = return_case "len(msg.data)" u256
  ``Builtin (BaseT (UintT 256)) CalldataLen []`` [``View``] [``Pure``]
val () = mutability_case ("block.number default", ``External``, ``F``,
  ``[Builtin (BaseT (UintT 256)) (Env BlockNumber) []]``, ``NoneT``, ``[Pass]``,
  [``View``], [``Pure``])

(* Declarations: no pure or view constructor, no nonreentrant pure function. *)
val () = mutability_case ("constructor", ``Deploy``, ``F``, no_dflts, ``NoneT``,
  ``[Pass]``, [``Nonpayable``, ``Payable``], [``View``, ``Pure``])
val () = mutability_case ("nonreentrant", ``External``, ``T``, no_dflts,
  ``NoneT``, ``[Pass]``, [``View``], [``Pure``])

(* Arguments of external functions are calldata: no write to one
   type-checks.  Internal-function arguments are writable.  These checks run
   in runtime mode, which skips the constructor body; vyperArgWriteTypingTest
   covers constructor arguments. *)
val arg_n_write = ``[Assign (BaseTarget (NameTarget "n")) ^(uint 1)]``
val () = mutability_case ("external argument write", ``External``, ``F``,
  no_dflts, ``NoneT``, arg_n_write, [], [``Nonpayable``, ``Payable``])
val () = mutability_case ("external argument augmented assignment",
  ``External``, ``F``, no_dflts, ``NoneT``,
  ``[AugAssign (BaseT (UintT 256)) (NameTarget "n") Add ^(uint 1)]``,
  [], [``Nonpayable``])
val () = mutability_case ("internal argument write", ``Internal``, ``F``,
  no_dflts, ``NoneT``, arg_n_write, [``Pure``, ``Nonpayable``], [])

(* A module that nothing initializes has no storage in the layout.  Its
   functions that no live function calls are not checked, so get_x and the
   external set_x need no slot for x; a live function that reaches x is
   rejected. *)
fun uninit_modules main_callee mid_callee =
  ``[(NONE,
      [FunctionDecl External View F F "f" [("a", BaseT (UintT 256))] []
         (BaseT (UintT 256))
         [Return (SOME (Call (BaseT (UintT 256)) (IntCall F ^main_callee)
                          [Name (BaseT (UintT 256)) "a"] NONE))]]);
     (SOME 1,
      [VariableDecl Private Storage "x" (BaseT (UintT 256)) NONE;
       FunctionDecl Internal View F F "get_x" [("a", BaseT (UintT 256))] []
         (BaseT (UintT 256))
         [Return (SOME (TopLevelName (BaseT (UintT 256)) (SOME 1, "x")))];
       FunctionDecl External Nonpayable F F "set_x" [("a", BaseT (UintT 256))]
         [] NoneT
         [Assign (BaseTarget (TopLevelNameTarget (SOME 1, "x")))
            (Name (BaseT (UintT 256)) "a")];
       FunctionDecl Internal Pure F F "double" [("a", BaseT (UintT 256))] []
         (BaseT (UintT 256))
         [Return (SOME (Builtin (BaseT (UintT 256)) (Bop Mul)
                          [Literal (BaseT (UintT 256)) (IntL 2);
                           Name (BaseT (UintT 256)) "a"]))]]);
     (SOME 2,
      [FunctionDecl Internal Pure F F "quad" [("a", BaseT (UintT 256))] []
         (BaseT (UintT 256))
         [Return (SOME (Call (BaseT (UintT 256)) (IntCall F ^mid_callee)
                          [Name (BaseT (UintT 256)) "a"] NONE))]])]
    : (num option # toplevel list) list``
val lib_double = ``(SOME 1, "double") : num option # string``
val lib_get_x = ``(SOME 1, "get_x") : num option # string``
val mid_quad = ``(SOME 2, "quad") : num option # string``
val lib_x_layouts =
  ``([((0w : address),
       ([((SOME 1, "x"), 0)] : storage_layout, [] : storage_layout))]
      : (address # (storage_layout # storage_layout)) list)``

val () = check_accepts "uninitialized module, pure helper" false
  empty_layouts (uninit_modules lib_double lib_double)
val () = check_accepts "uninitialized module, pure helper (deploy)" true
  empty_layouts (uninit_modules lib_double lib_double)
val () = check_rejects empty_layouts (uninit_modules lib_get_x lib_double)
val () = check_accepts "initialized module, state read" false
  lib_x_layouts (uninit_modules lib_get_x lib_double)
(* Through a stateless module: main calls quad, which calls into lib. *)
val () = check_accepts "uninitialized module behind a stateless one" false
  empty_layouts (uninit_modules mid_quad lib_double)
val () = check_rejects empty_layouts (uninit_modules mid_quad lib_get_x)

(* The transient and HashMap arms: lib's only state is t or m, and read
   reaches it.  Without a slot lib is not allocated, so its external set is
   not checked; with one, set is checked and read is accepted. *)
fun uninit_state_modules decls read_expr set_stmt callee = let
  val lib = listSyntax.mk_list (decls @
    [``FunctionDecl Internal View F F "read" [("a", BaseT (UintT 256))] []
         (BaseT (UintT 256)) [Return (SOME ^read_expr)]``,
     ``FunctionDecl External Nonpayable F F "set" [("a", BaseT (UintT 256))]
         [] NoneT [^set_stmt]``,
     ``FunctionDecl Internal Pure F F "double" [("a", BaseT (UintT 256))] []
         (BaseT (UintT 256))
         [Return (SOME (Builtin (BaseT (UintT 256)) (Bop Mul)
                          [Literal (BaseT (UintT 256)) (IntL 2);
                           Name (BaseT (UintT 256)) "a"]))]``], ``:toplevel``)
in
  ``[(NONE,
      [FunctionDecl External View F F "f" [("a", BaseT (UintT 256))] []
         (BaseT (UintT 256))
         [Return (SOME (Call (BaseT (UintT 256)) (IntCall F (SOME 1, ^callee))
                          [Name (BaseT (UintT 256)) "a"] NONE))]]);
     (SOME 1, ^lib)]
    : (num option # toplevel list) list``
end
fun check_rejects_in in_deploy layouts mods = assert_none
  (vyperCheckContractLib.check_contract_conv
     ``check_contract ^in_deploy ^layouts ^zero_address ^mods``)
fun check_state_arm label decl read_expr set_stmt slot_layouts = let
  val mods = uninit_state_modules decl read_expr set_stmt
in
  check_accepts (label ^ ", pure helper") false empty_layouts
    (mods ``"double"``);
  check_accepts (label ^ ", pure helper (deploy)") true empty_layouts
    (mods ``"double"``);
  check_rejects_in ``F`` empty_layouts (mods ``"read"``);
  check_rejects_in ``T`` empty_layouts (mods ``"read"``);
  check_accepts (label ^ ", allocated") false slot_layouts (mods ``"read"``)
end
val () = check_state_arm "uninitialized transient"
  [``VariableDecl Private Transient "t" (BaseT (UintT 256)) NONE``]
  ``TopLevelName (BaseT (UintT 256)) (SOME 1, "t")``
  ``Assign (BaseTarget (TopLevelNameTarget (SOME 1, "t")))
      (Name (BaseT (UintT 256)) "a")``
  ``([((0w : address),
       ([] : storage_layout, [((SOME 1, "t"), 0)] : storage_layout))]
      : (address # (storage_layout # storage_layout)) list)``
val () = check_state_arm "uninitialized HashMap"
  [``HashMapDecl Private F "m" (BaseT (UintT 256)) (Type (BaseT (UintT 256)))
      NONE``]
  ``Subscript (BaseT (UintT 256)) (TopLevelName NoneT (SOME 1, "m"))
      (Name (BaseT (UintT 256)) "a")``
  ``Assign (BaseTarget (SubscriptTarget (TopLevelNameTarget (SOME 1, "m"))
                         (Name (BaseT (UintT 256)) "a")))
      (Name (BaseT (UintT 256)) "a")``
  ``([((0w : address),
       ([((SOME 1, "m"), 0)] : storage_layout, [] : storage_layout))]
      : (address # (storage_layout # storage_layout)) list)``

(* A module with a slot for x but not for y is not allocated: set, which
   writes y, is not checked. *)
val () = check_accepts "partially allocated module" false
  ``([((0w : address),
       ([((SOME 1, "x"), 0)] : storage_layout, [] : storage_layout))]
      : (address # (storage_layout # storage_layout)) list)``
  (uninit_state_modules
     [``VariableDecl Private Storage "x" (BaseT (UintT 256)) NONE``,
      ``VariableDecl Private Storage "y" (BaseT (UintT 256)) NONE``]
     ``TopLevelName (BaseT (UintT 256)) (SOME 1, "x")``
     ``Assign (BaseTarget (TopLevelNameTarget (SOME 1, "y")))
         (Name (BaseT (UintT 256)) "a")``
     ``"double"``)

(* The main module's storage must have slots. *)
val () = check_rejects empty_layouts
  ``[(NONE,
      [VariableDecl Private Storage "x" (BaseT (UintT 256)) NONE;
       FunctionDecl External Pure F F "f" [] [] (BaseT (UintT 256))
         [Return (SOME (Literal (BaseT (UintT 256)) (IntL 1)))]])]
    : (num option # toplevel list) list``

val fallback_export_modules =
  ``[(NONE, []);
     (SOME 1, [FunctionDecl External Nonpayable F F "__default__" [] [] NoneT []])]
    : (num option # toplevel list) list``

(* Stateful exports need an allocated module. A stateless fallback needs no slots. *)
Theorem exports_ok_uninitialized_module:
  ~exports_ok ^empty_layouts ^zero_address
     ^(uninit_modules lib_double lib_double) [("set_x", 1)] /\
  exports_ok ^lib_x_layouts ^zero_address
     ^(uninit_modules lib_double lib_double) [("set_x", 1)] /\
  exports_ok ^empty_layouts ^zero_address ^fallback_export_modules [("__default__", 1)]
Proof
  CONV_TAC vyperCheckContractLib.check_contract_conv
QED

Theorem exports_ok_unresolved_export:
  ~exports_ok ^empty_layouts ^zero_address ^fallback_export_modules [("missing", 1)] /\
  ~exports_ok ^empty_layouts ^zero_address
    ^(uninit_modules lib_double lib_double) [("quad", 2)]
Proof
  CONV_TAC vyperCheckContractLib.check_contract_conv
QED

(* Fallback exports have no selector, so this checks name uniqueness directly. *)
Theorem exports_ok_duplicate_export_name:
  ~exports_ok ^empty_layouts ^zero_address ^fallback_export_modules
    [("__default__", 1); ("__default__", 1)]
Proof
  CONV_TAC vyperCheckContractLib.check_contract_conv
QED

(* Main and exported entry points can reach the same imported state through
   different call paths. A pure export from that import uses no state. *)
fun immutable_ownership_modules slot main =
  ``[(NONE, ^main);
     (SOME 1,
      [VariableDecl Private Immutable "imm" ^u256 ^slot;
       FunctionDecl Deploy Nonpayable F F "__init__" [] [] NoneT
         [Assign (BaseTarget (TopLevelNameTarget (SOME 1,"imm"))) ^(uint 7)];
       FunctionDecl Internal View F F "read" [] [] ^u256
         [Return (SOME (TopLevelName ^u256 (SOME 1,"imm")))];
       FunctionDecl External View F F "exported_read" [] [] ^u256
         [Return (SOME (Call ^u256 (IntCall F (SOME 1,"read")) [] NONE))];
       FunctionDecl External Pure F F "entry" [] [] ^u256
         [Return (SOME ^(uint 5))]])] : (num option # toplevel list) list``

val main_reads_import =
  ``[FunctionDecl External View F F "main_read" [] [] ^u256
       [Return (SOME (Call ^u256 (IntCall F (SOME 1,"read")) [] NONE))]]``

val () = check_rejects empty_layouts
  (immutable_ownership_modules ``NONE : num option`` main_reads_import)
val () = check_accepts "main reads allocated imported immutable" false
  empty_layouts (immutable_ownership_modules ``SOME 0 : num option`` main_reads_import)

val constructor_reads_import =
  ``[FunctionDecl Deploy Nonpayable F F "__init__" [] [] NoneT
       [AnnAssign "x" ^u256 (Call ^u256 (IntCall F (SOME 1,"read")) [] NONE)]]``

val () = List.app (fn deploy =>
  check_rejects_in deploy empty_layouts
    (immutable_ownership_modules ``NONE : num option`` constructor_reads_import))
  [``F``, ``T``]

val dormant_immutable =
  immutable_ownership_modules ``NONE : num option`` ``[] : toplevel list``
val allocated_immutable =
  immutable_ownership_modules ``SOME 0 : num option`` ``[] : toplevel list``

fun immutable_getter_module slot =
  ``[(NONE, []); (SOME 1, [VariableDecl (Public F) Immutable "getter" ^u256 ^slot])]
    : (num option # toplevel list) list``

Theorem exports_ok_imported_immutable_ownership:
  IS_SOME (check_contract F ^empty_layouts ^zero_address ^dormant_immutable) /\
  IS_SOME (check_contract T ^empty_layouts ^zero_address ^dormant_immutable) /\
  exports_ok ^empty_layouts ^zero_address ^dormant_immutable [("entry",1)] /\
  ~exports_ok ^empty_layouts ^zero_address ^dormant_immutable [("exported_read",1)] /\
  exports_ok ^empty_layouts ^zero_address ^allocated_immutable [("exported_read",1)] /\
  ~exports_ok ^empty_layouts ^zero_address
    ^(immutable_getter_module ``NONE : num option``) [("getter",1)] /\
  exports_ok ^empty_layouts ^zero_address
    ^(immutable_getter_module ``SOME 0``) [("getter",1)]
Proof
  CONV_TAC vyperCheckContractLib.check_contract_conv
QED

(* burn(uint256) and collate_propagate_storage(bytes16) share 0x42966c68. *)
fun selector_main name =
  ``FunctionDecl External Pure F F ^(stringSyntax.fromMLstring name)
      [("a", BaseT (UintT 256))] [] NoneT []``
val selector_collate =
  ``FunctionDecl External Pure F F "collate_propagate_storage"
      [("a", BaseT (BytesT (Fixed 16)))] [] NoneT []``
fun selector_modules name lib =
  ``[(NONE, [^(selector_main name)]); (SOME 1, ^lib)]
    : (num option # toplevel list) list``
val selector_exports = ``[("collate_propagate_storage", 1n)]``
val selector_collision_modules = selector_modules "burn" ``[^selector_collate]``

(* Neither main member has a selector. Vyper also rejects the private
   constant clash when it constructs the module namespace. *)
Theorem exports_ok_main_member_clash:
  ~exports_ok ^empty_layouts ^zero_address
    [(NONE, [FunctionDecl Internal Pure F F "collate_propagate_storage" [] [] NoneT []]);
     (SOME 1, [^selector_collate])]
    ^selector_exports /\
  ~exports_ok ^empty_layouts ^zero_address
    [(NONE, [VariableDecl Private
      (Constant (Literal (BaseT (UintT 256)) (IntL 42)) NONE)
      "collate_propagate_storage" (BaseT (UintT 256)) NONE]);
     (SOME 1, [^selector_collate])]
    ^selector_exports
Proof
  CONV_TAC vyperCheckContractLib.check_contract_conv
QED

Theorem exports_ok_function_selector_collision:
  IS_SOME (check_contract F ^empty_layouts ^zero_address
             ^selector_collision_modules) /\
  ~exports_ok ^empty_layouts ^zero_address ^selector_collision_modules
     ^selector_exports
Proof
  CONV_TAC vyperCheckContractLib.check_contract_conv
QED

val selector_renamed_modules = selector_modules "burn_safe" ``[^selector_collate]``
Theorem exports_ok_renamed_selector_accepted:
  IS_SOME (check_contract F ^empty_layouts ^zero_address
             ^selector_renamed_modules) /\
  exports_ok ^empty_layouts ^zero_address ^selector_renamed_modules
     ^selector_exports
Proof
  CONV_TAC vyperCheckContractLib.check_contract_conv
QED

val selector_default_modules = selector_modules "burn"
  ``[FunctionDecl External Pure F F "collate_propagate_storage"
       [("a", BaseT (BytesT (Fixed 16))); ("b", BaseT (UintT 256))]
       [Literal (BaseT (UintT 256)) (IntL 0)] NoneT []]``
Theorem exports_ok_default_prefix_selector_collision:
  IS_SOME (check_contract F ^empty_layouts ^zero_address
             ^selector_default_modules) /\
  ~exports_ok ^empty_layouts ^zero_address ^selector_default_modules
     ^selector_exports
Proof
  CONV_TAC vyperCheckContractLib.check_contract_conv
QED

val selector_getter_modules = selector_modules "burn"
  ``[HashMapDecl (Public F) F "collate_propagate_storage"
       (BaseT (BytesT (Fixed 16))) (Type (BaseT (UintT 256))) NONE]``
val selector_getter_layouts =
  ``([((0w : address),
       ([((SOME 1, "collate_propagate_storage"), 0)] : storage_layout,
        [] : storage_layout))]
      : (address # (storage_layout # storage_layout)) list)``
Theorem exports_ok_getter_selector_collision:
  IS_SOME (check_contract F ^selector_getter_layouts ^zero_address
             ^selector_getter_modules) /\
  ~exports_ok ^selector_getter_layouts ^zero_address ^selector_getter_modules
     ^selector_exports
Proof
  CONV_TAC vyperCheckContractLib.check_contract_conv
QED

val selector_unexported_modules = selector_modules "burn"
  ``[^selector_collate; FunctionDecl External Pure F F "safe" [] [] NoneT []]``
Theorem exports_ok_unexported_selector_accepted:
  IS_SOME (check_contract F ^empty_layouts ^zero_address
             ^selector_unexported_modules) /\
  exports_ok ^empty_layouts ^zero_address ^selector_unexported_modules
     [("safe", 1)]
Proof
  CONV_TAC vyperCheckContractLib.check_contract_conv
QED

Theorem check_contract_main_selector_collision:
  check_contract F ^empty_layouts ^zero_address
    [(NONE, [^(selector_main "burn"); ^selector_collate])] = NONE
Proof
  CONV_TAC vyperCheckContractLib.check_contract_conv
QED

(* Operator forms Vyper rejects, where the compiled code would not compute
   what the semantics does: ** with neither a literal base nor a non-negative
   literal exponent, unary minus on an unsigned type, << on a type narrower
   than 256 bits, a shift amount that can be negative, and ExpMod, which no
   frontend produces. The neighbouring forms that stay accepted follow; those
   Vyper itself accepts are in tests/fixtures/check_contract/operator_forms.vy. *)
val u8 = ``BaseT (UintT 8)``
val i8 = ``BaseT (IntT 8)``
val i128 = ``BaseT (IntT 128)``
val i256 = ``BaseT (IntT 256)``
val bool_ty = ``BaseT BoolT``
fun op_lit ty n =
  ``Literal ^ty (IntL ^(intSyntax.term_of_int (Arbint.fromInt n)))``
fun op_name ty id = ``Name ^ty ^(stringSyntax.fromMLstring id)``
fun check_operator_function params ret_ty body =
  vyperCheckContractLib.check_contract_conv
    ``check_contract F ^empty_layouts ^zero_address
        [(NONE, [FunctionDecl External Pure F F "f" ^params [] ^ret_ty
                   ^body])]``
(* f(x, y) returns `x bop rhs`. *)
fun binop_function tx ty bop rhs =
  check_operator_function ``[("x", ^tx); ("y", ^ty)]`` tx
    ``[Return (SOME (Builtin ^tx (Bop ^bop) [^(op_name tx "x"); ^rhs]))]``
(* f(x, y) copies x to z, applies `z bop= rhs` and returns z. *)
fun aug_function tx ty bop rhs =
  check_operator_function ``[("x", ^tx); ("y", ^ty)]`` tx
    ``[AnnAssign "z" ^tx ^(op_name tx "x");
       AugAssign ^tx (NameTarget "z") ^bop ^rhs;
       Return (SOME ^(op_name tx "z"))]``
fun neg_function ty =
  check_operator_function ``[("x", ^ty)]`` ty
    ``[Return (SOME (Builtin ^ty vyperAST$Neg [^(op_name ty "x")]))]``

val () = List.app assert_none
  [binop_function u256 u256 ``vyperAST$Exp`` (op_name u256 "y"),
   binop_function u8 u8 ``vyperAST$Exp`` (op_name u8 "y"),
   binop_function u256 u256 ``vyperAST$Exp`` (op_lit u256 300),
   binop_function i256 i256 ``vyperAST$Exp`` (op_lit i256 ~2),
   aug_function u256 u256 ``vyperAST$Exp`` (op_name u256 "y"),
   aug_function i256 i256 ``vyperAST$Exp`` (op_lit i256 ~2),
   neg_function u256,
   neg_function u8,
   binop_function u8 u8 ``vyperAST$ShL`` (op_name u8 "y"),
   binop_function i128 i128 ``vyperAST$ShL`` (op_name i128 "y"),
   aug_function u8 u8 ``vyperAST$ShL`` (op_name u8 "y"),
   binop_function u256 i8 ``vyperAST$ShL`` (op_name i8 "y"),
   binop_function u256 i8 ``vyperAST$ShR`` (op_name i8 "y"),
   binop_function u256 i8 ``vyperAST$ShR`` (op_lit i8 ~1),
   aug_function i256 i256 ``vyperAST$ShL`` (op_name i256 "y"),
   aug_function i256 i256 ``vyperAST$ShR`` (op_name i256 "y"),
   binop_function u256 u256 ``vyperAST$ExpMod`` (op_name u256 "y")]

(* f(x, y) returns `2 ** y`. *)
val pow_literal_base_function =
  check_operator_function ``[("x", ^u256); ("y", ^u256)]`` u256
    ``[Return (SOME (Builtin ^u256 (Bop vyperAST$Exp)
                       [^(op_lit u256 2); ^(op_name u256 "y")]))]``

(* A dynamic base requires a literal exponent within its value-bit bound.
   >> of a narrow unsigned value and bitwise augmented assignments on bool
   compute what the semantics does. *)
val () = List.app assert_some
  [binop_function u256 u256 ``vyperAST$Exp`` (op_lit u256 0),
   pow_literal_base_function,
   aug_function u256 u256 ``vyperAST$Exp`` (op_lit u256 2),
   neg_function i256,
   binop_function u8 u8 ``vyperAST$ShR`` (op_name u8 "y"),
   aug_function u8 u8 ``vyperAST$ShR`` (op_lit u8 1),
   binop_function u256 i8 ``vyperAST$ShL`` (op_lit i8 4),
   binop_function i256 u256 ``vyperAST$ShL`` (op_name u256 "y"),
   binop_function i256 u8 ``vyperAST$ShR`` (op_name u8 "y"),
   aug_function bool_ty bool_ty ``vyperAST$And`` (op_name bool_ty "y"),
   aug_function bool_ty bool_ty ``vyperAST$Or`` (op_name bool_ty "y"),
   aug_function bool_ty bool_ty ``vyperAST$XOr`` (op_name bool_ty "y")]

(* Issue 565: live public getters require the global slot-zero lock only when
   their Public flag is set. Check both deployment and runtime validation. *)
fun getter_lock_case decl lock accepted in_deploy = let
  val modules = ``[(NONE,[^decl])] : (num option # toplevel list) list``
  val locks = case lock of
      NONE => ``[] : storage_layout``
    | SOME n => ``[((NONE,"$.nonreentrant_key"), ^(numSyntax.term_of_int n))] : storage_layout``
  val layouts = ``[((0w : address),
    ([((NONE,"g"),1)] : storage_layout, ^locks))]``
  val result = vyperCheckContractLib.check_contract_conv
    ``check_contract ^(if in_deploy then T else F) ^layouts
      ^zero_address ^modules``
in (if accepted then assert_some else assert_none) result end
val getter_scalar = ``VariableDecl (Public T) Storage "g"
  (BaseT (UintT 256)) (SOME 1)``
val getter_array = ``VariableDecl (Public T) Storage "g"
  (ArrayT (BaseT (UintT 256)) (Fixed 2)) (SOME 1)``
val getter_map = ``HashMapDecl (Public T) F "g"
  (BaseT AddressT) (Type (BaseT (UintT 256))) (SOME 1)``
val () = List.app (fn deploy => List.app (fn decl =>
  (getter_lock_case decl NONE false deploy;
   getter_lock_case decl (SOME 2) false deploy;
   getter_lock_case decl (SOME 0) true deploy))
  [getter_scalar, getter_array, getter_map]) [false, true]
val () = List.app (fn deploy => getter_lock_case
  ``VariableDecl (Public F) Storage "g" (BaseT (UintT 256)) (SOME 1)``
  NONE true deploy) [false, true]

(* A malformed constant/immutable flag is rejected independently of layout. *)
val () = List.app (fn decl => getter_lock_case decl (SOME 0) false false)
  [``VariableDecl (Public T) (Constant (Literal (BaseT (UintT 256)) (IntL 7)) NONE)
      "g" (BaseT (UintT 256)) NONE``,
   ``VariableDecl (Public T) Immutable "g" (BaseT (UintT 256)) NONE``]

Theorem inactive_public_getter_needs_no_lock:
  check_toplevel_body deploy [] (0w : address) [] [] art NONE
    (VariableDecl (Public T) Storage "g" (BaseT (UintT 256)) (SOME 1)) /\
  check_toplevel_body deploy [] (0w : address) [] [] art NONE
    (HashMapDecl (Public T) F "g" (BaseT AddressT)
      (Type (BaseT (UintT 256))) (SOME 1))
Proof
  simp[check_toplevel_body_def, function_live_def]
QED

val imported_lock_entry =
  ``FunctionDecl External View T F "locked" [] [] NoneT [Pass]``
val declaration_free_lock_module =
  ``[(NONE, []); (SOME 1, [^imported_lock_entry])]
     : (num option # toplevel list) list``
val unallocated_lock_module =
  ``[(NONE, []);
     (SOME 1, [VariableDecl Private Storage "x" ^u256 NONE;
               ^imported_lock_entry])] : (num option # toplevel list) list``
val lock_only_layout =
  ``[((0w : address), ([], [((NONE,"$.nonreentrant_key"),0)]))]
     : (address # (storage_layout # storage_layout)) list``
fun immutable_lock_module slot =
  ``[(NONE, []);
     (SOME 1, [VariableDecl Private Immutable "x" ^u256 ^slot;
               ^imported_lock_entry])] : (num option # toplevel list) list``
val unallocated_immutable_lock_module = immutable_lock_module ``NONE : num option``

Theorem imported_lock_liveness:
  IS_SOME (check_contract F ^empty_layouts ^zero_address ^unallocated_lock_module) /\
  ~IS_SOME (check_contract F ^lib_x_layouts ^zero_address ^unallocated_lock_module) /\
  IS_SOME (check_contract F ^lock_only_layout ^zero_address
             ^declaration_free_lock_module) /\
  exports_ok ^lock_only_layout ^zero_address ^declaration_free_lock_module [("locked",1)] /\
  IS_SOME (check_contract F ^lock_only_layout ^zero_address
             ^unallocated_immutable_lock_module) /\
  ~exports_ok ^lock_only_layout ^zero_address ^unallocated_immutable_lock_module [("locked",1)] /\
  exports_ok ^lock_only_layout ^zero_address ^(immutable_lock_module ``SOME 0``) [("locked",1)]
Proof
  CONV_TAC vyperCheckContractLib.check_contract_conv
QED

(* Each collision has an accepted control differing only in its getter name
   or omitted-default prefix. Check the full checker in both modes. *)
fun check_selector_decls in_deploy layouts decls =
  vyperCheckContractLib.check_contract_conv
    ``check_contract ^(if in_deploy then T else F) ^layouts ^zero_address
        [(NONE, ^decls)]``

(* Literal ranges carry the exact positive span, even when that span does not
   fit the loop variable's signed type. *)
fun literal_range_check in_deploy ty start finish count =
  check_selector_decls in_deploy empty_layouts
    ``[FunctionDecl ^(if in_deploy then ``Deploy`` else ``External``)
         Nonpayable F F ^(if in_deploy then ``"__init__"`` else ``"f"``)
         [] [] NoneT
         [For "i" ^ty
            (Range (Literal ^ty (IntL ^(intSyntax.term_of_int (Arbint.fromInt start))))
                   (Literal ^ty (IntL ^(intSyntax.term_of_int (Arbint.fromInt finish)))))
            ^(numSyntax.term_of_int count) [Pass]]]``

val () = List.app (fn deploy =>
  (List.app (fn (start, finish, count) =>
     assert_none (literal_range_check deploy u256 start finish count))
     [(2,1,0), (2,2,0), (2,3,0), (2,3,2)];
   assert_some (literal_range_check deploy u256 2 3 1);
   assert_some (literal_range_check deploy ``BaseT (IntT 8)`` (~128) 127 255)))
  [false,true]

(* Array loops use the type's maximum bound, including when a dynamic array
   currently contains fewer elements. *)
fun array_bound_check in_deploy bd count = let
  val arr = ``ArrayT ^u256 ^bd``
in
  check_selector_decls in_deploy empty_layouts
    ``[FunctionDecl ^(if in_deploy then ``Deploy`` else ``External``)
         Nonpayable F F ^(if in_deploy then ``"__init__"`` else ``"f"``)
         [] [] NoneT
         [AnnAssign "xs" ^arr
            (Builtin ^arr (MakeArray (SOME ^u256) ^bd)
               [^(const_lit 1); ^(const_lit 2)]);
          For "i" ^u256 (Array (Name ^arr "xs"))
            ^(numSyntax.term_of_int count) [Pass]]]``
end

val () = List.app (fn deploy => List.app (fn (bd, count) =>
  (assert_some (array_bound_check deploy bd count);
   List.app (fn mismatch =>
     assert_none (array_bound_check deploy bd mismatch))
     [0, count - 1, count + 1]))
  [(``Fixed 2``, 2), (``Dynamic 3``, 3)]) [false,true]

(* A valid lock layout must not make a guarded constructor legal. Headers
   are checked in runtime mode too, when the constructor body is inactive. *)
val () = List.app (fn deploy => List.app (fn layouts =>
  (assert_none (check_selector_decls deploy layouts
     ``[FunctionDecl Deploy Nonpayable T F "__init__" [] [] NoneT [Pass]]``);
   assert_some (check_selector_decls deploy layouts
     ``[FunctionDecl Deploy Nonpayable F F "__init__" [] [] NoneT [Pass]]``)))
  [empty_layouts,
   ``[(0w : address,
       ([] : storage_layout,
        [((NONE,"$.nonreentrant_key"),0)] : storage_layout))]``])
  [false,true]

Theorem check_contract_deploy_rejects_external_constructor_call:
  check_contract T ^empty_layouts ^zero_address
    [(NONE,[FunctionDecl Deploy Nonpayable F F "__init__" [] [] NoneT [Pass];
            FunctionDecl External Nonpayable F F "run" [] [] NoneT
              [Expr (Call NoneT (IntCall F (NONE,"__init__")) [] NONE)]])] = NONE
Proof
  CONV_TAC vyperCheckContractLib.check_contract_conv
QED

val () = List.app (fn in_deploy =>
  (List.app (fn (name, expect) => let
     val layouts =
       ``([((0w : address),
            ([((NONE, ^name), 0)] : storage_layout, [] : storage_layout))]
           : (address # (storage_layout # storage_layout)) list)``
     val decls =
       ``[FunctionDecl External Nonpayable F F "burn"
            [("a", BaseT (UintT 256))] [] NoneT [];
          HashMapDecl (Public F) F ^name (BaseT (BytesT (Fixed 16)))
            (Type (BaseT (UintT 256))) (SOME 0)]``
   in
     expect (check_selector_decls in_deploy layouts decls)
   end)
   [(``"collate_propagate_storage"``, assert_none),
    (``"stored"``, assert_some)];
   List.app (fn (dflts, expect) =>
     expect (check_selector_decls in_deploy empty_layouts
       ``[FunctionDecl External Nonpayable F F "burn"
            [("a", BaseT (UintT 256)); ("b", BaseT (UintT 256))]
            ^dflts NoneT [];
          FunctionDecl External Nonpayable F F "collate_propagate_storage"
            [("a", BaseT (BytesT (Fixed 16)))] [] NoneT []]``))
   [(``[Literal (BaseT (UintT 256)) (IntL 0)]``, assert_none),
    (``([] : expr list)``, assert_some)])) [false, true]

(* Vyper reports NamespaceCollision for repeated self members, independently
   of function visibility, variable visibility, declaration order or mode.
   Renaming only the second member makes each control acceptable. A `@deploy`
   function is always `__init__`, so deploy visibility is not varied here. *)
fun self_member_function vis name =
  ``FunctionDecl ^vis Nonpayable F F ^name [] [] NoneT []``

fun self_member_variable vis name =
  ``VariableDecl ^vis Storage ^name (BaseT (UintT 256)) (SOME 0)``

fun self_member_hashmap vis name =
  ``HashMapDecl ^vis F ^name (BaseT (UintT 256))
      (Type (BaseT (UintT 256))) (SOME 0)``

val self_member_layouts =
  ``[((0w : address),
      ([((NONE,"foo"),0); ((NONE,"bar"),0)] : storage_layout,
       [] : storage_layout))]``

val () = List.app (fn in_deploy =>
  List.app (fn (first, second) =>
    List.app (fn reverse_order =>
      List.app (fn (name, expect) => let
        val a = first ``"foo"``
        val b = second name
        val decls = if reverse_order then ``[^b; ^a]`` else ``[^a; ^b]``
      in
        expect (check_selector_decls in_deploy self_member_layouts decls)
      end) [(``"foo"``, assert_none), (``"bar"``, assert_some)])
      [false, true])
    ((self_member_function ``Internal``, self_member_function ``External``) ::
     List.concat (map (fn vis => map (fn variable =>
       (self_member_function vis, variable))
       [self_member_variable ``Private``, self_member_variable ``Public F``,
        self_member_hashmap ``Private``, self_member_hashmap ``Public F``])
       [``Internal``, ``External``]))) [false, true]

fun import_call_modules main_helpers import_helpers target =
  ``[(NONE, ^main_helpers ++
       [FunctionDecl External Pure F F "entry" [] [] NoneT
          [Expr (Call NoneT (IntCall F (SOME 1,"run")) [] NONE)]]);
      (SOME 1, ^import_helpers ++
       [FunctionDecl Internal Pure F F "run" [] [] NoneT
          [Expr (Call NoneT (IntCall F ^target) [] NONE)]])]
    : (num option # toplevel list) list``

val no_helpers = ``[] : toplevel list``
val helper_decls =
  ``[FunctionDecl Internal Pure F F "helper" [] [] NoneT [Pass]]``
val main_helper_key = ``((NONE,"helper") : num option # string)``

val () = List.app (fn deploy =>
  (check_accepts "import calls helper defined only in main" deploy
     empty_layouts (import_call_modules helper_decls no_helpers main_helper_key);
   check_rejects_in (if deploy then T else F) empty_layouts
     (import_call_modules no_helpers helper_decls main_helper_key);
   check_accepts "import calls main helper when both modules declare it" deploy
     empty_layouts (import_call_modules helper_decls helper_decls main_helper_key);
   check_accepts "import calls qualified helper when both modules declare it" deploy
     empty_layouts (import_call_modules helper_decls helper_decls
       ``((SOME 1,"helper") : num option # string)``);
   check_accepts "import calls its own qualified helper" deploy
     empty_layouts (import_call_modules no_helpers helper_decls
       ``((SOME 1,"helper") : num option # string)``)))
  [false, true]

Theorem imported_main_constructor_namespace_rejected:
  ~contract_namespaces_ok T
    ^(import_call_modules
       ``[FunctionDecl Deploy Nonpayable F F "__init__" [] [] NoneT [Pass]]``
       no_helpers ``((NONE,"__init__") : num option # string)``)
Proof
  simp[contract_namespaces_ok_def,
       vyperImportRefsTheory.imported_toplevel_refs_ok_def,
       vyperImportRefsTheory.imported_stmt_refs_ok_def,
       vyperImportRefsTheory.imported_expr_refs_ok_def,
       vyperImportRefsTheory.imported_call_refs_ok_def]
QED

(* Linked units must have a main entry, even when all storage and code
   belong to imports. *)
val () = let
  val layouts =
    ``[(^zero_address,
        ([((SOME 1,"s"),1)] : storage_layout, [] : storage_layout))]``
  val imports =
    ``[(SOME 1,
         [VariableDecl Private Storage "s" ^u256 (SOME 1);
          FunctionDecl External Nonpayable F F "entry" [] [] ^u256
            [Return (SOME (Literal ^u256 (IntL 101)))]]);
       (SOME 2,[VariableDecl Private Storage "s" ^u256 NONE])]
      : (num option # toplevel list) list``
  val with_main = ``(NONE, []) :: ^imports``
in
  check_rejects_in ``F`` layouts imports;
  check_rejects_in ``T`` layouts imports;
  check_accepts "imports with empty main (runtime)" false layouts with_main;
  check_accepts "imports with empty main (deploy)" true layouts with_main
end

val () = cv_auto_trans contract_namespaces_ok_def;

(* In the local ABI environment the qualified struct becomes an empty tuple,
   causing a collision at 0x3a3b86bc. The linked environment instead resolves
   the struct to a tuple containing uint256. *)
local
  fun imported_selectors name =
    ``[StructDecl "Arg" [("value", ^u256)];
       FunctionDecl External Pure F F "struct_input_45647"
         [("a", StructT (SOME 1, "Arg"))] [] NoneT [];
       ^(selector_main name)]``
  val colliding = imported_selectors "uint_input_59157"
  fun linked tls = ``[(NONE, []); (SOME 1, ^tls)]``
in
Theorem imported_selectors_collide_only_in_local_type_env:
  ~ALL_DISTINCT (abi_external_method_ids (type_env ^colliding) ^colliding) /\
  ALL_DISTINCT
    (abi_external_method_ids (type_env_all_modules ^(linked colliding)) ^colliding)
Proof
  CONV_TAC vyperCheckContractLib.check_contract_conv
QED

val () = check_rejects empty_layouts (linked colliding)
val () = check_accepts "distinct imported selectors" false empty_layouts
  (linked (imported_selectors "uint_input_59158"))
end

val () = let
  val modules = ``[(NONE, []);
    (SOME 1, [StructDecl "Inner" [("amount", BaseT DecimalT)];
              StructDecl "Outer" [("inner", StructT (SOME 1, "Inner"))]])]``
  val selector =
    ``abi_method_id (type_env_all_modules ^modules) "probe"
        [StructT (SOME 1, "Outer")]``
  val staged = vyperCheckContractLib.check_contract_conv selector
  val direct = cv_transLib.cv_eval selector
in
  if aconv (concl staged) (concl direct) then ()
  else raise Fail ("unexpected selector for nested decimal struct: " ^
                   thm_to_string staged)
end

(* The struct keys are distinct pairs. A dot in the main name would make
   their lowered names coincide. The control changes only that name. *)
local
  fun dotted_name_modules name =
    ``[(NONE, [StructDecl ^(stringSyntax.fromMLstring name) [("value", ^u256)]]);
       (SOME 1, [StructDecl "foo" [("value", ^u256)]])]``
in
val () = check_rejects empty_layouts (dotted_name_modules "1.foo")
val () = check_accepts "dot-free main and imported declarations" false
  empty_layouts (dotted_name_modules "foo")
end

Theorem cross_visibility_self_member_clash_cv:
  ~contract_namespaces_ok F
    [(NONE, [FunctionDecl Internal Nonpayable F F "foo" [] [] NoneT [];
             FunctionDecl External Nonpayable F F "foo" [] [] NoneT []])]
Proof
  CONV_TAC cv_eval
QED

(* Like Vyper (ImmutableViolation "Cannot modify loop variable"), a loop
   body may not write the array it iterates over: the evaluator iterates
   over a copy, the compiled loop reads the array in place.
     xs: uint256[2] = [0, 1]
     out: uint256 = 0
     for i: uint256 in xs:
         xs[1] = 2      # rejected; accepted without this line
         out = i
     return out *)
fun iterated_write_function writes = let
  val arr = ``ArrayT (BaseT (UintT 256)) (Fixed 2)``
in
  one_fn ``[] : (string # type) list`` u256
    ``[AnnAssign "xs" ^arr
         (Builtin ^arr (MakeArray (SOME ^u256) (Fixed 2))
            [^(op_lit u256 0); ^(op_lit u256 1)]);
       AnnAssign "out" ^u256 ^(op_lit u256 0);
       For "i" ^u256 (Array (Name ^arr "xs")) 2
         (^writes ++
          [Assign (BaseTarget (NameTarget "out")) (Name ^u256 "i")]);
       Return (SOME (Name ^u256 "out"))]``
end
val () = check_rejects empty_layouts (iterated_write_function
  ``[Assign (BaseTarget (SubscriptTarget (NameTarget "xs") ^(op_lit u256 1)))
       ^(op_lit u256 2)]``)
val () = check_accepts "loop without iterated array write" false empty_layouts
  (iterated_write_function ``[] : stmt list``)

(* Nor may it call a function that writes the iterated array, directly or
   through further internal calls: Vyper's test_modify_iterator_function_call
   and test_modify_iterator_recursive_function_call
   (tests/unit/semantics/analysis/test_for_loop.py).
     a: uint256[3]
     b: uint256[3]
     d: DynArray[uint256, 3]
     @internal
     def foo():
         self.a[0] = 1     # accepted with self.b[0] = 1
     @internal
     def bar():
         self.foo()
     @internal
     def baz():
         for i: uint256 in self.a:
             self.foo()    # or self.bar()
   The loop may also sit inside an if or another loop.  A call evaluates
   the callee's omitted default arguments, so a default that pops the
   iterated array counts too (Vyper rejects such a default as not
   constant).  A callee's own locals are not the caller's: a loop over a
   local xs may call a function that writes its own local xs. *)
val arr3 = ``ArrayT (BaseT (UintT 256)) (Fixed 3)``
val dyn3 = ``ArrayT (BaseT (UintT 256)) (Dynamic 3)``
val zeros3 = ``Builtin ^arr3 (MakeArray (SOME ^u256) (Fixed 3))
                 [^(op_lit u256 0); ^(op_lit u256 0); ^(op_lit u256 0)]``
val loop_call_layouts =
  ``([((0w : address),
       ([((NONE, "a"), 0); ((NONE, "b"), 3); ((NONE, "d"), 6)]
          : storage_layout,
        [] : storage_layout))]
      : (address # (storage_layout # storage_layout)) list)``
fun element_write tgt =
  ``Assign (BaseTarget (SubscriptTarget ^tgt ^(op_lit u256 0)))
      ^(op_lit u256 1)``
fun internal_fn name args dflts body =
  ``FunctionDecl Internal Nonpayable F F ^(stringSyntax.fromMLstring name)
      ^args ^dflts NoneT ^body``
fun plain_fn name body =
  internal_fn name ``[] : (string # type) list`` ``[] : expr list`` body
fun loop_call_modules foo baz_body =
  ``[(NONE,
      [VariableDecl Private Storage "a" ^arr3 (SOME 0);
       VariableDecl Private Storage "b" ^arr3 (SOME 3);
       VariableDecl Private Storage "d" ^dyn3 (SOME 6);
       ^foo;
       ^(plain_fn "bar"
           ``[Expr (Call NoneT (IntCall F (NONE, "foo")) [] NONE)]``);
       ^(plain_fn "baz" baz_body)])]
    : (num option # toplevel list) list``
fun state_var var = ``(NONE : num option, ^(stringSyntax.fromMLstring var))``
fun loop_calling ty var callee =
  ``For "i" ^u256 (Array (TopLevelName ^ty ^(state_var var))) 3
      [Expr (Call NoneT (IntCall F (NONE, ^(stringSyntax.fromMLstring callee)))
         [] NONE)]``
fun writing_foo var =
  plain_fn "foo" ``[^(element_write ``TopLevelNameTarget ^(state_var var)``)]``
(* def foo(x: uint256 = self.d.pop()): pass *)
val popping_default_foo =
  internal_fn "foo" ``[("x", ^u256)]``
    ``[Pop ^u256 (TopLevelNameTarget (NONE, "d"))]`` ``[Pass]``
fun in_if s = ``[If (Literal (BaseT BoolT) (BoolL T)) [^s] []]``
fun in_loop s =
  ``[For "j" ^u256 (Array (TopLevelName ^arr3 (NONE, "b"))) 3 [^s]]``
val () = List.app (fn callee =>
  (check_rejects loop_call_layouts
     (loop_call_modules (writing_foo "a")
        ``[^(loop_calling arr3 "a" callee)]``);
   check_accepts ("loop calling " ^ callee ^ " without iterated array write")
     false loop_call_layouts
     (loop_call_modules (writing_foo "b")
        ``[^(loop_calling arr3 "a" callee)]``)))
  ["foo", "bar"]
val () = List.app (fn wrap =>
  check_rejects loop_call_layouts
    (loop_call_modules (writing_foo "a") (wrap (loop_calling arr3 "a" "foo"))))
  [in_if, in_loop]
val () = check_rejects loop_call_layouts
  (loop_call_modules popping_default_foo ``[^(loop_calling dyn3 "d" "foo")]``)
(* Effectful defaults are rejected even when they pop a different array. *)
val () = check_rejects loop_call_layouts
  (loop_call_modules popping_default_foo ``[^(loop_calling arr3 "a" "foo")]``)
val () = check_accepts "loop over a local calling a local write" false
  loop_call_layouts
  (loop_call_modules
     (plain_fn "foo"
        ``[AnnAssign "xs" ^arr3 ^zeros3; ^(element_write ``NameTarget "xs"``)]``)
     ``[AnnAssign "xs" ^arr3 ^zeros3;
        For "i" ^u256 (Array (Name ^arr3 "xs")) 3
          [Expr (Call NoneT (IntCall F (NONE, "foo")) [] NONE)]]``)

(* A computed range bound must be positive and fit the loop variable's type. *)
Theorem range_computed_bound_typing:
  type_stmt (artifact_env empty_contract_type_artifact [] NONE) NoneT
    (For "i" (BaseT (UintT 256))
      (Range (TypeBuiltin (BaseT (UintT 256)) Empty (BaseT (UintT 256)) [])
             (Literal (BaseT (UintT 256)) (IntL 2))) (2 ** 256) [Pass]) = NONE /\
  IS_SOME (type_stmt (artifact_env empty_contract_type_artifact [] NONE) NoneT
    (For "i" (BaseT (UintT 256))
      (Range (TypeBuiltin (BaseT (UintT 256)) Empty (BaseT (UintT 256)) [])
             (Literal (BaseT (UintT 256)) (IntL 2))) 1 [Pass])) /\
  IS_SOME (type_stmt (artifact_env empty_contract_type_artifact [] NONE) NoneT
    (For "i" (BaseT (IntT 8))
      (Range (Literal (BaseT (IntT 8)) (IntL (-128)))
             (Literal (BaseT (IntT 8)) (IntL 127))) 255 [Pass]))
Proof
  EVAL_TAC
QED
(* Nested assignment targets reach a codegen panic in both pinned Python
   backends, for both abi_decode and internal-call RHSs. Complex values in
   flat targets remain valid; the restriction concerns targets, not types. *)
val unpack_pair_ty = ``TupleT [^u256; ^u256]``
val unpack_nested_ty = ``TupleT [^u256; ^unpack_pair_ty]``
val unpack_deep_ty = ``TupleT [^u256; ^unpack_nested_ty]``
val unpack_nested_target =
  ``TupleTarget [BaseTarget (NameTarget "a");
       TupleTarget [BaseTarget (NameTarget "b"); BaseTarget (NameTarget "c")]]``
val unpack_deep_target =
  ``TupleTarget [BaseTarget (NameTarget "a");
       TupleTarget [BaseTarget (NameTarget "b");
         TupleTarget [BaseTarget (NameTarget "c"); BaseTarget (NameTarget "d")]]]``
val unpack_data_ty = ``BaseT (BytesT (Dynamic 128))``

fun unpack_modules via_call ty target locals = let
  val decoded = ``TypeBuiltin ^ty (AbiDecode F) ^ty
                    [Name ^unpack_data_ty "data"]``
  val helpers = if via_call then
    ``[FunctionDecl Internal Pure F F "g" [("data", ^unpack_data_ty)] []
         ^ty [Return (SOME ^decoded)]]``
    else ``[] : toplevel list``
  val rhs = if via_call then
    ``Call ^ty (IntCall F (NONE, "g")) [Name ^unpack_data_ty "data"] NONE``
    else decoded
in
  ``[(NONE, ^helpers ++
       [FunctionDecl External Nonpayable F F "f"
          [("data", ^unpack_data_ty)] [] ^u256
          (^locals ++ [Assign ^target ^rhs;
                       Return (SOME (Name ^u256 "a"))])])]
    : (num option # toplevel list) list``
end

val unpack_word_locals =
  ``[AnnAssign "a" ^u256 ^(uint 0); AnnAssign "b" ^u256 ^(uint 0);
     AnnAssign "c" ^u256 ^(uint 0); AnnAssign "d" ^u256 ^(uint 0)]``

val () = List.app (fn in_deploy =>
  List.app (fn via_call =>
    List.app (fn (ty, target) =>
      check_rejects_in (if in_deploy then ``T`` else ``F``) empty_layouts
        (unpack_modules via_call ty target unpack_word_locals))
      [(unpack_nested_ty, unpack_nested_target),
       (unpack_deep_ty, unpack_deep_target)]) [false, true]) [false, true]

val () = List.app (fn in_deploy =>
  List.app (fn via_call =>
    List.app (fn elem_ty =>
      check_accepts "flat tuple target with complex value" in_deploy empty_layouts
        (unpack_modules via_call ``TupleT [^u256; ^elem_ty]``
          ``TupleTarget [BaseTarget (NameTarget "a"); BaseTarget (NameTarget "b")]``
          ``[AnnAssign "a" ^u256 ^(uint 0);
             AnnAssign "b" ^elem_ty (TypeBuiltin ^elem_ty Empty ^elem_ty [])]``))
      [u256, ``ArrayT ^u256 (Fixed 2)``, unpack_pair_ty]) [false, true])
    [false, true]

val () = print "tuple targets: nested rejected, flat controls accepted in both modes\n"

local
  val wide_bytes = ``BaseT (BytesT (Dynamic 100))``
  val wide_string = ``BaseT (StringT 100)``
  val map_layouts =
    ``[(^zero_address, ([((NONE, "m"), 0)], []))]
      : (address # (storage_layout # storage_layout)) list``
  val map_read =
    ``[(NONE,
        [HashMapDecl Private F "m" ^b5 (Type ^u256) (SOME 0);
         FunctionDecl External View F F "f" [("x", ^wide_bytes)] [] ^u256
           [Return (SOME (Subscript ^u256 (TopLevelName NoneT (NONE, "m"))
                                        (Name ^wide_bytes "x")))]])]
      : (num option # toplevel list) list``
  fun incompatible_comparison bop =
    one_fn ``[("x", ^s5); ("y", ^wide_bytes)]`` bool_ty
      ``[Return (SOME (Builtin ^bool_ty (Bop ^bop)
          [Name ^s5 "x"; Name ^wide_bytes "y"]))]``
  val tuple_target =
    unpack_modules true ``TupleT [^u256; ^wide_bytes]``
      ``TupleTarget [BaseTarget (NameTarget "a"); BaseTarget (NameTarget "b")]``
      ``[AnnAssign "a" ^u256 ^(uint 0);
         AnnAssign "b" ^b5 (Literal ^b5 (BytesL []))]``
  val custom_error =
    ``[(NONE,
        [ErrorDecl "E" [("msg", ^s5)];
         FunctionDecl External Pure F F "f" [("x", ^wide_string)] [] NoneT
           [Raise (RaiseCustomError
             (CustomError (NONE, "E") [] [("msg", Name ^wide_string "x")]))]])]
      : (num option # toplevel list) list``
  val extcall_default =
    one_fn ``[("a", BaseT AddressT); ("x", ^wide_bytes)]`` b5
      ``[Return (SOME (Call ^b5 (ExtCall T F ("g", [], ^b5) [EKDefault])
                         [Name (BaseT AddressT) "a"; Name ^wide_bytes "x"] NONE))]``
  val function_default =
    ``[(NONE,
        [VariableDecl Private
          (Constant (Literal ^wide_string (StringL "hello")) NONE)
          "A" ^wide_string NONE;
         FunctionDecl External Pure F F "f" [("x", ^s5)]
           [TopLevelName ^wide_string (NONE, "A")] ^s5
           [Return (SOME (Name ^s5 "x"))]])]
      : (num option # toplevel list) list``
in
  val () = app (fn (label, layouts, modules) =>
      check_rejects layouts modules
      handle e => raise Fail (label ^ ": " ^ General.exnMessage e))
    [("wide map key", map_layouts, map_read),
     ("incompatible equality", empty_layouts,
      incompatible_comparison ``vyperAST$Eq``),
     ("incompatible inequality", empty_layouts,
      incompatible_comparison ``vyperAST$NotEq``),
     ("wide tuple member", empty_layouts, tuple_target),
     ("wide custom-error argument", empty_layouts, custom_error),
     ("wide external-call default", empty_layouts, extcall_default),
     ("wide function default", empty_layouts, function_default)]
end

(* Like Vyper (IteratorException "Cannot iterate over the result of a
   function call"), a loop doesn't iterate over a call's result: self.g(),
   xss.pop(), ecadd(xs, ys), empty(uint256[2]).  A list literal, a staticcall
   and a ternary over calls are not calls and are accepted.
     @internal
     @view
     def g() -> uint256[2]: return [1, 2]
     @external
     def f(c: bool, i: I) -> uint256:
         xs: uint256[2] = [1, 2]
         ys: uint256[2] = [3, 4]
         xss: DynArray[DynArray[uint256, 2], 2] = [[1]]
         out: uint256 = 0
         for x: uint256 in <iterable>:
             <writes>
             out = x
         return out *)
val iter_arr = ``ArrayT (BaseT (UintT 256)) (Fixed 2)``
val iter_dyn = ``ArrayT (BaseT (UintT 256)) (Dynamic 2)``
val iter_dyn2 = ``ArrayT ^iter_dyn (Dynamic 2)``
fun iter_lit a b =
  ``Builtin ^iter_arr (MakeArray (SOME ^u256) (Fixed 2))
      [^(op_lit u256 a); ^(op_lit u256 b)]``
fun iter_name id = ``Name ^iter_arr ^(stringSyntax.fromMLstring id)``
val iter_g = ``Call ^iter_arr (IntCall F (NONE, "g")) [] NONE``
fun iter_ifexp a b = ``IfExp ^iter_arr (Name (BaseT BoolT) "c") ^a ^b``
fun iterator_function iterator writes =
  ``[(NONE,
      [FunctionDecl Internal View F F "g" [] [] ^iter_arr
         [Return (SOME ^(iter_lit 1 2))];
       FunctionDecl External Nonpayable F F "f"
         [("c", BaseT BoolT); ("i", BaseT AddressT)] [] ^u256
         [AnnAssign "xs" ^iter_arr ^(iter_lit 1 2);
          AnnAssign "ys" ^iter_arr ^(iter_lit 3 4);
          AnnAssign "xss" ^iter_dyn2
            (Builtin ^iter_dyn2 (MakeArray (SOME ^iter_dyn) (Dynamic 2))
               [Builtin ^iter_dyn (MakeArray (SOME ^u256) (Dynamic 2))
                  [^(op_lit u256 1)]]);
          AnnAssign "out" ^u256 ^(op_lit u256 0);
          For "x" ^u256 ^iterator 2
            (^writes ++
             [Assign (BaseTarget (NameTarget "out")) (Name ^u256 "x")]);
          Return (SOME (Name ^u256 "out"))]])]
    : (num option # toplevel list) list``
fun iterable_function iterable writes =
  iterator_function ``Array ^iterable`` writes
val no_writes = ``[] : stmt list``
val () = List.app (fn iterable =>
    check_rejects empty_layouts (iterable_function iterable no_writes))
  [iter_g,
   ``Pop ^iter_dyn (NameTarget "xss")``,
   ``Builtin ^iter_arr ECAdd [^(iter_name "xs"); ^(iter_name "ys")]``,
   ``TypeBuiltin ^iter_arr Empty ^iter_arr []``]
val () = List.app (fn (label, iterable) =>
    check_accepts label false empty_layouts
      (iterable_function iterable no_writes))
  [("iterate over a local", iter_name "xs"),
   ("iterate over a list literal", iter_lit 5 6),
   ("iterate over a staticcall",
    ``Call ^iter_arr (ExtCall T F ("g", [], ^iter_arr) [])
        [Name (BaseT AddressT) "i"] NONE``),
   ("iterate over a ternary of calls", iter_ifexp iter_g iter_g)]

(* Like Vyper (StateAccessViolation "May not call state modifying function
   within a range expression or for loop iterator"), a pop() anywhere in an
   iterator is rejected: [xss[0].pop(), 1], xss[xss[0].pop()],
   (xss.pop() if c else xss[0]), staticcall I(i).g(xss[0].pop()),
   range(0, xss[0].pop()). *)
val xss0 = ``Subscript ^iter_dyn (Name ^iter_dyn2 "xss") ^(op_lit u256 0)``
val pop_xss0 =
  ``Pop ^u256 (SubscriptTarget (NameTarget "xss") ^(op_lit u256 0))``
val () = List.app (fn iterator =>
    check_rejects empty_layouts (iterator_function iterator no_writes))
  [``Array (Builtin ^iter_arr (MakeArray (SOME ^u256) (Fixed 2))
             [^pop_xss0; ^(op_lit u256 1)])``,
   ``Array (Subscript ^iter_dyn (Name ^iter_dyn2 "xss") ^pop_xss0)``,
   ``Array (IfExp ^iter_dyn (Name (BaseT BoolT) "c")
             (Pop ^iter_dyn (NameTarget "xss")) ^xss0)``,
   ``Array (Call ^iter_arr (ExtCall T F ("g", [^u256], ^iter_arr) [])
             [Name (BaseT AddressT) "i"; ^pop_xss0] NONE)``,
   ``Range ^(op_lit u256 0) ^pop_xss0``]

(* The same for a non-static call: an extcall, whose function Vyper requires
   to be nonpayable or payable, a raw_call without is_static_call=True, and a
   create builtin: extcall I(i).k(), [extcall I(i).h(), 1],
   range(0, extcall I(i).h()), [len(raw_call(i, b"\x00", max_outsize=32)), 1],
   range(0, len(raw_call(...))), [convert(create_minimal_proxy_to(i),
   uint256), 1], range(0, convert(raw_create(b"\x00"), uint256)).  A raw_call
   with is_static_call=True is accepted. *)
fun ext_call ty =
  ``Call ^ty (ExtCall F F ("k", [], ^ty) []) [Name (BaseT AddressT) "i"] NONE``
val byte0 = ``Literal (BaseT (BytesT (Dynamic 1))) (BytesL [0w])``
fun raw_call_len static =
  ``Builtin ^u256 Len
      [Call (BaseT (BytesT (Dynamic 32)))
         (RawCallTarget <|rcf_max_outsize := 32; rcf_is_delegate := F;
                          rcf_is_static := ^static;
                          rcf_revert_on_failure := T; rcf_kws := []|>)
         [Name (BaseT AddressT) "i"; ^byte0] NONE]``
fun raw_call_list static =
  ``Builtin ^iter_arr (MakeArray (SOME ^u256) (Fixed 2))
      [^(raw_call_len static); ^(op_lit u256 1)]``
val proxy =
  ``Call (BaseT AddressT) (CreateTarget CreateMinimalProxy F T [])
      [Name (BaseT AddressT) "i"; ^(op_lit u256 0)] NONE``
val raw_create =
  ``Call (BaseT AddressT) (CreateTarget RawCreate F T [])
      [^byte0; ^(op_lit u256 0)] NONE``
fun create_u256 create =
  ``TypeBuiltin ^u256 Convert ^u256 [^create]``
fun create_list create =
  ``Builtin ^iter_arr (MakeArray (SOME ^u256) (Fixed 2))
      [^(create_u256 create); ^(op_lit u256 1)]``
val () = List.app (fn iterator =>
    check_rejects empty_layouts (iterator_function iterator no_writes))
  [``Array ^(ext_call iter_arr)``,
   ``Array (Builtin ^iter_arr (MakeArray (SOME ^u256) (Fixed 2))
             [^(ext_call u256); ^(op_lit u256 1)])``,
   ``Range ^(op_lit u256 0) ^(ext_call u256)``,
   ``Array ^(raw_call_list F)``,
   ``Range ^(op_lit u256 0) ^(raw_call_len F)``,
   ``Array ^(create_list proxy)``,
   ``Range ^(op_lit u256 0) ^(create_u256 raw_create)``]
val () = List.app (fn (label, iterator) =>
    check_accepts label false empty_layouts
      (iterator_function iterator no_writes))
  [("iterate over a subscript", ``Array ^xss0``),
   ("staticcall without a pop() argument",
    ``Array (Call ^iter_arr (ExtCall T F ("g", [^u256], ^iter_arr) [])
             [Name (BaseT AddressT) "i"; ^(op_lit u256 0)] NONE)``),
   ("range to a local", ``Range ^(op_lit u256 0) (Name ^u256 "out")``),
   ("static raw_call in a list literal", ``Array ^(raw_call_list T)``)]

(* Stricter than Vyper, which accepts these: the body may not write an arm
   of a ternary it iterates over, directly or through a subscript, since the
   compiled ternary uses an arm's memory in place.
     for x: uint256 in (xs if c else ys):
         xs[1] = 99
     for x: uint256 in (xss if c else xss)[0]:
         xss[0][0] = 99 *)
val xs_write =
  ``[Assign (BaseTarget (SubscriptTarget (NameTarget "xs") ^(op_lit u256 1)))
       ^(op_lit u256 99)]``
val xss_write =
  ``[Assign (BaseTarget (SubscriptTarget
       (SubscriptTarget (NameTarget "xss") ^(op_lit u256 0))
       ^(op_lit u256 0))) ^(op_lit u256 99)]``
val xss_ifexp_head =
  ``Subscript ^iter_dyn
      (IfExp ^iter_dyn2 (Name (BaseT BoolT) "c")
         (Name ^iter_dyn2 "xss") (Name ^iter_dyn2 "xss"))
      ^(op_lit u256 0)``
val () = check_rejects empty_layouts
  (iterable_function (iter_ifexp (iter_name "ys") (iter_name "xs")) xs_write)
val () = check_rejects empty_layouts
  (iterable_function xss_ifexp_head xss_write)
val () = check_accepts "ternary arms not written" false empty_layouts
  (iterable_function (iter_ifexp (iter_name "ys") (iter_name "ys")) xs_write)
val () = check_accepts "subscripted ternary not written" false empty_layouts
  (iterable_function xss_ifexp_head xs_write)

(* String-literal equality and membership, as the freshness checks of
   declared names use them. *)
fun expect_conv conv (tm, expected) = let
  val th = conv tm
in
  if aconv (lhs (concl th)) tm andalso
     aconv (rhs (concl th)) (if expected then T else F) then ()
  else raise Fail ("unexpected string conversion result: " ^
                   thm_to_string th)
end

fun expect_unchanged conv tm =
  (conv tm; raise Fail ("expected UNCHANGED on " ^ term_to_string tm))
  handle UNCHANGED => ()

val () = List.app
  (expect_conv vyperCheckContractLib.string_literal_eq_conv)
  [(``"x12" = "x12"``, true), (``"" = ""``, true),
   (``"x12" = "x13"``, false), (``"x1" = "x12"``, false),
   (``"x12" = "x1"``, false), (``"" = "a"``, false),
   (``"a" = ""``, false), (``"amount_in" = "amount_out"``, false)]
val () = expect_unchanged vyperCheckContractLib.string_literal_eq_conv
  ``(s : string) = "a"``

val () = List.app
  (expect_conv vyperCheckContractLib.string_literal_in_conv)
  [(``"b" IN {"a"; "b"; "c"}``, true), (``"c" IN {"a"; "b"; "c"}``, true),
   (``"d" IN {"a"; "b"; "c"}``, false), (``"a" IN ({} : string set)``, false),
   (``"ab" IN {"a"; "abc"}``, false)]
val () = expect_unchanged vyperCheckContractLib.string_literal_in_conv
  ``"a" IN {"b"; (s : string)}``

(* The compset reaches the conversions before its generic list rules: a
   freshness test against 20 names takes about 2,300 primitive inferences
   with them and about 10,000 without. *)
val () = let
  val names = List.tabulate (20, fn i =>
    stringSyntax.fromMLstring ("x" ^ Int.toString i))
  val var_types = foldl (fn (name, fm) => ``^fm |+ (^name, 1n)``)
    ``FEMPTY : string |-> num`` names
  val () = Count.counting_thms true
  val meter = Count.mk_meter ()
  val th = computeLib.CBV_CONV vyperCheckContractLib.check_contract_compset
    ``"y" IN FDOM ^var_types``
  val inferences = #prims (Count.read meter)
  val () = Count.counting_thms false
in
  if Feq (rhs (concl th)) andalso inferences < 5000 then ()
  else raise Fail ("freshness test took " ^ Int.toString inferences ^
                   " inferences: " ^ thm_to_string th)
end
