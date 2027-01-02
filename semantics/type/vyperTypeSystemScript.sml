(*
 * Executable static type system for Vyper.
 *
 * This theory defines the static typing judgments and checker functions used
 * by the semantics: type classifiers, expression/place/target typing, statement
 * typing, local typing environments, and syntactic callable-body checks.
 *
 * Runtime invariants and soundness precondition predicates live in the prop/
 * theories, primarily vyperTypeInvariants.
 *)

Theory vyperTypeSystem
Ancestors
  list rich_list pred_set prim_rec arithmetic finite_map option pair
  vyperAST vyperValue vyperValueOperation vyperMisc vyperABI
  vyperInterpreter vyperState vyperContext vyperStorage vyperSubscriptOverlap
Libs
  wordsLib

(* Keep Vyper value constructors preferred over contractABI's abi_value
   constructors when downstream theories merge vyperTypeSystem after
   vyperEncodeDecode. *)
Overload IntV = ``vyperValue$IntV``
Overload BytesV = ``vyperValue$BytesV``

(* ===== Basic type classifiers ===== *)

Definition is_int_type_def[simp]:
  is_int_type (BaseT (UintT _)) = T /\
  is_int_type (BaseT (IntT _)) = T /\
  is_int_type _ = F
End
Definition is_uint_type_def[simp]:
  is_uint_type t <=> ?n. t = BaseT (UintT n)
End


Definition is_uint256_type_def[simp]:
  is_uint256_type (BaseT (UintT 256)) = T /\
  is_uint256_type _ = F
End

Definition is_numeric_type_def[simp]:
  is_numeric_type t = (is_int_type t \/ t = BaseT DecimalT)
End

Definition is_bool_type_def[simp]:
  is_bool_type (BaseT BoolT) = T /\
  is_bool_type _ = F
End

Definition is_flag_type_def[simp]:
  is_flag_type (FlagT _) = T /\
  is_flag_type _ = F
End

(* The compiler lowers `~` to a word NOT for exactly uint256 and bytes32
   (vyper/codegen/expr.py, parse_UnaryOp); narrow unsigned types are rejected
   outright with UnimplementedException. *)
Definition is_bytes32_type_def[simp]:
  is_bytes32_type (BaseT (BytesT (Fixed 32))) = T /\
  is_bytes32_type _ = F
End

(* `len` takes String, Bytes and DynArray only
   (vyper/builtins/functions.py, class Len); fixed-size arrays and bytesM are
   rejected. *)
Definition is_sized_type_def[simp]:
  is_sized_type (ArrayT _ (Dynamic _)) = T /\
  is_sized_type (BaseT (StringT _)) = T /\
  is_sized_type (BaseT (BytesT (Dynamic _))) = T /\
  is_sized_type _ = F
End

Definition is_bytes_or_string_type_def[simp]:
  is_bytes_or_string_type (BaseT (StringT _)) = T /\
  is_bytes_or_string_type (BaseT (BytesT _)) = T /\
  is_bytes_or_string_type _ = F
End

Definition is_inf_bytestring_type_def[simp]:
  is_inf_bytestring_type (BaseT BytesInfT) = T /\
  is_inf_bytestring_type (BaseT StringInfT) = T /\
  is_inf_bytestring_type _ = F
End

Definition is_comparable_type_def[simp]:
  is_comparable_type (BaseT BytesInfT) = F /\
  is_comparable_type (BaseT StringInfT) = F /\
  is_comparable_type (BaseT _) = T /\
  is_comparable_type (FlagT _) = T /\
  is_comparable_type _ = F
End

(* Membership lowering compares single EVM words, not aggregate pointers.
   See docs/membership-element-consistency.md for the execution matrix. *)
Definition is_prim_word_type_def:
  is_prim_word_type (BaseT (UintT _)) = T /\
  is_prim_word_type (BaseT (IntT _)) = T /\
  is_prim_word_type (BaseT BoolT) = T /\
  is_prim_word_type (BaseT AddressT) = T /\
  is_prim_word_type (BaseT DecimalT) = T /\
  is_prim_word_type (BaseT (BytesT (Fixed m))) = (m <= 32) /\
  is_prim_word_type (FlagT _) = T /\
  is_prim_word_type _ = F
End

(* ===== Literals, binops, builtins ===== *)

Definition well_typed_literal_def:
  well_typed_literal (BaseT BoolT) (BoolL _) = T /\
  well_typed_literal (BaseT (UintT k)) (IntL n) =
    within_int_bound (Unsigned k) n /\
  well_typed_literal (BaseT (IntT k)) (IntL n) =
    within_int_bound (Signed k) n /\
  well_typed_literal (BaseT DecimalT) (DecimalL n) =
    within_int_bound decimal_bound n /\
  well_typed_literal (BaseT (StringT n)) (StringL s) =
    (LENGTH s <= n) /\
  well_typed_literal (BaseT AddressT) (BytesL bs) =
    (LENGTH bs = 20) /\
  well_typed_literal (BaseT (BytesT bd)) (BytesL bs) =
    (bd <> Fixed 0 /\ compatible_bound bd (LENGTH bs)) /\
  well_typed_literal (BaseT (BytesT (Dynamic n))) (HexBytesL bs) =
    compatible_bound (Dynamic n) (LENGTH bs) /\
  well_typed_literal _ _ = F
End

Theorem well_typed_literal_hex_bytes:
  well_typed_literal ann (HexBytesL bs) ==> ?n. ann = BaseT (BytesT (Dynamic n))
Proof
  Cases_on `ann` >> simp[well_typed_literal_def] >>
  rename1 `BaseT bt` >> Cases_on `bt` >> simp[well_typed_literal_def] >>
  rename1 `BytesT bd` >> Cases_on `bd` >> simp[well_typed_literal_def]
QED

(* A value of type t fits a slot declared as u, as in Vyper's compare_type
   (validate_expected_type): a bytestring or dynamic array may have a smaller
   bound, elementwise, and every other type must match exactly. *)
Definition arg_type_fits_def:
  (arg_type_fits (BaseT (StringT n)) (BaseT (StringT m)) <=> n <= m) /\
  (arg_type_fits (BaseT (BytesT (Dynamic n))) (BaseT (BytesT (Dynamic m))) <=>
     n <= m) /\
  (arg_type_fits (ArrayT t (Dynamic n)) (ArrayT u (Dynamic m)) <=>
     n <= m /\ arg_type_fits t u) /\
  (arg_type_fits (ArrayT t (Fixed n)) (ArrayT u (Fixed m)) <=>
     n = m /\ arg_type_fits t u) /\
  (arg_type_fits (TupleT ts) (TupleT us) <=> arg_types_fit ts us) /\
  (arg_type_fits t u <=> t = u) /\
  (arg_types_fit [] [] <=> T) /\
  (arg_types_fit (t::ts) (u::us) <=> arg_type_fits t u /\ arg_types_fit ts us) /\
  (arg_types_fit _ _ <=> F)
End

Theorem arg_type_fits_refl[simp]:
  (!t. arg_type_fits t t) /\ (!ts. arg_types_fit ts ts)
Proof
  `(!t u. t = u ==> arg_type_fits t u) /\
   (!ts us. ts = us ==> arg_types_fit ts us)` suffices_by simp[] >>
  ho_match_mp_tac arg_type_fits_ind >> rw[arg_type_fits_def]
QED

Definition well_typed_binop_def:
  well_typed_binop ty Add t1 t2 = (t1 = ty /\ t2 = ty /\ is_numeric_type ty) /\
  well_typed_binop ty Sub t1 t2 = (t1 = ty /\ t2 = ty /\ is_numeric_type ty) /\
  well_typed_binop ty Mul t1 t2 = (t1 = ty /\ t2 = ty /\ is_numeric_type ty) /\
  well_typed_binop ty Div t1 t2 = (t1 = ty /\ t2 = ty /\ is_numeric_type ty) /\
  well_typed_binop ty Mod t1 t2 = (t1 = ty /\ t2 = ty /\ is_numeric_type ty) /\
  well_typed_binop ty Exp t1 t2 = (t1 = ty /\ t2 = ty /\ is_int_type ty) /\
  (* No frontend produces ExpMod, and compile_binop has no case for it. *)
  well_typed_binop ty ExpMod t1 t2 = F /\
  well_typed_binop ty UnsafeAdd t1 t2 = (t1 = ty ∧ t2 = ty ∧ is_int_type ty) ∧
  well_typed_binop ty UnsafeSub t1 t2 = (t1 = ty ∧ t2 = ty ∧ is_int_type ty) ∧
  well_typed_binop ty UnsafeMul t1 t2 = (t1 = ty ∧ t2 = ty ∧ is_int_type ty) ∧
  well_typed_binop ty UnsafeDiv t1 t2 = (t1 = ty ∧ t2 = ty ∧ is_int_type ty) ∧
  (* Fixed-byte shifts require bytes32. Ordinary expressions and augmented
     assignments have different RHS domains, checked by their operand guards. *)
  well_typed_binop ty ShL t1 t2 =
    (t1 = ty /\
     ((is_int_type ty /\ is_int_type t2 /\
       (ty = BaseT (UintT 256) \/ ty = BaseT (IntT 256))) \/
      (ty = BaseT (BytesT (Fixed 32)) /\
       (is_int_type t2 \/ t2 = BaseT (BytesT (Fixed 32)))))) /\
  well_typed_binop ty ShR t1 t2 =
    (t1 = ty /\ ((is_int_type ty /\ is_int_type t2) \/
                (ty = BaseT (BytesT (Fixed 32)) /\
                 (is_int_type t2 \/ t2 = BaseT (BytesT (Fixed 32)))))) /\
  well_typed_binop ty And t1 t2 =
    (t1 = ty /\ t2 = ty /\ (is_int_type ty \/ is_bool_type ty \/ is_flag_type ty \/
                              ?m. ty = BaseT (BytesT (Fixed m)))) /\
  well_typed_binop ty Or t1 t2 =
    (t1 = ty /\ t2 = ty /\ (is_int_type ty \/ is_bool_type ty \/ is_flag_type ty \/
                              ?m. ty = BaseT (BytesT (Fixed m)))) /\
  well_typed_binop ty XOr t1 t2 =
    (t1 = ty /\ t2 = ty /\ (is_int_type ty \/ is_bool_type ty \/ is_flag_type ty \/
                              ?m. ty = BaseT (BytesT (Fixed m)))) /\
  well_typed_binop ty Eq t1 t2 =
    ((arg_type_fits t1 t2 \/ arg_type_fits t2 t1) /\ ty = BaseT BoolT /\
     is_comparable_type t1) /\
  well_typed_binop ty NotEq t1 t2 =
    ((arg_type_fits t1 t2 \/ arg_type_fits t2 t1) /\ ty = BaseT BoolT /\
     is_comparable_type t1) /\
  well_typed_binop ty Lt t1 t2 =
    (t1 = t2 /\ ty = BaseT BoolT /\ is_numeric_type t1) /\
  well_typed_binop ty LtE t1 t2 =
    (t1 = t2 /\ ty = BaseT BoolT /\ is_numeric_type t1) /\
  well_typed_binop ty Gt t1 t2 =
    (t1 = t2 /\ ty = BaseT BoolT /\ is_numeric_type t1) /\
  well_typed_binop ty GtE t1 t2 =
    (t1 = t2 /\ ty = BaseT BoolT /\ is_numeric_type t1) /\
  well_typed_binop ty Min t1 t2 = (t1 = ty /\ t2 = ty /\ is_numeric_type ty) /\
  well_typed_binop ty Max t1 t2 = (t1 = ty /\ t2 = ty /\ is_numeric_type ty) /\
  well_typed_binop ty In t1 t2 =
    (ty = BaseT BoolT /\ ((?fid. t1 = FlagT fid /\ t2 = FlagT fid) \/
                          (is_prim_word_type t1 /\ ?bd. t2 = ArrayT t1 bd))) /\
  well_typed_binop ty NotIn t1 t2 =
    (ty = BaseT BoolT /\ ((?fid. t1 = FlagT fid /\ t2 = FlagT fid) \/
                          (is_prim_word_type t1 /\ ?bd. t2 = ArrayT t1 bd)))
End

Theorem well_typed_membership_array_element:
  (bop = In \/ bop = NotIn) /\
  well_typed_binop ty bop t1 (ArrayT elem bd) ==>
  ty = BaseT BoolT /\ t1 = elem /\ is_prim_word_type elem
Proof
  strip_tac >> gvs[well_typed_binop_def]
QED

Theorem well_typed_membership_flag:
  well_typed_binop ty In (FlagT fid) (FlagT fid) <=> ty = BaseT BoolT
Proof
  simp[well_typed_binop_def]
QED

Theorem well_typed_binop_not_In_second_type:
  well_typed_binop ty bop ty t2 /\ bop <> In /\ bop <> NotIn ==>
  t2 <> NoneT /\ (!t bd. t2 <> ArrayT t bd)
Proof
  Cases_on `bop` >> simp[well_typed_binop_def] >>
  rpt strip_tac >> gvs[arg_type_fits_def]
QED

(* The integer of an integer literal, read as the lowering's expr_int_literal
   reads the operands of ** for compile_safe_pow. *)
Definition int_literal_value_def:
  int_literal_value (Literal _ (IntL n)) = SOME n /\
  int_literal_value _ = NONE
End

Definition nonneg_int_literal_def:
  nonneg_int_literal e <=>
    case int_literal_value e of SOME n => 0 <= n | NONE => F
End

(* A shift amount that cannot be negative: of an unsigned type, or a
   non-negative literal, which the annotated AST may give a signed type (the
   4 in x << 4 is an int8).  Vyper requires an unsigned amount for << and >>,
   but not for <<= and >>= (see type_stmt's AugAssign). *)
Definition shift_amount_ok_def:
  shift_amount_ok e <=> is_uint_type (expr_type e) \/ nonneg_int_literal e
End

(* Power has an operand-domain rule in addition to its type signature.
   A literal base permits a dynamic exponent or a large nonnegative literal;
   otherwise the exponent must be a literal bounded by the value-bit count.
   Negative literal exponents are never valid, even with a literal base. *)
Definition integer_value_bits_def:
  integer_value_bits (BaseT (UintT n)) = n /\
  integer_value_bits (BaseT (IntT n)) = n - 1 /\
  integer_value_bits _ = 0
End

Definition power_exponent_ok_def:
  power_exponent_ok ty (Literal _ (IntL n)) =
    (0 <= n /\ Num n <= integer_value_bits ty) /\
  power_exponent_ok ty _ = F
End

Definition power_operands_ok_def:
  power_operands_ok ty base_e exponent =
    ((IS_SOME (int_literal_value base_e) \/ power_exponent_ok ty exponent) /\
     case exponent of Literal _ (IntL n) => 0 <= n | _ => T)
End

(* The values the frontend marks NamedConst: an array literal, a literal and
   empty(T), each a fresh value rather than a place. *)
Definition named_const_operand_def:
  named_const_operand (Builtin _ (MakeArray _ _) _) = T /\
  named_const_operand (Literal _ _) = T /\
  named_const_operand (TypeBuiltin _ Empty _ []) = T /\
  named_const_operand _ = F
End

Definition builtin_operands_ok_def:
  builtin_operands_ok ty NamedConst es =
    (case es of [e] => named_const_operand e | _ => F) /\
  builtin_operands_ok ty (Bop Exp) es =
    (case es of [base_e; exponent] => power_operands_ok ty base_e exponent
              | _ => F) /\
  builtin_operands_ok ty (Bop ShL) es = shift_amount_ok (EL 1 es) /\
  builtin_operands_ok ty (Bop ShR) es = shift_amount_ok (EL 1 es) /\
  builtin_operands_ok ty _ es = T
End

Theorem power_operands_ok_literal:
  power_operands_ok ty base_e exponent ==>
  IS_SOME (int_literal_value base_e) \/ nonneg_int_literal exponent
Proof
  Cases_on `exponent` >> simp[power_operands_ok_def, power_exponent_ok_def] >>
  rename1 `Literal _ lit` >> Cases_on `lit` >>
  simp[power_exponent_ok_def, nonneg_int_literal_def, int_literal_value_def]
QED

(* The pin checks a bytes32 augmented shift's RHS at the target type.
   Integer augmented shifts retain the model's nonnegative amount domain. *)
Definition augassign_shift_amount_ok_def:
  augassign_shift_amount_ok ty rhs <=>
    if ty = BaseT (BytesT (Fixed 32)) then expr_type rhs = ty
    else shift_amount_ok rhs
End

Definition augassign_operand_ok_def:
  augassign_operand_ok ty (bop : binop) rhs =
    ((bop <> Exp \/ power_exponent_ok ty rhs) /\
     (bop = ShL \/ bop = ShR ==> augassign_shift_amount_ok ty rhs))
End

Definition env_item_type_def:
  env_item_type Sender = BaseT AddressT /\
  env_item_type SelfAddr = BaseT AddressT /\
  env_item_type ValueSent = BaseT (UintT 256) /\
  env_item_type TimeStamp = BaseT (UintT 256) /\
  env_item_type BlockNumber = BaseT (UintT 256) /\
  env_item_type BlobBaseFee = BaseT (UintT 256) /\
  env_item_type GasPrice = BaseT (UintT 256) /\
  env_item_type PrevHash = BaseT (BytesT (Fixed 32)) /\
  env_item_type ChainId = BaseT (UintT 256) /\
  env_item_type Coinbase = BaseT AddressT /\
  env_item_type GasLimit = BaseT (UintT 256) /\
  env_item_type BaseFee = BaseT (UintT 256) /\
  env_item_type PrevRandao = BaseT (UintT 256) /\
  env_item_type TxOrigin = BaseT AddressT /\
  env_item_type MsgGas = BaseT (UintT 256)
End

Definition account_item_type_def:
  account_item_type Address = BaseT AddressT /\
  account_item_type Balance = BaseT (UintT 256) /\
  account_item_type Codehash = BaseT (BytesT (Fixed 32)) /\
  account_item_type Codesize = BaseT (UintT 256) /\
  account_item_type IsContract = BaseT BoolT /\
  account_item_type Code = BaseT (BytesT (Dynamic 24576))
End

(* Static capacities used by Vyper's concat and slice result inference. *)
Definition bytelike_type_bound_def:
  bytelike_type_bound (BaseT (BytesT bd)) = bound_length bd /\
  bytelike_type_bound (BaseT (StringT n)) = n /\
  bytelike_type_bound _ = 0
End

(* Slice's result bound depends on its reduced length expression. Folded
   names lose literal-start provenance, so start bounds stay runtime checks. *)
Definition slice_operands_ok_def:
  slice_operands_ok bi es <=>
    case bi of
    | Slice n =>
      (case EL 0 es of
       | Builtin _ (Acc Code) [addr] =>
           (case EL 2 es of
            | Literal _ (IntL len) => 1 <= len /\ len <= &n
            | _ => F)
       | _ =>
        let src_bound = bytelike_type_bound (expr_type (EL 0 es)) in
        (case EL 2 es of
         | Literal _ (IntL len) =>
             1 <= len /\ len <= &src_bound /\ len <= &n
         | _ => src_bound <= n))
    | _ => T
End
Definition well_typed_builtin_app_def:
  well_typed_builtin_app ty (Bop bop) ts =
    (LENGTH ts = 2 /\ well_typed_binop ty bop (EL 0 ts) (EL 1 ts)) /\
  well_typed_builtin_app ty CalldataLen ts =
    (ts = [] /\ ty = BaseT (UintT 256)) /\
  well_typed_builtin_app ty (CalldataSlice n) ts =
    (?m. ts = [BaseT (UintT 256)] /\ 0 < n /\ n <= m /\ m < 2 ** 256 /\
         ty = BaseT (BytesT (Dynamic m))) /\
  well_typed_builtin_app ty Len ts =
    (LENGTH ts = 1 /\ ty = BaseT (UintT 256) /\ is_sized_type (HD ts)) /\
  well_typed_builtin_app ty Not ts =
    (LENGTH ts = 1 ∧ HD ts = ty ∧
     (is_bool_type ty ∨ is_uint256_type ty ∨ is_bytes32_type ty ∨ is_flag_type ty)) ∧
  well_typed_builtin_app ty Neg ts =
    (ts = [ty] /\ is_numeric_type ty /\ ~is_uint_type ty) /\
  well_typed_builtin_app ty Keccak256 ts =
    (LENGTH ts = 1 /\ ty = BaseT (BytesT (Fixed 32)) /\ is_bytes_or_string_type (HD ts)) /\
  well_typed_builtin_app ty Sha256 ts =
    (LENGTH ts = 1 /\ ty = BaseT (BytesT (Fixed 32)) /\ is_bytes_or_string_type (HD ts)) /\
  well_typed_builtin_app ty (AsWeiValue _) ts =
    (LENGTH ts = 1 ∧ ty = BaseT (UintT 256) ∧ is_uint_type (HD ts)) ∧
  well_typed_builtin_app ty (Concat n) ts =
    (2 <= LENGTH ts /\ SUM (MAP bytelike_type_bound ts) <= n /\
     ((ty = BaseT (BytesT (Dynamic n)) /\ EVERY (\t. ?bd. t = BaseT (BytesT bd)) ts) \/
      (ty = BaseT (StringT n) /\ EVERY (\t. ?m. t = BaseT (StringT m)) ts))) /\
  well_typed_builtin_app ty (Slice n) ts =
    (LENGTH ts = 3 /\ EL 1 ts = BaseT (UintT 256) /\ EL 2 ts = BaseT (UintT 256) /\
     ((ty = BaseT (BytesT (Dynamic n)) /\ ?bd. HD ts = BaseT (BytesT bd)) \/
      (ty = BaseT (StringT n) /\ ?m. HD ts = BaseT (StringT m)))) /\
  well_typed_builtin_app ty (Uint2Str n) ts =
    (LENGTH ts = 1 /\ ty = BaseT (StringT n) /\
     (?k. HD ts = BaseT (UintT k) /\
          LENGTH (num_to_dec_string (2 ** k - 1)) <= n)) /\
  well_typed_builtin_app ty (MakeArray NONE bd) ts =
    ((?tys. ty = TupleT tys /\ arg_types_fit ts tys) /\
     bd = Fixed (LENGTH ts)) /\
  well_typed_builtin_app ty (MakeArray (SOME elem_ty) bd) ts =
    (ty = ArrayT elem_ty bd /\ compatible_bound bd (LENGTH ts) /\
     EVERY (\t. arg_type_fits t elem_ty) ts) /\
  well_typed_builtin_app ty Ceil ts =
    (LENGTH ts = 1 /\ HD ts = BaseT DecimalT /\ ty = BaseT (IntT 256)) /\
  well_typed_builtin_app ty Floor ts =
    (LENGTH ts = 1 /\ HD ts = BaseT DecimalT /\ ty = BaseT (IntT 256)) /\
  well_typed_builtin_app ty AddMod ts =
    (LENGTH ts = 3 /\ ty = BaseT (UintT 256) /\ EVERY ((=) (BaseT (UintT 256))) ts) /\
  well_typed_builtin_app ty MulMod ts =
    (LENGTH ts = 3 /\ ty = BaseT (UintT 256) /\ EVERY ((=) (BaseT (UintT 256))) ts) /\
  well_typed_builtin_app ty BlockHash ts = (ts = [BaseT (UintT 256)] /\ ty = BaseT (BytesT (Fixed 32))) /\
  well_typed_builtin_app ty BlobHash ts = (ts = [BaseT (UintT 256)] /\ ty = BaseT (BytesT (Fixed 32))) /\
  well_typed_builtin_app ty (Env item) ts =
    (ts = [] /\ ty = env_item_type item) /\
  well_typed_builtin_app ty (Acc item) ts =
    (LENGTH ts = 1 /\ HD ts = BaseT AddressT /\ ty = account_item_type item) /\
  well_typed_builtin_app ty MethodId ts =
    (LENGTH ts = 1 /\
     (ty = BaseT (BytesT (Dynamic 4)) \/ ty = BaseT (BytesT (Fixed 4))) /\
     is_bytes_or_string_type (HD ts)) /\
  (* Vyper: ecrecover(hash: bytes32, v: uint256 | uint8,
                       r: uint256 | bytes32, s: uint256 | bytes32).
     v: bytes32 is accepted here too, which Vyper rejects. *)
  well_typed_builtin_app ty ECRecover ts =
    (LENGTH ts = 4 /\ ty = BaseT AddressT /\ HD ts = BaseT (BytesT (Fixed 32)) /\
     (EL 1 ts = BaseT (UintT 8) \/ EL 1 ts = BaseT (UintT 256) \/
      EL 1 ts = BaseT (BytesT (Fixed 32))) /\
     EVERY (\t. t = BaseT (UintT 256) \/ t = BaseT (BytesT (Fixed 32))) (TL (TL ts))) /\
  well_typed_builtin_app ty ECAdd ts =
    (LENGTH ts = 2 /\ ty = ArrayT (BaseT (UintT 256)) (Fixed 2) /\
     EVERY (\t. t = ArrayT (BaseT (UintT 256)) (Fixed 2)) ts) /\
  well_typed_builtin_app ty ECMul ts =
    (LENGTH ts = 2 /\ ty = ArrayT (BaseT (UintT 256)) (Fixed 2) /\
     EL 0 ts = ArrayT (BaseT (UintT 256)) (Fixed 2) /\
     EL 1 ts = BaseT (UintT 256)) /\
  well_typed_builtin_app ty PowMod256 ts =
    (ts = [BaseT (UintT 256); BaseT (UintT 256)] /\ ty = BaseT (UintT 256)) /\
  well_typed_builtin_app ty Abs ts =
    (ty = BaseT (IntT 256) /\ ts = [BaseT (IntT 256)]) /\
  well_typed_builtin_app ty NamedConst ts = (ts = [ty]) /\
  well_typed_builtin_app ty (BoolChain _ _) ts =
    (ts = [BaseT BoolT] /\ ty = BaseT BoolT) /\
  well_typed_builtin_app ty Shift ts =
    (LENGTH ts = 2 /\ HD ts = ty /\
     (ty = BaseT (UintT 256) \/ ty = BaseT (IntT 256)) /\
     is_int_type (EL 1 ts))
End

Definition well_formed_type_def:
  well_formed_type tenv ty = IS_SOME (evaluate_type tenv ty)
End

Definition assignable_type_def:
  assignable_type tenv (BaseT bt) =
    (well_formed_type tenv (BaseT bt) /\ bt <> BytesT (Fixed 0) /\
     bt <> BytesInfT /\ bt <> StringInfT) /\
  assignable_type tenv (TupleT tys) =
    (tys <> [] /\ well_formed_type tenv (TupleT tys) /\
     EVERY (assignable_type tenv) tys) /\
  assignable_type tenv (ArrayT elem bd) =
    (well_formed_type tenv (ArrayT elem bd) /\ assignable_type tenv elem) /\
  assignable_type tenv (StructT nsid) =
    (case FLOOKUP tenv nsid of
     | SOME (StructArgs args) =>
         args <> [] /\ well_formed_type tenv (StructT nsid) /\
         EVERY (assignable_type (tenv \\ nsid) o SND) args
     | _ => F) /\
  assignable_type tenv (FlagT nsid) = well_formed_type tenv (FlagT nsid) /\
  assignable_type tenv NoneT = F
Termination
  WF_REL_TAC `inv_image ($< LEX $<) (\(tenv, ty). (CARD (FDOM tenv), type_size ty))` >>
  rw[FLOOKUP_DEF] >>
  disj1_tac >>
  CCONTR_TAC >>
  fs[]
End

(* ABI decoding admits Python's bytes1 through bytes32, including inside
   aggregates. General assignability alone also permits bytes0. *)
Definition abi_decode_bytes_widths_def:
  abi_decode_bytes_widths tenv (BaseT bt) =
    (case bt of BytesT (Fixed n) => 0 < n | _ => T) /\
  abi_decode_bytes_widths tenv (TupleT tys) =
    EVERY (abi_decode_bytes_widths tenv) tys /\
  abi_decode_bytes_widths tenv (ArrayT elem bd) =
    abi_decode_bytes_widths tenv elem /\
  abi_decode_bytes_widths tenv (StructT nsid) =
    (case FLOOKUP tenv nsid of
       SOME (StructArgs args) =>
         EVERY (abi_decode_bytes_widths (tenv \\ nsid) o SND) args
     | _ => F) /\
  abi_decode_bytes_widths tenv (FlagT nsid) = T /\
  abi_decode_bytes_widths tenv NoneT = T
Termination
  WF_REL_TAC `inv_image ($< LEX $<) (\(tenv, ty). (CARD (FDOM tenv), type_size ty))` >>
  rw[FLOOKUP_DEF] >> disj1_tac >> CCONTR_TAC >> fs[]
End

Theorem assignable_type_not_NoneT:
  !tenv ty. assignable_type tenv ty ==> ty <> NoneT
Proof
  Cases_on `ty` >> rw[assignable_type_def]
QED

Theorem assignable_type_well_formed:
  !tenv ty. assignable_type tenv ty ==> well_formed_type tenv ty
Proof
  recInduct assignable_type_ind >> rw[assignable_type_def, well_formed_type_def] >>
  Cases_on `FLOOKUP tenv nsid` >> gvs[] >>
  Cases_on `x` >> gvs[]
QED

Theorem evaluate_type_not_NoneT_imp_not_NoneTV:
  evaluate_type tenv ty = SOME tv /\ ty <> NoneT ==> tv <> NoneTV
Proof
  Cases_on `ty` >> rw[evaluate_type_def]
  >- (Cases_on `b` >> gvs[] >> TRY (Cases_on `b'` >> gvs[]))
  >- (Cases_on `evaluate_types tenv l []` >> gvs[])
  >- (Cases_on `evaluate_type tenv t` >> gvs[])
  >- (Cases_on `FLOOKUP tenv p` >> gvs[] >>
      Cases_on `x` >> gvs[] >>
      Cases_on `evaluate_types (tenv \\ p) (MAP SND l) []` >> gvs[])
  >- (Cases_on `FLOOKUP tenv p` >> gvs[] >> Cases_on `x` >> gvs[])
QED

(* A variable's type takes at least one storage slot: assignable_type
   rejects None, the empty tuple and the empty struct. *)
Theorem assignable_type_slot_size_pos:
  !tenv ty tv. assignable_type tenv ty /\ evaluate_type tenv ty = SOME tv ==>
               0 < type_slot_size tv
Proof
  recInduct assignable_type_ind >> rpt strip_tac
  >~ [`assignable_type _ (BaseT bt)`]
  >- (gvs[evaluate_type_def] >> Cases_on `bt` >> gvs[type_slot_size_def] >>
      Cases_on `b` >> gvs[type_slot_size_def])
  >~ [`assignable_type _ (TupleT tys)`]
  >- (gvs[assignable_type_def, evaluate_type_def, evaluate_types_OPT_MMAP,
          AllCaseEqs()] >>
      Cases_on `tys` >> gvs[OPT_MMAP_def, type_slot_size_def] >>
      first_x_assum (qspec_then `h` mp_tac) >> simp[])
  >~ [`assignable_type _ (ArrayT elem bd)`]
  >- (gvs[evaluate_type_def, AllCaseEqs()] >>
      Cases_on `bd` >>
      gvs[type_slot_size_def, arithmeticTheory.ZERO_LESS_MULT])
  >~ [`assignable_type _ (StructT nsid)`]
  >- (gvs[assignable_type_def, evaluate_type_def, evaluate_types_OPT_MMAP,
          AllCaseEqs()] >>
      Cases_on `args` >> gvs[] >> PairCases_on `h` >>
      gvs[OPT_MMAP_def, type_slot_size_def] >>
      first_x_assum (qspec_then `(h0,h1)` mp_tac) >> simp[])
  >~ [`assignable_type _ (FlagT nsid)`]
  >- gvs[evaluate_type_def, AllCaseEqs(), type_slot_size_def]
  >> gvs[assignable_type_def]
QED

Theorem assignable_type_evaluate_not_NoneTV:
  assignable_type tenv ty /\ evaluate_type tenv ty = SOME tv ==> tv <> NoneTV
Proof
  metis_tac[assignable_type_not_NoneT, evaluate_type_not_NoneT_imp_not_NoneTV]
QED

Definition hashmap_key_type_def:
  hashmap_key_type (BaseT (UintT _)) = T /\
  hashmap_key_type (BaseT (IntT _)) = T /\
  hashmap_key_type (BaseT DecimalT) = T /\
  hashmap_key_type (BaseT BoolT) = T /\
  hashmap_key_type (BaseT AddressT) = T /\
  hashmap_key_type (BaseT (BytesT bd)) = (bd <> Fixed 0) /\
  hashmap_key_type (BaseT (StringT _)) = T /\
  hashmap_key_type (FlagT _) = T /\
  hashmap_key_type _ = F
End

Definition well_formed_vtype_def:
  well_formed_vtype tenv (Type ty) = well_formed_type tenv ty /\
  well_formed_vtype tenv (HashMapT kt vt) =
    (well_formed_type tenv kt /\ hashmap_key_type kt /\ well_formed_vtype tenv vt)
End

(* ===== Value-type/place typing for storage arrays and hashmaps ===== *)

Definition vtype_annotation_ok_def:
  vtype_annotation_ok (Type t) ann_ty = (ann_ty = t) /\
  vtype_annotation_ok (HashMapT _ _) ann_ty = (ann_ty = NoneT)
End

(* Tuple selection is syntactic: only an in-range integer literal determines
   the result type. Arrays and hashmaps take ordinary index expressions. *)
Definition subscript_vtype_def:
  subscript_vtype (Type (ArrayT elem_ty _)) idx =
    (if is_int_type (expr_type idx) then SOME (Type elem_ty) else NONE) /\
  subscript_vtype (Type (TupleT ts)) idx =
    (case idx of
     | Literal idx_ty (IntL n) =>
         if is_int_type idx_ty /\ 0 <= n /\ Num n < LENGTH ts then
           SOME (Type (EL (Num n) ts))
         else NONE
     | _ => NONE) /\
  subscript_vtype (HashMapT kt vt) idx =
    (if arg_type_fits (expr_type idx) kt /\ hashmap_key_type kt then SOME vt else NONE) /\
  subscript_vtype _ _ = NONE
End

Definition subscript_type_ok_def:
  subscript_type_ok ty idx result_ty <=>
    subscript_vtype (Type ty) idx = SOME (Type result_ty)
End

Definition attribute_type_def:
  attribute_type tenv (StructT nsid) field_id =
    (case FLOOKUP tenv nsid of
       SOME (StructArgs fields) => ALOOKUP fields field_id
     | _ => NONE) /\
  attribute_type _ (BaseT BytesInfT) _ = NONE /\
  attribute_type _ (BaseT StringInfT) _ = NONE /\
  attribute_type _ (BaseT _) _ = NONE /\
  attribute_type _ (TupleT _) _ = NONE /\
  attribute_type _ (ArrayT _ _) _ = NONE /\
  attribute_type _ (FlagT _) _ = NONE /\
  attribute_type _ NoneT _ = NONE
End

Definition attribute_type_ok_def:
  attribute_type_ok tenv ty field_id result_ty =
    (attribute_type tenv ty field_id = SOME result_ty)
End

Datatype:
  fn_sig = <| param_types : type list;
              num_defaults : num;
              ret_ty : type |>
End

Datatype:
  typing_env = <|
    current_src     : num option;
    var_types       : (string |-> type);
    var_assignable          : (string |-> bool);
    bare_globals            : (nsid |-> type);
    bare_global_assignable  : (nsid |-> type);
    toplevel_vtypes         : (nsid |-> value_type);
    type_defs       : (nsid |-> type_args);
    fn_sigs         : (nsid |-> fn_sig);
    flag_members    : (nsid |-> string list);
    event_fields    : (nsid |-> ((string # type) # bool) list)
  |>
End

Definition extend_local_def:
  extend_local env id typ assignable =
    env with <| var_types updated_by (flip FUPDATE (id, typ));
                var_assignable updated_by (flip FUPDATE (id, assignable)) |>
End

Definition defaults_env_def:
  defaults_env env = env with <| var_types := FEMPTY; var_assignable := FEMPTY |>
End

(* ===== Type builtin/conversion checks ===== *)

(* Bytes[N]/String[N] targets accept only Bytes/String sources
   (vyper/codegen_venom/builtins/convert.py: _to_bytes, _to_string), and a
   bytestring or bytesM conversion may not take a source that is a subtype
   of its target: same-class bytestrings must narrow, bytesM must change
   width (vyper/builtins/functions.py: Convert.infer_arg_types). *)
Definition valid_conversion_def:
  valid_conversion (BaseT (BytesT (Fixed m))) (BaseT BoolT) = T /\
  valid_conversion (BaseT (BytesT (Dynamic n))) (BaseT BoolT) = (n <= 32) /\
  valid_conversion (BaseT (StringT n)) (BaseT BoolT) = (n <= 32) /\
  valid_conversion (BaseT (UintT _)) (BaseT BoolT) = T /\
  valid_conversion (BaseT (IntT _)) (BaseT BoolT) = T /\
  valid_conversion (BaseT DecimalT) (BaseT BoolT) = T /\
  valid_conversion (BaseT AddressT) (BaseT BoolT) = T /\
  valid_conversion (BaseT BoolT) (BaseT (IntT _)) = T /\
  valid_conversion (BaseT BoolT) (BaseT (UintT _)) = T /\
  valid_conversion (BaseT (BytesT (Fixed m))) (BaseT (BytesT (Fixed k))) = (0 < k /\ m <> k) /\
  valid_conversion (BaseT (BytesT (Dynamic n))) (BaseT (BytesT (Fixed m))) = (0 < m /\ n <= m) /\
  valid_conversion (BaseT (BytesT (Dynamic n))) (BaseT (BytesT (Dynamic k))) = (k < n) /\
  valid_conversion (BaseT (BytesT (Fixed m))) (BaseT (UintT _)) = T /\
  valid_conversion (BaseT (BytesT (Dynamic n))) (BaseT (UintT _)) = (n <= 32) /\
  valid_conversion (BaseT (BytesT (Fixed m))) (BaseT (IntT _)) = T /\
  valid_conversion (BaseT (BytesT (Dynamic n))) (BaseT (IntT _)) = (n <= 32) /\
  valid_conversion (BaseT (BytesT (Fixed m))) (BaseT AddressT) = T /\
  valid_conversion (BaseT (BytesT (Dynamic n))) (BaseT AddressT) = (n <= 32) /\
  valid_conversion (BaseT (BytesT (Fixed m))) (BaseT DecimalT) = T /\
  valid_conversion (BaseT (BytesT (Dynamic n))) (BaseT DecimalT) = (n <= 32) /\
  valid_conversion (BaseT (UintT _)) (BaseT (UintT _)) = T /\
  valid_conversion (BaseT (UintT _)) (BaseT (IntT _)) = T /\
  valid_conversion (BaseT (IntT _)) (BaseT (UintT _)) = T /\
  valid_conversion (BaseT (IntT _)) (BaseT (IntT _)) = T /\
  valid_conversion (BaseT AddressT) (BaseT (UintT _)) = T /\
  (* Vyper's to_bytes_m needs 160 <= 8 * m; evaluate_convert_from left-pads. *)
  valid_conversion (BaseT AddressT) (BaseT (BytesT (Fixed m))) =
    (20 <= m /\ m <= 32) /\
  (* Addresses are unsigned: Vyper rejects signed int -> address
     (_convert_rules.py: (IntegerT, AddressT, not i.is_signed)). *)
  valid_conversion (BaseT (UintT _)) (BaseT AddressT) = T /\
  (* Vyper converts flags only to and from uint256 (vyperlang/vyper#5127). *)
  valid_conversion (FlagT _) (BaseT (UintT n)) = (n = 256) /\
  valid_conversion (FlagT _) (BaseT (BytesT bd)) = (bd = Fixed 32) /\
  valid_conversion (BaseT (UintT n)) (FlagT _) = (n = 256) /\
  valid_conversion (BaseT (UintT n)) (BaseT (BytesT (Fixed m))) = (n <= 8 * m) /\
  valid_conversion (BaseT (IntT n)) (BaseT (BytesT (Fixed m))) = (n <= 8 * m) /\
  (* Bool -> bytesM needs 1 <= m (bytesM is only defined for 1 <= M <= 32); a
     decimal is 168 bits wide (_convert_rules.py: _fits_bytesm). *)
  valid_conversion (BaseT BoolT) (BaseT (BytesT (Fixed m))) = (0 < m) /\
  valid_conversion (BaseT DecimalT) (BaseT (BytesT (Fixed m))) = (168 <= 8 * m) /\
  valid_conversion (BaseT (BytesT (Dynamic n))) (BaseT (StringT _)) = T /\
  valid_conversion (BaseT (StringT n)) (BaseT (StringT k)) = (k < n) /\
  valid_conversion (BaseT (StringT _)) (BaseT (BytesT (Dynamic n))) = T /\
  valid_conversion (BaseT (UintT _)) (BaseT DecimalT) = T /\
  valid_conversion (BaseT (IntT _)) (BaseT DecimalT) = T /\
  valid_conversion (BaseT BoolT) (BaseT DecimalT) = T /\
  valid_conversion (BaseT DecimalT) (BaseT (IntT _)) = T /\
  valid_conversion (BaseT DecimalT) (BaseT (UintT _)) = T /\
  valid_conversion _ _ = F
End

Definition extract32_result_base_ok_def:
  extract32_result_base_ok (BytesT (Fixed n)) = (0 < n) /\
  extract32_result_base_ok (UintT n) = T /\
  extract32_result_base_ok (IntT n) = T /\
  extract32_result_base_ok AddressT = T /\
  extract32_result_base_ok _ = F
End

Definition well_typed_type_builtin_args_def:
  well_typed_type_builtin_args Empty target_ty ts = (ts = []) /\
  well_typed_type_builtin_args MaxValue target_ty ts = (ts = [] /\ is_numeric_type target_ty) /\
  well_typed_type_builtin_args MinValue target_ty ts = (ts = [] /\ is_numeric_type target_ty) /\
  well_typed_type_builtin_args Epsilon target_ty ts = (ts = [] /\ target_ty = BaseT DecimalT) /\
  well_typed_type_builtin_args Convert target_ty ts =
    (LENGTH ts = 1 /\ valid_conversion (HD ts) target_ty) /\
  well_typed_type_builtin_args Extract32 target_ty ts =
    (LENGTH ts = 2 /\ (?m. EL 0 ts = BaseT (BytesT (Dynamic m))) /\
     is_uint_type (EL 1 ts) /\
     (?bt. target_ty = BaseT bt /\ extract32_result_base_ok bt)) /\
  well_typed_type_builtin_args (AbiDecode _) target_ty ts =
    (LENGTH ts = 1 /\ ?n. HD ts = BaseT (BytesT (Dynamic n))) /\
  well_typed_type_builtin_args (AbiEncode _ method_id) target_ty ts =
    (ts <> [] /\ target_ty = TupleT ts /\
     case method_id of NONE => T | SOME bs => LENGTH bs = 4)
End

Definition abi_encode_method_id_size_def:
  abi_encode_method_id_size method_id =
    LENGTH (abi_encode_method_id_bytes method_id)
End

Definition abi_encode_size_ok_def:
  abi_encode_size_ok tenv ensure target_ty method_id n =
    (vyper_abi_size_bound tenv
       (case target_ty of TupleT [t] => if ensure then target_ty else t
                       | _ => target_ty) +
     abi_encode_method_id_size method_id <= n)
End

Definition type_builtin_result_ok_def:
  type_builtin_result_ok tenv (AbiEncode ensure method_id) result_ty target_ty arg_tys =
    (?n. result_ty = BaseT (BytesT (Dynamic n)) ∧ target_ty = TupleT arg_tys ∧
         abi_encode_size_ok tenv ensure target_ty method_id n) ∧
  (* As in Vyper, empty's argument is a value type: never None or (). *)
  type_builtin_result_ok tenv Empty result_ty target_ty arg_tys =
    (result_ty = target_ty /\ assignable_type tenv target_ty) ∧
  type_builtin_result_ok tenv MaxValue result_ty target_ty arg_tys = (result_ty = target_ty) ∧
  type_builtin_result_ok tenv MinValue result_ty target_ty arg_tys = (result_ty = target_ty) ∧
  type_builtin_result_ok tenv Epsilon result_ty target_ty arg_tys = (result_ty = target_ty) ∧
  type_builtin_result_ok tenv Convert result_ty target_ty arg_tys = (result_ty = target_ty) ∧
  type_builtin_result_ok tenv Extract32 result_ty target_ty arg_tys = (result_ty = target_ty) ∧
  type_builtin_result_ok tenv (AbiDecode _) result_ty target_ty arg_tys =
    (result_ty = target_ty /\ assignable_type tenv target_ty /\
     abi_decode_bytes_widths tenv target_ty)
End

Definition bound_at_most_def[simp]:
  bound_at_most (Fixed n) limit = (n ≤ limit) /\
  bound_at_most (Dynamic n) limit = (n ≤ limit)
End

Definition raw_call_return_type_def:
  raw_call_return_type flags =
    if flags.rcf_revert_on_failure then
      if flags.rcf_max_outsize = 0 then NoneT
      else BaseT (BytesT (Dynamic flags.rcf_max_outsize))
    else
      if flags.rcf_max_outsize = 0 then BaseT BoolT
      else TupleT [BaseT BoolT; BaseT (BytesT (Dynamic flags.rcf_max_outsize))]
End

(* ===== Expressions, places, and targets ===== *)

(* Type of an extcall/staticcall keyword operand: value= and gas= are uint256,
   default_return_value= has the call's return type. *)
Definition ext_call_kw_type_def:
  ext_call_kw_type ret_ty EKDefault = ret_ty /\
  ext_call_kw_type ret_ty EKValue = BaseT (UintT 256) /\
  ext_call_kw_type ret_ty EKGas = BaseT (UintT 256)
End

(* The value=/gas= operands of a raw_call: each at most once and a uint256.
   Vyper rejects value= on a static or delegate call, even value=0. *)
Definition raw_call_kws_ok_def:
  raw_call_kws_ok flags kw_args <=>
    ALL_DISTINCT flags.rcf_kws /\ ~MEM EKDefault flags.rcf_kws /\
    MAP expr_type kw_args = MAP (ext_call_kw_type NoneT) flags.rcf_kws /\
    ((flags.rcf_is_delegate \/ flags.rcf_is_static) ==>
     ~MEM EKValue flags.rcf_kws)
End

(* A value of type t may be stored where type u is declared: the same type, or
   t fits u by Vyper's implicit bound widening (a String, Bytes or DynArray
   with a smaller bound, elementwise) and u is well formed. *)
Definition type_widens_to_def:
  type_widens_to tenv t u <=>
    t = u \/ (arg_type_fits t u /\ well_formed_type tenv u)
End

Definition return_type_widens_to_def:
  return_type_widens_to tenv t (BaseT BytesInfT) =
    (?n. t = BaseT (BytesT (Dynamic n))) /\
  return_type_widens_to tenv t (BaseT StringInfT) =
    (?n. t = BaseT (StringT n)) /\
  return_type_widens_to tenv t u = type_widens_to tenv t u
End

(* Positional type contract for creation builtin operands. *)
Definition create_arg_types_ok_def:
  create_arg_types_ok CreateMinimalProxy has_salt tys =
    (tys = [BaseT AddressT; BaseT (UintT 256)] ++
       if has_salt then [BaseT (BytesT (Fixed 32))] else []) /\
  create_arg_types_ok CreateCopyOf has_salt tys =
    (tys = [BaseT AddressT; BaseT (UintT 256)] ++
       if has_salt then [BaseT (BytesT (Fixed 32))] else []) /\
  create_arg_types_ok (CreateFromBlueprint raw_args) has_salt tys =
    (?ctor_tys.
       tys = [BaseT AddressT; BaseT (UintT 256)] ++
         (if has_salt then [BaseT (BytesT (Fixed 32))] else []) ++
         [BaseT (UintT 256)] ++ ctor_tys /\
       (raw_args ==> ?n. ctor_tys = [BaseT (BytesT (Dynamic n))])) /\
  create_arg_types_ok RawCreate has_salt tys =
    (?n ctor_tys.
       n <= 49152 /\
       tys = [BaseT (BytesT (Dynamic n)); BaseT (UintT 256)] ++ ctor_tys ++
         if has_salt then [BaseT (BytesT (Fixed 32))] else [])
End

(* The RawCreate clause hides the salt behind an existential list split, which
   EVAL cannot decide; this form splits the salt off with LAST/FRONT. *)
Theorem create_arg_types_ok_raw_create:
  create_arg_types_ok RawCreate has_salt tys <=>
    if has_salt then
      tys <> [] /\ LAST tys = BaseT (BytesT (Fixed 32)) /\
      ?n ctor_tys. n <= 49152 /\
        FRONT tys = [BaseT (BytesT (Dynamic n)); BaseT (UintT 256)] ++ ctor_tys
    else ?n ctor_tys. n <= 49152 /\
      tys = [BaseT (BytesT (Dynamic n)); BaseT (UintT 256)] ++ ctor_tys
Proof
  Cases_on `has_salt` >> simp[create_arg_types_ok_def] >> eq_tac >> strip_tac
  >- simp[listTheory.LAST_CONS_cond, listTheory.FRONT_DEF,
          rich_listTheory.FRONT_APPEND]
  >- (qexistsl [`n`, `ctor_tys`] >>
      qspec_then `tys` mp_tac listTheory.APPEND_FRONT_LAST >> simp[])
QED

(* Compute twin of create_arg_types_ok_def (used by checker_defs in
   vyperCheckContractLib) with the RawCreate clause in its decidable form;
   keep in sync with create_arg_types_ok_def and create_arg_types_ok_raw_create. *)
Theorem create_arg_types_ok_compute =
  LIST_CONJ
    (List.filter (not o can (find_term (same_const ``RawCreate``)) o concl)
       (CONJUNCTS create_arg_types_ok_def) @
     [GEN_ALL create_arg_types_ok_raw_create])

(* A subscript reads its value base at the base's type, so an internal call
   used as one is typed at its callee's exact return type, as Vyper's
   annotator types a Call under a Subscript (visit_Subscript). *)
Definition subscript_base_type_exact_def:
  subscript_base_type_exact env (Call ty (IntCall _ nsid) _ _) =
    (case FLOOKUP env.fn_sigs nsid of SOME sig => sig.ret_ty = ty | NONE => F) /\
  subscript_base_type_exact env _ = T
End

Theorem subscript_base_type_exact_transfer:
  !env1 env2 e.
    (!k sig. FLOOKUP env1.fn_sigs k = SOME sig ==>
             FLOOKUP env2.fn_sigs k = SOME sig) /\
    subscript_base_type_exact env1 e ==> subscript_base_type_exact env2 e
Proof
  rpt strip_tac >>
  Cases_on `?ty abstract nsid args drv. e = Call ty (IntCall abstract nsid) args drv`
  >- (gvs[subscript_base_type_exact_def] >>
      Cases_on `FLOOKUP env1.fn_sigs nsid` >> gvs[] >>
      first_x_assum drule >> simp[]) >>
  Cases_on `e` >> gvs[subscript_base_type_exact_def] >>
  rename1 `Call _ tgt _ _` >> Cases_on `tgt` >> gvs[subscript_base_type_exact_def]
QED

(* Pinned Vyper local.py:_handle_modification counts direct immutable writes,
   but explicitly excludes complex (struct/array) projections in constructors.
   Do not inherit a direct-root ban through projections. Their deploy/runtime
   permission is already enforced by type_place_target on the parent root. *)
Definition target_mutable_def:
  target_mutable env (NameTarget id) =
    (FLOOKUP env.var_assignable id = SOME T) /\
  target_mutable env (TopLevelNameTarget nsid) =
    (FLOOKUP env.bare_globals nsid = NONE /\
     IS_SOME (FLOOKUP env.toplevel_vtypes nsid)) /\
  target_mutable env (SubscriptTarget tgt e) = T /\
  target_mutable env (AttributeTarget tgt id) = T
End

Theorem target_mutable_static_maps_transfer:
  !tgt env1 env2.
    target_mutable env1 tgt /\
    env2.var_assignable = env1.var_assignable /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt ==>
       FLOOKUP env2.toplevel_vtypes k = SOME vt) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt /\
            FLOOKUP env1.bare_globals k = NONE ==>
       FLOOKUP env2.bare_globals k = NONE) ==>
    target_mutable env2 tgt
Proof
  gen_tac >> Cases_on `tgt` >> simp[target_mutable_def] >>
  rpt strip_tac >> gvs[IS_SOME_EXISTS] >> metis_tac[]
QED

Definition well_typed_expr_def:
  well_typed_expr env (Name ty id) =
    (FLOOKUP env.var_types id = SOME ty) /\
  well_typed_expr env (TopLevelName ty (src_id_opt, id)) =
    ((FLOOKUP env.toplevel_vtypes (src_id_opt, id) = SOME (Type ty) \/
      FLOOKUP env.bare_globals (src_id_opt, id) = SOME ty) /\
     well_formed_type env.type_defs ty /\ ty <> NoneT) /\
  well_typed_expr env (FlagMember ty nsid mid) =
    (ty = FlagT nsid /\ well_formed_type env.type_defs ty /\
     ?ls. FLOOKUP env.flag_members nsid = SOME ls /\ MEM mid ls) /\
  well_typed_expr env (IfExp ty cond e1 e2) =
    (well_typed_expr env cond /\ well_typed_expr env e1 /\ well_typed_expr env e2 /\
     expr_type cond = BaseT BoolT /\
     type_widens_to env.type_defs (expr_type e1) ty /\
     type_widens_to env.type_defs (expr_type e2) ty /\
     well_formed_type env.type_defs ty) /\
  well_typed_expr env (Literal ty l) =
    (well_typed_literal ty l /\ well_formed_type env.type_defs ty) /\
  well_typed_expr env (StructLit ty nsid kes) =
    (well_typed_named_exprs env kes /\ well_formed_type env.type_defs ty /\
     ?args. ty = StructT nsid /\
       FLOOKUP env.type_defs nsid = SOME (StructArgs args) /\
       MAP FST kes = MAP FST args /\
       arg_types_fit (MAP (expr_type o SND) kes) (MAP SND args)) /\
  well_typed_expr env (Subscript ty e1 e2) =
    (well_typed_expr env e2 /\ well_formed_type env.type_defs ty /\
     ((well_typed_expr env e1 /\ subscript_type_ok (expr_type e1) e2 ty /\
       subscript_base_type_exact env e1) \/
      (?vt. type_place_expr env e1 = SOME vt /\
            subscript_vtype vt e2 = SOME (Type ty)))) /\
  well_typed_expr env (Attribute ty e id) =
    (well_typed_expr env e /\ attribute_type_ok env.type_defs (expr_type e) id ty /\
     well_formed_type env.type_defs ty) /\
  well_typed_expr env (Builtin ty blt es) =
    (well_typed_exprs env es /\ well_typed_builtin_app ty blt (MAP expr_type es) /\
     slice_operands_ok blt es /\ builtin_operands_ok ty blt es /\
     well_formed_type env.type_defs ty /\
     (* As in Vyper, a list literal has a value type: no empty tuple and no
        None-typed element. *)
     (case blt of MakeArray _ _ => assignable_type env.type_defs ty | _ => T)) /\
  well_typed_expr env (TypeBuiltin ty tb target_ty es) =
    (well_typed_exprs env es /\ well_formed_type env.type_defs ty /\
     type_builtin_result_ok env.type_defs tb ty target_ty (MAP expr_type es) /\
     well_typed_type_builtin_args tb target_ty (MAP expr_type es)) /\
  well_typed_expr env (Pop ty tgt) =
    (?n. type_place_target env tgt = SOME (Type (ArrayT ty (Dynamic n))) /\
         assignable_type env.type_defs (ArrayT ty (Dynamic n)) /\
         (case tgt of
          | TopLevelNameTarget nsid =>
              IS_NONE (FLOOKUP env.bare_global_assignable nsid)
          | _ => T)) /\
  (* drv is always NONE; well_typed_opt stays so the definition (and its
     induction theorem) keeps well_typed_opt in the mutual recursion. *)
  well_typed_expr env (Call ty (IntCall _ (src_id_opt, fn_name)) args drv) =
    (well_typed_exprs env args /\ drv = NONE /\ well_typed_opt env drv /\
     well_formed_type env.type_defs ty /\
     ?sig. FLOOKUP env.fn_sigs (src_id_opt, fn_name) = SOME sig /\
       type_widens_to env.type_defs sig.ret_ty ty /\
       LENGTH args <= LENGTH sig.param_types /\
       LENGTH sig.param_types - sig.num_defaults <= LENGTH args /\
       LIST_REL (type_widens_to env.type_defs) (MAP expr_type args)
         (TAKE (LENGTH args) sig.param_types)) /\
  well_typed_expr env (Call ty (ExtCall is_static _ (_, arg_types, ret_ty) opts) args drv) =
    (well_typed_exprs env args /\ drv = NONE /\ well_formed_type env.type_defs ty /\
     ty = ret_ty /\ ext_call_opts_ok is_static opts /\
     (* Vyper rejects default_return_value on a call that returns nothing
        (semantics/types/function.py). *)
     (ret_ty = NoneT ==> ~MEM EKDefault opts) /\
     (* Vyper's type annotations can't name None, nested or not
        (semantics/types/utils.py), and interface parameters are
        assignable, as params_ok requires of InterfaceDecl. *)
     (ret_ty <> NoneT ==> assignable_type env.type_defs ret_ty) /\
     EVERY (assignable_type env.type_defs) arg_types /\
     (* Vyper has only bytes1 through bytes32 (RANGE_1_32 in
        semantics/types/primitives.py), so no ABI type of the call,
        nested or not, contains bytes0. *)
     abi_decode_bytes_widths env.type_defs ret_ty /\
     EVERY (abi_decode_bytes_widths env.type_defs) arg_types /\
     LENGTH args = 1 + LENGTH arg_types + LENGTH opts /\
     expr_type (HD args) = BaseT AddressT /\
     (* positional arguments may be narrower than the declared types *)
     EVERY (well_formed_type env.type_defs) arg_types /\
     arg_types_fit (MAP expr_type (TAKE (LENGTH arg_types) (TL args)))
       arg_types /\
     arg_types_fit (MAP expr_type (DROP (1 + LENGTH arg_types) args))
       (MAP (ext_call_kw_type ret_ty) opts)) /\
  well_typed_expr env (Call ty (Send has_gas) args drv) =
    (well_typed_exprs env args /\ drv = NONE /\ ty = NoneT /\
     MAP expr_type args = [BaseT AddressT; BaseT (UintT 256)] ++
       (if has_gas then [BaseT (UintT 256)] else [])) /\
  well_typed_expr env (Call ty (RawCallTarget flags) args drv) =
    (well_typed_exprs env args /\ drv = NONE /\ ty = raw_call_return_type flags /\
     flags.rcf_max_outsize < dimword(:256) /\
     ~(flags.rcf_is_delegate /\ flags.rcf_is_static) /\
     LENGTH args = 2 + LENGTH flags.rcf_kws /\
     raw_call_kws_ok flags (DROP 2 args) /\
     EL 0 (MAP expr_type args) = BaseT AddressT /\
     (?n. EL 1 (MAP expr_type args) = BaseT (BytesT (Dynamic n)))) /\
  well_typed_expr env (Call ty (RawCallCalldataTarget flags) args drv) =
    (well_typed_exprs env args /\ drv = NONE /\ ty = raw_call_return_type flags /\
     flags.rcf_max_outsize < dimword(:256) /\
     ~(flags.rcf_is_delegate /\ flags.rcf_is_static) /\
     LENGTH args = 1 + LENGTH flags.rcf_kws /\
     raw_call_kws_ok flags (DROP 1 args) /\
     EL 0 (MAP expr_type args) = BaseT AddressT) /\
  well_typed_expr env (Call ty RawLog args drv) =
    (well_typed_exprs env args /\ drv = NONE /\ ty = NoneT /\ LENGTH args = 2 /\
     (?n. EL 0 (MAP expr_type args) =
            ArrayT (BaseT (BytesT (Fixed 32))) (Dynamic n) /\ n <= 4) /\
     (case EL 0 args of
        Builtin _ (MakeArray _ _) topics => LENGTH topics <= 4
      | _ => F) /\
     (EL 1 (MAP expr_type args) = BaseT (BytesT (Fixed 32)) \/
      ?n. EL 1 (MAP expr_type args) = BaseT (BytesT (Dynamic n)))) /\
  well_typed_expr env (Call ty RawRevert args drv) =
    (well_typed_exprs env args /\ drv = NONE /\ ty = NoneT /\ LENGTH args = 1 /\
     (?n. HD (MAP expr_type args) = BaseT (BytesT (Dynamic n)))) /\
  well_typed_expr env (Call ty SelfDestructTarget args drv) =
    (well_typed_exprs env args /\ drv = NONE /\ ty = NoneT /\ LENGTH args = 1 /\
     HD (MAP expr_type args) = BaseT AddressT) /\
  well_typed_expr env (Call ty (CreateTarget kind has_salt rof _) args drv) =
    (well_typed_exprs env args /\ drv = NONE /\ ty = BaseT AddressT /\
     create_arg_types_ok kind has_salt (MAP expr_type args)) /\

  type_place_expr env (TopLevelName ty (src_id_opt, id)) =
    (case FLOOKUP env.toplevel_vtypes (src_id_opt, id) of
     | SOME vt => if vtype_annotation_ok vt ty then SOME vt else NONE
     | NONE => NONE) /\
  type_place_expr env (Subscript ty e1 e2) =
    (if well_typed_expr env e2 then
       case type_place_expr env e1 of
       | SOME vt =>
           (case subscript_vtype vt e2 of
            | SOME vt' => if vtype_annotation_ok vt' ty then SOME vt' else NONE
            | NONE => NONE)
       | NONE => NONE
     else NONE) /\
  type_place_expr env _ = NONE /\

  type_place_target env (NameTarget id) =
    (case (FLOOKUP env.var_types id, FLOOKUP env.var_assignable id) of
     | (SOME ty, SOME T) => SOME (Type ty)
     | _ => NONE) /\
  type_place_target env (TopLevelNameTarget (src_id_opt, id)) =
    (case FLOOKUP env.bare_global_assignable (src_id_opt,id) of
     | SOME ty => SOME (Type ty)
     | NONE =>
         if IS_SOME (FLOOKUP env.bare_globals (src_id_opt,id)) then NONE
         else FLOOKUP env.toplevel_vtypes (src_id_opt,id)) /\
  type_place_target env (SubscriptTarget tgt e) =
    (if well_typed_expr env e then
       case type_place_target env tgt of
       | SOME vt => subscript_vtype vt e
       | NONE => NONE
     else NONE) /\
  type_place_target env (AttributeTarget tgt id) =
    (case type_place_target env tgt of
     | SOME (Type tgt_ty) =>
         (case attribute_type env.type_defs tgt_ty id of
          | SOME ty => SOME (Type ty)
          | NONE => NONE)
     | _ => NONE) /\

  well_typed_exprs env [] = T /\
  well_typed_exprs env (e::es) = (well_typed_expr env e /\ well_typed_exprs env es) /\
  well_typed_opt env NONE = T /\
  well_typed_opt env (SOME e) = well_typed_expr env e /\
  well_typed_named_exprs env [] = T /\
  well_typed_named_exprs env ((k,e)::kes) =
    (well_typed_expr env e /\ well_typed_named_exprs env kes)
Termination
  WF_REL_TAC `measure (\x. case x of
    | INL (_, e) => expr_size e
    | INR (INL (_, e)) => expr_size e
    | INR (INR (INL (_, tgt))) => base_assignment_target_size tgt
    | INR (INR (INR (INL (_, es)))) => list_size expr_size es
    | INR (INR (INR (INR (INL (_, opt))))) => option_size expr_size opt
    | INR (INR (INR (INR (INR (_, kes))))) =>
        list_size (pair_size (list_size char_size) expr_size) kes)`
  \\ simp[expr_size_def, listTheory.list_size_def,
          basicSizeTheory.pair_size_def, basicSizeTheory.option_size_def]
End

Theorem exists_some_option_case[local]:
  (?x. opt = SOME x /\ P x) <=> option_CASE opt F P
Proof
  Cases_on `opt` >> simp[]
QED

(* Compute twin of well_typed_expr_def (used by checker_defs in
   vyperCheckContractLib), rewriting each `?x. opt = SOME x /\ P x` as a case
   split on opt so EVAL reduces it without quantifier instantiation, including
   inside another existential's body (a call as the key of a nested HashMap
   read); keep in sync with well_typed_expr_def. *)
Theorem well_typed_expr_compute =
  Ho_Rewrite.PURE_REWRITE_RULE [exists_some_option_case] well_typed_expr_def

Definition well_typed_target_def:
  well_typed_target env bt ty = (type_place_target env bt = SOME (Type ty))
End

Definition well_typed_atarget_def:
  well_typed_atarget env (BaseTarget bt) ty = well_typed_target env bt ty /\
  well_typed_atarget env (TupleTarget tgts) ty =
    (* Neither pinned Python backend can generate nested tuple targets. *)
    (EVERY (\tgt. case tgt of BaseTarget _ => T | TupleTarget _ => F) tgts /\
     ?tys. LIST_REL (\tgt ty. well_typed_atarget env tgt ty) tgts tys /\ ty = TupleT tys)
Termination
  WF_REL_TAC `measure (\(_,t,_). assignment_target_size t)`
End

(* A value of type t may be assigned to the target: the target's declared
   type, for a tuple the tuple of its members' declared types, is t or a wider
   one (type_widens_to). *)
Definition atarget_accepts_def:
  atarget_accepts env (BaseTarget bt) t =
    (case type_place_target env bt of
     | SOME (Type ty) => type_widens_to env.type_defs t ty
     | _ => F) /\
  atarget_accepts env (TupleTarget tgts) t =
    (case OPT_MMAP (\tgt. case tgt of
                          | BaseTarget bt =>
                              (case type_place_target env bt of
                               | SOME (Type ty) => SOME ty
                               | _ => NONE)
                          | TupleTarget _ => NONE) tgts of
     | SOME tys => type_widens_to env.type_defs t (TupleT tys)
     | NONE => F)
End

Definition well_typed_custom_error_def:
  well_typed_custom_error env err =
    well_typed_exprs env (custom_error_exprs err)
End


(* ===== Writes to a for loop's iterated array ===== *)

(* Vyper rejects a for loop whose body writes to the place it iterates over
   (ImmutableViolation "Cannot modify loop variable" in
   vyper/semantics/analysis/local.py).  The evaluator iterates over a copy
   of the array but the compiled loop reads it in place, so the two agree
   only on programs Vyper accepts.

   A place is compared by VarAccess (base.py): its variable and its
   attribute path up to the first subscript, which is an analysis barrier.
   place_access tgt [] gives both.

   Here a call counts only its arguments.  The state variables an internal
   callee writes, which Vyper counts too, are checked with the whole
   contract in sight: stmt_loop_calls_ok in vyperTypeContract. *)
Definition place_access_def:
  place_access (NameTarget id) attrs = (NameTarget id, attrs) /\
  place_access (TopLevelNameTarget n) attrs = (TopLevelNameTarget n, attrs) /\
  place_access (SubscriptTarget tgt _) attrs = place_access tgt [] /\
  place_access (AttributeTarget tgt a) attrs = place_access tgt (a::attrs)
End

(* VarAccess.contains: writing w may change place p. *)
Definition place_contains_def:
  place_contains w p <=>
    FST (place_access w []) = FST (place_access p []) /\
    isPREFIX (SND (place_access w [])) (SND (place_access p []))
End

(* _get_variable_access on an iterator, also through a ternary's arms:
   the places it may read in place.  The compiled ternary uses an arm's
   memory directly when its layout is the result's (compile_ifexp_arm, like
   lower_IfExp in Python), also under a subscript or attribute.  Stricter
   than Vyper, whose _get_variable_access doesn't look into a ternary. *)
Definition expr_places_def:
  expr_places (Name _ id) = [NameTarget id] /\
  expr_places (TopLevelName _ n) = [TopLevelNameTarget n] /\
  expr_places (Subscript _ e i) =
    MAP (\tgt. SubscriptTarget tgt i) (expr_places e) /\
  expr_places (Attribute _ e a) =
    MAP (\tgt. AttributeTarget tgt a) (expr_places e) /\
  expr_places (IfExp _ _ e1 e2) = expr_places e1 ++ expr_places e2 /\
  expr_places _ = []
End

(* ok holds of every place written by pop() in an expression.  The
   evaluator ignores a Call's last field. *)
Definition expr_writes_ok_def:
  expr_writes_ok ok (Name _ _) = T /\
  expr_writes_ok ok (TopLevelName _ _) = T /\
  expr_writes_ok ok (FlagMember _ _ _) = T /\
  expr_writes_ok ok (IfExp _ c x y) =
    (expr_writes_ok ok c /\ expr_writes_ok ok x /\ expr_writes_ok ok y) /\
  expr_writes_ok ok (Literal _ _) = T /\
  expr_writes_ok ok (StructLit _ _ kes) =
    EVERY (expr_writes_ok ok) (MAP SND kes) /\
  expr_writes_ok ok (Subscript _ x y) =
    (expr_writes_ok ok x /\ expr_writes_ok ok y) /\
  expr_writes_ok ok (Attribute _ x _) = expr_writes_ok ok x /\
  expr_writes_ok ok (Builtin _ _ es) = EVERY (expr_writes_ok ok) es /\
  expr_writes_ok ok (TypeBuiltin _ _ _ es) = EVERY (expr_writes_ok ok) es /\
  expr_writes_ok ok (Pop _ tgt) = (ok tgt /\ target_writes_ok ok tgt) /\
  expr_writes_ok ok (Call _ _ es _) = EVERY (expr_writes_ok ok) es /\
  target_writes_ok ok (NameTarget _) = T /\
  target_writes_ok ok (TopLevelNameTarget _) = T /\
  target_writes_ok ok (SubscriptTarget tgt e) =
    (target_writes_ok ok tgt /\ expr_writes_ok ok e) /\
  target_writes_ok ok (AttributeTarget tgt _) = target_writes_ok ok tgt
Termination
  WF_REL_TAC `measure (\x. case x of
    | INL (_,e) => expr_size e
    | INR (_,tgt) => base_assignment_target_size tgt)` >>
  rw[] >>
  TRY (Induct_on `kes` >> rw[] >> PairCases_on `h` >> rw[] >>
       res_tac >> simp[] >> NO_TAC) >>
  Induct_on `es` >> rw[] >> res_tac >> simp[]
End

Definition atarget_writes_ok_def:
  atarget_writes_ok ok (BaseTarget tgt) = (ok tgt /\ target_writes_ok ok tgt) /\
  atarget_writes_ok ok (TupleTarget tgts) = EVERY (atarget_writes_ok ok) tgts
Termination
  WF_REL_TAC `measure (\(_,tgt). assignment_target_size tgt)` >>
  rw[] >> Induct_on `tgts` >> rw[] >> res_tac >> simp[]
End

(* ok holds of every place a statement writes: assignment targets, append()
   and pop() targets, in nested statements and expressions too. *)
Definition stmt_writes_ok_def:
  stmt_writes_ok ok Pass = T /\
  stmt_writes_ok ok Continue = T /\
  stmt_writes_ok ok Break = T /\
  stmt_writes_ok ok (Expr e) = expr_writes_ok ok e /\
  stmt_writes_ok ok (For _ _ it _ body) =
    ((case it of
      | Array e => expr_writes_ok ok e
      | Range x y => expr_writes_ok ok x /\ expr_writes_ok ok y) /\
     stmts_writes_ok ok body) /\
  stmt_writes_ok ok (If e yes no) =
    (expr_writes_ok ok e /\ stmts_writes_ok ok yes /\ stmts_writes_ok ok no) /\
  stmt_writes_ok ok (Assert e reason) =
    (expr_writes_ok ok e /\
     case reason of
     | AssertReason r => expr_writes_ok ok r
     | AssertCustomError err => EVERY (expr_writes_ok ok) (custom_error_exprs err)
     | _ => T) /\
  stmt_writes_ok ok (Log _ es) = EVERY (expr_writes_ok ok) es /\
  stmt_writes_ok ok (Raise reason) =
    (case reason of
     | RaiseReason r => expr_writes_ok ok r
     | RaiseCustomError err => EVERY (expr_writes_ok ok) (custom_error_exprs err)
     | _ => T) /\
  stmt_writes_ok ok (Return NONE) = T /\
  stmt_writes_ok ok (Return (SOME e)) = expr_writes_ok ok e /\
  stmt_writes_ok ok (Assign tgt e) =
    (atarget_writes_ok ok tgt /\ expr_writes_ok ok e) /\
  stmt_writes_ok ok (AugAssign _ tgt _ e) =
    (ok tgt /\ target_writes_ok ok tgt /\ expr_writes_ok ok e) /\
  stmt_writes_ok ok (Append tgt e) =
    (ok tgt /\ target_writes_ok ok tgt /\ expr_writes_ok ok e) /\
  stmt_writes_ok ok (Extend tgt e) =
    (ok tgt /\ target_writes_ok ok tgt /\ expr_writes_ok ok e) /\
  stmt_writes_ok ok (AnnAssign _ _ e) = expr_writes_ok ok e /\
  stmts_writes_ok ok [] = T /\
  stmts_writes_ok ok (s::ss) = (stmt_writes_ok ok s /\ stmts_writes_ok ok ss)
Termination
  WF_REL_TAC `measure (\x. case x of
    | INL (_,s) => stmt_size s
    | INR (_,ss) => list_size stmt_size ss)` >>
  simp[]
End

Definition local_root_popped_def:
  local_root_popped t e <=>
    case FST (place_access t []) of
    | NameTarget id =>
        MEM (WriteAcc (LocalRef id)) (accesses_expr e)
    | _ => F
End

Definition local_target_subscript_overlap_def:
  local_target_subscript_overlap target_ty t e <=>
    local_root_popped t e /\ target_passes_dynamic_index target_ty t
End

Definition local_aug_assign_overlap_def:
  local_aug_assign_overlap t e <=>
    t <> FST (place_access t []) /\ local_root_popped t e
End

Definition overlap_target_type_def:
  overlap_target_type env (NameTarget id) =
    OPTION_MAP Type (FLOOKUP env.var_types id) /\
  overlap_target_type env (TopLevelNameTarget _) = NONE /\
  overlap_target_type env (SubscriptTarget t e) =
    OPTION_BIND (overlap_target_type env t) (\vt. subscript_vtype vt e) /\
  overlap_target_type env (AttributeTarget t fld) =
    (case overlap_target_type env t of
     | SOME (Type ty) => OPTION_MAP Type (attribute_type env.type_defs ty fld)
     | _ => NONE)
End

Definition local_target_subscripts_ok_def:
  local_target_subscripts_ok env (SubscriptTarget t e) =
    (~local_target_subscript_overlap (overlap_target_type env) t e /\
     local_target_subscripts_ok env t) /\
  local_target_subscripts_ok env (AttributeTarget t fld) =
    local_target_subscripts_ok env t /\
  local_target_subscripts_ok env _ = T
End

Definition local_targets_ok_def:
  local_targets_ok env [] = T /\
  local_targets_ok env (s::ss) =
    (case s of
     | AnnAssign id ty e =>
         expr_writes_ok (local_target_subscripts_ok env) e /\
         local_targets_ok (extend_local env id ty T) ss
     | AugAssign ty tgt bop e =>
         ~local_aug_assign_overlap tgt e /\
         stmt_writes_ok (local_target_subscripts_ok env) s /\
         local_targets_ok env ss
     | If e yes no =>
         expr_writes_ok (local_target_subscripts_ok env) e /\
         local_targets_ok env yes /\ local_targets_ok env no /\
         local_targets_ok env ss
     | For id ty it n loop_stmts =>
         stmt_writes_ok (local_target_subscripts_ok env) (For id ty it n []) /\
         local_targets_ok (extend_local env id ty F) loop_stmts /\
         local_targets_ok env ss
     | _ =>
         stmt_writes_ok (local_target_subscripts_ok env) s /\
         local_targets_ok env ss)
Termination
  WF_REL_TAC `measure (\(_,ss). list_size stmt_size ss)` >>
  simp[]
End

(* The expression's source is a function call (a vy_ast.Call), whose
   result Vyper doesn't iterate over (IteratorException "Cannot iterate over
   the result of a function call" in visit_For,
   vyper/semantics/analysis/local.py).  extcall and staticcall have their
   own AST nodes there, and a list literal is a MakeArray builtin here.  The
   remaining builtins are calls or, like msg.sender, never arrays. *)
Definition call_result_expr_def:
  call_result_expr (Pop _ _) = T /\
  call_result_expr (TypeBuiltin _ _ _ _) = T /\
  call_result_expr (Builtin _ (MakeArray _ _) _) = F /\
  call_result_expr (Builtin _ _ _) = T /\
  call_result_expr (Call _ (ExtCall _ _ _ _) _ _) = F /\
  call_result_expr (Call _ _ _ _) = T /\
  call_result_expr _ = F
End

(* A call Vyper doesn't count as state-modifying: a staticcall or a raw_call
   with is_static_call=True.  An extcall's function is nonpayable or payable
   (visit_Call), a non-static raw_call and the create builtins modify state,
   and send, raw_log, raw_revert and selfdestruct are statements.  Internal
   calls count as static here only because fn_sig carries no mutability. *)
Definition call_target_static_def:
  call_target_static (IntCall _ _) = T /\
  call_target_static (ExtCall static _ _ _) = static /\
  call_target_static (RawCallTarget flags) = flags.rcf_is_static /\
  call_target_static (RawCallCalldataTarget flags) = flags.rcf_is_static /\
  call_target_static _ = F
End

(* Every call anywhere in the expression is static (call_target_static). *)
Definition expr_static_calls_def:
  expr_static_calls (Name _ _) = T /\
  expr_static_calls (TopLevelName _ _) = T /\
  expr_static_calls (FlagMember _ _ _) = T /\
  expr_static_calls (IfExp _ c x y) =
    (expr_static_calls c /\ expr_static_calls x /\ expr_static_calls y) /\
  expr_static_calls (Literal _ _) = T /\
  expr_static_calls (StructLit _ _ kes) = EVERY expr_static_calls (MAP SND kes) /\
  expr_static_calls (Subscript _ x y) =
    (expr_static_calls x /\ expr_static_calls y) /\
  expr_static_calls (Attribute _ x _) = expr_static_calls x /\
  expr_static_calls (Builtin _ _ es) = EVERY expr_static_calls es /\
  expr_static_calls (TypeBuiltin _ _ _ es) = EVERY expr_static_calls es /\
  expr_static_calls (Pop _ tgt) = target_static_calls tgt /\
  expr_static_calls (Call _ ct es drv) =
    (call_target_static ct /\ EVERY expr_static_calls es /\
     case drv of NONE => T | SOME d => expr_static_calls d) /\
  target_static_calls (NameTarget _) = T /\
  target_static_calls (TopLevelNameTarget _) = T /\
  target_static_calls (SubscriptTarget tgt e) =
    (target_static_calls tgt /\ expr_static_calls e) /\
  target_static_calls (AttributeTarget tgt _) = target_static_calls tgt
Termination
  WF_REL_TAC `measure (\x. case x of
    | INL e => expr_size e
    | INR tgt => base_assignment_target_size tgt)` >>
  rw[] >>
  TRY (Induct_on `kes` >> rw[] >> PairCases_on `h` >> rw[] >>
       res_tac >> simp[] >> NO_TAC) >>
  TRY (Induct_on `es` >> rw[] >> res_tac >> simp[] >> NO_TAC) >>
  Cases_on `drv` >> fs[]
End

(* Vyper also rejects a state-modifying call anywhere in an iterator
   (StateAccessViolation "May not call state modifying function within a
   range expression or for loop iterator", and in codegen "Cannot make
   modifying calls from a range expression"): here, a pop(), which
   expr_writes_ok (\_. F) excludes, or a non-static call (expr_static_calls).
   Nonpayable internal calls stay accepted: fn_sig carries no mutability. *)
Definition well_typed_iterator_def:
  well_typed_iterator env typ (Array e) =
    (well_typed_expr env e /\
     (case expr_type e of
        ArrayT elem _ => type_widens_to env.type_defs elem typ
      | _ => F) /\
     ~call_result_expr e /\ expr_writes_ok (\_. F) e /\ expr_static_calls e) /\
  well_typed_iterator env typ (Range e1 e2) =
    (well_typed_expr env e1 /\ well_typed_expr env e2 /\
     is_int_type typ /\ expr_type e1 = typ /\ expr_type e2 = typ /\
     expr_writes_ok (\_. F) e1 /\ expr_writes_ok (\_. F) e2 /\
     expr_static_calls e1 /\ expr_static_calls e2)
End

Definition iterator_unmodified_def:
  iterator_unmodified (Range _ _) body = T /\
  iterator_unmodified (Array e) body =
    EVERY (\p. stmts_writes_ok (\w. ~place_contains w p) body) (expr_places e)
End

(* ===== Executable statement typing ===== *)

Definition type_stmt_def:
  type_stmt env ret_ty Pass = SOME env /\
  type_stmt env ret_ty Continue = SOME env /\
  type_stmt env ret_ty Break = SOME env /\
  type_stmt env ret_ty (Expr e) =
    (if well_typed_expr env e /\ ~(?kt vt. type_place_expr env e = SOME (HashMapT kt vt)) then SOME env else NONE) /\
  type_stmt env ret_ty (Return NONE) =
    (if ret_ty = NoneT then SOME env else NONE) /\
  type_stmt env ret_ty (Return (SOME e)) =
    (if well_typed_expr env e /\
        return_type_widens_to env.type_defs (expr_type e) ret_ty /\
        ret_ty <> NoneT then SOME env else NONE) /\
  type_stmt env ret_ty (Raise RaiseBare) = SOME env /\
  type_stmt env ret_ty (Raise RaiseUnreachable) = SOME env /\
  type_stmt env ret_ty (Raise (RaiseReason e)) =
    (if well_typed_expr env e /\ (?n. expr_type e = BaseT (StringT n)) then SOME env else NONE) /\
  type_stmt env ret_ty (Raise (RaiseCustomError err)) =
    (if well_typed_custom_error env err then SOME env else NONE) /\
  type_stmt env ret_ty (Assert e AssertBare) =
    (if well_typed_expr env e /\ expr_type e = BaseT BoolT then SOME env else NONE) /\
  type_stmt env ret_ty (Assert e AssertUnreachable) =
    (if well_typed_expr env e /\ expr_type e = BaseT BoolT then SOME env else NONE) /\
  type_stmt env ret_ty (Assert e (AssertReason se)) =
    (if well_typed_expr env e /\ well_typed_expr env se /\ expr_type e = BaseT BoolT /\
        (?n. expr_type se = BaseT (StringT n)) then SOME env else NONE) /\
  type_stmt env ret_ty (Assert e (AssertCustomError err)) =
    (if well_typed_expr env e ∧ expr_type e = BaseT BoolT ∧
        well_typed_custom_error env err then SOME env else NONE) /\
  type_stmt env ret_ty (Log id es) =
    (case FLOOKUP env.event_fields id of
       NONE => NONE
     | SOME fields =>
         if well_typed_exprs env es /\ LENGTH es = LENGTH fields /\
            LIST_REL (\e ((_,fty),_). arg_type_fits (expr_type e) fty) es fields
         then SOME env else NONE) /\
  type_stmt env ret_ty (AnnAssign id typ e) =
    (if well_typed_expr env e /\ assignable_type env.type_defs typ /\
        type_widens_to env.type_defs (expr_type e) typ /\ id NOTIN FDOM env.var_types
     then SOME (extend_local env id typ T)
     else NONE) /\
  type_stmt env ret_ty (Append bt e) =
    (case type_place_target env bt of
     | SOME (Type (ArrayT elem_ty (Dynamic n))) =>
         if target_mutable env bt /\ well_typed_expr env e /\
            type_widens_to env.type_defs (expr_type e) elem_ty /\
            assignable_type env.type_defs elem_ty then SOME env else NONE
     | _ => NONE) /\
  type_stmt env ret_ty (Extend bt e) =
    (case (type_place_target env bt, expr_type e) of
     | (SOME (Type (ArrayT elem_ty (Dynamic n))), ArrayT src_ty (Dynamic m)) =>
         if target_mutable env bt /\ well_typed_expr env e /\
            type_widens_to env.type_defs src_ty elem_ty /\
            assignable_type env.type_defs elem_ty then SOME env else NONE
     | _ => NONE) /\
  type_stmt env ret_ty (Assign tgt e) =
    (if atarget_accepts env tgt (expr_type e) /\ well_typed_expr env e /\
        assignable_type env.type_defs (expr_type e) then SOME env else NONE) /\
  type_stmt env ret_ty (AugAssign ty bt bop e) =
    (if target_mutable env bt /\ well_typed_target env bt ty /\ well_typed_expr env e /\
        assignable_type env.type_defs ty /\
        assignable_type env.type_defs (expr_type e) /\
        well_typed_binop ty bop ty (expr_type e) /\ bop <> In /\ bop <> NotIn /\
        augassign_operand_ok ty bop e
     then SOME env else NONE) /\
  type_stmt env ret_ty (If e ss1 ss2) =
    (if well_typed_expr env e /\ expr_type e = BaseT BoolT /\
        IS_SOME (type_stmts env ret_ty ss1) /\ IS_SOME (type_stmts env ret_ty ss2)
     then SOME env else NONE) /\
  type_stmt env ret_ty (For id typ it n body) =
    (if assignable_type env.type_defs typ /\ well_typed_iterator env typ it /\
        (case it of
           Range (Literal _ (IntL start)) (Literal _ (IntL finish)) =>
             start < finish /\ n = Num (finish - start)
         | Range _ _ => 0 < n /\ well_typed_literal typ (IntL (&n))
         | Array e =>
             (case expr_type e of
                ArrayT _ bd => bd = Fixed n \/ bd = Dynamic n
              | _ => F)) /\
        id NOTIN FDOM env.var_types /\ iterator_unmodified it body /\
        IS_SOME (type_stmts (extend_local env id typ F) ret_ty body)
     then SOME env else NONE) /\
  type_stmts env ret_ty [] = SOME env /\
  type_stmts env ret_ty (s::ss) =
    (case type_stmt env ret_ty s of NONE => NONE | SOME env' => type_stmts env' ret_ty ss)
Termination
  WF_REL_TAC `measure (\x.
    case x of INL(_,_,t) => stmt_size t
            | INR(_,_,ts) => list_size stmt_size ts)`
End

Theorem type_stmt_for_range_literal_bounds:
  type_stmt env ret_ty
    (For id typ (Range (Literal start_ty (IntL start))
                      (Literal end_ty (IntL finish))) n body) = SOME env' ==>
  start < finish /\ n = Num (finish - start)
Proof
  rw[type_stmt_def, AllCaseEqs()]
QED

Theorem type_stmt_for_array_bound:
  type_stmt env ret_ty (For id typ (Array e) n body) = SOME env' ==>
  ?elem. (expr_type e = ArrayT elem (Fixed n) \/
          expr_type e = ArrayT elem (Dynamic n)) /\
         type_widens_to env.type_defs elem typ
Proof
  Cases_on `expr_type e` >>
  rw[Once type_stmt_def, well_typed_iterator_def, AllCaseEqs()]
QED

(* Conservative syntactic control-flow predicate for callable bodies.  If this
 * holds for a statement/list, the evaluator should not be able to fall through
 * normally; the semantic boundary lemma is proved in vyperTypeStmtSoundness. *)
Definition expr_no_fallthrough_def:
  expr_no_fallthrough (Call _ RawRevert _ _) = T /\
  expr_no_fallthrough (Call _ SelfDestructTarget _ _) = T /\
  expr_no_fallthrough _ = F
End

Definition stmt_no_fallthrough_def:
  stmt_no_fallthrough Pass = F /\
  stmt_no_fallthrough Continue = T /\
  stmt_no_fallthrough Break = T /\
  stmt_no_fallthrough (Expr e) = expr_no_fallthrough e /\
  stmt_no_fallthrough (For id ty it n body) = F /\
  stmt_no_fallthrough (If e ss1 ss2) =
    (stmts_no_fallthrough ss1 /\ stmts_no_fallthrough ss2) /\
  stmt_no_fallthrough (Assert e reason) = F /\
  stmt_no_fallthrough (Log id es) = F /\
  stmt_no_fallthrough (Raise reason) = T /\
  stmt_no_fallthrough (Return opt_e) = T /\
  stmt_no_fallthrough (Assign tgt e) = F /\
  stmt_no_fallthrough (AugAssign ty bt bop e) = F /\
  stmt_no_fallthrough (Append bt e) = F /\
  stmt_no_fallthrough (Extend bt e) = F /\
  stmt_no_fallthrough (AnnAssign id ty e) = F /\
  stmts_no_fallthrough [] = F /\
  stmts_no_fallthrough (s::ss) =
    (stmt_no_fallthrough s \/ stmts_no_fallthrough ss)
Termination
  WF_REL_TAC `measure (\x.
    case x of INL t => stmt_size t
            | INR ts => list_size stmt_size ts)` >>
  simp[stmt_size_def]
End

(* Static predicate for callable bodies: loop-control exceptions may be used
 * inside loops, but Break/Continue must not escape a callable body boundary
 * where handle_function would convert them to TypeError. *)
Definition stmt_no_control_escape_def:
  stmt_no_control_escape Pass = T /\
  stmt_no_control_escape Continue = F /\
  stmt_no_control_escape Break = F /\
  stmt_no_control_escape (Expr e) = T /\
  stmt_no_control_escape (Return opt_e) = T /\
  stmt_no_control_escape (Raise reason) = T /\
  stmt_no_control_escape (Assert e reason) = T /\
  stmt_no_control_escape (Log id es) = T /\
  stmt_no_control_escape (AnnAssign id typ e) = T /\
  stmt_no_control_escape (Append bt e) = T /\
  stmt_no_control_escape (Extend bt e) = T /\
  stmt_no_control_escape (Assign tgt e) = T /\
  stmt_no_control_escape (AugAssign ty bt bop e) = T /\
  stmt_no_control_escape (If e ss1 ss2) =
    (stmts_no_control_escape ss1 /\ stmts_no_control_escape ss2) /\
  stmt_no_control_escape (For id typ it n body) = T /\
  stmts_no_control_escape [] = T /\
  stmts_no_control_escape (s::ss) =
    (stmt_no_control_escape s /\
     (stmt_no_fallthrough s \/ stmts_no_control_escape ss))
Termination
  WF_REL_TAC `measure (\x.
    case x of INL t => stmt_size t
            | INR ts => list_size stmt_size ts)` >>
  simp[stmt_size_def]
End

(* Place typing carries the expression's annotation, including module names. *)
Theorem type_place_expr_vtype_annotation:
  !e env vt. type_place_expr env e = SOME vt ==>
    vtype_annotation_ok vt (expr_type e)
Proof
  Cases_on `e` >> simp[expr_type_def] >> rpt strip_tac >>
  qpat_x_assum `type_place_expr _ _ = SOME _` mp_tac >>
  simp[Once well_typed_expr_def, vtype_annotation_ok_def, AllCaseEqs()]
  >- (Cases_on `p` >>
      simp[Once well_typed_expr_def, vtype_annotation_ok_def, AllCaseEqs()]) >>
  metis_tac[]
QED

Theorem type_place_expr_annotation:
  !e env ty. type_place_expr env e = SOME (Type ty) ==>
    expr_type e = ty
Proof
  rpt strip_tac >> drule type_place_expr_vtype_annotation >>
  simp[vtype_annotation_ok_def]
QED

Theorem type_stmt_inf_return_bounded:
  (type_stmt env (BaseT BytesInfT) (Return (SOME e)) = SOME env' ⇒
  ∃n. expr_type e = BaseT (BytesT (Dynamic n))) ∧
  (type_stmt env (BaseT StringInfT) (Return (SOME e)) = SOME env' ⇒
  ∃n. expr_type e = BaseT (StringT n))
Proof
  simp[type_stmt_def, return_type_widens_to_def, AllCaseEqs()] >> metis_tac[]
QED
