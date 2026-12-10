(*
 * Expression Lowering: Vyper expressions → Venom IR instructions
 *
 * Upstream: vyperlang/vyper@6a3248028 (remove fix_memlocs pass, #4896)
 *
 * TOP-LEVEL:
 *   compile_expr                 — compile expression, return vyper_value
 *   lower_value                  — compile + unwrap to operand
 *   compile_builtin_dispatch     — dispatch builtin operations
 *   compile_type_builtin_dispatch — dispatch type-level builtins
 *   compile_call                 — internal/external/send calls
 *
 * Helper (arithmetic):
 *   compile_safe_add/sub/mul/div/mod/pow — arithmetic with overflow checks
 *   compile_mul_overflow_check   — MUL overflow check (extracted from safe_mul)
 *   clamp_and_return             — compile_clamp + return (shared by safe_add/sub/mul/div)
 *   compile_clamp                — range check for sub-256-bit types
 *   wrap_truncate                — wrapping truncation for UnsafeAdd/UnsafeSub/UnsafeMul/UnsafeDiv
 *   compile_binop                — dispatch binop to appropriate helper
 *   compile_compare              — signed/unsigned comparison dispatch
 *
 * Helper (expression forms):
 *   compile_name_vv              — variable load from alloca
 *   compile_literal_vv           — literal to value/buffer
 *   compile_neg                  — unary negation with overflow check
 *   compile_type_convert         — type conversion dispatch
 *   load_bytestring_as_word      — shared preamble for ConvBytestring* variants
 *   compile_subscript            — array/mapping subscript
 *   compile_attribute            — struct/module attribute access
 *   compile_var_array_membership — variable-array In/NotIn (extracted from Bop)
 *
 * Mirrors Python codegen: ~/vyper/vyper/codegen_venom/{expr,arithmetic}.py
 *)

Theory exprLowering
Ancestors
  pred_set list exprCallBounds vyperAST vyperSubscriptOverlap byte keccak
  emitHelper compileEnv context valueEncoding venomInst vyperValueOperation
  builtinAbi builtinBytes builtinCreate
  builtinHashing builtinMath builtinMisc builtinSimple
  builtinStrings builtinSystem vyperPinFold vyperOriginFold
Libs
  monadsyntax

(* NOTE: emit_op, emit_void, emit_inst, emit_jmp_if_not_terminated
   moved to emitHelper theory to break circular dependency with builtin theories.
   Type helpers (is_signed_type, is_decimal_type, decimal_divisor,
   type_bits, type_bounds) in compileEnv. *)

(* A map place retains the declaration's value-type tree, which is not
   representable by an expression type annotation. Locations remain attached
   to compiled values rather than to this purely structural descriptor. *)
Datatype:
  place_ty = MapPT type value_type | ValPT type
End

Definition value_type_place_def:
  value_type_place (Type ty) = ValPT ty ∧
  value_type_place (HashMapT kt vt) = MapPT kt vt
End

Definition place_type_def:
  place_type cenv (TopLevelName ty nsid) =
    (case cenv.ce_hashmap_info nsid of
       SOME (tr, kt, vt) => MapPT kt vt
     | NONE => ValPT ty) ∧
  place_type cenv (Subscript ty base_e idx) =
    (case place_type cenv base_e of
       MapPT kt vt => value_type_place vt
     | ValPT _ => ValPT ty) ∧
  place_type cenv e = ValPT (expr_type e)
End

Theorem place_type_name[simp]:
  place_type cenv (Name ty id) = ValPT ty
Proof
  simp[place_type_def, expr_type_def]
QED

Theorem place_type_module_map:
  cenv.ce_hashmap_info nsid = SOME (tr, kt, vt) ⇒
  place_type cenv (TopLevelName ty nsid) = MapPT kt vt
Proof
  simp[place_type_def]
QED

Theorem place_type_subscript_map:
  place_type cenv base_e = MapPT kt vt ⇒
  place_type cenv (Subscript ty base_e idx) = value_type_place vt
Proof
  simp[place_type_def]
QED

Theorem place_type_subscript_value:
  place_type cenv base_e = ValPT bt ⇒
  place_type cenv (Subscript ty base_e idx) = ValPT ty
Proof
  simp[place_type_def]
QED

Theorem place_type_nested_map:
  cenv.ce_hashmap_info nsid =
    SOME (tr, kt, HashMapT kt' (Type vt)) ⇒
  place_type cenv
    (Subscript vt (Subscript NoneT (TopLevelName NoneT nsid) k1) k2) =
    ValPT vt
Proof
  simp[place_type_def, value_type_place_def]
QED

Theorem place_type_map_array:
  cenv.ce_hashmap_info nsid =
    SOME (tr, kt, Type (ArrayT et bound)) ⇒
  place_type cenv (Subscript NoneT (TopLevelName NoneT nsid) k) =
    ValPT (ArrayT et bound)
Proof
  simp[place_type_def, value_type_place_def]
QED

Theorem place_type_map_struct:
  cenv.ce_hashmap_info nsid =
    SOME (tr, kt, Type (StructT sid)) ⇒
  place_type cenv (Subscript NoneT (TopLevelName NoneT nsid) k) =
    ValPT (StructT sid)
Proof
  simp[place_type_def, value_type_place_def]
QED

(* Only the map table influences structural place resolution. Local-variable
   allocation and local type updates cannot turn a local into a module map. *)
Theorem place_type_env_cong:
  !e cenv cenv'. cenv.ce_hashmap_info = cenv'.ce_hashmap_info ==>
    place_type cenv e = place_type cenv' e
Proof
  (* `Induct` on `expr` fails on the pinned HOL (HOL-Theorem-Prover/HOL#2115),
     so use the datatype's own principle, discharging the mutual
     `base_assignment_target` part as `λ_. T`.  Revert with #2115's fix. *)
  ho_match_mp_tac
    (expr_induction |> Q.SPEC `P` |> Q.SPEC `λ_. T` |> SIMP_RULE (srw_ss()) []) >>
  simp[place_type_def] >> metis_tac[]
QED

Theorem place_type_local_updates[simp]:
  place_type (cenv with <| ce_vars := vars; ce_var_type := tys |>) e =
  place_type cenv e
Proof
  irule place_type_env_cong >> simp[]
QED

Theorem place_type_module_value:
  cenv.ce_hashmap_info nsid = NONE ==>
  place_type cenv (TopLevelName ty nsid) = ValPT ty
Proof
  simp[place_type_def]
QED

(* Concat's temporary is sized by input capacities. Assignment staging uses
   that produced bound through lowered_value_type; the value tag retains the
   expression annotation, as it does for literals and ABI encoding. *)
Definition concat_payload_capacity_def:
  concat_payload_capacity (BaseT (BytesT (Dynamic n))) = n /\
  concat_payload_capacity (BaseT (BytesT (Fixed n))) = n /\
  concat_payload_capacity (BaseT (StringT n)) = n /\
  concat_payload_capacity _ = 32
End

Theorem concat_payload_capacity_bound:
  !ts. EVERY (\t. (?bd. t = BaseT (BytesT bd)) \/ ?m. t = BaseT (StringT m)) ts ==>
       MAP bytelike_type_bound ts = MAP concat_payload_capacity ts
Proof
  Induct >> simp[] >> rpt strip_tac >>
  gvs[vyperTypeSystemTheory.bytelike_type_bound_def, concat_payload_capacity_def] >>
  rename1 `BytesT bd` >> Cases_on `bd` >>
  simp[bound_length_def, concat_payload_capacity_def]
QED

Definition concat_buffer_type_def:
  concat_buffer_type ret_ty n =
    (case ret_ty of
       BaseT (StringT _) => BaseT (StringT n)
     | _ => BaseT (BytesT (Dynamic n)))
End

(* Fixed-byte arguments use full-word stores even at unaligned offsets.
   Reserve their furthest write, as in vyperlang/vyper#5295. *)
Definition concat_data_bound_def:
  concat_data_bound prefix [] = 0 /\
  concat_data_bound prefix (ty :: tys) =
    let cap = concat_payload_capacity ty in
    let rest = concat_data_bound (prefix + cap) tys in
    if is_bytestring_type ty then rest
    else MAX (prefix + 32) rest
End

Definition concat_alloc_size_def:
  concat_alloc_size tys =
    let payload_capacity = SUM (MAP concat_payload_capacity tys) in
    MAX (32 + ((payload_capacity + 31) DIV 32) * 32)
        (32 + concat_data_bound 0 tys)
End

(* Bytelike literals, concatenations and ABI encoding results carry their produced bound,
   independently of the annotated destination bound; an internal call's
   value is its callee's return buffer, at the declared return type.
   ABI encoding reads each argument at this type, the layout of the buffer
   its lowering produced.
   Mirrors Python: vv.typ (_lower_bytelike, _lower_internal_call). *)
Definition lowered_value_type_def:
  lowered_value_type cenv (Literal (BaseT (StringT _)) (StringL s)) =
    BaseT (StringT (LENGTH s)) ∧
  lowered_value_type cenv (Literal (BaseT (BytesT (Dynamic _))) (BytesL bs)) =
    BaseT (BytesT (Dynamic (LENGTH bs))) ∧
  lowered_value_type cenv (Literal (BaseT (BytesT (Dynamic _))) (HexBytesL bs)) =
    BaseT (BytesT (Dynamic (LENGTH bs))) ∧
  lowered_value_type cenv
      (Builtin (BaseT (StringT _)) NamedConst
         [Literal _ (StringL s)]) =
    BaseT (StringT (LENGTH s)) ∧
  lowered_value_type cenv
      (Builtin (BaseT (BytesT (Dynamic _))) NamedConst
         [Literal _ (BytesL bs)]) =
    BaseT (BytesT (Dynamic (LENGTH bs))) ∧
  lowered_value_type cenv
      (Builtin (BaseT (BytesT (Dynamic _))) NamedConst
         [Literal _ (HexBytesL bs)]) =
    BaseT (BytesT (Dynamic (LENGTH bs))) ∧
  lowered_value_type cenv (Builtin ty (Concat _) args) =
    concat_buffer_type ty (SUM (MAP (concat_payload_capacity o expr_type) args)) ∧
  lowered_value_type cenv (TypeBuiltin _ (AbiEncode ensure method_id) _ args) =
    (let enc_ty = if LENGTH args = 1 ∧ ¬ensure then lowered_value_type cenv (HD args)
                  else TupleT (MAP (lowered_value_type cenv) args) in
     BaseT (BytesT (Dynamic
       (abi_size_bound cenv.ce_struct_fields enc_ty +
        if IS_SOME method_id then 4 else 0)))) ∧
  lowered_value_type cenv (Call _ (IntCall func_id) _ _) =
    cenv.ce_func_return_type (nsid_to_string func_id) ∧
  lowered_value_type cenv e = expr_type e
Termination
  WF_REL_TAC `measure (expr_size o SND)` >> rw[]
  >- (Cases_on `args` >> gvs[expr_size_def])
  >> drule expr_list_member_bound >> simp[expr_size_def, ETA_AX]
End

(* ===== Array Location Inference ===== *)
(* Infer array data location from expression AST + compile_env.
   TopLevelName → look up the nsid in ce_module_vars → StorageLoc/TransientLoc/ImmutableLoc.
   Name var → look up the plain name in ce_vars.
   Otherwise → LocMemory (default).
   Mirrors Python: array_vv.location or node.iter._expr_info.location
   Note: CalldataLoc not in var_location. Calldata params are ABI-decoded
   to memory at function entry, so LocMemory is correct for them. *)
Definition infer_array_location_def:
  infer_array_location cenv (Name _ var_name) =
    (case FLOOKUP cenv.ce_vars var_name of
       SOME (StorageLoc _) => LocStorage
     | SOME (TransientLoc _) => LocTransient
     | SOME (ImmutableLoc _) => LocCode
     | _ => LocMemory) ∧
  infer_array_location cenv (TopLevelName _ nsid) =
    (case FLOOKUP cenv.ce_module_vars nsid of
       SOME (StorageLoc _) => LocStorage
     | SOME (TransientLoc _) => LocTransient
     | SOME (ImmutableLoc _) => LocCode
     | _ => LocMemory) ∧
  infer_array_location cenv _ = LocMemory
End

(* Compute memory_bytes_required for an AST type.
   Mirrors Python: VyperType.memory_bytes_required (base.py, subscriptable.py).
   BytesT/StringT: 32 (length word) + ceil32(max_length) (data area).
   Mirrors Python: bytestrings.py size_in_bytes = 32 + ceil32(self.length). *)
(* NOTE: type_memory_bytes, elem_size_in_location, is_bytestring_type
   moved to compileEnvScript.sml (context needs them for typed copy). *)

(* ===== Overflow Check: Clamp ===== *)

(* Assert value is within type bounds.
   Mirrors Python: arithmetic.py clamp_basetype *)
Definition compile_clamp_def:
  compile_clamp val_op ty =
    let (lo, hi) = type_bounds ty in
    if is_signed_type ty then
      (* signed: iszero(slt(val, lo)) AND iszero(sgt(val, hi)) *)
      do slt_lo <- emit_op SLT [val_op; Lit lo];
         ge_lo <- emit_op ISZERO [slt_lo];
         sgt_hi <- emit_op SGT [val_op; Lit hi];
         le_hi <- emit_op ISZERO [sgt_hi];
         ok <- emit_op AND [ge_lo; le_hi];
         emit_void ASSERT [ok]
      od
    else
      (* unsigned: iszero(gt(val, hi)) *)
      do gt_hi <- emit_op GT [val_op; Lit hi];
         ok <- emit_op ISZERO [gt_hi];
         emit_void ASSERT [ok]
      od
End

(* ===== Safe Arithmetic ===== *)
(* Mirrors Python: arithmetic.py safe_add/sub/mul/div/mod *)

(* Clamp result and return: used by safe_mul, safe_add, safe_sub, etc.
   For sub-256-bit or decimal types, apply compile_clamp before returning. *)
Definition clamp_and_return_def:
  clamp_and_return res ty =
    do compile_clamp res ty;
       return res
    od
End

(* Range check of an extract32 result, returning the value.  Mirrors Python's
   arithmetic.py clamp_basetype for extract32's output types (bytesM, address,
   intN, uintN); other types are returned unchecked.  The address bound is
   spelled out because type_bounds gives addresses the 256-bit range. *)
Definition compile_clamp_basetype_def:
  compile_clamp_basetype val_op (BaseT (BytesT (Fixed m))) =
    (if m < 32 then
       do shifted <- emit_op SHL [Lit (n2w (m * 8)); val_op];
          ok <- emit_op ISZERO [shifted];
          emit_void ASSERT [ok];
          return val_op
       od
     else return val_op) ∧
  compile_clamp_basetype val_op (BaseT AddressT) =
    do gt_hi <- emit_op GT [val_op; Lit (n2w (2 ** 160 - 1))];
       ok <- emit_op ISZERO [gt_hi];
       emit_void ASSERT [ok];
       return val_op
    od ∧
  compile_clamp_basetype val_op (BaseT (UintT n)) =
    (if n < 256 then clamp_and_return val_op (BaseT (UintT n))
     else return val_op) ∧
  compile_clamp_basetype val_op (BaseT (IntT n)) =
    (if n < 256 then clamp_and_return val_op (BaseT (IntT n))
     else return val_op) ∧
  compile_clamp_basetype val_op _ = return val_op
End

(* Safe add: ADD + overflow check *)
Definition compile_safe_add_def:
  compile_safe_add x y ty =
    let bits = type_bits ty in
    do res <- emit_op ADD [x; y];
       if bits < 256 then clamp_and_return res ty
       else if is_signed_type ty then
         (* 256-bit signed: (y < 0) == (res < x) *)
         do y_neg <- emit_op SLT [y; Lit 0w];
            res_lt_x <- emit_op SLT [res; x];
            ok <- emit_op EQ [y_neg; res_lt_x];
            emit_void ASSERT [ok];
            return res
         od
       else
         (* 256-bit unsigned: res >= x, i.e. iszero(lt(res, x)) *)
         do lt_res <- emit_op LT [res; x];
            ok <- emit_op ISZERO [lt_res];
            emit_void ASSERT [ok];
            return res
         od
    od
End

(* Safe sub: SUB + overflow check *)
Definition compile_safe_sub_def:
  compile_safe_sub x y ty =
    let bits = type_bits ty in
    do res <- emit_op SUB [x; y];
       if bits < 256 then clamp_and_return res ty
       else if is_signed_type ty then
         (* 256-bit signed: (y < 0) == (res > x) *)
         do y_neg <- emit_op SLT [y; Lit 0w];
            res_gt_x <- emit_op SGT [res; x];
            ok <- emit_op EQ [y_neg; res_gt_x];
            emit_void ASSERT [ok];
            return res
         od
       else
         (* 256-bit unsigned: res <= x, i.e. iszero(gt(res, x)) *)
         do gt_res <- emit_op GT [res; x];
            ok <- emit_op ISZERO [gt_res];
            emit_void ASSERT [ok];
            return res
         od
    od
End

(* Safe mul: MUL + overflow check.
   For DecimalT: divide result by divisor after multiplication.
   For int256: also check not (x == MIN_INT ∧ y == -1).
   Mirrors Python: arithmetic.py safe_mul *)
(* Mul overflow check: (res / y == x) OR (y == 0).
   For int256: additionally check not (x == MIN_INT ∧ y == -1).
   Only needed for bits > 128 (smaller types can't overflow 256-bit MUL).
   Mirrors Python: arithmetic.py safe_mul overflow check *)
Definition compile_mul_overflow_check_def:
  compile_mul_overflow_check x y res is_signed bits =
    let div_op = if is_signed then SDIV else Div in
    do div_res <- emit_op div_op [res; y];
       div_ok <- emit_op EQ [div_res; x];
       y_zero <- emit_op ISZERO [y];
       ok <- emit_op OR [div_ok; y_zero];
       final_ok <- (if is_signed ∧ bits = 256 then
         do x_min <- emit_op EQ [x; Lit (n2w (2 ** 255))];
            ny <- emit_op NOT [y];
            y_neg1 <- emit_op ISZERO [ny];
            special <- emit_op AND [x_min; y_neg1];
            not_special <- emit_op ISZERO [special];
            emit_op AND [ok; not_special]
         od
       else return ok);
       emit_void ASSERT [final_ok]
    od
End

Definition compile_safe_mul_def:
  compile_safe_mul x y ty =
    let bits = type_bits ty in
    let is_signed = is_signed_type ty in
    do res <- emit_op MUL [x; y];
       (if bits > 128 then
          compile_mul_overflow_check x y res is_signed bits
        else return ());
       res1 <- (if is_decimal_type ty then
                  emit_op (if is_signed then SDIV else Div)
                    [res; Lit (n2w (decimal_divisor ty))]
                else return res);
       if bits < 256 ∨ is_decimal_type ty then clamp_and_return res1 ty
       else return res1
    od
End

(* Safe div: check divisor ≠ 0, then DIV or SDIV *)
(* Integer floor division (//) with overflow check.
   For signed int256: check not (x == -2^255 ∧ y == -1).
   For smaller signed: clamp result to type bounds.
   Mirrors Python: arithmetic.py safe_floordiv *)
Definition compile_safe_div_def:
  compile_safe_div x y ty =
    do y_zero <- emit_op ISZERO [y];
       y_nonzero <- emit_op ISZERO [y_zero];
       emit_void ASSERT [y_nonzero];
       if is_signed_type ty then
         do res <- emit_op SDIV [x; y];
            if type_bits ty = 256 then
              (* int256: check not (x == MIN_INT ∧ y == -1) *)
              do x_min <- emit_op EQ [x; Lit (n2w (2 ** 255))];
                 ny <- emit_op NOT [y];
                 y_neg1 <- emit_op ISZERO [ny];
                 bad <- emit_op AND [x_min; y_neg1];
                 ok <- emit_op ISZERO [bad];
                 emit_void ASSERT [ok];
                 return res
              od
            else if type_bits ty < 256 then clamp_and_return res ty
            else return res
         od
       else
         emit_op Div [x; y]
    od
End

(* safe_div for decimal: scale numerator by divisor, then sdiv, then clamp.
   Mirrors Python: arithmetic.py safe_div (DecimalT branch) *)
Definition compile_safe_decimal_div_def:
  compile_safe_decimal_div x y divisor ty =
    do (* Scale: x * divisor *)
       x_scaled <- emit_op MUL [x; Lit (n2w divisor)];
       (* Check divisor != 0 *)
       y_zero <- emit_op ISZERO [y];
       y_nonzero <- emit_op ISZERO [y_zero];
       emit_void ASSERT [y_nonzero];
       res <- emit_op SDIV [x_scaled; y];
       clamp_and_return res ty
    od
End

(* Safe mod: check divisor ≠ 0, then MOD or SMOD *)
Definition compile_safe_mod_def:
  compile_safe_mod x y ty =
    do y_zero <- emit_op ISZERO [y];
       y_nonzero <- emit_op ISZERO [y_zero];
       emit_void ASSERT [y_nonzero];
       if is_signed_type ty then emit_op SMOD [x; y]
       else emit_op Mod [x; y]
    od
End

(* Exact integer bound calculations for Python's safe_pow.  The binary search
   returns the greatest base whose power is strictly below the type limit;
   the bounded linear search returns the greatest exponent for a fixed base.
   Both searches are bounded by the integer width (at most 256 in the declared
   subset), avoiding floating-point approximations in the logical model. *)
Definition largest_pow_base_search_def:
  largest_pow_base_search 0 exponent limit lo hi = lo ∧
  largest_pow_base_search (SUC fuel) exponent limit lo hi =
    if hi ≤ lo + 1 then lo
    else
      let mid = (lo + hi) DIV 2 in
      if mid ** exponent < limit
      then largest_pow_base_search fuel exponent limit mid hi
      else largest_pow_base_search fuel exponent limit lo mid
End

Definition largest_pow_base_def:
  largest_pow_base exponent bits is_signed =
    let value_bits = bits - if is_signed then 1 else 0 in
    let limit = 2 ** value_bits in
    largest_pow_base_search (bits + 1) exponent limit 0 limit
End

Definition largest_pow_exponent_search_def:
  largest_pow_exponent_search 0 base limit exponent = exponent ∧
  largest_pow_exponent_search (SUC fuel) base limit exponent =
    if base ** (exponent + 1) < limit
    then largest_pow_exponent_search fuel base limit (exponent + 1)
    else exponent
End

Definition largest_pow_exponent_def:
  largest_pow_exponent base bits is_signed =
    let value_bits = bits - if is_signed then 1 else 0 in
    largest_pow_exponent_search (bits + 1) base (2 ** value_bits) 1
End

Definition expr_int_literal_def:
  expr_int_literal (Literal _ (IntL n)) = SOME n ∧
  expr_int_literal _ = NONE
End

(* Exponentiation with the same literal-derived precondition checks as pinned
   Python arithmetic.safe_pow.  The final NONE/NONE branch is total fallback
   semantics for malformed input; the pinned frontend rejects that case. *)
Definition compile_safe_pow_def:
  compile_safe_pow x y ty (base_literal : int option)
      (exp_literal : int option) =
    let bits = type_bits ty in
    let is_signed = is_signed_type ty in
    let value_bits = bits - if is_signed then 1 else 0 in
    let limit = 2 ** value_bits in
    case base_literal of
      SOME base_int =>
        if base_int = -1 ∨ base_int = 0 ∨ base_int = 1 then
          do ok <-
               (if is_signed then
                  do negative <- emit_op SLT [y; Lit 0w];
                     emit_op ISZERO [negative]
                  od
                else return (Lit 1w));
             emit_void ASSERT [ok];
             emit_op Exp [x; y]
          od
        else
          let magnitude = Num (ABS base_int) in
          let upper0 = largest_pow_exponent magnitude bits is_signed in
          let upper =
            if base_int < 0 ∧ ODD (upper0 + 1) ∧
               magnitude ** (upper0 + 1) = limit
            then upper0 + 1 else upper0 in
          do too_high <- emit_op GT [y; Lit (n2w upper)];
             ok <- emit_op ISZERO [too_high];
             emit_void ASSERT [ok];
             emit_op Exp [x; y]
          od
    | NONE =>
        case exp_literal of
          SOME exponent_int =>
            let exponent = Num exponent_int in
            if exponent = 0 ∨ exponent = 1 then
              do emit_void ASSERT [Lit 1w];
                 emit_op Exp [x; y]
              od
            else
              let upper = largest_pow_base exponent bits is_signed in
              if is_signed then
                let lower =
                  if (upper + 1) ** exponent = limit
                  then -&(upper + 1) else -&upper in
                do below <- emit_op SLT [x; Lit (i2w lower)];
                   ge_lower <- emit_op ISZERO [below];
                   above <- emit_op SGT [x; Lit (n2w upper)];
                   le_upper <- emit_op ISZERO [above];
                   ok <- emit_op AND [ge_lower; le_upper];
                   emit_void ASSERT [ok];
                   emit_op Exp [x; y]
                od
              else
                do above <- emit_op GT [x; Lit (n2w upper)];
                   ok <- emit_op ISZERO [above];
                   emit_void ASSERT [ok];
                   emit_op Exp [x; y]
                od
        | NONE =>
            do res <- emit_op Exp [x; y];
               compile_clamp res ty;
               return res
            od
End

(* ===== Comparison ===== *)

(* NOTE: struct_field_offset, struct_field_offset_slots, is_uint256
   moved to compileEnv *)

(* Compile comparison, choosing signed/unsigned based on type.
   Mirrors Python: expr.py lower_Compare *)

Definition compile_compare_def:
  compile_compare op x y ty =
    let use_signed = ¬(is_uint256 ty) in
    case op of
      Lt => if use_signed then emit_op SLT [x; y] else emit_op LT [x; y]
    | Gt => if use_signed then emit_op SGT [x; y] else emit_op GT [x; y]
    | Eq => emit_op EQ [x; y]
    | NotEq =>
        do eq_res <- emit_op EQ [x; y];
           emit_op ISZERO [eq_res]
        od
    | LtE =>
        (* le = iszero(gt) *)
        do gt_res <- (if use_signed then emit_op SGT [x; y]
                      else emit_op GT [x; y]);
           emit_op ISZERO [gt_res]
        od
    | GtE =>
        (* ge = iszero(lt) *)
        do lt_res <- (if use_signed then emit_op SLT [x; y]
                      else emit_op LT [x; y]);
           emit_op ISZERO [lt_res]
        od
    | _ => do emit_inst INVALID [] [];
              return (Lit 0w)
           od
End

(* ===== Binop Dispatch ===== *)

(* Wrapping truncation for sub-256-bit types.
   Signed → SIGNEXTEND to sign-extend from byte boundary.
   Unsigned → AND with bit mask.
   Used by UnsafeAdd/UnsafeSub/UnsafeMul/UnsafeDiv (wrapping arithmetic).
   Mirrors Python: builtins/math.py _lower_unsafe_binop truncation *)
Definition wrap_truncate_def:
  wrap_truncate res ty =
    if type_bits ty < 256 then
      if is_signed_type ty then
        emit_op SIGNEXTEND [Lit (n2w (type_bits ty DIV 8 - 1)); res]
      else emit_op AND [res; Lit (n2w (2 ** type_bits ty - 1))]
    else return res
End

(* Dispatch binary operation to appropriate compilation.
   Mirrors Python: arithmetic.py apply_binop *)
Definition compile_binop_def:
  compile_binop op x y ty base_literal exp_literal =
    case op of
    (* Checked arithmetic *)
      Add => compile_safe_add x y ty
    | Sub => compile_safe_sub x y ty
    | Mul => compile_safe_mul x y ty
    | Div => if is_decimal_type ty
             then compile_safe_decimal_div x y (decimal_divisor ty) ty
             else compile_safe_div x y ty
    | Mod => compile_safe_mod x y ty
    (* Wrapping arithmetic (no overflow checks).
       For bits < 256: signed → SIGNEXTEND, unsigned → AND mask.
       UnsafeDiv is unchecked (no zero-divisor ASSERT), dispatches SDIV for signed.
       Mirrors Python: builtins/math.py _lower_unsafe_binop *)
    | UnsafeAdd => do res <- emit_op ADD [x; y]; wrap_truncate res ty od
    | UnsafeSub => do res <- emit_op SUB [x; y]; wrap_truncate res ty od
    | UnsafeMul => do res <- emit_op MUL [x; y]; wrap_truncate res ty od
    | UnsafeDiv =>
        let opc = if is_signed_type ty then SDIV else Div in
        do res <- emit_op opc [x; y]; wrap_truncate res ty od
    (* Bitwise *)
    | And => emit_op AND [x; y]
    | Or => emit_op OR [x; y]
    | XOr => emit_op XOR [x; y]
    (* Shifts: SHL/SHR take (shift_amount, value) in EVM *)
    | ShL => emit_op SHL [y; x]
    | ShR =>
        if is_signed_type ty then emit_op SAR [y; x]
        else emit_op SHR [y; x]
    (* Comparisons *)
    | Eq => compile_compare Eq x y ty
    | NotEq => compile_compare NotEq x y ty
    | Lt => compile_compare Lt x y ty
    | LtE => compile_compare LtE x y ty
    | Gt => compile_compare Gt x y ty
    | GtE => compile_compare GtE x y ty
    (* Exp: Python's literal-derived safe_pow bounds. *)
    | Exp => compile_safe_pow x y ty base_literal exp_literal
    (* Min/Max: branchless select with signed/unsigned dispatch.
       Python: simple.py _lower_minmax uses LT/SLT for min, GT/SGT for max.
       Uses unsigned (LT/GT) only for uint256, signed (SLT/SGT) for all others.
       select(cond, a, b) = xor(b, mul(cond, xor(a, b))) *)
    | Min =>
        do cmp <- (if is_uint256 ty then emit_op LT [x; y]
                   else emit_op SLT [x; y]);
           compile_select cmp x y
        od
    | Max =>
        do cmp <- (if is_uint256 ty then emit_op GT [x; y]
                   else emit_op SGT [x; y]);
           compile_select cmp x y
        od
    (* Membership: In/NotIn for flags (bitwise AND test).
       Array membership requires loop — handled separately via
       compile_array_membership_loop. *)
    | In =>
        (* Flag membership: iszero(iszero(x AND y)) *)
        do inter <- emit_op AND [x; y];
           z <- emit_op ISZERO [inter];
           emit_op ISZERO [z]
        od
    | NotIn =>
        (* Flag non-membership: iszero(x AND y) *)
        do inter <- emit_op AND [x; y];
           emit_op ISZERO [inter]
        od
    (* Remaining ops: emit INVALID (unreachable if type-correct) *)
    | _ => do emit_inst INVALID [] [];
              return (Lit 0w)
           od
End

(* ===== Bytestring Hash ===== *)
(* Mirrors Python's _get_bytestring_hash for folded string and bytes literals. *)
Definition bytestring_literal_hash_def:
  bytestring_literal_hash (Literal _ (StringL s)) =
    SOME (word_of_bytes_be (Keccak_256_w64 (MAP (n2w o ORD) s)) : bytes32) /\
  bytestring_literal_hash (Literal _ (BytesL bs)) =
    SOME (word_of_bytes_be (Keccak_256_w64 bs) : bytes32) /\
  bytestring_literal_hash (Literal _ (HexBytesL bs)) =
    SOME (word_of_bytes_be (Keccak_256_w64 bs) : bytes32) /\
  bytestring_literal_hash (Builtin _ NamedConst [e]) =
    bytestring_literal_hash e /\
  bytestring_literal_hash _ = NONE
End

Definition compile_bytestring_hash_def:
(* Hash a bytestring for comparison or log topics.
   For memory: data at ptr+32, length at MLOAD(ptr).
   For storage/transient: must copy to memory first (SHA3 reads memory).
   Currently only handles memory path; storage bytestrings need
   compile_ensure_in_memory first. Callers of compile_bytestring_hash
   should ensure the bytestring is in memory before calling.
   Mirrors Python: ctx.ensure_bytestring_in_memory → sha3 *)
  compile_bytestring_hash ptr_op =
    do data_ptr <- emit_op ADD [ptr_op; Lit 32w];
       length <- emit_op MLOAD [ptr_op];
       emit_op SHA3 [data_ptr; length]
    od
End

(* ===== List Literal Membership (unrolled) ===== *)
(* x in [a, b, c] = (x==a) or (x==b) or (x==c)
   x not in [a, b, c] = (x!=a) and (x!=b) and (x!=c)
   Mirrors Python: expr.py _lower_list_literal_membership *)
(* Emit every equality before combining results, matching Vyper's order. *)
Definition emit_membership_eqs_def:
  emit_membership_eqs needle [] = return [] /\
  emit_membership_eqs needle (elem::rest) =
    do c <- emit_op EQ [needle; elem];
       cs <- emit_membership_eqs needle rest;
       return (c::cs)
    od
End

Definition fold_membership_or_def:
  fold_membership_or acc [] = return acc /\
  fold_membership_or acc (c::cs) =
    do r <- emit_op OR [acc; c]; fold_membership_or r cs od
End

Definition fold_membership_and_def:
  fold_membership_and acc [] = return acc /\
  fold_membership_and acc (c::cs) =
    do z <- emit_op ISZERO [c];
       r <- emit_op AND [acc; z];
       fold_membership_and r cs
    od
End

Definition compile_list_membership_in_def:
  compile_list_membership_in needle elems =
    do cs <- emit_membership_eqs needle elems;
       case cs of [] => return (Lit 0w)
                | c::rest => fold_membership_or c rest
    od
End

Definition compile_list_membership_notin_def:
  compile_list_membership_notin needle elems =
    do cs <- emit_membership_eqs needle elems;
       case cs of [] => return (Lit 1w)
       | c::rest => do z <- emit_op ISZERO [c]; fold_membership_and z rest od
    od
End

(* ===== Array Membership ===== *)

(* x in array: loop with early break.
   result = 0; for i in 0..len: if arr[i]==x: result=1, break.
   For "not in": return iszero(result).
   Mirrors Python: expr.py _lower_array_membership *)
Definition compile_array_membership_loop_def:
  compile_array_membership_loop needle arr_op len_op
      elem_size offset_base loader bound_opt is_in =
    do (* Pre-allocate result variable *)
       result_var <- fresh_var;
       (* Create blocks *)
       entry_lbl <- fresh_label "in_entry";
       cond_lbl <- fresh_label "in_cond";
       body_lbl <- fresh_label "in_body";
       found_lbl <- fresh_label "in_found";
       incr_lbl <- fresh_label "in_incr";
       exit_lbl <- fresh_label "in_exit";
       (* Jump to entry *)
       emit_inst JMP [Label entry_lbl] [];
       (* Entry: idx = 0, result = 0 *)
       new_block entry_lbl;
       idx_var <- fresh_var;
       emit_inst ASSIGN [Lit 0w] [idx_var];
       emit_inst ASSIGN [Lit 0w] [result_var];
       (* DynArray bounds check belongs in the initialized entry block. *)
       (case bound_opt of
          SOME cap =>
            do inv <- emit_op GT [len_op; Lit (n2w cap)];
               valid <- emit_op ISZERO [inv];
               emit_inst ASSERT [valid] []
            od
        | NONE => return ());
       emit_inst JMP [Label cond_lbl] [];
       (* Cond: check idx == length *)
       new_block cond_lbl;
       done_op <- emit_op EQ [Var idx_var; len_op];
       emit_inst JNZ [done_op; Label exit_lbl; Label body_lbl] [];
       (* Body: load elem, compare.
          Uses elem_size (not word_scale) for element stride.
          Uses offset_base for DynArray length-word skip.
          Uses loader for location-aware loads, including constructor immutables.
          Mirrors Python: expr.py _lower_array_membership body block *)
       new_block body_lbl;
       idx_offset <- emit_op MUL [Var idx_var; Lit (n2w elem_size)];
       total_offset <- (if offset_base > 0 then
                          emit_op ADD [Lit (n2w offset_base); idx_offset]
                        else return idx_offset);
       elem_addr <- emit_op ADD [arr_op; total_offset];
       elem_val <- loader elem_addr;
       match_op <- emit_op EQ [elem_val; needle];
       emit_inst JNZ [match_op; Label found_lbl; Label incr_lbl] [];
       (* Found: result = 1, jump to exit *)
       new_block found_lbl;
       emit_inst ASSIGN [Lit 1w] [result_var];
       emit_inst JMP [Label exit_lbl] [];
       (* Incr: idx++ *)
       new_block incr_lbl;
       new_idx <- emit_op ADD [Var idx_var; Lit 1w];
       emit_inst ASSIGN [new_idx] [idx_var];
       emit_inst JMP [Label cond_lbl] [];
       (* Exit: return result or iszero(result) *)
       new_block exit_lbl;
       if is_in then return (Var result_var)
       else emit_op ISZERO [Var result_var]
    od
End

(* Variable-array membership: compute metadata from venom_value and call loop.
   Extracts element size, load opcode, offset base, length from the array type.
   Mirrors Python: expr.py lower_Compare In/NotIn variable-array path *)
Definition compile_var_array_membership_def:
  compile_var_array_membership cenv needle arr_vv rhs_ty is_in =
    let arr_op = vv_operand arr_vv in
    let loc = (case vv_location arr_vv of
                 SOME l => l | NONE => LocMemory) in
    let ws = word_scale loc in
    let is_dyn = (case rhs_ty of ArrayT _ (Dynamic _) => T | _ => F) in
    let elem_ty = (case rhs_ty of ArrayT t _ => t
                   | _ => BaseT (UintT 256)) in
    let elem_sz = elem_size_in_location cenv loc elem_ty in
    let loader = compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc in
    let offset_base = if is_dyn then ws else 0 in
    do len_op <- (if is_dyn then
                    loader arr_op
                  else
                    (case rhs_ty of
                       ArrayT _ (Fixed n) => return (Lit (n2w n))
                     | _ => return (Lit 0w)));
       compile_array_membership_loop needle arr_op len_op
         elem_sz offset_base loader
         (case rhs_ty of ArrayT _ (Dynamic cap) => SOME cap | _ => NONE) is_in
    od
End

(* ===== Mapping Subscript ===== *)
(* Compute storage slot for mapping[key]: keccak256(slot || key).
   Both slot and key are 32 bytes, concatenated at scratch memory, then hashed.
   Mirrors Python: expr.py _lower_mapping_subscript *)
Definition compile_mapping_subscript_def:
  compile_mapping_subscript base_slot key_op =
    do (* Allocate 64-byte scratch for keccak256 input *)
       buf_op_alloc <- compile_alloc_buffer 64;
       let buf_op = buf_op_alloc.buf_operand in
       do (* Store slot at buf[0:32] *)
          emit_void MSTORE [buf_op; base_slot];
          (* Store key at buf[32:64] *)
          key_ptr <- emit_op ADD [buf_op; Lit 32w];
          emit_void MSTORE [key_ptr; key_op];
          (* Hash *)
          emit_op SHA3 [buf_op; Lit 64w]
       od
    od
End

(* ===== Keccak256 Key for Mapping ===== *)
(* Hash a bytes/string key for mapping access.
   For bytes32: mstore + sha3.
   For bytes/string: sha3 over data portion.
   Mirrors Python: expr.py _lower_keccak256_key *)
Definition compile_keccak256_key_def:
  compile_keccak256_key key_op is_bytes32 =
    if is_bytes32 then
      do buf_op_alloc <- compile_alloc_buffer 32;
         let buf_op = buf_op_alloc.buf_operand in
         do emit_void MSTORE [buf_op; key_op];
            emit_op SHA3 [buf_op; Lit 32w]
         od
      od
    else
      (* key_op is ptr to [length][data] *)
      do data_ptr <- emit_op ADD [key_op; Lit 32w];
         length <- emit_op MLOAD [key_op];
         emit_op SHA3 [data_ptr; length]
      od
End

(* NOTE: compile_short_circuit_and/or removed — dead code.
   BoolOp is desugared to IfExp in jsonToVyperScript.sml (And→IfExp a b 0,
   Or→IfExp a 1 b). The IfExp path in compile_expr handles short-circuit. *)

(* ===== External Call (full) ===== *)
(* Full external call: pack args with method ID, dispatch CALL/STATICCALL,
   propagate revert on failure, ABI decode return.
   Mirrors Python: expr.py _lower_external_call *)

(* Check that contract address has code. Used for external calls when
   function returns nothing and skip_contract_check is False.
   Without this, calling an empty address succeeds silently.
   Mirrors Python: expr.py L1806-1809 extcodesize check *)
Definition compile_extcodesize_check_def:
  compile_extcodesize_check addr_op =
    do codesize_op <- emit_op EXTCODESIZE [addr_op];
       emit_void ASSERT [codesize_op]
    od
End

(* NOTE: compile_external_call deleted — superseded by
   compile_external_call_kwargs which handles all kwargs. *)

(* ===== Return Value Decode ===== *)
(* Decode return value from external call buffer.
   Check returndatasize >= min_return_size, then compute the payload bound
   for ABI decode, measured from the buffer start.
   Mirrors Python: expr.py _lower_external_call decode path *)
Definition compile_return_value_decode_def:
  compile_return_value_decode min_return_size max_return_size =
    do rds <- emit_op RETURNDATASIZE [];
       too_small <- emit_op LT [rds; Lit (n2w min_return_size)];
       ok <- emit_op ISZERO [too_small];
       emit_void ASSERT [ok];
       (* Compute payload bound = min(returndatasize, max_return_size).
          select(cond, rds, max): cond=1 when rds<max → take rds *)
       is_smaller <- emit_op LT [rds; Lit (n2w max_return_size)];
       compile_select is_smaller rds (Lit (n2w max_return_size))
    od
End

(* ===== Default Return Value Path ===== *)
(* Handle default_return_value for external calls:
   if returndatasize == 0, use default; else do normal decode.
   Also checks extcodesize if not skip_contract_check.
   Mirrors Python: expr.py _lower_external_call default_return_value path *)
Definition compile_default_return_path_def:
  compile_default_return_path cenv return_type default_ty
                              buf_op result_op default_op addr_op
                              skip_contract_check min_return_size
                              max_return_size ret_dec_info =
    do rds <- emit_op RETURNDATASIZE [];
       is_zero <- emit_op ISZERO [rds];
       default_lbl <- fresh_label "extcall_default";
       decode_lbl <- fresh_label "extcall_decode";
       exit_lbl <- fresh_label "extcall_exit";
       emit_inst JNZ [is_zero; Label default_lbl;
                       Label decode_lbl] [];
       (* Default block: store default value to result.
          Mirrors Python: ctx.store_vyper_value(default_vv, result_op,
          return_t), a typed store from the default's own type. *)
       new_block default_lbl;
       compile_store_memory cenv default_op result_op return_type default_ty;
       (* Extcodesize check in default path if not skipped *)
       (if skip_contract_check then return ()
        else compile_extcodesize_check addr_op);
       emit_inst JMP [Label exit_lbl] [];
       (* Decode block: full ABI decode from buf to result.
          Mirrors Python: abi_decode_to_buf(ctx, result_val.operand, src, hi=hi) *)
       new_block decode_lbl;
       hi_op <- compile_return_value_decode min_return_size
                                         max_return_size;
       compile_abi_decode_to_buf result_op (Lit 0w) MLOAD buf_op
         hi_op ret_dec_info;
       emit_inst JMP [Label exit_lbl] [];
       (* Exit block *)
       new_block exit_lbl;
       return result_op
    od
End

(* ===== Full External Call with Kwargs ===== *)
(* External call with full kwargs support: value, gas, skip_contract_check,
   default_return_value.
   call_value: operand for msg.value (Lit 0w if not payable)
   gas_op: operand for gas limit (GAS opcode result if not specified)
   skip_check: T to skip extcodesize check
   has_default: T if default_return_value provided
   default_op: operand for default return value (only used if has_default)
   Mirrors Python: expr.py _lower_external_call + _parse_external_call_kwargs *)
(* Direct external-call packing unwraps each saved VyperValue while encoding
   its ABI row. Callers of compile_extcall_store_values use unwrap_value when
   storing arguments in a temporary tuple. *)
Definition unwrap_value_def:
  unwrap_value cenv (StackValue ty op) = return op ∧
  unwrap_value cenv (LocatedValue ty p) =
    if is_word_type ty then
      compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca p.ptr_location p.ptr_operand
    else
      (case p.ptr_location of
         LocMemory => return p.ptr_operand
       | _ =>
           let mem_bytes = type_memory_bytes cenv ty in
           let word_count = (mem_bytes + 31) DIV 32 in
           compile_ensure_in_memory p.ptr_operand p.ptr_location
             mem_bytes word_count cenv.ce_is_ctor cenv.ce_imm_alloca)
End

Definition compile_multi_vvs_def:
  compile_multi_vvs cfn cenv [] = comp_return ([] : vyper_value list) ∧
  compile_multi_vvs cfn cenv (e::es) =
    do vv <- cfn cenv (expr_type e) e;
       rest <- compile_multi_vvs cfn cenv es;
       comp_return (vv::rest)
    od
End

Definition compile_extcall_store_values_def:
  compile_extcall_store_values cenv [] buf_op offset = comp_return () ∧
  compile_extcall_store_values cenv ((vv,ty)::rest) buf_op offset =
    let is_prim = is_word_type ty in
    let mem_size = type_memory_bytes cenv ty in
    do (* Python materializes the destination pointer before unwrapping the
          argument VyperValue; this ordering is visible to MemLiveness. *)
       dst <- emit_op ADD [buf_op; Lit (n2w offset)];
       v <- unwrap_value cenv vv;
       (if is_prim then emit_void MSTORE [dst; v]
        else if is_bytestring_type ty then compile_store_bytestring v dst
        else emit_void MCOPY [dst; v; Lit (n2w mem_size)]);
       compile_extcall_store_values cenv rest buf_op (offset + mem_size)
    od
End

(* ===== DynArray Append (location-aware) ===== *)
(* Full dynarray append with overlap detection and location-aware store.
   loc: the array's location; constructor immutables (LocCode) go through
     the immutables buffer, as every other LocCode access does
   word_scale: 1 for storage/transient, 32 for memory/immutables
   elem_size: size of element in location units
   capacity: compile-time max length
   is_prim: T for primitive single-word types
   Mirrors Python: expr.py _lower_dynarray_append, whose length and
   primitive-element accesses go through ctx.load_word/ctx.store_word and
   whose non-primitive immutable elements go through ctx.store_immutable *)
Definition compile_dynarray_append_def:
  compile_dynarray_append cenv base_op val_op word_scale elem_size
                               dst_elem_ty src_elem_ty
                               capacity is_prim loc =
    let overhead = word_scale in
    do (* Load current length *)
       len_op <- compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc base_op;
       (* Bounds check: length < capacity *)
       valid <- emit_op LT [len_op; Lit (n2w capacity)];
       emit_void ASSERT [valid];
       (* elem_ptr = base + overhead + len * elem_size *)
       data_ptr <- emit_op ADD [base_op; Lit (n2w overhead)];
       offset <- emit_op MUL [len_op; Lit (n2w elem_size)];
       elem_ptr <- emit_op ADD [data_ptr; offset];
       (* Store element. *)
       (if is_prim then
          compile_ptr_store cenv.ce_is_ctor cenv.ce_imm_alloca loc elem_ptr val_op
        else if loc = LocMemory then
          do compile_store_memory cenv val_op elem_ptr
                                  dst_elem_ty src_elem_ty;
             return ()
          od
        else if loc = LocCode then
          compile_imm_store_words cenv.ce_imm_alloca val_op elem_ptr
                                  (elem_size DIV word_scale) 0
        else
          compile_store_slots cenv val_op elem_ptr dst_elem_ty
            (loc = LocTransient));
       (* Increment and store new length *)
       new_len <- emit_op ADD [len_op; Lit 1w];
       compile_ptr_store cenv.ce_is_ctor cenv.ce_imm_alloca loc base_op new_len
    od
End

(* ===== DynArray Pop (location-aware) ===== *)
(* Full dynarray pop with location-aware load.
   Returns element pointer for complex types, loaded value for primitives.
   SEMANTIC DIFFERENCE: The Vyper interpreter zeros the popped element slot
   (write_storage_slot ... default_value). This lowering does NOT zero it,
   matching the Python compiler behavior. The popped slot contains stale data,
   but is inaccessible (past the length). Gas accounting differs: interpreter
   gets SSTORE refund for clearing, lowering does not.
   The length is loaded and stored by the array's location loc, through
   compile_ptr_load/compile_ptr_store, so a constructor immutable goes through
   the immutables buffer.
   Mirrors Python: expr.py _lower_dynarray_pop, with its location-aware length
   load and store done as ctx.load_word/store_word do them (at VYPER_PIN its
   builder.load/builder.store have no IMMUTABLES case and panic). *)
Definition compile_dynarray_pop_def:
  compile_dynarray_pop base_op word_scale elem_size is_ctor imm loc =
    let overhead = word_scale in
    do (* Load current length *)
       len_op <- compile_ptr_load is_ctor imm loc base_op;
       (* Assert length > 0 *)
       nz <- emit_op ISZERO [len_op];
       valid <- emit_op ISZERO [nz];
       emit_void ASSERT [valid];
       (* new_len = len - 1 *)
       new_len <- emit_op SUB [len_op; Lit 1w];
       (* Store new length *)
       compile_ptr_store is_ctor imm loc base_op new_len;
       (* elem_ptr = base + overhead + new_len * elem_size *)
       data_ptr <- emit_op ADD [base_op; Lit (n2w overhead)];
       offset <- emit_op MUL [new_len; Lit (n2w elem_size)];
       emit_op ADD [data_ptr; offset]
    od
End

(* ===== Internal Call with Return Buffer ===== *)
(* Stage internal call arguments based on pass_via_stack classification.
   For stack-passed args: use value directly (load from memory if struct/tuple).
   For memory-passed args: allocate buffer, copy value, pass pointer.
   Mirrors Python: expr.py _lower_internal_call arg staging loop *)
(* ABI return size for external call return type.
   NoneT (void) → 0, BaseT → 32, complex → type_memory_bytes *)

(* Convert a Vyper type to ABI encoding info.
   Mirrors Python: construction of abi_type from VyperType, then dispatch.
   Python uses its MCOPY fast path whenever ABI encoding matches Vyper's
   all-static memory layout; AbiCopy records that case. *)
Definition type_to_abi_enc_info_def:
  type_to_abi_enc_info sfields cenv (BaseT (BytesT (Dynamic n))) = AbiBytestring n ∧
  type_to_abi_enc_info sfields cenv (BaseT (StringT n)) = AbiBytestring n ∧
  type_to_abi_enc_info sfields cenv (ArrayT elem (Dynamic n)) =
    AbiDynArray (type_to_abi_enc_info sfields cenv elem)
      (abi_embedded_static_size cenv.ce_struct_fields elem) (type_memory_bytes cenv elem)
      (is_abi_dynamic cenv.ce_struct_fields elem) ∧
  type_to_abi_enc_info sfields cenv (ArrayT elem (Fixed n)) =
    (if ¬is_abi_dynamic cenv.ce_struct_fields (ArrayT elem (Fixed n)) then
       AbiCopy (type_memory_bytes cenv (ArrayT elem (Fixed n)))
     else
       AbiComplex (GENLIST (K (type_to_abi_enc_info sfields cenv elem,
                                abi_embedded_static_size cenv.ce_struct_fields elem,
                                type_memory_bytes cenv elem,
                                is_abi_dynamic cenv.ce_struct_fields elem)) n)) ∧
  type_to_abi_enc_info sfields cenv (TupleT tys) =
    (if ¬is_abi_dynamic cenv.ce_struct_fields (TupleT tys) then
       AbiCopy (type_memory_bytes cenv (TupleT tys))
     else
       AbiComplex (MAP (λt. (type_to_abi_enc_info sfields cenv t,
                            abi_embedded_static_size cenv.ce_struct_fields t,
                            type_memory_bytes cenv t,
                            is_abi_dynamic cenv.ce_struct_fields t)) tys)) ∧
  type_to_abi_enc_info sfields cenv (StructT nsid) =
    (if ¬is_abi_dynamic cenv.ce_struct_fields (StructT nsid) then
       AbiCopy (type_memory_bytes cenv (StructT nsid))
     else
       let name = nsid_to_string nsid in
       case FLOOKUP sfields name of
         NONE => AbiPrimWord
       | SOME fields =>
           AbiComplex (MAP (λ(fn, fty, sz).
                              (type_to_abi_enc_info (sfields \\ name) cenv fty,
                               abi_embedded_static_size cenv.ce_struct_fields fty,
                               type_memory_bytes cenv fty,
                               is_abi_dynamic cenv.ce_struct_fields fty))
                           fields)) ∧
  type_to_abi_enc_info sfields cenv NoneT = AbiComplex [] ∧
  type_to_abi_enc_info sfields cenv ty =
    AbiCopy (type_memory_bytes cenv ty)
Termination
  WF_REL_TAC `inv_image ($< LEX $<) (λ(sfields, cenv, ty).
    (CARD (FDOM sfields), type_size ty))`
  \\ rw[finite_mapTheory.FDOM_DOMSUB, CARD_DELETE]
  >- ( Cases_on`CARD (FDOM sfields)` \\ gvs[] )
  \\ gvs[finite_mapTheory.TO_FLOOKUP]
End

(* Encode saved tuple members directly into the ABI head and tail. *)
Definition compile_abi_encode_value_rows_def:
  compile_abi_encode_value_rows cenv dst cursor static_ofst [] = return () ∧
  compile_abi_encode_value_rows cenv dst cursor static_ofst ((vv,ty)::rows) =
    let sfields = cenv.ce_struct_fields in
    do head_ptr <- emit_op ADD [dst; Lit (n2w static_ofst)];
       (if is_abi_dynamic sfields ty then
          do tail_ofst <- emit_op MLOAD [cursor];
             tail_ptr <- emit_op ADD [dst; tail_ofst];
             src <- unwrap_value cenv vv;
             len <- compile_abi_encode_to_buf tail_ptr src
                      (type_to_abi_enc_info sfields cenv ty);
             emit_void MSTORE [head_ptr; tail_ofst];
             next_ofst <- emit_op ADD [tail_ofst; len];
             emit_void MSTORE [cursor; next_ofst]
          od
        else
          do src <- unwrap_value cenv vv;
             compile_store_memory cenv src head_ptr ty ty
          od);
       compile_abi_encode_value_rows cenv dst cursor
         (static_ofst + abi_embedded_static_size sfields ty) rows
    od
End

Definition compile_abi_encode_values_to_buf_def:
  compile_abi_encode_values_to_buf cenv dst rows =
    let static_size = abi_static_size cenv.ce_struct_fields
                        (TupleT (MAP SND rows)) in
    do cursor_alloc <- compile_alloc_buffer 32;
       let cursor = cursor_alloc.buf_operand in
       do emit_void MSTORE [cursor; Lit (n2w static_size)];
          compile_abi_encode_value_rows cenv dst cursor 0 rows;
          emit_op MLOAD [cursor]
       od
    od
End

Definition compile_external_call_kwargs_def:
  compile_external_call_kwargs (cenv : compile_env) (addr_op : operand)
                               (arg_vals : vyper_value list) (arg_types : type list)
                               args_abi_size method_id_val return_abi_size
                               min_return_size ret_mem_bytes use_staticcall
                               call_value gas_op skip_check has_default default_op
                               return_type default_ty ret_dec_info =
    let buf_size = (if args_abi_size > return_abi_size
                    then args_abi_size else return_abi_size) + 32 in
    let ret_len = Lit (n2w return_abi_size) in
    do buf_op_alloc <- compile_alloc_buffer buf_size;
       let buf_op = buf_op_alloc.buf_operand in
       do emit_void MSTORE [buf_op; Lit (n2w method_id_val)];
          call_len <-
            (if arg_vals = [] then return (Lit 4w)
             else
               do args_dst <- emit_op ADD [buf_op; Lit 32w];
                  args_len <- compile_abi_encode_values_to_buf cenv args_dst
                                (ZIP (arg_vals,arg_types));
                  emit_op ADD [args_len; Lit 4w]
               od);
          call_offset <- emit_op ADD [buf_op; Lit 28w];
          (* Extcodesize check for void calls without skip_contract_check.
             Python keys void calls on the return type being None, not on
             a zero ABI size. *)
          (if return_type = NoneT ∧ ¬skip_check then
             compile_extcodesize_check addr_op
           else return ());
          (* Dispatch CALL or STATICCALL with explicit gas *)
          success <- (if use_staticcall then
            emit_op STATICCALL [gas_op; addr_op; call_offset; call_len;
                                buf_op; ret_len]
          else
            emit_op CALL [gas_op; addr_op; call_value;
                          call_offset; call_len; buf_op; ret_len]);
          (* Revert propagation *)
          fail_lbl <- fresh_label "extcall_fail";
          cont_lbl <- fresh_label "extcall_cont";
          emit_inst JNZ [success; Label cont_lbl; Label fail_lbl] [];
          new_block fail_lbl;
          rds <- emit_op RETURNDATASIZE [];
          (* Python allocates a zero-sized buffer and reuses its pointer for
             both RETURNDATACOPY and REVERT.  Keep the ALLOCA: its shared SSA
             value affects exact stack scheduling even though it resolves to 0. *)
          fail_buf_alloc <- compile_alloc_buffer 0;
          let fail_buf = fail_buf_alloc.buf_operand in
          do emit_void RETURNDATACOPY [fail_buf; Lit 0w; rds];
             emit_inst REVERT [fail_buf; rds] []
          od;
          new_block cont_lbl;
          (* Return value handling *)
          (* Python's new_temporary_value(wrapped_return_t) allocates the
             memory size of the return type, not its ABI size bound. *)
          if return_type = NoneT then
            comp_return (Lit 0w)
          else if has_default then
            do (* Allocate result, use default_return_path *)
               result_op_alloc <- compile_alloc_buffer ret_mem_bytes;
               let result_op = result_op_alloc.buf_operand in
               compile_default_return_path cenv return_type default_ty
                                           buf_op result_op default_op addr_op
                                           skip_check min_return_size return_abi_size
                                           ret_dec_info
            od
          else
            do (* Simple decode path *)
               result_op_alloc <- compile_alloc_buffer ret_mem_bytes;
               let result_op = result_op_alloc.buf_operand in
               do hi_op <- compile_return_value_decode min_return_size
                                                    return_abi_size;
                  compile_abi_decode_to_buf result_op (Lit 0w) MLOAD buf_op
                    hi_op ret_dec_info;
                  return result_op
               od
            od
       od
    od
End

(* ABI clamp info from type — used for decoding validation.
   Mirrors Python: abi clamp logic based on type bounds. *)
Definition type_to_abi_clamp_def:
  type_to_abi_clamp (BaseT BoolT) = BoolClamp ∧
  type_to_abi_clamp (BaseT AddressT) = IntClamp 160 F ∧
  type_to_abi_clamp (BaseT (UintT n)) =
    (if n = 256 then NoClamp else IntClamp n F) ∧
  type_to_abi_clamp (BaseT (IntT n)) =
    (if n = 256 then NoClamp else IntClamp n T) ∧
  type_to_abi_clamp (BaseT DecimalT) = IntClamp 168 T ∧
  type_to_abi_clamp (BaseT (BytesT (Fixed n))) =
    (if n = 32 then NoClamp else BytesMClamp n) ∧
  (* FlagT needs cenv for n_members — handled by type_to_abi_dec_info directly.
     This catch-all is conservative; callers with cenv should use type_to_abi_dec_info. *)
  type_to_abi_clamp (FlagT _) = NoClamp ∧
  type_to_abi_clamp _ = NoClamp
End

(* Convert a Vyper type to ABI decoding info.
   Mirrors Python: construction of decode info for ABI decoding.
   StructT uses per-field recursive decoding. *)
Definition type_to_abi_dec_info_def:
  type_to_abi_dec_info sfields cenv (BaseT (BytesT (Dynamic n))) = DecBytestring n ∧
  type_to_abi_dec_info sfields cenv (BaseT (StringT n)) = DecBytestring n ∧
  type_to_abi_dec_info sfields cenv (ArrayT elem (Dynamic n)) =
    DecDynArray (type_to_abi_dec_info sfields cenv elem)
      (abi_embedded_static_size cenv.ce_struct_fields elem) (type_memory_bytes cenv elem)
      (is_abi_dynamic cenv.ce_struct_fields elem) n ∧
  type_to_abi_dec_info sfields cenv (ArrayT elem (Fixed n)) =
    DecComplex (is_abi_dynamic cenv.ce_struct_fields elem)
      (GENLIST (K (type_to_abi_dec_info sfields cenv elem,
                     abi_embedded_static_size cenv.ce_struct_fields elem,
                     type_memory_bytes cenv elem)) n) ∧
  type_to_abi_dec_info sfields cenv (TupleT tys) =
    DecComplex (EXISTS (is_abi_dynamic cenv.ce_struct_fields) tys)
      (MAP (λt. (type_to_abi_dec_info sfields cenv t,
                 abi_embedded_static_size cenv.ce_struct_fields t,
                 type_memory_bytes cenv t)) tys) ∧
  type_to_abi_dec_info sfields cenv (StructT nsid) =
    (let name = nsid_to_string nsid in
     case FLOOKUP sfields name of
       NONE => DecPrimWord NoClamp
     | SOME fields =>
         DecComplex (EXISTS (is_abi_dynamic cenv.ce_struct_fields)
                            (MAP (FST o SND) fields))
           (MAP (λ(fn, fty, sz).
                   (type_to_abi_dec_info (sfields \\ name) cenv fty,
                    abi_embedded_static_size cenv.ce_struct_fields fty,
                    type_memory_bytes cenv fty))
                fields)) ∧
  type_to_abi_dec_info sfields cenv (FlagT nsid) =
    (let n = cenv.ce_flag_n_members (nsid_to_string nsid) in
     DecPrimWord (if n = 256 then NoClamp else IntClamp n F)) ∧
  type_to_abi_dec_info sfields cenv ty = DecPrimWord (type_to_abi_clamp ty)
Termination
  WF_REL_TAC `inv_image ($< LEX $<) (λ(sfields, cenv, ty).
    (CARD (FDOM sfields), type_size ty))`
  \\ rw[finite_mapTheory.FDOM_DOMSUB, CARD_DELETE]
  >- ( Cases_on`CARD (FDOM sfields)` \\ gvs[] )
  \\ gvs[finite_mapTheory.TO_FLOOKUP]
End

(* Lower and stage internal call arguments, one at a time, based on the
   pass_via_stack classification.
   arg_types: parallel list of argument types (for computing alloca size).
   Each argument is staged right after it is lowered, before the next one is,
   so later arguments can't change what it reads: a stack-passed word
   argument's value is read at once; a memory-passed one is copied into a
   type-sized buffer allocated for it.
   Mirrors Python: expr.py _lower_internal_call argument loop
   (snapshot_value_for_delayed_use; new_temporary_value, store_vyper_value) *)
Definition compile_stage_intcall_args_def:
  compile_stage_intcall_args cfn cenv [] _ _ = return ([] : operand list) ∧
  compile_stage_intcall_args cfn cenv (e :: es) (T :: flags) (_ :: tys) =
    do vv <- cfn cenv (expr_type e) e;
       val_op <- unwrap_value cenv vv;
       rest <- compile_stage_intcall_args cfn cenv es flags tys;
       return (val_op :: rest)
    od ∧
  compile_stage_intcall_args cfn cenv (e :: es) (F :: flags) (ty :: tys) =
    (let mem_size = type_memory_bytes cenv ty in
     let is_bs = (case ty of
         BaseT (BytesT (Dynamic _)) => T
       | BaseT (StringT _) => T
       | _ => F) in
     do vv <- cfn cenv (expr_type e) e;
        buf_alloc <- compile_alloc_buffer (MAX 32 mem_size);
        let buf = buf_alloc.buf_operand in
        do val_op <- unwrap_value cenv vv;
           (if is_word_type ty then emit_void MSTORE [buf; val_op]
            else if is_bs then
              do compile_store_bytestring val_op buf; return () od
            else compile_store_memory cenv val_op buf ty (vv_type vv));
           rest <- compile_stage_intcall_args cfn cenv es flags tys;
           return (buf :: rest)
        od
     od) ∧
  (* Fallback: extra args without flags/types default to stack *)
  compile_stage_intcall_args cfn cenv (e :: es) _ _ =
    do vv <- cfn cenv (expr_type e) e;
       val_op <- unwrap_value cenv vv;
       rest <- compile_stage_intcall_args cfn cenv es [] [];
       return (val_op :: rest)
    od
End

(* Full internal call with return buffer allocation and multi-return support.
   returns_count: number of stack returns (0 = memory return)
   return_buf_size: size of memory return buffer (for complex types)
   arg_ops: pre-evaluated argument operands
   label: function label string
   Mirrors Python: expr.py _lower_internal_call *)
(* Store list of operands to consecutive 32-byte slots in a buffer.
   Mirrors Python: for i, outv in enumerate(outs): b.mstore(dst_i, outv) *)
Definition store_multi_results_def:
  store_multi_results buf_op [] (offset:num) = return () ∧
  store_multi_results buf_op (op::ops) offset =
    do dst <- emit_op ADD [buf_op; Lit (n2w offset)];
       emit_void MSTORE [dst; op];
       store_multi_results buf_op ops (offset + 32)
    od
End

(* NOTE: compile_internal_call deleted — superseded by
   compile_call IntCall which handles all internal calls. *)

(* NOTE: compile_bytelike_literal moved below compile_store_byte_chunks
   (near compile_literal) to support multi-chunk storage. *)

(* ===== Array Subscript (full) ===== *)
(* Full array subscript with location-aware access and bounds checking.
   Mirrors Python: expr.py _lower_array_subscript
   is_dynamic: T for DynArray (has length word), F for SArray (known count)
   word_scale: 1 for storage/transient, 32 for memory/code/calldata
   static_count: compile-time count for SArray, 0 for DynArray *)
Definition compile_array_subscript_def:
  compile_array_subscript base_op idx_op is_dynamic static_count
                               word_scale elem_size is_signed_idx
                               loader =
    do (* Get length through the location-aware word loader. *)
       len_op <- (if is_dynamic then loader base_op
                  else return (Lit (n2w static_count)));
       (* Bounds check: assert not (idx < 0) and not (idx >= length).
          For signed index types, check SLT(idx, 0) for negative indices.
          Negative signed indices are huge unsigned values and would pass
          the unsigned LT check. Mirrors Python: expr.py L909-912 *)
       is_neg <- (if is_signed_idx then emit_op SLT [idx_op; Lit 0w]
                  else return (Lit 0w));
       is_oob <- emit_op LT [idx_op; len_op];
       not_oob <- emit_op ISZERO [is_oob];
       invalid <- emit_op OR [is_neg; not_oob];
       valid <- emit_op ISZERO [invalid];
       emit_void ASSERT [valid];
       (* Data pointer: skip length word for DynArray *)
       data_ptr <- (if is_dynamic then
                      let overhead = word_scale in  (* 1 slot or 32 bytes *)
                      emit_op ADD [base_op; Lit (n2w overhead)]
                    else
                      return base_op);
       (* Element offset: idx * elem_size *)
       offset <- emit_op MUL [idx_op; Lit (n2w elem_size)];
       emit_op ADD [data_ptr; offset]
    od
End

(* Helper: extract literal integer index from an expression.
   Used for tuple/struct subscript where the index must be a compile-time constant. *)
Definition literal_int_index_def:
  literal_int_index (Literal _ (IntL n)) = Num (ABS n) ∧
  literal_int_index _ = 0
End

(* ===== Tuple Subscript ===== *)
(* Access tuple[N] with compile-time offset.
   offset: pre-computed byte offset to element N.
   Mirrors Python: expr.py _lower_tuple_subscript *)
Definition compile_tuple_subscript_def:
  compile_tuple_subscript base_op offset =
    emit_op ADD [base_op; Lit (n2w offset)]
End

(* NOTE: compile_struct_field deleted — was never called.
   Struct field access goes through compile_attribute → struct_field_offset. *)

(* ===== Literal Compilation ===== *)

(* Store byte data in 32-byte chunks to memory at data_ptr.
   Each chunk is right-padded with zeros (big-endian word from up to 32 bytes).
   offset: byte offset from data_ptr for current chunk.
   Mirrors Python: expr.py _lower_bytelike data storage loop. *)
Definition compile_store_byte_chunks_def:
  compile_store_byte_chunks data_ptr [] offset = return () ∧
  compile_store_byte_chunks data_ptr bs offset =
    let chunk = TAKE 32 (bs ++ REPLICATE 31 (0w:word8)) in
    let word_val : bytes32 = word_of_bytes T 0w chunk in
    do dst <- emit_op ADD [data_ptr; Lit (n2w offset)];
       emit_void MSTORE [dst; Lit word_val];
       compile_store_byte_chunks data_ptr (DROP 32 bs) (offset + 32)
    od
Termination
  WF_REL_TAC `measure (λ(_, bs, _). LENGTH bs)` >>
  rw[listTheory.LENGTH_DROP]
End

(* Allocate buffer and store bytes/string literal.
   Memory layout: ptr+0 = length (32 bytes), ptr+32 = data (right-padded).
   Returns pointer to allocated buffer (address, not value).
   Mirrors Python: expr.py _lower_bytelike. *)
(* Returns (buffer # compile_state) — buffer record carries provenance. *)
Definition compile_bytelike_literal_def:
  compile_bytelike_literal bytez max_len =
    let bytez_length = LENGTH bytez in
    let alloc_size = 32 + ((max_len + 31) DIV 32) * 32 in
    do buf_alloc <- compile_alloc_buffer alloc_size;
       let buf_op = buf_alloc.buf_operand in
       do compile_store_byte_chunks buf_op bytez 32;
          emit_void MSTORE [buf_op; Lit (n2w bytez_length)];
          return buf_alloc
       od
    od
End

(* The word compile_literal_vv gives a literal, NONE for one it lowers into
   a memory buffer: a dynamic bytestring or a string. *)
Definition literal_word_def:
  literal_word ty (BoolL T) = SOME 1w ∧
  literal_word ty (BoolL F) = SOME 0w ∧
  literal_word ty (IntL n) = SOME (i2w n) ∧
  literal_word ty (DecimalL n) = SOME (i2w n) ∧
  (* BytesL: Fixed → word literal; Dynamic → memory buffer.
     Discriminated by ty parameter (from Literal type literal). *)
  literal_word ty (BytesL bs) =
    (case ty of
       BaseT (BytesT (Fixed m)) =>
         SOME (typed_val_to_w256 (BaseTV (BytesT (Fixed m))) (BytesV bs))
     | BaseT (BytesT (Dynamic _)) => NONE
     | _ => (* AddressT or fallback: treat as word *)
         SOME (typed_val_to_w256 (BaseTV AddressT) (BytesV bs))) ∧
  literal_word ty (StringL _) = NONE ∧
  literal_word ty (HexBytesL _) = NONE
End

(* compile_literal_vv: returns vyper_value with type.
   Word literals → StackValue.  Bytestring/string literals → LocatedValue LocMemory. *)
Definition compile_literal_vv_def:
  compile_literal_vv ty (BoolL T) = return (StackValue ty (Lit 1w)) ∧
  compile_literal_vv ty (BoolL F) = return (StackValue ty (Lit 0w)) ∧
  compile_literal_vv ty (IntL n) = return (StackValue ty (Lit (i2w n))) ∧
  compile_literal_vv ty (DecimalL n) = return (StackValue ty (Lit (i2w n))) ∧
  (* BytesL: Fixed → word literal; Dynamic → memory buffer.
     Discriminated by ty parameter (from Literal type literal). *)
  compile_literal_vv ty (BytesL bs) =
    (case ty of
       BaseT (BytesT (Fixed m)) =>
         return (StackValue ty (Lit (typed_val_to_w256 (BaseTV (BytesT (Fixed m))) (BytesV bs))))
     | BaseT (BytesT (Dynamic max_len)) =>
         (* Python types a literal by its actual length before allocating it;
            the surrounding declared bound does not enlarge the temporary. *)
         do buf <- compile_bytelike_literal bs (LENGTH bs);
            return (LocatedValue ty (base_ptr buf))
         od
     | _ => (* AddressT or fallback: treat as word *)
         return (StackValue ty (Lit (typed_val_to_w256 (BaseTV AddressT) (BytesV bs))))) ∧
  compile_literal_vv ty (StringL s) =
    (case ty of
       BaseT (StringT max_len) =>
         do buf <- compile_bytelike_literal (MAP (n2w o ORD) s) (LENGTH s);
            return (LocatedValue ty (base_ptr buf))
         od
     | _ => (* fallback: use string length *)
         do buf <- compile_bytelike_literal (MAP (n2w o ORD) s) (LENGTH s);
            return (LocatedValue ty (base_ptr buf))
         od) ∧
  compile_literal_vv ty (HexBytesL bs) =
    do buf <- compile_bytelike_literal bs (LENGTH bs);
       return (LocatedValue ty (base_ptr buf))
    od
End

(* ===== Name (Variable Reference) ===== *)

(* Return VyperValue for a local variable reference.
   Always returns LocatedValue — the variable's alloca address + location.
   unwrap_value handles loading for word types.
   Mirrors Python: expr.py lower_Name → VyperValue.from_ptr *)
Definition compile_name_vv_def:
  compile_name_vv cenv ty id =
    case FLOOKUP cenv.ce_vars id of
      SOME (MemLoc offset _) =>
        return (LocatedValue ty (mk_ptr (Lit (n2w offset)) LocMemory))
    | SOME (PtrVar ptr_op _) =>
        (* Memory-passed param: operand IS the pointer, no MLOAD needed.
           Mirrors Python: register_variable maps name directly to PARAM ptr. *)
        return (LocatedValue ty (mk_ptr ptr_op LocMemory))
    | _ => do emit_inst INVALID [] [];
              return (StackValue ty (Lit 0w))
           od
End

(* ===== Environment Variable Access ===== *)

(* Compile environment variable opcodes.
   Mirrors Python: expr.py _lower_environment_attr *)
Definition compile_env_var_def:
  compile_env_var Sender = emit_op CALLER [] ∧
  compile_env_var SelfAddr = emit_op ADDRESS [] ∧
  compile_env_var ValueSent = emit_op CALLVALUE [] ∧
  compile_env_var TimeStamp = emit_op TIMESTAMP [] ∧
  compile_env_var BlockNumber = emit_op NUMBER [] ∧
  compile_env_var BlobBaseFee = emit_op BLOBBASEFEE [] ∧
  compile_env_var GasPrice = emit_op GASPRICE [] ∧
  compile_env_var PrevHash =
    do num <- emit_op NUMBER [];
       prev_num <- emit_op SUB [num; Lit 1w];
       emit_op BLOCKHASH [prev_num]
    od ∧
  compile_env_var ChainId = emit_op CHAINID [] ∧
  compile_env_var Coinbase = emit_op COINBASE [] ∧
  compile_env_var GasLimit = emit_op GASLIMIT [] ∧
  compile_env_var BaseFee = emit_op BASEFEE [] ∧
  compile_env_var PrevRandao = emit_op PREVRANDAO [] ∧
  compile_env_var TxOrigin = emit_op ORIGIN [] ∧
  compile_env_var MsgGas = emit_op GAS []
End

(* ===== Denomination Multiplier ===== *)
(* Convert denomination to wei multiplier.
   Mirrors Python: builtins/misc.py as_wei_value *)
Definition denomination_multiplier_def:
  denomination_multiplier Wei = 1 ∧
  denomination_multiplier Kwei = 10 ** 3 ∧
  denomination_multiplier Mwei = 10 ** 6 ∧
  denomination_multiplier Gwei = 10 ** 9 ∧
  denomination_multiplier Szabo = 10 ** 12 ∧
  denomination_multiplier Finney = 10 ** 15 ∧
  denomination_multiplier Ether = 10 ** 18 ∧
  denomination_multiplier KEther = 10 ** 21 ∧
  denomination_multiplier MEther = 10 ** 24 ∧
  denomination_multiplier GEther = 10 ** 27 ∧
  denomination_multiplier TEther = 10 ** 30
End

(* NOTE: nsid_to_string moved to compileEnv *)

(* ===== Type Conversion ===== *)
(* Conversion operation descriptor. Encodes what the conversion does.
   Mirrors Python: builtins/convert.py lower_convert dispatch.
   The caller constructs the appropriate convert_op from src/dst types.
   compile_type_convert executes the operation.

   ConvToBool: iszero(iszero(x))
   ConvIntToInt in_signed in_bits out_signed out_bits: integer→integer
   ConvBytesToInt m out_signed out_bits: bytesM→integer (right-shift + clamp)
   ConvIntToBytesM in_signed in_bits m: integer→bytesM (clamp + left-shift)
   ConvIntToDecimal in_signed in_bits divisor out_lo out_hi: int→decimal (clamp + mul)
   ConvDecimalToInt divisor in_lo in_hi out_lo out_hi in_signed: decimal→int (clamp + sdiv)
   ConvBoolToDecimal divisor: bool→decimal (mul by divisor)
   ConvToAddress: integer→address (clamp to uint160)
   ConvBytesToAddress m: bytesM→address (right-shift + clamp)
   ConvToFlag n_members: int→flag (mask check)
   ConvIdentity: no-op (same type or compatible) *)
Datatype:
  convert_op =
    ConvToBool
  | ConvIntToInt bool num bool num
  | ConvBytesToInt num bool num
  | ConvIntToBytesM bool num num
  | ConvIntToDecimal bool num num int int
  | ConvDecimalToInt num int int int int bool
  | ConvBoolToDecimal num
  | ConvToAddress
  | ConvBytesToAddress num
  | ConvToFlag num
  | ConvBytesMToDecimal num num int int  (* m, divisor, out_lo, out_hi *)
  | ConvBytesMToBytesM num num           (* in_m, out_m: downcast check *)
  (* Bytestring conversions: src is a memory pointer to [length][data].
     Load data, shift to align, then clamp/convert. *)
  | ConvBytestringToBool
  | ConvBytestringToInt bool num num (* is_signed_out, out_bits, in_maxlen *)
  | ConvBytestringToDecimal num int int num (* divisor, out_lo, out_hi, in_maxlen *)
  | ConvBytestringToBytesM num       (* out_m *)
  | ConvBytestringCast num num       (* out_maxlen, in_maxlen *)
  | ConvIdentity
End

(* Load bytestring data as right-aligned word.
   Shared preamble for ConvBytestring* conversions.
   Returns (shifted, num_zero_bits, st) where shifted = data >> (32-length)*8.
   shift_opc selects SAR (signed) or SHR (unsigned). *)
Definition load_bytestring_as_word_def:
  load_bytestring_as_word v shift_opc =
    do length <- emit_op MLOAD [v];
       data_ptr <- emit_op ADD [v; Lit 32w];
       data <- emit_op MLOAD [data_ptr];
       (* An emptied bytestring can retain a stale signed data word. *)
       data <- (if shift_opc = SAR then
                  do empty <- emit_op ISZERO [length];
                     nonempty <- emit_op ISZERO [empty];
                     emit_op MUL [data; nonempty]
                  od
                else return data);
       sub32 <- emit_op SUB [Lit 32w; length];
       num_zero_bits <- emit_op MUL [sub32; Lit 8w];
       shifted <- emit_op shift_opc [num_zero_bits; data];
       return (shifted, num_zero_bits)
    od
End

(* Shared integer bound assertion, matching convert.py _int_clamp. *)
Definition compile_int_clamp_def:
  compile_int_clamp is_signed out_b v =
    if is_signed then
      let lo = i2w (- &(2 ** (out_b - 1))) : bytes32 in
      let hi = i2w (&(2 ** (out_b - 1) - 1)) : bytes32 in
      do ts <- emit_op SLT [v; Lit lo];
         ok1 <- emit_op ISZERO [ts];
         tb <- emit_op SGT [v; Lit hi];
         ok2 <- emit_op ISZERO [tb];
         ok <- emit_op AND [ok1; ok2];
         emit_void ASSERT [ok];
         return v
      od
    else
      let hi = n2w (2 ** out_b - 1) : bytes32 in
      do tb <- emit_op GT [v; Lit hi];
         ok <- emit_op ISZERO [tb];
         emit_void ASSERT [ok];
         return v
      od
End

(* Execute a type conversion operation.
   Mirrors Python: builtins/convert.py lower_convert dispatch. *)
Definition compile_type_convert_def:
  (* Bool: iszero(iszero(x)) *)
  compile_type_convert v ConvToBool =
    do z <- emit_op ISZERO [v];
       emit_op ISZERO [z]
    od ∧
  (* Integer→integer conversion with bounds checking.
     Mirrors Python: convert.py _int_to_int *)
  compile_type_convert v (ConvIntToInt in_s in_b out_s out_b) =
    (if in_s ∧ ¬out_s then
       (* signed→unsigned *)
       if out_b < in_b then
         let hi = n2w (2 ** out_b - 1) : bytes32 in
         do le_hi <- emit_op GT [v; Lit hi];
            ok_hi <- emit_op ISZERO [le_hi];
            ge_zero <- emit_op SLT [v; Lit 0w];
            ok_lo <- emit_op ISZERO [ge_zero];
            ok <- emit_op AND [ok_hi; ok_lo];
            emit_void ASSERT [ok];
            return v
         od
       else
         do neg <- emit_op SLT [v; Lit 0w];
            ok <- emit_op ISZERO [neg];
            emit_void ASSERT [ok];
            return v
         od
     else if ¬in_s ∧ out_s then
       let hi = n2w (2 ** (out_b - 1) - 1) : bytes32 in
       do too_big <- emit_op GT [v; Lit hi];
          ok <- emit_op ISZERO [too_big];
          emit_void ASSERT [ok];
          return v
       od
     else if out_b < in_b then
       compile_int_clamp out_s out_b v
     else return v) ∧
  (* BytesM→integer: right-shift + optional clamp *)
  compile_type_convert v (ConvBytesToInt m out_s out_b) =
    (let shift = (32 - m) * 8 in
    do shifted <- (if out_s then emit_op SAR [Lit (n2w shift); v]
                   else emit_op SHR [Lit (n2w shift); v]);
       if m * 8 > out_b then
         compile_int_clamp out_s out_b shifted
       else return shifted
    od) ∧
  (* Integer→bytesM: clamp + left-shift *)
  compile_type_convert v (ConvIntToBytesM in_s in_b m) =
    (let shift = (32 - m) * 8 in
    do clamped <- (if in_b > m * 8 then
         if in_s then
           do ext <- emit_op SIGNEXTEND [Lit (n2w (m - 1)); v];
              ok <- emit_op EQ [v; ext];
              emit_void ASSERT [ok];
              return v
           od
         else
           let hi = n2w (2 ** (m * 8) - 1) : bytes32 in
           do tb <- emit_op GT [v; Lit hi];
              ok <- emit_op ISZERO [tb];
              emit_void ASSERT [ok];
              return v
           od
       else return v);
       emit_op SHL [Lit (n2w shift); clamped]
    od) ∧
  (* Integer→decimal: clamp to pre-scaled bounds then multiply by divisor.
     The pre-scaled bounds round toward zero (vyperlang/vyper#5298), so the
     least admitted input times the divisor is still within out_lo. *)
  compile_type_convert v (ConvIntToDecimal in_s in_b divisor out_lo out_hi) =
    (let pre_lo = out_lo quot &divisor in
    let pre_hi = out_hi quot &divisor in
    let in_lo = if in_s then - &(2 ** (in_b - 1)) else 0 in
    let in_hi = if in_s then &(2 ** (in_b - 1) - 1) else &(2 ** in_b - 1) in
    do (if in_lo < pre_lo then
         do ts <- emit_op SLT [v; Lit (i2w pre_lo)];
            ok <- emit_op ISZERO [ts];
            emit_void ASSERT [ok]
         od
       else return ());
       (if in_hi > pre_hi then
          do tb <- (if in_s then emit_op SGT [v; Lit (i2w pre_hi)]
                    else emit_op GT [v; Lit (i2w pre_hi)]);
             ok <- emit_op ISZERO [tb];
             emit_void ASSERT [ok]
          od
        else return ());
       emit_op MUL [v; Lit (n2w divisor)]
    od) ∧
  (* Decimal→integer: clamp scaled bounds then sdiv *)
  compile_type_convert v (ConvDecimalToInt divisor in_lo in_hi out_lo out_hi in_s) =
    (let scaled_lo = out_lo * &divisor in
    let scaled_hi = out_hi * &divisor in
    do (if in_lo < scaled_lo then
         do ts <- emit_op SLT [v; Lit (i2w scaled_lo)];
            ok <- emit_op ISZERO [ts];
            emit_void ASSERT [ok]
         od
       else return ());
       (if in_hi > scaled_hi then
          do tb <- (if in_s then emit_op SGT [v; Lit (i2w scaled_hi)]
                    else emit_op GT [v; Lit (i2w scaled_hi)]);
             ok <- emit_op ISZERO [tb];
             emit_void ASSERT [ok]
          od
        else return ());
       emit_op SDIV [v; Lit (n2w divisor)]
    od) ∧
  (* Bool→decimal: multiply by divisor *)
  compile_type_convert v (ConvBoolToDecimal divisor) =
    emit_op MUL [v; Lit (n2w divisor)] ∧
  (* Integer→address: clamp to uint160 *)
  compile_type_convert v ConvToAddress =
    (let hi = n2w (2 ** 160 - 1) : bytes32 in
    do tb <- emit_op GT [v; Lit hi];
       ok <- emit_op ISZERO [tb];
       emit_void ASSERT [ok];
       return v
    od) ∧
  (* BytesM→address: right-shift + clamp *)
  compile_type_convert v (ConvBytesToAddress m) =
    (let shift = (32 - m) * 8 in
    do shifted <- emit_op SHR [Lit (n2w shift); v];
       if m * 8 > 160 then
         let hi = n2w (2 ** 160 - 1) : bytes32 in
         do tb <- emit_op GT [shifted; Lit hi];
            ok <- emit_op ISZERO [tb];
            emit_void ASSERT [ok];
            return shifted
         od
       else return shifted
    od) ∧
  (* Integer→flag: assert only valid bits set *)
  compile_type_convert v (ConvToFlag n_members) =
    (if n_members < 256 then compile_int_clamp F n_members v
     else return v) ∧
  (* BytesM→Decimal: right-shift by (32-m)*8 bits, then optional clamp.
     BytesM raw bits after right-alignment ARE the fixed-point representation.
     No multiplication needed — Python: convert.py _to_decimal for BytesM_T source
     just does SAR + optional clamp. *)
  compile_type_convert v (ConvBytesMToDecimal m divisor out_lo out_hi) =
    (let shift = (32 - m) * 8 in
    do shifted <- emit_op SAR [Lit (n2w shift); v];
       (* Clamp if m*8 > 168 (decimal bits) *)
       if m * 8 > 168 then
         do too_small <- emit_op SLT [shifted; Lit (i2w out_lo)];
            ok1 <- emit_op ISZERO [too_small];
            too_big <- emit_op SGT [shifted; Lit (i2w out_hi)];
            ok2 <- emit_op ISZERO [too_big];
            ok <- emit_op AND [ok1; ok2];
            emit_void ASSERT [ok];
            return shifted
         od
       else return shifted
    od) ∧
  (* BytesM→BytesM: downcast check (assert truncated bits are zero).
     For out_m >= in_m: no-op (widening). For out_m < in_m: check.
     Mirrors Python: convert.py _to_bytes_m for BytesM_T source *)
  compile_type_convert v (ConvBytesMToBytesM in_m out_m) =
    (if out_m < in_m then
       (* Downcast: SHL by out_m*8 bits, assert result is zero *)
       let check_shift = out_m * 8 in
       do truncated <- emit_op SHL [Lit (n2w check_shift); v];
          ok <- emit_op ISZERO [truncated];
          emit_void ASSERT [ok];
          return v
       od
     else return v) ∧
  (* Bytestring→Bool: load data, shift, iszero(iszero).
     Mirrors Python: convert.py _to_bool bytestring path *)
  compile_type_convert v ConvBytestringToBool =
    do (shifted, num_zero_bits) <- load_bytestring_as_word v SHR;
       z <- emit_op ISZERO [shifted];
       emit_op ISZERO [z]
    od ∧
  (* Bytestring conversion clamps depend on the static source maxlen. *)
  compile_type_convert v (ConvBytestringToInt is_signed out_b in_n) =
    (let shift_opc = if is_signed then SAR else SHR in
     do (shifted, num_zero_bits) <- load_bytestring_as_word v shift_opc;
        if in_n * 8 > out_b then compile_int_clamp is_signed out_b shifted
        else return shifted
     od) ∧
  compile_type_convert v (ConvBytestringToDecimal divisor out_lo out_hi in_n) =
    do (shifted, num_zero_bits) <- load_bytestring_as_word v SAR;
       if in_n * 8 ≤ 168 then return shifted else
       do too_small <- emit_op SLT [shifted; Lit (i2w out_lo)];
          ok1 <- emit_op ISZERO [too_small];
          too_big <- emit_op SGT [shifted; Lit (i2w out_hi)];
          ok2 <- emit_op ISZERO [too_big];
          ok <- emit_op AND [ok1; ok2];
          emit_void ASSERT [ok];
          return shifted
       od
    od ∧
  (* Checker ensures source maxlen <= out_m; no truncation assert. *)
  compile_type_convert v (ConvBytestringToBytesM out_m) =
    do (shifted_r, num_zero_bits) <- load_bytestring_as_word v SHR;
       emit_op SHL [num_zero_bits; shifted_r]
    od ∧
  compile_type_convert v (ConvBytestringCast max_len in_n) =
    (if max_len < in_n then
       do length <- emit_op MLOAD [v];
          too_long <- emit_op GT [length; Lit (n2w max_len)];
          ok <- emit_op ISZERO [too_long];
          emit_void ASSERT [ok];
          return v
       od
     else return v) ∧
  (* Identity: no-op *)
  compile_type_convert v ConvIdentity = return v
End

(* Whether compile_type_convert returns its operand: it only checks it. *)
Definition conv_keeps_operand_def:
  conv_keeps_operand ConvIdentity = T ∧
  conv_keeps_operand (ConvIntToInt _ _ _ _) = T ∧
  conv_keeps_operand ConvToAddress = T ∧
  conv_keeps_operand (ConvToFlag _) = T ∧
  conv_keeps_operand (ConvBytesMToBytesM _ _) = T ∧
  conv_keeps_operand (ConvBytestringCast _ _) = T ∧
  conv_keeps_operand _ = F
End

(* When compile_type_builtin_dispatch_body converts to the word 0 without
   reading its source: a zero-capacity bytestring, whose buffer is its
   length word alone. *)
Definition convert_zero_word_def:
  convert_zero_word cenv e1 ret_ty <=>
    is_bytestring_type (expr_type e1) ∧ is_word_type ret_ty ∧
    (lowered_value_type cenv e1 = BaseT (BytesT (Dynamic 0)) ∨
     lowered_value_type cenv e1 = BaseT (StringT 0))
End

(* Copy a bytestring of src_size buffer bytes into a new buffer of
   dst_size bytes and return the new buffer.
   Mirrors Python: convert.py _bytestring_convert_value (vyperlang/vyper#5338) *)
Definition compile_bytestring_widen_copy_def:
  compile_bytestring_widen_copy dst_size v src_size =
    do buf <- compile_alloc_buffer dst_size;
       compile_copy_memory buf.buf_operand v src_size;
       return buf.buf_operand
    od
End

(* ===== Unary Negation ===== *)

(* Negate value with overflow check (operand > MIN_INT).
   Mirrors Python: expr.py lower_UnaryOp UnsafeSub case *)
Definition compile_neg_def:
  compile_neg v ty =
    let (lo, _) = type_bounds ty in
    do ok <- emit_op SGT [v; Lit lo];
       emit_void ASSERT [ok];
       emit_op SUB [Lit 0w; v]
    od
End

(* ===== Convert Operation Constructor ===== *)

(* Check if a type is a dynamic bytestring (Bytes[N] or String[N]).
   Mirrors Python: isinstance(t, _BytestringT) *)
(* is_bytestring_type moved to compileEnvScript.sml *)

(* Extract byte count from a fixed bytes type. bytes1=1, ..., bytes32=32. *)
Definition fixed_bytes_size_def:
  fixed_bytes_size (BaseT (BytesT (Fixed m))) = m ∧
  fixed_bytes_size _ = 32  (* fallback: shouldn't be used for non-bytesM *)
End

Definition mk_convert_op_def:
  mk_convert_op src_ty dst_ty =
    let ddiv = 10000000000:num in
    let is_bs = is_bytestring_type src_ty in
    let in_n = (case src_ty of BaseT (BytesT (Dynamic n)) => n
                             | BaseT (StringT n) => n | _ => 0) in
    case dst_ty of
      BaseT BoolT =>
        if is_bs then ConvBytestringToBool else ConvToBool
    | BaseT AddressT =>
        (if is_bs then ConvBytestringToInt F 160 in_n
         else case src_ty of
           BaseT (BytesT (Fixed m)) => ConvBytesToAddress m
         | BaseT (UintT in_b) => ConvIntToInt F in_b F 160
         | BaseT BoolT => ConvIdentity
         | _ => ConvToAddress)
    | BaseT (IntT out_b) =>
        (if is_bs then ConvBytestringToInt T out_b in_n
         else case src_ty of
           BaseT (IntT in_b) => ConvIntToInt T in_b T out_b
         | BaseT (UintT in_b) => ConvIntToInt F in_b T out_b
         | BaseT BoolT => ConvIdentity
         | BaseT AddressT => ConvIntToInt F 160 T out_b
         | BaseT DecimalT =>
             let (in_lo, in_hi) = type_bounds (BaseT DecimalT) in
             let (out_lo, out_hi) = type_bounds (BaseT (IntT out_b)) in
             ConvDecimalToInt ddiv (w2i in_lo) (w2i in_hi)
                             (w2i out_lo) (w2i out_hi) T
         | BaseT (BytesT (Fixed m)) => ConvBytesToInt m T out_b
         | FlagT _ => ConvIntToInt F 256 T out_b
         | _ => ConvIdentity)
    | BaseT (UintT out_b) =>
        (if is_bs then ConvBytestringToInt F out_b in_n
         else case src_ty of
           BaseT (IntT in_b) => ConvIntToInt T in_b F out_b
         | BaseT (UintT in_b) => ConvIntToInt F in_b F out_b
         | BaseT BoolT => ConvIdentity
         | BaseT AddressT => ConvIntToInt F 160 F out_b
         | BaseT DecimalT =>
             let (in_lo, in_hi) = type_bounds (BaseT DecimalT) in
             (* For uint256: w2i(n2w(2^256-1)) overflows to -1, making
                scaled_hi negative and the upper clamp incorrect.
                Fix: use in_hi as out_hi to skip the upper clamp entirely —
                any valid 168-bit decimal ÷ 10^10 fits in uint256.
                For smaller uint types: w2i is fine (fits in signed range). *)
             let (out_lo, out_hi) =
               if out_b >= 256 then (0, w2i in_hi)  (* skip upper clamp *)
               else let (l,h) = type_bounds (BaseT (UintT out_b)) in
                    (w2i l, w2i h) in
             ConvDecimalToInt ddiv (w2i in_lo) (w2i in_hi)
                             out_lo out_hi T
         | BaseT (BytesT (Fixed m)) => ConvBytesToInt m F out_b
         | FlagT _ => ConvIntToInt F 256 F out_b
         | _ => ConvIdentity)
    | BaseT DecimalT =>
        (let (out_lo, out_hi) = type_bounds (BaseT DecimalT) in
         if is_bs then ConvBytestringToDecimal ddiv (w2i out_lo) (w2i out_hi) in_n
         else case src_ty of
           BaseT (IntT in_b) =>
             ConvIntToDecimal T in_b ddiv (w2i out_lo) (w2i out_hi)
         | BaseT (UintT in_b) =>
             ConvIntToDecimal F in_b ddiv (w2i out_lo) (w2i out_hi)
         | BaseT BoolT => ConvBoolToDecimal ddiv
         | BaseT (BytesT (Fixed m)) =>
             ConvBytesMToDecimal m ddiv (w2i out_lo) (w2i out_hi)
         | _ => ConvIdentity)
    | BaseT (BytesT (Fixed m)) =>
        (if is_bs then ConvBytestringToBytesM m
         else case src_ty of
           BaseT (IntT in_b) => ConvIntToBytesM T in_b m
         | BaseT (UintT in_b) => ConvIntToBytesM F in_b m
         | BaseT BoolT => ConvIntToBytesM F 8 m
         | BaseT AddressT => ConvIntToBytesM F 160 m
         (* DecimalT→BytesM: decimal is signed 168-bit internally *)
         | BaseT DecimalT => ConvIntToBytesM T 168 m
         (* BytesM→BytesM: downcast check *)
         | BaseT (BytesT (Fixed in_m)) => ConvBytesMToBytesM in_m m
         | FlagT _ => ConvIntToBytesM F 256 m
         | _ => ConvIdentity)
    (* Bytes[N]/String[N] targets take only bytestring sources.
       Mirrors Python: convert.py to_bytes, to_string *)
    | BaseT (BytesT (Dynamic out_n)) => ConvBytestringCast out_n in_n
    | BaseT (StringT out_n) => ConvBytestringCast out_n in_n
    | _ => ConvIdentity
End

(* ===== Main Expression Compilation ===== *)

(* unwrap_value is defined with external-call helpers above so argument
   VyperValues can remain lazy until their temporary tuple is stored. *)

(* Compile an expression and unwrap to get a usable operand.
   Mirrors Python: expr.py lower_value() = unwrap(lower())
   cfn is the compile_expr function (for open recursion).
   Type is embedded in VyperValue by compile_expr — unwrap uses it directly. *)
Definition lower_value_def:
  lower_value cfn cenv ty e =
    do vv <- cfn cenv ty e;
       unwrap_value cenv vv
    od
End

(* Helper: Defn must see the single actual callback expression, rather than
   quantify over completely unrelated expression/environment/type inputs. *)
Theorem lower_value_cong[defncong]:
  cenv = cenv' ∧ ty = ty' ∧ e = e' ∧ st = st' ∧
  (∀a b child s. a = cenv' ∧ b = ty' ∧ child = e' ⇒
     f a b child s = g a b child s) ⇒
  lower_value f cenv ty e st = lower_value g cenv' ty' e' st'
Proof
  rpt strip_tac >> gvs[lower_value_def, comp_bind_def]
QED

Definition lower_mapping_key_def:
  lower_mapping_key cfn cenv kt e =
    if is_bytestring_type kt then
      case bytestring_literal_hash e of
        SOME h => return (Lit h)
      | NONE =>
          do op <- lower_value cfn cenv (expr_type e) e;
             compile_bytestring_hash op
          od
    else lower_value cfn cenv (expr_type e) e
End

Theorem lower_mapping_key_cong[defncong]:
  cenv = cenv' ∧ kt = kt' ∧ e = e' ∧ st = st' ∧
  (∀a b child s. a = cenv' ∧ b = expr_type e' ∧ child = e' ⇒
    f a b child s = g a b child s) ⇒
  lower_mapping_key f cenv kt e st = lower_mapping_key g cenv' kt' e' st'
Proof
  rpt strip_tac >> gvs[] >>
  `lower_value f cenv (expr_type e) e = lower_value g cenv (expr_type e) e` by
    (simp[FUN_EQ_THM] >> metis_tac[lower_value_cong]) >>
  simp[lower_mapping_key_def]
QED

(* ===== Get Target Ptr ===== *)
(* Full target pointer dispatch for assignments.
   Mirrors Python: vyper/codegen_venom/stmt.py:_get_target_ptr
   Returns (operand, data_location option, place_ty option).
   cfn compiles the index expressions (compile_expr; compile_expr_body
   passes its structurally bounded callback, as for compile_subscript).
   The descriptor tracks the current place, consuming one map/array layer
   per subscript rather than inspecting the root target name. *)
Definition compile_target_reference_def:
  compile_target_reference cfn cenv (NameTarget id) =
    (case FLOOKUP cenv.ce_vars id of
       SOME (MemLoc offset _) =>
         return ((Lit (n2w offset), SOME LocMemory, OPTION_MAP ValPT (cenv.ce_var_type id)), [])
     | SOME (PtrVar ptr_op _) =>
         return ((ptr_op, SOME LocMemory, OPTION_MAP ValPT (cenv.ce_var_type id)), [])
     | SOME (ImmutableLoc offset) =>
         return ((Lit (n2w offset), SOME LocCode, OPTION_MAP ValPT (cenv.ce_var_type id)), [])
     | _ => return ((Lit 0w, NONE, NONE), [])) ∧
  compile_target_reference cfn cenv (TopLevelNameTarget nsid) =
    (let pt = (case cenv.ce_hashmap_info nsid of
                  SOME (_, kt, vt) => SOME (MapPT kt vt)
                | NONE => OPTION_MAP ValPT (cenv.ce_module_var_type nsid)) in
     case FLOOKUP cenv.ce_module_vars nsid of
       SOME (StorageLoc slot) => return ((Lit slot, SOME LocStorage, pt), [])
     | SOME (TransientLoc slot) => return ((Lit slot, SOME LocTransient, pt), [])
     | SOME (ImmutableLoc offset) =>
         return ((Lit (n2w offset), SOME LocCode,
                 OPTION_MAP ValPT (cenv.ce_module_var_type nsid)), [])
     | _ => return ((Lit 0w, NONE, NONE), [])) ∧
  compile_target_reference cfn cenv (SubscriptTarget bt idx_e) =
    do pair <- compile_target_reference cfn cenv bt;
       let (result, ancestors) = pair in
       let base_op = FST result in
       let loc_opt = FST (SND result) in
       let base_type_opt = SND (SND result) in
       case base_type_opt of
         SOME (MapPT kt vt) =>
           do hashed_key <- lower_mapping_key cfn cenv kt idx_e;
              slot_op <- compile_mapping_subscript base_op hashed_key;
              return ((slot_op, loc_opt, SOME (value_type_place vt)), ancestors)
           od
       | SOME (ValPT (TupleT tys)) =>
           let idx = literal_int_index idx_e in
           let loc = (case loc_opt of SOME l => l | NONE => LocMemory) in
           let off = SUM (TAKE idx (MAP (elem_size_in_location cenv loc) tys)) in
           do ptr <- compile_tuple_subscript base_op off;
              return ((ptr, loc_opt, OPTION_MAP ValPT (oEL idx tys)), ancestors)
           od
       | _ =>
           do idx_op <- lower_value cfn cenv (expr_type idx_e) idx_e;
              let loc = (case loc_opt of SOME l => l | NONE => LocMemory) in
              let is_dynamic = (case base_type_opt of
                                  SOME (ValPT (ArrayT _ (Dynamic _))) => T
                                | _ => F) in
              let elem_ty = (case base_type_opt of
                               SOME (ValPT (ArrayT t _)) => t
                             | _ => BaseT (UintT 256)) in
              let ws = word_scale loc in
              let elem_sz = elem_size_in_location cenv loc elem_ty in
              let static_count = (case base_type_opt of
                                    SOME (ValPT (ArrayT _ (Fixed n))) => n
                                  | _ => 0) in
              let is_signed_idx = is_signed_type (expr_type idx_e) in
              let loader = compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc in
              do elem_ptr <-
                   compile_array_subscript base_op idx_op is_dynamic static_count
                                           ws elem_sz is_signed_idx loader;
                 return ((elem_ptr, loc_opt, SOME (ValPT elem_ty)),
                         if is_dynamic then ancestors ++ [(base_op, idx_op, loc)]
                         else ancestors)
              od
           od
    od ∧
  compile_target_reference cfn cenv (AttributeTarget bt field) =
    do pair <- compile_target_reference cfn cenv bt;
       let (result, ancestors) = pair in
       let base_op = FST result in
       let loc_opt = FST (SND result) in
       let base_type_opt = SND (SND result) in
       let struct_name = (case base_type_opt of
                            SOME (ValPT (StructT sn)) => nsid_to_string sn
                          | _ => "") in
       let fields = get_struct_fields cenv.ce_struct_fields struct_name in
       let is_storage = (case loc_opt of
                           SOME LocStorage => T
                         | SOME LocTransient => T
                         | _ => F) in
       let field_offset =
         (if is_storage then struct_field_offset_slots fields field
          else struct_field_offset fields field) in
       let field_type = (case ALOOKUP fields field of
                           SOME (fty, _) => SOME (ValPT fty) | NONE => NONE) in
       do ptr <- emit_op ADD [base_op; Lit (n2w field_offset)];
          return ((ptr, loc_opt, field_type), ancestors)
       od
    od
End

Definition compile_get_target_ptr_def:
  compile_get_target_ptr cfn cenv bt =
    do r <- compile_target_reference cfn cenv bt; return (FST r) od
End

Definition compile_recheck_target_def:
  compile_recheck_target cenv [] = return () ∧
  compile_recheck_target cenv ((base, index, loc)::rest) =
    do len <- compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc base;
       ok <- emit_op LT [index; len];
       emit_void ASSERT [ok];
       compile_recheck_target cenv rest
    od
End

(* Like lower_value but also returns the source data_location option.
   SOME loc for LocatedValues (ptr_location), NONE for StackValues.
   Mirrors Python: _copy_complex_type reads src_vv.location before unwrap. *)
Definition lower_value_with_loc_def:
  lower_value_with_loc cfn cenv ty e =
    do vv <- cfn cenv ty e;
       op <- unwrap_value cenv vv;
       return (op, vv_location vv)
    od
End

(* Wrap (operand # compile_state) → (vyper_value # compile_state) as StackValue. *)
Definition as_stack_val_def:
  as_stack_val ty (op, st) = (StackValue ty op, st)
End

Definition as_ptr_val_def:
  as_ptr_val ty loc (op, st) = (LocatedValue ty (mk_ptr op loc), st)
End

(* Compile a Vyper expression to Venom IR instructions.
   Returns the operand holding the result value.

   Parameters:
     cenv : compile_env — maps Vyper var names to Venom locations
     ty   : type        — Vyper type of the expression (for signed/unsigned dispatch)
     e    : expr        — the expression to compile
     st   : compile_state — current compilation state

   Helper functions (compile_concat, compile_make_array, etc.) are defined
   separately with a cfn parameter to break mutual recursion. compile_expr
   passes itself as cfn. *)

(* ===== Expression compilation helpers (parameterized on cfn) ===== *)

(* Concat args into output buffer at data_ptr + the offset word at off_ptr.
   Each arg_info = (is_bytestring, fixed_m).
   Bytestring args: ensure in memory, copy dynamic length data.
   BytesM args: MSTORE value (left-aligned, full 32 bytes), advance by m.
   Mirrors Python: bytes.py lower_concat per-arg loop, which keeps the running
   offset in memory (offset_local) and reloads it after lowering each arg. *)
Definition compile_concat_def:
  compile_concat cfn cenv [] data_ptr arg_infos (off_ptr:operand) =
    return () ∧
  compile_concat cfn cenv (e::es) data_ptr ((is_bs, fixed_m)::infos) off_ptr =
    (if is_bs then
       do mem_ptr <- lower_value cfn cenv (expr_type e) e;
          arg_len <- emit_op MLOAD [mem_ptr];
          arg_data <- emit_op ADD [mem_ptr; Lit 32w];
          offset_op <- emit_op MLOAD [off_ptr];
          dst <- emit_op ADD [data_ptr; offset_op];
          emit_void MCOPY [dst; arg_data; arg_len];
          new_offset <- emit_op ADD [offset_op; arg_len];
          emit_void MSTORE [off_ptr; new_offset];
          compile_concat cfn cenv es data_ptr infos off_ptr
       od
     else
       do v <- lower_value cfn cenv (expr_type e) e;
          offset_op <- emit_op MLOAD [off_ptr];
          dst <- emit_op ADD [data_ptr; offset_op];
          emit_void MSTORE [dst; v];
          new_offset <- emit_op ADD [offset_op; Lit (n2w fixed_m)];
          emit_void MSTORE [off_ptr; new_offset];
          compile_concat cfn cenv es data_ptr infos off_ptr
       od) ∧
  compile_concat cfn cenv _ data_ptr _ off_ptr = return ()
Termination
  WF_REL_TAC `measure (λ(cfn,cenv,es,dp,infos,off). LENGTH es)` >> simp[]
End

(* Tuples may have heterogeneous memory widths.  Their JSON translation uses
   MakeArray NONE, so each element goes at an offset computed from the
   tuple's declared member types tys rather than a homogeneous array stride.
   An element is stored at its member type, which may be wider than the
   element's own type (a narrower String in a wider tuple slot).
   Mirrors Python: expr.py lower_Tuple (store_vyper_value at
   typ.member_types[i], offset += memory_bytes_required) *)
(* The member types a tuple literal is laid out at: its own (contextual)
   type's members, as Python's lower_Tuple allocates
   new_temporary_value(typ). *)
Definition tuple_literal_types_def:
  tuple_literal_types ty es =
    case ty of TupleT tys => tys | _ => MAP expr_type es
End

Definition compile_make_tuple_def:
  compile_make_tuple cfn cenv [] tys buf_op cur_offset = return buf_op ∧
  compile_make_tuple cfn cenv (e::es) [] buf_op cur_offset = return buf_op ∧
  compile_make_tuple cfn cenv (e::es) (m_ty::tys) buf_op cur_offset =
    let e_ty = expr_type e in
    let elem_size = type_memory_bytes cenv m_ty in
    do vv <- cfn cenv e_ty e;
       dst <- emit_op ADD [buf_op; Lit (n2w cur_offset)];
       v <- unwrap_value cenv vv;
       compile_store_memory cenv v dst m_ty (lowered_value_type cenv e);
       compile_make_tuple cfn cenv es tys buf_op (cur_offset + elem_size)
    od
Termination
  WF_REL_TAC `measure (LENGTH o (FST o SND o SND))` >> simp[]
End

Definition compile_make_array_elems_def:
  compile_make_array_elems cfn cenv [] elem_ty elem_size has_length_word
                           buf_op cur_idx = return buf_op ∧
  compile_make_array_elems cfn cenv (e::es) elem_ty elem_size has_length_word
                           buf_op cur_idx =
    let e_ty = expr_type e in
    let data_offset = if has_length_word then 32 + cur_idx * elem_size
                      else cur_idx * elem_size in
    do vv <- cfn cenv e_ty e;
       (* Materialize the destination before unwrapping the child value. *)
       dst <- emit_op ADD [buf_op; Lit (n2w data_offset)];
       v <- unwrap_value cenv vv;
       compile_store_memory cenv v dst elem_ty (lowered_value_type cenv e);
       compile_make_array_elems cfn cenv es elem_ty elem_size has_length_word
                                buf_op (cur_idx + 1)
    od
Termination
  WF_REL_TAC `measure (LENGTH o (FST o SND o SND))`
End

Definition compile_make_array_def:
  compile_make_array cfn cenv es elem_ty elem_size has_length_word buf_op =
    do (if has_length_word then
          emit_void MSTORE [buf_op; Lit (n2w (LENGTH es))]
        else return ());
       compile_make_array_elems cfn cenv es elem_ty elem_size has_length_word
                                buf_op 0
    od
End

(* Compile list of expressions, unwrapping each to get usable operands.
   lower_value handles: prims from any location → loaded value,
   complex from non-memory → copied to memory pointer.
   Mirrors Python: [Expr(e).lower_value() for e in exprs] *)
Definition compile_multi_exprs_def:
  compile_multi_exprs cfn cenv [] = return ([] : operand list) ∧
  compile_multi_exprs cfn cenv (e::es) =
    let e_ty = expr_type e in
    do v <- lower_value cfn cenv e_ty e;
       vs <- compile_multi_exprs cfn cenv es;
       return (v :: vs)
    od
Termination
  WF_REL_TAC `measure (LENGTH o (FST o SND o SND))`
End

(* Stage evaluated arguments in the contiguous ABI tuple memory layout.
   Keep ADD even at offset zero, matching Vyper's tuple construction. *)
Definition compile_store_abi_tuple_def:
  compile_store_abi_tuple cenv buf off [] = return () ∧
  compile_store_abi_tuple cenv buf off ((v,ty)::rest) =
    do dst <- emit_op ADD [buf; Lit (n2w off)];
       (if is_word_type ty then emit_void MSTORE [dst; v]
        else compile_copy_memory dst v (type_memory_bytes cenv ty));
       compile_store_abi_tuple cenv buf (off + type_memory_bytes cenv ty) rest
    od
End

(* Helper: the list callback only compiles members of its input list. *)
Theorem compile_multi_exprs_callback_cong:
  ∀es. (∀e. MEM e es ⇒ f cenv (expr_type e) e = g cenv (expr_type e) e) ⇒
       compile_multi_exprs f cenv es = compile_multi_exprs g cenv es
Proof
  Induct >> simp[compile_multi_exprs_def] >> rpt strip_tac >>
  fs[] >> simp[lower_value_def]
QED

Theorem compile_multi_exprs_cong[defncong]:
  cenv = cenv' ∧ es = es' ∧ st = st' ∧
  (∀a b e s. a = cenv' ∧ b = expr_type e ∧ MEM e es' ⇒
     f a b e s = g a b e s) ⇒
  compile_multi_exprs f cenv es st = compile_multi_exprs g cenv' es' st'
Proof
  rpt strip_tac >> gvs[] >> AP_THM_TAC >>
  irule compile_multi_exprs_callback_cong >> simp[FUN_EQ_THM]
QED

(* Compile attribute access. Returns VyperValue with correct location.
   unwrap_value handles loading for word types.
   Mirrors Python: expr.py lower_Attribute → VyperValue.from_ptr *)
Definition compile_attribute_def:
  compile_attribute cfn cenv ret_ty ty base_e field =
    do base_vv <- cfn cenv ty base_e;
       let base_op = vv_operand base_vv in
       let base_loc = (case vv_location base_vv of
                         SOME l => l | NONE => LocMemory) in
       let struct_name = (case expr_type base_e of
                            StructT sn => nsid_to_string sn
                          | _ => "") in
       let is_storage_loc = (case base_loc of
                               LocStorage => T
                             | LocTransient => T
                             | _ => F) in
       let fields = get_struct_fields cenv.ce_struct_fields struct_name in
       let field_offset =
         if is_storage_loc then struct_field_offset_slots fields field
         else struct_field_offset fields field in
       do p <- emit_op ADD [base_op; Lit (n2w field_offset)];
          return (LocatedValue ret_ty
                    ((mk_ptr p base_loc) with ptr_refs := vv_refs base_vv))
       od
    od
End

Definition compile_struct_lit_def:
  compile_struct_lit cfn cenv ty [] buf_op cur_offset = return buf_op ∧
  compile_struct_lit cfn cenv ty ((fname, e)::rest) buf_op cur_offset =
    let e_ty = expr_type e in
    let struct_name = (case ty of StructT n => nsid_to_string n | _ => "") in
    let fld_info = get_struct_fields cenv.ce_struct_fields struct_name in
    let field_size = (case ALOOKUP fld_info fname of
        SOME (fty, sz) => sz | NONE => 32) in
    let field_ty = (case ALOOKUP fld_info fname of
        SOME (fty, sz) => fty | NONE => e_ty) in
    do vv <- cfn cenv e_ty e;
       dst <- emit_op ADD [buf_op; Lit (n2w cur_offset)];
       v <- unwrap_value cenv vv;
       compile_store_memory cenv v dst field_ty (lowered_value_type cenv e);
       compile_struct_lit cfn cenv ty rest buf_op (cur_offset + field_size)
    od
Termination
  WF_REL_TAC `measure (λ(cfn,cenv,ty,flds,buf,off). LENGTH flds)` >> simp[]
End

(* NOTE: compile_call_args deleted — superseded by
   compile_stage_intcall_args which handles stack/memory dispatch. *)

(* Store compiled args to memory-layout buffer at proper type offsets.
   Used for ExtCall ABI encoding: each arg stored at
   offset += type_memory_bytes(arg_type), not fixed 32.
   For word types (is_word_type), store value via MSTORE.
   For complex types, compile_expr returns a memory pointer; MCOPY data.
   Mirrors Python: module.py loop `offset += arg_typ.memory_bytes_required` *)
Definition compile_extcall_store_args_def:
  compile_extcall_store_args cfn cenv [] _ buf_op offset = return () ∧
  compile_extcall_store_args cfn cenv (e::es) [] buf_op offset =
    do v <- lower_value cfn cenv (expr_type e) e;
       dst <- (if offset = 0 then return buf_op
               else emit_op ADD [buf_op; Lit (n2w offset)]);
       emit_void MSTORE [dst; v];
       compile_extcall_store_args cfn cenv es [] buf_op (offset + 32)
    od ∧
  compile_extcall_store_args cfn cenv (e::es) (ty::tys) buf_op offset =
    let is_prim = is_word_type ty in
    let mem_size = type_memory_bytes cenv ty in
    do v <- lower_value cfn cenv ty e;
       dst <- (if offset = 0 then return buf_op
               else emit_op ADD [buf_op; Lit (n2w offset)]);
       (if is_prim then emit_void MSTORE [dst; v]
        else if is_bytestring_type ty then
          compile_store_bytestring v dst
        else emit_void MCOPY [dst; v; Lit (n2w mem_size)]);
       compile_extcall_store_args cfn cenv es tys buf_op (offset + mem_size)
    od
Termination
  WF_REL_TAC `measure (λ(cfn,cenv,es,tys,buf,off). LENGTH es)` >> simp[]
End

(* Copy a lowered value into a fresh temporary of its own type.
   Mirrors Python: context.py Context.materialize_value
   (new_temporary_value, then store_vyper_value). *)
Definition compile_materialize_vv_def:
  compile_materialize_vv cenv ty vv =
    do tmp <- compile_alloc_buffer (type_memory_bytes cenv ty);
       src <- unwrap_value cenv vv;
       compile_store_memory cenv src tmp.buf_operand ty ty;
       return tmp.buf_operand
    od
End

(* Operand of one ternary arm, given its lowered value. A non-word arm whose
   layout differs from the result type's is copied into a fresh temporary
   of the result type, since the result pointer is read with that layout.
   Mirrors Python: expr.py lower_IfExp lower_arm, ensure_memory_layout with
   same_memory_layout (vyperlang/vyper#5236, vyperlang/vyper#5331). *)
Definition compile_ifexp_arm_def:
  compile_ifexp_arm cenv res_ty arm_ty vv =
    if is_word_type res_ty ∨ same_memory_layout cenv arm_ty res_ty then
      unwrap_value cenv vv
    else
      do tmp <- compile_alloc_buffer (type_memory_bytes cenv res_ty);
         src <- unwrap_value cenv vv;
         compile_store_memory cenv src tmp.buf_operand res_ty arm_ty;
         return tmp.buf_operand
      od
End

(* The references a ternary arm passes to the merge: none for a word result
   or an arm compile_ifexp_arm copies.
   Mirrors Python: expr.py lower_IfExp lower_arm (reference) *)
Definition ifexp_arm_refs_def:
  ifexp_arm_refs cenv res_ty arm_ty vv =
    if is_word_type res_ty ∨ ¬same_memory_layout cenv arm_ty res_ty then []
    else memory_refs vv
End

(* References padded to n with z, the missing subscripts' zero operands and
   false flag.  Mirrors Python: reference.py merge_references (zip_longest) *)
Definition pad_refs_def:
  pad_refs z n refs = refs ++ REPLICATE (n - LENGTH refs) z
End

(* The then edge of Python's merge_references: where the then arm's operand
   differs from the else arm's (static_refs), a fresh variable is assigned
   the then arm's operand; returns the variables, NONE where they agree.
   Mirrors Python: reference.py merge_references (merge) *)
Definition merge_then_edge_def:
  merge_then_edge (a::xs) (b::ys) =
    do v <- (if b = SOME a then return NONE
             else do x <- fresh_var;
                     emit_inst ASSIGN [a] [x];
                     return (SOME x)
                  od);
       vs <- merge_then_edge xs ys;
       return (v :: vs)
    od ∧
  merge_then_edge _ _ = return []
End

(* The else edge: each merge variable is assigned the else arm's operand. *)
Definition merge_else_edge_def:
  merge_else_edge (SOME x :: vs) (b::ys) =
    do emit_inst ASSIGN [b] [x];
       merge_else_edge vs ys
    od ∧
  merge_else_edge (NONE :: vs) (_::ys) = merge_else_edge vs ys ∧
  merge_else_edge _ _ = return ()
End

(* The merged references: a merge variable, or the operand both arms share. *)
Definition merged_refs_def:
  merged_refs refs vs = MAP2 (λa v. case v of SOME x => Var x | NONE => a) refs vs
End

(* Match eval_order.py's mutation test for delayed ABI operands. *)
Definition call_can_mutate_def:
  call_can_mutate cenv (IntCall id) =
    (cenv.ce_func_mutability (nsid_to_string id) = Nonpayable ∨
     cenv.ce_func_mutability (nsid_to_string id) = Payable) ∧
  call_can_mutate cenv (ExtCall is_static _ _ _) = ~is_static ∧
  call_can_mutate cenv (RawCallTarget flags) = ~flags.rcf_is_static ∧
  call_can_mutate cenv (RawCallCalldataTarget flags) = ~flags.rcf_is_static ∧
  call_can_mutate cenv (CreateTarget _ _ _ _) = T ∧
  call_can_mutate cenv (Send _) = T ∧
  call_can_mutate cenv SelfDestructTarget = T ∧
  call_can_mutate cenv _ = F
End

Definition expr_can_mutate_def:
  expr_can_mutate cenv (Name _ _) = F ∧
  expr_can_mutate cenv (TopLevelName _ _) = F ∧
  expr_can_mutate cenv (FlagMember _ _ _) = F ∧
  expr_can_mutate cenv (IfExp _ c x y) =
    (expr_can_mutate cenv c ∨ expr_can_mutate cenv x ∨ expr_can_mutate cenv y) ∧
  expr_can_mutate cenv (Literal _ _) = F ∧
  expr_can_mutate cenv (StructLit _ _ kes) = named_exprs_can_mutate cenv kes ∧
  expr_can_mutate cenv (Subscript _ x y) =
    (expr_can_mutate cenv x ∨ expr_can_mutate cenv y) ∧
  expr_can_mutate cenv (Attribute _ x _) = expr_can_mutate cenv x ∧
  expr_can_mutate cenv (Builtin _ _ es) = exprs_can_mutate cenv es ∧
  expr_can_mutate cenv (TypeBuiltin _ _ _ es) = exprs_can_mutate cenv es ∧
  expr_can_mutate cenv (Pop _ _) = T ∧
  expr_can_mutate cenv (Call _ ct es dflt) =
    (call_can_mutate cenv ct ∨ exprs_can_mutate cenv es ∨
     opt_expr_can_mutate cenv dflt) ∧
  exprs_can_mutate cenv [] = F ∧
  exprs_can_mutate cenv (e::es) =
    (expr_can_mutate cenv e ∨ exprs_can_mutate cenv es) ∧
  opt_expr_can_mutate cenv NONE = F ∧
  opt_expr_can_mutate cenv (SOME e) = expr_can_mutate cenv e ∧
  named_exprs_can_mutate cenv [] = F ∧
  named_exprs_can_mutate cenv ((_,e)::kes) =
    (expr_can_mutate cenv e ∨ named_exprs_can_mutate cenv kes)
Termination
  qexists_tac `measure (λ(x : compile_env # expr + compile_env # expr list +
      compile_env # expr option + compile_env # (identifier # expr) list).
    case x of
      INL (_,e) => expr_size e
    | INR (INL (_,es)) => list_size expr_size es
    | INR (INR (INL (_,opt))) => option_size expr_size opt
    | INR (INR (INR (_,kes))) =>
        list_size (pair_size (list_size char_size) expr_size) kes)` >>
  conj_tac >- MATCH_ACCEPT_TAC prim_recTheory.WF_measure >>
  PURE_REWRITE_TAC [prim_recTheory.measure_thm, sumTheory.sum_case_def] >>
  simp[expr_size_def, listTheory.list_size_def,
       basicSizeTheory.pair_size_def, basicSizeTheory.option_size_def,
       bnfPrelimsTheory.option_size_map, bnfPrelimsTheory.pair_size_map,
       listTheory.list_size_map, SF ETA_ss]
End

(* Freeze a call argument's value before later operands are lowered: a word
   value is read at once; a composite one is copied into a fresh temporary
   when copy is set (a later operand can modify memory or storage), and left
   where it is otherwise.
   Mirrors Python: context.py snapshot_value_for_delayed_use *)
Definition compile_snapshot_vv_def:
  compile_snapshot_vv cenv copy vv =
    if is_word_type (vv_type vv) then
      do op <- unwrap_value cenv vv;
         return (StackValue (vv_type vv) op)
      od
    else if copy then
      do op <- compile_materialize_vv cenv (vv_type vv) vv;
         return (LocatedValue (vv_type vv) (mk_ptr op LocMemory))
      od
    else return vv
End

(* Whether subscript base_e[idx_e] copies its base before lowering the index:
   the index could resize a dynamic array the base was derived from.
   Mirrors Python: expr.py _lower_array_subscript (overlap) *)
Definition copies_subscript_base_def:
  copies_subscript_base cenv base_e idx_e =
    subscript_overlap cenv.ce_modules base_e idx_e
End

(* Whether a variable's value is in memory, by var_location_loc; a name with
   no location lowers to INVALID, whose value counts as memory. *)
Definition static_loc_mem_def:
  static_loc_mem (SOME l) = (var_location_loc l = LocMemory) ∧
  static_loc_mem NONE = T
End

(* Whether a target's place is in memory, as compile_target_reference
   finds it. *)
Definition static_target_mem_def:
  static_target_mem cenv (NameTarget id) = static_loc_mem (FLOOKUP cenv.ce_vars id) ∧
  static_target_mem cenv (TopLevelNameTarget nsid) =
    static_loc_mem (FLOOKUP cenv.ce_module_vars nsid) ∧
  static_target_mem cenv (SubscriptTarget t _) = static_target_mem cenv t ∧
  static_target_mem cenv (AttributeTarget t _) = static_target_mem cenv t
End

(* Whether compile_expr gives e a pointer into memory, read from the syntax:
   a value is in memory unless it is projected from a storage, transient or
   code variable without a copy. *)
Definition static_mem_def:
  static_mem cenv (Subscript _ base_e idx_e) =
    (copies_subscript_base cenv base_e idx_e ∨ static_mem cenv base_e) ∧
  static_mem cenv (Attribute _ base_e _) = static_mem cenv base_e ∧
  static_mem cenv (Pop _ target) = static_target_mem cenv target ∧
  static_mem cenv (Name _ id) = static_loc_mem (FLOOKUP cenv.ce_vars id) ∧
  static_mem cenv (TopLevelName _ nsid) =
    static_loc_mem (FLOOKUP cenv.ce_module_vars nsid) ∧
  static_mem cenv _ = T
End

(* Whether a ternary arm passes its references to the merge
   (ifexp_arm_refs), read from the syntax. *)
Definition static_arm_keeps_def:
  static_arm_keeps cenv res_ty e <=>
    ¬is_word_type res_ty ∧
    same_memory_layout cenv (lowered_value_type cenv e) res_ty ∧
    static_mem cenv e
End

(* An operand fixed before lowering: a memory local's pointer, or an index
   that lowers to a literal.  Each is defined wherever its name is in
   scope. *)
Definition static_ptr_def:
  static_ptr cenv (Name _ id) =
    (case FLOOKUP cenv.ce_vars id of
       SOME (MemLoc offset _) => SOME (Lit (n2w offset))
     | SOME (PtrVar (Var p) _) => SOME (Var p)
     | _ => NONE) ∧
  static_ptr cenv _ = NONE
End

(* The word compile_expr gives a flag member. *)
Definition flag_member_word_def:
  flag_member_word cenv flag_nsid mem_name =
    (n2w (2 ** cenv.ce_flag_member_id (nsid_to_string flag_nsid) mem_name)
     : bytes32)
End

(* The conversion compile_type_builtin_dispatch_body builds for a word
   convert: a flag target checks its member count. *)
Definition type_convert_op_def:
  type_convert_op cenv src_ty (FlagT flag_nsid) =
    ConvToFlag (cenv.ce_flag_n_members (nsid_to_string flag_nsid)) ∧
  type_convert_op cenv src_ty ret_ty = mk_convert_op src_ty ret_ty
End

Definition static_index_def:
  static_index cenv (Literal ty l) = OPTION_MAP Lit (literal_word ty l) ∧
  static_index cenv (FlagMember _ flag_nsid mem_name) =
    SOME (Lit (flag_member_word cenv flag_nsid mem_name)) ∧
  static_index cenv (TypeBuiltin _ Empty ty _) =
    (if is_word_type ty then SOME (Lit 0w) else NONE) ∧
  static_index cenv (TypeBuiltin _ MaxValue ty _) =
    SOME (Lit (SND (type_bounds ty))) ∧
  static_index cenv (TypeBuiltin _ MinValue ty _) =
    SOME (Lit (FST (type_bounds ty))) ∧
  static_index cenv (TypeBuiltin _ Epsilon _ _) = SOME (Lit 1w) ∧
  static_index cenv (TypeBuiltin _ Convert ty [e1]) =
    (if convert_zero_word cenv e1 ty then SOME (Lit 0w)
     else if ¬is_bytestring_type (expr_type e1) ∧
             conv_keeps_operand (type_convert_op cenv (expr_type e1) ty)
     then static_index cenv e1 else NONE) ∧
  static_index cenv (Builtin _ (Acc Address) (e1::_)) = static_index cenv e1 ∧
  static_index cenv _ = NONE
End

(* The references compile_expr gives e's value, read from the syntax: SOME
   an operand fixed before lowering (static_ptr, static_index), NONE one
   lowering makes fresh.  Lets a ternary emit its then edge's merge before
   lowering its else arm (merge_then_edge).
   Mirrors Python: reference.py ValueReference.indices *)
Definition static_refs_def:
  static_refs cenv (Subscript _ base_e idx_e) =
    (let copied = copies_subscript_base cenv base_e idx_e in
     let base_refs = if copied then [] else static_refs cenv base_e in
     case place_type cenv base_e of
       MapPT _ _ => []
     | ValPT (TupleT _) => base_refs
     | ValPT (StructT _) => base_refs
     | ValPT (ArrayT _ (Fixed _)) => base_refs
     | ValPT _ =>
         base_refs ++
         [if copied then NONE else static_ptr cenv base_e;
          static_index cenv idx_e; SOME (Lit 1w)]) ∧
  static_refs cenv (Attribute _ base_e _) = static_refs cenv base_e ∧
  static_refs cenv (IfExp ty _ then_e else_e) =
    (let t = if static_arm_keeps cenv ty then_e
             then static_refs cenv then_e else [] in
     let e = if static_arm_keeps cenv ty else_e
             then static_refs cenv else_e else [] in
     let n = MAX (LENGTH t) (LENGTH e) in
     MAP2 (λa b. if a = b then a else NONE)
       (pad_refs (SOME (Lit 0w)) n t) (pad_refs (SOME (Lit 0w)) n e)) ∧
  static_refs cenv (TypeBuiltin _ Convert ty [e1]) =
    (if is_bytestring_type (expr_type e1) ∧ is_bytestring_type ty ∧
        ¬(type_memory_bytes cenv (lowered_value_type cenv e1) <
          type_memory_bytes cenv ty) ∧
        static_mem cenv e1
     then static_refs cenv e1 else []) ∧
  static_refs cenv _ = []
End

(* Compile subscript access: array[index], mapping[key], tuple[N].
   Dispatches on base type. HashMap (mapping) dispatched via ce_hashmap_info.
   Mirrors Python: expr.py _lower_subscript *)
Definition compile_subscript_def:
  compile_subscript cfn cenv ret_ty ty base_e idx_e =
    do base_vv0 <- cfn cenv ty base_e;
       (* Mirrors Python: expr.py _lower_array_subscript (materialize_value
          on overlap); mapping, tuple and struct subscripts are never
          copied. *)
       base_vv <- (if copies_subscript_base cenv base_e idx_e
                   then compile_snapshot_vv cenv T base_vv0
                   else return base_vv0);
       let base_op = vv_operand base_vv in
       let loc = (case vv_location base_vv of
                     SOME l => l | NONE => LocMemory) in
       case place_type cenv base_e of
         MapPT kt vt =>
           do hashed_key <- lower_mapping_key cfn cenv kt idx_e;
              slot <- compile_mapping_subscript base_op hashed_key;
              return (LocatedValue ret_ty (mk_ptr slot loc))
           od
       | ValPT (TupleT tys) =>
           let idx = literal_int_index idx_e in
           do p <- compile_tuple_subscript base_op
                     (SUM (TAKE idx (MAP (elem_size_in_location cenv loc) tys)));
              return (LocatedValue ret_ty
                        ((mk_ptr p loc) with ptr_refs := vv_refs base_vv))
           od
       | ValPT (StructT nsid) =>
           let idx = literal_int_index idx_e in
           let fld_info = get_struct_fields cenv.ce_struct_fields (nsid_to_string nsid) in
           do p <- compile_tuple_subscript base_op
                     (SUM (TAKE idx
                       (MAP (λ(name, fty, sz). if is_slot_addressed loc
                                              then (sz + 31) DIV 32 else sz)
                            fld_info)));
              return (LocatedValue ret_ty
                        ((mk_ptr p loc) with ptr_refs := vv_refs base_vv))
           od
       | ValPT base_type =>
           let is_dynamic = (case base_type of ArrayT _ (Fixed _) => F | _ => T) in
           let elem_ty = (case base_type of
                            ArrayT t _ => t | _ => BaseT (UintT 256)) in
           let static_count = (case base_type of
                                 ArrayT _ (Fixed n) => n | _ => 0) in
           let ws = word_scale loc in
           let elem_size = elem_size_in_location cenv loc elem_ty in
           let loader = compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc in
           let is_signed_idx = is_signed_type (expr_type idx_e) in
           do idx_op <- lower_value cfn cenv ty idx_e;
              elem_ptr <-
                compile_array_subscript base_op idx_op is_dynamic static_count
                                         ws elem_size is_signed_idx loader;
              (* Mirrors Python: expr.py _array_element_ptr
                 (reference.project for a dynamic array) *)
              return (LocatedValue ret_ty
                        ((mk_ptr elem_ptr loc) with ptr_refs :=
                           vv_refs base_vv ++
                           (if is_dynamic then [base_op; idx_op; Lit 1w]
                            else [])))
           od
    od
End

(* An argument value read from storage, transient storage or code is copied
   to memory at its call-site type (VyperValue.from_ptr with v.typ). *)
Definition ext_call_arg_value_def:
  ext_call_arg_value ty (LocatedValue _ p) = LocatedValue ty p ∧
  ext_call_arg_value ty vv = vv
End

(* Lower the positional arguments of extcall/staticcall, freezing each one
   at its call-site type (lowered_value_type) before the next argument and the
   keyword operands kw_es are lowered.
   Mirrors Python: expr.py _lower_external_call argument loop *)
Definition compile_ext_call_args_def:
  compile_ext_call_args cfn cenv kw_es (ty::tys) (e::es) =
    do vv <- cfn cenv (expr_type e) e;
       vv <- compile_snapshot_vv cenv (exprs_can_mutate cenv (es ++ kw_es))
               (ext_call_arg_value ty vv);
       rest <- compile_ext_call_args cfn cenv kw_es tys es;
       comp_return (vv::rest)
    od ∧
  compile_ext_call_args cfn cenv kw_es _ _ = comp_return ([] : vyper_value list)
End

(* Encode a saved value directly for the standalone case, or an ABI tuple
   of saved values and their physical types for the wrapped case. *)
Definition compile_abi_encode_payload_def:
  compile_abi_encode_payload cenv single vals tys dst =
    if single then
      do src <- unwrap_value cenv (HD vals);
         if is_word_type (HD tys) then
           do emit_void MSTORE [dst; src]; return (Lit 32w) od
         else
           compile_abi_encode_to_buf dst src
             (type_to_abi_enc_info cenv.ce_struct_fields cenv (HD tys))
      od
    else compile_abi_encode_values_to_buf cenv dst (ZIP (vals,tys))
End

(* Lower and snapshot each value before lowering any later operand. *)
Definition compile_abi_encode_args_def:
  compile_abi_encode_args cfn cenv es =
    compile_ext_call_args cfn cenv [] (MAP (lowered_value_type cenv) es) es
End

Theorem compile_abi_encode_args_callback_cong:
  ∀es. (∀e. MEM e es ⇒ f cenv (expr_type e) e = g cenv (expr_type e) e) ⇒
    compile_abi_encode_args f cenv es = compile_abi_encode_args g cenv es
Proof
  simp[compile_abi_encode_args_def] >>
  Induct >> simp[compile_ext_call_args_def] >> rpt strip_tac >> fs[]
QED

Theorem compile_abi_encode_args_cong[defncong]:
  cenv = cenv' ∧ es = es' ∧ st = st' ∧
  (∀a b e s. a = cenv' ∧ b = expr_type e ∧ MEM e es' ⇒
     f a b e s = g a b e s) ⇒
  compile_abi_encode_args f cenv es st = compile_abi_encode_args g cenv' es' st'
Proof
  rpt strip_tac >> gvs[] >> AP_THM_TAC >>
  irule compile_abi_encode_args_callback_cong >> simp[FUN_EQ_THM]
QED

(* Lower one keyword operand of extcall/staticcall: value= and gas= are
   uint256 words; default_return_value= is a word of the return type, or,
   for any other type, a value Python materializes where it is lowered, at
   its lowered type (default_vv.typ in _parse_external_call_kwargs). Returns
   the operand and its type. *)
Definition compile_ext_call_kwarg_def:
  compile_ext_call_kwarg cfn cenv return_type k e =
    if k = EKDefault /\ ~is_word_type return_type then
      let d_ty = lowered_value_type cenv e in
      do vv <- cfn cenv (expr_type e) e;
         op <- compile_materialize_vv cenv d_ty vv;
         comp_return (op, d_ty)
      od
    else
      do op <- lower_value cfn cenv
                 (if k = EKDefault then return_type else BaseT (UintT 256)) e;
         comp_return (op, return_type)
      od
End

(* Lower the keyword operands of extcall/staticcall in source order, which is
   the order Python evaluates them in (_parse_external_call_kwargs). Returns
   the value= and gas= operands and the default_return_value= operand with
   its type, for those that are present. *)
Definition compile_ext_call_kwargs_def:
  compile_ext_call_kwargs cfn cenv return_type (k::ks) (e::es) =
    do (op, ty) <- compile_ext_call_kwarg cfn cenv return_type k e;
       (value_op, gas_op, default_opt) <-
         compile_ext_call_kwargs cfn cenv return_type ks es;
       comp_return (if k = EKValue then (SOME op, gas_op, default_opt)
                    else if k = EKGas then (value_op, SOME op, default_opt)
                    else (value_op, gas_op, SOME (op, ty)))
    od ∧
  compile_ext_call_kwargs cfn cenv return_type _ _ =
    comp_return ((NONE, NONE, NONE) :
                 operand option # operand option # (operand # type) option)
End

(* KNOWN LIMITATION: No safe_cast validation at internal call boundaries.
   The Vyper interpreter applies safe_cast per argument (bind_arguments) and
   per return value (after handle_function). The lowering emits no type checks.
   This is correct for well-typed programs (type checker guarantees safe_cast
   succeeds), but the formal proof needs: well_typed ⇒ safe_cast is identity.
   Also: default argument expansion not performed — frontend must inline defaults
   into the Call AST node before codegen (Python does this). *)
(* ===== Interleaved creation operands ===== *)

Definition compile_create_salt_def:
  compile_create_salt cfn cenv NONE = return NONE ∧
  compile_create_salt cfn cenv (SOME e) =
    do salt <- lower_value cfn cenv (expr_type e) e;
       return (SOME salt)
    od
End

(* Lower the constructor arguments, freezing each one before the next is
   lowered, as compile_ext_call_args does.
   Mirrors Python: create.py _prepare_ctor_args *)
Definition compile_create_ctor_args_def:
  compile_create_ctor_args cfn cenv [] = comp_return ([] : vyper_value list) ∧
  compile_create_ctor_args cfn cenv (e::es) =
    do vv <- cfn cenv (expr_type e) e;
       vv <- compile_snapshot_vv cenv (exprs_can_mutate cenv es)
               (ext_call_arg_value (lowered_value_type cenv e) vv);
       rest <- compile_create_ctor_args cfn cenv es;
       comp_return (vv::rest)
    od
End

(* Constructor arguments of create_from_blueprint, lowered before the keyword
   operands later_es (value=, salt=, code_offset=). *)
Definition compile_create_blueprint_args_def:
  compile_create_blueprint_args cfn cenv raw_args later_es args =
    if raw_args then
      (case args of
         [e] =>
           do vv <- cfn cenv (expr_type e) e;
              vv <- compile_snapshot_vv cenv (exprs_can_mutate cenv later_es) vv;
              ptr <- unwrap_value cenv vv;
              len <- emit_op MLOAD [ptr];
              data <- emit_op ADD [ptr; Lit 32w];
              return (data,len)
           od
       | _ => do emit_inst INVALID [] []; return (Lit 0w,Lit 0w) od)
    else if args = [] then return (Lit 0w,Lit 0w)
    else
      let tys = MAP (lowered_value_type cenv) args in
      do vals <- compile_create_ctor_args cfn cenv args;
         buf <- compile_alloc_buffer (abi_size_bound cenv.ce_struct_fields (TupleT tys));
         len <- compile_abi_encode_values_to_buf cenv buf.buf_operand (ZIP (vals,tys));
         return (buf.buf_operand,len)
      od
End

(* Freeze bytecode before value/constructor/salt evaluation can overwrite it. *)
Definition compile_create_snapshot_def:
  compile_create_snapshot cenv vv bytecode_ty =
    let mem_size = type_memory_bytes cenv bytecode_ty in
    do tmp <- compile_alloc_buffer mem_size;
       (case vv_location vv of
          SOME LocStorage =>
            do compile_slot_to_memory (vv_operand vv) tmp.buf_operand
                 ((mem_size + 31) DIV 32) LocStorage;
               return () od
        | SOME LocTransient =>
            do compile_slot_to_memory (vv_operand vv) tmp.buf_operand
                 ((mem_size + 31) DIV 32) LocTransient;
               return () od
        | SOME LocCode =>
            do compile_imm_copy_to_memory cenv.ce_is_ctor cenv.ce_imm_alloca
                 (vv_operand vv) tmp.buf_operand
                 ((type_memory_bytes cenv (vv_type vv) + 31) DIV 32) 0;
               return () od
        | _ =>
            do len <- emit_op MLOAD [vv_operand vv];
               size <- emit_op ADD [len; Lit 32w];
               compile_copy_memory_dynamic tmp.buf_operand (vv_operand vv) size
            od);
       return tmp.buf_operand
    od
End

Definition compile_raw_create_def:
  compile_raw_create cfn cenv bytecode_e value_e ctor_args salt_e rof =
    let bytecode_ty = lowered_value_type cenv bytecode_e in
    let maxlen = bytelike_type_bound bytecode_ty in
    let tys = MAP (lowered_value_type cenv) ctor_args in
    let abi_size = abi_size_bound cenv.ce_struct_fields (TupleT tys) in
    do vv <- cfn cenv (expr_type bytecode_e) bytecode_e;
       bytecode <- compile_create_snapshot cenv vv bytecode_ty;
       len <- emit_op MLOAD [bytecode];
       data <- emit_op ADD [bytecode; Lit 32w];
       (ptr,total) <-
         (if ctor_args = [] then return (data,len)
          else do vals <- compile_create_ctor_args cfn cenv ctor_args;
                  buf <- compile_alloc_buffer (maxlen + abi_size);
                  compile_copy_memory_dynamic buf.buf_operand data len;
                  dst <- emit_op ADD [buf.buf_operand; len];
                  args_len <- compile_abi_encode_values_to_buf cenv dst (ZIP (vals,tys));
                  total <- emit_op ADD [len; args_len];
                  return (buf.buf_operand,total)
               od);
       value <- lower_value cfn cenv (expr_type value_e) value_e;
       salt <- compile_create_salt cfn cenv salt_e;
       compile_create_dispatch ptr total value salt rof
    od
End

Definition compile_create_call_def:
  compile_create_call cfn cenv ck has_salt rof args =
    case args of
      target_e::value_e::rest =>
        (if LENGTH rest < (if has_salt then 1 else 0) +
             (case ck of CreateFromBlueprint _ => 1 | _ => 0) then
           do emit_inst INVALID [] []; return (Lit 0w) od
         else case ck of
           RawCreate =>
             compile_raw_create cfn cenv target_e value_e
               (if has_salt then FRONT rest else rest)
               (if has_salt then SOME (LAST rest) else NONE) rof
         | CreateFromBlueprint raw_args =>
           let suffix = if has_salt then TL rest else rest in
           let offset_e = origin_fold_value (HD suffix) in
           do target <- lower_value cfn cenv (expr_type target_e) target_e;
              (ptr,len) <- compile_create_blueprint_args cfn cenv raw_args
                (value_e :: TAKE (if has_salt then 2 else 1) rest) (TL suffix);
              value <- lower_value cfn cenv (expr_type value_e) value_e;
              salt <- compile_create_salt cfn cenv
                (if has_salt then SOME (HD rest) else NONE);
              offset <-
                (case offset_e of
                   Literal _ (IntL i) => return (Lit (i2w i))
                 | _ => lower_value cfn cenv (expr_type (HD suffix)) (HD suffix));
              size <- compile_create_blueprint_check
                (is_int_literal offset_e) target offset;
              compile_create_blueprint_append target value salt offset
                size ptr len rof
           od
         | _ =>
           do target <- lower_value cfn cenv (expr_type target_e) target_e;
              value <- lower_value cfn cenv (expr_type value_e) value_e;
              case ck of
                CreateMinimalProxy =>
                  do buf <- compile_create_proxy_buf target;
                     salt <- compile_create_salt cfn cenv
                       (if has_salt then SOME (HD rest) else NONE);
                     compile_create_dispatch buf (Lit 54w) value salt rof
                  od
              | CreateCopyOf =>
                  do salt <- compile_create_salt cfn cenv
                       (if has_salt then SOME (HD rest) else NONE);
                     compile_create_copy target value salt rof
                  od
              | _ => return (Lit 0w)
           od)
    | _ => do emit_inst INVALID [] []; return (Lit 0w) od
End

(* The defaults of the keyword parameters an internal call to name omits
   when it supplies nargs arguments: the last ones of the callee's defaults.
   Mirrors Python: func_t.keyword_args[num_provided_kwargs:] in expr.py
   _lower_internal_call *)
Definition omitted_defaults_def:
  omitted_defaults cenv name nargs =
    let dflts = (case ALOOKUP cenv.ce_func_defaults name of
                   SOME ds => ds
                 | NONE => []) in
    DROP (LENGTH dflts - (LENGTH (cenv.ce_func_param_types name) - nargs)) dflts
End

(* The env an internal call compiles its callee's omitted defaults in: the
   caller's, without the callee's own defaults, so a default that calls its
   own function cannot expand forever (the source semantics rejects that
   recursion). *)
Definition cenv_without_defaults_def:
  cenv_without_defaults cenv name =
    cenv with ce_func_defaults := FILTER (λ(n,_). n ≠ name) cenv.ce_func_defaults
End

Theorem defaults_size_without_le[local]:
  ∀l. list_size (list_size expr_size o SND) (FILTER (λ(n,_). n ≠ name) l) ≤
      list_size (list_size expr_size o SND) l
Proof
  Induct >- simp[] >> Cases >> rw[list_size_def]
QED

Theorem defaults_size_without_lookup[local]:
  ∀l ds d. ALOOKUP l name = SOME ds ∧ MEM d ds ⇒
    expr_size d +
    list_size (list_size expr_size o SND) (FILTER (λ(n,_). n ≠ name) l) <
    list_size (list_size expr_size o SND) l
Proof
  Induct >- simp[] >> Cases >> rpt strip_tac >>
  Cases_on `q = name` >> gvs[list_size_def]
  >- (drule expr_list_member_bound >>
      qspec_then `l` assume_tac defaults_size_without_le >> simp[])
  >> first_x_assum drule_all >> simp[]
QED

(* An omitted default is compiled within the expression compiler's recursion
   bound: it is smaller than the defaults the env loses. *)
Theorem omitted_default_bound:
  MEM d (omitted_defaults cenv name n) ⇒
  expr_size d + cenv_defaults_size (cenv_without_defaults cenv name) <
  cenv_defaults_size cenv
Proof
  rw[omitted_defaults_def, cenv_without_defaults_def, cenv_defaults_size_def] >>
  Cases_on `ALOOKUP cenv.ce_func_defaults name` >> gvs[] >>
  drule rich_listTheory.MEM_DROP_IMP >> strip_tac >>
  irule defaults_size_without_lookup >> metis_tac[]
QED

(* Only literal topic lists are lowered; constant lists are folded by the frontend. *)
Definition raw_log_topic_exprs_def:
  raw_log_topic_exprs (Builtin ann (MakeArray elem_ty bnd) es) = es /\
  raw_log_topic_exprs _ = []
End

Definition compile_call_def:
  compile_call cfn cenv ret_ty ty (IntCall func_id) args default_ret st =
    (let name = nsid_to_string func_id in
    let label = internal_fn_label (cenv.ce_func_ids name) name
                  (cenv.ce_func_param_types name) cenv.ce_is_ctor in
    let (returns_count, return_buf_size, pass_via_stack) = cenv.ce_func_info name in
    (* The value is the callee's return buffer, laid out at the declared
       return type even where the call is used at a wider type.
       Mirrors Python: _make_ptr_value(return_buf, MEMORY, func_t.return_type) *)
    let call_ty = cenv.ce_func_return_type name in
    let dflts = omitted_defaults cenv name (LENGTH args) in
    (* Each memory argument, supplied or default, is staged in a buffer of
       its declared parameter type, which may be wider than the argument's
       own type.
       Mirrors Python: new_temporary_value(arg_t.typ) + store_vyper_value *)
    let arg_types =
      TAKE (LENGTH args + LENGTH dflts) (cenv.ce_func_param_types name) in
    (* Python allocates the return buffer before lowering the arguments. *)
    let (return_buf, st2) =
      (if returns_count > 0 then
         let (rbuf, st_b) = compile_alloc_buffer (32 * returns_count) st in
         (SOME rbuf, st_b)
       else if return_buf_size > 0 then
         let (rbuf, st_b) = compile_alloc_buffer return_buf_size st in
         (SOME rbuf, st_b)
       else (NONE, st)) in
    (* The omitted defaults are lowered and staged after the supplied
       arguments, in the same loop, without the callee's own defaults.
       Mirrors Python: all_arg_nodes = list(node.args) + default_nodes *)
    let (supplied_ops, st3a) =
      compile_stage_intcall_args cfn cenv args pass_via_stack arg_types st2 in
    let (dflt_ops, st3) =
      compile_stage_intcall_args cfn (cenv_without_defaults cenv name) dflts
        (DROP (LENGTH args) pass_via_stack) (DROP (LENGTH args) arg_types)
        st3a in
    let invoke_args = supplied_ops ++ dflt_ops in
    let buf_prefix = (case return_buf of
        SOME rbuf => if returns_count = 0 then [rbuf.buf_operand] else []
      | NONE => []) in
    let all_invoke_args = buf_prefix ++ invoke_args in
    if returns_count > 0 then
      case return_buf of
        SOME rbuf =>
          let (results, st4) = emit_multi_op INVOKE
                (Label label :: all_invoke_args) returns_count st3 in
          let (_, st5) = store_multi_results rbuf.buf_operand results 0 st4 in
          (LocatedValue call_ty (base_ptr rbuf), st5)
      | NONE =>
          let (result, st4) = emit_op INVOKE
                (Label label :: all_invoke_args) st3 in
          (StackValue call_ty result, st4)
    else
      let (_, st4) = emit_void INVOKE (Label label :: all_invoke_args) st3 in
      (case return_buf of
         SOME rbuf => (LocatedValue call_ty (base_ptr rbuf), st4)
       | NONE => (StackValue call_ty (Lit 0w), st4))) ∧
  compile_call cfn cenv ret_ty ty (ExtCall is_static skip_contract_check
                                     (func_name, arg_types, return_type) opts)
              args default_ret st =
    (case args of
       [] => let (_, st') = emit_inst INVALID [] [] st in
             (StackValue ret_ty (Lit 0w), st')
     | (addr_e :: rest_after_addr) =>
       let (addr_op, st1) = lower_value cfn cenv (BaseT AddressT) addr_e st in
       let func_args = TAKE (LENGTH arg_types) rest_after_addr in
       let kw_es = DROP (LENGTH arg_types) rest_after_addr in
       (* Python lays the argument buffer out with the types of the lowered
          argument values (_lower_external_call: TupleT(v.typ for v in
          arg_vals)), not the declared parameter types. A storage, transient
          or immutable argument is read at its own declared type, as after
          vyper#5239. The selector is the same under both, since bounds don't
          appear in it. *)
       let call_arg_types = MAP (lowered_value_type cenv) func_args in
       let (arg_vals, st2) =
         compile_ext_call_args cfn cenv kw_es call_arg_types func_args st1 in
       let ((value_opt, gas_opt, default_opt), st3) =
         compile_ext_call_kwargs cfn cenv return_type opts kw_es st2 in
       let value_op = (case value_opt of SOME v => v | NONE => Lit 0w) in
       let args_abi_size = abi_size_bound cenv.ce_struct_fields (TupleT call_arg_types) in
       let wrapped_return =
         (if needs_external_call_wrap return_type then TupleT [return_type]
          else return_type) in
       let return_abi_size = abi_size_bound cenv.ce_struct_fields wrapped_return in
       let min_return_size = abi_static_size cenv.ce_struct_fields wrapped_return in
       let ret_mem_bytes = type_memory_bytes cenv return_type in
       let method_id_val = cenv.ce_method_id func_name arg_types in
       let (has_default, default_op, default_ty) =
         (case default_opt of
            SOME (d, d_ty) => (T, d, d_ty)
          | NONE => (F, Lit 0w, return_type)) in
       let (gas_op, st5) =
         (case gas_opt of SOME g => (g, st3) | NONE => emit_op GAS [] st3) in
       let ret_dec_info = type_to_abi_dec_info cenv.ce_struct_fields cenv wrapped_return in
       let (result_op, st6) =
         compile_external_call_kwargs cenv addr_op
                                    arg_vals
                                    call_arg_types
                                    args_abi_size method_id_val
                                    return_abi_size min_return_size ret_mem_bytes
                                    is_static value_op gas_op skip_contract_check
                                    has_default default_op return_type default_ty
                                    ret_dec_info st5 in
       if return_type = NoneT then (StackValue ret_ty result_op, st6)
       else (LocatedValue ret_ty (mk_ptr result_op LocMemory), st6)) ∧
  compile_call cfn cenv ret_ty ty (Send has_gas) args default_ret st =
    (case args of
       (addr_e :: val_e :: gas_es) =>
         if LENGTH gas_es = (if has_gas then 1 else 0) then
           let (addr_op, st1) = lower_value cfn cenv (BaseT AddressT) addr_e st in
           let (val_op, st2) = lower_value cfn cenv (BaseT (UintT 256)) val_e st1 in
           (* send(to, value, gas=0): gas defaults to 0, as in Python. *)
           let (gas_op, st2') =
             (case gas_es of
                [gas_e] => lower_value cfn cenv (BaseT (UintT 256)) gas_e st2
              | _ => (Lit 0w, st2)) in
           let (success, st3) = emit_op CALL [gas_op; addr_op; val_op;
                                              Lit 0w; Lit 0w; Lit 0w; Lit 0w] st2' in
           let (_, st4) = emit_void ASSERT [success] st3 in
           (StackValue ret_ty (Lit 0w), st4)
         else let (_, st') = emit_inst INVALID [] [] st in
              (StackValue ret_ty (Lit 0w), st')
     | _ => let (_, st') = emit_inst INVALID [] [] st in
            (StackValue ret_ty (Lit 0w), st')) ∧
  compile_call cfn cenv ret_ty ty (RawCallTarget rcf) args default_ret st =
    (case args of
       (addr_e :: data_e :: kw_es) =>
         (* Python (lower_raw_call): to; data, unwrapped to memory; value= and
            gas= in source order; GAS when there is no gas=; the output
            buffer; the call *)
         let (addr_op, st1) = lower_value cfn cenv (BaseT AddressT) addr_e st in
         let (data, st2) = lower_value cfn cenv (expr_type data_e) data_e st1 in
         let (data_len, st3) = emit_op MLOAD [data] st2 in
         let (data_ptr, st4) = emit_op ADD [data; Lit 32w] st3 in
         let ((value_opt, gas_opt, _), st5) =
           compile_ext_call_kwargs cfn cenv NoneT rcf.rcf_kws kw_es st4 in
         let value_op = (case value_opt of SOME v => v | NONE => Lit 0w) in
         let (gas_op, st6) =
           (case gas_opt of SOME g => (g, st5) | NONE => emit_op GAS [] st5) in
         let call_ty = if rcf.rcf_is_delegate then DelegateCall
                       else if rcf.rcf_is_static then StaticCall
                       else RegularCall in
         let ((out_val, out_ptr), st7) =
           compile_raw_call_outbuf rcf.rcf_max_outsize st6 in
         let (result_op, st8) = compile_raw_call_finish addr_op data_ptr data_len
           gas_op value_op call_ty rcf.rcf_max_outsize rcf.rcf_revert_on_failure
           out_val out_ptr st7 in
         if rcf.rcf_max_outsize = 0 then (StackValue ret_ty result_op, st8)
         else (LocatedValue ret_ty (mk_ptr result_op LocMemory), st8)
     | _ => let (_, st') = emit_inst INVALID [] [] st in
            (StackValue ret_ty (Lit 0w), st')) ∧
  compile_call cfn cenv ret_ty ty (RawCallCalldataTarget rcf) args default_ret st =
    (case args of
       (addr_e :: kw_es) =>
         (* Python (lower_raw_call): to; value= and gas= in source order; GAS
            when there is no gas=; the output buffer; then msg.data is copied
            to memory; the call *)
         let (addr_op, st1) = lower_value cfn cenv (BaseT AddressT) addr_e st in
         let ((value_opt, gas_opt, _), st2) =
           compile_ext_call_kwargs cfn cenv NoneT rcf.rcf_kws kw_es st1 in
         let value_op = (case value_opt of SOME v => v | NONE => Lit 0w) in
         let (gas_op, st3) =
           (case gas_opt of SOME g => (g, st2) | NONE => emit_op GAS [] st2) in
         let call_ty = if rcf.rcf_is_delegate then DelegateCall
                       else if rcf.rcf_is_static then StaticCall
                       else RegularCall in
         let ((out_val, out_ptr), st4) =
           compile_raw_call_outbuf rcf.rcf_max_outsize st3 in
         let ((data_ptr, data_len), st5) = compile_msg_data_to_memory st4 in
         let (result_op, st6) = compile_raw_call_finish addr_op data_ptr data_len
           gas_op value_op call_ty rcf.rcf_max_outsize rcf.rcf_revert_on_failure
           out_val out_ptr st5 in
         if rcf.rcf_max_outsize = 0 then (StackValue ret_ty result_op, st6)
         else (LocatedValue ret_ty (mk_ptr result_op LocMemory), st6)
     | _ => let (_, st') = emit_inst INVALID [] [] st in
            (StackValue ret_ty (Lit 0w), st')) ∧
  compile_call cfn cenv ret_ty ty RawLog args default_ret st =
    (case args of
       [topics_e; data_e] =>
         let topic_es = raw_log_topic_exprs topics_e in
         let (topic_ops, st1) = compile_multi_exprs cfn cenv topic_es st in
         let n = LENGTH topic_ops in
         if expr_type data_e = BaseT (BytesT (Fixed 32)) then
           let (tmp, st2) = compile_alloc_buffer 32 st1 in
           let (v, st3) = lower_value cfn cenv (expr_type data_e) data_e st2 in
           let (_, st4) = emit_void MSTORE [tmp.buf_operand; v] st3 in
           let (_, st5) = emit_inst LOG
             (Lit (n2w n) :: REVERSE topic_ops ++ [Lit 32w; tmp.buf_operand]) [] st4 in
           (StackValue ret_ty (Lit 0w), st5)
         else
           let (data, st2) = lower_value cfn cenv (expr_type data_e) data_e st1 in
           let (data_len, st3) = emit_op MLOAD [data] st2 in
           let (data_ptr, st4) = emit_op ADD [data; Lit 32w] st3 in
           let (_, st5) = emit_inst LOG
             (Lit (n2w n) :: REVERSE topic_ops ++ [data_len; data_ptr]) [] st4 in
           (StackValue ret_ty (Lit 0w), st5)
     | _ => let (_, st') = emit_inst INVALID [] [] st in
            (StackValue ret_ty (Lit 0w), st')) ∧
  compile_call cfn cenv ret_ty ty RawRevert args default_ret st =
    (case args of
       [data_e] =>
         let (data, st1) = lower_value cfn cenv (expr_type data_e) data_e st in
         let (_, st2) = compile_raw_revert data st1 in
         (StackValue ret_ty (Lit 0w), st2)
     | _ => let (_, st') = emit_inst INVALID [] [] st in
            (StackValue ret_ty (Lit 0w), st')) ∧
  compile_call cfn cenv ret_ty ty SelfDestructTarget args default_ret st =
    (case args of
       [to_e] =>
         let (to_op, st1) = lower_value cfn cenv (BaseT AddressT) to_e st in
         let (_, st2) = compile_selfdestruct to_op st1 in
         (StackValue ret_ty (Lit 0w), st2)
     | _ => let (_, st') = emit_inst INVALID [] [] st in
            (StackValue ret_ty (Lit 0w), st')) ∧
  compile_call cfn cenv ret_ty ty (CreateTarget ck has_salt rof _) args default_ret st =
    as_stack_val ret_ty (compile_create_call cfn cenv ck has_salt rof args st)
End

(* ===== Builtin Dispatch Helpers ===== *)

(* Pattern predicates to avoid nested case on expr/type in dispatchers.
   HOL4's mk_functional expands nested case into pattern clauses,
   causing pattern completion explosion. Using if/then avoids this. *)
Definition is_msg_data_def:
  is_msg_data (Attribute _ (Name _ "msg") "data") = T ∧
  is_msg_data _ = F
End

(* The bytes of a literal method_id signature, which Vyper folds. *)
Definition method_id_literal_def:
  method_id_literal (Literal _ (StringL s)) = SOME (MAP (n2w o ORD) s) ∧
  method_id_literal (Literal _ (BytesL bs)) = SOME bs ∧
  method_id_literal _ = NONE
End

(* self.code and <addr>.code, as the frontend translates them. *)
Definition is_self_code_def:
  is_self_code (Builtin _ (Acc Code) [Builtin _ (Env SelfAddr) []]) = T ∧
  is_self_code _ = F
End

Definition is_extcode_def:
  is_extcode (Builtin _ (Acc Code) [_]) = T ∧
  is_extcode _ = F
End

Definition extcode_addr_expr_def:
  extcode_addr_expr (Builtin _ (Acc Code) [addr_e]) = addr_e ∧
  extcode_addr_expr _ = Literal ARB (IntL 0)
End

(* Invert helper: avoids nested case on type in dispatcher.
   FlagT: XOR with member mask. Other: bitwise NOT.
   NOTE: Python only allows ~ on uint256, bytes32, FlagT.
   The catch-all relies on the Vyper type checker to prevent
   ~ on signed types where NOT has surprising semantics. *)
(* Store a list of word operands sequentially at 32-byte intervals.
   Used to stage ctor args into a tuple buffer for ABI encoding. *)
Definition compile_store_words_def:
  compile_store_words buf_op ([] : operand list) offset = return () ∧
  compile_store_words buf_op (v::vs) offset =
    do dst <- (if offset = (0:num) then return buf_op
               else emit_op ADD [buf_op; Lit (n2w offset)]);
       emit_void MSTORE [dst; v];
       compile_store_words buf_op vs (offset + 32)
    od
End

Definition compile_invert_def:
  compile_invert v (FlagT flag_nsid) cenv =
    (let n_members = cenv.ce_flag_n_members (nsid_to_string flag_nsid) in
     let mask = (2 ** n_members) - 1 in
     emit_op XOR [v; Lit (n2w mask)]) ∧
  compile_invert v _ cenv = emit_op NOT [v]
End

(* Acc accessor dispatch: avoids nested case on addr_accessor in dispatcher.
   All accessors need the address VALUE (unwrapped). Returns (operand # state).
   Caller wraps with as_stack_val.
   NOTE: Python (post-#4869) always emits BALANCE(addr)/EXTCODESIZE(addr).
   The self.balance→SELFBALANCE fold is now an IR optimization pass
   (AlgebraicOptimizationPass), not done in the frontend. *)
Definition compile_acc_def:
  compile_acc cfn cenv addr_e Balance st =
    (let (addr_op, st1) = lower_value cfn cenv (BaseT AddressT) addr_e st in
     emit_op BALANCE [addr_op] st1) ∧
  compile_acc cfn cenv addr_e Codesize st =
    (if is_self_addr addr_e then emit_op CODESIZE [] st
     else let (addr_op, st1) = lower_value cfn cenv (BaseT AddressT) addr_e st in
          emit_op EXTCODESIZE [addr_op] st1) ∧
  compile_acc cfn cenv addr_e Codehash st =
    (let (addr_op, st1) = lower_value cfn cenv (BaseT AddressT) addr_e st in
     emit_op EXTCODEHASH [addr_op] st1) ∧
  compile_acc cfn cenv addr_e IsContract st =
    (let (addr_op, st1) = lower_value cfn cenv (BaseT AddressT) addr_e st in
     let (cs_op, st2) = emit_op EXTCODESIZE [addr_op] st1 in
     emit_op GT [cs_op; Lit 0w] st2) ∧
  compile_acc cfn cenv addr_e Address st =
    lower_value cfn cenv (BaseT AddressT) addr_e st ∧
  compile_acc cfn cenv addr_e Code st =
    let (_, st') = emit_inst INVALID [] [] st in
    (Lit 0w, st')
End


(* ===== VyperValue Unwrap ===== *)

(* Non-recursive fast paths for modular builtins whose arguments are names.
   These are definitionally equivalent to lower_value compile_expr on Name,
   while avoiding the mutual-recursion relation during concrete evaluation. *)
Definition compile_addmod_names_def:
  compile_addmod_names cenv ret_ty aty a bty b mty m st =
    (let (av,st1) = compile_name_vv cenv aty a st in
     let (va,st2) = unwrap_value cenv av st1 in
     let (bv,st3) = compile_name_vv cenv bty b st2 in
     let (vb,st4) = unwrap_value cenv bv st3 in
     let (mv,st5) = compile_name_vv cenv mty m st4 in
     let (vm,st6) = unwrap_value cenv mv st5 in
     as_stack_val ret_ty (compile_addmod va vb vm st6))
End

Definition compile_mulmod_names_def:
  compile_mulmod_names cenv ret_ty aty a bty b mty m st =
    (let (av,st1) = compile_name_vv cenv aty a st in
     let (va,st2) = unwrap_value cenv av st1 in
     let (bv,st3) = compile_name_vv cenv bty b st2 in
     let (vb,st4) = unwrap_value cenv bv st3 in
     let (mv,st5) = compile_name_vv cenv mty m st4 in
     let (vm,st6) = unwrap_value cenv mv st5 in
     as_stack_val ret_ty (compile_mulmod va vb vm st6))
End

Definition compile_powmod256_names_def:
  compile_powmod256_names cenv ret_ty aty a bty b st =
    (let (av,st1) = compile_name_vv cenv aty a st in
     let (va,st2) = unwrap_value cenv av st1 in
     let (bv,st3) = compile_name_vv cenv bty b st2 in
     let (vb,st4) = unwrap_value cenv bv st3 in
     as_stack_val ret_ty (compile_pow_mod256 va vb st4))
End

(* ===== Expression Compiler ===== *)

(* compile_expr + dispatchers: 3-function mutual recursion.
   Returns vyper_value: StackValue for computed values, LocatedValue for pointers.
   Consumers use lower_value (= compile_expr + unwrap_value) when they need
   the loaded value, compile_expr directly when they need location info.
   Nested case expressions extracted to helpers (compile_invert, compile_acc,
   is_msg_data, is_self_code, is_extcode) to reduce pattern completion. *)
(* Open bodies preserve the original compiler operations. The total recursive
   interface below supplies structurally restricted callbacks, so an opaque
   helper can never demand a recursive call on unrelated AST inputs. *)
Definition compile_expr_body_def:
  compile_expr_body compile_expr compile_builtin_dispatch compile_type_builtin_dispatch
    cenv ty e st =
    (let ret_ty = expr_type e in
     case e of
     Literal _ l => compile_literal_vv ret_ty l st
   | Name _ id => compile_name_vv cenv ret_ty id st
   | IfExp _ cond_e then_e else_e =>
       (let (cond_op, st1) = lower_value compile_expr cenv
                               (BaseT BoolT) cond_e st in
        let (result_var, st2) = fresh_var st1 in
        let (then_lbl, st3) = fresh_label "then" st2 in
        let (else_lbl, st4) = fresh_label "else" st3 in
        let (exit_lbl, st5) = fresh_label "exit" st4 in
        let (_, st6) = emit_inst JNZ [cond_op; Label then_lbl; Label else_lbl] [] st5 in
        let (_, st7) = new_block then_lbl st6 in
        let (then_vv, st7a) = compile_expr cenv ty then_e st7 in
        let (then_op, st8) = compile_ifexp_arm cenv ret_ty
                               (lowered_value_type cenv then_e) then_vv st7a in
        let (_, st9) = emit_inst ASSIGN [then_op] [result_var] st8 in
        (* Python merges the arms' references once both are lowered, adding
           the then edge's assigns to the then arm's finished block.  They
           are emitted here, before the else arm, whose references are read
           from its syntax (static_refs). *)
        let then_refs = ifexp_arm_refs cenv ret_ty
                          (lowered_value_type cenv then_e) then_vv in
        let else_static = (if static_arm_keeps cenv ret_ty else_e
                           then static_refs cenv else_e else []) in
        let n = MAX (LENGTH then_refs) (LENGTH else_static) in
        let (merge_vars, st9a) =
          merge_then_edge (pad_refs (Lit 0w) n then_refs)
            (pad_refs (SOME (Lit 0w)) n else_static) st9 in
        let (_, st10) = emit_inst JMP [Label exit_lbl] [] st9a in
        let (_, st11) = new_block else_lbl st10 in
        let (else_vv, st11a) = compile_expr cenv ty else_e st11 in
        let (else_op, st12) = compile_ifexp_arm cenv ret_ty
                                (lowered_value_type cenv else_e) else_vv st11a in
        let (_, st13) = emit_inst ASSIGN [else_op] [result_var] st12 in
        let else_refs = ifexp_arm_refs cenv ret_ty
                          (lowered_value_type cenv else_e) else_vv in
        let (_, st13a) = merge_else_edge merge_vars (pad_refs (Lit 0w) n else_refs) st13 in
        let (_, st14) = emit_inst JMP [Label exit_lbl] [] st13a in
        let (_, st15) = new_block exit_lbl st14 in
        (* A non-word result is the PHI of two memory pointers, each laid
           out at the result type (compile_ifexp_arm), so it is a memory
           pointer value, as in Python's lower_IfExp
           (vyper/codegen_venom/expr.py): an aggregate ternary assigned to a
           local is then copied through a temporary like any memory value. *)
        if is_word_type ret_ty then (StackValue ret_ty (Var result_var), st15)
        else (LocatedValue ret_ty
                ((mk_ptr (Var result_var) LocMemory) with
                   ptr_refs := merged_refs (pad_refs (Lit 0w) n then_refs) merge_vars),
              st15))
   | Builtin _ AddMod [Name aty a; Name bty b; Name mty m] =>
       compile_addmod_names cenv ret_ty aty a bty b mty m st
   | Builtin _ MulMod [Name aty a; Name bty b; Name mty m] =>
       compile_mulmod_names cenv ret_ty aty a bty b mty m st
   | Builtin _ PowMod256 [Name aty a; Name bty b] =>
       compile_powmod256_names cenv ret_ty aty a bty b st
   | Builtin _ bi args =>
       compile_builtin_dispatch cenv ret_ty ty bi args st
   | TypeBuiltin _ tb tbt_ret_ty args =>
       compile_type_builtin_dispatch cenv ret_ty ty tb tbt_ret_ty args st
   | Subscript _ base_e idx_e =>
       compile_subscript compile_expr cenv ret_ty ty base_e idx_e st
   | Attribute _ base_e fld_name =>
       compile_attribute compile_expr cenv ret_ty ty base_e fld_name st
   | StructLit _ name fields =>
       (* The field layout comes from the literal's own struct, not the
          caller's ty.  Mirrors Python: expr.py _lower_struct_constructor
          (struct_t = func_t.typedef). *)
       (let struct_name = nsid_to_string name in
        let fld_info = get_struct_fields cenv.ce_struct_fields struct_name in
        let total_size = SUM (MAP (SND o SND) fld_info) in
                let (buf_alloc, st2) = compile_alloc_buffer total_size st in
                let buf = buf_alloc.buf_operand in
        let (_, st3) =
          compile_struct_lit compile_expr cenv (StructT name) fields buf 0 st2 in
        (LocatedValue ret_ty (base_ptr buf_alloc), st3))
   | FlagMember _ flag_nsid mem_name =>
       (let flag_name = nsid_to_string flag_nsid in
        let flag_id = cenv.ce_flag_member_id flag_name mem_name in
        (StackValue ret_ty (Lit (n2w (2 ** flag_id))), st))
   | TopLevelName _ nsid =>
       (case FLOOKUP cenv.ce_module_vars nsid of
          SOME (StorageLoc slot) =>
            (LocatedValue ret_ty (mk_ptr (Lit slot) LocStorage), st)
        | SOME (TransientLoc slot) =>
            (LocatedValue ret_ty (mk_ptr (Lit slot) LocTransient), st)
        | SOME (ImmutableLoc offset) =>
            (LocatedValue ret_ty (mk_ptr (Lit (n2w offset)) LocCode), st)
        | _ => let (_, st') = emit_inst INVALID [] [] st in
               (StackValue ret_ty (Lit 0w), st'))
   | Call _ target args default_ret =>
       compile_call compile_expr cenv ret_ty ty target args default_ret st
   | Pop _ target =>
       (* The array is the target's place: its pointer, location and type,
          for any target, as for an assignment.  Returns LocatedValue with
          the element's location; unwrap_value handles loading.
          Mirrors Python: expr.py _lower_dynarray_pop (darray_vv, its
          location, darray_typ.value_type) *)
       (let ((target_op, loc_opt, pt_opt), st1) =
          compile_get_target_ptr compile_expr cenv target st in
        let loc = (case loc_opt of SOME l => l | NONE => LocMemory) in
        let ws = word_scale loc in
        let elem_ty = (case pt_opt of
            SOME (ValPT (ArrayT t _)) => t
          | _ => BaseT (IntT 256)) in
        let elem_size = elem_size_in_location cenv loc elem_ty in
        let (elem_ptr, st2) =
          compile_dynarray_pop target_op ws elem_size
            cenv.ce_is_ctor cenv.ce_imm_alloca loc st1 in
        (LocatedValue ret_ty (mk_ptr elem_ptr loc), st2)))
End

(* The operands of an and/or chain of SUC n operands, read back from the
   nested IfExp the frontend builds (boolop_and / boolop_or).  A level not of
   the chain's shape ends the chain, so the code still computes the argument's
   value whatever it is; the count stops a ternary written as the last operand
   from being read as more of the chain. *)
Definition bool_chain_operands_def:
  bool_chain_operands is_and (SUC n) (IfExp ty c x y) =
    (if is_and /\ y = Literal (BaseT BoolT) (BoolL F) then
       c :: bool_chain_operands is_and n x
     else if ~is_and /\ x = Literal (BaseT BoolT) (BoolL T) then
       c :: bool_chain_operands is_and n y
     else [IfExp ty c x y]) /\
  bool_chain_operands is_and _ e = [e]
End

(* An and/or chain's operands, each tested in turn with a jump to a block
   that sets the result and leaves; the last one is the result.
   Mirrors Python: expr.py lower_BoolOp, block for block. *)
Definition compile_bool_chain_ops_def:
  compile_bool_chain_ops cfn cenv is_and result exit_lbl [] = return () /\
  compile_bool_chain_ops cfn cenv is_and result exit_lbl [e] =
    do v <- lower_value cfn cenv (BaseT BoolT) e;
       emit_inst ASSIGN [v] [result];
       emit_inst JMP [Label exit_lbl] []
    od /\
  compile_bool_chain_ops cfn cenv is_and result exit_lbl (e::es) =
    do c <- lower_value cfn cenv (BaseT BoolT) e;
       lbls <- (if is_and then
                  do next_lbl <- fresh_label "and_next";
                     short_lbl <- fresh_label "and_false";
                     return (next_lbl, short_lbl)
                  od
                else
                  do short_lbl <- fresh_label "or_true";
                     next_lbl <- fresh_label "or_next";
                     return (next_lbl, short_lbl)
                  od);
       emit_inst JNZ (if is_and then [c; Label (FST lbls); Label (SND lbls)]
                      else [c; Label (SND lbls); Label (FST lbls)]) [];
       new_block (SND lbls);
       emit_inst ASSIGN [Lit (if is_and then 0w else 1w)] [result];
       emit_inst JMP [Label exit_lbl] [];
       new_block (FST lbls);
       compile_bool_chain_ops cfn cenv is_and result exit_lbl es
    od
End

Definition compile_builtin_dispatch_body_def:
  compile_builtin_dispatch_body compile_expr cenv ret_ty ty bi args st =
    (case bi of
       Bop op =>
         (let e1 = HD args in let e2 = HD (TL args) in
          (* Use operand type for bounds, not threading ty.
             Python: node.left._metadata["type"] *)
          let op_ty = expr_type e1 in
          let rhs_ty = expr_type e2 in
          (* Array membership: In/NotIn on arrays.
             List literals: unroll to equality chain.
             Variable arrays: loop with early break.
             Flag types: use bitwise AND (handled by compile_compare below).
             Mirrors Python: expr.py lower_Compare In/NotIn dispatch *)
          if (op = In ∨ op = NotIn) ∧ is_ArrayT rhs_ty then
            let is_in = (op = In) in
            let (needle, st1) = lower_value compile_expr cenv op_ty e1 st in
            case e2 of
              Builtin _ (MakeArray _ _) elems =>
                (let (elem_ops, st2) =
                   compile_multi_exprs compile_expr cenv elems st1 in
                 if is_in then as_stack_val ret_ty (compile_list_membership_in needle elem_ops st2)
                 else as_stack_val ret_ty (compile_list_membership_notin needle elem_ops st2))
            | _ =>
                (* Variable array: lower to pointer, then delegate to helper *)
                let (arr_vv, st2) = compile_expr cenv rhs_ty e2 st1 in
                as_stack_val ret_ty
                  (compile_var_array_membership cenv needle arr_vv rhs_ty is_in st2)
          else if is_bytestring_type op_ty ∧ (op = Eq ∨ op = NotEq) then
            (* Finish hashing the left operand before lowering the right.
               Literals need neither materialisation nor runtime SHA3. *)
            let (h1, st2) =
              (case bytestring_literal_hash e1 of
                 SOME h => (Lit h, st)
               | NONE => let (m1, st1) = lower_value compile_expr cenv op_ty e1 st in
                         compile_bytestring_hash m1 st1) in
            let (h2, st4) =
              (case bytestring_literal_hash e2 of
                 SOME h => (Lit h, st2)
               | NONE => let (m2, st3) = lower_value compile_expr cenv op_ty e2 st2 in
                         compile_bytestring_hash m2 st3) in
            if op = Eq then as_stack_val ret_ty (emit_op EQ [h1; h2] st4)
            else
              let (eq_result, st5) = emit_op EQ [h1; h2] st4 in
              as_stack_val ret_ty (emit_op ISZERO [eq_result] st5)
          else
          let (v1, st1) = lower_value compile_expr cenv op_ty e1 st in
          let (v2, st2) = lower_value compile_expr cenv op_ty e2 st1 in
          as_stack_val ret_ty
            (compile_binop op v1 v2 op_ty
               (if op = Exp then expr_int_literal e1 else NONE)
               (if op = Exp then expr_int_literal e2 else NONE) st2))
     | Not =>
         (let e1 = HD args in
          let e_ty = expr_type e1 in
          let (v, st1) = lower_value compile_expr cenv e_ty e1 st in
          (* Not is overloaded: ISZERO for booleans, bitwise NOT/XOR otherwise.
             Mirrors interpreter evaluate_builtin Not cases. *)
          if e_ty = BaseT BoolT then
            as_stack_val ret_ty (emit_op ISZERO [v] st1)
          else
            as_stack_val ret_ty (compile_invert v e_ty cenv st1))
     | Neg =>
         (let e1 = HD args in
          let neg_ty = expr_type e1 in
          let (v, st1) = lower_value compile_expr cenv neg_ty e1 st in
          as_stack_val ret_ty (compile_neg v neg_ty st1))
     | Abs =>
         (let e1 = HD args in
          let (v, st1) = lower_value compile_expr cenv ty e1 st in
          as_stack_val ret_ty (compile_builtin_abs v st1))
     | Env item => as_stack_val ret_ty (compile_env_var item st)
     | Acc item =>
         (let e1 = HD args in
          as_stack_val ret_ty (compile_acc compile_expr cenv e1 item st))
     | Keccak256 =>
         (let e1 = HD args in
          let arg_ty = expr_type e1 in
          if is_bytestring_type arg_ty then
            let (mem_ptr, st1) = lower_value compile_expr cenv arg_ty e1 st in
            as_stack_val ret_ty (compile_keccak256_bytes mem_ptr st1)
          else case arg_ty of
            BaseT (BytesT (Fixed m)) =>
              let (v, st1) = lower_value compile_expr cenv arg_ty e1 st in
              as_stack_val ret_ty (compile_keccak256_bytesm v m st1)
          | _ =>
              let (v, st1) = lower_value compile_expr cenv arg_ty e1 st in
              as_stack_val ret_ty (compile_keccak256_word v st1))
     | Sha256 =>
         (let e1 = HD args in
          let arg_ty = expr_type e1 in
          if is_bytestring_type arg_ty then
            let (mem_ptr, st1) = lower_value compile_expr cenv arg_ty e1 st in
            as_stack_val ret_ty (compile_sha256_bytes mem_ptr st1)
          else case arg_ty of
            BaseT (BytesT (Fixed m)) =>
              let (v, st1) = lower_value compile_expr cenv arg_ty e1 st in
              as_stack_val ret_ty (compile_sha256_bytesm v m st1)
          | _ =>
              let (v, st1) = lower_value compile_expr cenv arg_ty e1 st in
              as_stack_val ret_ty (compile_sha256_word v st1))
     | CalldataLen =>
         as_stack_val ret_ty (compile_builtin_calldatasize st)
     | CalldataSlice n =>
         (let start_e = HD args in
          let (start_op, st1) = lower_value compile_expr cenv
                                  (expr_type start_e) start_e st in
          as_ptr_val ret_ty LocMemory
            (compile_slice_calldata start_op (Lit (n2w n))
               (type_memory_bytes cenv ret_ty) st1))
     | Len =>
         (let e1 = HD args in
          (* Len needs the raw ptr to read length word *)
            let (vv, st1) = compile_expr cenv ty e1 st in
            let v = vv_operand vv in
            let loc = (case vv_location vv of
                         SOME l => l | NONE => LocMemory) in
            as_stack_val ret_ty (compile_builtin_len cenv.ce_is_ctor cenv.ce_imm_alloca v loc st1))
     | BlockHash =>
         (let e1 = HD args in
          let (v, st1) = lower_value compile_expr cenv ty e1 st in
          as_stack_val ret_ty (compile_blockhash v st1))
     | BlobHash =>
         (let e1 = HD args in
          let (v, st1) = lower_value compile_expr cenv ty e1 st in
          as_stack_val ret_ty (compile_blobhash v st1))
     | AddMod =>
         (let a = HD args in let b = EL 1 args in let c = EL 2 args in
          let (va, st1) = lower_value compile_expr cenv ty a st in
          let (vb, st2) = lower_value compile_expr cenv ty b st1 in
          let (vc, st3) = lower_value compile_expr cenv ty c st2 in
          as_stack_val ret_ty (compile_addmod va vb vc st3))
     | MulMod =>
         (let a = HD args in let b = EL 1 args in let c = EL 2 args in
          let (va, st1) = lower_value compile_expr cenv ty a st in
          let (vb, st2) = lower_value compile_expr cenv ty b st1 in
          let (vc, st3) = lower_value compile_expr cenv ty c st2 in
          as_stack_val ret_ty (compile_mulmod va vb vc st3))
     | Ceil =>
         (let e1 = HD args in
          let (v, st1) = lower_value compile_expr cenv ty e1 st in
          as_stack_val ret_ty (compile_ceil v 10000000000 st1))
     | Floor =>
         (let e1 = HD args in
          let (v, st1) = lower_value compile_expr cenv ty e1 st in
          as_stack_val ret_ty (compile_floor v 10000000000 st1))
     | PowMod256 =>
         (let e1 = HD args in let e2 = EL 1 args in
          let (v1, st1) = lower_value compile_expr cenv ty e1 st in
          let (v2, st2) = lower_value compile_expr cenv ty e2 st1 in
          as_stack_val ret_ty (compile_pow_mod256 v1 v2 st2))
     | NamedConst =>
         (* A named constant lowers as its value: a word as is, anything else
            held in memory. An array is materialised there (Python's
            lower_List), so the membership arm above loops over it, as
            Python's lower_Compare does for a name. *)
         (let (op0, st1) = lower_value compile_expr cenv ty (HD args) st in
          let op = (case op0 of Label _ => Lit 0w | _ => op0) in
          if is_word_type ret_ty then as_stack_val ret_ty (op, st1)
          else as_ptr_val ret_ty LocMemory (op, st1))
     | BoolChain is_and n =>
         (let (result, st1) = fresh_var st in
          let (exit_lbl, st2) = fresh_label "bool_exit" st1 in
          let (_, st3) = compile_bool_chain_ops compile_expr cenv is_and result
                           exit_lbl (bool_chain_operands is_and (n - 1) (HD args))
                           st2 in
          let (_, st4) = new_block exit_lbl st3 in
          (StackValue ret_ty (Var result), st4))
     | ECRecover =>
         (let e_hash = HD args in let e_v = EL 1 args in
          let e_r = EL 2 args in let e_s = EL 3 args in
          let (vh, st1) = lower_value compile_expr cenv ty e_hash st in
          let (vv, st2) = lower_value compile_expr cenv ty e_v st1 in
          let (vr, st3) = lower_value compile_expr cenv ty e_r st2 in
          let (vs', st4) = lower_value compile_expr cenv ty e_s st3 in
          as_stack_val ret_ty (compile_ecrecover vh vv vr vs' st4))
     | ECAdd =>
         (let e_p1 = HD args in let e_p2 = EL 1 args in
          let p1_ty = expr_type e_p1 in let p2_ty = expr_type e_p2 in
          let (p1_vv, st1) = compile_expr cenv p1_ty e_p1 st in
          let (p1, st1a) = unwrap_value cenv p1_vv st1 in
          let (p2_vv, st2) = compile_expr cenv p2_ty e_p2 st1a in
          let (p2, st2a) = unwrap_value cenv p2_vv st2 in
          as_stack_val ret_ty (compile_ecadd_points p1 p2 st2a))
     | ECMul =>
         (let e_p = HD args in let e_s = EL 1 args in
          let p_ty = expr_type e_p in
          let (p_vv, st1) = compile_expr cenv p_ty e_p st in
          let (p, st1a) = unwrap_value cenv p_vv st1 in
          let (s, st2) = lower_value compile_expr cenv (BaseT (UintT 256)) e_s st1a in
          as_stack_val ret_ty (compile_ecmul_point p s st2))
     | Concat max_len =>
         (let arg_infos = MAP (λe.
            let ety = expr_type e in
            if is_bytestring_type ety then (T, 0:num)
            else case ety of
              BaseT (BytesT (Fixed m)) => (F, m)
            | _ => (F, 32:num)) args in
          let alloc_size = concat_alloc_size (MAP expr_type args) in
                    let (buf_op_alloc, st2) = compile_alloc_buffer alloc_size st in
                    let buf_op = buf_op_alloc.buf_operand in
          let (data_ptr, st3) = emit_op ADD [buf_op; Lit 32w] st2 in
          let (off_alloc, st3a) = compile_alloc_buffer 64 st3 in
          let off_ptr = off_alloc.buf_operand in
          let (_, st3b) = emit_void MSTORE [off_ptr; Lit 0w] st3a in
          let (_, st4a) = compile_concat compile_expr cenv args
                                      data_ptr arg_infos off_ptr st3b in
          let (final_offset, st4) = emit_op MLOAD [off_ptr] st4a in
          let (_, st5) = emit_void MSTORE [buf_op; final_offset] st4 in
          (LocatedValue ret_ty (base_ptr buf_op_alloc), st5))
     | Slice max_len =>
         (let src_e = HD args in let start_e = EL 1 args in let len_e = EL 2 args in
          let out_size = type_memory_bytes cenv ret_ty in
          if is_self_code src_e then
            (let (start_op, st1) = lower_value compile_expr cenv ty start_e st in
             let (len_op, st2) = lower_value compile_expr cenv ty len_e st1 in
             as_ptr_val ret_ty LocMemory (compile_slice_code start_op len_op out_size st2))
          else if is_extcode src_e then
            (let (start_op, st1) = lower_value compile_expr cenv ty start_e st in
             let (len_op, st2) = lower_value compile_expr cenv ty len_e st1 in
             let addr_e = extcode_addr_expr src_e in
             let (addr_op, st3) = lower_value compile_expr cenv ty addr_e st2 in
             as_ptr_val ret_ty LocMemory
               (compile_slice_extcode addr_op start_op len_op out_size st3))
          else
            let src_ty = expr_type src_e in
            (* lower_value handles ensure_in_memory for bytestrings *)
            (let (src_op, st1) = lower_value compile_expr cenv src_ty src_e st in
             if is_bytestring_type src_ty then
               let ((src_len, src_data), st2) = compile_bytestring_src src_op st1 in
               let (start_op, st3) = lower_value compile_expr cenv ty start_e st2 in
               let (len_op, st4) = lower_value compile_expr cenv ty len_e st3 in
               as_ptr_val ret_ty LocMemory
                 (compile_slice_data src_len src_data start_op len_op out_size st4)
             else
               (* bytesM: a 32-byte scratch copy and the literal length m *)
               let (tmp_alloc, st2) = compile_alloc_buffer 32 st1 in
               let tmp = tmp_alloc.buf_operand in
               let (_, st3) = emit_void MSTORE [tmp; src_op] st2 in
               let (start_op, st4) = lower_value compile_expr cenv ty start_e st3 in
               let (len_op, st5) = lower_value compile_expr cenv ty len_e st4 in
               as_ptr_val ret_ty LocMemory
                 (compile_slice_data (Lit (n2w (fixed_bytes_size src_ty))) tmp
                    start_op len_op out_size st5)))
     | Uint2Str max_len =>
         (let e1 = HD args in
          let (v, st1) = lower_value compile_expr cenv ty e1 st in
          as_ptr_val ret_ty LocMemory
            (compile_uint2str v max_len (type_memory_bytes cenv ret_ty) st1))
     | AsWeiValue denom =>
         (let e1 = HD args in
          let arg_ty = expr_type e1 in
          let (v, st1) = lower_value compile_expr cenv arg_ty e1 st in
          let multiplier = denomination_multiplier denom in
          if is_decimal_type arg_ty then
            as_stack_val ret_ty (compile_as_wei_value_decimal v multiplier (decimal_divisor arg_ty) st1)
          else
            as_stack_val ret_ty (compile_as_wei_value_int v multiplier (is_signed_type arg_ty) st1))
     | MethodId =>
         (* A literal signature lowers to the literal Vyper folds it to:
            Bytes[4] by default, bytes4 for output_type=bytes4
            (vyper/builtins/functions.py MethodID._try_fold). *)
         (let e1 = HD args in
          case method_id_literal e1 of
            SOME bs =>
              compile_literal_vv ret_ty (BytesL (TAKE 4 (Keccak_256_w64 bs))) st
          | NONE =>
              let arg_ty = expr_type e1 in
              let (v, st1) = lower_value compile_expr cenv arg_ty e1 st in
              if ret_ty = BaseT (BytesT (Fixed 4)) then
                as_stack_val ret_ty (compile_method_id_runtime arg_ty v T st1)
              else
                as_ptr_val ret_ty LocMemory (compile_method_id_runtime arg_ty v F st1))
     | MakeArray elem_ty_opt bnd =>
         (case elem_ty_opt of
            NONE =>
              let m_tys = tuple_literal_types ret_ty args in
              let total_size = SUM (MAP (type_memory_bytes cenv) m_tys) in
              let (buf_op_alloc, st2) = compile_alloc_buffer total_size st in
              let buf_op = buf_op_alloc.buf_operand in
              as_ptr_val ret_ty LocMemory
                (compile_make_tuple compile_expr cenv args m_tys buf_op 0 st2)
          | SOME elem_ty =>
              let elem_sz = type_memory_bytes cenv elem_ty in
              let has_lw = (case bnd of Dynamic _ => T | _ => F) in
              (* Reserve the declared capacity, including for an empty list. *)
              let total_size = type_memory_bytes cenv ret_ty in
              let (buf_op_alloc, st2) = compile_alloc_buffer total_size st in
              let buf_op = buf_op_alloc.buf_operand in
              as_ptr_val ret_ty LocMemory
                (compile_make_array compile_expr cenv args elem_ty elem_sz has_lw
                   buf_op st2))
     (* Chain interaction builtins (raw_call, raw_log, selfdestruct, create)
        are handled via call_target, not builtin - see Call cases *))
End

Definition compile_type_builtin_dispatch_body_def:
  compile_type_builtin_dispatch_body compile_expr cenv vv_ty ty tb ret_ty args st =
    (case tb of
       Convert =>
         (let e1 = HD args in
          let src_ty = expr_type e1 in
          let (src_vv, st0) = compile_expr cenv src_ty e1 st in
          let (v, st1) = unwrap_value cenv src_vv st0 in
          (* A zero-capacity bytestring's buffer is its length word alone, so
             loading its data word would read past it; its value is empty
             and converts to 0. *)
          if is_bytestring_type src_ty ∧ is_word_type ret_ty ∧
             (lowered_value_type cenv e1 = BaseT (BytesT (Dynamic 0)) ∨
              lowered_value_type cenv e1 = BaseT (StringT 0))
          then (StackValue vv_ty (Lit 0w), st1)
          (* Consumers read a bounded bytestring up to its type's size, past
             a smaller source's buffer: copy the value into a buffer of the
             target type (vyperlang/vyper#5338).  Python also copies an
             unbounded source; the frontend has no unbounded bytestring
             type, so that case can't arise. *)
          else if is_bytestring_type src_ty ∧ is_bytestring_type ret_ty ∧
             type_memory_bytes cenv (lowered_value_type cenv e1) <
             type_memory_bytes cenv ret_ty
          then as_ptr_val vv_ty LocMemory (compile_bytestring_widen_copy
                 (type_memory_bytes cenv ret_ty) v
                 (type_memory_bytes cenv (lowered_value_type cenv e1)) st1)
          (* The cast keeps the source's references.
             Mirrors Python: convert.py _bytestring_convert_value *)
          else if is_bytestring_type src_ty ∧ is_bytestring_type ret_ty
          then (let (p, st2) = compile_type_convert v
                                 (mk_convert_op src_ty ret_ty) st1 in
                (LocatedValue vv_ty ((mk_ptr p LocMemory) with
                                       ptr_refs := memory_refs src_vv), st2))
          else
          case ret_ty of
            FlagT flag_nsid =>
              as_stack_val vv_ty (compile_type_convert v
                (ConvToFlag (cenv.ce_flag_n_members (nsid_to_string flag_nsid))) st1)
          | _ => as_stack_val vv_ty (compile_type_convert v
                   (mk_convert_op src_ty ret_ty) st1))
     | Empty =>
         (if is_word_type ret_ty then (StackValue vv_ty (Lit 0w), st)
          else
            let zero_length_only = (is_bytestring_type ret_ty ∨
                  (case ret_ty of ArrayT _ (Dynamic _) => T | _ => F)) in
            let (buf,st') = compile_builtin_empty_complex
                  (type_memory_bytes cenv ret_ty) zero_length_only st in
            (LocatedValue vv_ty (base_ptr buf), st'))
     | MaxValue =>
         (let (_, hi) = type_bounds ret_ty in (StackValue vv_ty (Lit hi), st))
     | MinValue =>
         (let (lo, _) = type_bounds ret_ty in (StackValue vv_ty (Lit lo), st))
     | Epsilon => (StackValue vv_ty (Lit 1w), st)
     | Extract32 =>
         (let src_e = HD args in let offset_e = EL 1 args in
          let (src_mem, st1) = lower_value compile_expr cenv
                                 (expr_type src_e) src_e st in
          let ((src_len, src_data), st2) = compile_bytestring_src src_mem st1 in
          let (off_op, st3) = lower_value compile_expr cenv ty offset_e st2 in
          let (raw, st4) = compile_extract32_load src_len src_data off_op st3 in
          as_stack_val vv_ty (compile_clamp_basetype raw ret_ty st4))
     | AbiEncode ensure method_id =>
         (let method_id_word = OPTION_MAP bytes_method_id_word method_id in
          let arg_tys = MAP (lowered_value_type cenv) args in
          let single = (LENGTH args = 1 ∧ ¬ensure) in
          let enc_ty = if single then HD arg_tys else TupleT arg_tys in
          let maxlen = abi_size_bound cenv.ce_struct_fields enc_ty in
          let (vs, st1) = compile_abi_encode_args compile_expr cenv args st in
          as_ptr_val vv_ty LocMemory
            (lower_abi_encode method_id_word maxlen
              (compile_abi_encode_payload cenv single vs arg_tys) st1))
     | AbiDecode unwrap =>
         (let e1 = HD args in
          let (data_vv, st1) = compile_expr cenv (expr_type e1) e1 st in
          let (data_op, st2) = unwrap_value cenv data_vv st1 in
          let wty = if unwrap /\ needs_external_call_wrap ret_ty then
                      TupleT [ret_ty] else ret_ty in
          let dec_info = type_to_abi_dec_info cenv.ce_struct_fields cenv wty in
          let abi_min = abi_static_size cenv.ce_struct_fields wty in
          let abi_max = abi_size_bound cenv.ce_struct_fields wty in
          let out_size = type_memory_bytes cenv wty in
          as_ptr_val vv_ty LocMemory (lower_abi_decode data_op dec_info abi_min abi_max out_size st2)))
End

Definition compile_expr_raw_def:
  compile_expr cenv ty e st =
    compile_expr_body
      (expr_child_callback (expr_size e + cenv_defaults_size cenv) compile_expr)
      (builtin_child_callback (expr_size e + cenv_defaults_size cenv)
         compile_builtin_dispatch)
      (type_child_callback (expr_size e + cenv_defaults_size cenv)
         compile_type_builtin_dispatch)
      cenv ty e st ∧
  compile_builtin_dispatch cenv ret_ty ty bi args st =
    compile_builtin_dispatch_body
      (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv)
         compile_expr)
      cenv ret_ty ty bi args st ∧
  compile_type_builtin_dispatch cenv vv_ty ty tb ret_ty args st =
    (if F then compile_builtin_dispatch cenv vv_ty ty (Env TimeStamp) [] st else
     compile_type_builtin_dispatch_body
      (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv)
         compile_expr)
      cenv vv_ty ty tb ret_ty args st)
Termination
  WF_REL_TAC `measure (λx.
    case x of
      INL (cenv,ty,e,st) => 2 * (expr_size e + cenv_defaults_size cenv) + 2
    | INR (INL (cenv,ret_ty,ty,bi,args,st)) =>
        2 * (list_size expr_size args + cenv_defaults_size cenv) + 1
    | INR (INR (cenv,vv_ty,ty,tb,ret_ty,args,st)) =>
        2 * (list_size expr_size args + cenv_defaults_size cenv) + 1)` >>
  simp[]
End

(* Normalize the definition API only, never recursive compiler equations as
   simplification rules inside this conversion. Eta-long Defn callbacks would
   make clients' ordinary simp[compile_expr_def] unfold underneath callbacks
   forever. Expose the bodies with eta-contracted, guarded callbacks instead.
   These are closed kernel conversions of the proved definition. *)
val compile_expr_def =
  SIMP_RULE (srw_ss())
    [compile_expr_body_def, compile_builtin_dispatch_body_def,
     compile_type_builtin_dispatch_body_def]
    (CONV_RULE (DEPTH_CONV ETA_CONV) compile_expr_raw_def);
val _ = save_thm ("compile_expr_def", compile_expr_def);
val _ = save_thm ("compile_expr_ind", compile_expr_raw_ind);

(* Public component equations expose the post-projection recursive calls.
   Concrete evaluators use these instead of the internal UNION/RESTRICT
   implementation equations generated by Defn. *)
val [compile_expr_component_eq,
     compile_builtin_dispatch_component_eq,
     compile_type_builtin_dispatch_component_eq] =
  CONJUNCTS compile_expr_def;
val _ = save_thm ("compile_expr_component_eq", compile_expr_component_eq);
val _ = save_thm ("compile_builtin_dispatch_component_eq",
                  compile_builtin_dispatch_component_eq);
val _ = save_thm ("compile_type_builtin_dispatch_component_eq",
                  compile_type_builtin_dispatch_component_eq);


(* Empty construction preserves the value-location boundary. *)
Theorem compile_empty_word_dispatch:
  is_word_type ret_ty ==>
  compile_type_builtin_dispatch_body cfn cenv vv_ty ty Empty ret_ty args st =
    (StackValue vv_ty (Lit 0w), st)
Proof
  simp[compile_type_builtin_dispatch_body_def]
QED

Theorem compile_empty_memory_dispatch:
  ~is_word_type ret_ty ==>
  compile_type_builtin_dispatch_body cfn cenv vv_ty ty Empty ret_ty args st =
    let (buf, st1) = compile_builtin_empty_complex
      (type_memory_bytes cenv ret_ty)
      (is_bytestring_type ret_ty \/
       (case ret_ty of ArrayT _ (Dynamic _) => T | _ => F)) st in
    (LocatedValue vv_ty (base_ptr buf), st1)
Proof
  simp[compile_type_builtin_dispatch_body_def]
QED

Theorem compile_make_array_empty_length:
  MAP (\i. (i.inst_opcode, i.inst_operands))
    (SND (compile_make_array cfn cenv [] elem_ty stride T buf
      (st with cs_current_insts := []))).cs_current_insts =
  [(MSTORE, [buf; Lit 0w])]
Proof
  simp[compile_make_array_def, compile_make_array_elems_def,
       emit_void_def, fresh_id_def, emit_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, mk_inst_def]
QED

Theorem compile_make_array_word_order:
  expr_type e = BaseT BoolT ==>
  MAP (\i. i.inst_opcode)
    (SND (compile_make_array
      (\c t x. comp_return (LocatedValue (BaseT BoolT) (mk_ptr src LocMemory)))
      cenv [e; e] (BaseT BoolT) 32 T buf
      (st with cs_current_insts := []))).cs_current_insts =
  [MSTORE; ADD; MLOAD; MSTORE; ADD; MLOAD; MSTORE]
Proof
  simp[compile_make_array_def, compile_make_array_elems_def,
       unwrap_value_def, mk_ptr_def, is_word_type_def, compile_ptr_load_def,
       compile_store_memory_def, emit_op_def, emit_void_def,
       fresh_id_def, fresh_var_def, emit_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, mk_inst_def]
QED

Theorem compile_make_fixed_array_word_order:
  expr_type e = BaseT BoolT ==>
  MAP (\i. i.inst_opcode)
    (SND (compile_make_array
      (\c t x. comp_return (LocatedValue (BaseT BoolT) (mk_ptr src LocMemory)))
      cenv [e] (BaseT BoolT) 32 F buf
      (st with cs_current_insts := []))).cs_current_insts =
  [ADD; MLOAD; MSTORE]
Proof
  simp[compile_make_array_def, compile_make_array_elems_def,
       unwrap_value_def, mk_ptr_def, is_word_type_def, compile_ptr_load_def,
       compile_store_memory_def, emit_op_def, emit_void_def,
       fresh_id_def, fresh_var_def, emit_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, mk_inst_def]
QED

Theorem compile_make_tuple_word_order:
  expr_type e = BaseT BoolT ==>
  MAP (\i. i.inst_opcode)
    (SND (compile_make_tuple
      (\c t x. comp_return (LocatedValue (BaseT BoolT) (mk_ptr src LocMemory)))
      cenv [e] [BaseT BoolT] buf 0
      (st with cs_current_insts := []))).cs_current_insts =
  [ADD; MLOAD; MSTORE]
Proof
  simp[compile_make_tuple_def, unwrap_value_def, mk_ptr_def,
       is_word_type_def, compile_ptr_load_def, compile_store_memory_def,
       emit_op_def, emit_void_def, fresh_id_def, fresh_var_def, emit_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def, mk_inst_def]
QED

Theorem compile_struct_lit_word_order:
  expr_type e = BaseT BoolT /\
  ALOOKUP (get_struct_fields cenv.ce_struct_fields
    (case ty of StructT n => nsid_to_string n | _ => "")) fname =
    SOME (BaseT BoolT, 32) ==>
  MAP (\i. i.inst_opcode)
    (SND (compile_struct_lit
      (\c t x. comp_return (LocatedValue (BaseT BoolT) (mk_ptr src LocMemory)))
      cenv ty [(fname,e)] buf 0
      (st with cs_current_insts := []))).cs_current_insts =
  [ADD; MLOAD; MSTORE]
Proof
  simp[compile_struct_lit_def, unwrap_value_def, mk_ptr_def,
       is_word_type_def, compile_ptr_load_def, compile_store_memory_def,
       emit_op_def, emit_void_def, fresh_id_def, fresh_var_def, emit_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def, mk_inst_def]
QED

(* A struct literal's lowering doesn't depend on the caller's ty. *)
Theorem compile_expr_struct_lit_ty:
  !cenv ty ann name fields st.
    compile_expr cenv ty (StructLit ann name fields) st =
    compile_expr cenv (StructT name) (StructLit ann name fields) st
Proof
  rpt gen_tac >> ONCE_REWRITE_TAC[compile_expr_raw_def] >>
  simp[compile_expr_body_def]
QED

Theorem compile_make_array_empty_full_capacity:
  MAP (\i. (i.inst_opcode, if i.inst_opcode = ALLOCA then i.inst_operands else []))
    (SND (compile_builtin_dispatch_body cfn cenv
      (ArrayT (BaseT BoolT) (Dynamic 4))
      (ArrayT (BaseT BoolT) (Dynamic 4))
      (MakeArray (SOME (BaseT BoolT)) (Dynamic 4)) []
      (st with cs_current_insts := []))).cs_current_insts =
  [(ALLOCA, [Lit 160w]); (MSTORE, [])]
Proof
  simp[compile_builtin_dispatch_body_def, compile_make_array_def,
       compile_make_array_elems_def, type_memory_bytes_def,
       compile_alloc_buffer_def, as_ptr_val_def,
       emit_op_def, emit_void_def, fresh_id_def, fresh_var_def, emit_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def, mk_inst_def]
QED

(* Unequal aggregate types must enter typed copying, not flat MCOPY. *)
Theorem compile_make_array_typed_tuple_order:
  expr_type e = TupleT [BaseT BoolT; BaseT BoolT] /\
  lowered_value_type cenv e = expr_type e /\
  acyclic_struct_metadata cenv.ce_struct_fields ==>
  MAP (\i. i.inst_opcode)
    (SND (compile_make_array
      (\c t x. comp_return (LocatedValue t (mk_ptr src LocMemory)))
      cenv [e] (TupleT [BaseT BoolT]) 32 F buf
      (st with cs_current_insts := []))).cs_current_insts =
  [ADD; MLOAD; MSTORE]
Proof
  simp[compile_make_array_def, compile_make_array_elems_def,
       unwrap_value_def, mk_ptr_def, is_word_type_def, is_bytestring_type_def,
       compile_store_memory_def, compile_store_memory_typed_def,
       memoryLayoutDefsTheory.tuple_memory_layout_eq_def,
       compile_with_byte_offset_def,
       emit_op_def, emit_void_def, fresh_id_def, fresh_var_def, emit_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def, mk_inst_def]
QED

Theorem type_to_abi_dec_info_layout_cong:
  !sf ce ty ce'.
    ce'.ce_struct_fields = ce.ce_struct_fields /\
    ce'.ce_flag_n_members = ce.ce_flag_n_members ==>
    type_to_abi_dec_info sf ce' ty = type_to_abi_dec_info sf ce ty
Proof
  recInduct type_to_abi_dec_info_ind >> rpt strip_tac >>
  drule type_memory_bytes_frame >> strip_tac >>
  simp[Ntimes type_to_abi_dec_info_def 2]
  >- (irule GENLIST_CONG >> simp[] >> rpt strip_tac >>
      first_x_assum drule >> simp[])
  >- (irule MAP_CONG >> simp[])
  >> Cases_on `FLOOKUP sfields (nsid_to_string nsid)` >> simp[] >>
  irule MAP_CONG >> simp[pairTheory.FORALL_PROD] >> metis_tac[]
QED
