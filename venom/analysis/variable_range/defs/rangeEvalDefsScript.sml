(*
 * Range Evaluators — Definitions
 *
 * Ports vyper/venom/analysis/variable_range/evaluators.py to HOL4.
 * Upstream: vyperlang/vyper@8092fe67f (algebraic representation for range analysis)
 *
 * Per-opcode abstract evaluation: given input value_ranges,
 * produce an output value_range that over-approximates the
 * concrete result for all values within the input ranges.
 *
 * TOP-LEVEL:
 *   eval_range              — dispatch by opcode
 *   operand_range           — get range for an operand (Lit/Var)
 *   range_inst_range        — evaluate an instruction from its operands
 *
 * Helper:
 *   eval_range_add/sub/mul/div/mod/and/or/xor/not/shr/shl/sar/sdiv/smod
 *   eval_range_compare/eq/iszero/byte/signextend
 *   wrap256, wrap256_signed — wrap integers to unsigned and signed word values
 *)

Theory rangeEvalDefs
Ancestors
  valueRangeDefs venomInst

(* ===== Range State ===== *)

(* Maps variables to their ranges. Variables absent from the map have TOP
   (unknown range), matching Python's env.get(var, ValueRange.top()). *)
Type range_state = ``:(string, value_range) fmap``

(* Look up range for a variable; absent = TOP *)
Definition rs_lookup_def:
  rs_lookup (rs : (string, value_range) fmap) v =
    case FLOOKUP rs v of
      NONE => VR_Top
    | SOME r => r
End

(* Write a range. TOP → delete (normalize, matching Python _write_range). *)
Definition rs_write_def:
  rs_write (rs : (string, value_range) fmap) v r =
    if vr_is_top r then rs \\ v
    else rs |+ (v, r)
End

(* All variables in state satisfy their ranges *)
Definition in_range_state_def:
  in_range_state (rs : (string, value_range) fmap)
                 (env : (string, 256 word) fmap) =
    ∀v r. FLOOKUP rs v = SOME r ⇒
      ∀w. FLOOKUP env v = SOME w ⇒ in_range r w
End

(* ===== Helpers ===== *)

Definition wrap256_def:
  wrap256 (v : int) : int = v % &(2 ** 256)
End

(* Wrap to signed 256-bit range: (v + 2^255) mod 2^256 - 2^255.
   Matches Python wrap256(v, signed=True).
   Note: we use int_mod for proper signed modular arithmetic. *)
Definition wrap256_signed_def:
  wrap256_signed (v : int) : int =
    let shifted = v + &(2 ** 255) in
    let wrapped = shifted % &(2 ** 256) in
    wrapped - &(2 ** 255)
End

(* Get range for an operand.
   Lit → constant range (signed interpretation).
   Var → look up in state, default TOP.
   Label → TOP. *)
Definition operand_range_def:
  operand_range rs (Lit v) = vr_constant (w2i v) ∧
  operand_range rs (Var v) = rs_lookup rs v ∧
  operand_range rs (Label l) = VR_Top
End

(* ===== Opcode Evaluators ===== *)

Definition eval_range_add_def:
  eval_range_add lhs rhs =
    if vr_is_bottom lhs ∨ vr_is_bottom rhs then VR_Bottom
    else if vr_is_constant lhs ∧ vr_is_constant rhs then
      vr_constant (wrap256_signed (vr_lo lhs + vr_lo rhs))
    else if vr_lo lhs < 0 ∨ vr_lo rhs < 0 then VR_Top
    else if vr_hi lhs - vr_lo lhs > RANGE_WIDTH_LIMIT ∨
            vr_hi rhs - vr_lo rhs > RANGE_WIDTH_LIMIT then VR_Top
    else
      let lo = vr_lo lhs + vr_lo rhs in
      let hi = vr_hi lhs + vr_hi rhs in
      if hi > UINT256_MAX_int then VR_Top else vr_iv lo hi
End

Definition eval_range_sub_def:
  eval_range_sub lhs rhs =
    if vr_is_bottom lhs ∨ vr_is_bottom rhs then VR_Bottom
    else if vr_is_constant lhs ∧ vr_is_constant rhs then
      vr_constant (wrap256_signed (vr_lo lhs - vr_lo rhs))
    else if vr_hi lhs - vr_lo lhs > RANGE_WIDTH_LIMIT ∨
            vr_hi rhs - vr_lo rhs > RANGE_WIDTH_LIMIT then VR_Top
    else
      let lo = vr_lo lhs - vr_hi rhs in
      let hi = vr_hi lhs - vr_lo rhs in
      if lo < INT256_MIN ∨ hi > UINT256_MAX_int ∨ lo > hi then VR_Top else vr_iv lo hi
End

Definition eval_range_mul_def:
  eval_range_mul lhs rhs =
    if vr_is_bottom lhs ∨ vr_is_bottom rhs then VR_Bottom
    else if vr_is_constant lhs ∧ vr_lo lhs = 0 then vr_constant 0
    else if vr_is_constant rhs ∧ vr_lo rhs = 0 then vr_constant 0
    else if vr_is_constant lhs ∧ vr_is_constant rhs then
      vr_constant (wrap256_signed (vr_lo lhs * vr_lo rhs))
    else if vr_lo lhs < 0 ∨ vr_lo rhs < 0 then VR_Top
    else if vr_hi lhs - vr_lo lhs > RANGE_WIDTH_LIMIT ∨
            vr_hi rhs - vr_lo rhs > RANGE_WIDTH_LIMIT then VR_Top
    else if vr_hi lhs > 0 ∧ vr_hi rhs > UINT256_MAX_int / vr_hi lhs then VR_Top
    else
      let lo = vr_lo lhs * vr_lo rhs in
      let hi = vr_hi lhs * vr_hi rhs in
      if hi > UINT256_MAX_int then VR_Top else vr_iv lo hi
End

Definition eval_range_and_def:
  eval_range_and lhs rhs =
    if vr_is_bottom lhs ∨ vr_is_bottom rhs then VR_Bottom
    else
      case (if vr_is_constant lhs then SOME (vr_lo lhs, rhs)
            else if vr_is_constant rhs then SOME (vr_lo rhs, lhs)
            else NONE) of
        NONE => VR_Top
      | SOME (c, other) =>
          let mask = wrap256 c in
          if mask = UINT256_MAX_int then other
          else if vr_lo other < 0 then vr_iv 0 mask
          else vr_iv 0 (int_min (vr_hi other) mask)
End

Definition eval_range_byte_def:
  eval_range_byte index value =
    if vr_is_bottom index ∨ vr_is_bottom value then VR_Bottom
    else
      case OPTION_MAP wrap256 (vr_as_constant index) of
        SOME idx =>
          if idx ≥ 32 then vr_constant 0
          else if ¬vr_is_top value ∧ vr_lo value ≥ 0 then
            let p = &(2 ** (8 * (31 - Num idx))) in
            if vr_hi value < p then vr_constant 0
            else if vr_lo value / (p * 256) = vr_hi value / (p * 256) then
              vr_iv ((vr_lo value / p) % 256) ((vr_hi value / p) % 256)
            else vr_bytes_range 1
          else vr_bytes_range 1
      | NONE => vr_bytes_range 1
End

Definition eval_range_signextend_def:
  eval_range_signextend index value =
    if vr_is_bottom index ∨ vr_is_bottom value then VR_Bottom
    else
      case OPTION_MAP wrap256 (vr_as_constant index) of
        NONE => VR_Top
      | SOME idx =>
          if idx ≥ 32 then value
          else
            let bits = 8 * (Num idx + 1) in
            let lo = -&(2 ** (bits - 1)) in
            let hi = &(2 ** (bits - 1)) - 1 in
            case vr_as_constant value of
              SOME v =>
                let low = v % &(2 ** bits) in
                vr_constant (if low ≥ &(2 ** (bits - 1)) then low - &(2 ** bits) else low)
            | NONE =>
                if vr_lo value ≥ lo ∧ vr_hi value ≤ hi then value else vr_iv lo hi
End

Definition eval_range_mod_def:
  eval_range_mod dividend divisor =
    if vr_is_bottom dividend ∨ vr_is_bottom divisor then VR_Bottom
    else
      case OPTION_MAP wrap256 (vr_as_constant divisor) of
        NONE => VR_Top
      | SOME d => if d = 0 then vr_constant 0 else vr_iv 0 (d - 1)
End

Definition eval_range_div_def:
  eval_range_div dividend divisor =
    if vr_is_bottom dividend ∨ vr_is_bottom divisor then VR_Bottom
    else
      case OPTION_MAP wrap256 (vr_as_constant divisor) of
        NONE => VR_Top
      | SOME d =>
          if d = 0 then vr_constant 0
          else if vr_lo dividend < 0 then VR_Top
          else vr_iv (vr_lo dividend / d) (vr_hi dividend / d)
End

Definition eval_range_shr_def:
  eval_range_shr shift value =
    if vr_is_bottom shift ∨ vr_is_bottom value then VR_Bottom
    else
      case OPTION_MAP wrap256 (vr_as_constant shift) of
        NONE => VR_Top
      | SOME s =>
          if s ≥ 256 then vr_constant 0
          else if vr_lo value < 0 then VR_Top
          else vr_iv (vr_lo value / &(2 ** Num s)) (vr_hi value / &(2 ** Num s))
End

Definition eval_range_shl_def:
  eval_range_shl shift value =
    if vr_is_bottom shift ∨ vr_is_bottom value then VR_Bottom
    else
      case OPTION_MAP wrap256 (vr_as_constant shift) of
        NONE => VR_Top
      | SOME s =>
          if s ≥ 256 then vr_constant 0
          else if vr_lo value < 0 then VR_Top
          else if vr_hi value > UINT256_MAX_int / &(2 ** Num s) then VR_Top
          else
            let rlo = wrap256_signed (vr_lo value * &(2 ** Num s)) in
            let rhi = wrap256_signed (vr_hi value * &(2 ** Num s)) in
            if rlo > rhi then VR_Top else vr_iv rlo rhi
End

Definition eval_range_sar_def:
  eval_range_sar shift value =
    if vr_is_bottom shift ∨ vr_is_bottom value then VR_Bottom
    else
      case OPTION_MAP wrap256 (vr_as_constant shift) of
        NONE => VR_Top
      | SOME s =>
          if vr_hi value > INT256_MAX then VR_Top
          else if s ≥ 256 then
            (if vr_lo value ≥ 0 then vr_constant 0
             else if vr_hi value < 0 then vr_constant (-1)
             else vr_iv (-1) 0)
          else vr_iv (vr_lo value / &(2 ** Num s)) (vr_hi value / &(2 ** Num s))
End

Definition eval_range_sdiv_def:
  eval_range_sdiv dividend divisor =
    if vr_is_bottom dividend ∨ vr_is_bottom divisor then VR_Bottom
    else
      case OPTION_MAP wrap256_signed (vr_as_constant divisor) of
        NONE => VR_Top
      | SOME d =>
          if d = 0 then vr_constant 0
          else if vr_is_constant dividend then
            let dv = wrap256_signed (vr_lo dividend) in
            if dv = INT256_MIN ∧ d = -1 then vr_constant INT256_MIN
            else vr_constant ((if (dv < 0) ≠ (d < 0) then -1 else 1) * (ABS dv / ABS d))
          else if vr_hi dividend > INT256_MAX then VR_Top
          else if d > 0 then
            (if vr_lo dividend ≥ 0 then
               vr_iv (vr_lo dividend / d) (vr_hi dividend / d)
             else if vr_hi dividend < 0 then
               vr_iv (-(ABS (vr_lo dividend) / d)) (-(ABS (vr_hi dividend) / d))
             else vr_iv (-(ABS (vr_lo dividend) / d)) (vr_hi dividend / d))
          else VR_Top
End

Definition eval_range_smod_def:
  eval_range_smod dividend divisor =
    if vr_is_bottom dividend ∨ vr_is_bottom divisor then VR_Bottom
    else
      case OPTION_MAP wrap256_signed (vr_as_constant divisor) of
        NONE => VR_Top
      | SOME d =>
          if d = 0 then vr_constant 0
          else
            let limit = ABS d - 1 in
            if vr_hi dividend > INT256_MAX then vr_iv (-limit) limit
            else if vr_lo dividend ≥ 0 then vr_iv 0 (int_min limit (vr_hi dividend))
            else if vr_hi dividend ≤ 0 then vr_iv (int_max (-limit) (vr_lo dividend)) 0
            else vr_iv (-limit) limit
End

Definition eval_range_compare_def:
  eval_range_compare op lhs rhs =
    if vr_is_bottom lhs ∨ vr_is_bottom rhs then VR_Bottom
    else
      let is_signed = (op = SLT ∨ op = SGT) in
      if ¬is_signed ∧ (vr_spans_sign_boundary lhs ∨ vr_spans_sign_boundary rhs) then
        vr_bool_range
      else if ¬is_signed ∧ vr_hi lhs < 0 ∧ vr_lo rhs ≥ 0 then
        (if vr_hi rhs ≤ INT256_MAX then
           (if op = LT then vr_constant 0 else vr_constant 1)
         else vr_bool_range)
      else if ¬is_signed ∧ vr_lo lhs ≥ 0 ∧ vr_hi rhs < 0 then
        (if vr_hi lhs ≤ INT256_MAX then
           (if op = LT then vr_constant 1 else vr_constant 0)
         else vr_bool_range)
      else if is_signed ∧ (vr_hi lhs > INT256_MAX ∨ vr_hi rhs > INT256_MAX) then
        vr_bool_range
      else if op = LT ∨ op = SLT then
        (if vr_hi lhs < vr_lo rhs then vr_constant 1
         else if vr_lo lhs ≥ vr_hi rhs then vr_constant 0
         else vr_bool_range)
      else
        (if vr_lo lhs > vr_hi rhs then vr_constant 1
         else if vr_hi lhs ≤ vr_lo rhs then vr_constant 0
         else vr_bool_range)
End

Definition eval_range_eq_def:
  eval_range_eq lhs rhs =
    if vr_is_bottom lhs ∨ vr_is_bottom rhs then VR_Bottom
    else if vr_is_constant lhs ∧ vr_is_constant rhs then
      vr_constant (if wrap256 (vr_lo lhs) = wrap256 (vr_lo rhs) then 1 else 0)
    else if vr_spans_sign_boundary lhs ∨ vr_spans_sign_boundary rhs then vr_bool_range
    else if vr_hi lhs < 0 ∧ vr_lo rhs ≥ 0 ∧ vr_hi rhs > INT256_MAX then vr_bool_range
    else if vr_hi rhs < 0 ∧ vr_lo lhs ≥ 0 ∧ vr_hi lhs > INT256_MAX then vr_bool_range
    else if vr_hi lhs < vr_lo rhs ∨ vr_hi rhs < vr_lo lhs then vr_constant 0
    else vr_bool_range
End

Definition eval_range_iszero_def:
  eval_range_iszero r =
    if vr_is_bottom r then VR_Bottom
    else if vr_is_constant r then vr_constant (if vr_lo r = 0 then 1 else 0)
    else if vr_lo r > 0 ∨ vr_hi r < 0 then vr_constant 0
    else vr_bool_range
End

Definition eval_range_or_def:
  eval_range_or lhs rhs =
    if vr_is_bottom lhs ∨ vr_is_bottom rhs then VR_Bottom
    else if vr_is_constant lhs ∧ vr_is_constant rhs then
      vr_constant (w2i (word_or (i2w (vr_lo lhs)) (i2w (vr_lo rhs)) : 256 word))
    else if vr_is_constant lhs ∧ vr_lo lhs = 0 then rhs
    else if vr_is_constant rhs ∧ vr_lo rhs = 0 then lhs
    else if vr_is_constant lhs ∧ wrap256 (vr_lo lhs) = UINT256_MAX_int then vr_constant (-1)
    else if vr_is_constant rhs ∧ wrap256 (vr_lo rhs) = UINT256_MAX_int then vr_constant (-1)
    else VR_Top
End

Definition eval_range_xor_def:
  eval_range_xor lhs rhs =
    if vr_is_bottom lhs ∨ vr_is_bottom rhs then VR_Bottom
    else if vr_is_constant lhs ∧ vr_is_constant rhs then
      vr_constant (w2i (word_xor (i2w (vr_lo lhs)) (i2w (vr_lo rhs)) : 256 word))
    else VR_Top
End

Definition eval_range_not_def:
  eval_range_not r =
    if vr_is_bottom r then VR_Bottom
    else if vr_is_constant r then vr_constant (w2i (word_1comp (i2w (vr_lo r)) : 256 word))
    else VR_Top
End

Definition eval_range_def:
  eval_range op lhs rhs =
    case op of
      ADD => eval_range_add lhs rhs
    | SUB => eval_range_sub lhs rhs
    | MUL => eval_range_mul lhs rhs
    | AND => eval_range_and lhs rhs
    | OR => eval_range_or lhs rhs
    | XOR => eval_range_xor lhs rhs
    | BYTE => eval_range_byte lhs rhs
    | SIGNEXTEND => eval_range_signextend lhs rhs
    | Mod => eval_range_mod lhs rhs
    | Div => eval_range_div lhs rhs
    | SDIV => eval_range_sdiv lhs rhs
    | SMOD => eval_range_smod lhs rhs
    | SHR => eval_range_shr lhs rhs
    | SHL => eval_range_shl lhs rhs
    | SAR => eval_range_sar lhs rhs
    | EQ => eval_range_eq lhs rhs
    | LT => eval_range_compare LT lhs rhs
    | GT => eval_range_compare GT lhs rhs
    | SLT => eval_range_compare SLT lhs rhs
    | SGT => eval_range_compare SGT lhs rhs
    | ISZERO => eval_range_iszero lhs
    | NOT => eval_range_not lhs
    | _ => VR_Top
End

Definition range_inst_range_def:
  range_inst_range rs inst =
    if inst.inst_opcode = ASSIGN then
      (case inst.inst_operands of
         [] => VR_Top
       | op :: _ => operand_range rs op)
    else
      case inst.inst_operands of
        [] => VR_Top
      | [op] => eval_range inst.inst_opcode (operand_range rs op) VR_Top
      | op1 :: op2 :: _ =>
          let lhs = operand_range rs op1 in
          let rhs = operand_range rs op2 in
          if inst.inst_opcode = XOR ∧ (case op1 of Var _ => op1 = op2 | _ => F) then
            (if vr_is_bottom lhs then VR_Bottom else vr_constant 0)
          else eval_range inst.inst_opcode lhs rhs
End
