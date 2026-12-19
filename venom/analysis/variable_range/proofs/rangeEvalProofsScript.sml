(*
 * Range Evaluators — Proofs
 *
 * Soundness: each per-opcode evaluator over-approximates the
 * concrete result for all values within the input ranges.
 *)

Theory rangeEvalProofs
Ancestors
  valueRangeDefs rangeEvalDefs valueRangeProofs integer_word rangeEvalWordOps
Libs
  integerTheory integer_wordTheory intLib fcpLib

(* ===== Shared toolkit ===== *)

val dim256 = fcpLib.INDEX_CONV ``dimindex(:256)``;

(* w2i bounds specialized to 256 bits, stated with INT256_MIN/MAX *)
val w2i_le_256 = INST_TYPE [alpha |-> ``:256``] integer_wordTheory.w2i_le
  |> REWRITE_RULE [GSYM INT256_MAX_def];
val w2i_ge_256 = INST_TYPE [alpha |-> ``:256``] integer_wordTheory.w2i_ge
  |> REWRITE_RULE [GSYM INT256_MIN_def];

(* w2i_i2w specialized to 256 bits using INT256_MIN/MAX *)
val w2i_i2w_256 =
  INST_TYPE [alpha |-> ``:256``] integer_wordTheory.w2i_i2w
  |> REWRITE_RULE [GSYM INT256_MIN_def, GSYM INT256_MAX_def];
  (* ⊢ ∀i. INT256_MIN ≤ i ∧ i ≤ INT256_MAX ⇒ w2i(i2w i) = i *)

(* i2w_DIV specialized to 256 bits using INT256_MIN/MAX *)
val i2w_DIV_256 =
  INST_TYPE [alpha |-> ``:256``] integer_wordTheory.i2w_DIV
  |> REWRITE_RULE [GSYM INT256_MIN_def, GSYM INT256_MAX_def, dim256];
  (* ⊢ ∀n i. n < 256 ∧ INT256_MIN ≤ i ∧ i ≤ INT256_MAX ⇒
             i2w(i / 2^n) = i2w(i) ≫ n *)

(* Key numeric facts for ARITH_TAC: INT256_MIN < 0 < INT256_MAX *)
Theorem int256_min_neg[local]:
  INT256_MIN < 0
Proof
  simp[INT256_MIN_def, integer_wordTheory.INT_MIN_def,
       integer_wordTheory.INT_MAX_def,
       wordsTheory.INT_MIN_def, dim256]
QED

Theorem int256_max_pos[local]:
  INT256_MAX > 0
Proof
  simp[INT256_MAX_def, integer_wordTheory.INT_MAX_def,
       wordsTheory.INT_MIN_def, dim256]
QED

Theorem uint256_gt_int256[local]:
  UINT256_MAX_int > INT256_MAX
Proof
  simp[UINT256_MAX_def, INT256_MAX_def,
       integer_wordTheory.UINT_MAX_def, integer_wordTheory.INT_MAX_def,
       wordsTheory.INT_MIN_def, wordsTheory.dimword_def, dim256]
QED

(* Boolean result is always in [0,1] *)
Theorem in_range_bool_result[local]:
  ∀b:bool. in_range vr_bool_range (if b then (1w:256 word) else 0w)
Proof
  gen_tac >> simp[vr_bool_range_def] >>
  irule in_range_unsigned_intro >>
  Cases_on `b` >> simp[wordsTheory.w2n_n2w, wordsTheory.dimword_def, dim256]
QED

(* wrap256_signed in terms of INT_MIN/dimword *)
Theorem wrap256_alt[local]:
  ∀v:int. wrap256_signed v =
    (v + &INT_MIN(:256)) % &dimword(:256) - &INT_MIN(:256)
Proof
  rw[wrap256_signed_def, LET_THM, wordsTheory.INT_MIN_def,
     wordsTheory.dimword_def, dim256]
QED

(* KEY: w2i(i2w x) = wrap256_signed x *)
Theorem w2i_i2w_wrap256[local]:
  ∀x:int. w2i ((i2w x):256 word) = wrap256_signed x
Proof
  rpt strip_tac >>
  REWRITE_TAC[wrap256_alt, integer_wordTheory.w2i_eq_w2n] >>
  qabbrev_tac `n = &w2n ((i2w x):256 word) : int` >>
  qabbrev_tac `M = &INT_MIN(:256) : int` >>
  qabbrev_tac `D = &dimword(:256) : int` >>
  `D = 2 * M` by simp[Abbr `D`, Abbr `M`, wordsTheory.dimword_IS_TWICE_INT_MIN] >>
  `0i < M` by (simp[Abbr `M`] >> mp_tac (INST_TYPE [alpha |-> ``:256``] wordsTheory.ZERO_LT_INT_MIN) >> simp[]) >>
  `D <> 0i` by intLib.ARITH_TAC >>
  `0i <= n /\ n < D` by (simp[Abbr `n`, Abbr `D`] >> simp[wordsTheory.w2n_lt, wordsTheory.ZERO_LT_dimword]) >>
  `M % D = M` by (irule integerTheory.INT_LESS_MOD >> intLib.ARITH_TAC) >>
  `(x + M) % D = (n + M) % D` by (
    `n = x % D` by simp[Abbr `n`, Abbr `D`, integer_wordTheory.w2n_i2w] >>
    mp_tac (integerTheory.INT_MOD_PLUS |> INST [``k:int`` |-> ``D:int``, ``i:int`` |-> ``x:int``, ``j:int`` |-> ``M:int``]) >>
    simp[]) >>
  `(w2n ((i2w x):256 word) < INT_MIN(:256)) = (n < M)` by simp[Abbr `n`, Abbr `M`, integerTheory.INT_LT] >>
  pop_assum SUBST1_TAC >>
  IF_CASES_TAC
  >- (
    `(n + M) % D = n + M` by (irule integerTheory.INT_LESS_MOD >> intLib.ARITH_TAC) >>
    gvs[] >> intLib.COOPER_TAC)
  >- (
    `n + M = 1 * D + (n - M)` by intLib.ARITH_TAC >>
    `(n + M) % D = (n - M) % D` by (
      pop_assum (fn th => REWRITE_TAC[th]) >>
      simp[integerTheory.INT_MOD_ADD_MULTIPLES]) >>
    `(n - M) % D = n - M` by (irule integerTheory.INT_LESS_MOD >> intLib.ARITH_TAC) >>
    gvs[] >> intLib.COOPER_TAC)
QED

(* Multiplication monotonicity for non-negative integers *)
Theorem int_le_mul_mono[local]:
  ∀a b c d:int. 0 ≤ a ∧ a ≤ c ∧ 0 ≤ b ∧ b ≤ d ⇒ a * b ≤ c * d
Proof
  rpt strip_tac >>
  irule integerTheory.INT_LE_TRANS >> qexists_tac `c * b` >> conj_tac
  >- (Cases_on `b = 0` >- simp[] >>
      `0 < b` by intLib.ARITH_TAC >>
      ONCE_REWRITE_TAC[integerTheory.INT_MUL_COMM] >>
      ASM_SIMP_TAC std_ss [integerTheory.INT_LE_MONO])
  >- (Cases_on `c = 0` >- (`a = 0` by intLib.ARITH_TAC >> simp[]) >>
      `0 < c` by intLib.ARITH_TAC >>
      ASM_SIMP_TAC std_ss [integerTheory.INT_LE_MONO])
QED

(* ===== ISZERO soundness ===== *)

Theorem eval_range_iszero_sound:
  ∀r w.
    in_range r w ⇒
    in_range (eval_range_iszero r)
             (if w = 0w then 1w else 0w)
Proof
  `¬(INT256_MIN > 0 ∨ UINT256_MAX_int < 0)` by
    (mp_tac int256_min_neg >> mp_tac uint256_gt_int256 >>
     mp_tac int256_max_pos >> intLib.ARITH_TAC) >>
  Cases >>
  simp[eval_range_iszero_def, in_range_top, in_range_bottom,
       vr_is_bottom_def, vr_is_constant_def, vr_hi_def, vr_lo_def,
       int256_min_neg, uint256_gt_int256, int256_max_pos, in_range_bool_result] >>
  rpt gen_tac >> strip_tac >>
  drule in_range_elim >>
  Cases_on `w = 0w`
  >- (gvs[] >>
      rw[in_range_constant,
         SIMP_RULE (srw_ss()) [] (Q.SPEC `T` in_range_bool_result),
         integer_wordTheory.word_0_w2i, wordsTheory.w2n_n2w,
         wordsTheory.dimword_def, dim256] >>
      intLib.ARITH_TAC) >>
  `w2i w ≠ 0 ∧ (&w2n w : int) ≠ 0` by
    simp[integer_wordTheory.w2i_eq_0, wordsTheory.w2n_eq_0] >>
  rw[in_range_constant,
     SIMP_RULE (srw_ss()) [] (Q.SPEC `F` in_range_bool_result),
     integer_wordTheory.word_0_w2i, wordsTheory.w2n_n2w,
     wordsTheory.dimword_def, dim256] >>
  intLib.ARITH_TAC
QED

Triviality range_repr:
  ∀r w. in_range r w ⇒
    ∃n. vr_lo r ≤ n ∧ n ≤ vr_hi r ∧ INT256_MIN ≤ n ∧
        n ≤ UINT256_MAX_int ∧ w = i2w n
Proof
  Cases >> simp[vr_lo_def, vr_hi_def, in_range_bottom] >>
  rpt strip_tac
  >- (qexists_tac `w2i w` >> simp[] >>
      mp_tac (Q.SPEC `w` word_readings_256) >>
      mp_tac uint256_gt_int256 >> intLib.ARITH_TAC)
  >> metis_tac[in_range_repr]
QED

Triviality range_constant_value:
  ∀r w. in_range r w ∧ vr_is_constant r ⇒ w = i2w (vr_lo r)
Proof
  Cases >> simp[vr_is_constant_def, vr_lo_def] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[REWRITE_RULE [vr_constant_def] in_range_constant_word]
QED

Triviality range_not_bottom:
  ∀r w. in_range r w ⇒ ¬vr_is_bottom r
Proof
  Cases >> simp[vr_is_bottom_def, in_range_bottom]
QED

Triviality i2w_sub:
  ∀a b. (i2w a : 256 word) - i2w b = i2w (a - b)
Proof
  simp[wordsTheory.WORD_EQ_SUB_RADD, word_i2w_add]
QED

(* ===== ADD soundness ===== *)

Theorem eval_range_add_sound:
  ∀r1 r2 w1 w2.
    in_range r1 w1 ∧ in_range r2 w2 ⇒
    in_range (eval_range_add r1 r2) (w1 + w2)
Proof
  rpt strip_tac >>
  imp_res_tac range_not_bottom >>
  simp[eval_range_add_def, LET_THM] >>
  IF_CASES_TAC
  >- (imp_res_tac range_constant_value >>
      simp[word_i2w_add, in_range_constant, w2i_i2w_wrap256]) >>
  rpt IF_CASES_TAC >> simp[in_range_top] >>
  qpat_x_assum `in_range r1 w1` (strip_assume_tac o MATCH_MP range_repr) >>
  qpat_x_assum `in_range r2 w2` (strip_assume_tac o MATCH_MP range_repr) >>
  simp[word_i2w_add] >> irule in_range_iv_repr >>
  mp_tac int256_min_neg >> intLib.ARITH_TAC
QED

(* ===== SUB soundness ===== *)

Theorem eval_range_sub_sound:
  ∀r1 r2 w1 w2.
    in_range r1 w1 ∧ in_range r2 w2 ⇒
    in_range (eval_range_sub r1 r2) (w1 - w2)
Proof
  rpt strip_tac >>
  imp_res_tac range_not_bottom >>
  simp[eval_range_sub_def, LET_THM] >>
  IF_CASES_TAC
  >- (imp_res_tac range_constant_value >>
      simp[i2w_sub, in_range_constant, w2i_i2w_wrap256]) >>
  rpt IF_CASES_TAC >> simp[in_range_top] >>
  qpat_x_assum `in_range r1 w1` (strip_assume_tac o MATCH_MP range_repr) >>
  qpat_x_assum `in_range r2 w2` (strip_assume_tac o MATCH_MP range_repr) >>
  simp[i2w_sub] >> irule in_range_iv_repr >> intLib.ARITH_TAC
QED

(* ===== MUL soundness ===== *)

Theorem eval_range_mul_sound:
  ∀r1 r2 w1 w2.
    in_range r1 w1 ∧ in_range r2 w2 ⇒
    in_range (eval_range_mul r1 r2) (w1 * w2)
Proof
  rpt strip_tac >>
  imp_res_tac range_not_bottom >>
  simp[eval_range_mul_def, LET_THM] >>
  IF_CASES_TAC
  >- (imp_res_tac range_constant_value >>
      simp[in_range_constant, i2w_0, wordsTheory.WORD_MULT_CLAUSES,
           word_0_w2i]) >>
  IF_CASES_TAC
  >- (imp_res_tac range_constant_value >>
      simp[in_range_constant, i2w_0, wordsTheory.WORD_MULT_CLAUSES,
           word_0_w2i]) >>
  IF_CASES_TAC
  >- (imp_res_tac range_constant_value >>
      simp[word_i2w_mul, in_range_constant, w2i_i2w_wrap256]) >>
  rpt IF_CASES_TAC >> simp[in_range_top] >>
  qpat_x_assum `in_range r1 w1` (strip_assume_tac o MATCH_MP range_repr) >>
  qpat_x_assum `in_range r2 w2` (strip_assume_tac o MATCH_MP range_repr) >>
  simp[word_i2w_mul] >>
  irule in_range_iv_repr >>
  `0 ≤ n ∧ 0 ≤ n'` by intLib.ARITH_TAC >>
  `0 ≤ n * n'` by simp[integerTheory.INT_LE_MUL] >>
  `vr_lo r1 * vr_lo r2 ≤ n * n'` by
    (irule int_le_mul_mono >> intLib.ARITH_TAC) >>
  `n * n' ≤ vr_hi r1 * vr_hi r2` by simp[int_le_mul_mono] >>
  mp_tac int256_min_neg >> intLib.ARITH_TAC
QED

Triviality range_signed_bounds:
  ∀r w. in_range r w ∧ vr_hi r ≤ INT256_MAX ⇒
    vr_lo r ≤ w2i w ∧ w2i w ≤ vr_hi r
Proof
  Cases >> simp[vr_lo_def, vr_hi_def, in_range_bottom] >>
  metis_tac[in_range_signed_bounds, uint256_gt_int256,
            integerTheory.INT_NOT_LE, integerTheory.int_gt]
QED

Triviality range_unsigned_bounds:
  ∀r w. in_range r w ∧ 0 ≤ vr_lo r ⇒
    vr_lo r ≤ &w2n w ∧ &w2n w ≤ vr_hi r
Proof
  Cases >> simp[vr_lo_def, vr_hi_def, in_range_bottom] >>
  metis_tac[in_range_unsigned_bounds, int256_min_neg,
            integerTheory.INT_NOT_LE]
QED

Triviality range_no_boundary:
  ∀r. ¬vr_spans_sign_boundary r ⇒
    vr_hi r < 0 ∨ 0 ≤ vr_lo r
Proof
  Cases >> simp[vr_spans_sign_boundary_def, vr_lo_def, vr_hi_def] >>
  intLib.ARITH_TAC
QED

Triviality bool_constant_result:
  ∀b. in_range (vr_constant (if b then 1 else 0))
                 (if b then 1w else 0w)
Proof
  Cases >> simp[in_range_constant, word_0_w2i, w2i_1, dim256]
QED

Triviality range_negative_unsigned:
  ∀r w. in_range r w ∧ vr_hi r < 0 ⇒
    vr_lo r + &(2 ** 256) ≤ &w2n w ∧
    &w2n w ≤ vr_hi r + &(2 ** 256) ∧ INT256_MAX < &w2n w
Proof
  rpt strip_tac >>
  `vr_hi r ≤ INT256_MAX` by (mp_tac int256_max_pos >> intLib.ARITH_TAC) >>
  drule_all range_signed_bounds >>
  mp_tac (Q.SPEC `w` word_readings_256) >>
  rpt strip_tac >> intLib.ARITH_TAC
QED

(* ===== Comparison soundness ===== *)

Theorem eval_range_compare_sound:
  ∀op r1 r2 w1 w2.
    in_range r1 w1 ∧ in_range r2 w2 ∧
    (op = LT ∨ op = GT ∨ op = SLT ∨ op = SGT) ⇒
    in_range (eval_range_compare op r1 r2)
             (case op of
                LT => if w2n w1 < w2n w2 then 1w else 0w
              | GT => if w2n w1 > w2n w2 then 1w else 0w
              | SLT => if w2i w1 < w2i w2 then 1w else 0w
              | SGT => if w2i w1 > w2i w2 then 1w else 0w
              | _ => ARB)
Proof
  rpt strip_tac >> gvs[] >>
  imp_res_tac range_not_bottom >>
  simp[eval_range_compare_def, LET_THM, in_range_bool_result] >>
  rpt IF_CASES_TAC >> simp[in_range_bool_result, in_range_constant,
       SIMP_RULE (srw_ss()) [] (Q.SPEC `T` in_range_bool_result),
       SIMP_RULE (srw_ss()) [] (Q.SPEC `F` in_range_bool_result),
       word_0_w2i, w2i_1, dim256] >>
  `vr_hi r1 ≤ INT256_MAX ⇒
    vr_lo r1 ≤ w2i w1 ∧ w2i w1 ≤ vr_hi r1` by
    metis_tac[range_signed_bounds] >>
  `vr_hi r2 ≤ INT256_MAX ⇒
    vr_lo r2 ≤ w2i w2 ∧ w2i w2 ≤ vr_hi r2` by
    metis_tac[range_signed_bounds] >>
  `0 ≤ vr_lo r1 ⇒ vr_lo r1 ≤ &w2n w1 ∧ &w2n w1 ≤ vr_hi r1` by
    metis_tac[range_unsigned_bounds] >>
  `0 ≤ vr_lo r2 ⇒ vr_lo r2 ≤ &w2n w2 ∧ &w2n w2 ≤ vr_hi r2` by
    metis_tac[range_unsigned_bounds] >>
  `vr_hi r1 < 0 ⇒
    vr_lo r1 + &(2 ** 256) ≤ &w2n w1 ∧
    &w2n w1 ≤ vr_hi r1 + &(2 ** 256) ∧ INT256_MAX < &w2n w1` by
    metis_tac[range_negative_unsigned] >>
  `vr_hi r2 < 0 ⇒
    vr_lo r2 + &(2 ** 256) ≤ &w2n w2 ∧
    &w2n w2 ≤ vr_hi r2 + &(2 ** 256) ∧ INT256_MAX < &w2n w2` by
    metis_tac[range_negative_unsigned] >>
  fs[arithmeticTheory.GREATER_DEF, integerTheory.int_ge, integerTheory.int_gt] >>
  imp_res_tac range_no_boundary >>
  fs[] >>
  rpt (qpat_x_assum `in_range _ _` kall_tac) >>
  rpt (qpat_x_assum `¬vr_is_bottom _` kall_tac) >>
  rpt (qpat_x_assum `¬vr_spans_sign_boundary _` kall_tac) >>
  rpt (qpat_x_assum `¬vr_spans_sign_boundary _ ⇒ _` kall_tac) >>
  RULE_ASSUM_TAC (REWRITE_RULE [GSYM integerTheory.INT_LT, GSYM integerTheory.INT_LE]) >>
  qabbrev_tac `l1 = vr_lo r1` >>
  qabbrev_tac `h1 = vr_hi r1` >>
  qabbrev_tac `l2 = vr_lo r2` >>
  qabbrev_tac `h2 = vr_hi r2` >>
  qabbrev_tac `s1 = w2i w1` >>
  qabbrev_tac `s2 = w2i w2` >>
  qabbrev_tac `u1 = (&w2n w1 : int)` >>
  qabbrev_tac `u2 = (&w2n w2 : int)` >>
  rpt (qpat_x_assum `Abbrev _` kall_tac) >>
  res_tac >>
  mp_tac int256_max_pos >>
  intLib.ARITH_TAC
QED

Triviality w2n_i2w_wrap256:
  ∀x. (&w2n (i2w x : 256 word) : int) = wrap256 x
Proof
  simp[wrap256_def, w2n_i2w, wordsTheory.dimword_def, dim256]
QED

Triviality wrap256_word_eq:
  ∀a b. (wrap256 a = wrap256 b) ⇔ (i2w a : 256 word) = i2w b
Proof
  simp[GSYM w2n_i2w_wrap256]
QED

Triviality wrap256_all_ones:
  ∀a. wrap256 a = UINT256_MAX_int ⇒ (i2w a : 256 word) = -1w
Proof
  rpt strip_tac >>
  `wrap256 (-1) = UINT256_MAX_int` by
    simp[wrap256_def, UINT256_MAX_def, integer_wordTheory.UINT_MAX_def,
         wordsTheory.dimword_def, dim256] >>
  metis_tac[wrap256_word_eq, i2w_minus_1]
QED

(* ===== EQ soundness ===== *)

Theorem eval_range_eq_sound:
  ∀r1 r2 w1 w2.
    in_range r1 w1 ∧ in_range r2 w2 ⇒
    in_range (eval_range_eq r1 r2)
             (if w1 = w2 then 1w else 0w)
Proof
  rpt strip_tac >>
  imp_res_tac range_not_bottom >>
  simp[eval_range_eq_def, LET_THM, in_range_bool_result] >>
  IF_CASES_TAC
  >- (imp_res_tac range_constant_value >>
      simp[wrap256_word_eq, bool_constant_result]) >>
  rpt IF_CASES_TAC >> simp[in_range_bool_result, in_range_constant,
    SIMP_RULE (srw_ss()) [] (Q.SPEC `T` in_range_bool_result),
    SIMP_RULE (srw_ss()) [] (Q.SPEC `F` in_range_bool_result),
    word_0_w2i, w2i_1, dim256] >>
  gvs[integerTheory.int_ge, integerTheory.int_gt] >>
  rename1 `in_range r1 w` >>
  imp_res_tac range_no_boundary >>
  `vr_hi r1 ≤ INT256_MAX ⇒
    vr_lo r1 ≤ w2i w ∧ w2i w ≤ vr_hi r1` by
    metis_tac[range_signed_bounds] >>
  `vr_hi r2 ≤ INT256_MAX ⇒
    vr_lo r2 ≤ w2i w ∧ w2i w ≤ vr_hi r2` by
    metis_tac[range_signed_bounds] >>
  `0 ≤ vr_lo r1 ⇒ vr_lo r1 ≤ &w2n w ∧ &w2n w ≤ vr_hi r1` by
    metis_tac[range_unsigned_bounds] >>
  `0 ≤ vr_lo r2 ⇒ vr_lo r2 ≤ &w2n w ∧ &w2n w ≤ vr_hi r2` by
    metis_tac[range_unsigned_bounds] >>
  mp_tac int256_max_pos >> intLib.ARITH_TAC
QED

(* ===== NOT soundness ===== *)

Theorem eval_range_not_sound:
  ∀r w. in_range r w ⇒ in_range (eval_range_not r) (word_1comp w)
Proof
  rpt strip_tac >> imp_res_tac range_not_bottom >>
  simp[eval_range_not_def] >>
  IF_CASES_TAC
  >- (imp_res_tac range_constant_value >> simp[in_range_constant]) >>
  simp[in_range_top]
QED

(* ===== XOR soundness ===== *)

Theorem eval_range_xor_sound:
  ∀r1 r2 w1 w2.
    in_range r1 w1 ∧ in_range r2 w2 ⇒
    in_range (eval_range_xor r1 r2) (word_xor w1 w2)
Proof
  rpt strip_tac >> imp_res_tac range_not_bottom >>
  simp[eval_range_xor_def] >>
  IF_CASES_TAC
  >- (imp_res_tac range_constant_value >> simp[in_range_constant]) >>
  simp[in_range_top]
QED

(* ===== OR soundness ===== *)

Theorem eval_range_or_sound:
  ∀r1 r2 w1 w2.
    in_range r1 w1 ∧ in_range r2 w2 ⇒
    in_range (eval_range_or r1 r2) (word_or w1 w2)
Proof
  rpt strip_tac >> imp_res_tac range_not_bottom >>
  simp[eval_range_or_def] >>
  IF_CASES_TAC
  >- (imp_res_tac range_constant_value >> simp[in_range_constant]) >>
  IF_CASES_TAC
  >- (imp_res_tac range_constant_value >> simp[i2w_0, wordsTheory.WORD_OR_CLAUSES]) >>
  IF_CASES_TAC
  >- (imp_res_tac range_constant_value >> simp[i2w_0, wordsTheory.WORD_OR_CLAUSES]) >>
  IF_CASES_TAC
  >- (imp_res_tac range_constant_value >>
      simp[wrap256_all_ones, wordsTheory.WORD_NEG_1,
           wordsTheory.WORD_OR_CLAUSES, in_range_constant, w2i_UINT_MAXw, w2i_minus_1]) >>
  IF_CASES_TAC
  >- (imp_res_tac range_constant_value >>
      simp[wrap256_all_ones, wordsTheory.WORD_NEG_1,
           wordsTheory.WORD_OR_CLAUSES, in_range_constant, w2i_UINT_MAXw, w2i_minus_1]) >>
  simp[in_range_top]
QED

(* ===== Int division toolkit ===== *)

(* Integer division monotonicity: x ≤ y ⇒ x/m ≤ y/m for 0 < m *)
Triviality int_div_le_mono:
  ∀(m:int) (x:int) (y:int). 0 < m ∧ x ≤ y ⇒ x / m ≤ y / m
Proof
  rpt strip_tac >> SPOSE_NOT_THEN ASSUME_TAC >>
  `y / m + 1 ≤ x / m` by intLib.ARITH_TAC >>
  `m ≠ (0:int)` by intLib.ARITH_TAC >>
  `x = x / m * m + x % m` by metis_tac[integerTheory.INT_DIVISION] >>
  `y = y / m * m + y % m` by metis_tac[integerTheory.INT_DIVISION] >>
  `0 ≤ x % m ∧ x % m < m` by (
    `if m < 0 then m < x % m ∧ x % m ≤ 0 else 0 ≤ x % m ∧ x % m < m`
      by metis_tac[integerTheory.INT_DIVISION] >>
    `¬(m < 0)` by intLib.ARITH_TAC >> fs[]) >>
  `0 ≤ y % m ∧ y % m < m` by (
    `if m < 0 then m < y % m ∧ y % m ≤ 0 else 0 ≤ y % m ∧ y % m < m`
      by metis_tac[integerTheory.INT_DIVISION] >>
    `¬(m < 0)` by intLib.ARITH_TAC >> fs[]) >>
  `m * (y / m + 1) ≤ m * (x / m)` by fs[integerTheory.INT_LE_MONO] >>
  intLib.ARITH_TAC
QED

(* Denominator monotonicity for nat DIV *)
Triviality nat_div_le_mono_denom:
  ∀a b x. 0 < a ∧ a ≤ b ⇒ x DIV b ≤ x DIV a
Proof
  rpt strip_tac >>
  `0 < b` by DECIDE_TAC >>
  simp[arithmeticTheory.X_LE_DIV] >>
  `(x DIV b) * b ≤ x` by simp[dividesTheory.DIV_MULT_LE] >>
  `(x DIV b) * a ≤ (x DIV b) * b` by
    (irule arithmeticTheory.LESS_MONO_MULT2 >> DECIDE_TAC) >>
  DECIDE_TAC
QED

(* Denominator monotonicity for int division *)
Triviality int_div_le_mono_denom:
  ∀(a:int) (b:int) (x:int). 0 < a ∧ a ≤ b ∧ 0 ≤ x ⇒ x / b ≤ x / a
Proof
  rpt strip_tac >>
  `0 ≤ a ∧ 0 ≤ b` by intLib.ARITH_TAC >>
  imp_res_tac integerTheory.NUM_POSINT_EXISTS >> gvs[] >>
  fs[integerTheory.INT_DIV, integerTheory.INT_LE,
     integerTheory.INT_LT, integerTheory.INT_INJ] >>
  metis_tac[nat_div_le_mono_denom]
QED

(* x / d ≤ x for non-negative x and d ≥ 1 *)
Triviality int_div_le_dividend:
  ∀(x:int) (d:int). 0 ≤ x ∧ 1 ≤ d ⇒ x / d ≤ x
Proof
  rpt strip_tac >>
  `x / d ≤ x / 1` suffices_by simp[integerTheory.INT_DIV_1] >>
  irule int_div_le_mono_denom >> intLib.ARITH_TAC
QED

Triviality range_as_constant_word:
  ∀r w c. in_range r w ∧ vr_as_constant r = SOME c ⇒ w = i2w c
Proof
  Cases >> simp[vr_as_constant_def] >> rpt strip_tac >>
  gvs[REWRITE_RULE [vr_constant_def] in_range_constant_word]
QED

Triviality range_wrapped_constant:
  ∀r w d. in_range r w ∧ OPTION_MAP wrap256 (vr_as_constant r) = SOME d ⇒
    d = &w2n w
Proof
  rpt strip_tac >> Cases_on `vr_as_constant r` >> gvs[] >>
  drule_all range_as_constant_word >> simp[w2n_i2w_wrap256]
QED

Triviality range_signed_constant:
  ∀r w d. in_range r w ∧ OPTION_MAP wrap256_signed (vr_as_constant r) = SOME d ⇒
    d = w2i w
Proof
  rpt strip_tac >> Cases_on `vr_as_constant r` >> gvs[] >>
  drule_all range_as_constant_word >> simp[w2i_i2w_wrap256]
QED

Triviality in_range_iv_unsigned:
  ∀lo hi w. lo ≤ &w2n w ∧ &w2n w ≤ hi ⇒ in_range (vr_iv lo hi) w
Proof
  rpt strip_tac >> `¬(lo > hi)` by intLib.ARITH_TAC >>
  simp[vr_iv_def, in_range_unsigned_intro]
QED

Triviality in_range_iv_signed:
  ∀lo hi w. lo ≤ w2i w ∧ w2i w ≤ hi ⇒ in_range (vr_iv lo hi) w
Proof
  rpt strip_tac >> `¬(lo > hi)` by intLib.ARITH_TAC >>
  simp[vr_iv_def, in_range_signed_intro]
QED

(* Pointwise ≤ implies SUM ≤ *)
Triviality sum_le_mono[local]:
  ∀n f g. (∀i. i < n ⇒ f i ≤ g i) ⇒ SUM n f ≤ SUM n g
Proof
  Induct >> simp[sum_numTheory.SUM_def] >>
  rpt strip_tac >> irule arithmeticTheory.LESS_EQ_LESS_EQ_MONO >>
  simp[]
QED

(* w2n(a && b) ≤ w2n b: AND can only clear bits, never set them *)
Triviality w2n_word_and_le:
  ∀(a:'a word) (b:'a word). w2n (a && b) ≤ w2n b
Proof
  rpt gen_tac >>
  simp[wordsTheory.w2n_def, wordsTheory.word_and_def,
       fcpTheory.FCP_BETA] >>
  irule sum_le_mono >> rpt strip_tac >>
  simp[bitTheory.SBIT_def, fcpTheory.FCP_BETA] >> rw[]
QED

(* ===== BYTE soundness ===== *)

Triviality w2n_and_255:
  ∀w:256 word. w2n (w && 255w) = w2n w MOD 256
Proof
  Cases >>
  simp[Q.SPEC `8` wordsTheory.WORD_AND_EXP_SUB1 |> SIMP_RULE (srw_ss()) [],
       wordsTheory.w2n_n2w, wordsTheory.dimword_def, dim256,
       arithmeticTheory.MOD_MOD] >>
  `n MOD 256 < 256` by simp[] >> DECIDE_TAC
QED

Triviality byte_result_unsigned:
  ∀w:256 word. ∀n.
    (&w2n (w ⋙ n && 255w) : int) = (&w2n w / &(2 ** n)) % 256
Proof
  simp[w2n_and_255, wordsTheory.w2n_lsr, integerTheory.INT_DIV,
       integerTheory.INT_MOD]
QED

Triviality in_range_vr_bytes_range_0w:
  in_range (vr_bytes_range 1) (0w:256 word)
Proof
  simp[vr_bytes_range_def] >> irule in_range_unsigned_intro >> simp[]
QED

Triviality in_range_vr_bytes_range_and_255:
  ∀(w:256 word) n. in_range (vr_bytes_range 1) (w ⋙ n && 255w)
Proof
  rpt gen_tac >> simp[vr_bytes_range_def] >>
  irule in_range_unsigned_intro >> simp[w2n_and_255] >>
  `w2n (w ⋙ n) MOD 256 < 256` by simp[] >>
  DECIDE_TAC
QED

Triviality int_div_div_byte:
  ∀x p:int. 0 ≤ x ∧ 0 < p ⇒ x / p / 256 = x / (p * 256)
Proof
  rpt strip_tac >>
  `x = &Num x ∧ p = &Num p` by intLib.ARITH_TAC >>
  `0 < Num p ∧ Num p ≠ 0` by intLib.ARITH_TAC >>
  `Num p * 256 ≠ 0` by simp[] >>
  ONCE_REWRITE_TAC[ASSUME ``x = &Num x``, ASSUME ``p = &Num p``] >>
  ASM_SIMP_TAC std_ss [integerTheory.INT_DIV, integerTheory.INT_MUL,
    integerTheory.INT_INJ, arithmeticTheory.DIV_DIV_DIV_MULT,
    EQT_ELIM (EVAL ``0 < (256:num)``), EQT_ELIM (EVAL ``(256:num) ≠ 0``)]
QED

Triviality int_mod_byte_mono:
  ∀a b c:int. a ≤ b ∧ b ≤ c ∧ a / 256 = c / 256 ⇒
    a % 256 ≤ b % 256 ∧ b % 256 ≤ c % 256
Proof
  rpt strip_tac >>
  `a / 256 ≤ b / 256 ∧ b / 256 ≤ c / 256` by
    simp[int_div_le_mono] >>
  `b / 256 = a / 256` by intLib.ARITH_TAC >>
  mp_tac (Q.SPEC `a` (SIMP_RULE (srw_ss()) [] (Q.SPEC `256` integerTheory.INT_DIVISION))) >>
  mp_tac (Q.SPEC `b` (SIMP_RULE (srw_ss()) [] (Q.SPEC `256` integerTheory.INT_DIVISION))) >>
  mp_tac (Q.SPEC `c` (SIMP_RULE (srw_ss()) [] (Q.SPEC `256` integerTheory.INT_DIVISION))) >>
  simp[] >> intLib.ARITH_TAC
QED

Theorem eval_range_byte_sound:
  ∀r1 r2 (w1:256 word) (w2:256 word).
    in_range r1 w1 ∧ in_range r2 w2 ⇒
    in_range (eval_range_byte r1 r2)
      (if w2n w1 ≥ 32 then 0w
       else word_and (word_lsr w2 ((31 − w2n w1) * 8)) (n2w 255))
Proof
  rpt strip_tac >> imp_res_tac range_not_bottom >>
  simp[eval_range_byte_def] >>
  Cases_on `OPTION_MAP wrap256 (vr_as_constant r1)`
  >- (simp[] >> IF_CASES_TAC >>
      simp[in_range_vr_bytes_range_0w, in_range_vr_bytes_range_and_255]) >>
  drule_all range_wrapped_constant >> disch_then SUBST_ALL_TAC >> simp[] >>
  Cases_on `w2n w1 ≥ 32`
  >- simp[in_range_constant, word_0_w2i, integerTheory.INT_GE] >>
  simp[integerTheory.INT_GE, LET_THM] >>
  IF_CASES_TAC
  >- (
    `vr_lo r2 ≤ &w2n w2 ∧ &w2n w2 ≤ vr_hi r2` by
      metis_tac[range_unsigned_bounds, integerTheory.int_ge] >>
    qabbrev_tac `p = &(2 ** (8 * (31 - w2n w1))) : int` >>
    `0 < p` by simp[Abbr `p`, arithmeticTheory.EXP_POS] >>
    `(&w2n (w2 ⋙ (8 * (31 - w2n w1)) && 255w) : int) =
      (&w2n w2 / p) % 256` by simp[byte_result_unsigned, Abbr `p`] >>
    IF_CASES_TAC
    >- (
      `0 ≤ &w2n w2 ∧ &w2n w2 < p` by
        (qpat_x_assum `Abbrev _` kall_tac >>
         qpat_x_assum `_ = (_ / _) % _` kall_tac >>
         simp[] >> intLib.ARITH_TAC) >>
      `(&w2n w2 : int) / p = 0` by
        (qpat_x_assum `Abbrev _` kall_tac >>
         qpat_x_assum `_ = (_ / _) % _` kall_tac >>
         `p = &Num p` by intLib.ARITH_TAC >>
         `w2n w2 < Num p ∧ Num p ≠ 0` by intLib.ARITH_TAC >>
         ONCE_REWRITE_TAC[ASSUME ``p = &Num p``] >>
         simp[integerTheory.INT_DIV, arithmeticTheory.LESS_DIV_EQ_ZERO]) >>
      `w2n (w2 ⋙ (8 * (31 - w2n w1)) && 255w) = 0` by
        fs[] >>
      fs[in_range_constant, wordsTheory.w2n_eq_0]) >>
    IF_CASES_TAC
    >- (
      irule in_range_iv_unsigned >> simp[] >>
      irule int_mod_byte_mono >>
      conj_tac
      >- (
        `0 ≤ vr_lo r2 ∧ 0 ≤ vr_hi r2` by
          (fs[] >> metis_tac[integerTheory.INT_LE_TRANS]) >>
        simp[int_div_div_byte, Abbr `p`, integerTheory.INT_MUL]) >>
      conj_tac >> irule int_div_le_mono >> simp[]) >>
    simp[in_range_vr_bytes_range_and_255]) >>
  simp[in_range_vr_bytes_range_and_255]
QED

(* For x ≤ 0 and d ≥ 1, x/d ≥ x (division moves toward 0) *)
Triviality int_div_neg_ge:
  ∀(x:int) (d:int). x ≤ 0 ∧ 1 ≤ d ⇒ x ≤ x / d
Proof
  rpt strip_tac >>
  `d ≠ 0:int` by intLib.ARITH_TAC >> `0 < d` by intLib.ARITH_TAC >>
  Cases_on `x = 0` >- (simp[integerTheory.INT_DIV_0]) >>
  (* x < 0 case: use int_div definition *)
  `x < 0` by intLib.ARITH_TAC >>
  `¬(0 ≤ x)` by intLib.ARITH_TAC >>
  mp_tac (Q.SPECL [`x`, `d`] integerTheory.int_div) >> simp[] >>
  disch_then kall_tac >>
  (* x / d = -&(Num(-x) DIV Num d) + correction where correction ∈ {0, -1} *)
  `0 < Num d` by intLib.ARITH_TAC >>
  `Num (-x) DIV Num d ≤ Num (-x)` by
    simp[arithmeticTheory.DIV_LESS_EQ] >>
  `x = -&(Num (-x))` by intLib.ARITH_TAC >>
  qabbrev_tac `n = Num (-x)` >>
  pop_assum kall_tac >> pop_assum SUBST_ALL_TAC >>
  (* Goal: -&n ≤ -&(n DIV Num d) + correction *)
  simp[integerTheory.INT_LE_NEG]  >>
  Cases_on `n MOD Num d = 0` >> simp[] >>
  (* MOD≠0 case: need n DIV Num d + 1 ≤ n. Use DIV_LESS for d≥2. *)
  `0 < n` by intLib.ARITH_TAC >>
  `1 < Num d` by (Cases_on `Num d = 1` >- fs[] >> DECIDE_TAC) >>
  `n DIV Num d < n` by simp[arithmeticTheory.DIV_LESS] >>
  intLib.ARITH_TAC
QED

(* Quotient/remainder bridge lemmas are in rangeEvalWordOpsTheory. *)


(* ===== Unsigned DIV and MOD soundness ===== *)

Triviality word_div_unsigned:
  ∀w1 w2 : 256 word. w2 ≠ 0w ⇒
    (&w2n (w1 // w2) : int) = &w2n w1 / &w2n w2
Proof
  rpt strip_tac >>
  `w2n w2 ≠ 0` by simp[wordsTheory.w2n_eq_0] >>
  `w2n w1 DIV w2n w2 < dimword(:256)` by
    (mp_tac (Q.SPEC `w1` (INST_TYPE [alpha |-> ``:256``] wordsTheory.w2n_lt)) >>
     `w2n w1 DIV w2n w2 ≤ w2n w1` by simp[arithmeticTheory.DIV_LESS_EQ] >>
     DECIDE_TAC) >>
  simp[wordsTheory.word_div_def, wordsTheory.w2n_n2w,
       arithmeticTheory.LESS_MOD, integerTheory.INT_DIV]
QED

Theorem eval_range_div_sound:
  ∀r1 r2 (w1:256 word) (w2:256 word).
    in_range r1 w1 ∧ in_range r2 w2 ⇒
    in_range (eval_range_div r1 r2) (if w2 = 0w then 0w else w1 // w2)
Proof
  rpt strip_tac >> imp_res_tac range_not_bottom >>
  simp[eval_range_div_def] >>
  Cases_on `OPTION_MAP wrap256 (vr_as_constant r2)`
  >- simp[in_range_top] >>
  drule_all range_wrapped_constant >> disch_then SUBST_ALL_TAC >>
  Cases_on `w2 = 0w`
  >- simp[in_range_constant, word_0_w2i] >>
  simp[wordsTheory.w2n_eq_0] >> IF_CASES_TAC
  >- simp[in_range_top] >>
  `vr_lo r1 ≤ &w2n w1 ∧ &w2n w1 ≤ vr_hi r1` by
    (irule range_unsigned_bounds >> simp[] >> intLib.ARITH_TAC) >>
  `0 < (&w2n w2 : int)` by simp[GSYM arithmeticTheory.NOT_ZERO_LT_ZERO, wordsTheory.w2n_eq_0] >>
  irule in_range_iv_unsigned >> ASM_SIMP_TAC std_ss [word_div_unsigned] >>
  conj_tac >> irule int_div_le_mono >> simp[]
QED

Theorem eval_range_mod_sound:
  ∀r1 r2 (w1:256 word) (w2:256 word).
    in_range r1 w1 ∧ in_range r2 w2 ⇒
    in_range (eval_range_mod r1 r2) (if w2 = 0w then 0w else word_mod w1 w2)
Proof
  rpt strip_tac >> imp_res_tac range_not_bottom >>
  simp[eval_range_mod_def] >>
  Cases_on `OPTION_MAP wrap256 (vr_as_constant r2)`
  >- simp[in_range_top] >>
  drule_all range_wrapped_constant >> disch_then SUBST_ALL_TAC >>
  Cases_on `w2 = 0w`
  >- simp[in_range_constant, word_0_w2i] >>
  simp[wordsTheory.w2n_eq_0] >>
  irule in_range_iv_unsigned >>
  `w2n w2 ≠ 0` by simp[wordsTheory.w2n_eq_0] >>
  `w2n w1 MOD w2n w2 < w2n w2` by simp[] >>
  `w2n w1 MOD w2n w2 < dimword(:256)` by
    (mp_tac (Q.SPEC `w2` (INST_TYPE [alpha |-> ``:256``] wordsTheory.w2n_lt)) >>
     DECIDE_TAC) >>
  simp[wordsTheory.word_mod_def, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
  intLib.ARITH_TAC
QED

(* ===== AND soundness ===== *)

Triviality range_and_mask:
  ∀r w (c : 256 word).
    in_range r w ⇒
    in_range
      (if &w2n c = UINT256_MAX_int then r
       else if vr_lo r < 0 then vr_iv 0 (&w2n c)
       else vr_iv 0 (int_min (vr_hi r) (&w2n c)))
      (word_and c w)
Proof
  rpt strip_tac >> IF_CASES_TAC
  >- (
    `c = -1w` by
      ( `(i2w (&w2n c) : 256 word) = c` by simp[i2w_w2n] >>
        `(i2w UINT256_MAX_int : 256 word) = -1w` by
          REWRITE_TAC[UINT256_MAX_def, i2w_UINT_MAX, wordsTheory.WORD_NEG_1] >>
        metis_tac[]) >>
    simp[wordsTheory.WORD_NEG_1, wordsTheory.WORD_AND_CLAUSES]) >>
  `w2n (word_and c w) ≤ w2n c` by
    (ONCE_REWRITE_TAC[wordsTheory.WORD_AND_COMM] >> simp[w2n_word_and_le]) >>
  IF_CASES_TAC
  >- (irule in_range_iv_unsigned >> simp[]) >>
  `vr_lo r ≤ &w2n w ∧ &w2n w ≤ vr_hi r` by
    (irule range_unsigned_bounds >> simp[] >> intLib.ARITH_TAC) >>
  `w2n (word_and c w) ≤ w2n w` by simp[w2n_word_and_le] >>
  irule in_range_iv_unsigned >>
  simp[integerTheory.INT_MIN] >> intLib.ARITH_TAC
QED

Theorem eval_range_and_sound:
  ∀r1 r2 w1 w2.
    in_range r1 w1 ∧ in_range r2 w2 ⇒
    in_range (eval_range_and r1 r2) (word_and w1 w2)
Proof
  rpt strip_tac >> imp_res_tac range_not_bottom >>
  simp[eval_range_and_def, LET_THM] >>
  IF_CASES_TAC
  >- (
    `w1 = i2w (vr_lo r1)` by metis_tac[range_constant_value] >>
    `wrap256 (vr_lo r1) = &w2n w1` by simp[w2n_i2w_wrap256] >>
    simp[] >> irule range_and_mask >> simp[]) >>
  IF_CASES_TAC
  >- (
    `w2 = i2w (vr_lo r2)` by metis_tac[range_constant_value] >>
    `wrap256 (vr_lo r2) = &w2n w2` by simp[w2n_i2w_wrap256] >>
    ONCE_REWRITE_TAC[wordsTheory.WORD_AND_COMM] >>
    simp[] >> irule range_and_mask >> simp[]) >>
  simp[in_range_top]
QED

Theorem eval_range_shr_sound:
  ∀r1 r2 w1 w2.
    in_range r1 w1 ∧ in_range r2 w2 ⇒
    in_range (eval_range_shr r1 r2) (word_lsr w2 (w2n w1))
Proof
  rpt strip_tac >> imp_res_tac range_not_bottom >>
  simp[eval_range_shr_def] >>
  Cases_on `OPTION_MAP wrap256 (vr_as_constant r1)`
  >- simp[in_range_top] >>
  drule_all range_wrapped_constant >> disch_then SUBST_ALL_TAC >>
  simp[integerTheory.int_ge, integerTheory.NUM_OF_INT] >>
  IF_CASES_TAC
  >- simp[wordsTheory.LSR_LIMIT, dim256, in_range_constant, word_0_w2i] >>
  IF_CASES_TAC >- simp[in_range_top] >>
  `vr_lo r2 ≤ &w2n w2 ∧ &w2n w2 ≤ vr_hi r2` by
    (irule range_unsigned_bounds >> simp[] >> intLib.ARITH_TAC) >>
  irule in_range_iv_unsigned >>
  REWRITE_TAC[wordsTheory.w2n_lsr] >>
  `2 ** w2n w1 ≠ 0` by simp[] >>
  ASM_SIMP_TAC std_ss [GSYM integerTheory.INT_DIV] >>
  conj_tac >> irule int_div_le_mono >> simp[]
QED

(* ===== SDIV soundness ===== *)

(*
 * sdiv helpers: exclude the INT_MINw / i2w(-1) overflow case.
 * Both const_const and const_const_neg need the same overflow exclusion.
 * Factor out the shared reasoning.
 *)
val INT_MIN_eq_INT256_MIN = prove(
  ``integer_word$INT_MIN(:256) = INT256_MIN``,
  simp[integer_wordTheory.INT_MIN_def, INT256_MIN_def, INT256_MAX_def,
       integer_wordTheory.INT_MAX_def, wordsTheory.INT_MIN_def, dim256]);
val w2i_INT_MINw_eq =
  REWRITE_RULE [INT_MIN_eq_INT256_MIN]
    (INST_TYPE [alpha |-> ``:256``] integer_wordTheory.w2i_INT_MINw);
  (* ⊢ w2i INT_MINw = INT256_MIN *)
val w2i_i2w_neg1_256 = prove(
  ``w2i (i2w (-1) : 256 word) = -1``,
  mp_tac w2i_i2w_256 >> simp[INT256_MIN_def, INT256_MAX_def,
    integer_wordTheory.INT_MAX_def, integer_wordTheory.INT_MIN_def,
    wordsTheory.INT_MIN_def, dim256] >> intLib.ARITH_TAC);

val sdiv_not_overflow_tac =
  strip_tac >> gvs[] >> fs[w2i_INT_MINw_eq, w2i_i2w_neg1_256];

Triviality sdiv_const_const[local]:
  ∀(w1:256 word) (w2:256 word) i i'.
    w2i w1 = i ∧ w2i w2 = i' ∧ w2 ≠ 0w ∧ i' ≠ 0 ∧
    (i = INT256_MIN ⇒ i' ≠ -1) ∧
    ((i < 0) ⇔ (i' < 0)) ⇒
    w2i (w1 / w2) = ABS i / ABS i'
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`w1`, `w2`] w2i_word_quot) >>
  impl_tac >- (conj_tac >- simp[] >> sdiv_not_overflow_tac) >>
  strip_tac >> gvs[] >> simp[quot_sign_abs]
QED

Triviality sdiv_const_const_neg[local]:
  ∀(w1:256 word) (w2:256 word) i i'.
    w2i w1 = i ∧ w2i w2 = i' ∧ w2 ≠ 0w ∧ i' ≠ 0 ∧
    (i = INT256_MIN ⇒ i' ≠ -1) ∧
    ((i < 0) ⇎ (i' < 0)) ⇒
    w2i (w1 / w2) = -1 * (ABS i / ABS i')
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`w1`, `w2`] w2i_word_quot) >>
  impl_tac >- (conj_tac >- simp[] >> sdiv_not_overflow_tac) >>
  strip_tac >> gvs[] >> simp[quot_sign_abs]
QED


Triviality sdiv_range_nonneg[local]:
  ∀(w1:256 word) (w2:256 word) lo hi d.
    lo ≤ w2i w1 ∧ w2i w1 ≤ hi ∧ w2i w2 = d ∧ w2 ≠ 0w ∧
    lo ≥ 0 ∧ d > 0 ⇒
    lo / d ≤ w2i (w1 / w2) ∧ w2i (w1 / w2) ≤ hi / d
Proof
  rpt gen_tac >> strip_tac >> gvs[int_ge, int_gt] >>
  `0 ≤ w2i w1` by
    (irule integerTheory.INT_LE_TRANS >> qexists_tac `lo` >> simp[int_ge]) >>
  `0 < w2i w2` by simp[int_gt] >>
  mp_tac (Q.SPECL [`w1`, `w2`] w2i_word_quot) >>
  impl_tac >- (conj_tac >- simp[] >> sdiv_not_overflow_tac) >>
  strip_tac >> gvs[] >>
  simp[nonneg_quot_eq] >>
  conj_tac >> irule int_div_le_mono >> simp[]
QED

Triviality sdiv_range_neg[local]:
  ∀(w1:256 word) (w2:256 word) lo hi d.
    lo ≤ w2i w1 ∧ w2i w1 ≤ hi ∧ w2i w2 = d ∧ w2 ≠ 0w ∧
    hi < 0 ∧ d > 0 ⇒
    -(ABS lo / d) ≤ w2i (w1 / w2) ∧ w2i (w1 / w2) ≤ -(ABS hi / d)
Proof
  rpt gen_tac >> strip_tac >> gvs[int_ge, int_gt] >>
  `w2i w1 < 0` by
    (irule integerTheory.INT_LET_TRANS >> qexists_tac `hi` >> simp[]) >>
  `lo < 0` by
    (irule integerTheory.INT_LET_TRANS >> qexists_tac `w2i w1` >> simp[]) >>
  `0 < w2i w2` by simp[int_gt] >>
  (* Bound quotients before introducing the word bridge. *)
  `lo quot w2i w2 ≤ w2i w1 quot w2i w2 ∧
   w2i w1 quot w2i w2 ≤ hi quot w2i w2` by
    (conj_tac >> irule quot_mono_pos_denom >> simp[]) >>
  mp_tac (Q.SPECL [`w1`, `w2`] w2i_word_quot) >>
  impl_tac >- (conj_tac >- simp[] >> sdiv_not_overflow_tac) >>
  strip_tac >> gvs[neg_quot_eq]
QED

Triviality sdiv_range_mixed[local]:
  ∀(w1:256 word) (w2:256 word) lo hi d.
    lo ≤ w2i w1 ∧ w2i w1 ≤ hi ∧ w2i w2 = d ∧ w2 ≠ 0w ∧
    lo < 0 ∧ hi ≥ 0 ∧ d > 0 ⇒
    -(ABS lo / d) ≤ w2i (w1 / w2) ∧ w2i (w1 / w2) ≤ hi / d
Proof
  rpt gen_tac >> strip_tac >> gvs[int_ge, int_gt] >>
  `0 < w2i w2` by simp[int_gt] >>
  `0 ≤ hi` by simp[int_ge] >>
  `lo quot w2i w2 ≤ w2i w1 quot w2i w2 ∧
   w2i w1 quot w2i w2 ≤ hi quot w2i w2` by
    (conj_tac >> irule quot_mono_pos_denom >> simp[]) >>
  mp_tac (Q.SPECL [`w1`, `w2`] w2i_word_quot) >>
  impl_tac >- (conj_tac >- simp[] >> sdiv_not_overflow_tac) >>
  strip_tac >> gvs[neg_quot_eq, nonneg_quot_eq]
QED

Theorem eval_range_sdiv_sound:
  ∀r1 r2 (w1:256 word) (w2:256 word).
    in_range r1 w1 ∧ in_range r2 w2 ⇒
    in_range (eval_range_sdiv r1 r2) (if w2 = 0w then 0w else w1 / w2)
Proof
  rpt strip_tac >> imp_res_tac range_not_bottom >>
  simp[eval_range_sdiv_def] >>
  Cases_on `OPTION_MAP wrap256_signed (vr_as_constant r2)`
  >- simp[in_range_top] >>
  drule_all range_signed_constant >> disch_then SUBST_ALL_TAC >>
  Cases_on `w2 = 0w`
  >- simp[in_range_constant, word_0_w2i] >>
  simp[w2i_eq_0, LET_THM] >>
  IF_CASES_TAC
  >- (
    `w1 = i2w (vr_lo r1)` by metis_tac[range_constant_value] >>
    `wrap256_signed (vr_lo r1) = w2i w1` by simp[w2i_i2w_wrap256] >>
    simp[] >>
    IF_CASES_TAC
    >- (
      `(i2w (vr_lo r1) : 256 word) = INT_MINw ∧ w2 = i2w (-1)` by
        metis_tac[w2i_11, w2i_INT_MINw_eq, w2i_i2w_neg1_256] >>
      simp[sdiv_overflow, in_range_constant, w2i_INT_MINw_eq]) >>
    IF_CASES_TAC
    >- (simp[in_range_constant] >> disj1_tac >> irule sdiv_const_const_neg >> simp[w2i_eq_0] >> metis_tac[]) >>
    simp[in_range_constant] >>
    disj1_tac >> irule sdiv_const_const >> simp[w2i_eq_0] >> metis_tac[]) >>
  IF_CASES_TAC >- simp[in_range_top] >>
  IF_CASES_TAC >- (
    `vr_lo r1 ≤ w2i w1 ∧ w2i w1 ≤ vr_hi r1` by
      (irule range_signed_bounds >> simp[] >> intLib.ARITH_TAC) >>
    IF_CASES_TAC
    >- (irule in_range_iv_signed >> irule sdiv_range_nonneg >> simp[]) >>
    IF_CASES_TAC
    >- (irule in_range_iv_signed >> irule sdiv_range_neg >> simp[]) >>
    irule in_range_iv_signed >> irule sdiv_range_mixed >>
    simp[] >> intLib.ARITH_TAC) >>
  simp[in_range_top]
QED

(* ===== SMOD soundness ===== *)

(* Pure integer helpers for remainder bounds *)
val w2i_word_rem_256 =
  INST_TYPE [alpha |-> ``:256``] w2i_word_rem;

Triviality rem_nonneg_le[local]:
  ∀(a:int) d. d ≠ 0 ∧ 0 ≤ a ⇒ a rem d ≤ a
Proof
  rpt strip_tac >>
  drule integerTheory.NUM_POSINT_EXISTS >>
  disch_then (qx_choose_then `n` SUBST_ALL_TAC) >>
  Cases_on `d` >>
  gvs[integerTheory.INT_REM_NEG, integerTheory.INT_REM,
      arithmeticTheory.MOD_LESS_EQ]
QED

Triviality rem_nonpos_ge[local]:
  ∀(a:int) d. d ≠ 0 ∧ a ≤ 0 ⇒ a ≤ a rem d
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`-a`, `d`] rem_nonneg_le) >>
  simp[integerTheory.INT_NEG_GE0, integerTheory.INT_REM_NEG,
       integerTheory.INT_LE_NEG]
QED

(* Discard the quotient equation before using remainder bounds. *)
Triviality rem_abs_bounds[local]:
  ∀(a:int) d. d ≠ 0 ⇒
    1 - ABS d ≤ a rem d ∧ a rem d ≤ ABS d - 1
Proof
  rpt gen_tac >> strip_tac >>
  drule integerTheory.INT_REMQUOT >>
  disch_then (qspec_then `a` (mp_tac o CONJUNCT2 o CONJUNCT2)) >>
  PURE_ONCE_REWRITE_TAC [CONJUNCT1 (SPEC_ALL integerTheory.INT_ABS_LT)] >>
  MATCH_ACCEPT_TAC (intLib.ARITH_PROVE
    ``∀(r:int) b. r < b ∧ -b < r ⇒ 1 - b ≤ r ∧ r ≤ b - 1``)
QED

(* Shared tactic: bridge word_rem to int rem, abstract to pure ints *)
val smod_bridge_tac =
  drule w2i_word_rem_256 >> strip_tac >> gvs[] >>
  qabbrev_tac `a = w2i w1` >> qabbrev_tac `b = w2i w2` >>
  `b ≠ 0` by simp[markerTheory.Abbrev_def] >>
  qpat_x_assum `∀x. _` kall_tac >>
  qpat_x_assum `Abbrev (a = _)` kall_tac >>
  qpat_x_assum `Abbrev (b = _)` kall_tac >>
  qpat_x_assum `w2 ≠ _` kall_tac;

(* Helper: nonneg dividend *)
Triviality smod_range_nonneg[local]:
  ∀(w1:256 word) (w2:256 word) lo hi d.
    lo ≤ w2i w1 ∧ w2i w1 ≤ hi ∧ w2i w2 = d ∧ w2 ≠ 0w ∧
    d ≠ 0 ∧ lo ≥ 0 ⇒
    0 ≤ w2i (word_rem w1 w2) ∧
    w2i (word_rem w1 w2) ≤ int_min (ABS d - 1) hi
Proof
  rpt gen_tac >> strip_tac >> smod_bridge_tac >>
  `0 ≤ a` by
    (irule integerTheory.INT_LE_TRANS >> qexists_tac `lo` >> fs[int_ge]) >>
  `0 ≤ a rem b` by
    (Cases_on `a = 0` >- simp[integerTheory.INT_REM0] >>
     `0 < a` by gvs[integerTheory.INT_LE_LT] >>
     qpat_x_assum `b ≠ 0` (mp_tac o MATCH_MP integerTheory.INT_REMQUOT) >>
     disch_then (qspec_then `a` (mp_tac o CONJUNCT1 o CONJUNCT2)) >> simp[]) >>
  drule rem_abs_bounds >> disch_then (qspec_then `a` strip_assume_tac) >>
  `a rem b ≤ a` by (match_mp_tac rem_nonneg_le >> simp[]) >>
  `a rem b ≤ hi` by
    (irule integerTheory.INT_LE_TRANS >> qexists_tac `a` >> simp[]) >>
  simp[integerTheory.INT_MIN] >> IF_CASES_TAC >> simp[]
QED

(* Helper: nonpos dividend *)
Triviality smod_range_neg[local]:
  ∀(w1:256 word) (w2:256 word) lo hi d.
    lo ≤ w2i w1 ∧ w2i w1 ≤ hi ∧ w2i w2 = d ∧ w2 ≠ 0w ∧
    d ≠ 0 ∧ hi ≤ 0 ⇒
    int_max (1 - ABS d) lo ≤ w2i (word_rem w1 w2) ∧
    w2i (word_rem w1 w2) ≤ 0
Proof
  rpt gen_tac >> strip_tac >> smod_bridge_tac >>
  `a ≤ 0` by
    (irule integerTheory.INT_LE_TRANS >> qexists_tac `hi` >> simp[]) >>
  `a rem b ≤ 0` by
    (`¬(0 < a)` by simp[integerTheory.INT_NOT_LT] >>
     drule integerTheory.INT_REMQUOT >>
     disch_then (qspec_then `a` (mp_tac o CONJUNCT1 o CONJUNCT2)) >> simp[]) >>
  drule rem_abs_bounds >> disch_then (qspec_then `a` strip_assume_tac) >>
  `a ≤ a rem b` by (match_mp_tac rem_nonpos_ge >> simp[]) >>
  `lo ≤ a rem b` by
    (irule integerTheory.INT_LE_TRANS >> qexists_tac `a` >> simp[]) >>
  simp[integerTheory.INT_MAX] >> IF_CASES_TAC >> simp[]
QED

(* Helper: mixed sign dividend *)
Triviality smod_range_mixed[local]:
  ∀(w1:256 word) (w2:256 word) d.
    w2i w2 = d ∧ w2 ≠ 0w ∧ d ≠ 0 ⇒
    1 - ABS d ≤ w2i (word_rem w1 w2) ∧
    w2i (word_rem w1 w2) ≤ ABS d - 1
Proof
  rpt gen_tac >> strip_tac >> smod_bridge_tac >>
  irule rem_abs_bounds >> simp[]
QED

Theorem eval_range_smod_sound:
  ∀r1 r2 (w1:256 word) (w2:256 word).
    in_range r1 w1 ∧ in_range r2 w2 ⇒
    in_range (eval_range_smod r1 r2) (if w2 = 0w then 0w else word_rem w1 w2)
Proof
  rpt strip_tac >> imp_res_tac range_not_bottom >>
  simp[eval_range_smod_def] >>
  Cases_on `OPTION_MAP wrap256_signed (vr_as_constant r2)`
  >- simp[in_range_top] >>
  drule_all range_signed_constant >> disch_then SUBST_ALL_TAC >>
  Cases_on `w2 = 0w`
  >- simp[in_range_constant, word_0_w2i] >>
  simp[w2i_eq_0, LET_THM] >>
  IF_CASES_TAC
  >- (irule in_range_iv_signed >> irule smod_range_mixed >>
      simp[w2i_eq_0] >> intLib.ARITH_TAC) >>
  `vr_lo r1 ≤ w2i w1 ∧ w2i w1 ≤ vr_hi r1` by
    (irule range_signed_bounds >> simp[] >> intLib.ARITH_TAC) >>
  IF_CASES_TAC
  >- (irule in_range_iv_signed >> irule smod_range_nonneg >> simp[w2i_eq_0] >> qexists_tac `vr_lo r1` >> simp[]) >>
  IF_CASES_TAC
  >- (
    irule in_range_iv_signed >>
    `-(ABS (w2i w2) - 1) = 1 - ABS (w2i w2)` by intLib.ARITH_TAC >>
    simp[] >> irule smod_range_neg >> simp[w2i_eq_0] >> qexists_tac `vr_hi r1` >> simp[]) >>
  irule in_range_iv_signed >> irule smod_range_mixed >>
  simp[w2i_eq_0] >> intLib.ARITH_TAC
QED

(* ===== SHL soundness ===== *)

(* Helper: modular arithmetic for wrap256_signed *)
Triviality mod_dimword_nonneg[local]:
  ∀(v:int) M D. 0 ≤ v ∧ v < D ∧ D = 2 * M ∧ 0 < M ⇒
    (v + M) % D = if v < M then v + M else v - M
Proof
  rpt strip_tac >> IF_CASES_TAC >-
    (irule integerTheory.INT_LESS_MOD >> intLib.ARITH_TAC) >>
  `v + M = 1 * D + (v - M)` by intLib.ARITH_TAC >>
  pop_assum (fn eq => REWRITE_TAC[eq]) >>
  `(1 * D + (v - M)) % D = (v - M) % D` by
    (irule integerTheory.INT_MOD_ADD_MULTIPLES >> intLib.ARITH_TAC) >>
  pop_assum (fn eq => REWRITE_TAC[eq]) >>
  irule integerTheory.INT_LESS_MOD >> intLib.ARITH_TAC
QED

(* wrap256_signed monotonicity on nonneg interval without wrap inversion *)
Triviality wrap256_signed_mono_nonneg[local]:
  ∀(a:int) b c.
    0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c < &dimword(:256) ∧
    wrap256_signed a ≤ wrap256_signed c ⇒
    wrap256_signed a ≤ wrap256_signed b ∧
    wrap256_signed b ≤ wrap256_signed c
Proof
  rpt gen_tac >> strip_tac >>
  RULE_ASSUM_TAC (REWRITE_RULE [wrap256_alt]) >>
  simp[wrap256_alt] >>
  qabbrev_tac `M = &INT_MIN(:256):int` >>
  `0 < M` by (simp[Abbr `M`] >>
    mp_tac (INST_TYPE [alpha |-> ``:256``] wordsTheory.ZERO_LT_INT_MIN) >> simp[]) >>
  `&dimword(:256) = 2 * M` by
    simp[Abbr `M`, wordsTheory.dimword_IS_TWICE_INT_MIN] >>
  `(a + M) % &dimword(:256) = if a < M then a + M else a - M` by
    (irule mod_dimword_nonneg >> simp[] >> intLib.ARITH_TAC) >>
  `(b + M) % &dimword(:256) = if b < M then b + M else b - M` by
    (irule mod_dimword_nonneg >> simp[] >> intLib.ARITH_TAC) >>
  `(c + M) % &dimword(:256) = if c < M then c + M else c - M` by
    (irule mod_dimword_nonneg >> simp[] >> intLib.ARITH_TAC) >>
  ntac 3 (pop_assum SUBST_ALL_TAC) >>
  qpat_x_assum `Abbrev _` kall_tac >>
  qpat_x_assum `&dimword(:256) = _` (fn eq =>
    RULE_ASSUM_TAC (REWRITE_RULE [eq])) >>
  rpt IF_CASES_TAC >> gvs[] >> intLib.ARITH_TAC
QED

(* INT_DIV_MUL_LE: (a/b)*b ≤ a for 0 < b *)
Triviality int_div_mul_le[local]:
  ∀(a:int) b. 0 < b ⇒ a / b * b ≤ a
Proof
  rpt strip_tac >>
  `b ≠ 0i` by intLib.ARITH_TAC >>
  mp_tac (Q.SPEC `b` integerTheory.INT_DIVISION) >>
  impl_tac >- simp[] >>
  disch_then (qspec_then `a` strip_assume_tac) >>
  intLib.ARITH_TAC
QED

Triviality w2i_lsl_unsigned_wrap:
  ∀(w:256 word) n. w2i (w ≪ n) =
    wrap256_signed (&w2n w * &(2 ** n))
Proof
  rpt gen_tac >>
  REWRITE_TAC[GSYM w2i_i2w_wrap256, GSYM word_i2w_mul, i2w_w2n] >>
  simp[wordsTheory.WORD_MUL_LSL, wordsTheory.WORD_MULT_COMM, i2w_def]
QED

Triviality shl_core_sound:
  ∀(w:256 word) n lo hi.
    0 ≤ lo ∧ lo ≤ &w2n w ∧ &w2n w ≤ hi ∧
    hi ≤ UINT256_MAX_int / &(2 ** n) ∧
    wrap256_signed (lo * &(2 ** n)) ≤ wrap256_signed (hi * &(2 ** n)) ⇒
    in_range (vr_iv (wrap256_signed (lo * &(2 ** n)))
                    (wrap256_signed (hi * &(2 ** n)))) (w ≪ n)
Proof
  rpt strip_tac >>
  qabbrev_tac `p = &(2 ** n) : int` >>
  `0 < p` by simp[Abbr `p`] >>
  `0 ≤ lo * p` by simp[integerTheory.INT_LE_MUL] >>
  `lo * p ≤ &w2n w * p ∧ &w2n w * p ≤ hi * p` by
    (ONCE_REWRITE_TAC[integerTheory.INT_MUL_COMM] >>
     simp[integerTheory.INT_LE_MONO]) >>
  `hi * p ≤ UINT256_MAX_int` by
    (irule integerTheory.INT_LE_TRANS >>
     qexists_tac `UINT256_MAX_int / p * p` >> conj_tac
     >- (ONCE_REWRITE_TAC[integerTheory.INT_MUL_COMM] >>
         simp[integerTheory.INT_LE_MONO]) >>
     irule int_div_mul_le >> simp[]) >>
  `hi * p < &dimword(:256)` by
    (irule integerTheory.INT_LET_TRANS >> qexists_tac `UINT256_MAX_int` >>
     simp[UINT256_MAX_def, integer_wordTheory.UINT_MAX_def,
          wordsTheory.dimword_def, dim256]) >>
  irule in_range_iv_signed >>
  REWRITE_TAC[w2i_lsl_unsigned_wrap] >>
  qpat_x_assum `Abbrev _` (fn th => REWRITE_TAC[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  irule wrap256_signed_mono_nonneg >> simp[]
QED

Theorem eval_range_shl_sound:
  ∀r1 r2 w1 w2.
    in_range r1 w1 ∧ in_range r2 w2 ⇒
    in_range (eval_range_shl r1 r2) (word_lsl w2 (w2n w1))
Proof
  rpt strip_tac >> imp_res_tac range_not_bottom >>
  simp[eval_range_shl_def] >>
  Cases_on `OPTION_MAP wrap256 (vr_as_constant r1)`
  >- simp[in_range_top] >>
  drule_all range_wrapped_constant >> disch_then SUBST_ALL_TAC >>
  simp[integerTheory.int_ge, integerTheory.NUM_OF_INT, LET_THM] >>
  IF_CASES_TAC
  >- simp[wordsTheory.LSL_LIMIT, dim256, in_range_constant, word_0_w2i] >>
  rpt IF_CASES_TAC >> simp[in_range_top] >>
  RULE_ASSUM_TAC (REWRITE_RULE [integerTheory.int_gt, integerTheory.INT_NOT_LT]) >>
  irule shl_core_sound >>
  drule_all range_unsigned_bounds >> simp[]
QED

(* ===== SAR soundness ===== *)

(* Helper: INT_MIN ≤ x ≤ INT_MAX ⇒ INT_MIN ≤ x/2^n ≤ INT_MAX *)
Triviality one_le_pow2_int[local]:
  ∀n. (1:int) ≤ &(2 ** n)
Proof
  simp[integerTheory.INT_LE, integer_wordTheory.ONE_LE_TWOEXP]
QED

Triviality int_div_pow2_lower[local]:
  ∀(x:int) n. INT256_MIN ≤ x ⇒ INT256_MIN ≤ x / &(2 ** n)
Proof
  rpt strip_tac >>
  match_mp_tac integerTheory.INT_LE_TRANS >>
  qexists_tac `INT256_MIN / &(2 ** n)` >>
  CONJ_TAC
  >- (match_mp_tac int_div_neg_ge >>
      mp_tac int256_min_neg >> mp_tac (Q.SPEC `n` one_le_pow2_int) >>
      intLib.ARITH_TAC)
  >> match_mp_tac int_div_le_mono >>
  mp_tac (Q.SPEC `n` one_le_pow2_int) >> intLib.ARITH_TAC
QED

Triviality int_div_pow2_upper[local]:
  ∀(x:int) n. x ≤ INT256_MAX ⇒ x / &(2 ** n) ≤ INT256_MAX
Proof
  rpt strip_tac >>
  match_mp_tac integerTheory.INT_LE_TRANS >>
  qexists_tac `INT256_MAX / &(2 ** n)` >>
  CONJ_TAC
  >- (match_mp_tac int_div_le_mono >>
      mp_tac (Q.SPEC `n` one_le_pow2_int) >> intLib.ARITH_TAC)
  >> match_mp_tac int_div_le_dividend >>
  mp_tac int256_max_pos >> mp_tac (Q.SPEC `n` one_le_pow2_int) >>
  intLib.ARITH_TAC
QED

Triviality w2i_i2w_div_precond[local]:
  ∀(w:256 word) n.
    INT256_MIN ≤ w2i w / &(2 ** n) ∧ w2i w / &(2 ** n) ≤ INT256_MAX
Proof
  rpt gen_tac >> conj_tac
  >- (match_mp_tac int_div_pow2_lower >> simp[w2i_ge_256]) >>
  match_mp_tac int_div_pow2_upper >> simp[w2i_le_256]
QED

(* Step 1 of bridge: i2w(w2i w / 2^n) = w ≫ n *)
Triviality i2w_div_w2i_is_asr[local]:
  ∀(w:256 word) n. n < 256 ⇒ i2w (w2i w / &(2 ** n)) = w ≫ n
Proof
  rpt strip_tac >>
  assume_tac (Q.SPEC `w` w2i_ge_256) >>
  assume_tac (Q.SPEC `w` w2i_le_256) >>
  drule_all (REWRITE_RULE [GSYM AND_IMP_INTRO]
    (INST_TYPE [alpha |-> ``:256``] i2w_DIV_256)) >>
  simp[integer_wordTheory.i2w_w2i]
QED

(* Bridge: w2i(w ≫ n) = w2i w / &(2^n) for n < 256 *)
Triviality w2i_asr_bridge[local]:
  ∀(w:256 word) n. n < 256 ⇒ w2i (w ≫ n) = w2i w / &(2 ** n)
Proof
  rpt strip_tac >>
  drule i2w_div_w2i_is_asr >> strip_tac >>
  (* have: i2w(w2i w / 2^n) = w ≫ n, so w ≫ n = i2w(...) *)
  `w ≫ n = (i2w (w2i w / &(2 ** n))):256 word` by metis_tac[] >>
  pop_assum (fn eq => REWRITE_TAC [eq]) >>
  (* goal: w2i(i2w(w2i w / 2^n)) = w2i w / 2^n *)
  mp_tac (Q.SPECL [`w`, `n`] w2i_i2w_div_precond) >> strip_tac >>
  drule_all (REWRITE_RULE [GSYM AND_IMP_INTRO] w2i_i2w_256) >>
  simp[]
QED

(* Helper: ASR by huge amount — deterministic based on sign of operand *)
Triviality asr_huge_w2i[local]:
  ∀(w:256 word) n. dimindex(:256) ≤ n ⇒
    w2i (w ≫ n) = if w2i w < 0 then -1 else 0
Proof
  rpt gen_tac >> strip_tac >>
  imp_res_tac (INST_TYPE [alpha |-> ``:256``] wordsTheory.ASR_LIMIT) >>
  Cases_on `w2i w < 0` >> gvs[] >>
  fs[integer_wordTheory.w2i_lt_0, wordsTheory.word_msb_neg] >>
  simp[integer_wordTheory.w2i_UINT_MAXw, integer_wordTheory.word_0_w2i]
QED

Theorem eval_range_sar_sound:
  ∀r1 r2 w1 w2.
    in_range r1 w1 ∧ in_range r2 w2 ⇒
    in_range (eval_range_sar r1 r2) (word_asr w2 (w2n w1))
Proof
  rpt strip_tac >> imp_res_tac range_not_bottom >>
  simp[eval_range_sar_def] >>
  Cases_on `OPTION_MAP wrap256 (vr_as_constant r1)`
  >- simp[in_range_top] >>
  drule_all range_wrapped_constant >> disch_then SUBST_ALL_TAC >>
  simp[integerTheory.int_ge, integerTheory.NUM_OF_INT] >>
  IF_CASES_TAC >- simp[in_range_top] >>
  `vr_lo r2 ≤ w2i w2 ∧ w2i w2 ≤ vr_hi r2` by
    (irule range_signed_bounds >> simp[] >> intLib.ARITH_TAC) >>
  IF_CASES_TAC
  >- (
    `dimindex(:256) ≤ w2n w1` by simp[dim256] >>
    `w2i (w2 ≫ w2n w1) = if w2i w2 < 0 then -1 else 0` by
      simp[asr_huge_w2i] >>
    IF_CASES_TAC
    >- (`¬(w2i w2 < 0)` by metis_tac[integerTheory.INT_LE_TRANS, integerTheory.INT_NOT_LT] >> simp[in_range_constant]) >>
    IF_CASES_TAC
    >- (`w2i w2 < 0` by metis_tac[integerTheory.INT_LET_TRANS] >> simp[in_range_constant]) >>
    irule in_range_iv_signed >> simp[] >>
    Cases_on `w2i w2 < 0` >> simp[]) >>
  irule in_range_iv_signed >>
  `w2n w1 < 256` by DECIDE_TAC >>
  simp[w2i_asr_bridge] >>
  conj_tac >> irule int_div_le_mono >> simp[]
QED

(* eval_range_signextend_sound is proved in rangeAnalysisProofs
   because sign_extend_def is in venomExecSemantics (not an ancestor here) *)

