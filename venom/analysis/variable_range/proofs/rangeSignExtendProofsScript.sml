Theory rangeSignExtendProofs
Ancestors
  rangeEvalProofs rangeEvalDefs valueRangeDefs valueRangeProofs
  venomExecSemantics intBits vyperValueOperation

Theorem word_i2w_neg[local]:
  -(i2w b : 'a word) = i2w (-b)
Proof
  `i2w (-b) + i2w b = 0w : 'a word` by (
    rewrite_tac[integer_wordTheory.word_i2w_add] >>
    `(-b + b : int) = 0` by Cooper.COOPER_TAC >>
    pop_assum (fn th => rewrite_tac[th]) >>
    simp[integer_wordTheory.i2w_def]) >>
  fs[wordsTheory.WORD_SUM_ZERO]
QED

Theorem word_i2w_sub[local]:
  i2w a - i2w b = i2w (a - b) : 'a word
Proof
  rewrite_tac[wordsTheory.word_sub_def, integerTheory.int_sub] >>
  rewrite_tac[GSYM integer_wordTheory.word_i2w_add, word_i2w_neg]
QED

Theorem i2w_signed_int_mod_sign_extend:
  !j x. j <= 30 ==>
        (integer_word$i2w (signed_int_mod (8 * (j + 1)) x) : bytes32) =
        sign_extend (n2w j) (integer_word$i2w x)
Proof
  rpt strip_tac >>
  `fcp$dimindex (:256) = 256` by simp[fcpLib.INDEX_CONV ``fcp$dimindex(:256)``] >>
  `w2n (n2w j : bytes32) = j` by simp[wordsTheory.w2n_n2w, wordsTheory.dimword_def] >>
  simp[sign_extend_def, signed_int_mod_def] >>
  qabbrev_tac `b = 8 * (j + 1)` >>
  `0 < b /\ b < 256 /\ 8 * j + 7 = b - 1 /\ 8 * j + 8 = b` by
    simp[Abbr `b`] >>
  asm_rewrite_tac[] >>
  `(1w:bytes32) << b - 1w = n2w (2 ** b - 1)` by
    (`(1w:bytes32) << b = n2w (2 ** b)` by simp[wordsTheory.word_lsl_n2w] >>
     simp[wordsTheory.n2w_sub]) >>
  `(integer_word$i2w x >>> (b - 1) && 1w = (1w:bytes32)) <=>
   (integer_word$i2w x : bytes32) ' (b - 1)` by
    (irule lsr_and_1 >> simp[]) >>
  asm_rewrite_tac[] >>
  `(integer_word$i2w (x % &(2 ** b)) : bytes32) =
   integer_word$i2w x && n2w (2 ** b - 1)` by
    (irule i2w_mod_pow2 >> simp[]) >>
  `0 <= x % &(2 ** b) /\ x % &(2 ** b) < &(2 ** b)` by
    (mp_tac (Q.SPECL [`x`, `&(2 ** b)`] integerTheory.INT_MOD_BOUNDS) >> simp[]) >>
  qabbrev_tac `rm = x % &(2 ** b)` >>
  `?tn. rm = &tn` by metis_tac[integerTheory.NUM_POSINT_EXISTS] >>
  `tn < 2 ** b` by fs[] >>
  qpat_x_assum `integer_word$i2w rm = _` mp_tac >>
  asm_rewrite_tac[integer_wordTheory.i2w_pos] >> strip_tac >>
  `(integer_word$i2w x : bytes32) ' (b - 1) =
   (integer_word$i2w x && n2w (2 ** b - 1) : bytes32) ' (b - 1)` by
    simp[wordsTheory.word_and_def, fcpTheory.FCP_BETA,
         wordsTheory.word_index, bitTheory.BIT_EXP_SUB1] >>
  `(n2w tn : bytes32) ' (b - 1) <=> 2 ** (b - 1) <= tn` by
    (simp[wordsTheory.word_index] >> irule bit_top >> simp[]) >>
  `(integer_word$i2w x : bytes32) ' (b - 1) <=> 2 ** (b - 1) <= tn` by
    (qpat_x_assum `integer_word$i2w x ' _ <=> (_ && _) ' _` SUBST1_TAC >>
     qpat_x_assum `n2w tn = _` (SUBST1_TAC o SYM) >> asm_rewrite_tac[]) >>
  `&tn >= (&(2 ** (b - 1)) : int) <=> 2 ** (b - 1) <= tn` by
    simp[integerTheory.INT_GE, integerTheory.INT_LE] >>
  qpat_assum `&tn >= _ <=> _` (fn th1 =>
    qpat_assum `integer_word$i2w x ' _ <=> 2 ** _ <= tn` (fn th2 =>
      ONCE_REWRITE_TAC [th1, th2])) >>
  Cases_on `2 ** (b - 1) <= tn` >> pure_asm_rewrite_tac[COND_CLAUSES]
  >- (REWRITE_TAC[GSYM word_i2w_sub, integer_wordTheory.i2w_pos] >>
      qpat_x_assum `n2w tn = _` SUBST1_TAC >> irule neg_mask >> simp[]) >>
  REWRITE_TAC[integer_wordTheory.i2w_pos] >>
  qpat_x_assum `n2w tn = _` ACCEPT_TAC
QED

Triviality sign_extend_mod:
  ∀j x. j < 32 ⇒
    sign_extend (n2w j) (i2w x) =
    (i2w (signed_int_mod (8 * (j + 1)) x) : bytes32)
Proof
  rpt strip_tac >> Cases_on `j = 31`
  >- (gvs[sign_extend_def, wordsTheory.w2n_n2w, wordsTheory.dimword_def,
          fcpLib.INDEX_CONV ``dimindex(:256)``] >>
      mp_tac (Q.SPEC `x` (INST_TYPE [alpha |-> ``:256``] signed_int_mod_w2i)) >>
      simp[fcpLib.INDEX_CONV ``dimindex(:256)``]) >>
  `j ≤ 30` by DECIDE_TAC >> metis_tac[i2w_signed_int_mod_sign_extend]
QED

Triviality signed_mod_bounds:
  ∀b x. 0 < b ⇒
    -&(2 ** (b - 1)) ≤ signed_int_mod b x ∧
    signed_int_mod b x ≤ &(2 ** (b - 1)) - 1
Proof
  rpt strip_tac >>
  `(2n ** b) = 2 * 2 ** (b - 1)` by
    (`b = SUC (b - 1)` by simp[] >> pop_assum SUBST1_TAC >> simp[arithmeticTheory.EXP]) >>
  `(&(2 ** b):int) = 2 * &(2 ** (b - 1))` by
    asm_rewrite_tac[GSYM integerTheory.INT_MUL] >>
  mp_tac (Q.SPECL [`x`, `&(2 ** b)`] integerTheory.INT_MOD_BOUNDS) >>
  simp[signed_int_mod_def] >> rpt strip_tac >>
  rw[] >> intLib.ARITH_TAC
QED

Triviality signextend_bounds:
  ∀b. b ≤ 256 ⇒
    INT256_MIN ≤ -&(2 ** (b - 1)) ∧
    &(2 ** (b - 1)) - 1 ≤ INT256_MAX
Proof
  rpt strip_tac >>
  `INT256_MIN = -&(2n ** 255) ∧ INT256_MAX = &(2n ** 255) - 1` by
    simp[INT256_MIN_def, INT256_MAX_def, integer_wordTheory.INT_MIN_def,
         integer_wordTheory.INT_MAX_def, wordsTheory.INT_MIN_def,
         fcpLib.INDEX_CONV ``dimindex(:256)``] >>
  `(&(2n ** (b - 1)):int) ≤ &(2n ** 255)` by simp[arithmeticTheory.EXP_BASE_LE_MONO] >>
  qabbrev_tac `h = (&(2n ** (b - 1)):int)` >>
  qabbrev_tac `m = (&(2n ** 255):int)` >>
  intLib.ARITH_TAC
QED

Triviality signed_mod_fits:
  ∀b x. 0 < b ∧ b ≤ 256 ⇒
    INT256_MIN ≤ signed_int_mod b x ∧ signed_int_mod b x ≤ INT256_MAX
Proof
  rpt strip_tac >>
  mp_tac (Q.SPEC `b` signextend_bounds) >>
  mp_tac (Q.SPECL [`b`, `x`] signed_mod_bounds) >>
  simp[] >> intLib.ARITH_TAC
QED

Triviality signed_mod_fixed:
  ∀b x. 0 < b ∧ -&(2 ** (b - 1)) ≤ x ∧ x ≤ &(2 ** (b - 1)) - 1 ⇒
    signed_int_mod b x = x
Proof
  rpt strip_tac >>
  `2n ** b = 2 * 2 ** (b - 1)` by
    (`b = SUC (b - 1)` by simp[] >> pop_assum SUBST1_TAC >> simp[arithmeticTheory.EXP]) >>
  `(&(2n ** b):int) = 2 * &(2n ** (b - 1))` by
    asm_rewrite_tac[GSYM integerTheory.INT_MUL] >>
  qpat_x_assum `2n ** b = _` kall_tac >>
  `0 < (&(2 ** (b - 1)):int)` by simp[] >>
  qabbrev_tac `H = &(2 ** (b - 1)) : int` >>
  simp[signed_int_mod_def] >>
  Cases_on `0 ≤ x`
  >- (`x % (2 * H) = x` by
        (irule integerTheory.INT_LESS_MOD >> intLib.ARITH_TAC) >>
      rw[] >> intLib.ARITH_TAC) >>
  `x % (2 * H) = x + 2 * H` by
    (irule integerTheory.INT_MOD_UNIQUE >> qexists_tac `-1` >>
     rw[] >> intLib.ARITH_TAC) >>
  rw[] >> intLib.ARITH_TAC
QED

Triviality sign_extend_mod_word:
  ∀(n:256 word) x b. w2n n < 32 ∧ b = 8 * (w2n n + 1) ⇒
    sign_extend n (i2w x) = (i2w (signed_int_mod b x) : bytes32)
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`w2n (n:256 word)`, `x`] sign_extend_mod) >> simp[]
QED

Triviality signextend_within_range:
  ∀b value w.
    0 < b ∧ b ≤ 256 ∧ in_range value w ∧
    -&(2 ** (b - 1)) ≤ vr_lo value ∧ vr_hi value ≤ &(2 ** (b - 1)) - 1 ⇒
    signed_int_mod b (w2i w) = w2i w
Proof
  rpt strip_tac >>
  `vr_hi value ≤ INT256_MAX` by
    (mp_tac (Q.SPEC `b` signextend_bounds) >> simp[] >> intLib.ARITH_TAC) >>
  Cases_on `value` >> gvs[vr_lo_def, vr_hi_def, in_range_bottom]
  >- (fs[UINT256_MAX_def, INT256_MAX_def, integer_wordTheory.UINT_MAX_def,
         integer_wordTheory.INT_MAX_def, wordsTheory.INT_MIN_def, wordsTheory.dimword_def,
         fcpLib.INDEX_CONV ``dimindex(:256)``]) >>
  `i ≤ w2i w ∧ w2i w ≤ i0` by metis_tac[in_range_signed_bounds] >>
  irule signed_mod_fixed >> intLib.ARITH_TAC
QED

Theorem eval_range_signextend_sound:
  ∀index value n w.
    in_range index n ∧ in_range value w ⇒
    in_range (eval_range_signextend index value) (sign_extend n w)
Proof
  rpt strip_tac >>
  `¬vr_is_bottom index ∧ ¬vr_is_bottom value` by
    (Cases_on `index` >> Cases_on `value` >> fs[vr_is_bottom_def, in_range_bottom]) >>
  simp[eval_range_signextend_def] >>
  Cases_on `OPTION_MAP wrap256 (vr_as_constant index)` >> simp[in_range_top] >>
  drule_all range_wrapped_constant >> disch_then SUBST_ALL_TAC >> simp[] >>
  IF_CASES_TAC
  >- (`30 < w2n n` by fs[integerTheory.INT_GE] >> simp[sign_extend_def]) >>
  `w2n n < 32` by fs[integerTheory.INT_GE] >>
  qabbrev_tac `b = 8 * (w2n n + 1)` >>
  `0 < b ∧ b ≤ 256` by simp[Abbr `b`] >>
  Cases_on `vr_as_constant value` >> simp[]
  >- (
    `sign_extend n w = i2w (signed_int_mod b (w2i w))` by
      (mp_tac (Q.SPECL [`n`, `w2i (w:256 word)`, `b`] sign_extend_mod_word) >>
       simp[integer_wordTheory.i2w_w2i, Abbr `b`]) >>
    IF_CASES_TAC
    >- (`signed_int_mod b (w2i w) = w2i w` by
          (irule signextend_within_range >> simp[] >> qexists_tac `value` >>
           fs[integerTheory.INT_GE]) >>
        simp[integer_wordTheory.i2w_w2i]) >>
    asm_rewrite_tac[] >> irule in_range_iv_repr >>
    `INT256_MAX ≤ UINT256_MAX_int` by
      simp[INT256_MAX_def, UINT256_MAX_def, integer_wordTheory.INT_MAX_def,
           integer_wordTheory.UINT_MAX_def, wordsTheory.INT_MIN_def,
           wordsTheory.dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >>
    mp_tac (Q.SPECL [`b`, `w2i (w:256 word)`] signed_mod_bounds) >>
    mp_tac (Q.SPECL [`b`, `w2i (w:256 word)`] signed_mod_fits) >>
    simp[] >> intLib.ARITH_TAC) >>
  rename1 `vr_as_constant value = SOME c` >>
  `w = i2w c` by metis_tac[range_as_constant_word] >>
  `sign_extend n w = i2w (signed_int_mod b c)` by
    (gvs[] >> irule sign_extend_mod_word >> simp[Abbr `b`]) >>
  `w2i (i2w (signed_int_mod b c) : 256 word) = signed_int_mod b c` by
    (irule integer_wordTheory.w2i_i2w >>
     metis_tac[signed_mod_fits, INT256_MIN_def, INT256_MAX_def]) >>
  fs[in_range_constant, signed_int_mod_def]
QED
