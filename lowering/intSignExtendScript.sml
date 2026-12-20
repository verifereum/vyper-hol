Theory intSignExtend
Ancestors
  arithmetic bit integer words fcp integer_word
  intBits intWordArith venomExecSemantics vyperValueOperation
Libs
  intLib

Theorem i2w_signed_int_mod_sign_extend:
  !j x. j <= 30 ==>
        (i2w (signed_int_mod (8 * (j + 1)) x) : bytes32) =
        sign_extend (n2w j) (i2w x)
Proof
  rpt strip_tac >>
  `fcp$dimindex (:256) = 256` by simp[fcpLib.INDEX_CONV ``fcp$dimindex(:256)``] >>
  `w2n (n2w j : bytes32) = j` by simp[w2n_n2w, dimword_def] >>
  simp[sign_extend_def, signed_int_mod_def] >>
  qabbrev_tac `b = 8 * (j + 1)` >>
  `0 < b /\ b < 256 /\ 8 * j + 7 = b - 1 /\ 8 * j + 8 = b` by
    simp[Abbr `b`] >>
  asm_rewrite_tac[] >>
  `(1w:bytes32) << b - 1w = n2w (2 ** b - 1)` by
    (`(1w:bytes32) << b = n2w (2 ** b)` by simp[word_lsl_n2w] >>
     simp[n2w_sub]) >>
  `(i2w x >>> (b - 1) && 1w = (1w:bytes32)) <=> (i2w x : bytes32) ' (b - 1)` by
    (irule lsr_and_1 >> simp[]) >>
  asm_rewrite_tac[] >>
  `(i2w (x % &(2 ** b)) : bytes32) = i2w x && n2w (2 ** b - 1)` by
    (irule i2w_mod_pow2 >> simp[]) >>
  `0 <= x % &(2 ** b) /\ x % &(2 ** b) < &(2 ** b)` by
    (mp_tac (Q.SPECL [`x`, `&(2 ** b)`] INT_MOD_BOUNDS) >> simp[]) >>
  qabbrev_tac `rm = x % &(2 ** b)` >>
  `?tn. rm = &tn` by metis_tac[NUM_POSINT_EXISTS] >>
  `tn < 2 ** b` by fs[] >>
  qpat_x_assum `i2w rm = _` mp_tac >>
  asm_rewrite_tac[i2w_pos] >> strip_tac >>
  `(i2w x : bytes32) ' (b - 1) =
   (i2w x && n2w (2 ** b - 1) : bytes32) ' (b - 1)` by
    simp[word_and_def, FCP_BETA, word_index, BIT_EXP_SUB1] >>
  `(n2w tn : bytes32) ' (b - 1) <=> 2 ** (b - 1) <= tn` by
    (simp[word_index] >> irule bit_top >> simp[]) >>
  `(i2w x : bytes32) ' (b - 1) <=> 2 ** (b - 1) <= tn` by
    (qpat_x_assum `i2w x ' _ <=> (_ && _) ' _` SUBST1_TAC >>
     qpat_x_assum `n2w tn = _` (SUBST1_TAC o SYM) >> asm_rewrite_tac[]) >>
  `&tn >= (&(2 ** (b - 1)) : int) <=> 2 ** (b - 1) <= tn` by
    simp[INT_GE, INT_LE] >>
  qpat_assum `&tn >= _ <=> _` (fn th1 =>
    qpat_assum `i2w x ' _ <=> 2 ** _ <= tn` (fn th2 =>
      ONCE_REWRITE_TAC [th1, th2])) >>
  Cases_on `2 ** (b - 1) <= tn` >> pure_asm_rewrite_tac[COND_CLAUSES]
  >- (REWRITE_TAC[GSYM word_i2w_sub, i2w_pos] >>
      qpat_x_assum `n2w tn = _` SUBST1_TAC >> irule neg_mask >> simp[]) >>
  REWRITE_TAC[i2w_pos] >>
  qpat_x_assum `n2w tn = _` ACCEPT_TAC
QED
