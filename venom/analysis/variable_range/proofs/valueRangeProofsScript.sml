(*
 * Value Range Lattice — Proofs
 *
 * Proves lattice properties for value_range:
 *   - partial order (reflexive, antisymmetric, transitive)
 *   - join/meet correctness
 *   - widening is an upper bound
 *   - in_range soundness helpers
 *)

Theory valueRangeProofs
Ancestors
  valueRangeDefs
Libs
  integerTheory integer_wordTheory fcpLib wordsTheory

(* ===== Partial Order ===== *)

(* vr_leq is reflexive *)
Theorem vr_leq_refl:
  ∀r. vr_leq r r
Proof
  Cases >> rw[vr_leq_def]
QED

(* vr_leq is antisymmetric *)
Theorem vr_leq_antisym:
  ∀a b. vr_leq a b ∧ vr_leq b a ⇒ a = b
Proof
  Cases >> Cases >> rw[vr_leq_def] >> rw[] >>
  intLib.ARITH_TAC
QED

(* vr_leq is transitive *)
Theorem vr_leq_trans:
  ∀a b c. vr_leq a b ∧ vr_leq b c ⇒ vr_leq a c
Proof
  Cases >> Cases >> Cases >> rw[vr_leq_def] >>
  intLib.ARITH_TAC
QED

(* ===== Join (Union) ===== *)

(* vr_union is an upper bound of both arguments *)
Theorem vr_union_upper_l:
  ∀a b. vr_leq a (vr_union a b)
Proof
  Cases >> Cases >> rw[vr_union_def, vr_leq_def, integerTheory.INT_MIN, integerTheory.INT_MAX] >>
  intLib.ARITH_TAC
QED

Theorem vr_union_upper_r:
  ∀a b. vr_leq b (vr_union a b)
Proof
  Cases >> Cases >> rw[vr_union_def, vr_leq_def, integerTheory.INT_MIN, integerTheory.INT_MAX] >>
  intLib.ARITH_TAC
QED

(* BOTTOM is the identity for union *)
Theorem vr_union_bottom_l:
  ∀r. vr_union VR_Bottom r = r
Proof
  rw[vr_union_def]
QED

Theorem vr_union_bottom_r:
  ∀r. vr_union r VR_Bottom = r
Proof
  Cases >> rw[vr_union_def]
QED

(* TOP absorbs union *)
Theorem vr_union_top_l:
  ∀r. vr_union VR_Top r = VR_Top
Proof
  Cases >> rw[vr_union_def]
QED

(* ===== Widening ===== *)

(* Widening produces an upper bound of the new value *)
Theorem vr_widen_upper_new:
  ∀old new. vr_leq new (vr_widen old new)
Proof
  Cases >> Cases >> rw[vr_widen_def, vr_leq_def] >>
  intLib.ARITH_TAC
QED

(* Widening result: either TOP, or old, or new *)
Theorem vr_widen_result:
  ∀old new.
    vr_widen old new = VR_Top ∨
    vr_widen old new = old ∨
    vr_widen old new = new
Proof
  Cases >> Cases >> rw[vr_widen_def] >> rw[]
QED

(* ===== in_range basics ===== *)

(* TOP contains everything *)
Theorem in_range_top:
  ∀w. in_range VR_Top w
Proof
  rw[in_range_def]
QED

(* BOTTOM contains nothing *)
Theorem in_range_bottom:
  ∀w. ¬in_range VR_Bottom w
Proof
  rw[in_range_def]
QED

(* Either word reading may establish membership. *)
Theorem in_range_signed_intro:
  ∀lo hi w. lo ≤ w2i w ∧ w2i w ≤ hi ⇒ in_range (VR_Range lo hi) w
Proof
  simp[in_range_def]
QED

Theorem in_range_unsigned_intro:
  ∀lo hi w. lo ≤ &w2n w ∧ &w2n w ≤ hi ⇒ in_range (VR_Range lo hi) w
Proof
  simp[in_range_def]
QED

Theorem in_range_elim:
  ∀lo hi w. in_range (VR_Range lo hi) w ⇒
    (lo ≤ w2i w ∧ w2i w ≤ hi) ∨ (lo ≤ &w2n w ∧ &w2n w ≤ hi)
Proof
  simp[in_range_def]
QED

(* Constant membership selects one of the two readings. *)
Theorem in_range_constant:
  ∀v w. in_range (vr_constant v) w ⇔ w2i w = v ∨ &w2n w = v
Proof
  rw[in_range_def, vr_constant_def] >> intLib.ARITH_TAC
QED

(* If in_range r w and vr_leq r r', then in_range r' w *)
Theorem in_range_monotone:
  ∀r r' w. in_range r w ∧ vr_leq r r' ⇒ in_range r' w
Proof
  Cases >> Cases >> rw[in_range_def, vr_leq_def] >> intLib.ARITH_TAC
QED

(* Union soundness: if w is in either range, it's in the union *)
Theorem in_range_union_l:
  ∀a b w. in_range a w ⇒ in_range (vr_union a b) w
Proof
  rpt strip_tac >>
  irule in_range_monotone >>
  qexists_tac `a` >> rw[vr_union_upper_l]
QED

Theorem in_range_union_r:
  ∀a b w. in_range b w ⇒ in_range (vr_union a b) w
Proof
  rpt strip_tac >>
  irule in_range_monotone >>
  qexists_tac `b` >> rw[vr_union_upper_r]
QED

val dim256 = fcpLib.INDEX_CONV ``dimindex(:256)``;

(* Relate the signed and unsigned readings, including both global bounds. *)
Theorem word_readings_256:
  ∀w : 256 word.
    INT256_MIN ≤ w2i w ∧ w2i w ≤ INT256_MAX ∧
    (0 : int) ≤ &w2n w ∧ &w2n w ≤ UINT256_MAX_int ∧
    (w2i w = &w2n w ∨
     (w2i w = &w2n w - &(2 ** 256) ∧ w2i w < 0 ∧ INT256_MAX < &w2n w))
Proof
  gen_tac >>
  mp_tac (Q.SPEC `w` (INST_TYPE [alpha |-> ``:256``] w2i_ge)) >>
  mp_tac (Q.SPEC `w` (INST_TYPE [alpha |-> ``:256``] w2i_le)) >>
  mp_tac (Q.SPEC `w` (INST_TYPE [alpha |-> ``:256``] wordsTheory.w2n_lt)) >>
  simp[INT256_MIN_def, INT256_MAX_def, UINT256_MAX_def,
       integer_wordTheory.INT_MAX_def, integer_wordTheory.UINT_MAX_def,
       wordsTheory.INT_MIN_def, dimword_def, dim256] >>
  qabbrev_tac `u = w2n w` >>
  simp[w2i_eq_w2n, wordsTheory.INT_MIN_def, dimword_def, dim256, Abbr `u`] >>
  IF_CASES_TAC >> simp[] >> intLib.ARITH_TAC
QED

Theorem in_range_signed_bounds:
  ∀lo hi w. in_range (VR_Range lo hi) w ∧ hi ≤ INT256_MAX ⇒
    lo ≤ w2i w ∧ w2i w ≤ hi
Proof
  rpt strip_tac >>
  drule in_range_elim >>
  mp_tac (Q.SPEC `w` word_readings_256) >>
  rpt strip_tac >> intLib.ARITH_TAC
QED

Theorem in_range_unsigned_bounds:
  ∀lo hi w. in_range (VR_Range lo hi) w ∧ 0 ≤ lo ⇒
    lo ≤ &w2n w ∧ &w2n w ≤ hi
Proof
  rpt strip_tac >>
  drule in_range_elim >>
  mp_tac (Q.SPEC `w` word_readings_256) >>
  rpt strip_tac >> intLib.ARITH_TAC
QED

Theorem in_range_repr:
  ∀lo hi w. in_range (VR_Range lo hi) w ⇒
    ∃n. lo ≤ n ∧ n ≤ hi ∧ INT256_MIN ≤ n ∧ n ≤ UINT256_MAX_int ∧
        w = i2w n
Proof
  rpt strip_tac >>
  drule in_range_elim >> strip_tac >>
  mp_tac (Q.SPEC `w` word_readings_256) >>
  simp[INT256_MIN_def, INT256_MAX_def, UINT256_MAX_def,
       integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def,
       integer_wordTheory.UINT_MAX_def, wordsTheory.INT_MIN_def,
       dimword_def, dim256] >>
  rpt strip_tac
  >- (qexists_tac `w2i w` >> simp[] >> intLib.ARITH_TAC)
  >- (qexists_tac `w2i w` >> simp[] >> intLib.ARITH_TAC)
  >- (qexists_tac `&w2n w` >> simp[i2w_w2n] >> intLib.ARITH_TAC)
  >> qexists_tac `&w2n w` >> simp[i2w_w2n] >> intLib.ARITH_TAC
QED

Theorem in_range_iv_repr:
  ∀lo hi n. lo ≤ n ∧ n ≤ hi ∧ INT256_MIN ≤ n ∧ n ≤ UINT256_MAX_int ⇒
    in_range (vr_iv lo hi) (i2w n)
Proof
  rpt strip_tac >>
  `¬(lo > hi)` by intLib.ARITH_TAC >>
  simp[vr_iv_def] >>
  Cases_on `n ≤ INT256_MAX`
  >- (irule in_range_signed_intro >>
      `w2i (i2w n : 256 word) = n` by
        (irule w2i_i2w >> fs[INT256_MIN_def, INT256_MAX_def]) >>
      simp[]) >>
  irule in_range_unsigned_intro >>
  `&w2n (i2w n : 256 word) = n` by
    (simp[w2n_i2w] >>
     irule integerTheory.INT_LESS_MOD >>
     fs[INT256_MAX_def, UINT256_MAX_def, integer_wordTheory.INT_MAX_def,
        integer_wordTheory.UINT_MAX_def, wordsTheory.INT_MIN_def, dimword_def,
        dim256] >> intLib.ARITH_TAC) >>
  simp[]
QED

Theorem in_range_constant_word:
  ∀v w. in_range (vr_constant v) w ⇒ w = i2w v
Proof
  simp[in_range_constant] >> metis_tac[i2w_w2i, i2w_w2n]
QED

Triviality meet_shared_reading:
  ∀lo1 hi1 lo2 hi2 (w : 256 word).
    ((lo1 ≤ w2i w ∧ w2i w ≤ hi1 ∧ lo2 ≤ w2i w ∧ w2i w ≤ hi2) ∨
     (lo1 ≤ &w2n w ∧ &w2n w ≤ hi1 ∧ lo2 ≤ &w2n w ∧ &w2n w ≤ hi2)) ⇒
    in_range (vr_meet (VR_Range lo1 hi1) (VR_Range lo2 hi2)) w
Proof
  rw[vr_meet_def, vr_iv_def, integerTheory.INT_MIN, integerTheory.INT_MAX] >>
  rw[in_range_def] >> intLib.ARITH_TAC
QED

Triviality as_signed_contains:
  ∀lo hi w. in_range (VR_Range lo hi) w ⇒
    vr_as_signed (VR_Range lo hi) = VR_Top ∨
    ∃l h. vr_as_signed (VR_Range lo hi) = VR_Range l h ∧
          l ≤ w2i w ∧ w2i w ≤ h
Proof
  rpt gen_tac >>
  mp_tac (Q.SPEC `w` word_readings_256) >>
  rw[vr_as_signed_def, vr_iv_def, in_range_def] >>
  intLib.ARITH_TAC
QED

Triviality meet_as_signed:
  ∀lo1 hi1 lo2 hi2 w.
    in_range (VR_Range lo1 hi1) w ∧ in_range (VR_Range lo2 hi2) w ⇒
    in_range (vr_meet (vr_as_signed (VR_Range lo1 hi1))
                      (vr_as_signed (VR_Range lo2 hi2))) w
Proof
  rpt strip_tac >>
  qpat_assum `in_range (VR_Range lo1 hi1) w`
    (strip_assume_tac o MATCH_MP as_signed_contains) >>
  qpat_assum `in_range (VR_Range lo2 hi2) w`
    (strip_assume_tac o MATCH_MP as_signed_contains) >>
  ASM_REWRITE_TAC[] >>
  TRY (simp[vr_meet_def, in_range_def] >> NO_TAC) >>
  irule meet_shared_reading >> simp[]
QED

Triviality meet_compatible_readings:
  ∀lo1 hi1 lo2 hi2 w.
    ¬(lo1 < 0 ∧ hi2 > INT256_MAX ∨ lo2 < 0 ∧ hi1 > INT256_MAX) ∧
    in_range (VR_Range lo1 hi1) w ∧ in_range (VR_Range lo2 hi2) w ⇒
    in_range (vr_meet (VR_Range lo1 hi1) (VR_Range lo2 hi2)) w
Proof
  rpt strip_tac >> irule meet_shared_reading >>
  mp_tac (Q.SPEC `w` word_readings_256) >>
  fs[in_range_def] >> rpt strip_tac >> intLib.ARITH_TAC
QED

(* Intersection preserves membership shared by both operands. *)
Theorem in_range_intersect_intro:
  ∀a b w.
    in_range a w ∧ in_range b w ⇒
    in_range (vr_intersect a b) w
Proof
  Cases >> Cases >> simp[in_range_top, in_range_bottom, vr_intersect_def] >>
  TRY (simp[vr_meet_def, in_range_top] >> NO_TAC) >>
  rpt gen_tac >> strip_tac >> IF_CASES_TAC
  >- (IF_CASES_TAC >> simp[] >>
      IF_CASES_TAC >> simp[] >>
      irule meet_as_signed >> simp[]) >>
  irule meet_compatible_readings >> fs[]
QED

(* Clamp introduction: if w is in the range and within bounds, it's in the clamp. *)
Theorem in_range_clamp_intro:
  ∀r lo_opt hi_opt (w : 256 word).
    in_range r w ∧
    (∀lo. lo_opt = SOME lo ⇒ lo ≤ w2i w) ∧
    (∀hi. hi_opt = SOME hi ⇒ w2i w ≤ hi) ⇒
    in_range (vr_clamp r lo_opt hi_opt) w
Proof
  rpt strip_tac >> simp[vr_clamp_def] >>
  irule in_range_intersect_intro >> simp[] >>
  mp_tac (Q.SPEC `w` word_readings_256) >>
  Cases_on `lo_opt` >> Cases_on `hi_opt` >>
  fs[vr_iv_def, integerTheory.INT_MAX, integerTheory.INT_MIN, in_range_def] >>
  rw[in_range_def] >> intLib.ARITH_TAC
QED
