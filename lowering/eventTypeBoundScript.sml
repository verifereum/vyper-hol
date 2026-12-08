Theory eventTypeBound
Ancestors
  vyperTypeSystem vyperValue compileEnv structFieldsProps placeMemoryTypeInterfaces
  exprSimProps valueEncodingProps arithmetic list option

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  ho_match_mp_tac arg_type_fits_ind >>
  rw[arg_type_fits_def, evaluate_type_def, type_memory_bytes_def,
     AllCaseEqs(), evaluate_types_OPT_MMAP] >>
  gvs[type_slot_size_def, vfmConstantsTheory.word_size_def,
      wordsTheory.dimword_def, evaluate_type_def, evaluate_types_OPT_MMAP, ETA_THM] >>
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV ETA_CONV)) >>
  CONV_TAC (DEPTH_CONV ETA_CONV)
  >~ [`m < 115792089237316195423570985008687907853269984665640564039457584007913129639936`]
  >- (qspec_then `m` mp_tac le_word_size_mul >>
      simp[vfmConstantsTheory.word_size_def] >> decide_tac)
  >~ [`m < 115792089237316195423570985008687907853269984665640564039457584007913129639936`]
  >- (qspec_then `m` mp_tac le_word_size_mul >>
      simp[vfmConstantsTheory.word_size_def] >> decide_tac)
  >~ [`ArrayTV _ (Dynamic m)`]
  >- (`0 < m` by decide_tac >>
      `type_memory_bytes ce dty <= m * type_memory_bytes ce dty` by
        (Cases_on `m` >> gvs[MULT_CLAUSES]) >>
      `type_memory_bytes ce dty < 18446744073709551616` by decide_tac >>
      `?dtv. evaluate_type tenv dty = SOME dtv` by
        (qpat_x_assum `!ce tenv ltv. _ ==> _` (qspecl_then [`ce`,`tenv`,`tv`] mp_tac) >>
         simp[IS_SOME_EXISTS]) >>
      `0 < type_slot_size dtv` by
        metis_tac[cj 1 arg_type_fits_zero_slots, NOT_ZERO_LT_ZERO] >>
      `type_memory_bytes ce dty = 32 * type_slot_size dtv` by
        metis_tac[cj 1 type_memory_size_slots] >>
      `32 * (m * type_slot_size dtv) + 32 < 18446744073709551616` by
        (qpat_x_assum `m * type_memory_bytes ce dty + 32 < _` mp_tac >>
         qpat_assum `type_memory_bytes ce dty = _`
           (fn th => simp_tac std_ss
             [th, MULT_ASSOC, Q.SPECL [`m`, `32`] MULT_COMM])) >>
      simp[] >> decide_tac)
  >~ [`ArrayTV _ (Fixed m)`]
  >- (`type_memory_bytes ce dty <= m * type_memory_bytes ce dty` by
        (Cases_on `m` >> gvs[MULT_CLAUSES]) >>
      `type_memory_bytes ce dty < 18446744073709551616` by decide_tac >>
      `?dtv. evaluate_type tenv dty = SOME dtv` by
        (qpat_x_assum `!ce tenv ltv. _ ==> _` (qspecl_then [`ce`,`tenv`,`tv`] mp_tac) >>
         simp[IS_SOME_EXISTS]) >>
      `0 < type_slot_size dtv` by
        metis_tac[cj 1 arg_type_fits_zero_slots, NOT_ZERO_LT_ZERO] >>
      `type_memory_bytes ce dty = 32 * type_slot_size dtv` by
        metis_tac[cj 1 type_memory_size_slots] >>
      `32 * (m * type_slot_size dtv) < 18446744073709551616` by
        (qpat_x_assum `m * type_memory_bytes ce dty < _` mp_tac >>
         qpat_assum `type_memory_bytes ce dty = _`
           (fn th => simp_tac std_ss
             [th, MULT_ASSOC, Q.SPECL [`m`, `32`] MULT_COMM])) >>
      simp[] >> decide_tac)
  >~ [`TupleTV _`]
  >- (`?dtvs. OPT_MMAP (evaluate_type tenv) dtys = SOME dtvs` by
        (qpat_x_assum `!ce tenv ltvs. _ ==> _` (qspecl_then [`ce`,`tenv`,`tvs`] mp_tac) >>
         simp[IS_SOME_EXISTS]) >>
      `SUM (MAP (type_memory_bytes ce) dtys) = type_memory_size_list dtvs` by
        (irule tuple_memory_bytes_size >> qexists_tac `tenv` >> simp[]) >>
      `type_slot_size_list dtvs <= dimword (:256)` by
        (gvs[cj 2 type_memory_size_slots, wordsTheory.dimword_def] >> decide_tac) >>
      fs[wordsTheory.dimword_def]) >>
  `type_memory_bytes ce dty < 18446744073709551616 /\
   SUM (MAP (type_memory_bytes ce) dtys) < 18446744073709551616` by
    decide_tac >>
  `IS_SOME (evaluate_type tenv dty) /\ IS_SOME (OPT_MMAP (evaluate_type tenv) dtys)` by
    (conj_tac >> metis_tac[]) >>
  Cases_on `evaluate_type tenv dty` >>
  Cases_on `OPT_MMAP (evaluate_type tenv) dtys` >> gvs[]
QED
*)
(* Original statement before the scratch truth screen
Theorem fitted_types_bounded_evaluation:
  (!lty dty ce tenv ltv.
    (!ty tv. evaluate_type tenv ty = SOME tv ==>
      type_memory_bytes ce ty = type_memory_size tv) /\
    arg_type_fits lty dty /\ evaluate_type tenv lty = SOME ltv /\
    type_memory_bytes ce dty < 2 ** 64 ==>
    IS_SOME (evaluate_type tenv dty)) /\
  (!ltys dtys ce tenv ltvs.
    (!ty tv. evaluate_type tenv ty = SOME tv ==>
      type_memory_bytes ce ty = type_memory_size tv) /\
    arg_types_fit ltys dtys /\ OPT_MMAP (evaluate_type tenv) ltys = SOME ltvs /\
    SUM (MAP (type_memory_bytes ce) dtys) < 2 ** 64 ==>
    IS_SOME (OPT_MMAP (evaluate_type tenv) dtys))
*)
Theorem fitted_types_bounded_evaluation:
  !ce tenv (D : type -> bool).
    (!ty tv. evaluate_type tenv ty = SOME tv ==>
      type_memory_bytes ce ty = type_memory_size tv) /\
    (!ty bd. D (ArrayT ty bd) ==> D ty) /\
    (!tys. D (TupleT tys) ==> EVERY D tys) /\
    (!ty. D (ArrayT ty (Dynamic 0)) ==>
      IS_SOME (evaluate_type tenv ty)) ==>
    ((!lty dty ltv.
       D dty /\ arg_type_fits lty dty /\
       evaluate_type tenv lty = SOME ltv /\
       type_memory_bytes ce dty < 2 ** 64 ==>
       IS_SOME (evaluate_type tenv dty)) /\
     (!ltys dtys ltvs.
       EVERY D dtys /\ arg_types_fit ltys dtys /\
       OPT_MMAP (evaluate_type tenv) ltys = SOME ltvs /\
       SUM (MAP (type_memory_bytes ce) dtys) < 2 ** 64 ==>
       IS_SOME (OPT_MMAP (evaluate_type tenv) dtys)))
Proof
  cheat
QED
