Theory valueInfMemory
Ancestors vyperTyping vyperValue vyperTypeDefaults valueEncodingDefs
  valueEncodingProofs valueTypingMemoryProps list pair

Theorem typed_no_inf_default_mutual[local]:
  (!tv v. value_has_type tv v /\ value_no_inf tv v ==>
          default_inf_leaves_ok (K F) tv) /\
  (!tvs vs. values_have_types tvs vs /\ values_inf_leaves_ok (K F) tvs vs ==>
            defaults_inf_leaves_ok (K F) tvs) /\
  (!tv:type_value n:num sparse:(num # value) list. T) /\
  (!tv:type_value vs:value list. T) /\
  (!ftypes fields.
    struct_has_type ftypes fields /\ fields_inf_leaves_ok (K F) ftypes fields ==>
    default_fields_inf_leaves_ok (K F) ftypes)
Proof
  ho_match_mp_tac value_has_type_ind >>
  simp[value_has_type_def, inf_leaves_ok_def, default_inf_leaves_ok_def]
QED

Theorem typed_no_inf_default:
  value_has_type tv v /\ value_no_inf tv v ==>
  default_inf_leaves_ok (K F) tv
Proof
  metis_tac[typed_no_inf_default_mutual]
QED

Theorem typed_memory_no_inf_elems[local]:
  (!v off. value_has_type tv v /\ val_in_memory tv v off mem ==>
           value_no_inf tv v) ==>
  ((!vs off. all_have_type tv vs /\ elems_in_memory vs off tv mem ==>
             all_inf_leaves_ok (K F) tv vs) /\
   (!kvs n off. sparse_has_type tv n kvs /\ kvs_in_memory kvs off tv mem ==>
                 sparse_inf_leaves_ok (K F) tv kvs))
Proof
  strip_tac >> conj_tac
  >- (Induct >> simp[value_has_type_def, val_in_memory_def, inf_leaves_ok_def] >>
      metis_tac[]) >>
  Induct >> simp[value_has_type_def, val_in_memory_def, inf_leaves_ok_def] >>
  Cases >> simp[value_has_type_def, val_in_memory_def, inf_leaves_ok_def] >>
  metis_tac[]
QED

Theorem typed_memory_no_inf_array[local]:
  (!v off. value_has_type tv v /\ val_in_memory tv v off mem ==>
           value_no_inf tv v) /\
  value_has_type tv (default_value tv) /\ bd <> Fixed 0 ==>
  !v off. value_has_type (ArrayTV tv bd) v /\
          val_in_memory (ArrayTV tv bd) v off mem ==>
          value_no_inf (ArrayTV tv bd) v
Proof
  strip_tac >> drule_then strip_assume_tac typed_memory_no_inf_elems >>
  Cases >> simp[value_has_type_def] >>
  rename1 `ArrayV av` >> Cases_on `av` >> Cases_on `bd` >>
  simp[value_has_type_def, val_in_memory_def, inf_leaves_ok_def] >>
  rpt strip_tac >> res_tac >> simp[] >>
  rename1 `kvs_in_memory kvs off tv mem` >>
  Cases_on `ALOOKUP kvs 0` >>
  metis_tac[typed_no_inf_default, kvs_in_memory_lookup,
            sparse_has_type_lookup, arithmeticTheory.NOT_ZERO_LT_ZERO]
QED

Theorem typed_memory_no_inf_tuple[local]:
  !tvs. EVERY (\tv. !v off. value_has_type tv v /\ val_in_memory tv v off mem ==>
                           value_no_inf tv v) tvs ==>
  !vs off. values_have_types tvs vs /\ tuple_in_memory vs tvs off mem ==>
           values_inf_leaves_ok (K F) tvs vs
Proof
  Induct
  >- (simp[] >> Cases >> simp[value_has_type_def, inf_leaves_ok_def]) >>
  gen_tac >> strip_tac >> Cases >>
  gvs[value_has_type_def, val_in_memory_def, inf_leaves_ok_def] >>
  metis_tac[]
QED

Theorem typed_memory_no_inf_fields[local]:
  !names tvs. LENGTH names = LENGTH tvs /\
  EVERY (\tv. !v off. value_has_type tv v /\ val_in_memory tv v off mem ==>
                      value_no_inf tv v) tvs ==>
  !fields off.
    struct_has_type (ZIP (names,tvs)) fields /\
    fields_in_memory fields (ZIP (names,tvs)) off mem ==>
    fields_inf_leaves_ok (K F) (ZIP (names,tvs)) fields
Proof
  Induct
  >- (Cases >> simp[] >> Cases >> simp[value_has_type_def, inf_leaves_ok_def]) >>
  gen_tac >> Cases >> simp[] >> strip_tac >> Cases >>
  gvs[value_has_type_def, val_in_memory_def, inf_leaves_ok_def] >>
  rename1 `struct_has_type _ (entry::rest)` >> PairCases_on `entry` >>
  gvs[value_has_type_def, val_in_memory_def, inf_leaves_ok_def] >>
  metis_tac[]
QED

Theorem evaluated_typed_memory_no_inf_mutual[local]:
  (!tenv ty tv. evaluate_type tenv ty = SOME tv ==>
    !v off. value_has_type tv v /\ val_in_memory tv v off mem ==>
            value_no_inf tv v) /\
  (!tenv tys acc tvs. evaluate_types tenv tys acc = SOME tvs /\
    EVERY (\tv. !v off. value_has_type tv v /\ val_in_memory tv v off mem ==>
                        value_no_inf tv v) acc ==>
    EVERY (\tv. !v off. value_has_type tv v /\ val_in_memory tv v off mem ==>
                        value_no_inf tv v) tvs)
Proof
  ho_match_mp_tac evaluate_type_ind >> rpt conj_tac >> rpt gen_tac
  >- (Cases_on `bt` >> simp[evaluate_type_def, AllCaseEqs()] >>
      rpt strip_tac >> gvs[] >> Cases_on `v` >>
      gvs[value_has_type_def, val_in_memory_def, inf_leaves_ok_def] >>
      rename1 `BytesT bd` >> Cases_on `bd` >>
      gvs[evaluate_type_def, value_has_type_def, inf_leaves_ok_def])
  >- (simp[evaluate_type_def, AllCaseEqs(), PULL_EXISTS] >>
      rpt strip_tac >> gvs[] >> Cases_on `v` >>
      gvs[value_has_type_def] >> rename1 `ArrayV av` >> Cases_on `av` >>
      gvs[value_has_type_def, val_in_memory_def, inf_leaves_ok_def] >>
      metis_tac[typed_memory_no_inf_tuple])
  >- (simp[evaluate_type_def, AllCaseEqs(), PULL_EXISTS] >>
      rpt strip_tac >> gvs[] >>
      drule default_value_has_type_thm >> strip_tac >>
      metis_tac[typed_memory_no_inf_array])
  >- (strip_tac >> rpt gen_tac >>
      simp[evaluate_type_def, AllCaseEqs(), PULL_EXISTS] >>
      rpt strip_tac >> gvs[] >> Cases_on `v` >>
      gvs[value_has_type_def, val_in_memory_def, inf_leaves_ok_def] >>
      imp_res_tac evaluate_types_length >> gvs[] >>
      irule typed_memory_no_inf_fields >> simp[] >>
      metis_tac[])
  >- (simp[evaluate_type_def, AllCaseEqs()] >> rpt strip_tac >>
      gvs[] >> Cases_on `v` >> simp[inf_leaves_ok_def])
  >- simp[evaluate_type_def, inf_leaves_ok_def]
  >- (rw[evaluate_type_def, EVERY_MEM] >> gvs[MEM_REVERSE] >> metis_tac[]) >>
  rw[evaluate_type_def, AllCaseEqs()] >> gvs[] >> metis_tac[]
QED

Theorem evaluated_typed_memory_no_inf:
  evaluate_type tenv ty = SOME tv /\ value_has_type tv v /\
  val_in_memory tv v off mem ==> value_no_inf tv v
Proof
  metis_tac[evaluated_typed_memory_no_inf_mutual]
QED

Theorem typed_value_in_memory_wf:
  (!tv v off. value_has_type tv v /\ val_in_memory tv v off mem ==>
    val_wf tv v) /\
  (!tvs vs off. values_have_types tvs vs /\ tuple_in_memory vs tvs off mem ==>
    tuple_val_wf vs tvs) /\
  (!tv n kvs off. sparse_has_type tv n kvs /\ kvs_in_memory kvs off tv mem ==>
    kvs_val_wf kvs tv n) /\
  (!tv vs off. all_have_type tv vs /\ elems_in_memory vs off tv mem ==>
    elems_val_wf vs tv) /\
  (!fts fs off. struct_has_type fts fs /\ fields_in_memory fs fts off mem ==>
    fields_val_wf fs fts)
Proof
  ho_match_mp_tac value_has_type_ind >>
  rw[value_has_type_def, val_in_memory_def, val_wf_def, valueEncodingTheory.type_memory_size_def] >>
  res_tac >> fs[] >>
  irule arithmeticTheory.LESS_EQ_TRANS >>
  goal_assum (drule_at Any) >> simp[valueTypingMemoryPropsTheory.word_size_capacity]
QED
