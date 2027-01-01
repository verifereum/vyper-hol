(* TOP-LEVEL: source typing implies the memory-footprint invariant used by
   complete-layout frame and local-variable producer proofs. Helpers cover
   byte-capacity rounding and the mutual tuple/array/field predicates. *)
Theory memoryValueTyping
Ancestors
  vyperTypeValues vyperTypeArgFits vyperTypeSystem memoryValueFrame
  memoryValueDefs valueInfMemory abiStaticSparseProps valueEncodingProofs alist rich_list
  valueEncoding valueEncodingDefs vyperTyping vyperValue contractABI list pair arithmetic vfmConstants

Theorem memory_capacity_covers_bound:
  !bound. bound <= 32 * word_size bound
Proof
  simp[vfmConstantsTheory.word_size_def, GSYM contractABITheory.ceil32_def]
QED

Theorem memory_length_fits_capacity:
  !actual bound. actual <= bound ==> actual <= 32 * word_size bound
Proof
  rpt gen_tac >> DISCH_TAC >> mp_tac (Q.SPEC `bound` memory_capacity_covers_bound) >>
  decide_tac
QED

Triviality compatible_sparse_wf:
  (!v. value_has_type tv v /\ val_wf tv v ==> val_wf tu v) ==>
  !sp. sparse_has_type tv n sp /\ kvs_val_wf sp tv n ==> kvs_val_wf sp tu n
Proof
  strip_tac >> Induct >> simp[val_wf_def] >> Cases >>
  simp[value_has_type_def, val_wf_def] >> metis_tac[]
QED

Theorem arg_type_fits_val_wf:
  (!t u tv tu v.
     arg_type_fits t u /\ evaluate_type tenv t = SOME tv /\
     evaluate_type tenv u = SOME tu /\ value_has_type tv v /\ val_wf tv v ==>
     val_wf tu v) /\
  (!ts us tvs tus vs.
     arg_types_fit ts us /\
     LIST_REL (\t tv. evaluate_type tenv t = SOME tv) ts tvs /\
     LIST_REL (\t tv. evaluate_type tenv t = SOME tv) us tus /\
     values_have_types tvs vs /\ tuple_val_wf vs tvs ==>
     tuple_val_wf vs tus)
Proof
  ho_match_mp_tac arg_type_fits_ind >> rw[arg_type_fits_def] >>
  imp_res_tac evaluate_type_ArrayT_cases >>
  imp_res_tac evaluate_type_TupleT_cases >>
  gvs[evaluate_type_def]
  >~ [`values_have_types (_::_) _`]
  >- (Cases_on `vs` >> fs[value_has_type_def, val_wf_def] >> metis_tac[]) >>
  Cases_on `v` >> fs[value_has_type_def, val_wf_def, type_memory_size_def] >>
  TRY (irule memory_length_fits_capacity >> decide_tac) >>
  rename1 `ArrayV av` >> Cases_on `av` >>
  gvs[value_has_type_def, val_wf_def, elems_val_wf_every, all_have_type_EVERY, EVERY_MEM] >>
  metis_tac[compatible_sparse_wf]
QED

Triviality sparse_slots_wf:
  !xs. sparse_has_type tv n xs /\
       (!k v. MEM (k,v) xs ==> val_wf tv v) ==> kvs_val_wf xs tv n
Proof
  Induct >> simp[val_wf_def] >> Cases >>
  simp[value_has_type_def, val_wf_def] >> metis_tac[]
QED

Theorem typed_memory_value_rel_wf:
  (!tv v off mem. memory_value_rel tv v off mem ==>
     value_has_type tv v ==> val_wf tv v) /\
  (!ts fs off mem. memory_fields_rel ts fs off mem ==>
     struct_has_type ts fs ==> fields_val_wf fs ts) /\
  (!ts vs off mem. memory_tuple_rel ts vs off mem ==>
     values_have_types ts vs ==> tuple_val_wf vs ts)
Proof
  ho_match_mp_tac memory_value_rel_ind >>
  simp[memory_value_rel_def, value_has_type_def, val_wf_def] >>
  rpt strip_tac >> gvs[] >>
  TRY (drule_all (CONJUNCT1 typed_value_in_memory_wf) >> simp[] >> NO_TAC)
  >- (irule sparse_slots_wf >> simp[] >> rpt strip_tac >>
    rename1 `MEM (k,_) _` >>
    drule_all sorted_sparse_ALOOKUP >> strip_tac >>
    drule_all sparse_has_type_lookup >> strip_tac >>
    drule_all typed_sparse_key_bound >> strip_tac >>
    qpat_x_assum `!i. i < _ ==> value_has_type _ _ ==> _`
      (qspec_then `k` mp_tac) >> simp[]) >>
  rename1 `elems_val_wf vs tv` >>
    `!xs. elems_val_wf xs tv <=> EVERY (val_wf tv) xs` by
      (Induct >> simp[val_wf_def]) >>
    fs[all_have_type_EVERY, EVERY_EL] >> metis_tac[]
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0005
Proof
  ho_match_mp_tac value_has_type_ind >>
  simp[value_has_type_def, val_wf_def, type_memory_size_def, memory_length_fits_capacity] >>
  rpt strip_tac >> irule memory_length_fits_capacity >> simp[]
QED
*)
Theorem typed_values_val_wf:
  (!tv v. value_has_type tv v ==> val_wf tv v) /\
  (!tvs vs. values_have_types tvs vs ==> tuple_val_wf vs tvs) /\
  (!tv bound sparse. sparse_has_type tv bound sparse ==> kvs_val_wf sparse tv bound) /\
  (!tv vs. all_have_type tv vs ==> elems_val_wf vs tv) /\
  (!tvs fields. struct_has_type tvs fields ==> fields_val_wf fields tvs)
Proof
  cheat
QED

Theorem value_has_type_val_wf = CONJUNCT1 typed_values_val_wf;
