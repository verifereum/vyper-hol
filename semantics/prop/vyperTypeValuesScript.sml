(*
 * Runtime value/type bridge lemmas for the fresh Vyper type system.
 *)

Theory vyperTypeValues
Ancestors
  list rich_list pred_set prim_rec arithmetic finite_map option pair
  vyperAST vyperValue vyperValueOperation vyperMisc vyperABI
  vyperState vyperContext vyperStorage vyperInterpreter
  vyperTyping vyperEncodeDecode vyperArith vyperTypeSystem vyperTypeInvariants
Libs
  wordsLib

(* ===== Basic evaluate_type / value_has_type bridge ===== *)

Theorem evaluate_type_well_formed_type_value:
  evaluate_type tenv ty = SOME tv ==> well_formed_type_value tv
Proof
  metis_tac[evaluate_type_well_formed]
QED

Theorem value_has_type_NoneTV[simp]:
  value_has_type NoneTV v <=> v = NoneV
Proof
  Cases_on `v` >> simp[value_has_type_def]
QED

Theorem value_has_type_BoolTV:
  value_has_type (BaseTV BoolT) v ==> ?b. v = BoolV b
Proof
  Cases_on `v` >> simp[value_has_type_def]
QED

Theorem value_has_type_StringTV:
  value_has_type (BaseTV (StringT n)) v ==> ?s. v = StringV s
Proof
  Cases_on `v` >> simp[value_has_type_def]
QED

Theorem evaluate_type_NoneT[simp]:
  evaluate_type tenv NoneT = SOME NoneTV
Proof
  simp[evaluate_type_def]
QED

Theorem evaluate_type_NoneTV_imp_NoneT:
  evaluate_type tenv ty = SOME NoneTV ==> ty = NoneT
Proof
  Cases_on `ty` >> gvs[evaluate_type_def, AllCaseEqs()]
QED

Theorem evaluate_type_not_NoneT_imp_not_NoneTV:
  evaluate_type tenv ty = SOME tyv /\ ty <> NoneT ==> tyv <> NoneTV
Proof
  metis_tac[evaluate_type_NoneTV_imp_NoneT]
QED

Theorem evaluate_type_BaseT_cases:
  evaluate_type tenv (BaseT bt) = SOME tv ==>
  ?btv. tv = BaseTV btv
Proof
  Cases_on `bt` >> rw[evaluate_type_def, AllCaseEqs(), LET_THM]
QED

Theorem evaluate_type_not_ArrayT_imp_not_ArrayTV:
  evaluate_type tenv ty = SOME tyv /\ (!t bd. ty <> ArrayT t bd) ==>
  !t b. tyv <> ArrayTV t b
Proof
  Cases_on `ty` >> rpt strip_tac >>
  gvs[evaluate_type_def, AllCaseEqs(), LET_THM]
QED

Theorem evaluate_type_ArrayT_cases:
  evaluate_type tenv (ArrayT elem bd) = SOME tv ==>
  ?elem_tv. tv = ArrayTV elem_tv bd /\ evaluate_type tenv elem = SOME elem_tv
Proof
  rw[evaluate_type_def, AllCaseEqs(), LET_THM]
QED

Theorem evaluate_type_TupleT_cases:
  evaluate_type tenv (TupleT tys) = SOME tv ==>
  ?tvs. tv = TupleTV tvs /\ LIST_REL (\ty tv. evaluate_type tenv ty = SOME tv) tys tvs
Proof
  rw[evaluate_type_def, AllCaseEqs(), LET_THM]
  >> gvs[evaluate_types_OPT_MMAP, OPT_MMAP_SOME_IFF]
  >> gvs[LIST_REL_EL_EQN, EVERY_EL, EL_MAP, IS_SOME_EXISTS]
  >> rw[] >> first_x_assum drule >> rw[]
  >> rw[]
QED

Theorem evaluate_type_tuple_member:
  evaluate_type tenv (TupleT tys) = SOME tv /\ i < LENGTH tys ==>
  ?tvs. tv = TupleTV tvs /\ i < LENGTH tvs /\
        evaluate_type tenv (EL i tys) = SOME (EL i tvs)
Proof
  strip_tac >> drule evaluate_type_TupleT_cases >>
  simp[LIST_REL_EL_EQN] >> metis_tac[]
QED

(* ===== Literal soundness ===== *)

Theorem well_typed_literal_sound:
  well_typed_literal ty lit /\ evaluate_type tenv ty = SOME tv ==>
  value_has_type tv (evaluate_literal lit)
Proof
  Cases_on `ty` >> Cases_on `lit` >> rw[] >>
  gvs[well_typed_literal_def, evaluate_type_def, evaluate_literal_def,
      value_has_type_def, AllCaseEqs(), LET_THM, within_int_bound_def] >>
  gvs[evaluate_type_def, value_has_type_def, compatible_bound_def]
QED

Theorem literal_value_result_typed:
  well_typed_literal ty lit /\ evaluate_type tenv ty = SOME tv ==>
  value_result_typed (Value (evaluate_literal lit)) tv
Proof
  rw[value_result_typed_def] >> drule_all well_typed_literal_sound >> simp[]
QED

(* ===== Lists ===== *)

(* ===== Top-level values ===== *)

Theorem value_result_typed_Value:
  value_result_typed (Value v) tv <=> value_has_type tv v
Proof
  simp[value_result_typed_def]
QED

Theorem value_result_is_value:
  value_result_typed res tv ==> ?v. res = Value v
Proof
  rw[value_result_typed_def] >> metis_tac[]
QED

Theorem no_inf_array[local]:
  (!v. value_no_inf tv v) /\ default_inf_leaves_ok (K F) tv ==>
  !bd. (!v. value_no_inf (ArrayTV tv bd) v) /\
       default_inf_leaves_ok (K F) (ArrayTV tv bd)
Proof
  strip_tac >>
  `(!vs. all_inf_leaves_ok (K F) tv vs) /\
   (!kvs. sparse_inf_leaves_ok (K F) tv kvs)` by
    (conj_tac >- (Induct >> simp[inf_leaves_ok_def]) >>
     Induct >> simp[inf_leaves_ok_def] >>
     Cases >> simp[inf_leaves_ok_def]) >>
  Cases >> simp[default_inf_leaves_ok_def] >>
  Cases >> simp[inf_leaves_ok_def] >>
  rename1 `ArrayV av` >> Cases_on `av` >> simp[inf_leaves_ok_def]
QED

Theorem no_inf_tuple[local]:
  !tvs. EVERY (\tv. (!v. value_no_inf tv v) /\ default_inf_leaves_ok (K F) tv) tvs ==>
  (!vs. values_inf_leaves_ok (K F) tvs vs) /\ defaults_inf_leaves_ok (K F) tvs
Proof
  Induct >> simp[inf_leaves_ok_def, default_inf_leaves_ok_def] >>
  rpt strip_tac >> res_tac >> simp[] >>
  Cases_on `vs` >> simp[inf_leaves_ok_def]
QED

Theorem no_inf_fields[local]:
  !names tvs. LENGTH names = LENGTH tvs /\
  EVERY (\tv. (!v. value_no_inf tv v) /\ default_inf_leaves_ok (K F) tv) tvs ==>
  (!fields. fields_inf_leaves_ok (K F) (ZIP (names,tvs)) fields) /\
  default_fields_inf_leaves_ok (K F) (ZIP (names,tvs))
Proof
  Induct
  >- (Cases >> simp[default_inf_leaves_ok_def] >>
      Cases >> simp[inf_leaves_ok_def]) >>
  gen_tac >> Cases >> simp[inf_leaves_ok_def, default_inf_leaves_ok_def] >>
  rpt strip_tac >> res_tac >> simp[] >>
  Cases_on `fields` >> simp[inf_leaves_ok_def] >>
  rename1 `fields_inf_leaves_ok _ _ (entry::rest)` >>
  PairCases_on `entry` >> simp[inf_leaves_ok_def]
QED

Theorem assignable_type_evaluate_inf_leaves[local]:
  (!tenv ty tv. evaluate_type tenv ty = SOME tv /\ assignable_type tenv ty ==>
    (!v. value_no_inf tv v) /\ default_inf_leaves_ok (K F) tv) /\
  (!tenv tys acc tvs. evaluate_types tenv tys acc = SOME tvs /\
    EVERY (assignable_type tenv) tys /\
    EVERY (\tv. (!v. value_no_inf tv v) /\ default_inf_leaves_ok (K F) tv) acc ==>
    EVERY (\tv. (!v. value_no_inf tv v) /\ default_inf_leaves_ok (K F) tv) tvs)
Proof
  ho_match_mp_tac evaluate_type_ind >> rpt conj_tac >> rpt gen_tac
  >- (Cases_on `bt` >> simp[evaluate_type_def, assignable_type_def, AllCaseEqs()] >>
      rpt strip_tac >> gvs[default_inf_leaves_ok_def] >>
      Cases_on `v` >> simp[inf_leaves_ok_def] >>
      rename1 `BytesT bd` >> Cases_on `bd` >>
      gvs[evaluate_type_def, inf_leaves_ok_def, default_inf_leaves_ok_def])
  >- (simp[evaluate_type_def, assignable_type_def, AllCaseEqs(), PULL_EXISTS] >>
      rpt strip_tac >> gvs[default_inf_leaves_ok_def] >>
      imp_res_tac no_inf_tuple >> simp[] >>
      Cases_on `v` >> simp[inf_leaves_ok_def] >>
      rename1 `ArrayV av` >> Cases_on `av` >> simp[inf_leaves_ok_def])
  >- (simp[evaluate_type_def, assignable_type_def, AllCaseEqs(), PULL_EXISTS] >>
      rpt strip_tac >> gvs[] >> metis_tac[no_inf_array])
  >- (strip_tac >> rpt gen_tac >>
      simp[evaluate_type_def, assignable_type_def, AllCaseEqs(), PULL_EXISTS] >>
      rpt strip_tac >> gvs[default_inf_leaves_ok_def] >>
      `LENGTH (MAP FST args) = LENGTH tvs` by
        (qpat_x_assum `evaluate_types _ _ _ = SOME _` mp_tac >>
         rw[evaluate_types_OPT_MMAP, OPTION_MAP_EQ_SOME,
            OPT_MMAP_SOME_IFF, PULL_EXISTS]) >>
      `EVERY (\tv. (!v. value_no_inf tv v) /\ default_inf_leaves_ok (K F) tv) tvs` by
        (first_x_assum irule >> gvs[EVERY_MAP, combinTheory.o_DEF]) >>
      drule_all_then strip_assume_tac no_inf_fields >> simp[] >>
      Cases_on `v` >> simp[inf_leaves_ok_def])
  >- (simp[evaluate_type_def, assignable_type_def, AllCaseEqs()] >>
      rpt strip_tac >> gvs[default_inf_leaves_ok_def] >>
      Cases_on `v` >> simp[inf_leaves_ok_def])
  >- simp[assignable_type_def]
  >- (rw[evaluate_type_def, EVERY_MEM] >> gvs[MEM_REVERSE]) >>
  rw[evaluate_type_def, AllCaseEqs()] >> gvs[] >> metis_tac[]
QED

Theorem assignable_type_evaluate_no_inf:
  assignable_type tenv ty /\ evaluate_type tenv ty = SOME tv ==>
  default_inf_leaves_ok (K F) tv /\ !v. value_no_inf tv v
Proof
  metis_tac[assignable_type_evaluate_inf_leaves]
QED
