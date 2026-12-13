(* Shared source boundary for digest comparisons; no hash injectivity assumed. *)
Theory exprBopDigestProps
Ancestors
  exprBopSimDefs vyperTypeBytesCrypto venomMemProps compileEnv
  bytesSnapshotMemory[qualified]
  vyperTypeSystem vyperContext vyperValueOperation vyperTyping vyperMisc byte words

Theorem comparison_digest_eq:
  (word_of_bytes T (0w:bytes32) (Keccak_256_w64 xs) =
   word_of_bytes T (0w:bytes32) (Keccak_256_w64 ys)) <=>
  Keccak_256_w64 xs = Keccak_256_w64 ys
Proof
  eq_tac >- (strip_tac >>
    irule (word_of_bytes_be_inj |> INST_TYPE [alpha |-> ``:256``]) >>
    simp[LENGTH_Keccak_256_w64, dividesTheory.compute_divides]) >>
  simp[]
QED

Theorem fitted_bytestring_types[local]:
  (!t u. arg_type_fits t u ==> (is_bytestring_type t \/ is_bytestring_type u) ==>
    (?n m. t = BaseT (BytesT (Dynamic n)) /\ u = BaseT (BytesT (Dynamic m))) \/
    (?n m. t = BaseT (StringT n) /\ u = BaseT (StringT m))) /\
  (!ts us. arg_types_fit ts us ==> T)
Proof
  ho_match_mp_tac arg_type_fits_ind >>
  rw[arg_type_fits_def, is_bytestring_type_def] >>
  drule_then strip_assume_tac bytesSnapshotMemoryTheory.bytestring_type_cases >>
  gvs[]
QED

Theorem comparison_fitted_bytestring_types:
  is_bytestring_type ty /\ (arg_type_fits ty ty' \/ arg_type_fits ty' ty) ==>
  (?n m. ty = BaseT (BytesT (Dynamic n)) /\ ty' = BaseT (BytesT (Dynamic m))) \/
  (?n m. ty = BaseT (StringT n) /\ ty' = BaseT (StringT m))
Proof
  strip_tac >> metis_tac[fitted_bytestring_types]
QED

Theorem comparison_source_result_fitted:
  (bop = Eq \/ bop = NotEq) /\
  (?cap. ty = BaseT (BytesT (Dynamic cap)) \/ ty = BaseT (StringT cap)) /\
  (arg_type_fits ty ty' \/ arg_type_fits ty' ty) /\
  evaluate_type tenv ty = SOME tv /\ evaluate_type tenv ty' = SOME tv' /\
  value_has_type tv v1 /\ value_has_type tv' v2 /\
  ((?bs. v1 = BytesV bs /\ d1 = word_of_bytes T (0w:bytes32) (Keccak_256_w64 bs)) \/
   (?str. v1 = StringV str /\ d1 = word_of_bytes T (0w:bytes32)
       (Keccak_256_w64 (MAP (n2w o ORD) str)))) /\
  ((?bs. v2 = BytesV bs /\ d2 = word_of_bytes T (0w:bytes32) (Keccak_256_w64 bs)) \/
   (?str. v2 = StringV str /\ d2 = word_of_bytes T (0w:bytes32)
       (Keccak_256_w64 (MAP (n2w o ORD) str)))) ==>
  !ss. bop_result cx ann bop [ty; ty'] v1 v2 ss =
    INL (BoolV (if bop = Eq then d1 = d2 else d1 <> d2))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `is_bytestring_type ty` by
    (qpat_assum `?cap. _` strip_assume_tac >> simp[is_bytestring_type_def]) >>
  drule_all_then strip_assume_tac comparison_fitted_bytestring_types >>
  qpat_x_assum `bop = Eq \/ bop = NotEq` strip_assume_tac >>
  qpat_x_assum `(?bs. v1 = BytesV bs /\ _) \/ _` strip_assume_tac >>
  qpat_x_assum `(?bs. v2 = BytesV bs /\ _) \/ _` strip_assume_tac >>
  gvs[vyperValueTheory.evaluate_type_def, value_has_type_def] >>
  gvs[exprBopSimDefsTheory.bop_result_def, evaluate_builtin_def,
      vyperValueOperationTheory.evaluate_binop_def,
      vyperValueOperationTheory.binop_negate_def, comparison_digest_eq,
      vyperValueTheory.evaluate_type_def] >>
  simp[vyperMiscTheory.n2w_o_ORD_eq]
QED

Theorem comparison_source_result:
  (bop = Eq \/ bop = NotEq) /\
  (?cap. ty = BaseT (BytesT (Dynamic cap)) \/ ty = BaseT (StringT cap)) /\
  evaluate_type tenv ty = SOME tv /\
  value_has_type tv v1 /\ value_has_type tv v2 /\
  ((?bs. v1 = BytesV bs /\ d1 = word_of_bytes T (0w:bytes32) (Keccak_256_w64 bs)) \/
   (?str. v1 = StringV str /\ d1 = word_of_bytes T (0w:bytes32)
       (Keccak_256_w64 (MAP (n2w o ORD) str)))) /\
  ((?bs. v2 = BytesV bs /\ d2 = word_of_bytes T (0w:bytes32) (Keccak_256_w64 bs)) \/
   (?str. v2 = StringV str /\ d2 = word_of_bytes T (0w:bytes32)
       (Keccak_256_w64 (MAP (n2w o ORD) str)))) ==>
  !ss. bop_result cx ann bop [ty; ty] v1 v2 ss =
    INL (BoolV (if bop = Eq then d1 = d2 else d1 <> d2))
Proof
  mp_tac (Q.INST [`ty'` |-> `ty`, `tv'` |-> `tv`]
    comparison_source_result_fitted) >> simp[] >> metis_tac[]
QED
