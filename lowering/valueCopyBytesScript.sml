(*
 * Bytestrings under compile_store_memory: the copy ignores the source's
 * bound, and a value lies the same way at every bytestring type it has.
 *
 * TOP-LEVEL:
 *   compile_store_memory_bytestring_src — the copy at the destination type
 *   bytestring_val_in_memory_transfer, bytestring_val_footprint_eq,
 *   bytestring_val_store_size_eq — layout, footprint and store size agree
 *     across bytestring types
 *   bytestring_type_value, is_bytestring_word_type — bytestring types
 *   arg_type_fits_bytestring_target — a bytestring fits only a bytestring
 *)
Theory valueCopyBytes
Ancestors
  valueEncodingTyping[qualified]
  exprSimProps
  loweringPosts
   context compileEnv valueTypingMemoryProps vyperTyping vyperValue valueEncoding valueEncodingDefs
  vyperTypeSystem

(* A bytestring widens only to a bytestring. *)
Theorem arg_type_fits_bytestring_target:
  !t u. is_bytestring_type t /\ arg_type_fits t u ==> is_bytestring_type u
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `t` >> gvs[is_bytestring_type_def] >>
  rename1 `BaseT tb` >> Cases_on `tb` >> gvs[is_bytestring_type_def] >>
  TRY (rename1 `BytesT tbd` >> Cases_on `tbd` >> gvs[is_bytestring_type_def]) >>
  Cases_on `u` >> gvs[arg_type_fits_def, is_bytestring_type_def] >>
  rename1 `BaseT ub` >> Cases_on `ub` >>
  gvs[arg_type_fits_def, is_bytestring_type_def] >>
  rename1 `BytesT ubd` >> Cases_on `ubd` >>
  gvs[arg_type_fits_def, is_bytestring_type_def]
QED

Theorem compile_store_memory_bytestring_src:
  !cenv src dst dty sty.
    is_bytestring_type dty ==>
    compile_store_memory cenv src dst dty sty =
    compile_store_memory cenv src dst dty dty
Proof
  simp[compile_store_memory_def]
QED

Theorem is_bytestring_word_type:
  !t. is_bytestring_type t ==> ~is_word_type t
Proof
  Cases >> simp[is_bytestring_type_def] >>
  rename1 `BaseT bt` >> Cases_on `bt` >> simp[is_bytestring_type_def] >>
  TRY (rename1 `BytesT bd` >> Cases_on `bd`) >>
  simp[is_bytestring_type_def, is_word_type_def]
QED

Theorem bytestring_type_value:
  !tenv t tv.
    is_bytestring_type t /\ evaluate_type tenv t = SOME tv ==>
    (?n. tv = BaseTV (BytesT (Dynamic n))) \/ (?n. tv = BaseTV (StringT n))
Proof
  rpt gen_tac >> Cases_on `t` >> simp[is_bytestring_type_def] >>
  rename1 `BaseT bt` >> Cases_on `bt` >> simp[is_bytestring_type_def] >>
  TRY (rename1 `BytesT bd` >> Cases_on `bd`) >>
  rw[is_bytestring_type_def, evaluate_type_def]
QED

Theorem bytestring_val_in_memory_transfer:
  !tenv t1 t2 tv1 tv2 v off mem.
    is_bytestring_type t1 /\ is_bytestring_type t2 /\
    evaluate_type tenv t1 = SOME tv1 /\ evaluate_type tenv t2 = SOME tv2 /\
    value_has_type tv2 v /\ val_in_memory tv1 v off mem ==>
    val_in_memory tv2 v off mem
Proof
  rpt strip_tac >>
  qspecl_then [`tenv`, `t1`, `tv1`] mp_tac bytestring_type_value >>
  qspecl_then [`tenv`, `t2`, `tv2`] mp_tac bytestring_type_value >>
  simp[] >> rpt strip_tac >>
  Cases_on `v` >> gvs[value_has_type_def, val_in_memory_def]
QED

Theorem bytestring_val_footprint_eq:
  !tenv t1 t2 tv1 tv2 v.
    is_bytestring_type t1 /\ is_bytestring_type t2 /\
    evaluate_type tenv t1 = SOME tv1 /\ evaluate_type tenv t2 = SOME tv2 /\
    value_has_type tv1 v /\ value_has_type tv2 v ==>
    val_footprint tv1 v = val_footprint tv2 v
Proof
  rpt strip_tac >>
  qspecl_then [`tenv`, `t1`, `tv1`] mp_tac bytestring_type_value >>
  qspecl_then [`tenv`, `t2`, `tv2`] mp_tac bytestring_type_value >>
  simp[] >> rpt strip_tac >>
  Cases_on `v` >> gvs[value_has_type_def, val_footprint_def]
QED

Theorem bytestring_val_store_size_eq:
  !tenv t1 t2 tv1 tv2 v.
    is_bytestring_type t1 /\ is_bytestring_type t2 /\
    evaluate_type tenv t1 = SOME tv1 /\ evaluate_type tenv t2 = SOME tv2 /\
    value_has_type tv1 v /\ value_has_type tv2 v ==>
    val_store_size tv1 v = val_store_size tv2 v
Proof
  rpt strip_tac >>
  qspecl_then [`tenv`, `t1`, `tv1`] mp_tac bytestring_type_value >>
  qspecl_then [`tenv`, `t2`, `tv2`] mp_tac bytestring_type_value >>
  simp[] >> rpt strip_tac >>
  Cases_on `v` >> gvs[value_has_type_def, val_store_size_def]
QED

Theorem bytestring_val_wf:
  is_bytestring_type ty /\ evaluate_type tenv ty = SOME tv /\
  value_has_type tv v ==> val_wf tv v
Proof
  strip_tac >> irule (cj 1 valueEncodingTypingTheory.value_has_type_val_wf) >>
  simp[] >> drule_all bytestring_type_value >> rpt strip_tac >>
  Cases_on `v` >> gvs[inf_leaves_ok_def]
QED

(* A payload typed at two dynamic bounds fits either buffer. *)
Theorem bytestring_val_footprint_le:
  !tenv t1 t2 tv1 tv2 v.
    is_bytestring_type t1 /\ is_bytestring_type t2 /\
    evaluate_type tenv t1 = SOME tv1 /\ evaluate_type tenv t2 = SOME tv2 /\
    value_has_type tv1 v /\ value_has_type tv2 v ==>
    val_footprint tv1 v <= type_memory_size tv2
Proof
  rpt strip_tac >>
  `val_footprint tv1 v = val_footprint tv2 v` by
    metis_tac[bytestring_val_footprint_eq] >>
  simp[] >> irule val_footprint_le >> drule_all_then ACCEPT_TAC bytestring_val_wf
QED

Theorem bytestring_memory_bytes_positive:
  !cenv t. is_bytestring_type t ==> 0 < type_memory_bytes cenv t
Proof
  Cases_on `t` >> simp[is_bytestring_type_def] >>
  rename1 `BaseT bt` >> Cases_on `bt` >> simp[is_bytestring_type_def] >>
  FIRST [rename1 `BytesT bd` >> Cases_on `bd`, all_tac] >>
  simp[is_bytestring_type_def, type_memory_bytes_def]
QED

Theorem word_type_value_wf:
  is_word_type ty /\ evaluate_type env ty = SOME rt /\ value_has_type rt v ==>
  val_wf rt v
Proof
  strip_tac >> irule (cj 1 valueEncodingTypingTheory.value_has_type_val_wf) >>
   conj_tac >- first_assum ACCEPT_TAC >>
   Cases_on `ty` >> fs[compileEnvTheory.is_word_type_def]
   >- (rename1 `BaseT bt` >> Cases_on `bt` >> fs[compileEnvTheory.is_word_type_def] >>
       TRY (rename1 `BytesT bd` >> Cases_on `bd` >> fs[compileEnvTheory.is_word_type_def]) >>
       gvs[vyperValueTheory.evaluate_type_def, AllCaseEqs()] >>
       Cases_on `v` >> simp[vyperTypingTheory.inf_leaves_ok_def]) >>
   gvs[vyperValueTheory.evaluate_type_def, AllCaseEqs()] >>
   Cases_on `v` >> simp[vyperTypingTheory.inf_leaves_ok_def]
QED
