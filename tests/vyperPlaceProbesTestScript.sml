Theory vyperPlaceProbesTest
Ancestors
  list vyperState vyperTyping vyperPlaceResultTyping
Libs
  wordsLib intLib

Theorem tuple_literal_subscript_source_probe:
  subscript_type_ok (TupleT [BaseT BoolT])
    (Literal (BaseT (UintT 256)) (IntL 0)) (BaseT BoolT)
Proof
  EVAL_TAC
QED

Theorem memory_eval_path_tuple_extension_probe:
  lookup_scopes id st.scopes = SOME entry /\
  entry.type = TupleTV [BaseTV BoolT] /\
  entry.value = ArrayV (TupleV [BoolV T]) ==>
  extend_place cx (PlaceR (MemoryPlace id []))
    (ValueSubscript (IntV 0)) st =
    (INL (PlaceR (MemoryPlace id [ValueSubscript (IntV 0)])),st) /\
  memory_eval_path entry.type [ValueSubscript (IntV 0)]
Proof
  rpt strip_tac >>
  gvs[extend_place_def, place_type_value_def, read_place_def,
       get_scopes_def, lift_option_type_def,
       lift_sum_def, bind_def, ignore_bind_def, return_def,
       evaluate_subscripts_def, subscripts_type_def, subscript_type_def,
       vyperValueOperationTheory.array_index_def, oEL_def,
       extend_memory_place_def, memory_eval_path_def]
QED

Theorem tuple_sparse_metadata_probe:
  subscripts_type (TupleTV [ArrayTV (BaseTV BoolT) (Fixed 1)])
    [ValueSubscript (IntV 0)] = SOME (ArrayTV (BaseTV BoolT) (Fixed 1)) /\
  evaluate_subscripts (TupleTV [ArrayTV (BaseTV BoolT) (Fixed 1)])
    (ArrayV (TupleV [ArrayV (SArrayV [])])) [ValueSubscript (IntV 0)] =
    INL (ArrayV (SArrayV [])) /\
  evaluate_subscripts (ArrayTV (BaseTV BoolT) (Fixed 1))
    (ArrayV (SArrayV [])) [ValueSubscript (IntV 0)] = INL (BoolV F) /\
  evaluate_subscripts (TupleTV [ArrayTV (BaseTV BoolT) (Fixed 1)])
    (ArrayV (TupleV [ArrayV (SArrayV [])]))
    [ValueSubscript (IntV 0); ValueSubscript (IntV 0)] =
    INL (BoolV F)
Proof
  EVAL_TAC
QED

Theorem tuple_metadata_present_dense_probes:
  evaluate_subscripts (TupleTV [ArrayTV (BaseTV BoolT) (Fixed 1)])
    (ArrayV (TupleV [ArrayV (SArrayV [(0,BoolV T)])]))
    [ValueSubscript (IntV 0); ValueSubscript (IntV 0)] = INL (BoolV T) /\
  evaluate_subscripts (TupleTV [ArrayTV (BaseTV BoolT) (Dynamic 1)])
    (ArrayV (TupleV [ArrayV (DynArrayV [BoolV T])]))
    [ValueSubscript (IntV 0); ValueSubscript (IntV 0)] = INL (BoolV T) /\
  evaluate_subscripts (TupleTV [TupleTV [BaseTV BoolT]])
    (ArrayV (TupleV [ArrayV (TupleV [BoolV T])]))
    [ValueSubscript (IntV 0); ValueSubscript (IntV 0)] = INL (BoolV T)
Proof
  EVAL_TAC
QED

Theorem tuple_metadata_nested_sparse_probes:
  evaluate_subscripts
    (TupleTV [StructTV [("f",ArrayTV (BaseTV BoolT) (Fixed 1))]])
    (ArrayV (TupleV [StructV [("f",ArrayV (SArrayV []))]]))
    [ValueSubscript (IntV 0); AttrSubscript "f"; ValueSubscript (IntV 0)] =
    INL (BoolV F) /\
  evaluate_subscripts
    (ArrayTV (TupleTV [ArrayTV (BaseTV BoolT) (Fixed 1)]) (Dynamic 1))
    (ArrayV (DynArrayV [ArrayV (TupleV [ArrayV (SArrayV [])])]))
    [ValueSubscript (IntV 0); ValueSubscript (IntV 0); ValueSubscript (IntV 0)] =
    INL (BoolV F)
Proof
  EVAL_TAC
QED

Theorem tuple_sparse_delayed_read_probe:
  lookup_scopes id st.scopes = SOME entry /\
  entry.type = TupleTV [ArrayTV (BaseTV BoolT) (Fixed 1)] /\
  entry.value = ArrayV (TupleV [ArrayV (SArrayV [])]) ==>
  extend_place cx
    (PlaceR (MemoryPlace id [ValueSubscript (IntV 0)]))
    (ValueSubscript (IntV 0)) st =
    (INL (PlaceR (MemoryPlace id
      [ValueSubscript (IntV 0); ValueSubscript (IntV 0)])),st) /\
  evaluate_subscripts entry.type entry.value [ValueSubscript (IntV 0); ValueSubscript (IntV 0)] =
    INL (BoolV F)
Proof
  rpt strip_tac >>
  gvs[extend_place_def, place_type_value_def, read_place_def,
      get_scopes_def, lift_option_type_def, lift_sum_def, bind_def, ignore_bind_def,
      return_def, evaluate_subscripts_def, subscripts_type_def, subscript_type_def,
      vyperValueOperationTheory.array_index_def, oEL_def, vyperValueTheory.default_value_def,
      extend_memory_place_def]
QED

Theorem tuple_sparse_read_typed_probe:
  lookup_scopes id st.scopes = SOME entry /\
  entry.type = TupleTV [ArrayTV (BaseTV BoolT) (Fixed 1)] /\
  entry.value = ArrayV (TupleV [ArrayV (SArrayV [])]) ==>
  read_place cx (MemoryPlace id
    [ValueSubscript (IntV 0); ValueSubscript (IntV 0)]) st = (INL (BoolV F),st) /\
  value_has_type (BaseTV BoolT) (BoolV F)
Proof
  rpt strip_tac >>
  gvs[read_place_def, get_scopes_def, lift_option_type_def,
      bind_def, lift_sum_def, return_def, evaluate_subscripts_def,
      subscripts_type_def, subscript_type_def,
      vyperValueOperationTheory.array_index_def, oEL_def, value_has_type_def,
      vyperValueTheory.default_value_def]
QED

Theorem tuple_sparse_trusted_parent_probe:
  entry.type = TupleTV [ArrayTV (BaseTV BoolT) (Fixed 1)] /\
  entry.value = ArrayV (TupleV [ArrayV (SArrayV [])]) ==>
  value_has_type entry.type entry.value /\ well_formed_type_value entry.type /\
  evaluate_subscripts entry.type entry.value [ValueSubscript (IntV 0)] =
    INL (ArrayV (SArrayV []))
Proof
  rpt strip_tac >>
  gvs[value_has_type_def, well_formed_type_value_def, evaluate_subscripts_def,
      vyperValueOperationTheory.array_index_def, oEL_def] >> EVAL_TAC
QED

Theorem nested_pop_region_probe:
  tv = ArrayTV (ArrayTV (BaseTV (UintT 256)) (Dynamic 3)) (Dynamic 3) /\
  initial = ArrayV (DynArrayV [ArrayV (DynArrayV [IntV 1; IntV 2])]) /\
  shortened = ArrayV (DynArrayV [ArrayV (DynArrayV [IntV 1])]) /\
  emptied = ArrayV (DynArrayV []) /\
  child = [ValueSubscript (IntV 0)] ==>
  assign_subscripts tv initial child PopOp = INL shortened /\
  assign_subscripts tv shortened [] PopOp = INL emptied /\
  evaluate_subscripts tv emptied (child ++ [ValueSubscript (IntV 0)]) =
    INR (RuntimeError "evaluate_subscripts array_index") /\
  evaluate_subscripts tv emptied (child ++ [ValueSubscript (IntV 1)]) =
    INR (RuntimeError "evaluate_subscripts array_index")
Proof
  strip_tac >> gvs[] >> EVAL_TAC
QED

Theorem unrelated_pop_region_probe:
  tv = ArrayTV (ArrayTV (BaseTV (UintT 256)) (Dynamic 3)) (Dynamic 3) /\
  initial = ArrayV (DynArrayV [ArrayV (DynArrayV [IntV 1]);
                              ArrayV (DynArrayV [IntV 2])]) /\
  shortened = ArrayV (DynArrayV [ArrayV (DynArrayV [IntV 1]);
                                ArrayV (DynArrayV [])]) ==>
  assign_subscripts tv initial [ValueSubscript (IntV 1)] PopOp = INL shortened /\
  evaluate_subscripts tv shortened [ValueSubscript (IntV 0); ValueSubscript (IntV 0)] =
    INL (IntV 1)
Proof
  strip_tac >> gvs[] >> EVAL_TAC
QED
