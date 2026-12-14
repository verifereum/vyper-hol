(* EVAL sanity checks of the place evaluator: memory paths, pops, delayed
   reads and storage writes, and small programs through eval_stmt. *)
Theory vyperPlaceSanityTest
Ancestors
  finite_map vyperValue vyperValueOperation vyperState vyperInterpreter
Libs
  wordsLib intLib monadsyntax

val () = monadsyntax.enable_monad "vyper_evaluation";

Theorem place_delayed_pop_read:
  !cx.
  let tv = ArrayTV (BaseTV (UintT 256)) (Dynamic 3);
      entry = <|assignable := T; type := tv; value := ArrayV (DynArrayV [IntV 5])|>;
      st = empty_state with scopes := [FEMPTY |+ ("d",entry)]
  in case pop_place cx (MemoryPlace "d" []) st of
       (INL (Value v),st') =>
         v = IntV 5 /\
         read_place cx (MemoryPlace "d" [ValueSubscript (IntV 0)]) st' =
           (INR (Error (RuntimeError "evaluate_subscripts array_index")),st')
     | _ => F
Proof
  EVAL_TAC >> simp[integerTheory.INT_LE_REFL] >> EVAL_TAC
QED

Theorem place_nested_pop_read:
  !cx.
  let row_ty = ArrayTV (BaseTV (UintT 256)) (Dynamic 3);
      entry = <|assignable := T; type := ArrayTV row_ty (Dynamic 3);
        value := ArrayV (DynArrayV [ArrayV (DynArrayV [IntV 1; IntV 2])])|>;
      st = empty_state with scopes := [FEMPTY |+ ("d",entry)]
  in case pop_place cx (MemoryPlace "d" [ValueSubscript (IntV 0)]) st of
       (INL (Value v),st') =>
         v = IntV 2 /\
         read_place cx (MemoryPlace "d" [ValueSubscript (IntV 0); ValueSubscript (IntV 0)]) st' =
           (INL (IntV 1),st')
     | _ => F
Proof
  EVAL_TAC >> simp[integerTheory.INT_LE_REFL] >> EVAL_TAC
QED

Theorem place_fixed_extension_oob:
  !cx st. extend_storage_place cx F 0w (ArrayTV (BaseTV (UintT 256)) (Fixed 1))
    (ValueSubscript (IntV 1)) st =
    (INR (Error (RuntimeError "array fixed oob")),st)
Proof
  EVAL_TAC >> simp[]
QED

Theorem place_pop_then_delayed_read:
  !cx.
  let entry = <|assignable := T;
      type := ArrayTV (BaseTV (UintT 256)) (Dynamic 3);
      value := ArrayV (DynArrayV [IntV 5])|>;
      st = empty_state with scopes := [FEMPTY |+ ("d",entry)]
  in FST ((do
      saved <- pop_place cx (MemoryPlace "d" []);
      write_place cx (MemoryPlace "d" []) (ArrayV (DynArrayV [IntV 9]));
      read_result cx saved
    od) st) = INL (IntV 5)
Proof
  EVAL_TAC >> simp[] >> EVAL_TAC >> simp[]
QED

Theorem place_nested_pop_sequence:
  !cx.
  let entry = <|assignable := T;
      type := ArrayTV (ArrayTV (BaseTV (UintT 256)) (Dynamic 3)) (Dynamic 3);
      value := ArrayV (DynArrayV [ArrayV (DynArrayV [IntV 1; IntV 2])])|>;
      st = empty_state with scopes := [FEMPTY |+ ("d",entry)]
  in FST ((do
      inner <- pop_place cx (MemoryPlace "d" [ValueSubscript (IntV 0)]);
      outer <- pop_place cx (MemoryPlace "d" []);
      a <- read_result cx outer;
      b <- lift_sum (evaluate_subscripts
        (ArrayTV (BaseTV (UintT 256)) (Dynamic 3)) a [ValueSubscript (IntV 0)]);
      c <- read_result cx inner;
      return (a,b,c)
    od) st) = INL (ArrayV (DynArrayV [IntV 1]),IntV 1,IntV 2)
Proof
  rpt (CHANGED_TAC (EVAL_TAC >>
    simp[lookup_scopes_def, FLOOKUP_UPDATE, FLOOKUP_EMPTY,
         subscript_type_def, return_def]))
QED

Theorem place_repeated_pop_sequence:
  !cx.
  let entry = <|assignable := T;
      type := ArrayTV (BaseTV (UintT 256)) (Dynamic 3);
      value := ArrayV (DynArrayV [IntV 1; IntV 2])|>;
      st = empty_state with scopes := [FEMPTY |+ ("d",entry)]
  in FST ((do
      last <- pop_place cx (MemoryPlace "d" []);
      first <- pop_place cx (MemoryPlace "d" []);
      a <- read_result cx first;
      b <- read_result cx last;
      return (a,b)
    od) st) = INL (IntV 1,IntV 2)
Proof
  EVAL_TAC >> simp[] >> EVAL_TAC >> simp[return_def]
QED

Theorem place_memory_write_reset:
  !cx.
  let entry = <|assignable := T;
      type := ArrayTV (BaseTV (UintT 256)) (Dynamic 3);
      value := ArrayV (DynArrayV [IntV 1])|>;
      st = empty_state with scopes := [FEMPTY |+ ("d",entry)]
  in case write_place cx (MemoryPlace "d" [ValueSubscript (IntV 0)]) (IntV 7) st of
       (INL (),st') =>
         read_place cx (MemoryPlace "d" [ValueSubscript (IntV 0)]) st' = (INL (IntV 7),st') /\
         write_place cx (MemoryPlace "d" [ValueSubscript (IntV 1)]) (IntV 2) st' =
           (INR (Error (RuntimeError "assign_subscripts array_index")),st')
     | _ => F
Proof
  rpt (CHANGED_TAC (EVAL_TAC >>
    simp[lookup_scopes_def, FLOOKUP_UPDATE, FLOOKUP_EMPTY, return_def]))
QED

Theorem place_storage_raw_write:
  !cx.
  FST ((do
      write_place cx (StoragePlace T 7w (BaseTV (UintT 256))) (IntV 10);
      read_place cx (StoragePlace T 7w (BaseTV (UintT 256)))
    od) empty_state) =
  if cx.txn.is_static then INR (Error (RuntimeError "write in static context"))
  else INL (IntV 10)
Proof
  gen_tac >> EVAL_TAC >> Cases_on `cx.txn.is_static` >> simp[]
QED

Theorem place_memory_extension_bounds:
  !cx.
  let entry = <|assignable := T;
      type := ArrayTV (BaseTV (UintT 256)) (Dynamic 3);
      value := ArrayV (DynArrayV [IntV 5])|>;
      st = empty_state with scopes := [FEMPTY |+ ("d",entry)]
  in extend_place cx (PlaceR (MemoryPlace "d" []))
       (ValueSubscript (IntV 0)) st =
       (INL (PlaceR (MemoryPlace "d" [ValueSubscript (IntV 0)])),st) /\
     ISL (FST (extend_place cx (PlaceR (MemoryPlace "d" []))
       (ValueSubscript (IntV 1)) st)) = F
Proof
  rpt (CHANGED_TAC (EVAL_TAC >>
    simp[lookup_scopes_def, FLOOKUP_UPDATE, FLOOKUP_EMPTY, return_def]))
QED

Theorem place_struct_fixed_path:
  !cx.
  let entry = <|assignable := T;
      type := StructTV [("a",ArrayTV (BaseTV (UintT 256)) (Fixed 2))];
      value := StructV [("a",ArrayV (DynArrayV [IntV 3; IntV 4]))]|>;
      st = empty_state with scopes := [FEMPTY |+ ("s",entry)]
  in FST ((do
      pv <- extend_place cx
        (PlaceR (MemoryPlace "s" [])) (AttrSubscript "a");
      pv' <- extend_place cx pv (ValueSubscript (IntV 1));
      read_result cx pv'
    od) st) = INL (IntV 4)
Proof
  rpt (CHANGED_TAC (EVAL_TAC >>
    simp[lookup_scopes_def, FLOOKUP_UPDATE, FLOOKUP_EMPTY,
         subscript_type_def, return_def]))
QED

(* Small checked memory programs exercise the place evaluator independently of
   contract deployment. The surrounding machine state is deliberately arbitrary. *)
Definition place_probe_state_def:
  place_probe_state st = st with scopes :=
    [FEMPTY |+ ("d", <|assignable := T;
       type := ArrayTV (BaseTV (UintT 256)) (Dynamic 3);
       value := ArrayV (DynArrayV [IntV 5])|>)
     |+ ("i", <|assignable := T; type := BaseTV (UintT 256);
                 value := IntV 0|>)
     |+ ("a", <|assignable := T;
       type := ArrayTV (BaseTV (UintT 256)) (Dynamic 6);
       value := ArrayV (DynArrayV (REPLICATE 6 (IntV 0)))|>)]
End

Theorem eval_expr_literal_probe:
  eval_expr cx (Literal (BaseT (UintT 256)) (IntL 7)) st =
    (INL (Value (IntV 7)), st)
Proof
  simp[evaluate_def, evaluate_literal_def, return_def, bind_def]
QED

Theorem assign_pop_bounds_probe:
  FST (eval_stmt cx
    (Assign (BaseTarget (SubscriptTarget (NameTarget "d")
       (Literal (BaseT (UintT 256)) (IntL 0))))
       (Pop (BaseT (UintT 256)) (NameTarget "d")))
    (place_probe_state st)) =
    INR (Error (RuntimeError "evaluate_subscripts array_index"))
Proof
  EVAL_TAC >> simp[]
QED

Theorem held_local_path_read_after_pop:
  st = empty_state with scopes :=
    [FEMPTY |+ ("d",<|assignable := T; type := ArrayTV (BaseTV (UintT 256)) (Dynamic 2);
                       value := ArrayV (DynArrayV [IntV 1])|>)] ==>
  read_place cx (MemoryPlace "d" [ValueSubscript (IntV 0)]) st = (INL (IntV 1),st) /\
  ?after.
    pop_place cx (MemoryPlace "d" []) st = (INL (Value (IntV 1)),after) /\
    read_place cx (MemoryPlace "d" [ValueSubscript (IntV 0)]) after =
      (INR (Error (RuntimeError "evaluate_subscripts array_index")),after) /\
    lookup_scopes_val "d" after.scopes = SOME (ArrayV (DynArrayV []))
Proof
  strip_tac >> gvs[] >> EVAL_TAC >> simp[integerTheory.INT_LE_REFL] >> EVAL_TAC
QED

Theorem augassign_pop_stale_probe:
  case eval_stmt cx
    (AugAssign (BaseT (UintT 256))
      (SubscriptTarget (NameTarget "d")
        (Literal (BaseT (UintT 256)) (IntL 0))) Add
      (Pop (BaseT (UintT 256)) (NameTarget "d")))
    (place_probe_state st) of
    (INR (Error (RuntimeError "assign_subscripts array_index")),st') =>
                    lookup_scopes_val "d" st'.scopes =
                      SOME (ArrayV (DynArrayV []))
  | _ => F
Proof
  EVAL_TAC >> simp[integerTheory.INT_LE_REFL] >> EVAL_TAC
QED

Theorem assign_delayed_pop_read_probe:
  case eval_stmt cx
    (Assign (BaseTarget (SubscriptTarget (NameTarget "a")
       (Pop (BaseT (UintT 256)) (NameTarget "d"))))
      (Subscript (BaseT (UintT 256))
        (Name (ArrayT (BaseT (UintT 256)) (Dynamic 3)) "d")
        (Literal (BaseT (UintT 256)) (IntL 0))))
    (place_probe_state st) of
    (INL (),st') => lookup_scopes_val "a" st'.scopes =
      SOME (ArrayV (DynArrayV [IntV 0; IntV 0; IntV 0; IntV 0; IntV 0; IntV 5]))
  | _ => F
Proof
  EVAL_TAC
QED

Theorem nested_tuple_order_probe:
  case assign_tuple_targets cx
    (TupleTarget [TupleTarget [BaseTarget (NameTarget "i")];
      BaseTarget (SubscriptTarget (NameTarget "a")
        (Name (BaseT (UintT 256)) "i"))])
    (ArrayV (TupleV [ArrayV (TupleV [IntV 5]); IntV 9]))
    (place_probe_state st) of
    (INL (),st') => lookup_scopes_val "a" st'.scopes =
      SOME (ArrayV (DynArrayV [IntV 0; IntV 0; IntV 0; IntV 0; IntV 0; IntV 9]))
  | _ => F
Proof
  EVAL_TAC
QED

Theorem eager_nested_bounds_probe:
  SND (eval_expr cx
    (Subscript (BaseT (UintT 256))
      (Subscript (BaseT (UintT 256))
        (Name (ArrayT (BaseT (UintT 256)) (Dynamic 3)) "d")
        (Literal (BaseT (UintT 256)) (IntL 9)))
      (Pop (BaseT (UintT 256)) (NameTarget "d")))
    (place_probe_state st)) = place_probe_state st
Proof
  EVAL_TAC
QED

Definition immutable_subscript_context_def:
  immutable_subscript_context = empty_evaluation_context with
    <|sources := [(0w, [(NONE, [])])]; in_deploy := T|>
End

Definition immutable_subscript_state_def:
  immutable_subscript_state outer = empty_state with immutables :=
    [(0w, [(NONE, FEMPTY |+ ("a",
      (ArrayTV (ArrayTV (BaseTV (UintT 256)) (Dynamic 2)) outer,
       ArrayV (case outer of
         Fixed _ => SArrayV [(0, ArrayV (DynArrayV [IntV 0]))]
       | Dynamic _ => DynArrayV [ArrayV (DynArrayV [IntV 0])]))))])]
End

(* These differ only in the outer bound. Dynamic-array element reads capture
   the inner value; a fixed-array projection still reads its live length. *)
Theorem immutable_dynamic_element_captured_before_index_pop:
  FST (eval_expr immutable_subscript_context
    (Subscript (BaseT (UintT 256))
      (Subscript (ArrayT (BaseT (UintT 256)) (Dynamic 2))
        (TopLevelName (ArrayT (ArrayT (BaseT (UintT 256)) (Dynamic 2))
          (Dynamic 1)) (NONE,"a"))
        (Literal (BaseT (UintT 256)) (IntL 0)))
      (Pop (BaseT (UintT 256))
        (SubscriptTarget (TopLevelNameTarget (NONE,"a"))
          (Literal (BaseT (UintT 256)) (IntL 0)))))
    (immutable_subscript_state (Dynamic 1))) = INL (Value (IntV 0))
Proof
  EVAL_TAC >> simp[]
QED

Theorem immutable_fixed_element_live_after_index_pop:
  FST (eval_expr immutable_subscript_context
    (Subscript (BaseT (UintT 256))
      (Subscript (ArrayT (BaseT (UintT 256)) (Dynamic 2))
        (TopLevelName (ArrayT (ArrayT (BaseT (UintT 256)) (Dynamic 2))
          (Fixed 1)) (NONE,"a"))
        (Literal (BaseT (UintT 256)) (IntL 0)))
      (Pop (BaseT (UintT 256))
        (SubscriptTarget (TopLevelNameTarget (NONE,"a"))
          (Literal (BaseT (UintT 256)) (IntL 0)))))
    (immutable_subscript_state (Fixed 1))) =
      INR (Error (RuntimeError "evaluate_subscripts array_index"))
Proof
  EVAL_TAC >> simp[]
QED

(* The last index removes the selected row from the live immutable tree. *)
Theorem immutable_ancestor_pop_captured_rvalue:
  FST (eval_expr immutable_subscript_context
    (Subscript (BaseT (UintT 256))
      (Subscript (ArrayT (BaseT (UintT 256)) (Dynamic 2))
        (Subscript (ArrayT (ArrayT (BaseT (UintT 256)) (Dynamic 2))
            (Dynamic 2))
          (TopLevelName
            (ArrayT (ArrayT (ArrayT (BaseT (UintT 256)) (Dynamic 2))
              (Dynamic 2)) (Dynamic 1)) (NONE,"a"))
          (Literal (BaseT (UintT 256)) (IntL 0)))
        (Literal (BaseT (UintT 256)) (IntL 1)))
      (Subscript (BaseT (UintT 256))
        (Pop (ArrayT (BaseT (UintT 256)) (Dynamic 2))
          (SubscriptTarget (TopLevelNameTarget (NONE,"a"))
            (Literal (BaseT (UintT 256)) (IntL 0))))
        (Literal (BaseT (UintT 256)) (IntL 0))))
    (empty_state with immutables := [(0w, [(NONE, FEMPTY |+ ("a",
      (ArrayTV (ArrayTV (ArrayTV (BaseTV (UintT 256)) (Dynamic 2))
        (Dynamic 2)) (Dynamic 1),
       ArrayV (DynArrayV [ArrayV (DynArrayV
         [ArrayV (DynArrayV [IntV 1; IntV 2]);
          ArrayV (DynArrayV [IntV 0; IntV 5])])]))))])])) =
    INL (Value (IntV 0))
Proof
  EVAL_TAC >> simp[]
QED

Theorem immutable_target_live_after_index_pop:
  FST (eval_base_place immutable_subscript_context
    (SubscriptTarget
      (SubscriptTarget (TopLevelNameTarget (NONE,"a"))
        (Literal (BaseT (UintT 256)) (IntL 0)))
      (Pop (BaseT (UintT 256))
        (SubscriptTarget (TopLevelNameTarget (NONE,"a"))
          (Literal (BaseT (UintT 256)) (IntL 0)))))
    (immutable_subscript_state (Dynamic 1))) =
      INR (Error (RuntimeError "evaluate_subscripts array_index"))
Proof
  EVAL_TAC >> simp[]
QED

Theorem root_array_live_after_index_pop:
  FST (eval_expr cx
    (Subscript (BaseT (UintT 256))
      (Name (ArrayT (BaseT (UintT 256)) (Dynamic 1)) "d")
      (Pop (BaseT (UintT 256)) (NameTarget "d")))
    (empty_state with scopes := [FEMPTY |+ ("d",
      <|assignable := T; type := ArrayTV (BaseTV (UintT 256)) (Dynamic 1);
        value := ArrayV (DynArrayV [IntV 0])|>)])) =
      INR (Error (RuntimeError "evaluate_subscripts array_index"))
Proof
  EVAL_TAC >> simp[]
QED

Theorem eval_target_place_nested_mapping_probe:
  lookup_global cx NONE "m" st =
    (INL (HashMapRef F slot (BaseT (UintT 256))
      (HashMapT (BaseT (UintT 256)) (Type (BaseT (UintT 256))))), st) ==>
  eval_target_place cx
    (SubscriptTarget
      (SubscriptTarget (TopLevelNameTarget (NONE,"m"))
        (Literal (BaseT (UintT 256)) (IntL 1)))
      (Literal (BaseT (UintT 256)) (IntL 2))) st =
    (INL (StoragePlace F
      (hashmap_slot (hashmap_slot slot (encode_hashmap_key (BaseT (UintT 256)) (IntV 1)))
        (encode_hashmap_key (BaseT (UintT 256)) (IntV 2))) (BaseTV (UintT 256))),
     st with storage_trace := st.storage_trace ++
       [StorageRoot F (w2n (hashmap_slot (hashmap_slot slot (encode_hashmap_key (BaseT (UintT 256)) (IntV 1)))
        (encode_hashmap_key (BaseT (UintT 256)) (IntV 2)))) (BaseTV (UintT 256))])
Proof
  strip_tac >> simp[eval_target_place_eq, eval_base_place_eqs, evaluate_def, bind_def, return_def, evaluate_literal_def,
    read_result_def, extend_place_nested_mapping,
    extend_place_def, record_storage_event_def, ignore_bind_def, lift_option_type_def, evaluate_type_def, get_place_def]
QED

Theorem encode_hashmap_key_bytes4_left_aligned:
  encode_hashmap_key (BaseT (BytesT (Fixed 4))) (BytesV [0x01w; 0xffw; 0xc9w; 0xa7w]) =
    0x01ffc9a7w << 224
Proof
  EVAL_TAC
QED

(* sha256 in an index is a risky call: self.d[0][i] copies its base when i
   hashes a storage variable.  It also does when i hashes a constant, which
   Python folds away (keeping the base live); this check has no folder
   yet (vyper-hol#1303).  Mirrors Python: expr.py _contains_risky_call. *)
Definition sha_overlap_modules_def:
  sha_overlap_modules =
    [(NONE,
      [VariableDecl Private
         (Constant (Literal (BaseT (BytesT (Dynamic 1))) (BytesL [120w])) NONE)
         "FOO" (BaseT (BytesT (Dynamic 1))) NONE;
       VariableDecl Private Storage "b" (BaseT (BytesT (Dynamic 1))) NONE;
       VariableDecl Private Storage "d"
         (ArrayT (ArrayT (BaseT (UintT 256)) (Dynamic 2)) (Dynamic 2)) NONE])]
End

Definition sha_overlap_base_def:
  sha_overlap_base =
    Subscript (ArrayT (BaseT (UintT 256)) (Dynamic 2))
      (TopLevelName
         (ArrayT (ArrayT (BaseT (UintT 256)) (Dynamic 2)) (Dynamic 2))
         (NONE,"d"))
      (Literal (BaseT (UintT 256)) (IntL 0))
End

(* convert(sha256(arg), uint256) % 2 *)
Definition sha_overlap_index_def:
  sha_overlap_index arg =
    Builtin (BaseT (UintT 256)) (Bop Mod)
      [TypeBuiltin (BaseT (UintT 256)) Convert (BaseT (UintT 256))
         [Builtin (BaseT (BytesT (Fixed 32))) Sha256 [arg]];
       Literal (BaseT (UintT 256)) (IntL 2)]
End

Theorem sha256_of_storage_copies_base:
  subscript_overlap sha_overlap_modules sha_overlap_base
    (sha_overlap_index (TopLevelName (BaseT (BytesT (Dynamic 1))) (NONE,"b")))
Proof
  EVAL_TAC
QED

Theorem sha256_of_constant_copies_base:
  subscript_overlap sha_overlap_modules sha_overlap_base
    (sha_overlap_index (TopLevelName (BaseT (BytesT (Dynamic 1))) (NONE,"FOO")))
Proof
  EVAL_TAC
QED
