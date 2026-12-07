Theory vyperValue
Ancestors
  alist arithmetic finite_map list pair rich_list
  cv cv_std vfmConstants vfmState vyperAST vyperMisc vyperNsidFmap
Libs
  cv_transLib wordsLib

(* `evaluate_type` is used to convert a Vyper `type` to a `type_value` with
* structure and flag declaration information inlined *)

Datatype:
  type_value
  = BaseTV base_type
  | TupleTV (type_value list)
  | ArrayTV type_value bound
  | StructTV ((identifier # type_value) list)
  | FlagTV num
  | NoneTV
End

Theorem type_value_CASE_rator =
  DatatypeSimps.mk_case_rator_thm_tyinfo
    (Option.valOf (TypeBase.read {Thy="vyperValue",Tyop="type_value"}));

Datatype:
  type_args
  = StructArgs (argument list)
  | FlagArgs num
  | InterfaceArgs (interface_func list)
End

Definition type_slot_size_def:
  type_slot_size (BaseTV (BytesT (Dynamic n))) = 1 + word_size n /\
  type_slot_size (BaseTV (StringT n)) = 1 + word_size n /\
  (* INF bytestrings are never stored: one slot, as the storage model of
     2 Dec fixes; encode_value refuses them. *)
  type_slot_size (BaseTV BytesInfT) = 1 /\
  type_slot_size (BaseTV StringInfT) = 1 /\
  type_slot_size (BaseTV _) = 1 /\
  type_slot_size (FlagTV _) = 1 /\
  type_slot_size NoneTV = 0 /\
  type_slot_size (TupleTV tvs) = type_slot_size_list tvs /\
  type_slot_size (ArrayTV tv (Fixed n)) = n * type_slot_size tv /\
  type_slot_size (ArrayTV tv (Dynamic n)) = 1 + n * type_slot_size tv /\
  type_slot_size (StructTV fields) = type_slot_size_fields fields /\
  type_slot_size_list [] = 0 /\
  type_slot_size_list (tv::tvs) = type_slot_size tv + type_slot_size_list tvs /\
  type_slot_size_fields [] = 0 /\
  type_slot_size_fields ((_, tv)::fields) = type_slot_size tv + type_slot_size_fields fields
End
val () = cv_auto_trans type_slot_size_def;

Definition evaluate_type_def:
  evaluate_type tenv (BaseT bt) =
    (case bt of
     | IntT m =>
       if 1 < m ∧ m ≤ 256 ∧ m MOD 8 = 0 then SOME (BaseTV bt) else NONE
     | UintT m =>
       if 0 < m ∧ m ≤ 256 ∧ m MOD 8 = 0 then SOME (BaseTV bt) else NONE
     | BytesT (Fixed n) => if n ≤ 32 then SOME (BaseTV bt) else NONE
     | BytesT (Dynamic n) =>
       let tv = BaseTV bt in
       if n < dimword(:256) ∧ type_slot_size tv ≤ dimword(:256)
       then SOME tv else NONE
     | StringT n =>
       let tv = BaseTV bt in
       if n < dimword(:256) ∧ type_slot_size tv ≤ dimword(:256)
       then SOME tv else NONE
     | BytesInfT => SOME (BaseTV bt)
     | StringInfT => SOME (BaseTV bt)
     | _ => SOME (BaseTV bt)) ∧
  evaluate_type tenv (TupleT ts) =
    (case evaluate_types tenv ts [] of
     | NONE => NONE
     | SOME tvs =>
       let tv = TupleTV tvs in
       if type_slot_size tv ≤ dimword(:256) then SOME tv else NONE) ∧
  evaluate_type tenv (ArrayT t bd) =
    (case evaluate_type tenv t of
     | SOME tv =>
       let atv = ArrayTV tv bd in
       if bd ≠ Fixed 0 ∧ 0 < type_slot_size tv ∧
          type_slot_size atv < dimword(:256)
       then SOME atv else NONE
     | _ => NONE) ∧
  evaluate_type tenv (StructT nsid) =
   (case FLOOKUP tenv nsid of
   | SOME $ StructArgs args =>
     (let names = MAP FST args in
      case evaluate_types (tenv \\ nsid) (MAP SND args) []
      of SOME tvs =>
        let tv = StructTV (ZIP (names, tvs)) in
        if type_slot_size tv ≤ dimword(:256) then SOME tv else NONE
       | _ => NONE)
   | _ => NONE) ∧
  evaluate_type tenv (FlagT nsid) =
   (case FLOOKUP tenv nsid of
   | SOME $ FlagArgs m =>
       (if m ≤ 256 then SOME $ FlagTV m
        else NONE)
   | _ => NONE) ∧
  evaluate_type tenv (NoneT) = SOME NoneTV ∧
  evaluate_types tenv [] acc = SOME $ REVERSE acc ∧
  evaluate_types tenv (t::ts) acc =
  (case evaluate_type tenv t of
   | SOME tv => evaluate_types tenv ts (tv::acc)
   | _ => NONE)
Termination
  WF_REL_TAC ‘inv_image ($< LEX $<) (λx.
    case x
      of INL (env, t) => (CARD (FDOM env), type_size t)
       | INR (env, ts, _) => (CARD (FDOM env), list_size type_size ts))’
  \\ rw[FLOOKUP_DEF] >> gvs[]
  \\ disj1_tac
  \\ CCONTR_TAC
  \\ fs[]
End

(* the long termination argument below can be ignored: it is an artefact of the
* cv_compute machinery's need for a termination proof over _all_ cv values, and
* the fact that evaluate_type's termination argument is a little complex
* (uses the fact that we disallow cycles of struct dependency) *)

val () = cv_auto_trans_rec evaluate_type_def (
  WF_REL_TAC ‘inv_image ($< LEX $<) (λx.
    case x
      of INL (env, t) => (cv_nsid_count env, cv_size t)
       | INR (env, ts, _) => (cv_nsid_count env, cv_size ts))’
  \\ rw[]
  \\ TRY(Cases_on`cv_v` \\ gs[] \\ NO_TAC)
  \\ TRY(Cases_on`cv_v` \\ gs[]
         \\ qmatch_asmsub_rename_tac`cv_ispair cv_v`
         \\ Cases_on`cv_v` \\ gs[] \\ NO_TAC)
  \\ TRY(Cases_on`cv_v` \\ gs[]
         \\ qmatch_goalsub_rename_tac`cv_fst cv_v`
         \\ Cases_on`cv_v` \\ gs[] \\ NO_TAC)
  \\ disj1_tac
  \\ irule cv_nsid_delete_count
  \\ gvs[cv_nsid_ispair_bool]
);

(* Helper: evaluate_types in terms of OPT_MMAP *)
Theorem evaluate_types_OPT_MMAP:
  ∀ts acc. evaluate_types env ts acc =
    OPTION_MAP ((++) (REVERSE acc)) (OPT_MMAP (evaluate_type env) ts)
Proof
  Induct \\ rw[evaluate_type_def]
  \\ CASE_TAC \\ gvs[]
  \\ Cases_on `OPT_MMAP (evaluate_type env) ts` \\ gvs[]
QED

(* Vyper (runtime) values *)

Datatype:
  value
  = NoneV
  | BoolV bool
  | ArrayV array_value
  | IntV int
  | FlagV num
  | DecimalV int
  | StringV string
  | BytesV (word8 list)
  | StructV ((identifier, value) alist) ;
  array_value
  = DynArrayV (value list)
  | SArrayV ((num, value) alist)
  | TupleV (value list)
End

Theorem value_CASE_rator =
  DatatypeSimps.mk_case_rator_thm_tyinfo
    (Option.valOf (TypeBase.read {Thy="vyperValue",Tyop="value"}));

Theorem array_value_CASE_rator =
  DatatypeSimps.mk_case_rator_thm_tyinfo
    (Option.valOf (TypeBase.read {Thy="vyperValue",Tyop="array_value"}));

val from_to_value_thm = cv_typeLib.from_to_thm_for “:value”;
val from_value = from_to_value_thm |> concl |> rator |> rand
val to_value = from_to_value_thm |> concl |> rand

Overload AddressV = “λw: address. BytesV (word_to_bytes w T)”

(* default value at each type *)

Definition default_value_def:
  default_value (BaseTV (UintT n)) = IntV 0 ∧
  default_value (BaseTV (IntT n)) = IntV 0 ∧
  default_value (BaseTV DecimalT) = DecimalV 0 ∧
  default_value (TupleTV ts) = default_value_tuple [] ts ∧
  default_value (ArrayTV t (Dynamic n)) = ArrayV (DynArrayV []) ∧
  default_value (ArrayTV t (Fixed n)) = ArrayV (SArrayV []) ∧
  default_value (StructTV args) = default_value_struct [] args ∧
  default_value (FlagTV m) = FlagV 0 ∧
  default_value NoneTV = NoneV ∧
  default_value (BaseTV BoolT) = BoolV F ∧
  default_value (BaseTV AddressT) = AddressV 0w ∧
  default_value (BaseTV (StringT n)) = StringV "" ∧
  default_value (BaseTV (BytesT (Fixed n))) = BytesV (REPLICATE n 0w) ∧
  default_value (BaseTV (BytesT (Dynamic n))) = BytesV [] ∧
  default_value (BaseTV StringInfT) = StringV "" ∧
  default_value (BaseTV BytesInfT) = BytesV [] ∧
  default_value_tuple acc [] = ArrayV $ TupleV $ REVERSE acc ∧
  default_value_tuple acc (t::ts) =
    default_value_tuple (default_value t :: acc) ts ∧
  default_value_struct acc [] = StructV (REVERSE acc) ∧
  default_value_struct acc ((id,t)::ps) =
    default_value_struct ((id,default_value t)::acc) ps
Termination
  WF_REL_TAC `measure (λx.
    case x
      of INL t => (type_value_size t)
       | INR (INL (_, ts)) => (list_size type_value_size ts)
       | INR (INR (_, ps)) => (list_size type_value_size (MAP SND ps)))`
  \\ rw[list_size_pair_size_map]
End

val () = cv_auto_trans default_value_def;

(* Helper: default_value_tuple computes MAP default_value *)
Theorem default_value_tuple_MAP:
  ∀ts acc. default_value_tuple acc ts = ArrayV (TupleV (REVERSE acc ++ MAP default_value ts))
Proof
  Induct \\ rw[default_value_def] \\ gvs[]
QED

(* Helper: default_value_struct computes MAP with default_value on SND *)
Theorem default_value_struct_MAP:
  ∀ps acc. default_value_struct acc ps =
           StructV (REVERSE acc ++ MAP (λ(id,t). (id, default_value t)) ps)
Proof
  Induct \\ rw[default_value_def]
  \\ PairCases_on `h` \\ rw[default_value_def]
QED

(* creating arrays *)

Definition enumerate_static_array_def:
  enumerate_static_array _ _ [] = [] ∧
  enumerate_static_array d n (v::vs) =
    let r = enumerate_static_array d (SUC n) vs in
    if v = d then r else (n,v)::r
End

val () = cv_trans enumerate_static_array_def;

Theorem MEM_enumerate_static_array_iff:
  ∀vs n.
  MEM (i,v) (enumerate_static_array d n vs) ⇔
  n ≤ i ∧ i-n < LENGTH vs ∧ EL (i-n) vs = v ∧ v ≠ d
Proof
  Induct
  \\ simp[enumerate_static_array_def]
  \\ rpt gen_tac
  \\ IF_CASES_TAC \\ gvs[]
  \\ Cases_on `i < n` \\ gvs[]
  \\ Cases_on `i = n` \\ gvs[]
  \\ TRY(rw[EQ_IMP_THM] \\ NO_TAC)
  \\ simp[EL_CONS, PRE_SUB1, ADD1]
  \\ Cases_on `0 < LENGTH vs` \\ gvs[]
QED

Theorem ALL_DISTINCT_MAP_FST_enumerate_static_array[simp]:
  ∀vs n. ALL_DISTINCT (MAP FST (enumerate_static_array d n vs))
Proof
  Induct \\ rw[enumerate_static_array_def, MEM_MAP, EXISTS_PROD]
  \\ rw[MEM_enumerate_static_array_iff]
QED

Theorem enumerate_static_array_ALOOKUP:
  ∀d k vs i. i < LENGTH vs ⇒
    ALOOKUP (enumerate_static_array d k vs) (k + i) =
      if EL i vs = d then NONE else SOME (EL i vs)
Proof
  rw[]
  >- rw[ALOOKUP_FAILS, MEM_enumerate_static_array_iff]
  \\ irule ALOOKUP_ALL_DISTINCT_MEM
  \\ rw[MEM_enumerate_static_array_iff]
QED

Theorem enumerate_ALOOKUP_TAKE:
  ∀d n i vs'. i < n ∧ n ≤ LENGTH vs' ⇒
    ALOOKUP (enumerate_static_array d 0 vs') i =
    ALOOKUP (enumerate_static_array d 0 (TAKE n vs')) i
Proof
  rw[]
  \\ `i < LENGTH vs'` by gvs[]
  \\ `i < LENGTH (TAKE n vs')` by gvs[LENGTH_TAKE]
  \\ `ALOOKUP (enumerate_static_array d 0 vs') (0 + i) =
      if EL i vs' = d then NONE else SOME (EL i vs')`
      by (irule enumerate_static_array_ALOOKUP \\ gvs[])
  \\ `ALOOKUP (enumerate_static_array d 0 (TAKE n vs')) (0 + i) =
      if EL i (TAKE n vs') = d then NONE else SOME (EL i (TAKE n vs'))`
      by (irule enumerate_static_array_ALOOKUP \\ gvs[])
  \\ gvs[EL_TAKE]
QED

Definition make_array_value_def:
  make_array_value tv (Fixed n) vs =
    SArrayV (enumerate_static_array (default_value tv) 0 vs) ∧
  make_array_value tv (Dynamic n) vs =
    DynArrayV vs
End

val () = cv_trans make_array_value_def;

(* bounds checking *)

Definition compatible_bound_def:
  compatible_bound (Fixed n) m = (n = m) ∧
  compatible_bound (Dynamic n) m = (m ≤ n)
End

val () = cv_auto_trans compatible_bound_def;

Definition within_int_bound_def:
  within_int_bound (Unsigned b) i = (
    0i ≤ i ∧ Num i < 2 ** b) ∧
  within_int_bound (Signed b) i = (
    if 0 < b then
    let b = b - 1 in
    let m = 2 ** b in
    if i < 0 then Num (-i) ≤ m
    else Num i < m
    else i = 0
  )
End

(* A Vyper decimal is stored as its value times decimal_scale (ten decimal
   places), within decimal_bound. *)
Definition decimal_scale_def[simp]:
  decimal_scale = 10000000000i
End

val () = cv_trans decimal_scale_def;

Definition decimal_bits_def[simp]:
  decimal_bits = 168n
End

val () = cv_trans decimal_bits_def;

Definition decimal_bound_def[simp]:
  decimal_bound = Signed decimal_bits
End

val () = cv_trans decimal_bound_def;

(* value destructors *)

Definition dest_NumV_def:
  dest_NumV (IntV i) =
    (if i < 0 then NONE else SOME (Num i)) ∧
  dest_NumV _ = NONE
End

val () = cv_auto_trans dest_NumV_def;

Definition dest_AddressV_def:
  dest_AddressV (BytesV bs) : address option =
    (if LENGTH bs = 20 then
      SOME (word_of_bytes_be bs)
     else NONE) ∧
  dest_AddressV _ = NONE
End

val () = cv_auto_trans dest_AddressV_def;

Definition dest_StringV_def:
  dest_StringV (StringV s) = SOME s ∧
  dest_StringV _ = NONE
End

val () = cv_auto_trans dest_StringV_def;

Definition dest_BytesV_def:
  dest_BytesV (BytesV bs) = SOME bs ∧
  dest_BytesV _ = NONE
End

val () = cv_auto_trans dest_BytesV_def;

Definition dest_ArrayV_def:
  dest_ArrayV (ArrayV av) = SOME av ∧
  dest_ArrayV _ = NONE
End

val () = cv_auto_trans dest_ArrayV_def;

(* ===== @raw_return return values ===== *)

(* The two constructors with a raw byte representation: BytesV holds its bytes,
   StringV holds HOL4 chars. *)
Definition is_bytestring_tv_def[simp]:
  is_bytestring_tv (BaseTV (StringT _)) = T ∧
  is_bytestring_tv (BaseTV (BytesT _)) = T ∧
  is_bytestring_tv (BaseTV StringInfT) = T ∧
  is_bytestring_tv (BaseTV BytesInfT) = T ∧
  is_bytestring_tv _ = F
End

(* The bytes of a string, one per character. *)
Definition string_to_bytes_def[simp]:
  string_to_bytes (s : string) = MAP ((n2w : num -> word8) o ORD) s
End

val () = cv_auto_trans string_to_bytes_def;

(* Returndata of a call to a @raw_return function: the value's own bytes, with no
   length word and no padding, since ABI encoding is bypassed.  NONE when the
   value has no bytestring representation, which a safe_cast to a bytestring
   return type rules out; see safe_cast_bytestring_raw_return_bytes. *)
Definition raw_return_bytes_def[simp]:
  raw_return_bytes (BytesV bs) = SOME bs ∧
  raw_return_bytes (StringV s) = SOME (string_to_bytes s) ∧
  raw_return_bytes _ = NONE
End

val () = cv_auto_trans raw_return_bytes_def;

(* raw_return_bytes succeeds exactly on the bytestring values. *)
Theorem raw_return_bytes_SOME_iff:
  ∀v bs. raw_return_bytes v = SOME bs ⇔
    (∃bs'. v = BytesV bs' ∧ bs' = bs) ∨
    (∃s. v = StringV s ∧ MAP ((n2w:num->word8) o ORD) s = bs)
Proof
  Cases_on `v` >> simp[raw_return_bytes_def] >> metis_tac[]
QED

(* Bytestring values are exactly those that have raw bytes. *)
Theorem is_bytestring_v_raw_return_bytes:
  ∀v. (∃bs. raw_return_bytes v = SOME bs) ⇔
    (∃bs. v = BytesV bs) ∨ (∃s. v = StringV s)
Proof
  Cases_on `v` >> simp[raw_return_bytes_def] >> metis_tac[]
QED
