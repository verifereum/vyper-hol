Theory loadElimKeyRead
Ancestors
  loadElimDefs memLocDefs venomState venomEffects words list finite_map arithmetic

(* Address resolution is partial: a fixed location must describe exactly one
   word of the selected address space, at a representable address. *)
Definition le_key_address_def:
  (le_key_address space (LK_Op op) s =
     OPTION_MAP w2n (eval_operand op s)) /\
  (le_key_address space (LK_Loc ml) s =
     case memloc_runtime_region ml s of
       NONE => NONE
     | SOME (a,n) =>
         if n = addr_space_word_scale space /\ a < dimword (:256)
         then SOME a else NONE)
End

(* No arbitrary read value is assigned to an unsupported address space. *)
Definition le_read_address_def:
  le_read_address space a (s:venom_state) =
    case space of
      AddrSp_Memory => SOME (mload a s)
    | AddrSp_Storage => SOME (sload (n2w a) s)
    | AddrSp_Transient => SOME (tload (n2w a) s)
    | AddrSp_Calldata => SOME (word_of_bytes T (0w:bytes32)
        (TAKE 32 (DROP a s.vs_call_ctx.cc_calldata ++ REPLICATE 32 0w)))
    | AddrSp_Data => SOME (word_of_bytes T (0w:bytes32)
        (TAKE 32 (DROP a s.vs_data_section ++ REPLICATE 32 0w)))
    | _ => NONE
End

Definition le_key_read_def:
  le_key_read space k s =
    case le_key_address space k s of
      NONE => NONE
    | SOME a => le_read_address space a s
End

Theorem le_key_address_operand[simp]:
  le_key_address space (LK_Op op) s =
    OPTION_MAP w2n (eval_operand op s)
Proof
  simp[le_key_address_def]
QED

Theorem le_key_address_location:
  memloc_runtime_region ml s = SOME (a,n) ==>
  le_key_address space (LK_Loc ml) s =
    if n = addr_space_word_scale space /\ a < dimword (:256)
    then SOME a else NONE
Proof
  simp[le_key_address_def]
QED

Theorem le_key_address_location_undefined:
  memloc_runtime_region ml s = NONE ==>
  le_key_address space (LK_Loc ml) s = NONE
Proof
  simp[le_key_address_def]
QED

Theorem le_key_read_undefined:
  le_key_address space k s = NONE ==> le_key_read space k s = NONE
Proof
  simp[le_key_read_def]
QED

Theorem le_key_read_operand:
  eval_operand op s = SOME a ==>
  le_key_read space (LK_Op op) s = le_read_address space (w2n a) s
Proof
  simp[le_key_read_def, le_key_address_def]
QED

Theorem le_key_read_location:
  memloc_runtime_region ml s = SOME (a,addr_space_word_scale space) /\
  a < dimword (:256) ==>
  le_key_read space (LK_Loc ml) s = le_read_address space a s
Proof
  simp[le_key_read_def, le_key_address_def]
QED

Theorem le_key_read_location_invalid:
  memloc_runtime_region ml s = SOME (a,n) /\
  (n <> addr_space_word_scale space \/ dimword (:256) <= a) ==>
  le_key_read space (LK_Loc ml) s = NONE
Proof rpt strip_tac >> simp[le_key_read_def, le_key_address_def]
QED

Theorem le_read_address_spaces[simp]:
  le_read_address AddrSp_Memory a s = SOME (mload a s) /\
  le_read_address AddrSp_Storage a s = SOME (sload (n2w a) s) /\
  le_read_address AddrSp_Transient a s = SOME (tload (n2w a) s) /\
  le_read_address AddrSp_Calldata a s = SOME (word_of_bytes T (0w:bytes32)
    (TAKE 32 (DROP a s.vs_call_ctx.cc_calldata ++ REPLICATE 32 0w))) /\
  le_read_address AddrSp_Data a s = SOME (word_of_bytes T (0w:bytes32)
    (TAKE 32 (DROP a s.vs_data_section ++ REPLICATE 32 0w)))
Proof
  simp[le_read_address_def]
QED

(* Transport deliberately requires both address and contents preservation.
   Neither follows merely from the absence of a memory write. *)
Theorem le_key_read_transport:
  le_key_address space k t = le_key_address space k s /\
  (!a. le_key_address space k s = SOME a ==>
       le_read_address space a t = le_read_address space a s) ==>
  le_key_read space k t = le_key_read space k s
Proof
  strip_tac >> simp[le_key_read_def] >>
  Cases_on `le_key_address space k s` >> simp[]
QED

Theorem le_key_address_operand_transport:
  eval_operand op t = eval_operand op s ==>
  le_key_address space (LK_Op op) t = le_key_address space (LK_Op op) s
Proof
  simp[]
QED

Theorem le_key_address_location_transport:
  memloc_runtime_region ml t = memloc_runtime_region ml s ==>
  le_key_address space (LK_Loc ml) t = le_key_address space (LK_Loc ml) s
Proof
  simp[le_key_address_def]
QED

Definition le_key_address_at_def:
  (le_key_address_at site space (LK_Op op) s =
     OPTION_MAP w2n (eval_operand op s)) /\
  (le_key_address_at site space (LK_Loc ml) s =
     case (ml.ml_offset, ml.ml_size, ml.ml_alloca) of
       (SOME off, SOME sz, NONE) =>
         if sz = addr_space_word_scale space /\ off < dimword (:256)
         then SOME off else NONE
     | (SOME off, SOME sz, SOME (Allocation aid)) =>
         OPTION_BIND (site aid) (\p.
           let a = FST p + off in
           if sz = addr_space_word_scale space /\ a < dimword (:256)
           then SOME a else NONE)
     | _ => NONE)
End

Definition le_key_read_at_def:
  le_key_read_at site space key s =
    OPTION_BIND (le_key_address_at site space key s) (\a. le_read_address space a s)
End

Theorem le_key_read_at_allocas[simp]:
  le_key_read_at (FLOOKUP s.vs_allocas) space key s = le_key_read space key s
Proof
  `le_key_address_at (FLOOKUP s.vs_allocas) space key s = le_key_address space key s` by
    (Cases_on `key` >>
     simp[le_key_address_at_def, le_key_address_def, memloc_runtime_region_def] >>
     rpt (BasicProvers.TOP_CASE_TAC >> fs[]) >>
     gvs[AllCaseEqs(), arithmeticTheory.ADD_COMM]) >>
  simp[le_key_read_at_def, le_key_read_def] >>
  Cases_on `le_key_address space key s` >> simp[]
QED

Definition le_rooted_key_def:
  (le_rooted_key space (LK_Op op) = T) /\
  (le_rooted_key space (LK_Loc ml) <=>
    ml.ml_size = SOME (addr_space_word_scale space) /\
    ?off. ml.ml_offset = SOME off /\ off < dimword (:256))
End

Theorem le_key_address_at_same_location:
  (!aid. ml.ml_alloca = SOME (Allocation aid) ==> sites' aid = sites aid) ==>
  le_key_address_at sites' space (LK_Loc ml) t =
  le_key_address_at sites space (LK_Loc ml) s
Proof
  simp[le_key_address_at_def] >> strip_tac >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[])
QED

Theorem le_key_address_at_bound_location:
  ml.ml_offset = SOME d /\ ml.ml_size = SOME (addr_space_word_scale space) /\
  ml.ml_alloca = SOME (Allocation aid) /\ sites aid = SOME (b,z) /\
  w2n (w:256 word) = b + d ==>
  le_key_address_at sites space (LK_Loc ml) s = SOME (w2n w)
Proof
  strip_tac >> `b + d < dimword (:256)` by metis_tac[w2n_lt] >>
  simp[le_key_address_at_def]
QED
