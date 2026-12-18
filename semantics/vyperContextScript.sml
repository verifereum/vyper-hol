Theory vyperContext
Ancestors
  arithmetic alist combin option list finite_map pair rich_list
  cv cv_std expMod vfmState vfmCompute[ignore_grammar] sha2
  vyperAST vyperABI vyperMisc vyperNsidFmap vyperValue vyperValueOperation vyperStorage
Libs
  cv_transLib wordsLib intLib

(* Keep Vyper's shared value helpers and vfmCompute's word arithmetic when
   the independently translated source and EVM theories meet. *)
val () = List.app cv_rep_delete
  ["vyperValueOperation.cv_word_rem_thm",
   "vyperValueOperation.cv_word_exp_thm",
   "vyperValueOperation.cv_word_quot_thm",
   "vyperStorage.MAP_CHR_o_w2n_ho",
   "vyperStorage.MAP_n2w_o_ORD_ho",
   "vyperStorage.cv_i2w_thm",
   "vyperABI.MAP_CHR_o_w2n_ho",
   "vyperABI.MAP_n2w_o_ORD_ho",
   "vyperABI.cv_within_int_bound_thm",
   "contractABI.cv_i2w_thm",
   "vfmCompute.cv_dimword_thm",
   "vfmCompute.cv_rep_bool_bool_itself_datatype",
   "vfmCompute.cv_word_size_thm",
   "vfmRoot.cv_word_to_bytes'_thm",
   "vfmRoot.cv_word_to_bytes_aux'_thm",
   "vfmRoot.cv_get_byte'_thm",
   "vfmRoot.cv_byte_index'_thm"];

val () = cv_from_to_delete "vfmCompute.from_bool_to_bool_itself_thm";

(* Environment and context for a contract call *)

(* external environment (tx, msg, block) *)
Datatype:
  call_txn = <|
    sender: address
  ; target: address
  ; function_name: identifier
  ; args: value list
  (* Original call input, including the selector; never ABI-decoder padding.
     Creation frames have empty calldata (constructor arguments are code data). *)
  ; calldata: word8 list
  (* Active frame bytecode (runtime code on calls, initcode ++ args on creation). *)
  ; code: word8 list
  ; value: num
  ; time_stamp: num
  ; block_number: num
  ; block_hashes: bytes32 list
  ; blob_hashes: bytes32 list
  ; blob_base_fee: num
  ; gas_price: num
  ; chain_id: num
  ; is_creation: bool
  (* The frame is static: entered by STATICCALL, or nested in a static frame.
     Its own writes fail, and every call it makes is static. *)
  ; is_static: bool
  (* Entered by DELEGATECALL: value is the caller's msg.value, read only when value <> 0; entry moves no value. *)
  ; is_delegate: bool
  (* EIP-6780: the executing account was created in this transaction. *)
  ; created_in_tx: bool
  (* Block context fields *)
  ; coinbase: address
  ; gas_limit: num
  ; base_fee: num
  ; prev_randao: num
  (* Transaction origin *)
  ; origin: address
  |>
End

Definition empty_call_txn_def:
  empty_call_txn = <|
    sender := 0w;
    target := 0w;
    function_name := "";
    args := [];
    calldata := [];
    code := [];
    value := 0;
    time_stamp := 0;
    block_number := 0;
    block_hashes := [];
    blob_hashes := [];
    blob_base_fee := 0;
    gas_price := 0;
    chain_id := 0;
    is_creation := F;
    is_static := F;
    is_delegate := F;
    created_in_tx := F;
    coinbase := 0w;
    gas_limit := 0;
    base_fee := 0;
    prev_randao := 0;
    origin := 0w
  |>
End

(* Vyper-internal environment *)
(* sources maps address to module map, where NONE is the main contract and SOME n is module with source_id=n *)
Datatype:
  evaluation_context = <|
    stk: (num option # identifier) list
  ; txn: call_txn
  ; sources: (address, (num option, toplevel list) alist) alist
  ; layouts: (address, storage_layout # storage_layout) alist  (* (storage, transient) *)
  ; in_deploy: bool  (* T when executing during deployment, allows calling Deploy functions *)
  ; nonreentrant_slot: num option  (* SOME slot if contract has reentrancy lock in transient storage *)
  |>
End

Theorem with_stk_updated_by_id[simp]:
  (cx with stk updated_by (λx. x)) = cx
Proof
  rw[theorem"evaluation_context_component_equality"]
QED

Definition empty_evaluation_context_def:
  empty_evaluation_context = <|
    stk := []
  ; txn := empty_call_txn
  ; sources := []
  ; layouts := []
  ; in_deploy := F
  ; nonreentrant_slot := NONE
  |>
End

val () = cv_auto_trans empty_evaluation_context_def;

(* Current module source_id: top of call stack, or NONE for main module *)
Definition current_module_def:
  current_module cx = case cx.stk of [] => NONE | (src,_)::_ => src
End

val () = cv_auto_trans current_module_def;

(* Now we can define semantics for builtins that depend on the environment *)

Definition evaluate_account_op_def:
  evaluate_account_op Address bs _ = BytesV bs ∧
  evaluate_account_op Balance _ a = IntV &a.balance ∧
  evaluate_account_op Codehash _ a =
    BytesV (if account_empty a then REPLICATE 32 0w else Keccak_256_w64 a.code) ∧
  evaluate_account_op Codesize _ a = IntV $ &LENGTH a.code ∧
  evaluate_account_op IsContract _ a = BoolV (a.code ≠ []) ∧
  evaluate_account_op Code _ a = BytesV a.code
End

val () = cv_auto_trans evaluate_account_op_def;

(* ===== Account codehash boundaries ===== *)

(* Emptiness includes balance and nonce, not just the absence of code. *)
Theorem evaluate_account_codehash_empty:
  account_empty a ==>
  evaluate_account_op Codehash bs a = BytesV (REPLICATE 32 0w)
Proof
  simp[evaluate_account_op_def]
QED

Theorem evaluate_account_codehash_nonempty:
  ~account_empty a ==>
  evaluate_account_op Codehash bs a = BytesV (Keccak_256_w64 a.code)
Proof
  simp[evaluate_account_op_def]
QED

Definition evaluate_block_hash_def:
  evaluate_block_hash t n =
  let pbn = t.block_number - 1 in
  if t.block_number ≤ n ∨
     LENGTH t.block_hashes ≤ pbn - n
  then INR (RuntimeError "evaluate_block_hash")
  else INL $ BytesV
    (word_to_bytes_be (EL (pbn - n) t.block_hashes))
End

(* evaluate_block_hash returns RuntimeError since block availability is runtime *)

val evaluate_block_hash_pre_def = cv_auto_trans_pre "evaluate_block_hash_pre" evaluate_block_hash_def;

Theorem evaluate_block_hash_pre[cv_pre]:
  evaluate_block_hash_pre t n
Proof
  rw[evaluate_block_hash_pre_def]
QED

Definition evaluate_blob_hash_def:
  evaluate_blob_hash t n =
    BytesV $
      word_to_bytes_be $
        if n < LENGTH t.blob_hashes
        then EL n t.blob_hashes
        else 0w
End

val () = cv_auto_trans evaluate_blob_hash_def;

(* Get code for a specific module by source_id (NONE = main contract) *)
Definition get_module_code_def:
  get_module_code cx src_id_opt =
    case ALOOKUP cx.sources cx.txn.target of
      NONE => NONE
    | SOME mods => ALOOKUP mods src_id_opt
End

val () = cv_auto_trans get_module_code_def;

(* Get main contract code (source_id = NONE) *)
Definition get_self_code_def:
  get_self_code cx = get_module_code cx NONE
End

val () = cv_auto_trans get_self_code_def;

Definition type_env_for_module_def:
  type_env_for_module src_id [] = (FEMPTY : nsid |-> type_args) ∧
  type_env_for_module src_id (StructDecl id args :: ts) =
    type_env_for_module src_id ts |+ ((src_id, id), StructArgs args) ∧
  type_env_for_module src_id (FlagDecl id ls :: ts) =
    type_env_for_module src_id ts |+ ((src_id, id), FlagArgs (LENGTH ls)) ∧
  type_env_for_module src_id (InterfaceDecl id funcs :: ts) =
    type_env_for_module src_id ts |+ ((src_id, id), InterfaceArgs funcs) ∧
  type_env_for_module src_id (_ :: ts) = type_env_for_module src_id ts
End

val () = cv_auto_trans type_env_for_module_def;

Definition type_env_def:
  type_env ts = type_env_for_module NONE ts
End

val () = cv_auto_trans type_env_def;

(* Build combined type_env from all modules for a contract.
   This is needed because a function in one module can return a type from another. *)
Definition type_env_all_modules_def:
  type_env_all_modules [] = (FEMPTY : nsid |-> type_args) ∧
  type_env_all_modules ((src_id, ts) :: rest) =
    FUNION (type_env_for_module src_id ts) (type_env_all_modules rest)
End

val () = cv_auto_trans type_env_all_modules_def;

(* Combined type env for the current contract *)
Definition get_tenv_def:
  get_tenv cx =
    case ALOOKUP cx.sources cx.txn.target of
      SOME mods => type_env_all_modules mods
    | NONE => FEMPTY
End

val () = cv_auto_trans get_tenv_def;

Definition evaluate_extract32_def:
  evaluate_extract32 bs n bt =
  if n + 32 ≤ LENGTH bs then let
    w = TAKE 32 (DROP n bs)
  in case bt
     of BytesT (Fixed m) =>
          if EVERY ($= 0w) (DROP m w) then INL $ BytesV (TAKE m w)
          else INR (RuntimeError "evaluate_extract32 bytesM")
      | UintT m =>
          evaluate_convert FEMPTY (BytesV w) (BaseT (UintT m))
      | IntT m =>
          evaluate_convert FEMPTY (BytesV w) (BaseT (IntT m))
      | AddressT =>
          if EVERY ($= 0w) (TAKE 12 w) then INL $ BytesV (DROP 12 w)
          else INR (RuntimeError "evaluate_extract32 address clamp")
      | _ => INR (TypeError "evaluate_extract32 type")
  else INR (RuntimeError "evaluate_extract32 start")
End

val () = cv_auto_trans evaluate_extract32_def;

Definition evaluate_type_builtin_def:
  evaluate_type_builtin cx Empty typ tys vs =
  (case evaluate_type (get_tenv cx) typ
   of SOME tv => INL $ default_value tv
    | NONE => INR (TypeError "Empty evaluate_type")) ∧
  evaluate_type_builtin cx MaxValue typ tys vs =
    evaluate_max_value typ ∧
  evaluate_type_builtin cx MinValue typ tys vs =
    evaluate_min_value typ ∧
  evaluate_type_builtin cx Convert typ [from_ty] [v] =
    evaluate_convert_from (get_tenv cx) from_ty v typ ∧
  evaluate_type_builtin cx Epsilon typ tys [] =
    (if typ = BaseT DecimalT then INL $ DecimalV 1
     else INR (TypeError "Epsilon: not decimal")) ∧
  evaluate_type_builtin cx Extract32 (BaseT bt) tys [BytesV bs; IntV i] =
    evaluate_extract32 bs (Num i) bt ∧
  evaluate_type_builtin cx (AbiDecode unwrap) typ tys [BytesV bs] =
    (let tenv = get_tenv cx in
     if unwrap ∧ needs_external_call_wrap typ then
       case evaluate_abi_decode tenv (TupleT [typ]) bs of
         INL (ArrayV (TupleV [v])) => INL v
       | INL _ => INR (RuntimeError "abi_decode conversion")
       | INR str => INR (RuntimeError str)
     else
       case evaluate_abi_decode tenv typ bs of
         INL v => INL v
       | INR str => INR (RuntimeError str)) ∧
  evaluate_type_builtin _ (AbiDecode _) _ _ _ =
    INR (TypeError "abi_decode args") ∧
  evaluate_type_builtin cx (AbiEncode ensure method_id) typ tys vs =
    (let tenv = get_tenv cx in
     let unwrap = (¬ensure ∧ needs_external_call_wrap typ) in
     let encoded =
       if unwrap then
         case (typ, vs) of
           (TupleT [t], [v]) => evaluate_abi_encode_bytes tenv t v
         | _ => INR "abi_encode unwrap"
       else evaluate_abi_encode_bytes tenv typ (ArrayV (TupleV vs)) in
     case encoded of
       INL bs =>
         INL (BytesV (abi_encode_method_id_bytes method_id ++ bs))
     | INR str => INR (RuntimeError str)) ∧
  evaluate_type_builtin _ _ _ _ _ =
    INR (TypeError "evaluate_type_builtin")
End

val () = cv_auto_trans evaluate_type_builtin_def;

Definition ecrecover_arg_to_num_def:
(* Convert an ecrecover argument to a natural number.
   Accepts both IntV (uint) and BytesV (bytes32). *)
  ecrecover_arg_to_num (IntV i) = SOME (Num i) ∧
  ecrecover_arg_to_num (BytesV bs) =
    SOME (w2n (word_of_bytes_be (PAD_LEFT 0w 32 bs) : bytes32)) ∧
  ecrecover_arg_to_num _ = NONE
End

val () = cv_auto_trans ecrecover_arg_to_num_def;

Definition evaluate_ecrecover_def:
  evaluate_ecrecover [BytesV hash_bytes; v_arg; r_arg; s_arg] =
    (case (ecrecover_arg_to_num v_arg,
           ecrecover_arg_to_num r_arg,
           ecrecover_arg_to_num s_arg) of
       (SOME v, SOME r, SOME s) =>
         if LENGTH hash_bytes = 32
         then let hash:bytes32 = word_of_bytes_be hash_bytes
         in case vfmExecution$ecrecover hash v r s of
              NONE => INL $ AddressV 0w
            | SOME addr => INL $ AddressV addr
         else INR (TypeError "ECRecover type")
     | _ => INR (TypeError "ECRecover type")) ∧
  evaluate_ecrecover _ = INR (TypeError "ECRecover args")
End

val () = cv_auto_trans evaluate_ecrecover_def;

(* Extract (x, y) uint256 pair from a uint256[2] static array value. *)
Definition extract_ec_point_def:
  extract_ec_point (ArrayV av) =
    (let tv = ArrayTV (BaseTV (UintT 256)) (Fixed 2) in
     case (array_index tv av 0, array_index tv av 1) of
       (SOME (IntV x), SOME (IntV y)) => SOME (x, y)
     | _ => NONE) ∧
  extract_ec_point _ = NONE
End

val () = cv_auto_trans extract_ec_point_def;

Definition mk_ec_result_def:
  mk_ec_result (rx, ry) =
    ArrayV $ make_array_value (BaseTV (UintT 256)) (Fixed 2)
      [IntV (&rx); IntV (&ry)]
End

val () = cv_auto_trans mk_ec_result_def;

Definition evaluate_ecadd_def:
  evaluate_ecadd [p1v; p2v] =
    (case (extract_ec_point p1v, extract_ec_point p2v) of
       (SOME (x1, y1), SOME (x2, y2)) => (
         let p1 = (Num x1, Num y1);
             p2 = (Num x2, Num y2)
         in case vfmExecution$ecadd p1 p2 of
              NONE => INR (RuntimeError "ECAdd invalid point")
            | SOME r => INL $ mk_ec_result r )
     | _ => INR (TypeError "ECAdd type")) ∧
  evaluate_ecadd _ = INR (TypeError "ECAdd args")
End

val () = cv_auto_trans evaluate_ecadd_def;

Definition evaluate_ecmul_def:
  evaluate_ecmul [pv; IntV scalar] =
    (case extract_ec_point pv of
       SOME (x, y) =>
         let
           p = (Num x, Num y);
           n = Num scalar
         in (case vfmExecution$ecmul p n of
               NONE => INR (RuntimeError "ECMul invalid point")
             | SOME r => INL $ mk_ec_result r)
     | NONE => INR (TypeError "ECMul type")) ∧
  evaluate_ecmul _ = INR (TypeError "ECMul args")
End

val () = cv_auto_trans evaluate_ecmul_def;

(* ===== EC precompile boundaries ===== *)

(* Invalid curve points are runtime failures, not ill-typed arguments.
   Successful precompile results, including the zero point, pass through. *)
Theorem evaluate_ecadd_invalid_point:
  extract_ec_point p1 = SOME (x1, y1) /\
  extract_ec_point p2 = SOME (x2, y2) /\
  vfmExecution$ecadd (Num x1, Num y1) (Num x2, Num y2) = NONE ==>
  evaluate_ecadd [p1; p2] = INR (RuntimeError "ECAdd invalid point")
Proof
  simp[evaluate_ecadd_def]
QED

Theorem evaluate_ecmul_invalid_point:
  extract_ec_point p = SOME (x, y) /\
  vfmExecution$ecmul (Num x, Num y) (Num scalar) = NONE ==>
  evaluate_ecmul [p; IntV scalar] = INR (RuntimeError "ECMul invalid point")
Proof
  simp[evaluate_ecmul_def]
QED

Theorem evaluate_ecadd_success:
  extract_ec_point p1 = SOME (x1, y1) /\
  extract_ec_point p2 = SOME (x2, y2) /\
  vfmExecution$ecadd (Num x1, Num y1) (Num x2, Num y2) = SOME r ==>
  evaluate_ecadd [p1; p2] = INL (mk_ec_result r)
Proof
  simp[evaluate_ecadd_def]
QED

Theorem evaluate_ecmul_success:
  extract_ec_point p = SOME (x, y) /\
  vfmExecution$ecmul (Num x, Num y) (Num scalar) = SOME r ==>
  evaluate_ecmul [p; IntV scalar] = INL (mk_ec_result r)
Proof
  simp[evaluate_ecmul_def]
QED

(* Calldata is not a bounded input value. Check the EVM-sized end before
   using the ordinary, non-padding bytes slice implementation. *)
Definition evaluate_calldata_slice_def:
  evaluate_calldata_slice bs sv n =
    case dest_NumV sv of
    | NONE => INR (TypeError "calldata slice start")
    | SOME start =>
        if n = 0 \/ 2 ** 256 <= start + n then
          INR (RuntimeError "calldata slice overflow")
        else evaluate_slice (BytesV bs) sv (IntV &n) n
End

val () = cv_auto_trans evaluate_calldata_slice_def;

(* ty is the result type and tys the arguments' static types, as in
   well_typed_builtin_app; the binary operators need the second operand's
   type for membership in a sparse static array (see evaluate_binop). *)
Definition evaluate_builtin_def:
  evaluate_builtin cx acc ty bt tys vs =
    case bt of
    | CalldataLen =>
        (case vs of
         | [] => INL $ IntV &(LENGTH cx.txn.calldata)
         | _ => INR (TypeError "builtin"))
    | CalldataSlice n =>
        (case vs of
         | [sv] => evaluate_calldata_slice cx.txn.calldata sv n
         | _ => INR (TypeError "builtin"))
    | Not =>
        (* `~` is a bitwise NOT. The compiler only ever lowers it on bool,
           uint256, bytes32 and flags (vyper/codegen/expr.py parse_UnaryOp);
           narrower unsigned types are rejected at compile time, so they
           never reach here under a checked contract.  Word-based NOT on a
           256-bit word is total on every nonnegative operand, so an
           oversized value cannot produce a negative "success". *)
        (case vs of
         | [BoolV b] => INL (BoolV (¬b))
         | [IntV i] =>
             (case type_to_int_bound ty of
              | SOME u =>
                  if is_Unsigned u ∧ 0 ≤ i then
                    INL (IntV (&(w2n (~((n2w (Num i)) : bytes32)))))
                  else INR (TypeError "signed Not")
              | NONE => INR (TypeError "Not type"))
         | [BytesV bs] =>
              INL (BytesV (word_to_bytes_be (~(word_of_bytes_be bs : bytes32))))
         | [FlagV n] =>
             (case evaluate_type (get_tenv cx) ty of
              | SOME (FlagTV m) => INL $ FlagV $
                  w2n $ (~((n2w n):bytes32)) && ~(~(0w:bytes32) << m)
              | _ => INR (TypeError "Not flag type"))
         | _ => INR (TypeError "builtin"))
    | Neg =>
        (case vs of
         | [IntV i] =>
             (case type_to_int_bound ty of
              | SOME u =>
                  if within_int_bound u i then bounded_int_op u (-i)
                  else INR (RuntimeError "Neg operand bound")
              | NONE => INR (TypeError "Neg type"))
         | [DecimalV i] => bounded_decimal_op (-i)
         | _ => INR (TypeError "builtin"))
    | Abs =>
        (case vs of
         | [IntV i] =>
             (case type_to_int_bound ty of
              | SOME u => bounded_int_op u (ABS i)
              | NONE => INR (TypeError "Abs type"))
         | [DecimalV i] => bounded_decimal_op (ABS i)
         | _ => INR (TypeError "builtin"))
    | Keccak256 =>
        (case vs of
         | [BytesV ls] => INL $ BytesV $ Keccak_256_w64 ls
         | [StringV s] => INL $ BytesV $
             Keccak_256_w64 (string_to_bytes s)
         | _ => INR (TypeError "builtin"))
    | Sha256 =>
        (* TODO(semantic-limitation): BytesV bounds are not validated before Keccak256. *)
        (case vs of
         | [BytesV ls] => INL $ BytesV $
             word_to_bytes (SHA_256_bytes ls : bytes32) T
         | [StringV s] => INL $ BytesV $
             word_to_bytes (SHA_256_bytes (string_to_bytes s) : bytes32) T
         | _ => INR (TypeError "builtin"))
    | Uint2Str n =>
        (case vs of
         | [IntV i] => INL $ StringV (num_to_dec_string (Num i))
         | _ => INR (TypeError "builtin"))
    | AsWeiValue dn =>
        (case vs of
         | [v] => evaluate_as_wei_value dn v
         | _ => INR (TypeError "builtin"))
    | AddMod =>
        (case vs of
         | [IntV i1; IntV i2; IntV i3] =>
             (if i3 = 0 then INR (RuntimeError "AddMod division by zero")
              else INL $ IntV $ &((Num i1 + Num i2) MOD Num i3))
         | _ => INR (TypeError "builtin"))
    | MulMod =>
        (case vs of
         | [IntV i1; IntV i2; IntV i3] =>
             (if i3 = 0 then INR (RuntimeError "MulMod division by zero")
              else INL $ IntV $ &((Num i1 * Num i2) MOD Num i3))
         | _ => INR (TypeError "builtin"))
    | PowMod256 =>
        (case vs of
         | [IntV base; IntV exp] =>
             INL $ IntV $ &(expMod$exp_mod_binary (Num base) (Num exp) (2 ** 256))
         | _ => INR (TypeError "builtin"))
    | Floor =>
        (case vs of
         | [DecimalV i] => INL $ IntV (i / decimal_scale)
         | _ => INR (TypeError "builtin"))
    | Ceil =>
        (case vs of
         | [DecimalV i] => INL $ IntV ((i + (decimal_scale - 1)) / decimal_scale)
         | _ => INR (TypeError "builtin"))
    | Bop bop =>
        (case vs of
         | [v1; v2] =>
             (let u = case type_to_int_bound ty of SOME u => u | NONE => Unsigned 0 in
              let tv = case tys of
                       | [_; t2] => (case evaluate_type (get_tenv cx) t2 of
                                     | SOME tv => tv | NONE => NoneTV)
                       | _ => NoneTV in
                evaluate_binop u tv bop v1 v2)
         | _ => INR (TypeError "builtin"))
    | Env item =>
        (case (item, vs) of
         | (Sender, []) => INL $ AddressV cx.txn.sender
         | (SelfAddr, []) => INL $ AddressV cx.txn.target
         | (ValueSent, []) => INL $ IntV &cx.txn.value
         | (TimeStamp, []) => INL $ IntV &cx.txn.time_stamp
         | (BlockNumber, []) => INL $ IntV &cx.txn.block_number
         | (BlobBaseFee, []) => INL $ IntV &cx.txn.blob_base_fee
         | (GasPrice, []) => INL $ IntV &cx.txn.gas_price
         | (ChainId, []) => INL $ IntV &cx.txn.chain_id
         | (Coinbase, []) => INL $ AddressV cx.txn.coinbase
         | (GasLimit, []) => INL $ IntV &cx.txn.gas_limit
         | (BaseFee, []) => INL $ IntV &cx.txn.base_fee
         | (PrevRandao, []) => INL $ IntV &cx.txn.prev_randao
         | (TxOrigin, []) => INL $ AddressV cx.txn.origin
         | (PrevHash, []) => evaluate_block_hash cx.txn (cx.txn.block_number - 1)
         | _ => INR (TypeError "builtin"))
    | BlockHash =>
        (case vs of
         | [IntV i] => evaluate_block_hash cx.txn (Num i)
         | _ => INR (TypeError "builtin"))
    | BlobHash =>
        (case vs of
         | [IntV i] => INL $ evaluate_blob_hash cx.txn (Num i)
         | _ => INR (TypeError "builtin"))
    | Concat n => evaluate_concat n vs
    | Slice n =>
        (case vs of
         | [v1; v2; v3] => evaluate_slice v1 v2 v3 n
         | _ => INR (TypeError "builtin"))
    | MakeArray to bd =>
        (case to of
         | NONE => INL $ ArrayV $ TupleV vs
         | SOME t =>
             (case evaluate_type (get_tenv cx) t of
              | NONE => INR (TypeError "MakeArray type")
              | SOME tv => INL $ ArrayV $ make_array_value tv bd vs))
    | Acc aop =>
        (case vs of
         | [BytesV bs] =>
             (let a = lookup_account (word_of_bytes_be bs) acc in
              INL $ evaluate_account_op aop bs a)
         | _ => INR (TypeError "builtin"))
    | MethodId =>
        (* method_id: compute keccak256(signature)[:4] - returns 4-byte function selector *)
        (case vs of
         | [StringV sig] => INL $ BytesV (TAKE 4 (Keccak_256_w64 (string_to_bytes sig)))
         | [BytesV bs] => INL $ BytesV (TAKE 4 (Keccak_256_w64 bs))
         | _ => INR (TypeError "builtin"))
    | ECRecover => evaluate_ecrecover vs
    | ECAdd => evaluate_ecadd vs
    | ECMul => evaluate_ecmul vs
    | NamedConst =>
        (case vs of
         | [v] => INL v
         | _ => INR (TypeError "builtin"))
    | BoolChain _ _ =>
        (case vs of
         | [BoolV b] => INL (BoolV b)
         | _ => INR (TypeError "builtin"))
    | Shift =>
        (case vs of
         | [IntV i; IntV bits] =>
             let x = i2w i : bytes32;
                 signed = (ty = BaseT (IntT 256));
                 result =
                   if bits < 0 then
                     let k = MIN 256 (Num (-bits)) in
                     if signed then word_asr x k else word_lsr x k
                   else word_lsl x (MIN 256 (Num bits))
             in INL (IntV (if signed then w2i result else &(w2n result)))
         | _ => INR (TypeError "builtin"))
    | _ => INR (TypeError "builtin")
End

val evaluate_builtin_pre_def = cv_auto_trans_pre "evaluate_builtin_pre" evaluate_builtin_def;

Theorem evaluate_builtin_pre[cv_pre]:
  evaluate_builtin_pre a b c d e f
Proof
  rw[evaluate_builtin_pre_def]
QED

Definition is_self_addr_def[simp]:
  is_self_addr (Builtin _ (Env SelfAddr) []) = T ∧
  is_self_addr _ = F
End

val () = cv_auto_trans is_self_addr_def;

Definition is_self_codesize_def:
  is_self_codesize bt es =
    case bt of
    | Acc Codesize =>
        (case es of
         | [addr] => is_self_addr addr
         | _ => F)
    | _ => F
End

Theorem is_self_codesize_slice_def[simp]:
  is_self_codesize (Slice n) es = F
Proof
  gvs[is_self_codesize_def]
QED

val () = cv_auto_trans is_self_codesize_def;

Definition evaluate_self_codesize_def:
  evaluate_self_codesize cx [BytesV _] = INL (IntV (&LENGTH cx.txn.code)) ∧
  evaluate_self_codesize _ _ = INR (TypeError "builtin")
End

val () = cv_auto_trans evaluate_self_codesize_def;

Definition evaluate_code_source_def:
  evaluate_code_source cx acc is_self code_ty addr_ty addr_vs =
    if is_self then
      case addr_vs of
      | [BytesV _] => INL (BytesV cx.txn.code)
      | _ => INR (TypeError "builtin")
    else evaluate_builtin cx acc code_ty (Acc Code) [addr_ty] addr_vs
End

val () = cv_auto_trans evaluate_code_source_def;

Definition type_builtin_args_length_ok_def:
  type_builtin_args_length_ok Empty n = (n = 0n) ∧
  type_builtin_args_length_ok MaxValue n = (n = 0) ∧
  type_builtin_args_length_ok MinValue n = (n = 0) ∧
  type_builtin_args_length_ok Epsilon n = (n = 0) ∧
  type_builtin_args_length_ok Extract32 n = (n = 2) ∧
  type_builtin_args_length_ok Convert n = (n = 1) ∧
  type_builtin_args_length_ok (AbiDecode _) n = (n = 1) ∧
  type_builtin_args_length_ok (AbiEncode _ _) n = (n >= 1)
End

val () = cv_auto_trans type_builtin_args_length_ok_def;

Definition builtin_args_length_ok_def:
  builtin_args_length_ok Len n = (n = 1n) ∧
  builtin_args_length_ok CalldataLen n = (n = 0) ∧
  builtin_args_length_ok (CalldataSlice _) n = (n = 1) ∧
  builtin_args_length_ok Not n = (n = 1) ∧
  builtin_args_length_ok Neg n = (n = 1) ∧
  builtin_args_length_ok Abs n = (n = 1) ∧
  builtin_args_length_ok Keccak256 n = (n = 1) ∧
  builtin_args_length_ok Sha256 n = (n = 1) ∧
  builtin_args_length_ok (Uint2Str _) n = (n = 1) ∧
  builtin_args_length_ok (AsWeiValue _) n = (n = 1) ∧
  builtin_args_length_ok (Concat _) n = (2 ≤ n) ∧
  builtin_args_length_ok (Slice _) n = (n = 3) ∧
  builtin_args_length_ok (MakeArray _ b) n = compatible_bound b n ∧
  builtin_args_length_ok Floor n = (n = 1) ∧
  builtin_args_length_ok Ceil n = (n = 1) ∧
  builtin_args_length_ok AddMod n = (n = 3) ∧
  builtin_args_length_ok MulMod n = (n = 3) ∧
  builtin_args_length_ok (Bop _) n = (n = 2) ∧
  builtin_args_length_ok (Env _) n = (n = 0) ∧
  builtin_args_length_ok BlockHash n = (n = 1) ∧
  builtin_args_length_ok BlobHash n = (n = 1) ∧
  builtin_args_length_ok (Acc _) n = (n = 1) ∧
  builtin_args_length_ok MethodId n = (n = 1) ∧
  builtin_args_length_ok ECRecover n = (n = 4) ∧
  builtin_args_length_ok ECAdd n = (n = 2) ∧
  builtin_args_length_ok ECMul n = (n = 2) ∧
  builtin_args_length_ok PowMod256 n = (n = 2) ∧
  builtin_args_length_ok NamedConst n = (n = 1) ∧
  builtin_args_length_ok (BoolChain _ _) n = (n = 1) ∧
  builtin_args_length_ok Shift n = (n = 2)
End

val () = cv_auto_trans builtin_args_length_ok_def;
