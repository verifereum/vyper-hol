Theory vyperCheckpointStorage
Ancestors
  alist list cv_std vfmConstants vfmTypes vyperAST vyperContext vyperValue vyperState
Libs
  cv_transLib wordsLib

Type checkpoint_roots = “:(address # (bool # num # type_value) list) list”

Definition checkpoint_declared_roots_def:
  checkpoint_declared_roots modules (persistent,transient) =
    let tenv = type_env_all_modules modules in
    FLAT (MAP (λ(tr,(src,name),slot).
      case ALOOKUP modules src of
      | NONE => []
      | SOME tops =>
        case find_var_decl_by_name name tops of
        | SOME (StorageVarDecl is_transient ty,_) =>
            if tr ≠ is_transient then [] else
            (case evaluate_type tenv ty of NONE => [] | SOME tv => [(tr,slot,tv)])
        | _ => []) (MAP (λentry. (F,entry)) persistent ++ MAP (λentry. (T,entry)) transient))
End
val () = cv_auto_trans checkpoint_declared_roots_def;

Definition checkpoint_observed_roots_def:
  checkpoint_observed_roots [] roots = roots ∧
  checkpoint_observed_roots (observation::observations) roots =
    let roots' =
      case observation of
      | StorageRoot tr slot tv =>
          if MEM (tr,slot,tv) roots then roots else (tr,slot,tv)::roots
      | StorageLock slot =>
          if MEM (T,slot,BaseTV (UintT 256)) roots then roots
          else (T,slot,BaseTV (UintT 256))::roots
      | _ => roots
    in checkpoint_observed_roots observations roots'
End
val () = cv_auto_trans checkpoint_observed_roots_def;

Definition checkpoint_shared_length_def:
  checkpoint_shared_length (expected,actual) (slot:num) capacity =
    let n = case ALOOKUP expected slot of NONE => 0 | SOME n => n;
        m = case ALOOKUP actual slot of NONE => 0 | SOME m => m
    in if n ≤ capacity ∧ n = m then SOME n else NONE
End
val () = cv_auto_trans checkpoint_shared_length_def;

Definition checkpoint_bytes_padding_def:
  checkpoint_bytes_padding stores slot capacity offset =
    if offset = 0 ∨ word_size capacity < offset then 0 else
      case checkpoint_shared_length stores slot capacity of
      | NONE => 0
      | SOME n => 32 - MIN 32 (n - 32 * (offset - 1))
End
val () = cv_auto_trans checkpoint_bytes_padding_def;

Definition checkpoint_word_padding_def:
  (checkpoint_word_padding stores slot (BaseTV (BytesT (Dynamic n))) offset =
    checkpoint_bytes_padding stores slot n offset) ∧
  (checkpoint_word_padding stores slot (BaseTV (StringT n)) offset =
    checkpoint_bytes_padding stores slot n offset) ∧
  (checkpoint_word_padding stores slot (ArrayTV tv (Dynamic n)) offset =
    let stride = type_slot_size tv in
    if offset = 0 ∨ stride = 0 ∨ n * stride < offset then 0
    else case checkpoint_shared_length stores slot n of
    | NONE => 0
    | SOME len =>
        let index = (offset - 1) DIV stride in
        if len ≤ index then 32 else
        checkpoint_word_padding stores (slot + 1 + index * stride)
          tv ((offset - 1) MOD stride)) ∧
  (checkpoint_word_padding stores slot (ArrayTV tv (Fixed n)) offset =
    let stride = type_slot_size tv in
    if stride = 0 ∨ n * stride ≤ offset then 0
    else checkpoint_word_padding stores (slot + (offset DIV stride) * stride)
           tv (offset MOD stride)) ∧
  (checkpoint_word_padding stores slot (TupleTV tvs) offset =
    checkpoint_tuple_word_padding stores slot tvs offset) ∧
  (checkpoint_word_padding stores slot (StructTV fields) offset =
    checkpoint_struct_word_padding stores slot fields offset) ∧
  (checkpoint_word_padding stores slot _ offset = 0) ∧
  (checkpoint_tuple_word_padding stores slot [] offset = 0) ∧
  (checkpoint_tuple_word_padding stores slot (tv::tvs) offset =
    let width = type_slot_size tv in
    if offset < width then checkpoint_word_padding stores slot tv offset
    else checkpoint_tuple_word_padding stores (slot + width) tvs (offset - width)) ∧
  (checkpoint_struct_word_padding stores slot [] offset = 0) ∧
  (checkpoint_struct_word_padding stores slot ((_,tv)::fields) offset =
    let width = type_slot_size tv in
    if offset < width then checkpoint_word_padding stores slot tv offset
    else checkpoint_struct_word_padding stores (slot + width) fields (offset - width))
End
val checkpoint_word_padding_pre_def = cv_auto_trans_pre
  "checkpoint_word_padding_pre checkpoint_tuple_word_padding_pre checkpoint_struct_word_padding_pre"
  checkpoint_word_padding_def;

Theorem checkpoint_word_padding_pre[cv_pre]:
  (∀stores slot tv offset. checkpoint_word_padding_pre stores slot tv offset) ∧
  (∀stores slot tvs offset. checkpoint_tuple_word_padding_pre stores slot tvs offset) ∧
  (∀stores slot fields offset. checkpoint_struct_word_padding_pre stores slot fields offset)
Proof
  ho_match_mp_tac checkpoint_word_padding_ind >> rw[] >>
  rw[Once checkpoint_word_padding_pre_def] >> fs[]
QED

Definition checkpoint_storage_padding_def:
  checkpoint_storage_padding stores roots (tr:bool) slot =
    case FILTER (λ(backend,root_slot,tv).
        backend = tr ∧ root_slot ≤ slot ∧ slot < root_slot + type_slot_size tv) roots of
    | [] => 0
    | (_,root_slot,tv)::_ =>
        if EVERY (λ(backend,other,other_ty).
          backend ≠ tr ∨
          (other + type_slot_size other_ty ≤ dimword (:256) ∧
           ((other,other_ty) = (root_slot,tv) ∨ type_slot_size other_ty = 0 ∨
            other + type_slot_size other_ty ≤ root_slot ∨
            root_slot + type_slot_size tv ≤ other))) roots
        then checkpoint_word_padding stores root_slot tv (slot - root_slot)
        else 0
End
val () = cv_auto_trans checkpoint_storage_padding_def;
