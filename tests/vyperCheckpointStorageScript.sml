Theory vyperCheckpointStorage
Ancestors
  alist list cv_std vfmConstants vfmTypes vyperAST vyperContext vyperValue vyperState
Libs
  cv_transLib wordsLib

Type checkpoint_roots = “:(address # (num # type_value) list) list”

Definition checkpoint_declared_roots_def:
  checkpoint_declared_roots modules layout =
    let tenv = type_env_all_modules modules in
    FLAT (MAP (λ((src,name),slot).
      case ALOOKUP modules src of
      | NONE => []
      | SOME tops =>
        case find_var_decl_by_name name tops of
        | SOME (StorageVarDecl F ty,_) =>
            (case evaluate_type tenv ty of NONE => [] | SOME tv => [(slot,tv)])
        | _ => []) layout)
End
val () = cv_auto_trans checkpoint_declared_roots_def;

Definition checkpoint_observed_roots_def:
  checkpoint_observed_roots [] roots = roots ∧
  checkpoint_observed_roots (observation::observations) roots =
    let roots' =
      case observation of
      | StorageRoot F slot tv =>
          if MEM (slot,tv) roots then roots else (slot,tv)::roots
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

Definition checkpoint_dead_bytes_word_def:
  checkpoint_dead_bytes_word stores slot capacity offset ⇔
    0 < offset ∧ offset ≤ word_size capacity ∧
    case checkpoint_shared_length stores slot capacity of
    | NONE => F
    | SOME n => word_size n < offset
End
val () = cv_auto_trans checkpoint_dead_bytes_word_def;

Definition checkpoint_dead_word_def:
  (checkpoint_dead_word stores slot (BaseTV (BytesT (Dynamic n))) offset ⇔
    checkpoint_dead_bytes_word stores slot n offset) ∧
  (checkpoint_dead_word stores slot (BaseTV (StringT n)) offset ⇔
    checkpoint_dead_bytes_word stores slot n offset) ∧
  (checkpoint_dead_word stores slot (ArrayTV tv (Dynamic n)) offset ⇔
    let stride = type_slot_size tv in
    if offset = 0 ∨ stride = 0 ∨ n * stride < offset then F
    else case checkpoint_shared_length stores slot n of
    | NONE => F
    | SOME len =>
        let index = (offset - 1) DIV stride in
        len ≤ index ∨ checkpoint_dead_word stores (slot + 1 + index * stride)
          tv ((offset - 1) MOD stride)) ∧
  (checkpoint_dead_word stores slot (ArrayTV tv (Fixed n)) offset ⇔
    let stride = type_slot_size tv in
    if stride = 0 ∨ n * stride ≤ offset then F
    else checkpoint_dead_word stores (slot + (offset DIV stride) * stride)
           tv (offset MOD stride)) ∧
  (checkpoint_dead_word stores slot (TupleTV tvs) offset ⇔
    checkpoint_dead_tuple_word stores slot tvs offset) ∧
  (checkpoint_dead_word stores slot (StructTV fields) offset ⇔
    checkpoint_dead_struct_word stores slot fields offset) ∧
  (checkpoint_dead_word stores slot _ offset ⇔ F) ∧
  (checkpoint_dead_tuple_word stores slot [] offset ⇔ F) ∧
  (checkpoint_dead_tuple_word stores slot (tv::tvs) offset ⇔
    let width = type_slot_size tv in
    if offset < width then checkpoint_dead_word stores slot tv offset
    else checkpoint_dead_tuple_word stores (slot + width) tvs (offset - width)) ∧
  (checkpoint_dead_struct_word stores slot [] offset ⇔ F) ∧
  (checkpoint_dead_struct_word stores slot ((_,tv)::fields) offset ⇔
    let width = type_slot_size tv in
    if offset < width then checkpoint_dead_word stores slot tv offset
    else checkpoint_dead_struct_word stores (slot + width) fields (offset - width))
End
val checkpoint_dead_word_pre_def = cv_auto_trans_pre
  "checkpoint_dead_word_pre checkpoint_dead_tuple_word_pre checkpoint_dead_struct_word_pre"
  checkpoint_dead_word_def;

Theorem checkpoint_dead_word_pre[cv_pre]:
  (∀stores slot tv offset. checkpoint_dead_word_pre stores slot tv offset) ∧
  (∀stores slot tvs offset. checkpoint_dead_tuple_word_pre stores slot tvs offset) ∧
  (∀stores slot fields offset. checkpoint_dead_struct_word_pre stores slot fields offset)
Proof
  ho_match_mp_tac checkpoint_dead_word_ind >> rw[] >>
  rw[Once checkpoint_dead_word_pre_def] >> fs[]
QED

Definition checkpoint_dead_storage_word_def:
  checkpoint_dead_storage_word stores roots slot ⇔
    EXISTS (λ(root_slot,tv).
        root_slot ≤ slot ∧ slot < root_slot + type_slot_size tv ∧
        EVERY (λ(other,other_ty).
          other + type_slot_size other_ty ≤ dimword (:256) ∧
          ((other,other_ty) = (root_slot,tv) ∨ type_slot_size other_ty = 0 ∨
           other + type_slot_size other_ty ≤ root_slot ∨
           root_slot + type_slot_size tv ≤ other)) roots ∧
        checkpoint_dead_word stores root_slot tv (slot - root_slot)) roots
End
val () = cv_auto_trans checkpoint_dead_storage_word_def;
