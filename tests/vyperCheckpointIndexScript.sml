Theory vyperCheckpointIndex
Ancestors
  alist arithmetic list option pair prim_rec sorting sptree vyperStateCheckpoint
Libs
  BasicProvers cv_transLib wordsLib

Datatype:
  checkpoint_index_tree = IndexEmpty |
    IndexNode bool checkpoint_index_tree (num # checkpoint_value)
      checkpoint_index_tree
End

Definition checkpoint_index_lookup_def:
  checkpoint_index_lookup key IndexEmpty = NONE ∧
  checkpoint_index_lookup key (IndexNode red left entry right) =
    if key < FST entry then checkpoint_index_lookup key left
    else if FST entry < key then checkpoint_index_lookup key right
    else SOME (SND entry)
End
val () = cv_auto_trans checkpoint_index_lookup_def;

Definition checkpoint_index_balance_left_def:
  checkpoint_index_balance_left red left entry right =
    case (red,left) of
    | (F,IndexNode T ll middle lr) =>
        (case ll of
         | IndexNode T a x b =>
             IndexNode T (IndexNode F a x b) middle (IndexNode F lr entry right)
         | _ =>
             case lr of
             | IndexNode T b y c =>
                 IndexNode T (IndexNode F ll middle b) y
                   (IndexNode F c entry right)
             | _ => IndexNode F left entry right)
    | _ => IndexNode red left entry right
End
val () = cv_auto_trans checkpoint_index_balance_left_def;

Definition checkpoint_index_balance_right_def:
  checkpoint_index_balance_right red left entry right =
    case (red,right) of
    | (F,IndexNode T rl middle rr) =>
        (case rl of
         | IndexNode T b y c =>
             IndexNode T (IndexNode F left entry b) y (IndexNode F c middle rr)
         | _ =>
             case rr of
             | IndexNode T c z d =>
                 IndexNode T (IndexNode F left entry rl) middle (IndexNode F c z d)
             | _ => IndexNode F left entry right)
    | _ => IndexNode red left entry right
End
val () = cv_auto_trans checkpoint_index_balance_right_def;

Definition checkpoint_index_insert_node_def:
  checkpoint_index_insert_node key value IndexEmpty =
    IndexNode T IndexEmpty (key,value) IndexEmpty ∧
  checkpoint_index_insert_node key value (IndexNode red left entry right) =
    if key < FST entry then
      checkpoint_index_balance_left red
        (checkpoint_index_insert_node key value left) entry right
    else if FST entry < key then
      checkpoint_index_balance_right red left entry
        (checkpoint_index_insert_node key value right)
    else IndexNode red left (key,value) right
End
val () = cv_auto_trans checkpoint_index_insert_node_def;

Definition checkpoint_index_insert_def:
  checkpoint_index_insert key value tree =
    case checkpoint_index_insert_node key value tree of
    | IndexEmpty => IndexEmpty
    | IndexNode red left entry right => IndexNode F left entry right
End
val () = cv_auto_trans checkpoint_index_insert_def;

Definition checkpoint_index_entries_def:
  checkpoint_index_entries IndexEmpty = [] ∧
  checkpoint_index_entries (IndexNode red left entry right) =
    checkpoint_index_entries left ++ entry :: checkpoint_index_entries right
End

Triviality checkpoint_index_balance_entries[simp]:
  (checkpoint_index_entries (checkpoint_index_balance_left red left entry right) =
    checkpoint_index_entries left ++ entry :: checkpoint_index_entries right) ∧
  (checkpoint_index_entries (checkpoint_index_balance_right red left entry right) =
    checkpoint_index_entries left ++ entry :: checkpoint_index_entries right)
Proof
  rw[checkpoint_index_balance_left_def, checkpoint_index_balance_right_def] >>
  every_case_tac >> gvs[checkpoint_index_entries_def, APPEND_ASSOC]
QED

Triviality checkpoint_index_insert_entries[simp]:
  checkpoint_index_entries (checkpoint_index_insert key value tree) =
  checkpoint_index_entries (checkpoint_index_insert_node key value tree)
Proof
  rw[checkpoint_index_insert_def] >>
  Cases_on `checkpoint_index_insert_node key value tree` >>
  simp[checkpoint_index_entries_def]
QED

Triviality checkpoint_index_sorted_append:
  SORTED $< (left ++ key::right) ⇔
    SORTED $< left ∧ SORTED $< right ∧
    (∀n. MEM n left ⇒ n < key) ∧ (∀n. MEM n right ⇒ key < n)
Proof
  simp[SORTED_APPEND, SORTED_EQ, DISJ_IMP_THM] >>
  metis_tac[LESS_TRANS]
QED

Triviality checkpoint_index_lookup_entries:
  ∀tree key.
    SORTED $< (MAP FST (checkpoint_index_entries tree)) ⇒
    checkpoint_index_lookup key tree =
      ALOOKUP (checkpoint_index_entries tree) key
Proof
  Induct >- simp[checkpoint_index_lookup_def, checkpoint_index_entries_def] >>
  rpt gen_tac >>
  rename1 `checkpoint_index_lookup key (IndexNode red left entry right) = _` >>
  Cases_on `entry` >> rename1 `IndexNode red left (pivot,value) right` >>
  simp[checkpoint_index_entries_def, checkpoint_index_sorted_append] >>
  strip_tac >>
  Cases_on `key < pivot`
  >- (`ALOOKUP (checkpoint_index_entries right) key = NONE` by
        (simp[ALOOKUP_NONE] >> strip_tac >> res_tac >> decide_tac) >>
      simp[checkpoint_index_lookup_def, ALOOKUP_APPEND] >>
      Cases_on `ALOOKUP (checkpoint_index_entries left) key` >> simp[]) >>
  `ALOOKUP (checkpoint_index_entries left) key = NONE` by
    (simp[ALOOKUP_NONE] >> strip_tac >> res_tac >> decide_tac) >>
  `pivot < key ∨ pivot = key` by decide_tac >>
  gvs[checkpoint_index_lookup_def, ALOOKUP_APPEND]
QED

Triviality checkpoint_index_key_update:
  (∀n v. MEM (n,v) after ⇔ if n = key then v = value else MEM (n,v) before) ⇒
  ∀n. MEM n (MAP FST after) ⇔ n = key ∨ MEM n (MAP FST before)
Proof
  simp[MEM_MAP, pairTheory.EXISTS_PROD] >> metis_tac[]
QED

Triviality checkpoint_index_insert_node_correct:
  ∀tree key value.
    SORTED $< (MAP FST (checkpoint_index_entries tree)) ⇒
    SORTED $< (MAP FST
      (checkpoint_index_entries (checkpoint_index_insert_node key value tree))) ∧
    ∀n v. MEM (n,v)
        (checkpoint_index_entries (checkpoint_index_insert_node key value tree)) ⇔
      if n = key then v = value else MEM (n,v) (checkpoint_index_entries tree)
Proof
  Induct >- simp[checkpoint_index_entries_def, checkpoint_index_insert_node_def] >>
  rpt gen_tac >>
  rename1 `checkpoint_index_insert_node key value (IndexNode red left entry right)` >>
  Cases_on `entry` >> rename1 `IndexNode red left (pivot,old) right` >>
  simp[checkpoint_index_entries_def, checkpoint_index_sorted_append] >>
  strip_tac >>
  first_x_assum (qspecl_then [`key`,`value`] mp_tac) >>
  first_x_assum (qspecl_then [`key`,`value`] mp_tac) >>
  ASM_REWRITE_TAC [] >> strip_tac >> strip_tac >>
  imp_res_tac checkpoint_index_key_update >>
  Cases_on `key < pivot`
  >- (simp[checkpoint_index_insert_node_def, MAP_APPEND, checkpoint_index_sorted_append] >>
      metis_tac[MEM_MAP_f, FST, LESS_TRANS, LESS_ANTISYM, LESS_REFL]) >>
  Cases_on `pivot < key`
  >- (simp[checkpoint_index_insert_node_def, MAP_APPEND, checkpoint_index_sorted_append] >>
      metis_tac[MEM_MAP_f, FST, LESS_TRANS, LESS_ANTISYM, LESS_REFL]) >>
  `key = pivot` by decide_tac >>
  simp[checkpoint_index_insert_node_def, checkpoint_index_entries_def,
       MAP_APPEND, checkpoint_index_sorted_append] >>
  metis_tac[MEM_MAP_f,FST,LESS_REFL]
QED

Triviality checkpoint_index_lookup_insert:
  SORTED $< (MAP FST (checkpoint_index_entries tree)) ⇒
  SORTED $< (MAP FST
    (checkpoint_index_entries (checkpoint_index_insert key value tree))) ∧
  ∀n. checkpoint_index_lookup n (checkpoint_index_insert key value tree) =
    if n = key then SOME value else checkpoint_index_lookup n tree
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`tree`,`key`,`value`] checkpoint_index_insert_node_correct) >>
  asm_rewrite_tac[] >> strip_tac >>
  simp[checkpoint_index_lookup_entries] >>
  gen_tac >>
  `∀ks:num list. SORTED $< ks ⇒ ALL_DISTINCT ks` by
    (MATCH_MP_TAC (ISPEC ``$<`` (GEN_ALL SORTED_ALL_DISTINCT)) >>
     simp[relationTheory.irreflexive_def, relationTheory.transitive_def] >>
     metis_tac[LESS_TRANS]) >>
  res_tac >>
  Cases_on `n = key` >> simp[]
  >- metis_tac[ALOOKUP_ALL_DISTINCT_MEM] >>
  Cases_on `ALOOKUP (checkpoint_index_entries tree) n`
  >- (drule checkpoint_index_key_update >> fs[ALOOKUP_NONE]) >>
  metis_tac[ALOOKUP_MEM, ALOOKUP_ALL_DISTINCT_MEM]
QED

Definition checkpoint_native_index_def:
  checkpoint_native_index [] tree = SOME tree ∧
  checkpoint_native_index ((key,value)::cells) tree =
    let k = checkpoint_key key in
    case checkpoint_index_lookup k tree of
    | SOME _ => NONE
    | NONE => checkpoint_native_index cells (checkpoint_index_insert k value tree)
End
val () = cv_auto_trans checkpoint_native_index_def;

Triviality checkpoint_native_index_rel:
  ∀cells tree sparse.
    SORTED $< (MAP FST (checkpoint_index_entries tree)) ∧
    (∀n. checkpoint_index_lookup n tree = lookup n sparse) ⇒
    OPTREL (λt sp. ∀n. checkpoint_index_lookup n t = lookup n sp)
      (checkpoint_native_index cells tree) (checkpoint_index cells sparse)
Proof
  Induct >- simp[checkpoint_native_index_def, checkpoint_index_def, OPTREL_def] >>
  Cases_on `h` >> rename1 `(key,value)::cells` >>
  rw[checkpoint_native_index_def, checkpoint_index_def] >>
  Cases_on `lookup (checkpoint_key key) sparse` >| [
    simp[] >> first_x_assum irule >>
    mp_tac (Q.SPECL [`tree`,`checkpoint_key key`,`value`]
      (Q.GENL [`tree`,`key`,`value`] checkpoint_index_lookup_insert)) >>
    asm_rewrite_tac[] >> simp[lookup_insert],
    simp[OPTREL_def]
  ]
QED

Definition checkpoint_native_first_difference_def:
  checkpoint_native_first_difference mask reversed other [] = NONE ∧
  checkpoint_native_first_difference mask reversed other ((key,value)::cells) =
    case checkpoint_value_difference reversed key value
           (checkpoint_index_lookup (checkpoint_key key) other) of
    | NONE => checkpoint_native_first_difference mask reversed other cells
    | SOME diff =>
        if checkpoint_skip_storage mask key diff
        then checkpoint_native_first_difference mask reversed other cells
        else SOME (key,diff)
End
val checkpoint_native_first_difference_pre_def = cv_auto_trans_pre
  "checkpoint_native_first_difference_pre" checkpoint_native_first_difference_def;

Theorem checkpoint_native_first_difference_pre[cv_pre]:
  ∀mask reversed other cells. checkpoint_native_first_difference_pre mask reversed other cells
Proof
  ho_match_mp_tac checkpoint_native_first_difference_ind >> rw[] >>
  rw[Once checkpoint_native_first_difference_pre_def] >> fs[]
QED

Triviality checkpoint_native_first_difference_eq:
  ∀cells mask reversed tree sparse.
    (∀n. checkpoint_index_lookup n tree = lookup n sparse) ⇒
    checkpoint_native_first_difference mask reversed tree cells =
      checkpoint_first_difference_with_storage mask reversed sparse cells
Proof
  Induct >- simp[checkpoint_native_first_difference_def,
                checkpoint_first_difference_with_storage_def] >>
  Cases_on `h` >>
  rw[checkpoint_native_first_difference_def, checkpoint_first_difference_with_storage_def] >>
  every_case_tac >> gvs[]
QED

Definition compare_state_checkpoint_native_with_storage_def:
  compare_state_checkpoint_native_with_storage roots ignored_code (am:abstract_machine) cp =
    let accounts = checkpoint_accounts am.accounts;
        transient = checkpoint_transient am.tStorage in
    let expected = checkpoint_cells ignored_code cp.cpAccounts cp.cpTransient cp.cpLogs;
        actual = checkpoint_cells ignored_code accounts transient
          (MAP (λe. (e.logger,e.topics,e.data)) am.logs);
        mask = OPTION_MAP (λrs. (rs,(cp.cpAccounts,cp.cpTransient),(accounts,transient))) roots in
    case (checkpoint_native_index expected IndexEmpty,checkpoint_native_index actual IndexEmpty) of
    | (SOME expected_tree,SOME actual_tree) =>
        OPTION_MAP (checkpoint_message cp)
          (case checkpoint_native_first_difference mask F actual_tree expected of
           | SOME mismatch => SOME mismatch
           | NONE => checkpoint_native_first_difference mask T expected_tree actual)
    | _ => SOME (checkpoint_message cp
        ((0w,CheckDuplicate,NONE),TextValue "unique",TextValue "duplicate"))
End
val () = cv_auto_trans compare_state_checkpoint_native_with_storage_def;

Theorem compare_state_checkpoint_native_with_storage_eq:
  compare_state_checkpoint_native_with_storage = compare_state_checkpoint_with_storage
Proof
  rw[FUN_EQ_THM] >>
  rename1 `compare_state_checkpoint_native_with_storage roots ignored_code am cp = _` >>
  simp[compare_state_checkpoint_native_with_storage_def,
       compare_state_checkpoint_with_storage_def] >>
  qabbrev_tac `expected = checkpoint_cells ignored_code cp.cpAccounts cp.cpTransient cp.cpLogs` >>
  qabbrev_tac `actual = checkpoint_cells ignored_code (checkpoint_accounts am.accounts)
    (checkpoint_transient am.tStorage)
    (MAP (λe. (e.logger,e.topics,e.data)) am.logs)` >>
  `∀cells. OPTREL (λt sp. ∀n. checkpoint_index_lookup n t = lookup n sp)
    (checkpoint_native_index cells IndexEmpty) (checkpoint_index cells LN)` by
    (gen_tac >> irule checkpoint_native_index_rel >>
     simp[checkpoint_index_entries_def, checkpoint_index_lookup_def, lookup_def]) >>
  pop_assum (fn th => mp_tac (Q.SPEC `expected` th) >> mp_tac (Q.SPEC `actual` th)) >>
  Cases_on `checkpoint_native_index expected IndexEmpty` >>
  Cases_on `checkpoint_native_index actual IndexEmpty` >>
  Cases_on `checkpoint_index expected LN` >>
  Cases_on `checkpoint_index actual LN` >>
  simp[OPTREL_def] >> strip_tac >> strip_tac >>
  imp_res_tac checkpoint_native_first_difference_eq >> simp[]
QED

Definition compare_state_checkpoint_native_def:
  compare_state_checkpoint_native = compare_state_checkpoint_native_with_storage NONE
End

Theorem compare_state_checkpoint_native_eq:
  compare_state_checkpoint_native = compare_state_checkpoint
Proof
  simp[compare_state_checkpoint_native_def, compare_state_checkpoint_def,
       compare_state_checkpoint_native_with_storage_eq]
QED
