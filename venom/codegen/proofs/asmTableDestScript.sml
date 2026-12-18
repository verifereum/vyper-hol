Theory asmTableDest
Ancestors
  asmSymTable asmIR asmOptimizer symbolResolve finite_map list rich_list
  pair words byte

Theorem data_label_slots_mem_label:
  !p h k. MEM (header, off, l) (data_label_slots h k p) ==>
          MEM (AsmDataLabel l) p
Proof
  Induct_on `p` >> simp[data_label_slots_def] >>
  rpt gen_tac >> rename1 `data_label_slots _ _ (inst :: _)` >>
  Cases_on `inst` >>
  simp[data_label_slots_def] >> metis_tac[]
QED

Theorem sym_table_dest_same_slot:
  FILTER is_data_inst p = FILTER is_data_inst q ==>
  (sym_table_dest p env w = NONE /\ sym_table_dest q env w = NONE) \/
  ?h k l.
    MEM (h,k,l) (data_label_slots "" 0 (FILTER is_data_inst p)) /\
    h IN FDOM env /\ w2n w < 2 ** (8 * symbol_size) /\
    TAKE symbol_size (DROP k (env ' h)) =
      DROP (32 - symbol_size) (word_to_bytes w T) /\
    sym_table_dest p env w = INDEX_OF (AsmLabel l) p /\
    sym_table_dest q env w = INDEX_OF (AsmLabel l) q
Proof
  strip_tac >> simp[sym_table_dest_def] >>
  Cases_on `w2n w < 2 ** (8 * symbol_size)` >> simp[] >>
  Cases_on `FILTER (\(h,k,l). h IN FDOM env /\
      TAKE symbol_size (DROP k (env ' h)) =
        DROP (32 - symbol_size) (word_to_bytes w T))
      (data_label_slots "" 0 (FILTER is_data_inst q))` >- simp[] >>
  rename1 `FILTER _ _ = entry :: entries` >>
  PairCases_on `entry` >> simp[] >>
  rename1 `FILTER _ _ = (header,offset,label)::entries` >>
  qpat_assum `FILTER _ _ = _`
    (mp_tac o AP_TERM ``MEM (header:string, offset:num, label:string)``) >>
  simp[MEM_FILTER] >> metis_tac[]
QED

Theorem table_dest_member:
  sym_table_dest p env w = SOME pc ==>
  ?h k l.
    MEM (h,k,l) (data_label_slots "" 0 (FILTER is_data_inst p)) /\
    h IN FDOM env /\ INDEX_OF (AsmLabel l) p = SOME pc /\
    w2n w < 2 ** (8 * symbol_size) /\
    TAKE symbol_size (DROP k (env ' h)) =
      DROP (32 - symbol_size) (word_to_bytes w T)
Proof
  strip_tac >>
  mp_tac (Q.INST [`q` |-> `p`] sym_table_dest_same_slot) >>
  simp[] >> metis_tac[]
QED
