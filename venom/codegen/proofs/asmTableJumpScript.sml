Theory asmTableJump
Ancestors
  asmTableDest asmSymTable codegenSymO2Mode asmSpliceOwn asmIR asmSem asmWf
  asmToBytecodeProofs symbolResolve arithmetic finite_map list rich_list
  pair words vfmTypes byte cv_std divides indexedLists stackOpAsmSim
  symInstPiecesFacts codeJumpMap codegen venomCompilerTypes venomCompilerWf

Theorem table_word_bytes:
  n < 2 ** (8 * symbol_size) ==>
  DROP (32 - symbol_size) (word_to_bytes (n2w n : bytes32) T) =
    pad_bytes symbol_size (encode_num_bytes n)
Proof
  simp[symbol_size_def] >> strip_tac >>
  `n < dimword (:256)` by fs[dimword_def] >>
  `TAKE 2 (bytes_of_num 32 n) = [n2w n; n2w (n DIV 256)]` by
    (qspecl_then [`bytes_of_num 32 n`, `1`] mp_tac TAKE_EL_SNOC >>
     qspecl_then [`bytes_of_num 32 n`, `0`] mp_tac TAKE_EL_SNOC >>
     simp[SNOC_APPEND, EL_bytes_of_num]) >>
  simp[GSYM word_to_bytes_be_def, word_to_bytes_be_eq_bytes_of_num,
       w2n_n2w, LESS_MOD, DROP_REVERSE, BUTLASTN_TAKE_UNCOND] >>
  `encode_num_bytes_fuel 2 n = encode_num_bytes n` by
    (irule encode_num_bytes_fuel_eq >> simp[]) >>
  `n DIV 256 DIV 256 = 0` by simp[DIV_EQ_0, DIV_LT_X] >>
  qpat_x_assum `encode_num_bytes_fuel 2 n = _` (SUBST1_TAC o SYM) >>
  Cases_on `n = 0` >> Cases_on `n DIV 256 = 0` >>
  gvs[SRULE [] (Q.SPEC `1` (CONJUNCT2 encode_num_bytes_fuel_def)),
      SRULE [] (Q.SPEC `0` (CONJUNCT2 encode_num_bytes_fuel_def)),
      encode_num_bytes_fuel_def, pad_bytes_def] >> EVAL_TAC
QED

Theorem table_bytes_offset_inj:
  m < 2 ** (8 * symbol_size) /\ n < 2 ** (8 * symbol_size) /\
  pad_bytes symbol_size (encode_num_bytes m) =
    pad_bytes symbol_size (encode_num_bytes n) ==>
  m = n
Proof
  strip_tac >>
  qpat_x_assum `pad_bytes _ _ = _`
    (mp_tac o AP_TERM ``\bs. word_of_bytes F (0w:bytes32) (REVERSE bs)``) >>
  `m < dimword (:256) /\ n < dimword (:256)` by
    fs[symbol_size_def, dimword_def] >>
  simp[word_of_bytes_pad_encode_roundtrip, compute_divides, n2w_11, LESS_MOD]
QED

Theorem table_bytes_at_slot[local]:
  sym_table_lo_ok lo p env /\
  MEM (h,k,l) (data_label_slots "" 0 (FILTER is_data_inst p)) /\
  h IN FDOM env /\ FLOOKUP lo l = SOME off ==>
  off < 2 ** (8 * symbol_size) /\
  TAKE symbol_size (DROP k (env ' h)) =
    pad_bytes symbol_size (encode_num_bytes off)
Proof
  strip_tac >>
  qpat_x_assum `sym_table_lo_ok _ _ _` mp_tac >>
  simp[sym_table_lo_ok_def] >>
  disch_then (qspecl_then [`h`, `k`, `l`] mp_tac) >> simp[]
QED

Theorem matching_table_slot_label[local]:
  sym_table_lo_ok lo p env /\
  (!key. FLOOKUP lo key = SOME off ==> key = l) /\
  MEM (h',k',l') (data_label_slots "" 0 (FILTER is_data_inst p)) /\
  h' IN FDOM env /\
  off < 2 ** (8 * symbol_size) /\
  TAKE symbol_size (DROP k' (env ' h')) =
    pad_bytes symbol_size (encode_num_bytes off) ==>
  l' = l
Proof
  strip_tac >>
  qpat_x_assum `sym_table_lo_ok _ _ _` mp_tac >>
  simp[sym_table_lo_ok_def] >>
  disch_then (qspecl_then [`h'`, `k'`, `l'`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `off'` strip_assume_tac) >>
  `off' = off` by (irule table_bytes_offset_inj >> simp[]) >>
  metis_tac[]
QED

Theorem sym_table_dest_at_slot[local]:
  sym_table_lo_ok lo p env /\
  (!key. FLOOKUP lo key = SOME off ==> key = l) /\
  MEM (h,k,l) (data_label_slots "" 0 (FILTER is_data_inst p)) /\
  h IN FDOM env /\ FLOOKUP lo l = SOME off ==>
  sym_table_dest p env (n2w off) = INDEX_OF (AsmLabel l) p
Proof
  strip_tac >>
  drule_all_then strip_assume_tac table_bytes_at_slot >>
  `off < dimword (:256)` by fs[symbol_size_def, dimword_def] >>
  simp[sym_table_dest_def, w2n_n2w, LESS_MOD, table_word_bytes] >>
  qmatch_goalsub_abbrev_tac `list_CASE matches _ _` >>
  `MEM (h,k,l) matches` by simp[Abbr `matches`, MEM_FILTER] >>
  `?entry rest. matches = entry :: rest /\ MEM entry matches` by
    (Cases_on `matches` >> fs[]) >>
  PairCases_on `entry` >>
  rename1 `MEM (header, offset, target) matches` >>
  qpat_x_assum `MEM (header, offset, target) matches` mp_tac >>
  simp[Abbr `matches`, MEM_FILTER] >>
  strip_tac >>
  `target = l` by (irule matching_table_slot_label >> metis_tac[]) >>
  simp[]
QED

Theorem sym_table_jump_step:
  sym_table_lo_ok lo p env /\ MEM (AsmLabel l) p /\
  (!key. FLOOKUP lo key = SOME off ==> key = l) /\
  MEM (h,k,l) (data_label_slots "" 0 (FILTER is_data_inst p)) /\ h IN FDOM env /\
  FLOOKUP lo l = SOME off /\ ss.sym_stack = Val (n2w off) :: stk /\
  ss.sym_base.as_pc < LENGTH p /\ EL ss.sym_base.as_pc p = AsmOp "JUMP" ==>
  sym_steps_own_tbl p env own 1 ss =
    SymOK (ss with <| sym_base := ss.sym_base with
                         as_pc := THE (INDEX_OF (AsmLabel l) p);
                       sym_stack := stk |>)
Proof
  strip_tac >>
  drule_all_then assume_tac sym_table_dest_at_slot >>
  Cases_on `INDEX_OF (AsmLabel l) p` >>
  gvs[INDEX_OF_eq_NONE] >>
  rewrite_tac[ONE, sym_steps_own_tbl_def] >>
  simp[sym_step_own_tbl_def, sym_jump_tbl_def, sym_steps_own_tbl_def]
QED

Theorem offset_to_pc_fold_lookup[local]:
  !entries m.
    (!i label. MEM (i, AsmLabel label) entries /\
               FLOOKUP lo label = SOME off ==> i = pc) ==>
    FLOOKUP
      (FOLDL (\m (i, inst).
                case inst of
                  AsmLabel l =>
                    (case FLOOKUP lo l of SOME off => m |+ (off, i) | NONE => m)
                | _ => m) m entries) off =
    if EXISTS (\(i, inst). ?label. inst = AsmLabel label /\
                                   FLOOKUP lo label = SOME off) entries
    then SOME pc
    else FLOOKUP m off
Proof
  Induct >- simp[] >>
  rpt gen_tac >>
  rename1 `FOLDL _ _ (entry :: entries)` >>
  Cases_on `entry` >>
  rename1 `FOLDL _ _ ((i, inst) :: entries)` >>
  Cases_on `inst` >> simp[] >> strip_tac
  >~ [`FOLDL _ (option_CASE (FLOOKUP lo label) _ _) _`] >-
    (`(!j target. MEM (j, AsmLabel target) entries /\
                 FLOOKUP lo target = SOME off ==> j = pc)` by metis_tac[] >>
     qmatch_goalsub_abbrev_tac `FOLDL _ next entries` >>
     qpat_x_assum `!m. _ ==> FLOOKUP _ _ = _`
       (qspec_then `next` (fn ih =>
         qpat_x_assum `!j target. MEM _ _ /\ _ ==> _`
           (SUBST1_TAC o MP ih))) >>
     simp[Abbr `next`] >>
     Cases_on `FLOOKUP lo label` >> simp[FLOOKUP_UPDATE] >>
     rename1 `FLOOKUP lo label = SOME dest` >>
     Cases_on `dest = off` >> gvs[]) >>
  qpat_x_assum `!m. _ ==> FLOOKUP _ _ = _` irule >>
  first_assum ACCEPT_TAC
QED

Theorem offset_to_pc_with_label[local]:
  asm_labels_unique p /\ code_labels_agree_at ShapeO2 p lo /\
  INDEX_OF (AsmLabel l) p = SOME pc /\ FLOOKUP lo l = SOME off ==>
  FLOOKUP (offset_to_pc_with lo p) off = SOME pc
Proof
  strip_tac >>
  qabbrev_tac `entries = MAPi (\i inst. (i, inst)) p` >>
  `(!j label. MEM (j, AsmLabel label) entries /\
              FLOOKUP lo label = SOME off ==> j = pc)` by
    (simp[Abbr `entries`, MEM_MAPi] >>
     rpt strip_tac >>
     `MEM (AsmLabel l) p /\ MEM (AsmLabel label) p` by
       metis_tac[INDEX_OF_eq_SOME, EL_MEM] >>
     `l = label` by (fs[code_labels_agree_at_def, FLOOKUP_DEF] >> metis_tac[]) >>
     `INDEX_OF (AsmLabel label) p = SOME j` by
       (irule asm_unique_label_index >> metis_tac[]) >>
     gvs[]) >>
  `EXISTS (\(i, inst). ?label. inst = AsmLabel label /\
                             FLOOKUP lo label = SOME off) entries` by
    (simp[EXISTS_MEM] >>
     qexists_tac `(pc, AsmLabel l)` >>
     fs[Abbr `entries`, MEM_MAPi, INDEX_OF_eq_SOME] >>
     metis_tac[]) >>
  drule_then (qspec_then `FEMPTY` mp_tac) offset_to_pc_fold_lookup >>
  simp[Abbr `entries`, offset_to_pc_with_def]
QED

Theorem code_labels_agree_at_o2_jump_map_ok:
  asm_labels_unique p /\ code_labels_agree_at ShapeO2 p lo ==>
  code_jump_map_ok p lo (pc_map_at ShapeO2 p lo)
Proof
  strip_tac >> rw[code_jump_map_ok_def] >>
  `MEM (AsmLabel l) p` by metis_tac[EL_MEM] >>
  `?off. FLOOKUP lo l = SOME off /\ off < dimword (:256)` by
    fs[code_labels_agree_at_def] >>
  qexists_tac `off` >> simp[pc_map_at_def] >>
  irule offset_to_pc_with_label >>
  simp[] >> qexists_tac `l` >> simp[] >> irule asm_unique_label_index >> simp[]
QED

Theorem data_label_has_slot[local]:
  !p h k l. MEM (AsmDataLabel l) p ==>
    ?header off. MEM (header,off,l) (data_label_slots h k p)
Proof
  Induct_on `p` >> simp[] >> Cases_on `h` >>
  simp[data_label_slots_def] >> metis_tac[]
QED

Theorem djmp_listed_slot:
  codegen_assembly rpolicy unit = SOME prog /\ MEM l (unit_data_label_refs unit) ==>
  ?h k. MEM (h,k,l) (data_label_slots "" 0 (FILTER is_data_inst prog))
Proof
  strip_tac >> irule data_label_has_slot >> simp[MEM_FILTER, is_data_inst_def] >>
  `?section item. MEM section unit.cu_data_segment /\
    MEM item section.ds_items /\ MEM l (data_item_label_refs item)` by
    (qpat_x_assum `MEM l (unit_data_label_refs _)` mp_tac >>
     simp[unit_data_label_refs_def, data_section_label_refs_def, MEM_FLAT, MEM_MAP] >>
     metis_tac[]) >>
  `item = DataLabel l` by (Cases_on `item` >> fs[data_item_label_refs_def]) >>
  `MEM (AsmDataLabel l) (data_segment_asm unit.cu_data_segment)` by
    (simp[data_segment_asm_def, MEM_FLAT, MEM_MAP] >>
     qexists_tac `data_section_asm section` >> conj_tac >- metis_tac[] >>
     simp[data_section_asm_def, MEM_MAP] >>
     qexists_tac `DataLabel l` >> fs[]) >>
  qpat_x_assum `codegen_assembly _ _ = _` mp_tac >>
  simp[codegen_assembly_def, AllCaseEqs()] >> strip_tac >>
  gvs[MEM_APPEND]
QED

Theorem asm_table_jump_step:
  asm_static_wf_tbl p /\ code_labels_agree_at ShapeO2 p lo /\ MEM (AsmLabel l) p /\
  FLOOKUP lo l = SOME off /\ cs.as_stack = n2w off :: stk /\
  cs.as_pc < LENGTH p /\ EL cs.as_pc p = AsmOp "JUMP" /\ off < dimword (:256) ==>
  asm_steps lo (pc_map_at ShapeO2 p lo) p 1 cs =
    AsmOK (cs with <| as_stack := stk; as_pc := THE (INDEX_OF (AsmLabel l) p) |>)
Proof
  strip_tac >>
  `asm_labels_unique p` by fs[asm_static_wf_tbl_def] >>
  Cases_on `INDEX_OF (AsmLabel l) p` >> gvs[INDEX_OF_eq_NONE] >>
  drule_all_then assume_tac offset_to_pc_with_label >>
  rewrite_tac[ONE, asm_steps_def] >>
  simp[asm_steps_def, asm_step_jump, asm_jump_def,
       pc_map_at_def, w2n_n2w, LESS_MOD]
QED
