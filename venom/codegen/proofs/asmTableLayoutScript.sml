Theory asmTableLayout
Ancestors
  asmTableOffsets asmSymTable asmDataEnv asmToBytecodeProofs asmIR asmWf symbolResolve
  codegenRel codegenEncodingWf arithmetic list rich_list finite_map pred_set

Triviality data_label_slot_cons:
  (!name. inst <> AsmDataHeader name) ==>
  (MEM (h,k,l) (data_label_slots h0 k0 (FILTER is_data_inst (inst :: p))) <=>
   (inst = AsmDataLabel l /\ h = h0 /\ k = k0) \/
   MEM (h,k,l) (data_label_slots h0
     (k0 + (if is_data_inst inst then asm_inst_size inst else 0))
     (FILTER is_data_inst p)))
Proof
  Cases_on `inst` >> simp[data_label_slots_def, is_data_inst_def, asm_inst_size_def] >>
  metis_tac[]
QED

Triviality data_label_slot_split:
  !p h0 k0. MEM (h,k,l) (data_label_slots h0 k0 (FILTER is_data_inst p)) ==>
  (?pre post. p = pre ++ AsmDataLabel l :: post /\ h = h0 /\
              EVERY (\i. !name. i <> AsmDataHeader name) pre /\
              k = k0 + SUM (MAP asm_inst_size (FILTER is_data_inst pre))) \/
  (?pre middle post. p = pre ++ AsmDataHeader h :: (middle ++ AsmDataLabel l :: post) /\
                   k = SUM (MAP asm_inst_size (FILTER is_data_inst middle)))
Proof
  Induct >- simp[data_label_slots_def] >>
  qx_gen_tac `inst` >> rpt gen_tac >>
  Cases_on `?name. inst = AsmDataHeader name`
  >- (gvs[is_data_inst_def, data_label_slots_def] >>
      strip_tac >> first_x_assum drule >> strip_tac >> disj2_tac
      >- (qexistsl_tac [`[]`, `pre`, `post`] >> simp[]) >>
      qexistsl_tac [`AsmDataHeader name :: pre`, `middle`, `post`] >> simp[]) >>
  `!name. inst <> AsmDataHeader name` by metis_tac[] >>
  pop_assum (fn th => PURE_REWRITE_TAC [MATCH_MP data_label_slot_cons th] >>
                     assume_tac th) >>
  strip_tac
  >- (disj1_tac >> qexistsl_tac [`[]`, `p`] >> simp[]) >>
  first_x_assum drule >> strip_tac
  >- (disj1_tac >> qexistsl_tac [`inst :: pre`, `post`] >>
      Cases_on `is_data_inst inst` >> simp[] >> decide_tac) >>
  disj2_tac >> qexistsl_tac [`inst :: pre`, `middle`, `post`] >> simp[]
QED

Triviality pre_header_slot_impossible:
  (!i. i < LENGTH p /\ is_data_inst (EL i p) ==>
       ?j h. j <= i /\ EL j p = AsmDataHeader h) /\
  MEM (h,k,l) (data_label_slots "" 0 (FILTER is_data_inst p)) ==>
  ?pre middle post.
    p = pre ++ AsmDataHeader h :: (middle ++ AsmDataLabel l :: post) /\
    k = SUM (MAP asm_inst_size (FILTER is_data_inst middle))
Proof
  strip_tac >> drule data_label_slot_split >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac ACCEPT_TAC) >>
  `LENGTH pre < LENGTH p /\ EL (LENGTH pre) p = AsmDataLabel l` by
    (pure_rewrite_tac [GSYM APPEND_ASSOC, APPEND] >> simp[EL_APPEND2, LENGTH_APPEND]) >>
  `?j name. j <= LENGTH pre /\ EL j p = AsmDataHeader name` by
    metis_tac[is_data_inst_def] >>
  `j <> LENGTH pre` by (strip_tac >> gvs[]) >>
  `j < LENGTH pre` by decide_tac >>
  gvs[EL_APPEND1, EVERY_EL] >>
  first_x_assum (qspec_then `j` mp_tac) >> simp[]
QED

Theorem table_header_offset:
  asm_static_wf_tbl p /\ data_headers_distinct p /\
  p = pre ++ AsmDataHeader h :: rest ==>
  FLOOKUP (SND (compute_label_offsets p)) h = SOME (SUM (MAP asm_inst_size pre))
Proof
  strip_tac >>
  `!i. i < LENGTH rest ==> EL i rest <> AsmLabel h /\ EL i rest <> AsmDataHeader h` by
    (rpt strip_tac
     >- (`MEM (AsmLabel h) p /\ MEM (AsmDataHeader h) p` by
           (simp[MEM_APPEND] >> metis_tac[EL_MEM]) >>
         metis_tac[asm_static_wf_tbl_def])
     >- (fs[data_headers_distinct_def] >>
         first_x_assum (qspecl_then [`LENGTH pre`, `LENGTH pre + SUC i`, `h`] mp_tac) >>
         (pure_rewrite_tac [GSYM APPEND_ASSOC, APPEND] >> simp[EL_APPEND2, LENGTH_APPEND]))) >>
  `p = SNOC (AsmDataHeader h) pre ++ rest` by simp[SNOC_APPEND, APPEND_ASSOC] >>
  pop_assum (fn th => once_rewrite_tac [th]) >>
  simp[compute_label_offsets_append, compute_label_offsets_snoc,
       compute_label_offsets_bound, FLOOKUP_UPDATE] >>
  irule EQ_TRANS >> irule_at Any clo_preserves_label >>
  simp[FLOOKUP_UPDATE] >> metis_tac[]
QED

Triviality table_slot_index:
  asm_static_wf_tbl p /\ MEM (h,k,l) (data_label_slots "" 0 (FILTER is_data_inst p)) ==>
  ?pre middle post.
    p = pre ++ AsmDataHeader h :: (middle ++ AsmDataLabel l :: post) /\
    k = SUM (MAP asm_inst_size middle)
Proof
  strip_tac >>
  `?pre middle post.
    p = pre ++ AsmDataHeader h :: (middle ++ AsmDataLabel l :: post) /\
    k = SUM (MAP asm_inst_size (FILTER is_data_inst middle))` by
    (irule pre_header_slot_impossible >> fs[asm_static_wf_tbl_def]) >>
  `EL (LENGTH pre) p = AsmDataHeader h /\ LENGTH pre < LENGTH p` by
    (pure_rewrite_tac [GSYM APPEND_ASSOC, APPEND] >> simp[EL_APPEND2, LENGTH_APPEND]) >>
  `asm_data_at_end p` by fs[asm_static_wf_tbl_def] >>
  `!j. j >= LENGTH pre /\ j < LENGTH p ==> is_data_inst (EL j p)` by
    (qpat_x_assum `asm_data_at_end p` (mp_tac o REWRITE_RULE [asm_data_at_end_def]) >>
     disch_then (qspec_then `LENGTH pre` mp_tac) >> simp[]) >>
  `EVERY is_data_inst middle` by
    (simp[EVERY_EL] >> rpt strip_tac >>
     first_x_assum (qspec_then `SUC (LENGTH pre + n)` mp_tac) >>
     `SUC (n + LENGTH pre) - LENGTH pre = SUC n` by decide_tac >>
     pure_rewrite_tac [GSYM APPEND_ASSOC, APPEND] >>
     simp[EL_APPEND2, EL_APPEND1, LENGTH_APPEND]) >>
  `FILTER is_data_inst middle = middle` by simp[FILTER_EQ_ID] >>
  qexistsl_tac [`pre`, `middle`, `post`] >> fs[]
QED

Theorem asm_section_slice:
  asm_encoding_wf prog /\ prog = pre ++ section ++ post /\
  isPREFIX (assemble prog) own /\ off = SUM (MAP asm_inst_size pre) /\
  bytes = FLAT (MAP (encode_inst (SND (compute_label_offsets prog))) section) ==>
  off + LENGTH bytes <= LENGTH own /\
  TAKE (LENGTH bytes) (DROP off own) = bytes
Proof
  strip_tac >>
  qabbrev_tac `offsets = SND (compute_label_offsets prog)` >>
  qabbrev_tac `prefix = FLAT (MAP (encode_inst offsets) pre)` >>
  `!i. i < LENGTH pre ==>
       LENGTH (encode_inst offsets (EL i pre)) = asm_inst_size (EL i pre)` by
    (rpt strip_tac >> irule ewi_length >>
     `i < LENGTH prog /\ EL i prog = EL i pre` by
       (qpat_assum `prog = _` (fn th => REWRITE_TAC [th]) >> simp[EL_APPEND1]) >>
     drule_all asm_encoding_wf_el >> simp[Abbr `offsets`]) >>
  `LENGTH prefix = off` by
    (simp[Abbr `prefix`, LENGTH_FLAT, MAP_MAP_o] >>
     AP_TERM_TAC >> irule MAP_CONG >> simp[MEM_EL, PULL_EXISTS]) >>
  `assemble prog = FLAT (MAP (encode_inst offsets) prog)` by
    (Cases_on `compute_label_offsets prog` >> simp[assemble_def, Abbr `offsets`]) >>
  `assemble prog = prefix ++ bytes ++ FLAT (MAP (encode_inst offsets) post)` by
    (qpat_x_assum `assemble prog = FLAT _` SUBST1_TAC >>
     qpat_assum `prog = _` (fn th => ONCE_REWRITE_TAC [th]) >>
     simp[Abbr `prefix`, MAP_APPEND, FLAT_APPEND]) >>
  qpat_x_assum `isPREFIX _ _` (mp_tac o REWRITE_RULE [IS_PREFIX_APPEND]) >>
  disch_then (qx_choose_then `suffix` (fn th => PURE_REWRITE_TAC [th])) >>
  qpat_x_assum `assemble prog = FLAT _` kall_tac >>
  qpat_assum `assemble prog = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `LENGTH prefix = off` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, DROP_LENGTH_APPEND, TAKE_LENGTH_APPEND] >>
  simp[]
QED

Theorem asm_table_slot_bytes:
  asm_static_wf_tbl p /\ data_headers_distinct p /\ isPREFIX (assemble p) own /\
  MEM (h,k,l) (data_label_slots "" 0 (FILTER is_data_inst p)) ==>
  ?header off. MEM (AsmDataHeader h) p /\
    FLOOKUP (SND (compute_label_offsets p)) h = SOME header /\
    FLOOKUP (SND (compute_label_offsets p)) l = SOME off /\
    off < 2 ** (8 * symbol_size) /\
    TAKE symbol_size (DROP (header + k) own) =
      pad_bytes symbol_size (encode_num_bytes off)
Proof
  strip_tac >>
  drule_all_then strip_assume_tac table_slot_index >>
  drule_all_then assume_tac table_header_offset >>
  `MEM (AsmDataLabel l) p` by simp[MEM_APPEND] >>
  `MEM l (asmOptimizer$asm_label_refs p)` by
    metis_tac[asmOwnSpliceStepO2Theory.asm_data_label_refs] >>
  `l IN FDOM (SND (compute_label_offsets p))` by
    (simp_tac bool_ss [asmRelocDataEnvTheory.compute_label_offsets_domain,
                       GSPECIFICATION, pairTheory.PAIR_EQ] >>
     metis_tac[asm_static_wf_tbl_def]) >>
  `?off. FLOOKUP (SND (compute_label_offsets p)) l = SOME off` by
    simp[FLOOKUP_DEF] >>
  `asm_encoding_wf p` by fs[asm_static_wf_tbl_def] >>
  `off < 65536` by metis_tac[asmSymBridgeTheory.asm_encoding_wf_offset_bound] >>
  qexistsl_tac [`SUM (MAP asm_inst_size pre)`, `off`] >>
  simp[MEM_APPEND, symbol_size_def] >>
  `p = (pre ++ AsmDataHeader h :: middle) ++ AsmDataLabel l :: post` by
    simp[APPEND_ASSOC] >>
  qabbrev_tac `i = LENGTH (pre ++ AsmDataHeader h :: middle)` >>
  `i < LENGTH p /\ EL i p = AsmDataLabel l /\
    asm_pc_to_offset p i = SUM (MAP asm_inst_size pre) + k` by
    (qpat_assum `p = (pre ++ _ :: middle) ++ _`
       (fn th => pure_rewrite_tac [th]) >>
     simp[Abbr `i`, EL_APPEND2, asm_pc_to_offset_def,
          TAKE_LENGTH_APPEND, MAP_APPEND, SUM_APPEND, asm_inst_size_def]) >>
  drule_all_then assume_tac ewi_encode_at >>
  `LENGTH (pad_bytes symbol_size (encode_num_bytes off)) = symbol_size` by
    (irule asmParseProofsTheory.pad_bytes_length >>
     irule encode_num_bytes_length_le_symbol_size >> simp[]) >>
  `TAKE symbol_size (DROP (SUM (MAP asm_inst_size pre) + k) (assemble p)) =
    pad_bytes symbol_size (encode_num_bytes off)` by
    (qpat_x_assum `TAKE (asm_inst_size (EL i p)) _ = _` mp_tac >>
     qpat_assum `EL i p = _` (fn th => REWRITE_TAC [th]) >>
     qpat_assum `asm_pc_to_offset p i = _` (fn th => REWRITE_TAC [th]) >>
     qpat_assum `FLOOKUP _ l = SOME off`
       (fn th => simp_tac bool_ss [asm_inst_size_def, encode_inst_def, th,
                                  optionTheory.option_case_def])) >>
  `symbol_size <= LENGTH (DROP (SUM (MAP asm_inst_size pre) + k) (assemble p))` by
    (qpat_x_assum `TAKE _ _ = pad_bytes _ _` (mp_tac o AP_TERM ``LENGTH:byte list -> num``) >>
     simp[LENGTH_TAKE_EQ] >> decide_tac) >>
  fs[IS_PREFIX_APPEND] >>
  gvs[DROP_APPEND, TAKE_APPEND1, symbol_size_def]
QED

Theorem data_headers_distinct_cons:
  data_headers_distinct (i::p) <=>
    data_headers_distinct p /\ (!h. i = AsmDataHeader h ==> ~MEM i p)
Proof
  simp[data_headers_distinct_def] >> eq_tac
  >- (strip_tac >> conj_tac
      >- (MAP_EVERY qx_gen_tac [`left`, `right`, `name`] >> strip_tac >>
          first_x_assum (qspecl_then [`SUC left`, `SUC right`, `name`] mp_tac) >>
          simp[]) >>
      rpt strip_tac >> fs[MEM_EL] >>
      first_x_assum (qspecl_then [`0`, `SUC n`, `h`] mp_tac) >>
      simp[]) >>
  strip_tac >> MAP_EVERY qx_gen_tac [`left`, `right`, `name`] >>
  Cases_on `left` >> Cases_on `right` >>
  simp[] >> rpt strip_tac >> fs[MEM_EL] >> metis_tac[]
QED

Theorem data_headers_distinct_filter[local]:
  data_headers_distinct (FILTER is_data_inst p) <=> data_headers_distinct p
Proof
  Induct_on `p` >- simp[data_headers_distinct_def] >>
  Cases_on `h` >> fs[is_data_inst_def, data_headers_distinct_cons, MEM_FILTER]
QED

Theorem data_headers_distinct_data_eq:
  FILTER is_data_inst p' = FILTER is_data_inst p /\
  data_headers_distinct p ==> data_headers_distinct p'
Proof
  metis_tac[data_headers_distinct_filter]
QED
