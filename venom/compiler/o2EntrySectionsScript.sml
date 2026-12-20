Theory o2EntrySections
Ancestors
  o2DataLayout o2DataLabelRefs o2FinalDataLabelResolve codegenO2Layout
  codegenSymO2Mode codegen codegenAsmStaticWf codegenEncodingWf
  venomCompilerWf asmOptimizer asmOptO2Output asmIR asmSymTable
  asmTableLayout asmTableOffsets asmRelocDataEnv fnPlanPlaceRevertPostamble
  symbolResolve venomState venomInst
  finite_map words list rich_list arithmetic

Triviality distinct_symbols_data_headers:
  ALL_DISTINCT (FLAT (MAP asm_defined_symbols prog)) ==>
  data_headers_distinct prog
Proof
  Induct_on `prog` >- simp[data_headers_distinct_def] >>
  simp[Once data_headers_distinct_cons] >>
  Cases >> simp[asm_defined_symbols_def, asm_defined_symbols_mem]
QED

Triviality finalized_data_assembly:
  unit_labels_wf unit /\ unit_data_refs_ok unit /\
  codegen_assembly rpolicy unit = SOME prog /\
  fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' ==>
  asm_static_wf_tbl prog' /\ data_headers_distinct prog' /\
  data_refs_emitted unit prog' /\ SUM (MAP asm_inst_size prog') < 65536 /\
  ?code. prog' = code ++ data_segment_asm unit.cu_data_segment ++
                         [AsmDataHeader "code_end"]
Proof
  strip_tac >>
  drule_then strip_assume_tac codegen_assembly_checks >>
  drule_all_then assume_tac codegen_data_refs_emitted >>
  drule_then strip_assume_tac codegen_assembly_data_discipline >>
  `asm_static_wf_tbl prog` by metis_tac[asm_checks_static_wf_tbl] >>
  drule_all_then assume_tac accepted_finalizer_preserves_asm_static_wf_tbl >>
  `data_refs_emitted unit prog /\ ALL_DISTINCT (FLAT (MAP asm_defined_symbols prog))` by
    metis_tac[data_refs_emitted_def, asm_symbols_ok_distinct] >>
  drule_all_then strip_assume_tac accepted_finalizer_preserves_o2_entry_assembly >>
  drule_all_then assume_tac accepted_finalizer_size_le >>
  `SUM (MAP asm_inst_size prog) < 65536` by fs[asm_symbols_ok_def] >>
  `data_headers_distinct prog'` by metis_tac[distinct_symbols_data_headers] >>
  `SUM (MAP asm_inst_size prog') < 65536` by decide_tac >>
  simp[]
QED

Triviality o2_entry_final_offset:
  FLOOKUP lo l = SOME off /\
  s.vs_labels = (n2w o_f lo) /\ off < 65536 ==>
  FLOOKUP s.vs_labels l = SOME (n2w off) /\
  FLOOKUP (w2n o_f s.vs_labels) l = SOME off
Proof
  strip_tac >>
  `off < dimword(:256)` by
    (simp[dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >> decide_tac) >>
  simp[FLOOKUP_o_f, LESS_MOD]
QED

Theorem o2_entry_sections_laid_out:
  !unit rpolicy fin prog prog' s imm lo.
    unit_labels_wf unit /\ unit_data_refs_ok unit /\
    codegen_assembly rpolicy unit = SOME prog /\
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    s.vs_code = assemble prog' ++ imm /\
    (s.vs_labels = (n2w o_f lo) /\
     (!l. (MEM l (unit_data_label_refs unit) \/
           (?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l)) ==>
          FLOOKUP lo l = FLOOKUP (SND (compute_label_offsets prog')) l)) ==>
    EVERY (data_section_laid_out s) unit.cu_data_segment
Proof
  rpt gen_tac >> strip_tac >>
  drule_all_then strip_assume_tac finalized_data_assembly >>
  `!l off. FLOOKUP (SND (compute_label_offsets prog')) l = SOME off ==>
           off < 65536` by
    (rpt strip_tac >> drule (CONJUNCT2 (Q.SPEC `prog'` compute_label_offsets_bound)) >>
     decide_tac) >>
  PURE_REWRITE_TAC [EVERY_MEM, data_section_laid_out_def, LET_THM] >>
  qx_gen_tac `ds` >> strip_tac >>
  `?pre post. prog' = pre ++ data_section_asm ds ++ post` by
    (drule_then (qx_choosel_then [`earlier`, `later`] strip_assume_tac) (iffLR MEM_SPLIT) >>
     qexistsl_tac [`code ++ data_segment_asm earlier`,
                   `data_segment_asm later ++ [AsmDataHeader "code_end"]`] >>
     simp[data_segment_asm_def, MAP_APPEND, FLAT_APPEND, APPEND_ASSOC]) >>
  `FLOOKUP (SND (compute_label_offsets prog')) ds.ds_label =
   SOME (SUM (MAP asm_inst_size pre))` by
    (irule table_header_offset >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `TL (data_section_asm ds) ++ post` >>
     fs[data_section_asm_def, APPEND_ASSOC]) >>
  `FLOOKUP lo ds.ds_label = SOME (SUM (MAP asm_inst_size pre))` by metis_tac[] >>
  `!l. MEM (DataLabel l) ds.ds_items ==>
       ?off. FLOOKUP s.vs_labels l = SOME (n2w off) /\ off < 65536 /\
             FLOOKUP (w2n o_f s.vs_labels) l =
             FLOOKUP (SND (compute_label_offsets prog')) l` by
    (rpt strip_tac >>
     `MEM l (unit_data_label_refs unit)` by metis_tac[MEM_unit_data_label_refs] >>
     `MEM (AsmLabel l) prog'` by metis_tac[data_refs_emitted_def] >>
     `?off. FLOOKUP (SND (compute_label_offsets prog')) l = SOME off` by
       (Cases_on `INDEX_OF (AsmLabel l) prog'` >- fs[INDEX_OF_eq_NONE] >>
        drule_all_then strip_assume_tac asm_table_code_label >>
        goal_assum (drule_at Any)) >>
     `off < 65536` by metis_tac[] >>
     `FLOOKUP lo l = SOME off` by metis_tac[] >>
     drule_all o2_entry_final_offset >> metis_tac[]) >>
  `MAP (encode_inst (w2n o_f s.vs_labels)) (data_section_asm ds) =
   MAP (encode_inst (SND (compute_label_offsets prog'))) (data_section_asm ds)` by
    (simp_tac list_ss [data_section_asm_def, MAP_MAP_o, combinTheory.o_DEF, encode_inst_def] >>
     irule MAP_CONG >> simp_tac list_ss [] >>
     Cases >> simp_tac list_ss [data_item_case_def, encode_inst_def] >> strip_tac >>
     qpat_x_assum `!l. MEM (DataLabel l) _ ==> _` (drule_then strip_assume_tac) >>
     asm_rewrite_tac []) >>
  qexists_tac `n2w (SUM (MAP asm_inst_size pre))` >>
  `SUM (MAP asm_inst_size pre) < 65536` by metis_tac[] >>
  drule_all_then strip_assume_tac o2_entry_final_offset >>
  `65536 < dimword(:256)` by simp[dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac
  >- (rpt strip_tac >> qpat_x_assum `!l. MEM (DataLabel l) _ ==> _`
        (drule_then strip_assume_tac) >> goal_assum (drule_at Any) >>
      simp[LESS_MOD, symbol_size_def]) >>
  qpat_assum `MAP (encode_inst (w2n o_f s.vs_labels)) _ = _`
    (fn th => PURE_REWRITE_TAC [th]) >>
  `w2n (n2w (SUM (MAP asm_inst_size pre)) : 256 word) = SUM (MAP asm_inst_size pre)` by
    simp[LESS_MOD] >>
  pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  irule asm_section_slice >>
  qexistsl_tac [`post`, `pre`, `prog'`, `data_section_asm ds`] >>
  fs[asm_static_wf_tbl_def, IS_PREFIX_APPEND]
QED

Triviality section_header_in_assembly:
  prog = code ++ data_segment_asm unit.cu_data_segment ++ [AsmDataHeader "code_end"] /\
  MEM ds unit.cu_data_segment ==> MEM (AsmDataHeader ds.ds_label) prog
Proof
  strip_tac >>
  `MEM (AsmDataHeader ds.ds_label) (data_segment_asm unit.cu_data_segment)` by
    (irule data_segment_header_mem >> simp[EXISTS_MEM] >> metis_tac[]) >>
  simp[]
QED

Triviality lo_reloc_o2_data_offsets:
  unit_labels_wf unit /\ unit_data_refs_ok unit /\
  codegen_assembly rpolicy unit = SOME prog /\
  fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' ==>
  !l. (MEM l (unit_data_label_refs unit) \/
       (?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l)) ==>
      FLOOKUP (lo_reloc_o2 prog prog') l = FLOOKUP (SND (compute_label_offsets prog')) l
Proof
  strip_tac >> drule_all_then strip_assume_tac finalized_data_assembly >>
  qx_gen_tac `l` >> strip_tac >>
  `l IN FDOM (SND (compute_label_offsets prog'))` by
    (simp_tac (srw_ss()) [compute_label_offsets_domain] >>
     metis_tac[data_refs_emitted_def, section_header_in_assembly]) >>
  PURE_REWRITE_TAC [lo_reloc_o2_def, FLOOKUP_FUNION] >>
  simp[FLOOKUP_DEF]
QED

Triviality lo_reloc_section_offsets:
  codegen_assembly rpolicy unit = SOME prog /\ unit_data_label_refs unit = [] ==>
  !l. (MEM l (unit_data_label_refs unit) \/
       (?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l)) ==>
      FLOOKUP (lo_reloc prog prog') l = FLOOKUP (SND (compute_label_offsets prog')) l
Proof
  strip_tac >> drule_then strip_assume_tac codegen_assembly_checks >>
  simp[Excl "MEM_unit_data_label_refs"] >> rpt strip_tac >>
  `MEM (AsmDataHeader l) prog` by metis_tac[section_header_in_assembly] >>
  `~MEM (AsmLabel l) prog` by
    metis_tac[asm_symbols_ok_distinct, distinct_symbols_code_data_disjoint] >>
  gvs[lo_reloc_def, FLOOKUP_FUNION, FLOOKUP_DRESTRICT]
QED

Theorem o2_entry_sections_laid_out_reloc_o2:
  !unit rpolicy fin prog prog' s imm.
    unit_labels_wf unit /\ unit_data_refs_ok unit /\
    codegen_assembly rpolicy unit = SOME prog /\
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    s.vs_code = assemble prog' ++ imm /\
    s.vs_labels = (n2w o_f lo_reloc_o2 prog prog') ==>
    EVERY (data_section_laid_out s) unit.cu_data_segment
Proof
  metis_tac[o2_entry_sections_laid_out, lo_reloc_o2_data_offsets]
QED

Theorem o2_entry_sections_laid_out_reloc:
  !unit rpolicy fin prog prog' s imm.
    unit_labels_wf unit /\ unit_data_refs_ok unit /\
    codegen_assembly rpolicy unit = SOME prog /\
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    s.vs_code = assemble prog' ++ imm /\
    s.vs_labels = (n2w o_f lo_reloc prog prog') /\
    unit_data_label_refs unit = [] ==>
    EVERY (data_section_laid_out s) unit.cu_data_segment
Proof
  metis_tac[o2_entry_sections_laid_out, lo_reloc_section_offsets]
QED
