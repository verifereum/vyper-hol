Theory codegenO2Layout
Ancestors
  codegenSymO2Mode asmTableOffsets asmTableLayout asmSymTable asmWf symbolResolve
  asmRelocDataEnv asmSymBridge o2UnitShapeDefs finite_map list words

Theorem lo_reloc_o2_identity:
  lo_reloc_o2 prog prog = SND (compute_label_offsets prog)
Proof
  simp[fmap_eq_flookup, lo_reloc_o2_def, FLOOKUP_FUNION, FLOOKUP_o_f,
       FLOOKUP_DRESTRICT] >>
  gen_tac >> Cases_on `FLOOKUP (SND (compute_label_offsets prog)) x` >> simp[]
QED

Triviality code_label_lookup:
  asm_static_wf_tbl p /\ MEM (AsmLabel l) p ==>
  ?off pc. FLOOKUP (SND (compute_label_offsets p)) l = SOME off /\ off < 65536 /\
           FLOOKUP (build_offset_to_pc p) off = SOME pc /\ EL pc p = AsmLabel l
Proof
  strip_tac >>
  Cases_on `INDEX_OF (AsmLabel l) p` >- fs[INDEX_OF_eq_NONE] >>
  drule_all asm_table_code_label >> metis_tac[INDEX_OF_eq_SOME]
QED

Triviality relocated_code_label_lookup:
  asm_static_wf_tbl prog' /\
  FILTER is_data_inst prog' = FILTER is_data_inst prog /\
  MEM (AsmLabel l) prog /\ ~MEM (AsmDataHeader l) prog /\
  FLOOKUP (SND (compute_label_offsets prog)) l = SOME off ==>
  FLOOKUP (lo_reloc_o2 prog prog') l =
    if MEM (AsmLabel l) prog' then FLOOKUP (SND (compute_label_offsets prog')) l
    else SOME (off + 65536)
Proof
  strip_tac >>
  `MEM (AsmDataHeader l) (FILTER is_data_inst prog') <=>
    MEM (AsmDataHeader l) (FILTER is_data_inst prog)` by simp[] >>
  `~MEM (AsmDataHeader l) prog'` by fs[MEM_FILTER, is_data_inst_def] >>
  Cases_on `MEM (AsmLabel l) prog'`
  >- (`?off pc. FLOOKUP (SND (compute_label_offsets prog')) l = SOME off /\
                off < 65536 /\ FLOOKUP (build_offset_to_pc prog') off = SOME pc /\
                EL pc prog' = AsmLabel l` by (irule code_label_lookup >> simp[]) >>
      simp[lo_reloc_o2_def, FLOOKUP_FUNION]) >>
  `FLOOKUP (SND (compute_label_offsets prog')) l = NONE` by
    simp[FLOOKUP_DEF, compute_label_offsets_domain] >>
  simp[lo_reloc_o2_def, FLOOKUP_FUNION, FLOOKUP_o_f, FLOOKUP_DRESTRICT]
QED

Triviality relocated_code_label_cases:
  asm_static_wf_tbl prog /\ asm_static_wf_tbl prog' /\
  FILTER is_data_inst prog' = FILTER is_data_inst prog /\ MEM (AsmLabel l) prog ==>
  ?off pc. off < 65536 /\
    if MEM (AsmLabel l) prog' then
      FLOOKUP (lo_reloc_o2 prog prog') l = SOME off /\
      FLOOKUP (build_offset_to_pc prog') off = SOME pc /\ EL pc prog' = AsmLabel l
    else
      FLOOKUP (lo_reloc_o2 prog prog') l = SOME (off + 65536) /\
      FLOOKUP (build_offset_to_pc prog) off = SOME pc /\ EL pc prog = AsmLabel l
Proof
  strip_tac >>
  `~MEM (AsmDataHeader l) prog` by metis_tac[asm_static_wf_tbl_def] >>
  drule_all_then strip_assume_tac (Q.INST [`p` |-> `prog`] code_label_lookup) >>
  drule_all_then assume_tac relocated_code_label_lookup >>
  Cases_on `MEM (AsmLabel l) prog'` >> fs[] >>
  drule_all (Q.INST [`p` |-> `prog'`] code_label_lookup) >> metis_tac[]
QED

Theorem code_labels_agree_lo_reloc_o2:
  asm_static_wf_tbl prog /\ asm_static_wf_tbl prog' /\
  FILTER is_data_inst prog' = FILTER is_data_inst prog /\
  (!l. MEM (AsmLabel l) prog' ==> MEM (AsmLabel l) prog) /\
  SUM (MAP asm_inst_size prog) < 65536 /\
  SUM (MAP asm_inst_size prog') < 65536 ==>
  code_labels_agree_at ShapeO2 prog (lo_reloc_o2 prog prog')
Proof
  strip_tac >> simp[code_labels_agree_at_def] >> conj_tac
  >- (rpt strip_tac >> drule_all_then strip_assume_tac relocated_code_label_cases >>
      Cases_on `MEM (AsmLabel l) prog'` >>
      fs[dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >>
      goal_assum (drule_at Any) >> decide_tac) >>
  rpt strip_tac >>
  `!name. MEM (AsmLabel name) prog ==> ?off pc. off < 65536 /\
    if MEM (AsmLabel name) prog' then
      FLOOKUP (lo_reloc_o2 prog prog') name = SOME off /\
      FLOOKUP (build_offset_to_pc prog') off = SOME pc /\ EL pc prog' = AsmLabel name
    else
      FLOOKUP (lo_reloc_o2 prog prog') name = SOME (off + 65536) /\
      FLOOKUP (build_offset_to_pc prog) off = SOME pc /\ EL pc prog = AsmLabel name` by
    (rpt strip_tac >> irule relocated_code_label_cases >> simp[]) >>
  pop_assum (fn th =>
    MAP_EVERY (fn q => qspec_then q mp_tac th) [`l`, `m`]) >>
  simp[] >> rpt strip_tac >>
  Cases_on `MEM (AsmLabel l) prog'` >> Cases_on `MEM (AsmLabel m) prog'` >>
  gvs[FLOOKUP_DEF] >> decide_tac
QED

Theorem sym_table_lo_ok_reloc_o2:
  asm_static_wf_tbl prog /\ asm_static_wf_tbl prog' /\
  data_headers_distinct prog /\
  FILTER is_data_inst prog' = FILTER is_data_inst prog /\
  asm_data_env_lo_ok (lo_reloc_o2 prog prog') prog env own /\
  isPREFIX (assemble prog') own ==>
  sym_table_lo_ok (lo_reloc_o2 prog prog') prog env
Proof
  strip_tac >>
  `data_headers_distinct prog'` by
    metis_tac[data_headers_distinct_data_eq] >>
  simp[sym_table_lo_ok_def] >> rpt strip_tac >>
  `MEM (h,k,l) (data_label_slots "" 0 (FILTER is_data_inst prog'))` by simp[] >>
  drule_all_then strip_assume_tac (Q.INST [`p` |-> `prog'`] asm_table_slot_bytes) >>
  `MEM (AsmDataHeader h) prog` by
    (qpat_x_assum `FILTER _ prog' = _` (mp_tac o AP_TERM ``MEM (AsmDataHeader h)``) >>
     fs[MEM_FILTER, is_data_inst_def]) >>
  qexists_tac `off` >>
  fs[asm_data_env_lo_ok_def] >>
  first_x_assum drule >> rw[lo_reloc_o2_def, FLOOKUP_FUNION] >>
  fs[rich_listTheory.DROP_DROP_T, arithmeticTheory.ADD_COMM]
QED
