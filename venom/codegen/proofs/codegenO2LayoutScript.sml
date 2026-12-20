Theory codegenO2Layout
Ancestors
  codegenSymO2Mode codegenSymRel asmTableOffsets asmTableLayout asmSymTable
  asmWf symbolResolve asmTableJump fnPlanPlaceDfsBlock
  asmRelocDataEnv asmSymBridge o2UnitShapeDefs finite_map list words
  asmOptO2Output asmOptimizer asmIR codegen codegenAsmProgOk venomCompilerWf

Theorem lo_reloc_o2_identity:
  lo_reloc_o2 prog prog = SND (compute_label_offsets prog)
Proof
  simp[fmap_eq_flookup, lo_reloc_o2_def, FLOOKUP_FUNION, FLOOKUP_o_f,
       FLOOKUP_DRESTRICT] >>
  qx_gen_tac `label` >>
  Cases_on `FLOOKUP (SND (compute_label_offsets prog)) label` >> simp[]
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
  >- (`?off. FLOOKUP (SND (compute_label_offsets prog')) l = SOME off` by
        simp[FLOOKUP_DEF, compute_label_offsets_domain] >>
      simp[lo_reloc_o2_def, FLOOKUP_FUNION]) >>
  `FLOOKUP (SND (compute_label_offsets prog')) l = NONE` by
    simp[FLOOKUP_DEF, compute_label_offsets_domain] >>
  simp[lo_reloc_o2_def, FLOOKUP_FUNION, FLOOKUP_o_f, FLOOKUP_DRESTRICT]
QED

Theorem relocated_code_label_cases:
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
  mp_tac relocated_code_label_cases >>
  mp_tac (Q.INST [`l` |-> `m`] relocated_code_label_cases) >>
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

Triviality codegen_assembly_data_headers_distinct:
  codegen_assembly rpolicy unit = SOME prog ==> data_headers_distinct prog
Proof
  `!p. ALL_DISTINCT (FLAT (MAP asm_defined_symbols p)) ==>
      data_headers_distinct p` suffices_by
    (metis_tac[asm_symbols_ok_distinct, codegen_assembly_symbols_ok]) >>
  Induct >> simp[data_headers_distinct_def] >>
  qx_gen_tac `ai` >> Cases_on `ai` >> simp[asm_defined_symbols_def, ALL_DISTINCT_APPEND] >>
  strip_tac >> MAP_EVERY qx_gen_tac [`i`, `j`, `name`] >>
  Cases_on `i` >> Cases_on `j` >> simp[] >> rpt strip_tac >> gvs[] >>
  TRY (`MEM (EL n p) p` by simp[EL_MEM] >>
    qpat_x_assum `~MEM name (FLAT (MAP asm_defined_symbols p))` mp_tac >>
    simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
    qexists_tac `EL n p` >> simp[asm_defined_symbols_def] >> NO_TAC) >>
  qpat_x_assum `data_headers_distinct p` (mp_tac o REWRITE_RULE [data_headers_distinct_def]) >>
  metis_tac[]
QED

Theorem djmp_listed_slot_in_env:
  codegen_assembly rpolicy unit = SOME prog /\ asm_static_wf_tbl prog /\
  MEM l (unit_data_label_refs unit) /\
  (!h. MEM (AsmDataHeader h) prog ==> h IN FDOM env) ==>
  ?h k. MEM (h,k,l) (data_label_slots "" 0 (FILTER is_data_inst prog)) /\
        h IN FDOM env
Proof
  strip_tac >> drule_all_then strip_assume_tac djmp_listed_slot >>
  drule_then assume_tac codegen_assembly_data_headers_distinct >>
  `isPREFIX (assemble prog) (assemble prog)` by simp[rich_listTheory.IS_PREFIX_REFL] >>
  drule_all_then strip_assume_tac (Q.INST [`own` |-> `assemble prog`] asm_table_slot_bytes) >>
  qexistsl_tac [`h`, `k`] >> simp[]
QED

Definition data_refs_emitted_def:
  data_refs_emitted unit prog <=>
    !l. MEM l (unit_data_label_refs unit) ==> MEM (AsmLabel l) prog
End

Triviality mem_data_segment_label:
  MEM l (unit_data_label_refs unit) ==>
  MEM (AsmDataLabel l) (data_segment_asm unit.cu_data_segment)
Proof
  simp[data_segment_asm_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> goal_assum (drule_at Any) >>
  simp[data_section_asm_def, MEM_MAP, PULL_EXISTS] >>
  qexists_tac `DataLabel l` >> simp[]
QED

Triviality data_segment_header:
  ?hdr data. data_segment_asm segs ++ [AsmDataHeader "code_end"] =
             AsmDataHeader hdr :: data /\ EVERY is_data_inst data
Proof
  mp_tac (Q.SPEC `segs` (GEN_ALL data_suffix_all_data)) >>
  Cases_on `segs` >>
  simp[data_segment_asm_def, data_section_asm_def]
QED

Theorem accepted_finalizer_preserves_asm_static_wf_tbl:
  fin IN accepted_finalizers /\ fin rp p = SOME q /\ asm_static_wf_tbl p ==>
  asm_static_wf_tbl q
Proof
  strip_tac >>
  drule_all_then (match_mp_tac o CONJUNCT1) accepted_finalizer_assembly_facts >>
  simp[]
QED

Theorem accepted_finalizer_preserves_o2_entry_assembly:
  fin IN accepted_finalizers /\ fin rpolicy p = SOME q /\
  p = pre ++ data_segment_asm unit.cu_data_segment ++ [AsmDataHeader "code_end"] /\
  EVERY (\i. ~is_data_inst i) pre /\
  ALL_DISTINCT (FLAT (MAP asm_defined_symbols p)) /\
  data_refs_emitted unit p ==>
  (?code. q = code ++ data_segment_asm unit.cu_data_segment ++
                    [AsmDataHeader "code_end"] /\
          EVERY (\i. ~is_data_inst i) code) /\
  ALL_DISTINCT (FLAT (MAP asm_defined_symbols q)) /\
  data_refs_emitted unit q
Proof
  strip_tac >>
  drule_all accepted_finalizer_assembly_facts >> strip_tac >>
  qspec_then `unit.cu_data_segment` strip_assume_tac (GEN_ALL data_segment_header) >>
  `?code. q = code ++ data_segment_asm unit.cu_data_segment ++
                    [AsmDataHeader "code_end"] /\
          EVERY (\i. ~is_data_inst i) code` by
    (qpat_assum `!prefix head tail. _ /\ _ /\ EVERY is_data_inst tail ==> _`
       (qspecl_then [`pre`, `hdr`, `data`] mp_tac) >>
     asm_simp_tac bool_ss [GSYM APPEND_ASSOC]) >>
  conj_tac >- (qexists_tac `code` >> asm_rewrite_tac[]) >>
  conj_tac >- metis_tac[] >>
  qpat_x_assum `data_refs_emitted unit p` mp_tac >>
  PURE_REWRITE_TAC [data_refs_emitted_def] >> rpt strip_tac >>
  `MEM (AsmDataLabel l) q` by
    (drule mem_data_segment_label >> simp[MEM_APPEND]) >>
  qpat_assum `!label. MEM (AsmDataLabel label) q ==> _`
    (qspec_then `l` mp_tac) >> asm_rewrite_tac[] >>
  metis_tac[]
QED
