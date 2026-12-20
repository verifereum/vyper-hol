Theory o2FinalDataLabelResolve
Ancestors
  o2DataLabelRefs codegenSymO2Mode codegen venomCompilerWf asmOptimizer
  codegenAsmProgOk codegenAsmStaticWf codegenEncodingWf asmTargetSafety
  asmIR asmWf asmSymTable asmRelocDataEnv symbolResolve codegenO2Layout
  asmOptO2Output asmToBytecodeProofs asmEncodeParse codegenRel
  staticAbortOptPruneUnreachableLayout o2DataLayoutProofs venomExecSemantics
  finite_map words list arithmetic pair

Theorem codegen_assembly_checks:
  codegen_assembly rpolicy unit = SOME prog ==>
  asm_symbols_ok prog /\ assembly_target_safe rpolicy.rpol_target prog /\
  ?code. prog = code ++ data_segment_asm unit.cu_data_segment ++
                       [AsmDataHeader "code_end"] /\
         EVERY (\i. ~is_data_inst i) code
Proof
  simp[codegen_assembly_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  metis_tac[execute_plan_no_data]
QED

Triviality asm_push_ofst_lookup:
  asm_push_ofst_ok prog /\ MEM (AsmPushOfst l d) prog ==>
  ?off. FLOOKUP (SND (compute_label_offsets prog)) l = SOME off /\
        off + d < 65536
Proof
  strip_tac >>
  `EXISTS (\i. case i of AsmPushOfst _ _ => T | _ => F) prog` by
    (simp[EXISTS_MEM] >> goal_assum (drule_at Any) >> simp[]) >>
  fs[asm_push_ofst_ok_def, EVERY_MEM] >>
  first_x_assum (qspec_then `AsmPushOfst l d` mp_tac) >>
  Cases_on `FLOOKUP (SND (compute_label_offsets prog)) l` >> simp[]
QED

Triviality asm_checks_encoding_wf:
  asm_symbols_ok prog /\ assembly_target_safe caps prog ==> asm_encoding_wf prog
Proof
  strip_tac >>
  `!l off. FLOOKUP (SND (compute_label_offsets prog)) l = SOME off ==>
           off < 65536` by
    (mp_tac (Q.SPEC `prog` compute_label_offsets_bound) >>
     fs[asm_symbols_ok_def] >> rpt strip_tac >> res_tac >> decide_tac) >>
  `asm_push_ofst_ok prog` by fs[asm_symbols_ok_def] >>
  gvs[asm_encoding_wf_def, pairTheory.UNCURRY] >>
  rpt conj_tac >> rpt strip_tac
  >- (fs[assembly_target_safe_def, EVERY_EL] >> res_tac >>
      gvs[asm_inst_target_safe_def, asm_opcode_target_supported_def])
  >- metis_tac[encode_num_bytes_length_le_symbol_size]
  >- (irule encode_num_bytes_length_le_symbol_size >>
      rename1 `EL i prog = AsmPushOfst lbl d` >>
      `MEM (AsmPushOfst lbl d) prog` by metis_tac[EL_MEM] >>
      drule_all asm_push_ofst_lookup >> simp[])
  >> rename1 `EL i prog = AsmPush bytes` >>
  qpat_x_assum `assembly_target_safe caps prog` mp_tac >>
  simp[assembly_target_safe_def, EVERY_EL] >>
  disch_then (qspec_then `i` mp_tac) >> Cases_on `bytes` >>
  gvs[asm_inst_target_safe_def]
QED

Theorem codegen_data_refs_emitted:
  unit_labels_wf unit /\ unit_data_refs_ok unit /\ asm_symbols_ok prog /\
  prog = code ++ data_segment_asm unit.cu_data_segment ++
                 [AsmDataHeader "code_end"] /\ EVERY (\i. ~is_data_inst i) code ==>
  data_refs_emitted unit prog
Proof
  simp[data_refs_emitted_def] >> rpt strip_tac >>
  `!l. ~MEM (AsmDataHeader l) code` by
    (fs[EVERY_MEM] >> metis_tac[is_data_inst_def]) >>
  `!item l. (AsmDataLabel l = (case item of DataBytes bs => AsmDataItem bs
                                         | DataLabel x => AsmDataLabel x) <=>
             DataLabel l = item) /\
            AsmDataHeader l <> (case item of DataBytes bs => AsmDataItem bs
                                          | DataLabel x => AsmDataLabel x)` by
    (Cases >> simp[]) >>
  `MEM (AsmDataLabel l) prog` by
    (asm_simp_tac list_ss [MEM_APPEND, data_segment_asm_def, data_section_asm_def,
                           MEM_FLAT, MEM_MAP, PULL_EXISTS, asm_inst_distinct] >>
     disj2_tac >> qexists_tac `section` >> simp[]) >>
  `MEM l (unit_label_namespace unit)` by
    (fs[unit_labels_wf_def, unit_data_labels_consistent_def, EVERY_MEM] >>
     metis_tac[]) >>
  `~MEM (AsmDataHeader l) prog` by
    (asm_simp_tac list_ss [MEM_APPEND, data_segment_asm_def, data_section_asm_def,
                          MEM_FLAT, MEM_MAP, PULL_EXISTS, asm_inst_distinct] >>
     gvs[unit_data_refs_ok_def] >> metis_tac[]) >>
  `asm_data_refs_defined prog` by fs[asm_symbols_ok_def] >>
  fs[asm_data_refs_defined_def, EVERY_MEM] >>
  first_x_assum (qspec_then `AsmDataLabel l` mp_tac) >>
  simp[asm_defined_symbols_mem]
QED

Theorem asm_checks_static_wf_tbl:
  asm_symbols_ok prog /\ assembly_target_safe caps prog /\
  asm_data_at_end prog /\
  (!i. i < LENGTH prog /\ is_data_inst (EL i prog) ==>
       ?j l. j <= i /\ EL j prog = AsmDataHeader l) ==>
  asm_static_wf_tbl prog
Proof
  strip_tac >>
  `asm_encoding_wf prog` by metis_tac[asm_checks_encoding_wf] >>
  `ALL_DISTINCT (FLAT (MAP asm_defined_symbols prog))` by
    metis_tac[asm_symbols_ok_distinct] >>
  simp[asm_static_wf_tbl_def, distinct_symbols_labels_unique,
       distinct_symbols_code_data_disjoint] >>
  `asm_push_labels_defined prog /\ asm_push_ofst_ok prog /\ asm_data_refs_defined prog` by
    fs[asm_symbols_ok_def] >>
  simp[asm_label_refs_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `MEM inst prog` >> Cases_on `inst` >> gvs[]
  >- (qpat_x_assum `asm_push_labels_defined prog` mp_tac >>
      simp[asm_push_labels_defined_def, EVERY_MEM, asm_defined_symbols_mem] >>
      disch_then (qspec_then `AsmPushLabel l` mp_tac) >> simp[])
  >- (rename1 `MEM (AsmPushOfst l d) prog` >>
      drule_all asm_push_ofst_lookup >>
      simp[FLOOKUP_DEF, compute_label_offsets_domain, AllCaseEqs()]) >>
  qpat_x_assum `asm_data_refs_defined prog` mp_tac >>
  simp[asm_data_refs_defined_def, EVERY_MEM, asm_defined_symbols_mem] >>
  disch_then (qspec_then `AsmDataLabel l` mp_tac) >> simp[]
QED

Triviality lo_reloc_o2_live_lookup:
  FLOOKUP (lo_reloc_o2 p q) l = SOME off /\ off < 65536 ==>
  FLOOKUP (SND (compute_label_offsets q)) l = SOME off
Proof
  Cases_on `FLOOKUP (SND (compute_label_offsets q)) l` >>
  simp[lo_reloc_o2_def, FLOOKUP_FUNION, FLOOKUP_o_f, FLOOKUP_DRESTRICT] >>
  Cases_on `MEM (AsmLabel l) p` >> simp[] >>
  Cases_on `FLOOKUP (SND (compute_label_offsets p)) l` >> simp[] >> decide_tac
QED

Triviality lo_reloc_o2_lookup_bound:
  SUM (MAP symbolResolve$asm_inst_size p) < 65536 /\
  SUM (MAP symbolResolve$asm_inst_size q) < 65536 /\
  FLOOKUP (lo_reloc_o2 p q) l = SOME off ==> off < 131072
Proof
  Cases_on `FLOOKUP (SND (compute_label_offsets q)) l` >>
  simp[lo_reloc_o2_def, FLOOKUP_FUNION, FLOOKUP_o_f, FLOOKUP_DRESTRICT]
  >- (Cases_on `MEM (AsmLabel l) p` >> simp[] >>
      Cases_on `FLOOKUP (SND (compute_label_offsets p)) l` >> simp[] >>
      rpt strip_tac >> drule (CONJUNCT2 (Q.SPEC `p` compute_label_offsets_bound)) >>
      decide_tac) >>
  strip_tac >> drule (CONJUNCT2 (Q.SPEC `q` compute_label_offsets_bound)) >>
  decide_tac
QED

Triviality retained_code_label_unique:
  asm_static_wf_tbl p /\ asm_static_wf_tbl q /\
  FILTER is_data_inst q = FILTER is_data_inst p /\
  MEM (AsmLabel l) p /\ MEM (AsmLabel l) q ==>
  ?off. off < 65536 /\ FLOOKUP (lo_reloc_o2 p q) l = SOME off /\
        !k. FLOOKUP (lo_reloc_o2 p q) k = SOME off ==> k = l
Proof
  strip_tac >> drule_all relocated_code_label_cases >>
  simp[] >> disch_then (qx_choosel_then [`off`, `pc`] strip_assume_tac) >>
  qexists_tac `off` >> simp[] >> rpt strip_tac >>
  drule_all lo_reloc_o2_live_lookup >> strip_tac >>
  qpat_x_assum `FLOOKUP (SND (compute_label_offsets q)) k = SOME off`
    (strip_assume_tac o MATCH_MP label_lookup_written_at)
  >- (drule_all offset_to_pc_inverse_proof >> simp[] >> strip_tac >> gvs[]) >>
  drule offset_to_pc_reverse >> strip_tac >>
  `asm_data_at_end q` by fs[asm_static_wf_tbl_def] >>
  rename1 `EL j q = AsmDataHeader k` >>
  `pc < j` by
    (spose_not_then assume_tac >>
     qpat_x_assum `asm_data_at_end q`
       (qspec_then `j` mp_tac o REWRITE_RULE [asm_data_at_end_def]) >>
     simp[] >> qexists_tac `pc` >>
     fs[is_data_inst_def, NOT_LESS]) >>
  `asm_pc_to_offset q (SUC pc) <= asm_pc_to_offset q j` by
    (irule asm_pc_to_offset_weak_mono >> decide_tac) >>
  `asm_pc_to_offset q (SUC pc) = off + 1` by
    simp[asm_pc_to_offset_suc, asm_inst_size_def] >>
  fs[]
QED

Triviality word_offset_lookup:
  off < dimword(:256) /\
  (!v. FLOOKUP offsets k = SOME v ==> v < dimword(:256)) ==>
  (FLOOKUP ((n2w : num -> 256 word) o_f offsets) k = SOME (n2w off) <=>
   FLOOKUP offsets k = SOME off)
Proof
  Cases_on `FLOOKUP offsets k` >> simp[FLOOKUP_o_f, LESS_MOD]
QED

Theorem o2_final_data_label_resolve:
  !unit rpolicy fin prog prog' labels.
    unit_labels_wf unit /\ unit_data_refs_ok unit /\
    codegen_assembly rpolicy unit = SOME prog /\
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    labels = (n2w o_f lo_reloc_o2 prog prog') ==>
    !l. MEM l (unit_data_label_refs unit) ==>
        ?a. FLOOKUP labels l = SOME a /\
            resolve_label_addr labels a = SOME l
Proof
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac codegen_assembly_checks >>
  drule_all_then assume_tac codegen_data_refs_emitted >>
  drule_then strip_assume_tac codegen_assembly_data_discipline >>
  `asm_static_wf_tbl prog` by metis_tac[asm_checks_static_wf_tbl] >>
  `asm_static_wf_tbl prog'` by metis_tac[accepted_finalizer_preserves_asm_static_wf_tbl] >>
  `data_refs_emitted unit prog /\ ALL_DISTINCT (FLAT (MAP asm_defined_symbols prog))` by
    metis_tac[data_refs_emitted_def, asm_symbols_ok_distinct] >>
  drule_all_then strip_assume_tac accepted_finalizer_preserves_o2_entry_assembly >>
  `FILTER is_data_inst prog' = FILTER is_data_inst prog` by
    (simp[FILTER_APPEND_DISTRIB] >>
     rename1 `FILTER is_data_inst code' = FILTER is_data_inst code` >>
     `FILTER is_data_inst code' = [] /\ FILTER is_data_inst code = []` by
       fs[FILTER_EQ_NIL, EVERY_MEM] >>
     simp[]) >>
  `SUM (MAP symbolResolve$asm_inst_size prog) < 65536` by fs[asm_symbols_ok_def] >>
  `SUM (MAP symbolResolve$asm_inst_size prog') < 65536` by
    (drule_all accepted_finalizer_size_le >> decide_tac) >>
  qx_gen_tac `l` >> strip_tac >>
  `MEM (AsmLabel l) prog /\ MEM (AsmLabel l) prog'` by
    metis_tac[data_refs_emitted_def] >>
  drule_all_then strip_assume_tac retained_code_label_unique >>
  rename1 `FLOOKUP (lo_reloc_o2 prog prog') l = SOME off` >>
  `131072 < dimword(:256)` by
    simp[dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >>
  `!k. FLOOKUP labels k = SOME (n2w off) <=>
       FLOOKUP (lo_reloc_o2 prog prog') k = SOME off` by
    (qx_gen_tac `k` >> qpat_assum `labels = _` (fn th => ONCE_REWRITE_TAC [th]) >>
     irule word_offset_lookup >> conj_tac
     >- (rpt strip_tac >> drule_all lo_reloc_o2_lookup_bound >> decide_tac) >>
     decide_tac) >>
  qexists_tac `n2w off` >> conj_tac >- asm_simp_tac bool_ss [] >>
  irule resolve_label_addr_unique_lookup >> qx_gen_tac `k` >>
  qpat_assum `!k. FLOOKUP labels k = SOME (n2w off) <=> _`
    (fn th => ONCE_REWRITE_TAC [th]) >>
  EQ_TAC >- first_assum MATCH_ACCEPT_TAC >>
  disch_then SUBST1_TAC >> first_assum ACCEPT_TAC
QED
