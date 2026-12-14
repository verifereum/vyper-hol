Theory codegenO2Layout
Ancestors
  asmOptO2Output asmSymTable asmOptimizer asmIR asmWf codegen
  codegenAsmProgOk venomCompilerWf list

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
