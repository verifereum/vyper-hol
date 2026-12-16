Theory asmTableOffsets
Ancestors
  asmSymTable asmSymBridge list finite_map

Theorem asm_table_code_label:
  asm_static_wf_tbl p /\ INDEX_OF (AsmLabel l) p = SOME pc ==>
  ?off. FLOOKUP (SND (compute_label_offsets p)) l = SOME off /\
        off < 65536 /\ FLOOKUP (build_offset_to_pc p) off = SOME pc
Proof
  strip_tac >> irule asm_encoding_wf_code_label >> fs[asm_static_wf_tbl_def]
QED
