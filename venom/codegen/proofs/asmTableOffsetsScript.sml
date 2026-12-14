Theory asmTableOffsets
Ancestors
  asmSymTable asmToBytecodeProofs asmWf symbolResolve
  symInstPiecesFacts spillWordBounds list finite_map

Theorem asm_table_offset_fits:
  asm_static_wf_tbl p /\
  FLOOKUP (SND (compute_label_offsets p)) l = SOME off ==>
  off < 65536
Proof
  rw[asm_static_wf_tbl_def, asm_encoding_wf_def, pairTheory.UNCURRY] >>
  first_x_assum drule >> simp[symbol_size_def] >>
  disch_then (mp_tac o MATCH_MP (Q.SPEC `2` encode_num_bytes_length_bound)) >>
  simp[]
QED

Theorem asm_table_code_label:
  asm_static_wf_tbl p /\ INDEX_OF (AsmLabel l) p = SOME pc ==>
  ?off. FLOOKUP (SND (compute_label_offsets p)) l = SOME off /\
        off < 65536 /\ FLOOKUP (build_offset_to_pc p) off = SOME pc
Proof
  strip_tac >>
  drule_then strip_assume_tac (iffLR (SPEC_ALL INDEX_OF_eq_SOME)) >>
  qexists_tac `asm_pc_to_offset p pc` >>
  `FLOOKUP (SND (compute_label_offsets p)) l =
    SOME (asm_pc_to_offset p pc)` by
    (irule label_offset_consistent_proof >> simp[] >> rpt strip_tac
     >- (`asm_labels_unique p` by fs[asm_static_wf_tbl_def] >>
         `INDEX_OF (AsmLabel l) p = SOME j` by
           (irule asm_unique_label_index >> simp[]) >>
         gvs[])
     >- (`MEM (AsmLabel l) p` by (simp[MEM_EL] >> qexists_tac `pc` >> simp[]) >>
         `MEM (AsmDataHeader l) p` by (simp[MEM_EL] >> qexists_tac `j` >> simp[]) >>
         fs[asm_static_wf_tbl_def] >> metis_tac[])) >>
  simp[] >> conj_tac
  >- (drule_all asm_table_offset_fits >> simp[]) >>
  drule_all offset_to_pc_inverse_proof >> simp[]
QED
