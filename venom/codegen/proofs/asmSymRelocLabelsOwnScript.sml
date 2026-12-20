(* Code-label lookup and jump concretization at supplied label offsets. *)
Theory asmSymRelocLabelsOwn
Ancestors asmSymBridge fnPlanPlaceRevertPostamble asmSymSem asmOptimizer
  asmSymTable codegenSymStaticAt codeJumpMap list finite_map words

Theorem asm_push_label_lookup_reloc_at:
  asm_static_wf_tbl p /\ code_jump_map_ok p lo o2pc /\
  asm_data_env_lo_ok lo p env own /\
  (MEM (AsmPushLabel l) p \/ (?d. MEM (AsmPushOfst l d) p)) ==>
  ?off. FLOOKUP lo l = SOME off
Proof
  rpt (disch_then (CONJUNCTS_THEN2 assume_tac mp_tac)) >> disch_then assume_tac >>
  `MEM l (asm_label_refs p)` by
    (fs[asm_label_refs_def, MEM_FLAT, MEM_MAP] >>
     qexists_tac `[l]` >> simp[] >>
     goal_assum (drule_at Any) >> simp[]) >>
  Cases_on `MEM (AsmLabel l) p`
  >- (fs[MEM_EL, code_jump_map_ok_def] >> metis_tac[]) >>
  `MEM (AsmDataHeader l) p` by metis_tac[asm_static_wf_tbl_def] >>
  fs[asm_data_env_lo_ok_def] >> metis_tac[]
QED

Theorem asm_push_label_lookup_reloc:
  asm_static_wf p /\ code_labels_agree p lo /\
  asm_data_env_lo_ok lo p env own /\
  (MEM (AsmPushLabel l) p \/ (?d. MEM (AsmPushOfst l d) p)) ==>
  ?off. FLOOKUP lo l = SOME off
Proof
  metis_tac[asm_push_label_lookup_reloc_at, code_jump_map_ok_at_static_wf,
            code_labels_agree_def, asm_static_wf_iff_tbl]
QED

Theorem sym_jump_dest_conc_reloc_at:
  code_jump_map_ok p lo o2pc /\
  sym_jump_dest p dest = SOME i /\ sval_conc lo dest = SOME w ==>
  FLOOKUP o2pc (w2n w) = SOME i
Proof
  Cases_on `dest` >> simp[sym_jump_dest_def] >> strip_tac >>
  fs[INDEX_OF_eq_SOME, code_jump_map_ok_def] >>
  first_x_assum drule_all >> strip_tac >>
  gvs[sval_conc_def, w2n_n2w, arithmeticTheory.LESS_MOD]
QED

Theorem sym_jump_dest_conc_reloc:
  asm_static_wf p /\ code_labels_agree p lo /\
  sym_jump_dest p dest = SOME i /\ sval_conc lo dest = SOME w ==>
  FLOOKUP (build_offset_to_pc p) (w2n w) = SOME i
Proof
  strip_tac >> irule sym_jump_dest_conc_reloc_at >>
  qexists_tac `dest` >> simp[] >>
  qexistsl_tac [`lo`, `p`] >> simp[] >>
  irule code_jump_map_ok_at_static_wf >> fs[code_labels_agree_def]
QED
