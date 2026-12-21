Theory fnPlanPlaceRevertPostamble
Ancestors
  codegen asmSem symbolResolve planExec stackPlanGen list
  codeJumpMap asmToBytecodeProofs finite_map words stackOpSim

(* Code labels retain their offsets; data-header offsets may relocate. *)
Definition code_labels_agree_def:
  code_labels_agree prog lo <=>
    !l. MEM (AsmLabel l) prog ==>
      FLOOKUP lo l = FLOOKUP (SND (compute_label_offsets prog)) l
End

Theorem code_labels_agree_refl[simp]:
  code_labels_agree prog (SND (compute_label_offsets prog))
Proof
  simp[code_labels_agree_def]
QED

Theorem code_labels_agree_jump_map_ok[simp]:
  asm_symbols_ok prog ==>
  (code_jump_map_ok prog lo (build_offset_to_pc prog) <=> code_labels_agree prog lo)
Proof
  strip_tac >> eq_tac
  >- (strip_tac >> rw[code_labels_agree_def] >>
      `?k. k < LENGTH prog /\ EL k prog = AsmLabel l` by metis_tac[MEM_EL] >>
      `code_jump_map_ok prog (SND (compute_label_offsets prog)) (build_offset_to_pc prog)`
        by (irule code_jump_map_ok_at_assembly_offsets >> simp[]) >>
      qpat_assum `code_jump_map_ok prog lo _`
        (mp_tac o REWRITE_RULE [code_jump_map_ok_def]) >>
      disch_then drule_all >> strip_tac >>
      qpat_assum `code_jump_map_ok prog (SND _) _`
        (mp_tac o REWRITE_RULE [code_jump_map_ok_def]) >>
      disch_then drule_all >> strip_tac >>
      metis_tac[offset_to_pc_reverse]) >>
  simp[code_labels_agree_def] >> metis_tac[code_jump_map_ok_at_assembly_offsets]
QED

Theorem labelled_asm_slice_placed_reloc:
  !prog lo o2pc pre body post lbl.
    prog = pre ++ (AsmLabel lbl :: body) ++ post /\
    code_jump_map_ok prog lo o2pc ==>
    ?off. FLOOKUP lo lbl = SOME off /\ off < dimword (:256) /\
      FLOOKUP o2pc off = SOME (LENGTH pre) /\
      asm_block_at prog (LENGTH pre) (AsmLabel lbl :: body)
Proof
  rpt strip_tac >>
  `LENGTH pre < LENGTH prog /\ EL (LENGTH pre) prog = AsmLabel lbl`
    by simp[EL_APPEND_EQN] >>
  fs[code_jump_map_ok_def] >>
  first_x_assum (qspecl_then [`LENGTH pre`, `lbl`] mp_tac) >>
  simp[asm_block_at_def, EL_APPEND_EQN] >>
  strip_tac >> qexists_tac `off` >> simp[] >> Cases >> simp[]
QED

Theorem labelled_asm_slice_placed:
  !prog pre body post lbl.
    prog = pre ++ (AsmLabel lbl :: body) ++ post /\ asm_symbols_ok prog ==>
    ?off. FLOOKUP (SND (compute_label_offsets prog)) lbl = SOME off /\
      off < dimword (:256) /\
      FLOOKUP (build_offset_to_pc prog) off = SOME (LENGTH pre) /\
      asm_block_at prog (LENGTH pre) (AsmLabel lbl :: body)
Proof
  metis_tac[labelled_asm_slice_placed_reloc,
            code_labels_agree_jump_map_ok, code_labels_agree_refl]
QED

Theorem codegen_revert_slice:
  !rpolicy unit cp prog.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog ==>
    asm_symbols_ok prog /\
    ?pre body post.
      prog = pre ++ (AsmLabel "revert" :: body) ++ post /\
      execute_plan cp.cp_initial_fmp revert_postamble = AsmLabel "revert" :: body
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `codegen_assembly _ _ = _` mp_tac >>
  simp[codegen_assembly_def, AllCaseEqs()] >> strip_tac >>
  gvs[] >>
  qexists `execute_plan cp.cp_initial_fmp
    (FLAT (MAP (\r. r.sr_plan) cp.cp_regions))` >>
  qexists `TL (execute_plan cp.cp_initial_fmp revert_postamble)` >>
  qexists `data_segment_asm unit.cu_data_segment ++ [AsmDataHeader "code_end"]` >>
  simp[context_plan_ops_def, execute_plan_append, APPEND_ASSOC] >>
  simp[revert_postamble_def, execute_plan_def, exec_stack_op_def]
QED

Definition lo_reloc_def:
  lo_reloc prog prog' =
    FUNION (DRESTRICT (SND (compute_label_offsets prog))
                      {l | MEM (AsmLabel l) prog})
           (DRESTRICT (SND (compute_label_offsets prog'))
                      {l | ~MEM (AsmLabel l) prog})
End

Theorem lo_reloc_code_labels_agree:
  !prog prog'. code_labels_agree prog (lo_reloc prog prog')
Proof
  rw[code_labels_agree_def, lo_reloc_def, FLOOKUP_FUNION, FLOOKUP_DRESTRICT] >>
  Cases_on `FLOOKUP (SND (compute_label_offsets prog)) l` >> simp[]
QED

Theorem lo_reloc_refl:
  !prog. lo_reloc prog prog = SND (compute_label_offsets prog)
Proof
  rw[fmap_eq_flookup, lo_reloc_def, FLOOKUP_FUNION, FLOOKUP_DRESTRICT] >>
  Cases_on `MEM (AsmLabel x) prog` >> simp[] >>
  Cases_on `FLOOKUP (SND (compute_label_offsets prog)) x` >> simp[]
QED

Theorem distinct_symbols_no_later_write:
  !prog i lbl.
    ALL_DISTINCT (FLAT (MAP asm_defined_symbols prog)) /\
    i < LENGTH prog /\ EL i prog = AsmLabel lbl ==>
    !j. i < j /\ j < LENGTH prog ==>
      EL j prog <> AsmLabel lbl /\
      (!l. EL j prog = AsmDataHeader l ==> l <> lbl)
Proof
  Induct_on `prog` >- simp[] >>
  rpt gen_tac >> Cases_on `i`
  >- (simp[] >> strip_tac >> gvs[asm_defined_symbols_def] >>
      Cases_on `j` >- simp[] >>
      simp[] >> strip_tac >>
      `MEM (EL n prog) prog` by (simp[MEM_EL] >> metis_tac[]) >>
      gvs[MEM_FLAT, MEM_MAP] >>
      metis_tac[asm_defined_symbols_def, MEM]) >>
  simp[] >> strip_tac >> Cases_on `j` >- simp[] >>
  simp[] >> strip_tac >> gvs[ALL_DISTINCT_APPEND] >>
  metis_tac[arithmeticTheory.LESS_TRANS]
QED
