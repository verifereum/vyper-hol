Theory codeJumpMap
Ancestors
  asmToBytecodeProofs codegenEncodingWf codegen symbolResolve
  finite_map list arithmetic words

Definition code_jump_map_ok_def:
  code_jump_map_ok prog lo o2pc <=>
    !k l. k < LENGTH prog /\ EL k prog = AsmLabel l ==>
      ?off. FLOOKUP lo l = SOME off /\ off < dimword (:256) /\
            FLOOKUP o2pc off = SOME k
End

Theorem code_jump_map_ok_at_assembly_offsets:
  asm_symbols_ok prog /\
  (!l. MEM (AsmLabel l) prog ==>
    FLOOKUP lo l = FLOOKUP (SND (compute_label_offsets prog)) l) ==>
  code_jump_map_ok prog lo (build_offset_to_pc prog)
Proof
  strip_tac >> rw[code_jump_map_ok_def] >>
  `FLOOKUP lo l = FLOOKUP (SND (compute_label_offsets prog)) l` by
    metis_tac[EL_MEM] >>
  `!j. k < j /\ j < LENGTH prog ==>
       EL j prog <> AsmLabel l /\
       (!other. EL j prog = AsmDataHeader other ==> other <> l)` by
    (rpt strip_tac >>
     `MEM (EL k prog) (TAKE (SUC k) prog)` by
       (simp[MEM_EL] >> qexists_tac `k` >> simp[EL_TAKE]) >>
     `MEM (EL j prog) (DROP (SUC k) prog)` by
       (simp[MEM_EL] >> qexists_tac `j - SUC k` >> simp[EL_DROP]) >>
     drule asm_symbols_ok_distinct >>
     CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV
       [GSYM (Q.ISPECL [`SUC k`, `prog : asm_inst list`] TAKE_DROP)])) >>
     simp[MAP_APPEND, FLAT_APPEND, ALL_DISTINCT_APPEND] >>
     disj2_tac >> disj2_tac >> qexists_tac `l` >>
     simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     qexistsl_tac [`EL k prog`, `EL j prog`] >>
     asm_rewrite_tac[] >> simp[asm_defined_symbols_def]) >>
  `FLOOKUP (SND (compute_label_offsets prog)) l =
     SOME (asm_pc_to_offset prog k)` by
    (irule label_offset_consistent_proof >> metis_tac[]) >>
  qexists_tac `asm_pc_to_offset prog k` >> simp[] >>
  conj_tac
  >- (drule (cj 2 compute_label_offsets_bound) >> strip_tac >>
      gvs[asm_symbols_ok_def, dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >>
      decide_tac) >>
  irule offset_to_pc_inverse_proof >> simp[]
QED
