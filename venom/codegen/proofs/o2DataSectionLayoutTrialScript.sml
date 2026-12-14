Theory o2DataSectionLayoutTrial
Ancestors
  asmOptimizer asmEncodeParse asmToBytecodeProofs asmSymBridge venomCompilerWf codegen codegenAsmStaticWf asmWf asmIR symbolResolve
  codegenAsmProgOk codegenRel codegenEncodingWf codegenSymO2Mode o2DataLayout o2DataLayoutProofs finite_map list rich_list arithmetic words

Triviality relocate_retained_word:
  FLOOKUP (SND (compute_label_offsets q)) l = SOME off ==>
  FLOOKUP ((n2w : num -> 256 word) o_f lo_reloc_o2 p q) l = SOME (n2w off)
Proof
  simp[FLOOKUP_o_f, lo_reloc_o2_def, FLOOKUP_FUNION]
QED

Triviality final_offset_bound:
  asm_encoding_wf q /\ LENGTH (assemble q) < 65536 /\
  FLOOKUP (SND (compute_label_offsets q)) l = SOME off ==> off < 65536
Proof
  strip_tac >> drule asm_pc_to_offset_total >> simp[asm_pc_to_offset_def] >>
  drule (CONJUNCT2 (Q.SPEC `q` compute_label_offsets_bound)) >>
  simp[TAKE_LENGTH_ID] >> decide_tac
QED

Triviality encoded_prefix_length:
  !pre q. asm_encoding_wf q /\ (!i. MEM i pre ==> MEM i q) ==>
    LENGTH (FLAT (MAP (encode_inst (SND (compute_label_offsets q))) pre)) =
    SUM (MAP asm_inst_size pre)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  `encoding_wf_inst h (SND (compute_label_offsets q))`
    by metis_tac[asm_encoding_wf_mem] >>
  drule ewi_length >> fs[] >> metis_tac[]
QED

Triviality encode_data_section_with_final_labels:
  asm_encoding_wf q /\ LENGTH (assemble q) < 65536 /\
  (!l. MEM (DataLabel l) ds.ds_items ==>
      ?off. FLOOKUP (SND (compute_label_offsets q)) l = SOME off) ==>
  MAP (encode_inst (w2n o_f ((n2w : num -> 256 word) o_f lo_reloc_o2 p q)))
      (data_section_asm ds) =
  MAP (encode_inst (SND (compute_label_offsets q))) (data_section_asm ds)
Proof
  strip_tac >> simp[data_section_asm_def, encode_inst_def, MAP_MAP_o] >>
  irule MAP_CONG >> simp[] >>
  Cases >> simp[encode_inst_def] >> rpt strip_tac >>
  res_tac >> drule_all final_offset_bound >> strip_tac >>
  simp[encode_inst_def, FLOOKUP_o_f, lo_reloc_o2_def, FLOOKUP_FUNION,
       w2n_n2w, dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``, LESS_MOD] >>
  AP_TERM_TAC >> AP_TERM_TAC >> AP_TERM_TAC >> MATCH_MP_TAC LESS_MOD >> decide_tac
QED

Theorem data_section_laid_out_with_final_offsets:
  s.vs_code = assemble q ++ suffix /\
  s.vs_labels = n2w o_f lo_reloc_o2 p q /\
  asm_encoding_wf q /\ LENGTH (assemble q) < 65536 /\
  q = pre ++ data_section_asm ds ++ post /\
  FLOOKUP (SND (compute_label_offsets q)) ds.ds_label =
    SOME (SUM (MAP asm_inst_size pre)) /\
  (!l. MEM (DataLabel l) ds.ds_items ==>
       ?off. FLOOKUP (SND (compute_label_offsets q)) l = SOME off) ==>
  data_section_laid_out s ds
Proof
  strip_tac >>
  `SUM (MAP asm_inst_size pre) < 65536` by metis_tac[final_offset_bound] >>
  drule_all_then (qspec_then `p` assume_tac) encode_data_section_with_final_labels >>
  `FLOOKUP ((n2w : num -> 256 word) o_f lo_reloc_o2 p q) ds.ds_label =
    SOME (n2w (SUM (MAP asm_inst_size pre)))` by metis_tac[relocate_retained_word] >>
  rewrite_tac[data_section_laid_out_def] >>
  qexists_tac `n2w (SUM (MAP asm_inst_size pre))` >>
  qpat_assum `s.vs_labels = _` (fn th => REWRITE_TAC [th]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (gen_tac >> strip_tac >>
      qpat_x_assum `!l. MEM (DataLabel l) _ ==> _` (qspec_then `l` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qx_choose_then `refpos` assume_tac) >>
      `refpos < 65536` by (irule final_offset_bound >> metis_tac[]) >>
      `FLOOKUP ((n2w : num -> 256 word) o_f lo_reloc_o2 p q) l = SOME (n2w refpos)`
        by (irule relocate_retained_word >> first_assum ACCEPT_TAC) >>
      qexists_tac `n2w refpos` >>
      simp[symbol_size_def, dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >>
      decide_tac) >>
  `LENGTH (FLAT (MAP (encode_inst (SND (compute_label_offsets q))) pre)) =
      SUM (MAP asm_inst_size pre)`
    by (irule encoded_prefix_length >> simp[] >> metis_tac[MEM_APPEND]) >>
  `w2n (n2w (SUM (MAP asm_inst_size pre)) : 256 word) =
    SUM (MAP asm_inst_size pre)` by
    (simp[dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >>
     MATCH_MP_TAC LESS_MOD >> decide_tac) >>
  `assemble q = FLAT (MAP (encode_inst (SND (compute_label_offsets q))) pre) ++
     FLAT (MAP (encode_inst (SND (compute_label_offsets q))) (data_section_asm ds)) ++
     FLAT (MAP (encode_inst (SND (compute_label_offsets q))) post)` by
    (simp[assemble_def, pairTheory.UNCURRY] >>
     qpat_assum `q = _`
       (fn th => CONV_TAC (LAND_CONV (RAND_CONV (RAND_CONV (REWR_CONV th))))) >>
     simp[MAP_APPEND, FLAT_APPEND, APPEND_ASSOC]) >>
  qpat_assum `s.vs_code = _` (fn th => REWRITE_TAC [th]) >>
  qpat_assum `assemble q = _` (fn th => REWRITE_TAC [th]) >>
  qpat_assum `MAP _ (data_section_asm ds) = _`
    (fn th => REWRITE_TAC [LET_THM, th]) >>
  qpat_x_assum `w2n _ = _` (fn th => REWRITE_TAC [th]) >>
  qpat_x_assum `LENGTH (FLAT (MAP _ pre)) = _`
    (fn th => REWRITE_TAC [GSYM th]) >>
  BETA_TAC >>
  simp_tac pure_ss [GSYM APPEND_ASSOC, DROP_LENGTH_APPEND, TAKE_LENGTH_APPEND, LENGTH_APPEND] >>
  decide_tac
QED

Theorem lo_reloc_o2_resolves_final_target:
  asm_encoding_wf q /\ LENGTH (assemble q) < 65536 /\
  SUM (MAP asm_inst_size p) < 65536 /\
  FLOOKUP (SND (compute_label_offsets q)) l = SOME off /\
  (!k. FLOOKUP (SND (compute_label_offsets q)) k = SOME off ==> k = l) ==>
  FLOOKUP ((n2w : num -> 256 word) o_f lo_reloc_o2 p q) l = SOME (n2w off) /\
  resolve_label_addr (n2w o_f lo_reloc_o2 p q) (n2w off : 256 word) = SOME l
Proof
  strip_tac >>
  `off < 65536` by (irule final_offset_bound >> metis_tac[]) >>
  `FLOOKUP ((n2w : num -> 256 word) o_f lo_reloc_o2 p q) l = SOME (n2w off)`
    by metis_tac[relocate_retained_word] >>
  simp[] >> irule resolve_label_addr_unique_lookup >>
  gen_tac >> eq_tac >- (
    Cases_on `FLOOKUP (SND (compute_label_offsets q)) k`
    >- (simp[FLOOKUP_o_f, lo_reloc_o2_def, FLOOKUP_FUNION, FLOOKUP_DRESTRICT] >>
        Cases_on `MEM (AsmLabel k) p` >> simp[] >>
        Cases_on `FLOOKUP (SND (compute_label_offsets p)) k` >> simp[] >>
        `x < 65536` by
          (drule (CONJUNCT2 (Q.SPEC `p` compute_label_offsets_bound)) >> decide_tac) >>
        simp[n2w_11, dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >>
        `(x + 65536) MOD 115792089237316195423570985008687907853269984665640564039457584007913129639936 =
          x + 65536` by (MATCH_MP_TAC LESS_MOD >> decide_tac) >>
        `off MOD 115792089237316195423570985008687907853269984665640564039457584007913129639936 =
          off` by (MATCH_MP_TAC LESS_MOD >> decide_tac) >>
        simp[] >> decide_tac) >>
    `x < 65536` by (irule final_offset_bound >> metis_tac[]) >>
    simp[FLOOKUP_o_f, lo_reloc_o2_def, FLOOKUP_FUNION, n2w_11,
         dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >>
    disch_tac >>
    `x = off` by
      (qpat_x_assum `_ MOD _ = _ MOD _` mp_tac >>
       simp[LESS_MOD] >> decide_tac) >>
    metis_tac[]) >>
  disch_then SUBST_ALL_TAC >> first_assum ACCEPT_TAC
QED

Triviality emitted_data_target_offset:
  data_refs_emitted unit q /\ MEM l (unit_data_label_refs unit) ==>
  ?off. FLOOKUP (SND (compute_label_offsets q)) l = SOME off
Proof
  rw[data_refs_emitted_def] >>
  `MEM (AsmLabel l) q` by res_tac >>
  `l IN FDOM (SND (compute_label_offsets q))` by
    (simp[compute_label_offsets_def, clo_step_eq] >>
     irule clo_FDOM >> simp[]) >>
  fs[FLOOKUP_DEF]
QED

Theorem unit_data_layout_with_final_offsets:
  s.vs_code = assemble q ++ suffix /\
  s.vs_labels = n2w o_f lo_reloc_o2 p q /\
  asm_encoding_wf q /\ LENGTH (assemble q) < 65536 /\
  SUM (MAP asm_inst_size p) < 65536 /\ data_refs_emitted unit q /\
  (!ds. MEM ds unit.cu_data_segment ==>
       ?pre post. q = pre ++ data_section_asm ds ++ post /\
         FLOOKUP (SND (compute_label_offsets q)) ds.ds_label =
           SOME (SUM (MAP asm_inst_size pre))) /\
  (!l. ctx_djmp_listed unit.cu_context l ==>
       ?off. FLOOKUP (SND (compute_label_offsets q)) l = SOME off /\
         (!k. FLOOKUP (SND (compute_label_offsets q)) k = SOME off ==> k = l)) ==>
  unit_data_layout unit s
Proof
  strip_tac >>
  simp[unit_data_layout_def, djmp_targets_resolve_def, EVERY_MEM] >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!ds. MEM ds unit.cu_data_segment ==> _` drule >>
      disch_then (qx_choosel_then [`pre`, `post`] strip_assume_tac) >>
      irule data_section_laid_out_with_final_offsets >>
      qexistsl_tac [`p`, `post`, `pre`, `q`, `suffix`] >>
      rpt conj_tac >> simp[] >>
      rpt strip_tac >> irule emitted_data_target_offset >>
      qexists_tac `unit` >> simp[unit_data_label_refs_def, MEM_FLAT, MEM_MAP] >>
      metis_tac[]) >>
  rpt strip_tac >>
  qpat_x_assum `!l. ctx_djmp_listed _ l ==> _` drule >>
  disch_then (qx_choose_then `off` strip_assume_tac) >>
  drule_all (Q.INST [`p` |-> `p`] lo_reloc_o2_resolves_final_target) >>
  qpat_assum `s.vs_labels = _` (fn th => REWRITE_TAC [th]) >>
  metis_tac[]
QED

Triviality defined_symbol_at_prefix:
  ALL_DISTINCT (FLAT (MAP asm_defined_symbols (pre ++ i::post))) /\
  MEM l (asm_defined_symbols i) ==>
  FLOOKUP (SND (compute_label_offsets (pre ++ i::post))) l =
    SOME (SUM (MAP asm_inst_size pre))
Proof
  strip_tac >>
  `!j. j < LENGTH post ==> EL j post <> AsmLabel l /\
      !name. EL j post = AsmDataHeader name ==> name <> l` by
    (fs[MAP_APPEND, FLAT_APPEND, ALL_DISTINCT_APPEND, MEM_APPEND, asm_defined_symbols_mem] >>
     metis_tac[EL_MEM]) >>
  `!a b. compute_label_offsets (a ++ b) =
      FOLDL (λ(pc:num,labels:string |-> num) inst.
          (pc + asm_inst_size inst,
           case inst of AsmLabel lbl => labels |+ (lbl, pc)
                      | AsmDataHeader lbl => labels |+ (lbl, pc)
                      | _ => labels))
        (compute_label_offsets a) b`
    by simp[compute_label_offsets_def, clo_step_eq, FOLDL_APPEND] >>
  once_rewrite_tac [GSYM APPEND_SNOC1] >>
  first_x_assum (fn th => once_rewrite_tac [th]) >>
  Cases_on `i` >> gvs[asm_defined_symbols_def, compute_label_offsets_snoc,
                     compute_label_offsets_bound] >>
  irule EQ_TRANS >> irule_at Any clo_preserves_label >>
  simp[FLOOKUP_UPDATE]
QED

Theorem final_data_section_offsets:
  q = code ++ data_segment_asm unit.cu_data_segment ++ [AsmDataHeader "code_end"] /\
  ALL_DISTINCT (FLAT (MAP asm_defined_symbols q)) /\ MEM ds unit.cu_data_segment ==>
  ?pre post. q = pre ++ data_section_asm ds ++ post /\
    FLOOKUP (SND (compute_label_offsets q)) ds.ds_label =
      SOME (SUM (MAP asm_inst_size pre))
Proof
  strip_tac >>
  fs[MEM_SPLIT] >> gvs[data_segment_asm_def, MAP_APPEND, FLAT_APPEND] >>
  qexistsl_tac [`code ++ FLAT (MAP data_section_asm l1)`,
               `FLAT (MAP data_section_asm l2) ++ [AsmDataHeader "code_end"]`] >>
  simp[APPEND_ASSOC] >>
  simp_tac pure_ss [GSYM APPEND_ASSOC, data_section_asm_def, APPEND] >>
  simp_tac pure_ss [APPEND_ASSOC, GSYM MAP_APPEND] >>
  irule defined_symbol_at_prefix >> simp[asm_defined_symbols_def] >>
  full_simp_tac pure_ss [GSYM APPEND_ASSOC, APPEND, data_section_asm_def, MAP, FLAT, asm_defined_symbols_def]
QED

Triviality lookup_offset_index:
  !q l off. FLOOKUP (SND (compute_label_offsets q)) l = SOME off ==>
    ?i. i < LENGTH q /\ MEM l (asm_defined_symbols (EL i q)) /\
        off = asm_pc_to_offset q i
Proof
  ho_match_mp_tac SNOC_INDUCT >> conj_tac
  >- simp[compute_label_offsets_def] >>
  rpt strip_tac >>
  `!i. i <= LENGTH q ==> asm_pc_to_offset (SNOC x q) i = asm_pc_to_offset q i` by
    (simp[asm_pc_to_offset_def, SNOC_APPEND, TAKE_APPEND1]) >>
  Cases_on `MEM l (asm_defined_symbols x)`
  >- (qexists_tac `LENGTH q` >>
      Cases_on `x` >> gvs[compute_label_offsets_snoc, FLOOKUP_UPDATE,
        EL_LENGTH_SNOC, asm_defined_symbols_def, TAKE_LENGTH_ID,
        asm_pc_to_offset_def, compute_label_offsets_bound]) >>
  `FLOOKUP (SND (compute_label_offsets q)) l = SOME off` by
    (Cases_on `x` >> gvs[compute_label_offsets_snoc, FLOOKUP_UPDATE, asm_defined_symbols_def]) >>
  first_x_assum drule >> disch_then (qx_choose_then `i` strip_assume_tac) >>
  qexists_tac `i` >> simp[EL_SNOC] >> decide_tac
QED

Triviality offsets_separate_code_index:
  q = code ++ data /\ EVERY (\i. ~is_data_inst i) code /\
  i < LENGTH code /\ j < LENGTH q /\ asm_pc_to_offset q j = asm_pc_to_offset q i ==>
  j = i
Proof
  strip_tac >>
  `!k. k < LENGTH code ==> ~is_data_inst (EL k q)` by
    fs[EVERY_EL, EL_APPEND1] >>
  CCONTR_TAC >>
  Cases_on `j < i`
  >- (`asm_pc_to_offset q j < asm_pc_to_offset q i` by
        (irule asm_pc_to_offset_mono >> simp[] >> rpt strip_tac >> res_tac >> decide_tac) >>
      decide_tac) >>
  `asm_pc_to_offset q i < asm_pc_to_offset q (SUC i)` by
    (irule asm_pc_to_offset_mono >> simp[] >> rpt strip_tac >> res_tac >> decide_tac) >>
  `asm_pc_to_offset q (SUC i) <= asm_pc_to_offset q j` by
    (irule asm_pc_to_offset_weak_mono >> decide_tac) >>
  decide_tac
QED

Theorem final_data_target_offsets:
  q = code ++ data_segment_asm unit.cu_data_segment ++ [AsmDataHeader "code_end"] /\
  EVERY (\i. ~is_data_inst i) code /\
  ALL_DISTINCT (FLAT (MAP asm_defined_symbols q)) /\
  MEM (AsmLabel l) q ==>
  ?off. FLOOKUP (SND (compute_label_offsets q)) l = SOME off /\
        (!k. FLOOKUP (SND (compute_label_offsets q)) k = SOME off ==> k = l)
Proof
  strip_tac >>
  `MEM (AsmLabel l) code` by
    (mp_tac (Q.SPEC `unit.cu_data_segment` (GEN_ALL data_suffix_all_data)) >>
     simp[EVERY_MEM] >> rpt strip_tac >>
     qpat_x_assum `MEM (AsmLabel l) q` mp_tac >>
     asm_rewrite_tac[] >> simp[MEM_APPEND] >> metis_tac[is_data_inst_def]) >>
  qpat_x_assum `MEM (AsmLabel l) code` (strip_assume_tac o REWRITE_RULE [MEM_SPLIT]) >>
  rename1 `code = pre ++ AsmLabel l::post` >>
  `q = pre ++ AsmLabel l::(post ++ data_segment_asm unit.cu_data_segment ++
     [AsmDataHeader "code_end"])` by simp[APPEND_ASSOC] >>
  qexists_tac `SUM (MAP asm_inst_size pre)` >>
  conj_tac
  >- (qpat_assum `q = pre ++ _` (fn th => once_rewrite_tac [th]) >>
      irule defined_symbol_at_prefix >>
      qpat_assum `q = pre ++ _`
        (fn th => full_simp_tac (srw_ss()) [th, asm_defined_symbols_def])) >>
  rpt strip_tac >> drule lookup_offset_index >>
  disch_then (qx_choose_then `j` strip_assume_tac) >>
  `EL (LENGTH pre) q = AsmLabel l` by simp[EL_APPEND2] >>
  `asm_pc_to_offset q (LENGTH pre) = SUM (MAP asm_inst_size pre)` by
    (qpat_assum `q = pre ++ _` (fn th => once_rewrite_tac [th]) >>
     simp[asm_pc_to_offset_def, TAKE_LENGTH_APPEND]) >>
  `j = LENGTH pre` by
    (irule offsets_separate_code_index >>
     qexistsl_tac [`code`, `data_segment_asm unit.cu_data_segment ++ [AsmDataHeader "code_end"]`] >>
     simp[] >> gvs[APPEND_ASSOC, LENGTH_APPEND] >> full_simp_tac pure_ss [GSYM APPEND_ASSOC, APPEND] >> metis_tac[]) >>
  qpat_assum `j = LENGTH pre` (fn j_eq =>
    qpat_assum `EL (LENGTH pre) q = AsmLabel l` (fn label_eq =>
      qpat_x_assum `MEM k (asm_defined_symbols (EL j q))`
        (mp_tac o REWRITE_RULE [j_eq, label_eq]))) >>
  simp[asm_defined_symbols_def]
QED

Theorem unit_data_layout_with_final_assembly:
  s.vs_code = assemble q ++ suffix /\
  s.vs_labels = n2w o_f lo_reloc_o2 p q /\
  asm_encoding_wf q /\ LENGTH (assemble q) < 65536 /\
  SUM (MAP asm_inst_size p) < 65536 /\
  unit_data_refs_ok unit /\ data_refs_emitted unit q /\
  q = code ++ data_segment_asm unit.cu_data_segment ++ [AsmDataHeader "code_end"] /\
  EVERY (\i. ~is_data_inst i) code /\
  ALL_DISTINCT (FLAT (MAP asm_defined_symbols q)) ==>
  unit_data_layout unit s
Proof
  strip_tac >> irule unit_data_layout_with_final_offsets >>
  qexistsl_tac [`p`, `q`, `suffix`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- metis_tac[final_data_section_offsets] >>
  gen_tac >> strip_tac >>
  irule final_data_target_offsets >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (qexistsl_tac [`code`, `unit`] >> simp[]) >>
  fs[unit_data_refs_ok_def, data_refs_emitted_def] >> metis_tac[]
QED

Theorem prune_unused_jumpdests_keeps_data_target:
  MEM (AsmDataLabel l) p /\ MEM (AsmLabel l) p ==>
  MEM (AsmLabel l) (FST (prune_unused_jumpdests p))
Proof
  strip_tac >>
  simp[prune_unused_jumpdests_def, MEM_FILTER, asm_unused_label_def] >>
  simp[asm_label_refs_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  qexists_tac `AsmDataLabel l` >> simp[]
QED
