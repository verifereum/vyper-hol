Theory asmOptOutputStructure
Ancestors asmSymBridge[qualified,ignore_grammar] asmToBytecodeProofs[qualified,ignore_grammar] asmSymSem[qualified,ignore_grammar] bool[qualified,ignore_grammar]
  asmDataEnv asmSplice asmSymTable asmOptimizer asmWf asmIR codegen
  list rich_list combin

(* Local notation only: a mask erases opcode names, and optionally the
   label pushes that the renaming pass may change. *)
Overload out_mask[local] = ``\b i. case i of
    AsmOp _ => AsmOp ""
  | AsmPushLabel _ => if b then AsmOp "" else i
  | _ => i``

(* Normalize the masks at each Boolean flag so that their projections match
   after simplification, even inside MAP. *)
Overload out_shell_t[local] = rhs (concl (SIMP_CONV (srw_ss()) [] ``MAP (out_mask T)``))
Overload out_shell_f[local] = rhs (concl (SIMP_CONV (srw_ss()) [] ``MAP (out_mask F)``))
Overload out_defs[local] = ``\i. case i of
    AsmLabel _ => T | AsmDataHeader _ => T | _ => F``
Overload out_keep[local] = ``\i. case i of
    AsmLabel _ => T | _ => is_data_inst i``
Overload out_split[local] = ``\p d.
  ?c. p = c ++ d /\ EVERY (\i. ~is_data_inst i) c /\ EVERY is_data_inst d``
Overload out_valid[local] = ``\d. d = [] \/ ?h t. d = AsmDataHeader h :: t``
Overload out_resolved[local] = ``\p.
  !l. MEM l (asm_label_refs p) ==> MEM (AsmLabel l) p \/ MEM (AsmDataHeader l) p``
Overload out_targets[local] = ``\p q.
  !l. MEM (AsmDataLabel l) q /\ MEM (AsmLabel l) p ==> MEM (AsmLabel l) q``
Overload out_structure[local] = ``\p q.
  sublist (out_shell_t q) (out_shell_t p) /\
  (!d. out_valid d /\ out_split p d ==> out_split q d) /\
  (out_resolved p ==> out_resolved q) /\ out_targets p q``

Triviality out_shell_all:
  out_shell_t (out_shell_f p) = out_shell_t p
Proof
  simp[MAP_MAP_o] >> irule MAP_CONG >> simp[o_DEF] >>
  gen_tac >> Cases_on `x` >> simp[]
QED

Triviality out_shell_sublist:
  sublist (out_shell_f q) (out_shell_f p) ==>
  sublist (out_shell_t q) (out_shell_t p)
Proof
  disch_tac >> drule (Q.ISPEC `out_mask T` MAP_SUBLIST) >> simp[out_shell_all]
QED

Triviality out_shell_data_map[simp]:
  MAP is_data_inst (out_shell_t p) = MAP is_data_inst p
Proof
  Induct_on `p` >> gvs[] >> Cases_on `h` >> simp[is_data_inst_def]
QED

Triviality out_shell_data_filter[simp]:
  FILTER is_data_inst (out_shell_t p) = FILTER is_data_inst p
Proof
  Induct_on `p` >> gvs[] >> Cases_on `h` >> simp[is_data_inst_def]
QED

Triviality out_shell_mem[simp]:
  (MEM (AsmLabel l) (out_shell_t p) <=> MEM (AsmLabel l) p) /\
  (MEM (AsmDataHeader l) (out_shell_t p) <=> MEM (AsmDataHeader l) p) /\
  (MEM (AsmDataLabel l) (out_shell_t p) <=> MEM (AsmDataLabel l) p)
Proof
  Induct_on `p` >> gvs[] >> Cases_on `h` >> simp[]
QED

Theorem asm_output_mem_subset:
  sublist (out_shell_t q) (out_shell_t p) ==>
  (!l. MEM (AsmLabel l) q ==> MEM (AsmLabel l) p) /\
  (!l. MEM (AsmDataHeader l) q ==> MEM (AsmDataHeader l) p) /\
  (!l. MEM (AsmDataLabel l) q ==> MEM (AsmDataLabel l) p)
Proof
  disch_tac >> drule_then (assume_tac o REWRITE_RULE [GSYM AND_IMP_INTRO]) sublist_mem >>
  rpt conj_tac >> qx_gen_tac `l`
  >- (first_x_assum (qspec_then `AsmLabel l` mp_tac) >> simp[out_shell_mem])
  >- (first_x_assum (qspec_then `AsmDataHeader l` mp_tac) >> simp[out_shell_mem]) >>
  first_x_assum (qspec_then `AsmDataLabel l` mp_tac) >> simp[out_shell_mem]
QED

Triviality out_shell_symbols[simp]:
  MAP asm_defined_symbols (out_shell_t p) = MAP asm_defined_symbols p
Proof
  Induct_on `p` >> gvs[] >> Cases_on `h` >> simp[asm_defined_symbols_def]
QED

Triviality out_shell_preserves_distinct:
  sublist (out_shell_t q) (out_shell_t p) /\
  MAP f (out_shell_t p) = MAP f p /\ MAP f (out_shell_t q) = MAP f q /\
  ALL_DISTINCT (FLAT (MAP f p)) ==> ALL_DISTINCT (FLAT (MAP f q))
Proof
  `!ys xs. sublist ys xs ==> sublist (FLAT (MAP f ys)) (FLAT (MAP f xs))` by
    (ho_match_mp_tac sublist_induct >>
     simp[sublist_nil, GSYM sublist_prefix, sublist_append_include]) >>
  strip_tac >> first_x_assum drule >> asm_rewrite_tac[] >>
  metis_tac[sublist_ALL_DISTINCT]
QED

Triviality out_shell_symbols_distinct:
  sublist (out_shell_t q) (out_shell_t p) /\
  ALL_DISTINCT (FLAT (MAP asm_defined_symbols p)) ==>
  ALL_DISTINCT (FLAT (MAP asm_defined_symbols q))
Proof
  strip_tac >> irule out_shell_preserves_distinct >> simp[] >> qexists_tac `p` >> simp[]
QED

Overload out_code_defs[local] = ``\i. case i of AsmLabel l => [SOME l] | _ => []``

Triviality out_code_defs_flat:
  FLAT (MAP out_code_defs p) =
  FILTER IS_SOME (MAP (\i. case i of AsmLabel l => SOME l | _ => NONE) p)
Proof
  Induct_on `p` >> gvs[] >> Cases_on `h` >> simp[]
QED

Triviality out_shell_code_defs[simp]:
  MAP out_code_defs (out_shell_t p) = MAP out_code_defs p
Proof
  Induct_on `p` >> gvs[] >> Cases_on `h` >> simp[]
QED

Triviality out_shell_labels_unique:
  sublist (out_shell_t q) (out_shell_t p) /\ asm_labels_unique p ==>
  asm_labels_unique q
Proof
  simp[asm_labels_unique_def, GSYM out_code_defs_flat] >> strip_tac >>
  irule out_shell_preserves_distinct >> simp[] >> qexists_tac `p` >> simp[]
QED

Overload out_refs[local] = ``\i. case i of
    AsmPushLabel l => [l] | AsmPushOfst l _ => [l] | AsmDataLabel l => [l] | _ => []``

Triviality out_shell_refs[simp]:
  MAP out_refs (out_shell_f p) = MAP out_refs p
Proof
  Induct_on `p` >> gvs[] >> Cases_on `h` >> simp[]
QED

Triviality out_shell_refs_back:
  sublist (out_shell_f q) (out_shell_f p) /\ MEM l (asm_label_refs q) ==>
  MEM l (asm_label_refs p)
Proof
  simp[asm_label_refs_def] >> strip_tac >>
  `MEM l (FLAT (MAP out_refs (out_shell_f q)))` by simp[] >>
  `MEM l (FLAT (MAP out_refs (out_shell_f p)))` suffices_by simp[] >>
  drule_then assume_tac (Q.ISPEC `out_refs` MAP_SUBLIST) >>
  qpat_x_assum `MEM l (FLAT _)` mp_tac >> PURE_REWRITE_TAC [MEM_FLAT] >>
  metis_tac[sublist_mem]
QED

(* The split of the larger list induces a split of its ordered subsequence. *)
Triviality out_sublist_split:
  !a ys b. sublist ys (a ++ b) ==>
     ?c d. ys = c ++ d /\ sublist c a /\ sublist d b
Proof
  Induct >> simp[]
  >- (rpt strip_tac >> qexistsl_tac [`[]`, `ys`] >> simp[sublist_nil]) >>
  gen_tac >> Cases >> simp[sublist_nil] >>
  rpt gen_tac >> simp[Once sublist_def] >> strip_tac
  >- (gvs[] >> first_x_assum (drule_then strip_assume_tac) >>
      metis_tac[APPEND, sublist_cons]) >>
  first_x_assum (drule_then strip_assume_tac) >>
  metis_tac[sublist_cons_include]
QED

Triviality out_filter_split:
  out_split p d ==> FILTER is_data_inst p = d
Proof
  simp[PULL_EXISTS] >> rpt strip_tac >>
  `FILTER is_data_inst c = []` by simp[FILTER_EQ_NIL] >>
  `FILTER is_data_inst d = d` by simp[FILTER_EQ_ID] >>
  simp[FILTER_APPEND]
QED

Triviality out_shell_split:
  sublist (out_shell_t q) (out_shell_t p) /\ out_split p d ==>
  out_split q (FILTER is_data_inst q)
Proof
  simp[PULL_EXISTS] >> rpt strip_tac >>
  drule (Q.ISPEC `is_data_inst` MAP_SUBLIST) >> simp[MAP_APPEND] >>
  disch_then (strip_assume_tac o MATCH_MP out_sublist_split) >>
  qpat_x_assum `MAP is_data_inst q = _`
    (strip_assume_tac o REWRITE_RULE [MAP_EQ_APPEND]) >>
  gvs[] >> rename1 `sublist (MAP is_data_inst c') (MAP is_data_inst c)` >>
  rename1 `sublist (MAP is_data_inst d') (MAP is_data_inst d)` >>
  `EVERY (\i. ~is_data_inst i) c'` by
    (qpat_assum `sublist (MAP is_data_inst c') _` (mp_tac o MATCH_MP sublist_every) >>
     disch_then (qspec_then `\x:bool. ~x` mp_tac) >> simp[EVERY_MAP, o_DEF]) >>
  `EVERY is_data_inst d'` by
    (qpat_assum `sublist (MAP is_data_inst d') _` (mp_tac o MATCH_MP sublist_every) >>
     disch_then (qspec_then `I` mp_tac) >> simp[EVERY_MAP, o_DEF, ETA_AX]) >>
  `FILTER is_data_inst (c' ++ d') = d'` by
    (irule out_filter_split >> simp[] >> qexists_tac `c'` >> simp[]) >>
  simp[] >> qexists_tac `c'` >> simp[]
QED

Theorem asm_output_structure_intro:
  sublist (out_shell_t q) (out_shell_t p) /\
  (!d. out_valid d /\ out_split p d ==> FILTER is_data_inst q = d) /\
  (out_resolved p ==> out_resolved q) /\ out_targets p q ==>
  out_structure p q
Proof
  simp[] >> strip_tac >> qx_gen_tac `d` >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  `FILTER is_data_inst q = d` by metis_tac[] >>
  drule_all_then mp_tac out_shell_split >> simp[]
QED

Triviality out_defs_retained:
  FILTER out_defs q = FILTER out_defs p ==>
  (!l. MEM (AsmLabel l) p ==> MEM (AsmLabel l) q) /\
  (!l. MEM (AsmDataHeader l) p ==> MEM (AsmDataHeader l) q)
Proof
  disch_tac >>
  `!x. MEM x (FILTER out_defs p) ==> MEM x (FILTER out_defs q)` by simp[] >>
  conj_tac >> qx_gen_tac `l`
  >- (first_x_assum (qspec_then `AsmLabel l` mp_tac) >> simp[MEM_FILTER]) >>
  first_x_assum (qspec_then `AsmDataHeader l` mp_tac) >> simp[MEM_FILTER]
QED

Theorem asm_output_structure_kept_defs:
  sublist (out_shell_f q) (out_shell_f p) /\
  FILTER out_defs q = FILTER out_defs p /\
  (!d. out_valid d /\ out_split p d ==> FILTER is_data_inst q = d) ==>
  out_structure p q
Proof
  strip_tac >> drule_then strip_assume_tac out_defs_retained >>
  drule_then assume_tac out_shell_sublist >>
  irule asm_output_structure_intro >> simp[] >> conj_tac
  >- (rpt strip_tac >> metis_tac[]) >>
  rpt strip_tac >>
  `MEM l (asm_label_refs p)` by metis_tac[out_shell_refs_back] >> metis_tac[]
QED

Triviality out_keep_filters:
  (FILTER out_defs (FILTER out_keep p) = FILTER out_defs p) /\
  (FILTER is_data_inst (FILTER out_keep p) = FILTER is_data_inst p)
Proof
  simp[FILTER_FILTER, FILTER_EQ] >> conj_tac >> qx_gen_tac `i` >>
  Cases_on `i` >> simp[is_data_inst_def]
QED

Theorem asm_output_structure_kept_marks:
  sublist (out_shell_f q) (out_shell_f p) /\ FILTER out_keep q = FILTER out_keep p ==>
  out_structure p q
Proof
  strip_tac >> irule asm_output_structure_kept_defs >> simp[] >>
  `FILTER is_data_inst q = FILTER is_data_inst p` by
    (qpat_assum `FILTER (\i. out_keep i) q = FILTER (\i. out_keep i) p`
       (mp_tac o AP_TERM ``FILTER is_data_inst``) >> simp[out_keep_filters]) >>
  conj_tac
  >- (qx_gen_tac `d` >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
      drule out_filter_split >> simp[]) >>
  qpat_assum `FILTER (\i. out_keep i) q = FILTER (\i. out_keep i) p`
    (mp_tac o AP_TERM ``FILTER out_defs``) >> simp[out_keep_filters]
QED

Theorem asm_output_structure_rename:
  out_shell_t q = out_shell_t p /\ (out_resolved p ==> out_resolved q) ==>
  out_structure p q
Proof
  strip_tac >> irule asm_output_structure_intro >> simp[sublist_refl] >>
  `FILTER is_data_inst q = FILTER is_data_inst p` by
    (qpat_assum `out_shell_t q = out_shell_t p`
       (mp_tac o AP_TERM ``FILTER is_data_inst``) >> simp[]) >>
  conj_tac
  >- (qx_gen_tac `d` >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
      drule out_filter_split >> simp[]) >>
  rpt strip_tac >>
  qpat_assum `out_shell_t q = out_shell_t p`
    (mp_tac o AP_TERM ``MEM (AsmLabel l)``) >> simp[out_shell_mem]
QED

Theorem asm_output_structure_trans:
  out_structure p q /\ out_structure q r ==> out_structure p r
Proof
  simp[] >> strip_tac >>
  `sublist (out_shell_t r) (out_shell_t p)` by metis_tac[sublist_trans] >>
  `out_resolved p ==> out_resolved r` by metis_tac[] >>
  `out_targets p r` by
    (rpt strip_tac >>
     `MEM (AsmDataLabel l) q` by
       (qpat_assum `sublist (out_shell_t r) (out_shell_t q)`
          (strip_assume_tac o MATCH_MP asm_output_mem_subset) >> metis_tac[]) >>
     metis_tac[]) >>
  simp[] >> metis_tac[]
QED

Overload out_ordered_data[local] = ``\p.
  asm_data_at_end p /\
  (!i. i < LENGTH p /\ is_data_inst (EL i p) ==>
       ?j l. j <= i /\ EL j p = AsmDataHeader l)``

Triviality out_ordered_data_split:
  out_ordered_data p <=> ?d. out_valid d /\ out_split p d
Proof
  simp[] >> eq_tac
  >- (strip_tac >> drule_all_then (qx_choose_then `n` strip_assume_tac) asm_data_split >>
      qexists_tac `DROP n p` >> reverse conj_tac
      >- (simp[] >> qexists_tac `TAKE n p` >> simp[TAKE_DROP]) >>
      drule_then (qspec_then `DROP n p` mp_tac) data_discipline_append >>
      pure_rewrite_tac[TAKE_DROP] >> disch_then (mp_tac o iffLR) >>
      (impl_tac >- simp[]) >> Cases_on `DROP n p`
      >- simp[] >>
      pure_rewrite_tac[data_discipline_cons] >> Cases_on `h` >> gvs[is_data_inst_def]) >>
  simp[PULL_EXISTS] >> rpt gen_tac >> strip_tac >> gvs[]
  >- (drule_then (qspec_then `[]` mp_tac) data_discipline_append >> simp[asm_data_at_end_def]) >>
  rename1 `asm_data_at_end (c ++ AsmDataHeader hdr :: data)` >>
  drule_then (qspec_then `AsmDataHeader hdr :: data` mp_tac) data_discipline_append >>
  pure_rewrite_tac[data_discipline_cons] >> simp[]
QED

Theorem asm_output_structure_static_wf:
  out_structure p q /\ (asm_encoding_wf p ==> asm_encoding_wf q) /\
  asm_static_wf_tbl p ==> asm_static_wf_tbl q
Proof
  simp[asm_static_wf_tbl_def] >> strip_tac >>
  drule_then strip_assume_tac asm_output_mem_subset >>
  `out_ordered_data q` by
    (`?d. out_valid d /\ out_split p d` by
       (simp[GSYM out_ordered_data_split] >> simp[]) >>
     simp[out_ordered_data_split] >> metis_tac[]) >>
  rpt conj_tac
  >- metis_tac[out_shell_labels_unique]
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[] >>
  fs[]
QED

Theorem asm_output_structure_facts:
  out_structure p q /\ (asm_encoding_wf p ==> asm_encoding_wf q) ==>
  (asm_static_wf_tbl p ==> asm_static_wf_tbl q) /\
  (ALL_DISTINCT (FLAT (MAP asm_defined_symbols p)) ==>
   ALL_DISTINCT (FLAT (MAP asm_defined_symbols q))) /\
  (!pre hdr data.
     p = pre ++ AsmDataHeader hdr :: data /\
     EVERY (\i. ~is_data_inst i) pre /\ EVERY is_data_inst data ==>
     ?code. q = code ++ AsmDataHeader hdr :: data /\
            EVERY (\i. ~is_data_inst i) code) /\
  !l. MEM (AsmDataLabel l) q ==>
      MEM (AsmDataLabel l) p /\ (MEM (AsmLabel l) p ==> MEM (AsmLabel l) q)
Proof
  strip_tac >> conj_tac
  >- (strip_tac >> irule asm_output_structure_static_wf >> qexists_tac `p` >>
      simp[] >> first_assum ACCEPT_TAC) >>
  pop_assum mp_tac >> simp[] >> strip_tac >> rpt conj_tac
  >- metis_tac[out_shell_symbols_distinct]
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `!d. _` (qspec_then `AsmDataHeader hdr :: data` mp_tac) >>
      simp[is_data_inst_def] >> metis_tac[]) >>
  drule_then strip_assume_tac asm_output_mem_subset >> metis_tac[]
QED
