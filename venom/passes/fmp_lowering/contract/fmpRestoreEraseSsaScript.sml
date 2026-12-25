Theory fmpRestoreEraseSsa
Ancestors
  fmpRestoreEraseShape fmpRestoreErase fmpRestoreEraseProps fmpRestoreCheck
  o1PassContract cfgWf unitShapeDefs venomWf venomInst list rich_list

Triviality fmp_erased_index_order:
  i < j /\ j < LENGTH xs /\ (EL i xs).inst_opcode <> SETFMP ==>
  fmp_erased_index xs i < fmp_erased_index xs j
Proof
  strip_tac >>
  `TAKE j xs = TAKE (SUC i) xs ++ TAKE (j - SUC i) (DROP (SUC i) xs)` by
    (`j = SUC i + (j - SUC i)` by decide_tac >>
     pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
     REWRITE_TAC[TAKE_SUM]) >>
  `TAKE (SUC i) xs = SNOC (EL i xs) (TAKE i xs)` by
    (irule (REWRITE_RULE [GSYM arithmeticTheory.ADD1] TAKE_EL_SNOC) >> decide_tac) >>
  asm_simp_tac (srw_ss()) [fmp_erased_index_def, FILTER_APPEND, FILTER_SNOC] >>
  decide_tac
QED

Triviality fmp_strip_writer_keep:
  pre_fmp_syntax_ok fn /\ MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==>
  i.inst_opcode <> SETFMP
Proof
  CCONTR_TAC >> gvs[] >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >> gvs[]
QED

Triviality fmp_strip_path:
  wf_function fn ==> !p. is_fn_path (strip_dalloca_restores fn) p = is_fn_path fn p
Proof
  strip_tac >> drule fmp_strip_cfg >> strip_tac >>
  Induct >> simp[is_fn_path_def] >> Cases_on `p` >> simp[is_fn_path_def]
QED

Triviality fmp_strip_def_on_all_paths:
  pre_fmp_syntax_ok fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  def_on_all_paths fn bb point v /\
  (!i. point = SOME i ==> i.inst_opcode <> SETFMP) ==>
  def_on_all_paths (strip_dalloca_restores fn) (bb with bb_instructions :=
    FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions) point v
Proof
  strip_tac >>
  fs[def_on_all_paths_def, fmp_strip_path] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!path. _` (qspec_then `path` mp_tac) >> simp[] >>
  strip_tac
  >- (disj1_tac >> qexistsl [`k`, `def_bb with bb_instructions :=
                      FILTER (\i. i.inst_opcode <> SETFMP) def_bb.bb_instructions`, `def_inst`] >>
      simp[strip_dalloca_restores_def, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
      metis_tac[fmp_strip_writer_keep, MEM_fn_insts_blocks_iff, fn_insts_def]) >>
  disj2_tac >>
  `(EL i bb.bb_instructions).inst_opcode <> SETFMP` by
    metis_tac[fmp_strip_writer_keep, MEM_fn_insts_blocks_iff, fn_insts_def, EL_MEM] >>
  drule_all fmp_erased_index_insts >> strip_tac >>
  qexists_tac `fmp_erased_index bb.bb_instructions i` >> simp[] >>
  Cases_on `point` >> gvs[] >>
  `(EL j bb.bb_instructions).inst_opcode <> SETFMP` by metis_tac[] >>
  drule_all fmp_erased_index_order >> strip_tac >>
  qexists_tac `fmp_erased_index bb.bb_instructions j` >>
  metis_tac[fmp_erased_index_insts]
QED

Triviality fmp_strip_defs_reach_uses:
  pre_fmp_syntax_ok fn /\ wf_function fn /\ fn_defs_reach_uses fn ==>
  fn_defs_reach_uses (strip_dalloca_restores fn)
Proof
  strip_tac >> drule fmp_strip_cfg >> strip_tac >>
  qpat_x_assum `fn_defs_reach_uses fn` mp_tac >> simp[fn_defs_reach_uses_def] >>
  strip_tac >>
  `!b. MEM b (strip_dalloca_restores fn).fn_blocks <=>
       ?raw. MEM raw fn.fn_blocks /\ b = raw with bb_instructions :=
               FILTER (\i. i.inst_opcode <> SETFMP) raw.bb_instructions` by
    (simp[strip_dalloca_restores_def, MEM_MAP] >> metis_tac[]) >>
  rpt gen_tac >> simp[] >> strip_tac >> gvs[MEM_FILTER] >>
  qpat_assum `!bb inst. _` (qspecl_then [`raw`, `inst`] mp_tac) >> simp[] >>
  Cases_on `inst.inst_opcode = PHI` >> simp[] >> rpt strip_tac >> gvs[] >>
  irule fmp_strip_def_on_all_paths >> simp[] >> metis_tac[]
QED

Theorem fmp_strip_make_ssa_input_ok:
  pre_fmp_syntax_ok fn /\ wf_function fn /\
  all_reachable fn /\ fn_defs_reach_uses fn /\
  fn_phi_operands_single_def fn /\ fn_phis_cover_preds fn /\
  fn_phi_outputs_single_def fn /\
  (!bb inst. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
     inst.inst_opcode = PHI ==>
     ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands)) /\
     !l v. MEM (l,v) (phi_pairs inst.inst_operands) ==>
       fn_cfg_edge fn l bb.bb_label) ==>
  all_reachable (strip_dalloca_restores fn) /\ fn_defs_reach_uses (strip_dalloca_restores fn) /\
  fn_phi_operands_single_def (strip_dalloca_restores fn) /\ fn_phis_cover_preds (strip_dalloca_restores fn) /\
  fn_phi_outputs_single_def (strip_dalloca_restores fn) /\
  (fn_phis_non_degenerate fn ==> fn_phis_non_degenerate (strip_dalloca_restores fn)) /\
  (!bb inst. MEM bb (strip_dalloca_restores fn).fn_blocks /\ MEM inst bb.bb_instructions /\
     inst.inst_opcode = PHI ==>
     ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands)) /\
     !l v. MEM (l,v) (phi_pairs inst.inst_operands) ==>
       fn_cfg_edge (strip_dalloca_restores fn) l bb.bb_label)
Proof
  strip_tac >> drule fmp_strip_cfg >> strip_tac >>
  `!v. FILTER (\i. MEM v i.inst_outputs) (fn_insts (strip_dalloca_restores fn)) =
       FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)` by
    (simp[strip_dalloca_restores_insts] >> gen_tac >>
     once_rewrite_tac[FILTER_COMM] >>
     simp[FILTER_EQ_ID, EVERY_MEM, MEM_FILTER] >> metis_tac[fmp_strip_writer_keep]) >>
  `fn_defs_reach_uses (strip_dalloca_restores fn)` by
    metis_tac[fmp_strip_defs_reach_uses] >>
  fs[all_reachable_def, fn_reachable_def,
     fn_phi_operands_single_def_def, fn_phis_cover_preds_def,
     fn_phi_outputs_single_def_def, fn_phis_non_degenerate_def] >>
  rpt conj_tac >> rpt strip_tac >>
  gvs[strip_dalloca_restores_insts, MEM_FILTER, strip_dalloca_restores_def,
      EVERY_MEM, MEM_MAP, PULL_EXISTS] >> metis_tac[]
QED
