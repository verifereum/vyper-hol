Theory fmpRestoreErasePlan
Ancestors
  fmpStageRel fmpRestoreErase fmpRestoreEraseShape fmpReclaimDefs
  venomExecProofs venomInst venomWf indexedLists list rich_list alist finite_map

Theorem fmp_strip_lookup_block:
  lookup_block lbl (strip_dalloca_restores fn).fn_blocks =
    OPTION_MAP (\bb. bb with bb_instructions :=
      FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions)
      (lookup_block lbl fn.fn_blocks)
Proof
  simp[strip_dalloca_restores_def] >>
  qspec_tac (`fn.fn_blocks`, `bbs`) >>
  Induct >> simp[lookup_block_def, FIND_thm] >>
  gen_tac >> Cases_on `h.bb_label = lbl` >> fs[lookup_block_def]
QED

Triviality fmp_plan_alookup:
  (!v. MEM (key,v) alist <=> p = SOME v) ==> ALOOKUP alist key = p
Proof
  Cases_on `p` >> Cases_on `ALOOKUP alist key` >>
  simp[ALOOKUP_FAILS] >> rpt strip_tac >>
  metis_tac[ALOOKUP_MEM, ALOOKUP_FAILS]
QED

Theorem fmp_stage_plan_lookup:
  analyze_fmp_reclaims infos (strip_ctx_dalloca_restores ctx)
    (strip_dalloca_restores fn) = SOME plan /\
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  FLOOKUP (fmp_stage_plan infos ctx fn) (lbl,j) =
    if j < LENGTH bb.bb_instructions /\
       (EL j bb.bb_instructions).inst_opcode <> SETFMP
    then FLOOKUP plan (lbl,fmp_erased_index bb.bb_instructions j)
    else NONE
Proof
  strip_tac >>
  `wf_function (strip_dalloca_restores fn)` by
    gvs[analyze_fmp_reclaims_def, AllCaseEqs()] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks)` by
    (fs[wf_function_def] >> fs[fn_labels_def]) >>
  simp[fmp_stage_plan_def] >> irule fmp_plan_alookup >>
  simp[MEM_FLAT, MEM_MAP, MEM_MAPi, PULL_EXISTS] >>
  gen_tac >> eq_tac
  >- (disch_then (qx_choose_then `src_bb` (qx_choose_then `k` strip_assume_tac)) >>
      `lookup_block src_bb.bb_label fn.fn_blocks = SOME src_bb` by
        (irule MEM_lookup_block >> simp[]) >>
      Cases_on `(EL k src_bb.bb_instructions).inst_opcode = SETFMP` >> gvs[] >>
      Cases_on `FLOOKUP plan (src_bb.bb_label,fmp_erased_index src_bb.bb_instructions k)` >>
      gvs[]) >>
  strip_tac >>
  qexistsl [`bb`, `j`] >>
  drule lookup_block_MEM >> drule lookup_block_label >>
  simp[AllCaseEqs()]
QED

Theorem fmp_erased_index_suc:
  j < LENGTH xs ==>
  fmp_erased_index xs (SUC j) =
    fmp_erased_index xs j + (if (EL j xs).inst_opcode = SETFMP then 0 else 1)
Proof
  strip_tac >>
  simp[fmp_erased_index_def, arithmeticTheory.ADD1, TAKE_EL_SNOC, FILTER_SNOC] >>
  Cases_on `(EL j xs).inst_opcode = SETFMP` >> simp[]
QED

Theorem fmp_erased_index_le:
  fmp_erased_index xs j <= LENGTH (FILTER (\i. i.inst_opcode <> SETFMP) xs)
Proof
  `FILTER (\i. i.inst_opcode <> SETFMP) (TAKE j xs) ++
   FILTER (\i. i.inst_opcode <> SETFMP) (DROP j xs) =
   FILTER (\i. i.inst_opcode <> SETFMP) xs` by
    REWRITE_TAC[GSYM FILTER_APPEND, TAKE_DROP] >>
  pop_assum (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
  simp[fmp_erased_index_def]
QED

Theorem fmp_stage_tidx_erased_width:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  analyze_fmp_reclaims infos (strip_ctx_dalloca_restores ctx)
    (strip_dalloca_restores fn) = SOME plan /\
  j <= LENGTH bb.bb_instructions ==>
  fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions j =
    SUM (GENLIST (\k. (if (lbl,k) IN FDOM plan then 1 else 0) +
      (if (EL k (FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions)).inst_opcode
           = DALLOCA then 4 else 1))
      (fmp_erased_index bb.bb_instructions j))
Proof
  Induct_on `j`
  >- simp[fmp_stage_tidx_def, fmp_erased_index_def] >>
  strip_tac >>
  `j < LENGTH bb.bb_instructions` by decide_tac >>
  `j <= LENGTH bb.bb_instructions` by decide_tac >>
  qpat_x_assum `_ ==> _` (drule_all_then assume_tac) >>
  drule_all fmp_erased_index_suc >> strip_tac >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions (SUC j) =
   fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions j +
   (if (EL j bb.bb_instructions).inst_opcode = SETFMP then 0 else
      (if (lbl,j) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0) +
      (if (EL j bb.bb_instructions).inst_opcode = DALLOCA then 4 else 1))` by
    simp[NoAsms, fmp_stage_tidx_def, LET_THM, GENLIST, SUM_SNOC] >>
  Cases_on `(EL j bb.bb_instructions).inst_opcode = SETFMP` >- fs[] >>
  drule_all fmp_erased_index_insts >> strip_tac >>
  `((lbl,j) IN FDOM (fmp_stage_plan infos ctx fn)) <=>
   (lbl,fmp_erased_index bb.bb_instructions j) IN FDOM plan` by
    (drule_all fmp_stage_plan_lookup >> disch_then (qspec_then `j` mp_tac) >>
     Cases_on `(lbl,j) IN FDOM (fmp_stage_plan infos ctx fn)` >>
     Cases_on `(lbl,fmp_erased_index bb.bb_instructions j) IN FDOM plan` >>
     simp[FLOOKUP_DEF]) >>
  fs[] >>
  gvs[GSYM arithmeticTheory.ADD1, GENLIST, SUM_SNOC]
QED

Theorem fmp_erased_index_kept_prefix:
  EVERY (\i. i.inst_opcode <> SETFMP) prefix /\ LENGTH prefix <= j ==>
  fmp_erased_index (prefix ++ tail) j =
    LENGTH prefix + fmp_erased_index tail (j - LENGTH prefix)
Proof
  strip_tac >>
  `TAKE j prefix = prefix` by simp[TAKE_LENGTH_TOO_LONG] >>
  `FILTER (\i. i.inst_opcode <> SETFMP) prefix = prefix` by
    simp[FILTER_EQ_ID] >>
  simp[fmp_erased_index_def, TAKE_APPEND, FILTER_APPEND]
QED
