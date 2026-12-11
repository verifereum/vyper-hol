Theory fmpStageFmpStepsRetpcPrefix
Ancestors
  fmpStageControlLayout fmpStageRel fmpStepLayout fmpLowerDefs fmpLowerProps
  fmpRestoreErase fmpRestoreEraseEntry fmpRestoreEraseShape fmpRestoreErasePlan
  list rich_list finite_map callLayoutDefs irSupply venomInst

Theorem fmp_retpc_install_prefix[local]:
  split_fmp_entry fn = SOME (FmpEntryLayout users (SOME inst) suffix) /\
  analyze_fmp_reclaims infos ctx fn = SOME plan /\
  fmp_make_root_layout ctx fn info runner s0 =
    SOME (FmpRootLayout n root pc s1) /\
  fmp_lower_blocks infos ctx runner s1 (fmp_plan_to_alist fn plan) fn.fn_blocks =
    SOME (FmpBlocksResult blocks leftover s2) /\
  fmp_install_root ctx fn (FmpRootLayout n root pc s2) blocks = SOME (out,s3) ==>
  ?entry rest tail.
    out = entry::rest /\
    entry.bb_instructions =
      (if fn_is_context_entry ctx fn then
         users ++ OPTION_TO_LIST pc ++ OPTION_TO_LIST root ++ tail
       else users ++ OPTION_TO_LIST root ++ OPTION_TO_LIST pc ++ tail)
Proof
  strip_tac >>
  drule_all fmp_make_root_layout_prefix >> strip_tac >> gvs[] >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >> gvs[] >>
  `entry.bb_instructions = users ++ OPTION_TO_LIST (SOME inst) ++ tail` by
    simp[OPTION_TO_LIST_def] >>
  `(pc = NONE <=> (SOME inst : instruction option) = NONE)` by simp[] >>
  drule_all fmp_install_root_exact_prefix >> strip_tac >> gvs[] >> metis_tac[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  simp[fmp_stage_lowered_def, fmp_lower_function_with_info_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  drule fmp_checked_seal_some >> strip_tac >> gvs[fmp_seal_def]
  >- (drule split_fmp_entry_reconstruct >> simp[] >> metis_tac[]) >>
  Cases_on `root_layout` >> gvs[] >>
  drule_all fmp_retpc_install_prefix >>
  gvs[fmp_make_root_layout_def, OPTION_TO_LIST_def]
QED
*)
Theorem fmp_retpc_lowered_no_root_prefix:
  fmp_stage_lowered infos ctx runner fn fn' /\
  split_fmp_entry fn = SOME (FmpEntryLayout users (SOME inst) suffix) /\
  fn.fn_fmp_signature = NONE /\
  FLOOKUP infos fn.fn_name = SOME info /\ ~info.fi_needs_fmp ==>
  ?entry rest tail. fn'.fn_blocks = entry::rest /\
    entry.bb_instructions = users ++ [inst] ++ tail
Proof
  strip_tac >> drule fmp_split_entry_strip >> strip_tac >>
  Cases_on `info.fi_publishes_fmp`
  >- (drule fmp_control_rewrite >> simp[] >> strip_tac >> gvs[] >>
      drule_all fmp_retpc_install_prefix >>
      qpat_x_assum `fmp_make_root_layout _ _ _ _ _ = _` mp_tac >>
      simp[fmp_make_root_layout_def] >> strip_tac >> gvs[] >>
      Cases_on `fn_is_context_entry ctx fn` >>
      simp[OPTION_TO_LIST_def, fmp_install_entry_roots_def, FLOOKUP_EMPTY, MAP_ID] >>
      metis_tac[]) >>
  qpat_x_assum `fmp_stage_lowered _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_lowered_def, LET_THM]) >>
  qpat_x_assum `erase_dalloca_restores _ _ = _` kall_tac >>
  `(strip_dalloca_restores fn).fn_fmp_signature = NONE` by
    simp[strip_dalloca_restores_def] >>
  qpat_x_assum `fmp_lower_function_with_info _ _ _ _ = _` mp_tac >>
  simp[fmp_lower_function_with_info_def, AllCaseEqs(), LET_THM] >> strip_tac >>
  gvs[fmp_strip_fn_name] >> drule fmp_checked_seal_some >> strip_tac >> gvs[fmp_seal_def] >>
  qpat_assum `split_fmp_entry (strip_dalloca_restores _) = _`
    (mp_tac o MATCH_MP split_fmp_entry_reconstruct) >> simp[] >>
  strip_tac >> qexistsl_tac [`entry`, `rest`,
    `FILTER (\i. i.inst_opcode <> SETFMP) suffix`] >> simp[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  simp[fmp_stage_lowered_def, fmp_lower_function_with_info_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  drule fmp_checked_seal_some >> strip_tac >> gvs[fmp_seal_def] >>
  Cases_on `root_layout` >> gvs[] >>
  drule_all fmp_retpc_install_prefix >>
  gvs[fmp_make_root_layout_def, AllCaseEqs(), OPTION_TO_LIST_def] >>
  metis_tac[]
QED
*)
Theorem fmp_retpc_lowered_root_prefix:
  fmp_stage_lowered infos ctx runner fn fn' /\
  split_fmp_entry fn = SOME (FmpEntryLayout users (SOME inst) suffix) /\
  fn.fn_fmp_signature = NONE /\ ~fn_is_context_entry ctx fn /\
  FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp ==>
  ?entry rest tail id. fn'.fn_blocks = entry::rest /\
    entry.bb_instructions = users ++
      [mk_inst id FMP_PARAM [Lit (n2w (LENGTH users))] [runner];
       set_param_index (SUC (LENGTH users)) inst] ++ tail
Proof
  strip_tac >> drule fmp_split_entry_strip >> strip_tac >>
  drule fmp_control_rewrite >> simp[] >> strip_tac >> gvs[fmp_strip_context_entry] >>
  drule_all fmp_retpc_install_prefix >>
  qpat_x_assum `fmp_make_root_layout _ _ _ _ _ = _` mp_tac >>
  simp[fmp_make_root_layout_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  simp[OPTION_TO_LIST_def, fmp_install_entry_roots_def, FLOOKUP_EMPTY, MAP_ID] >> metis_tac[]
QED

Theorem fmp_retpc_lowered_entry_label:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn'.fn_blocks = entry::rest ==>
  fn_entry_label fn = SOME entry.bb_label
Proof
  simp[fmp_stage_lowered_def] >> strip_tac >>
  `fmp_lower_function (strip_ctx_dalloca_restores ctx) sp
     (strip_dalloca_restores fn) = SOME (fn',sp')` by
    simp[fmp_lower_function_def] >>
  drule fmp_lower_function_preserves_entry_label >>
  simp[fn_entry_label_def, entry_block_def]
QED

Theorem fmp_retpc_root_location:
  split_fmp_entry fn = SOME (FmpEntryLayout users (SOME inst) suffix) /\
  fn.fn_blocks = entry::rest /\ fn.fn_fmp_signature = NONE /\
  ~fn_is_context_entry ctx fn /\
  FLOOKUP infos fn.fn_name = SOME info ==>
  fmp_stage_root infos ctx fn =
    if info.fi_needs_fmp then SOME (entry.bb_label,SUC (LENGTH users)) else NONE
Proof
  strip_tac >> simp[fmp_stage_root_def] >>
  Cases_on `info.fi_needs_fmp` >> simp[]
QED

Theorem fmp_retpc_prefix_plan_absent:
  split_fmp_entry fn = SOME (FmpEntryLayout users (SOME inst) suffix) /\
  fn.fn_blocks = entry::rest /\ n <= LENGTH users ==>
  ~((entry.bb_label,n) IN FDOM (fmp_stage_plan infos ctx fn))
Proof
  strip_tac >>
  qabbrev_tac `efn = strip_dalloca_restores fn` >>
  qabbrev_tac `ectx = strip_ctx_dalloca_restores ctx` >>
  Cases_on `analyze_fmp_reclaims infos ectx efn`
  >- fs[fmp_stage_plan_def, Abbr `efn`, Abbr `ectx`] >>
  rename1 `analyze_fmp_reclaims infos ectx efn = SOME plan` >>
  `lookup_block entry.bb_label fn.fn_blocks = SOME entry` by
    simp[lookup_block_def, FIND_thm] >>
  drule fmp_split_entry_strip >> strip_tac >>
  mp_tac (Q.INST [`retpc` |-> `SOME inst`] split_fmp_entry_parameter_prefix) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`retpc` |-> `SOME inst`] split_fmp_entry_reconstruct) >>
  simp[] >> strip_tac >>
  `fmp_erased_index entry.bb_instructions n = n` by
    (simp[fmp_erased_index_def, TAKE_APPEND1] >>
     `EVERY (\i. i.inst_opcode <> SETFMP) users` by
       (fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> gvs[]) >>
     `FILTER (\i. i.inst_opcode <> SETFMP) (TAKE n users) = TAKE n users` by
       (simp[FILTER_EQ_ID] >> metis_tac[EVERY_TAKE]) >>
     simp[]) >>
  `FLOOKUP plan (entry.bb_label,n) = NONE` by
    (qabbrev_tac `ebb = entry with bb_instructions :=
       FILTER (\i. i.inst_opcode <> SETFMP) entry.bb_instructions` >>
     `?rest'. efn.fn_blocks = ebb::rest'` by
       simp[Abbr `efn`, Abbr `ebb`, strip_dalloca_restores_def] >>
     `split_fmp_entry efn =
        SOME (FmpEntryLayout users (SOME inst) (FILTER (\i. i.inst_opcode <> SETFMP) suffix))` by
       simp[Abbr `efn`] >>
     mp_tac (Q.INST [`fn` |-> `efn`, `ctx` |-> `ectx`,
       `entry` |-> `ebb`, `rest` |-> `rest'`, `oldpc` |-> `SOME inst`,
       `suffix` |-> `FILTER (\i. i.inst_opcode <> SETFMP) suffix`]
       fmp_control_prefix_plan_absent) >>
     simp[OPTION_TO_LIST_def] >> disch_then (qspec_then `n` mp_tac) >>
     simp[Abbr `ebb`]) >>
  unabbrev_all_tac >>
  drule_all fmp_stage_plan_lookup >>
  disch_then (qspec_then `n` mp_tac) >>
  simp[] >> strip_tac >> fs[FLOOKUP_DEF]
QED
