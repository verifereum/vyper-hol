Theory fmpRestoreEraseEntry
Ancestors
  fmpRestoreEraseCertified fmpRestoreErasePlan fmpStageReclaimFresh fmpRestoreErase
  fmpStepLayout fmpLowerReclaimPlan fmpReclaimDefs fmpLowerDefs fmpStageRel
  callLayoutDefs fmpWfDefs venomWf venomInst list rich_list

Triviality filter_prefix_unchanged:
  !xs pre suffix. FILTER keep xs = pre ++ suffix /\
    (!k. k < LENGTH xs /\ ~keep (EL k xs) ==>
         LENGTH pre <= LENGTH (FILTER keep (TAKE k xs))) ==>
    ?tail. xs = pre ++ tail /\ FILTER keep tail = suffix
Proof
  Induct_on `xs` >> simp[] >>
  gen_tac >> rename1 `keep x` >> gen_tac >>
  Cases_on `pre` >> simp[] >> gen_tac >>
  strip_tac >>
  `keep x` by
    (qpat_x_assum `!k. k < SUC (LENGTH xs) /\ _ ==> _`
       (qspec_then `0` mp_tac) >> simp[]) >>
  gvs[] >>
  first_x_assum irule >> simp[] >>
  gen_tac >>
  qpat_x_assum `!k. k < SUC (LENGTH xs) /\ _ ==> _`
    (qspec_then `SUC k` mp_tac) >> simp[]
QED

Triviality fmp_entry_restore_after_prefix:
  erase_dalloca_restores infos fn = strip_dalloca_restores fn /\
  fn.fn_blocks = bb::bbs /\ wf_function (strip_dalloca_restores fn) /\
  FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions = prefix ++ suffix /\
  EVERY (\i. i.inst_opcode <> DALLOCA) prefix /\
  k < LENGTH bb.bb_instructions /\ (EL k bb.bb_instructions).inst_opcode = SETFMP ==>
  LENGTH prefix <= fmp_erased_index bb.bb_instructions k
Proof
  strip_tac >> CCONTR_TAC >>
  `MEM (0,k) (certified_dalloca_restores infos fn)` by
    (irule fmp_erased_restore_certified >> simp[]) >>
  drule fmp_certified_restore_point >> strip_tac >> gvs[] >>
  qabbrev_tac `efn = strip_dalloca_restores fn` >>
  qabbrev_tac `ebb = bb with bb_instructions :=
    FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions` >>
  qabbrev_tac `eidx = fmp_erased_index bb.bb_instructions k` >>
  `entry_block efn = SOME ebb /\ MEM ebb efn.fn_blocks` by
    simp[Abbr `efn`, Abbr `ebb`, strip_dalloca_restores_def, entry_block_def] >>
  drule_all reclaim_fresh_entry >> strip_tac >>
  `eidx <= LENGTH ebb.bb_instructions /\
   !j. j < eidx ==> (EL j ebb.bb_instructions).inst_opcode <> DALLOCA` by
    (fs[Abbr `ebb`, EVERY_EL, EL_APPEND1] >> rpt strip_tac >> res_tac >> simp[]) >>
  drule_all fmp_reclaim_stack_at_dalloca_free_prefix >> strip_tac >>
  fs[fmp_restore_point_ok_def, Abbr `ebb`]
QED

Triviality fmp_entry_swap_tail:
  !prefix k acc xs ys.
    EVERY (\i. is_param_opcode i.inst_opcode) prefix /\
    no_param_insts xs /\ no_param_insts ys /\
    split_fmp_entry_from k acc (prefix ++ xs) = SOME (FmpEntryLayout users retpc xs) ==>
    split_fmp_entry_from k acc (prefix ++ ys) = SOME (FmpEntryLayout users retpc ys)
Proof
  Induct
  >- (rpt gen_tac >> Cases_on `xs` >> Cases_on `ys` >>
      rw[no_param_insts_def, split_fmp_entry_from_def] >> gvs[is_param_opcode_def]) >>
  simp[Once split_fmp_entry_from_def, no_param_insts_def, APPEND] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = PARAM` >> gvs[split_fmp_entry_from_def] >>
  Cases_on `h.inst_opcode = FMP_PARAM` >> gvs[] >>
  Cases_on `h.inst_opcode = RETPC_PARAM` >> gvs[is_param_opcode_def, no_param_insts_def] >>
  metis_tac[]
QED

Theorem fmp_split_entry_strip:
  split_fmp_entry fn = SOME (FmpEntryLayout users pc tail) ==>
  split_fmp_entry (strip_dalloca_restores fn) =
    SOME (FmpEntryLayout users pc (FILTER (\i. i.inst_opcode <> SETFMP) tail))
Proof
  strip_tac >>
  drule split_fmp_entry_parameter_prefix >> strip_tac >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  qabbrev_tac `prefix = users ++ OPTION_TO_LIST pc` >>
  `entry.bb_instructions = prefix ++ tail` by
    (Cases_on `pc` >> fs[Abbr `prefix`, OPTION_TO_LIST_def]) >>
  `EVERY (\i. is_param_opcode i.inst_opcode) prefix` by
    (Cases_on `pc` >>
     gvs[Abbr `prefix`, OPTION_TO_LIST_def, EVERY_MEM, is_param_opcode_iff] >>
     metis_tac[]) >>
  `FILTER (\i. i.inst_opcode <> SETFMP) prefix = prefix` by
    (fs[FILTER_EQ_ID, EVERY_MEM, is_param_opcode_iff] >>
     rpt strip_tac >> res_tac >> gvs[]) >>
  `split_fmp_entry_from 0 [] (prefix ++ tail) = SOME (FmpEntryLayout users pc tail)` by
    fs[split_fmp_entry_def] >>
  `no_param_insts tail` by metis_tac[fmp_split_tail_no_param] >>
  simp[split_fmp_entry_def, strip_dalloca_restores_def, FILTER_APPEND] >>
  irule fmp_entry_swap_tail >>
  fs[no_param_insts_def, EVERY_MEM, MEM_FILTER] >>
  qexists_tac `tail` >> Cases_on `pc` >> fs[Abbr `prefix`, OPTION_TO_LIST_def]
QED

Theorem fmp_checked_split_raw_entry:
  erase_dalloca_restores infos fn = strip_dalloca_restores fn /\
  wf_function (strip_dalloca_restores fn) /\
  split_fmp_entry (strip_dalloca_restores fn) = SOME (FmpEntryLayout users pc suffix) ==>
  ?bb bbs tail.
    fn.fn_blocks = bb::bbs /\
    split_fmp_entry fn = SOME (FmpEntryLayout users pc tail) /\
    bb.bb_instructions = users ++ OPTION_TO_LIST pc ++ tail /\
    FILTER (\i. i.inst_opcode <> SETFMP) tail = suffix
Proof
  strip_tac >>
  drule split_fmp_entry_parameter_prefix >> strip_tac >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  Cases_on `fn.fn_blocks` >> gvs[strip_dalloca_restores_def] >>
  qabbrev_tac `prefix = users ++ OPTION_TO_LIST pc` >>
  `FILTER (\i. i.inst_opcode <> SETFMP) h.bb_instructions = prefix ++ suffix` by
    (Cases_on `pc` >> gvs[Abbr `prefix`, OPTION_TO_LIST_def]) >>
  `EVERY (\i. is_param_opcode i.inst_opcode) prefix /\
   EVERY (\i. i.inst_opcode <> DALLOCA) prefix` by
    (Cases_on `pc` >> gvs[Abbr `prefix`, OPTION_TO_LIST_def, EVERY_MEM] >>
     metis_tac[is_param_opcode_def]) >>
  `?tail. h.bb_instructions = prefix ++ tail /\
          FILTER (\i. i.inst_opcode <> SETFMP) tail = suffix` by
    (irule filter_prefix_unchanged >> simp[GSYM fmp_erased_index_def] >>
     rpt strip_tac >> irule fmp_entry_restore_after_prefix >>
     first_assum (irule_at Any) >> simp[] >>
     qexistsl_tac [`infos`, `fn`, `t`] >> fs[strip_dalloca_restores_def]) >>
  `split_fmp_entry_from 0 [] (prefix ++ suffix) =
     SOME (FmpEntryLayout users pc suffix)` by
    fs[split_fmp_entry_def, strip_dalloca_restores_def] >>
  `no_param_insts suffix` by metis_tac[fmp_split_tail_no_param] >>
  `no_param_insts tail` by
    (qpat_x_assum `FILTER _ tail = suffix` (SUBST_ALL_TAC o GSYM) >>
     fs[no_param_insts_def, EVERY_MEM, MEM_FILTER] >>
     rpt gen_tac >> strip_tac >>
     rename1 `MEM inst tail` >>
     Cases_on `inst.inst_opcode = SETFMP` >> gvs[is_param_opcode_def]) >>
  qexists_tac `tail` >>
  simp[split_fmp_entry_def, GSYM markerTheory.Abbrev_def] >>
  irule fmp_entry_swap_tail >> metis_tac[]
QED

Theorem fmp_strip_context_entry[simp]:
  fn_is_context_entry (strip_ctx_dalloca_restores ctx) (strip_dalloca_restores fn) =
  fn_is_context_entry ctx fn
Proof
  simp[fn_is_context_entry_def, strip_ctx_dalloca_restores_def, strip_dalloca_restores_def]
QED

Theorem fmp_stage_root_strip:
  erase_dalloca_restores infos fn = strip_dalloca_restores fn /\
  wf_function (strip_dalloca_restores fn) /\
  IS_SOME (split_fmp_entry (strip_dalloca_restores fn)) ==>
  fmp_stage_root infos (strip_ctx_dalloca_restores ctx) (strip_dalloca_restores fn) =
    fmp_stage_root infos ctx fn
Proof
  Cases_on `split_fmp_entry (strip_dalloca_restores fn)` >> simp[] >>
  Cases_on `x` >> strip_tac >>
  drule_all fmp_checked_split_raw_entry >> strip_tac >>
  gvs[fmp_stage_root_def, strip_dalloca_restores_def]
QED
