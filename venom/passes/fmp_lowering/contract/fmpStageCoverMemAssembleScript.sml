(* Predicate-parametric assembly of the inserted-index classification. *)
Theory fmpStageCoverMemAssemble
Ancestors
  venomPassDispatcher
  fmpStageCoverMemWalk fmpStageCoverMemRoot fmpStageControl fmpStageControlLayout
  fmpStageControlWalk fmpStageRel fmpStepLayout fmpLowerDefs
  fmpLowerProps fmpReclaimDefs fmpWfDefs venomInst venomWf
  list rich_list finite_map

Theorem fmp_cover_tidx_no_setfmp[local]:
  EVERY (\inst. inst.inst_opcode <> SETFMP) xs /\ n <= LENGTH xs ==>
  fmp_stage_tidx plan NONE lbl xs n =
    SUM (GENLIST (\j. (if (lbl,j) IN FDOM plan then 1 else 0) +
                      (if (EL j xs).inst_opcode = DALLOCA then 4 else 1)) n)
Proof
  Induct_on `n` >- simp[fmp_stage_tidx_def] >>
  strip_tac >>
  `(EL n xs).inst_opcode <> SETFMP` by fs[EVERY_EL] >>
  `n <= LENGTH xs` by decide_tac >>
  first_x_assum (drule_then assume_tac) >>
  fs[fmp_stage_tidx_def, GENLIST, SUM_SNOC]
QED

Theorem fmp_cover_walk_interval[local]:
  fmp_lower_indexed infos ctx runner lbl 0 s rs xs = SOME (out,left,s') /\
  EVERY (\inst. inst.inst_opcode <> SETFMP) xs /\
  ALL_DISTINCT (MAP FST rs) /\
  (!j b. MEM ((lbl,j),b) rs <=> FLOOKUP plan (lbl,j) = SOME b) /\
  P ASSIGN /\ P ADD /\ P NOT /\ P AND /\ P BUMP /\ P RETPC_PARAM /\
  idx < LENGTH xs /\
  fmp_stage_tidx plan NONE lbl xs idx <= i /\
  i < fmp_stage_tidx plan NONE lbl xs (SUC idx) /\
  (i = fmp_stage_tidx plan NONE lbl xs idx +
       (if (lbl,idx) IN FDOM plan then 1 else 0) ==>
   MEM (EL idx xs).inst_opcode [DALLOCA; RETPC_PARAM]) ==>
  i < LENGTH out /\ P (EL i out).inst_opcode
Proof
  strip_tac >>
  drule fmp_control_walk_suffix >>
  disch_then (qspecl_then [`plan`, `idx`] mp_tac) >> simp[] >>
  strip_tac >>
  `DROP idx xs = EL idx xs :: DROP (SUC idx) xs` by simp[DROP_CONS_EL] >>
  qpat_x_assum `DROP idx xs = _` SUBST_ALL_TAC >>
  `idx <= LENGTH xs /\ SUC idx <= LENGTH xs` by decide_tac >>
  `fmp_stage_tidx plan NONE lbl xs (SUC idx) =
   fmp_stage_tidx plan NONE lbl xs idx +
   ((if (lbl,idx) IN FDOM plan then 1 else 0) +
    (if (EL idx xs).inst_opcode = DALLOCA then 4 else 1))` by
    simp[fmp_cover_tidx_no_setfmp, GENLIST, SUM_SNOC] >>
  qmatch_asmsub_abbrev_tac `SOME (tail,left,s')` >>
  `DROP (fmp_stage_tidx plan NONE lbl xs idx) out = tail` by
    simp[fmp_cover_tidx_no_setfmp, Abbr `tail`] >>
  qabbrev_tac `pos = fmp_stage_tidx plan NONE lbl xs idx` >>
  `i - pos < LENGTH tail /\ P (EL (i - pos) tail).inst_opcode` by
    (drule fmp_cover_walk_chunk >>
     disch_then (qspecl_then [`i - pos`, `plan`, `P`] mp_tac) >>
     simp[] >>
     (impl_tac >-
        (Cases_on `(lbl,idx) IN FDOM plan` >>
         Cases_on `(EL idx xs).inst_opcode = DALLOCA` >> fs[])) >>
     simp[]) >>
  qpat_x_assum `DROP pos out = tail` (SUBST_ALL_TAC o SYM) >>
  `i < LENGTH out` by (fs[LENGTH_DROP] >> decide_tac) >>
  `i - pos + pos = i` by decide_tac >>
  fs[listTheory.EL_DROP]
QED

(* Once the unchanged prefix is passed, erased instructions in the suffix
   can stop the index from growing, but cannot take it below the cutoff. *)
Theorem fmp_cover_tidx_prefix[local]:
  EVERY (\x. ~MEM x.inst_opcode [DALLOCA; SETFMP]) prefix /\
  (!j. j < LENGTH prefix ==> FLOOKUP plan (lbl,j) = NONE) ==>
  (!n. n <= LENGTH prefix ==>
       fmp_stage_tidx plan NONE lbl (prefix ++ suffix) n = n) /\
  (!n. LENGTH prefix <= n ==>
       LENGTH prefix <= fmp_stage_tidx plan NONE lbl (prefix ++ suffix) n)
Proof
  strip_tac >> conj_tac
  >- (Induct >- simp[fmp_stage_tidx_def] >> strip_tac >>
      `n < LENGTH prefix` by decide_tac >>
      `fmp_stage_tidx plan NONE lbl (prefix ++ suffix) n = n` by fs[] >>
      `FLOOKUP plan (lbl,n) = NONE` by fs[] >>
      `~((lbl,n) IN FDOM plan)` by fs[FLOOKUP_DEF] >>
      `~MEM (EL n (prefix ++ suffix)).inst_opcode [DALLOCA; SETFMP]` by
        (simp[EL_APPEND1] >> fs[EVERY_EL]) >>
      `fmp_stage_tidx plan NONE lbl (prefix ++ suffix) (SUC n) =
       SUC (fmp_stage_tidx plan NONE lbl (prefix ++ suffix) n)` by
        (irule fmp_stage_tidx_suc >> fs[]) >>
      fs[]) >>
  rpt strip_tac >>
  `EVERY (\x. x.inst_opcode <> SETFMP) prefix` by fs[EVERY_MEM] >>
  `LENGTH prefix <= fmp_erased_index (prefix ++ suffix) n` by
    simp[fmpRestoreErasePlanTheory.fmp_erased_index_kept_prefix] >>
  `fmp_erased_index (prefix ++ suffix) n <=
   fmp_stage_tidx plan NONE lbl (prefix ++ suffix) n` by
    simp[fmpRestoreEraseTheory.fmp_erased_index_def, fmp_control_tidx_lower] >>
  decide_tac
QED

Theorem fmp_cover_root_splice[local]:
  EVERY (\x. ~MEM x.inst_opcode [DALLOCA; SETFMP]) (users ++ old) /\
  (!j. j < LENGTH users + LENGTH old ==> FLOOKUP plan (lbl,j) = NONE) /\
  LENGTH middle = LENGTH old + 1 /\ EVERY (\x. P x.inst_opcode) middle /\
  (!k h. k < LENGTH (users ++ old ++ suffix) /\
    fmp_stage_tidx plan NONE lbl (users ++ old ++ suffix) k <= h /\
    h < fmp_stage_tidx plan NONE lbl (users ++ old ++ suffix) (SUC k) /\
    (h = fmp_stage_tidx plan NONE lbl (users ++ old ++ suffix) k +
      (if (lbl,k) IN FDOM plan then 1 else 0) ==>
      MEM (EL k (users ++ old ++ suffix)).inst_opcode [DALLOCA; RETPC_PARAM]) ==>
    h < LENGTH (users ++ old ++ tail) /\
    P (EL h (users ++ old ++ tail)).inst_opcode) /\
  idx < LENGTH (users ++ old ++ suffix) /\
  (if idx = 0 then 0 else fmp_stage_tidx plan
    (SOME (lbl,LENGTH users + LENGTH old)) lbl (users ++ old ++ suffix) idx) <= i /\
  i < fmp_stage_tidx plan (SOME (lbl,LENGTH users + LENGTH old)) lbl
    (users ++ old ++ suffix) (SUC idx) /\
  (i = fmp_stage_tidx plan (SOME (lbl,LENGTH users + LENGTH old)) lbl
    (users ++ old ++ suffix) idx + (if (lbl,idx) IN FDOM plan then 1 else 0) ==>
    MEM (EL idx (users ++ old ++ suffix)).inst_opcode [DALLOCA; RETPC_PARAM]) ==>
  i < LENGTH (users ++ middle ++ tail) /\
  P (EL i (users ++ middle ++ tail)).inst_opcode
Proof
  strip_tac >>
  qabbrev_tac `rp = LENGTH users + LENGTH old` >>
  qabbrev_tac `q = \n. fmp_stage_tidx plan NONE lbl (users ++ old ++ suffix) n` >>
  `!n. fmp_stage_tidx plan (SOME (lbl,rp)) lbl (users ++ old ++ suffix) n =
    q n + (if rp <= n then 1 else 0)` by simp[Abbr `q`, fmp_stage_tidx_def] >>
  `(!n. n <= rp ==> q n = n) /\ (!n. rp <= n ==> rp <= q n)` by
    (unabbrev_all_tac >>
     BETA_TAC >> pure_rewrite_tac[GSYM LENGTH_APPEND, listTheory.APPEND_ASSOC] >>
     irule fmp_cover_tidx_prefix >> simp[]) >>
  `q 0 = 0` by simp[Abbr `q`, fmp_stage_tidx_def] >>
  `q idx <= i` by (Cases_on `idx = 0` >> fs[]) >>
  Cases_on `i < LENGTH users`
  >- (`i < rp` by fs[Abbr `rp`] >>
      `idx < rp` by (spose_not_then assume_tac >> `rp <= q idx` by fs[] >> decide_tac) >>
      `SUC idx <= rp` by decide_tac >>
      `q idx = idx /\ q (SUC idx) = SUC idx` by fs[] >>
      `i = idx` by (Cases_on `rp <= SUC idx` >> fs[] >> decide_tac) >>
      `i < LENGTH (users ++ old ++ tail) /\
       P (EL i (users ++ old ++ tail)).inst_opcode` by
        (qpat_x_assum `!k h. _` (qspecl_then [`idx`, `i`] mp_tac) >>
         (impl_tac >- (fs[Abbr `q`] >> metis_tac[])) >> simp[]) >>
      gvs[EL_APPEND1]) >>
  Cases_on `i < LENGTH users + LENGTH middle`
  >- (`i - LENGTH users < LENGTH middle` by fs[] >>
      `P (EL (i - LENGTH users) middle).inst_opcode` by
        (qpat_x_assum `EVERY _ middle` mp_tac >>
         pure_rewrite_tac[EVERY_EL] >> simp[]) >>
      simp[EL_APPEND, EL_APPEND1]) >>
  `rp + 1 <= i` by fs[Abbr `rp`] >>
  `rp <= idx` by
    (spose_not_then assume_tac >>
     `SUC idx <= rp` by fs[] >>
     `q (SUC idx) = SUC idx` by fs[] >>
     Cases_on `rp <= SUC idx` >> fs[]) >>
  `q idx <= i - 1 /\ i - 1 < q (SUC idx)` by
    (Cases_on `idx = 0` >> fs[]) >>
  `i - 1 < LENGTH (users ++ old ++ tail) /\
   P (EL (i - 1) (users ++ old ++ tail)).inst_opcode` by
    (qpat_x_assum `!k h. _` (qspecl_then [`idx`, `i-1`] mp_tac) >>
     (impl_tac >-
       (conj_tac >- fs[] >>
        conj_tac >- fs[Abbr `q`] >>
        conj_tac >- fs[Abbr `q`] >> strip_tac >>
        `i = q idx + 1 + (if (lbl,idx) IN FDOM plan then 1 else 0)` by
          (Cases_on `(lbl,idx) IN FDOM plan` >> fs[Abbr `q`]) >>
        fs[Abbr `q`])) >> simp[]) >>
  `i - 1 - rp = i - (LENGTH users + LENGTH middle)` by fs[Abbr `rp`] >>
  `~(i - 1 < LENGTH users + LENGTH old)` by fs[Abbr `rp`] >>
  `~(i < LENGTH users + LENGTH middle)` by fs[] >>
  fs[EL_APPEND, Abbr `rp`] >> gvs[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt gen_tac >> strip_tac >> fs[] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    (fs[lookup_block_def] >> imp_res_tac stackPlanGenTheory.FIND_SOME_MEM >> gvs[]) >>
  Cases_on `fn.fn_fmp_signature = NONE /\
    ?info. FLOOKUP infos fn.fn_name = SOME info /\
      (info.fi_needs_fmp \/ info.fi_publishes_fmp)`
  >- (fs[] >> (drule fmp_control_rewrite >> simp[] >> strip_tac >>
      drule split_fmp_entry_reconstruct >> strip_tac >>
      drule_all fmp_control_root_layout >> strip_tac >>
      drule_all fmp_control_checked_walk >> strip_tac >>
      drule_all fmp_lower_blocks_checked_entry_prefix >>
      disch_then (qx_choosel_then [`lentry`, `lrest`, `tail`]
        strip_assume_tac) >>
      drule fmp_lower_blocks_preserves_labels >> simp[] >> strip_tac >>
      drule fmp_cover_walk_interval >>
      disch_then (qspec_then `fmp_stage_plan infos ctx fn` mp_tac) >>
      simp[] >> disch_then (mk_asm "raw") >>
      qpat_x_assum `blocks = _` SUBST_ALL_TAC >>
      reverse (Cases_on `lbl = entry.bb_label`)
      >- (`lookup_block lbl fn'.fn_blocks = SOME (bb with bb_instructions := code)` by
            (drule fmp_control_install_other >> simp[] >> metis_tac[]) >>
          `!n. fmp_stage_tidx (fmp_stage_plan infos ctx fn)
             (fmp_stage_root infos ctx fn) lbl bb.bb_instructions n =
             fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions n` by
            (Cases_on `root = NONE` >> gvs[fmp_stage_tidx_def]) >>
          `fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions idx <= i` by
            (Cases_on `idx = 0` >> gvs[fmp_stage_tidx_def]) >>
          asm "raw" (qspecl_then [`idx`, `i`, `P`] mp_tac) >>
          simp[] >> (impl_tac >- fs[]) >> strip_tac >>
          simp[]) >>
      `bb = entry` by
        (qpat_x_assum `lookup_block lbl fn.fn_blocks = SOME bb` mp_tac >>
         simp[lookup_block_def, FIND_thm]) >>
      `code = lentry.bb_instructions` by
        (qpat_x_assum `lookup_block bb.bb_label (lentry::lrest) = _` mp_tac >>
         simp[lookup_block_def, FIND_thm, basic_block_accfupds] >>
         strip_tac >>
         qpat_x_assum `lentry = _` SUBST_ALL_TAC >>
         fs[basic_block_accfupds]) >>
      Cases_on `root = NONE`
      >- (`newpc = oldpc` by metis_tac[] >>
          `fn'.fn_blocks = lentry::lrest` by
            (irule fmp_control_install_no_root >>
             qexistsl_tac [`ctx`, `fn`, `oldpc`, `s2`, `s2`, `tail`, `users`] >>
             Cases_on `oldpc` >> fs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
          `fmp_stage_root infos ctx fn = NONE` by fs[] >>
          `fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions idx <= i` by
            (Cases_on `idx = 0` >> gvs[fmp_stage_tidx_def]) >>
          asm "raw" (qspecl_then [`idx`, `i`, `P`] mp_tac) >>
          simp[] >> (impl_tac >- fs[]) >> strip_tac >>
          qexists_tac `lentry` >>
          simp[lookup_block_def, FIND_thm]) >>
      `lentry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
        (Cases_on `oldpc` >> fs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
      `fmp_install_root ctx fn (FmpRootLayout (LENGTH users) root newpc s1)
        (lentry::lrest) = SOME (fn'.fn_blocks,s1)` by
        (drule_all fmp_install_root_exact_prefix >>
         strip_tac >> fs[]) >>
      `EVERY (\x. P x.inst_opcode) (OPTION_TO_LIST oldpc)` by
        (Cases_on `oldpc` >> simp[callLayoutDefsTheory.OPTION_TO_LIST_def] >>
         drule split_fmp_entry_retpc_opcode >> simp[]) >>
      drule_at (Pos hd) fmp_cover_root_middle >>
      disch_then drule >> simp[] >> disch_then drule >>
      simp[] >> strip_tac >>
      first_x_assum (drule_then (qspec_then `P` mp_tac)) >>
      impl_tac >- fs[] >> strip_tac >>
      `!j. j < LENGTH users + LENGTH (OPTION_TO_LIST oldpc) ==>
        FLOOKUP (fmp_stage_plan infos ctx fn) (lbl,j) = NONE` by
        (metis_tac[fmp_control_prefix_plan_absent]) >>
      `EVERY (\x. MEM x.inst_opcode [PARAM; RETPC_PARAM; FMP_PARAM])
         (users ++ OPTION_TO_LIST oldpc)` by
        (drule split_fmp_entry_parameter_prefix >>
         Cases_on `oldpc` >> fs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
      `bb.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ suffix` by
        (Cases_on `oldpc` >> fs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
      `EVERY (\x. x.inst_opcode <> DALLOCA) (users ++ OPTION_TO_LIST oldpc)` by
        (qpat_x_assum `EVERY (\x. MEM x.inst_opcode _) _` mp_tac >>
         pure_rewrite_tac[EVERY_MEM] >> strip_tac >> gen_tac >>
         disch_tac >> first_x_assum drule >> strip_tac >> gvs[]) >>
      `LENGTH (OPTION_TO_LIST root) = 1` by
        (Cases_on `root` >> fs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
      `i < LENGTH (users ++ middle ++ tail) /\
       P (EL i (users ++ middle ++ tail)).inst_opcode` suffices_by
        (strip_tac >> qexists_tac `lentry with bb_instructions := users ++ middle ++ tail` >>
         gvs[lookup_block_def, FIND_thm, basic_block_accfupds]) >>
      irule fmp_cover_root_splice >> conj_tac >- (first_assum ACCEPT_TAC) >>
      qexistsl_tac [`idx`, `lbl`, `OPTION_TO_LIST oldpc`,
        `fmp_stage_plan infos ctx fn`, `suffix`] >>
      conj_tac
      >- (rpt gen_tac >> strip_tac >>
          asm "raw" (qspecl_then [`k`, `h`, `P`] mp_tac) >>
          fs[] >> metis_tac[]) >>
      fs[])) >>
  drule_all fmp_stage_unlowered >> strip_tac >>
  `no_raw_fmp_ops fn` by
    (fs[fmp_stage_lowered_def] >>
     gvs[fmp_lower_function_with_info_def, AllCaseEqs()] >>
     irule fmp_no_need_input_no_raw >> metis_tac[]) >>
  `!j. j < LENGTH bb.bb_instructions ==> (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
    (rpt strip_tac >>
     gvs[no_raw_fmp_ops_def, fn_insts_def, fn_insts_blocks_def,
         MEM_FLAT, MEM_MAP, is_raw_fmp_opcode_def] >>
     `MEM (EL j bb.bb_instructions) (fn_insts_blocks fn.fn_blocks)` by
       (irule venomFnInstsProofsTheory.mem_fn_insts_blocks >>
        qexists_tac `bb` >> simp[EL_MEM]) >>
     first_x_assum drule >> simp[is_raw_fmp_opcode_def]) >>
  `!n. n <= LENGTH bb.bb_instructions ==>
    fmp_stage_tidx FEMPTY NONE lbl bb.bb_instructions n = n` by
    (Induct >- simp[fmp_stage_tidx_def] >> rpt strip_tac >>
     `n <= LENGTH bb.bb_instructions /\ n < LENGTH bb.bb_instructions` by fs[] >>
     `fmp_stage_tidx FEMPTY NONE lbl bb.bb_instructions n = n` by metis_tac[] >>
     `((EL n bb.bb_instructions).inst_opcode <> DALLOCA)` by metis_tac[] >>
     gvs[fmp_stage_tidx_def, GENLIST, SUM_SNOC]) >>
  `fmp_stage_tidx FEMPTY NONE lbl bb.bb_instructions idx = idx /\
   fmp_stage_tidx FEMPTY NONE lbl bb.bb_instructions (SUC idx) = SUC idx` by fs[] >>
  `i = idx` by (Cases_on `idx = 0` >> gvs[]) >>
  qexists_tac `bb` >> fs[] >> metis_tac[]
QED
*)
Theorem fmp_cover_inserted_from_root_structural:
  EVERY P [ASSIGN; ADD; NOT; AND; BUMP; INITIAL_FMP; FMP_PARAM; RETPC_PARAM] /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\
  (if idx = 0 then 0
   else fmp_stage_tidx (fmp_stage_plan infos ctx fn)

          (if fn_is_context_entry ctx fn /\ IS_SOME (fmp_stage_root infos ctx fn) then
             (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
                NONE => NONE
              | SOME labels =>
                  if MEM lbl labels then
                    SOME (lbl,
                      if fn_entry_label fn = SOME lbl then
                        LENGTH (FILTER (\inst. is_param_opcode inst.inst_opcode)
                                       bb.bb_instructions)
                      else phi_prefix_length bb.bb_instructions)
                  else NONE)
           else fmp_stage_root infos ctx fn)
          lbl bb.bb_instructions idx) <= i /\
  i < fmp_stage_tidx (fmp_stage_plan infos ctx fn)

          (if fn_is_context_entry ctx fn /\ IS_SOME (fmp_stage_root infos ctx fn) then
             (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
                NONE => NONE
              | SOME labels =>
                  if MEM lbl labels then
                    SOME (lbl,
                      if fn_entry_label fn = SOME lbl then
                        LENGTH (FILTER (\inst. is_param_opcode inst.inst_opcode)
                                       bb.bb_instructions)
                      else phi_prefix_length bb.bb_instructions)
                  else NONE)
           else fmp_stage_root infos ctx fn)
          lbl bb.bb_instructions (SUC idx) /\
  (i = fmp_stage_tidx (fmp_stage_plan infos ctx fn)

          (if fn_is_context_entry ctx fn /\ IS_SOME (fmp_stage_root infos ctx fn) then
             (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
                NONE => NONE
              | SOME labels =>
                  if MEM lbl labels then
                    SOME (lbl,
                      if fn_entry_label fn = SOME lbl then
                        LENGTH (FILTER (\inst. is_param_opcode inst.inst_opcode)
                                       bb.bb_instructions)
                      else phi_prefix_length bb.bb_instructions)
                  else NONE)
           else fmp_stage_root infos ctx fn)
          lbl bb.bb_instructions idx +
       (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0) ==>
   MEM (EL idx bb.bb_instructions).inst_opcode [DALLOCA; RETPC_PARAM]) ==>
  ?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    i < LENGTH bb'.bb_instructions /\ P (EL i bb'.bb_instructions).inst_opcode
Proof
  rpt gen_tac >> strip_tac >>
  qmatch_asmsub_abbrev_tac `fmp_stage_tidx _ rt lbl _ _` >>
  qpat_x_assum `EVERY P _` (strip_assume_tac o SRULE [EVERY_DEF]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    (fs[lookup_block_def] >>
     imp_res_tac stackPlanGenTheory.FIND_SOME_MEM >> gvs[]) >>
  (* Without a rewrite there are no inserted slots and the index is unchanged. *)
  reverse (Cases_on `fn.fn_fmp_signature = NONE /\
    ?info. FLOOKUP infos fn.fn_name = SOME info /\
      (info.fi_needs_fmp \/ info.fi_publishes_fmp)`)
  >- (drule_all fmp_stage_unlowered >> strip_tac >>
      drule_all fmp_control_unlowered_no_raw >> strip_tac >>
      `rt = NONE` by simp[Abbr `rt`] >>
      `!j. j < LENGTH bb.bb_instructions ==>
           (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
        (rpt strip_tac >>
         `MEM (EL j bb.bb_instructions) (fn_insts fn)` by
           (simp[fn_insts_def] >>
            irule venomFnInstsProofsTheory.mem_fn_insts_blocks >>
            qexists_tac `bb` >> simp[EL_MEM]) >>
         qpat_x_assum `no_raw_fmp_ops fn` (mp_tac o REWRITE_RULE [no_raw_fmp_ops_def]) >>
         disch_then (qspec_then `EL j bb.bb_instructions` mp_tac) >>
         simp[is_raw_fmp_opcode_def]) >>
      `!n. n <= LENGTH bb.bb_instructions ==>
            fmp_stage_tidx FEMPTY NONE lbl bb.bb_instructions n = n` by
        (rpt strip_tac >>
         pure_rewrite_tac[fmp_stage_tidx_def, optionTheory.option_case_def,
                          arithmeticTheory.ADD_0] >>
         irule fmp_control_width_one >> simp[] >>
         rpt strip_tac >> first_x_assum irule >> decide_tac) >>
      `fmp_stage_tidx FEMPTY NONE lbl bb.bb_instructions idx = idx /\
       fmp_stage_tidx FEMPTY NONE lbl bb.bb_instructions (SUC idx) = SUC idx` by
        (conj_tac >> first_x_assum irule >> decide_tac) >>
      qpat_x_assum `!n. _ ==> fmp_stage_tidx _ _ _ _ n = n` kall_tac >>
      `i = idx` by
        (qpat_x_assum `(if idx = 0 then 0 else _) <= i` mp_tac >>
         qpat_x_assum `i < fmp_stage_tidx _ _ _ _ _` mp_tac >>
         qpat_assum `fmp_stage_plan infos ctx fn = FEMPTY` (pure_rewrite_tac o single) >>
         qpat_assum `rt = NONE` (pure_rewrite_tac o single) >>
         qpat_assum `fmp_stage_tidx FEMPTY NONE lbl bb.bb_instructions idx = idx`
           (pure_rewrite_tac o single) >>
         qpat_assum `fmp_stage_tidx FEMPTY NONE lbl bb.bb_instructions (SUC idx) = SUC idx`
           (pure_rewrite_tac o single) >>
         Cases_on `idx = 0` >> simp[]) >>
      qexists_tac `bb` >> simp[] >>
      qpat_x_assum `i = fmp_stage_tidx _ _ _ _ _ + _ ==> _` mp_tac >>
      simp[] >> metis_tac[]) >>
  qpat_x_assum `_ /\ ?info. _`
    (CONJUNCTS_THEN2 assume_tac
       (qx_choose_then `info` (CONJUNCTS_THEN assume_tac))) >>
  drule_all fmp_control_rewrite >>
  disch_then (qx_choosel_then
    [`plan`,`users`,`oldpc`,`suffix`,`physical`,`newpc`,`s0`,`layout_s`,
     `s1`,`s2`,`blocks`,`out`,`roots`] strip_assume_tac) >>
  drule split_fmp_entry_reconstruct >>
  disch_then (qx_choosel_then [`entry`,`rest`] strip_assume_tac) >>
  drule_all fmp_control_root_layout >> strip_tac >>
  drule_all fmp_control_checked_walk >>
  disch_then (qx_choosel_then [`code`,`rs`,`walk_s`,`left`,`walk_s'`] strip_assume_tac) >>
  drule_all fmp_lower_blocks_checked_entry_prefix >>
  disch_then (qx_choosel_then [`lentry`,`lrest`,`tail`] strip_assume_tac) >>
  drule fmp_lower_blocks_preserves_labels >> simp[] >> strip_tac >>
  (* Classify intervals in the raw walk, before either root installer. *)
  `!k h. k < LENGTH bb.bb_instructions /\
     fmp_stage_tidx plan NONE lbl bb.bb_instructions k <= h /\
     h < fmp_stage_tidx plan NONE lbl bb.bb_instructions (SUC k) /\
     (h = fmp_stage_tidx plan NONE lbl bb.bb_instructions k +
          (if (lbl,k) IN FDOM plan then 1 else 0) ==>
      MEM (EL k bb.bb_instructions).inst_opcode [DALLOCA; RETPC_PARAM]) ==>
     h < LENGTH code /\ P (EL h code).inst_opcode` by
    (rpt gen_tac >> strip_tac >> drule fmp_cover_walk_interval >>
     disch_then (qspecl_then [`plan`,`k`,`h`,`P`] mp_tac) >> simp[]) >>
  pop_assum (mk_asm "raw") >>
  `entry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ suffix /\
   lentry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
    (Cases_on `oldpc` >> simp[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
  `fn_entry_label fn = SOME entry.bb_label` by
    simp[fn_entry_label_def, entry_block_def] >>
  `lbl = entry.bb_label ==> bb = entry /\ code = lentry.bb_instructions` by
    (strip_tac >>
     `bb = entry` by
       (qpat_x_assum `lookup_block lbl fn.fn_blocks = SOME bb` mp_tac >>
        simp[lookup_block_def, FIND_thm]) >>
     `lookup_block bb.bb_label blocks = SOME lentry` by
       (qpat_x_assum `lookup_block bb.bb_label blocks = _` kall_tac >>
        simp[lookup_block_def, FIND_thm]) >>
     qpat_x_assum `lookup_block bb.bb_label blocks = SOME (bb with bb_instructions := code)` mp_tac >>
     simp[] >>
     disch_then (mp_tac o AP_TERM ``\b:basic_block. b.bb_instructions``) >>
     simp[basic_block_accfupds]) >>
  `fmp_stage_tidx plan NONE lbl bb.bb_instructions 0 = 0` by
    simp[fmp_stage_tidx_def] >>
  `(!n. fmp_stage_tidx plan rt lbl bb.bb_instructions n =
        fmp_stage_tidx plan NONE lbl bb.bb_instructions n) ==>
     i < LENGTH code /\ P (EL i code).inst_opcode` by
    (strip_tac >> asm "raw" (qspecl_then [`idx`,`i`] mp_tac) >>
     impl_tac >- (conj_tac >- simp[] >>
       conj_tac >- (qpat_x_assum `(if idx = 0 then 0 else _) <= i` mp_tac >>
                    Cases_on `idx = 0` >> simp[]) >>
       conj_tac >- (qpat_x_assum `i < fmp_stage_tidx _ rt _ _ _` mp_tac >> simp[]) >>
       qpat_x_assum `i = fmp_stage_tidx _ rt _ _ _ + _ ==> _` mp_tac >> simp[]) >>
     simp[]) >>
  pop_assum (mk_asm "unchanged") >>
  (* Both installers use the same interval argument for a one-slot splice. *)
  `!pre old body after middle.
      bb.bb_instructions = pre ++ old ++ body /\
      code = pre ++ old ++ after /\ rt = SOME (lbl,LENGTH pre + LENGTH old) /\
      EVERY (\x. x.inst_opcode <> DALLOCA) (pre ++ old) /\
      (!j. j < LENGTH pre + LENGTH old ==> FLOOKUP plan (lbl,j) = NONE) /\
      LENGTH middle = LENGTH old + 1 /\ EVERY (\x. P x.inst_opcode) middle ==>
      i < LENGTH (pre ++ middle ++ after) /\
      P (EL i (pre ++ middle ++ after)).inst_opcode` by
    (map_every qx_gen_tac [`pre`,`old`,`sp_suffix`,`after`,`middle`] >>
     strip_tac >> irule fmp_cover_root_splice >> conj_tac >- simp[] >>
     qexistsl_tac [`idx`,`lbl`,`old`,`plan`,`sp_suffix`] >>
     qpat_assum `bb.bb_instructions = pre ++ old ++ sp_suffix`
       (pure_rewrite_tac o single o SYM) >>
     qpat_assum `code = pre ++ old ++ after` (pure_rewrite_tac o single o SYM) >>
     qpat_assum `rt = SOME _` (pure_rewrite_tac o single o SYM) >>
     conj_tac >- asm "raw" ACCEPT_TAC >>
     simp[IgnAsm `rt = SOME _`, IgnAsm `bb.bb_instructions = pre ++ old ++ sp_suffix`] >>
     qpat_assum `fmp_stage_plan infos ctx fn = plan` (pure_rewrite_tac o single o SYM) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  pop_assum (mk_asm "spliced") >>
  `lookup_block lbl blocks = SOME (bb with bb_instructions := code)` by
    (qpat_assum `bb.bb_label = lbl` (pure_rewrite_tac o single o SYM) >>
     first_assum ACCEPT_TAC) >>
  qpat_x_assum `blocks = lentry::lrest` SUBST_ALL_TAC >>
  `physical = NONE ==> out = lentry::lrest` by
    (strip_tac >> `newpc = oldpc` by metis_tac[] >>
     `fmp_install_root ctx fn (FmpRootLayout (LENGTH users) NONE oldpc s2)
        (lentry::lrest) = SOME (out,s2)` by metis_tac[] >>
     drule_all fmp_control_install_no_root >> simp[]) >>
  `physical = NONE \/ lbl <> entry.bb_label ==>
     lookup_block lbl out = SOME (bb with bb_instructions := code)` by
    (strip_tac
     >- (`out = lentry::lrest` by metis_tac[] >> simp[]) >>
     `lbl <> lentry.bb_label` by simp[] >>
     drule_all fmp_control_install_other >> simp[]) >>
  `EVERY (\x. x.inst_opcode <> DALLOCA) (users ++ OPTION_TO_LIST oldpc)` by
    (`(case oldpc of NONE => [] | SOME j => [j]) = OPTION_TO_LIST oldpc` by
       (Cases_on `oldpc` >> simp[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
     drule split_fmp_entry_parameter_prefix >> pure_rewrite_tac[EVERY_MEM] >>
     qpat_assum `(case oldpc of NONE => [] | SOME j => [j]) = OPTION_TO_LIST oldpc`
       (pure_rewrite_tac o single) >>
     disch_then (mk_asm "parameter") >> gen_tac >> disch_tac >>
     asm "parameter" drule >> simp[] >> strip_tac >> simp[]) >>
  `lbl = entry.bb_label ==> !j. j < LENGTH users + LENGTH (OPTION_TO_LIST oldpc) ==>
     FLOOKUP plan (lbl,j) = NONE` by
    (strip_tac >> qx_gen_tac `j` >> drule fmp_control_prefix_plan_absent >>
     disch_then (qspecl_then [`users`,`suffix`,`rest`,`oldpc`,`entry`,`j`] mp_tac) >> simp[]) >>
  (* With no seed map, only a physical root can change the raw block. *)
  reverse (Cases_on `fn_is_context_entry ctx fn /\ info.fi_needs_fmp`)
  >- (`roots = FEMPTY` by
        (qpat_x_assum `if fn_is_context_entry ctx fn /\ info.fi_needs_fmp then _ else _` mp_tac >> simp[]) >>
      simp[fmp_install_entry_roots_def, FLOOKUP_EMPTY] >>
      Cases_on `physical = NONE \/ lbl <> entry.bb_label`
      >- (`lookup_block lbl out = SOME (bb with bb_instructions := code)` by metis_tac[] >>
          qexists_tac `bb with bb_instructions := code` >> simp[basic_block_accfupds] >>
          asm "unchanged" irule >>
          Cases_on `info.fi_needs_fmp`
          >- (`~fn_is_context_entry ctx fn /\ lbl <> entry.bb_label` by metis_tac[] >>
              simp[Abbr `rt`, fmp_stage_tidx_def]) >>
          simp[Abbr `rt`, fmp_stage_tidx_def]) >>
      `~fn_is_context_entry ctx fn /\ info.fi_needs_fmp /\ lbl = entry.bb_label` by metis_tac[] >>
      `fmp_install_root ctx fn (FmpRootLayout (LENGTH users) physical newpc layout_s)
         (lentry::lrest) = SOME (out,layout_s)` by
        (qpat_x_assum `fmp_install_root _ _ _ _ = SOME (out,s2)` mp_tac >>
         simp[fmp_install_root_def]) >>
      `EVERY (\x. P x.inst_opcode) (OPTION_TO_LIST oldpc)` by
        (Cases_on `oldpc` >> simp[callLayoutDefsTheory.OPTION_TO_LIST_def] >>
         drule split_fmp_entry_retpc_opcode >> simp[]) >>
      drule_all fmp_cover_root_middle >> strip_tac >>
      `LENGTH (OPTION_TO_LIST physical) = 1` by
        (Cases_on `physical` >> simp[callLayoutDefsTheory.OPTION_TO_LIST_def] >> metis_tac[]) >>
      rename1 `out = (lentry with bb_instructions := users ++ middle ++ tail)::lrest` >>
      qexists_tac `lentry with bb_instructions := users ++ middle ++ tail` >>
      simp[lookup_block_def, FIND_thm, basic_block_accfupds] >>
      asm "spliced" (qspecl_then [`users`,`OPTION_TO_LIST oldpc`,`suffix`,`tail`,`middle`] mp_tac) >>
      impl_tac >- (fs[Abbr `rt`] >> metis_tac[]) >> simp[]) >>
  `fn_is_context_entry ctx fn /\ info.fi_needs_fmp /\ physical = NONE` by metis_tac[] >>
  qpat_x_assum `if fn_is_context_entry ctx fn /\ info.fi_needs_fmp then _ else _` mp_tac >>
  simp[] >> disch_then (qx_choose_then `labels` strip_assume_tac) >>
  `lookup_block lbl out = SOME (bb with bb_instructions := code)` by metis_tac[] >>
  `IS_SOME (FLOOKUP roots lbl) <=> MEM lbl labels` by
    (drule fmpEntryRootPhaseTheory.fmp_entry_roots_domain >> simp[]) >>
  Cases_on `FLOOKUP roots lbl`
  >- (`~MEM lbl labels` by metis_tac[optionTheory.IS_SOME_DEF] >>
      qexists_tac `bb with bb_instructions := code` >>
      conj_tac >-
        (pure_rewrite_tac[fmp_install_entry_roots_def] >>
         dep_rewrite.DEP_REWRITE_TAC[passSimulationProofsTheory.lookup_block_map_proof] >>
         conj_tac >- (gen_tac >> qmatch_goalsub_rename_tac `FLOOKUP roots b.bb_label` >>
                      Cases_on `FLOOKUP roots b.bb_label` >> simp[basic_block_accfupds]) >>
         simp[basic_block_accfupds]) >>
      simp[basic_block_accfupds] >> asm "unchanged" irule >> simp[Abbr `rt`]) >>
  rename1 `FLOOKUP roots lbl = SOME seed` >>
  `MEM lbl labels` by metis_tac[optionTheory.IS_SOME_DEF] >>
  `seed.inst_opcode = INITIAL_FMP` by
    (drule_all fmpEntryRootPhaseTheory.fmp_make_entry_roots_bound >>
     disch_then (qspec_then `0` strip_assume_tac) >> simp[]) >>
  drule_all fmpEntryRootPhaseTheory.fmp_install_entry_root_lookup >>
  disch_then (qspec_then `THE (fn_entry_label fn)`
    (qx_choose_then `n` (strip_assume_tac o SRULE [basic_block_accfupds]))) >>
  (* The seed uses the same parameter or PHI cutoff before and after the walk. *)
  `?pre body after.
     bb.bb_instructions = pre ++ body /\ code = pre ++ after /\ LENGTH pre = n /\
     rt = SOME (lbl,n) /\ EVERY (\x. x.inst_opcode <> DALLOCA) pre /\
     (!j. j < LENGTH pre ==> FLOOKUP plan (lbl,j) = NONE)` by
    (Cases_on `lbl = entry.bb_label`
     >- (`bb = entry /\ code = lentry.bb_instructions` by metis_tac[] >>
         `fn_entry_label fn = SOME lbl` by simp[] >>
         `LENGTH (FILTER (\x. is_param_opcode x.inst_opcode) bb.bb_instructions) =
          LENGTH users + LENGTH (OPTION_TO_LIST oldpc)` by
           (drule_all fmp_control_entry_prefix >> simp[] >> metis_tac[]) >>
         `!xs. LENGTH (FILTER (\x. is_param_opcode x.inst_opcode) xs) =
           LENGTH (FILTER (\x. x.inst_opcode = PARAM) xs) +
           LENGTH (FILTER (\x. x.inst_opcode = FMP_PARAM) xs) +
           LENGTH (FILTER (\x. x.inst_opcode = RETPC_PARAM) xs)` by
           (Induct >> simp[is_param_opcode_iff] >> gen_tac >>
            Cases_on `h.inst_opcode = PARAM` >> Cases_on `h.inst_opcode = FMP_PARAM` >>
            Cases_on `h.inst_opcode = RETPC_PARAM` >> fs[is_param_opcode_iff] >> decide_tac) >>
         `!op. MEM op [GAS; PHI; PARAM; RETPC_PARAM; FMP_PARAM] ==>
          FILTER (\x. x.inst_opcode = op) code =
          FILTER (\x. x.inst_opcode = op) bb.bb_instructions` by
           (qpat_assum `fmp_lower_indexed _ _ _ _ _ _ _ _ = _`
              (mp_then Any mp_tac fmpStepRewriteTheory.fmp_lower_indexed_retained_opcodes) >>
            simp[]) >>
         `LENGTH (FILTER (\x. is_param_opcode x.inst_opcode) code) =
          LENGTH (FILTER (\x. is_param_opcode x.inst_opcode) bb.bb_instructions)` by
           (qpat_assum `!xs. LENGTH (FILTER _ xs) = _` (pure_rewrite_tac o single) >>
            qpat_assum `!op. MEM op _ ==> _`
              (fn th => simp[Q.SPEC `PARAM` th, Q.SPEC `FMP_PARAM` th, Q.SPEC `RETPC_PARAM` th,
                              IgnAsm `bb = entry`, IgnAsm `code = lentry.bb_instructions`,
                              IgnAsm `bb.bb_instructions = _`])) >>
         `n = LENGTH users + LENGTH (OPTION_TO_LIST oldpc)` by
           (qpat_x_assum `n = _` mp_tac >>
            simp[IgnAsm `bb = entry`, IgnAsm `code = lentry.bb_instructions`,
                 IgnAsm `bb.bb_instructions = _`]) >>
         qexistsl_tac [`users ++ OPTION_TO_LIST oldpc`,`suffix`,`tail`] >>
         simp[Abbr `rt`] >> metis_tac[]) >>
     qabbrev_tac `p = phi_prefix_length bb.bb_instructions` >>
     `!j. j < p ==> FLOOKUP plan (lbl,j) = NONE` by
       (rpt strip_tac >> Cases_on `FLOOKUP plan (lbl,j)` >> simp[] >>
        ` (lbl,j) IN FDOM (fmp_stage_plan infos ctx fn)` by fs[FLOOKUP_DEF] >>
        drule_all fmp_stage_plan_point >> strip_tac >>
        `(EL j bb.bb_instructions).inst_opcode = PHI` by
          metis_tac[venomExecProofsTheory.phi_prefix_length_el_phi] >>
        fs[fmp_is_reclaim_point_def, fmp_callee_info_def,
           fmpAnalysisDefsTheory.fmp_invoke_target_def]) >>
     `!xs k s restores outcode leftover sp'.
       fmp_lower_indexed infos ctx runner lbl k s restores xs = SOME (outcode,leftover,sp') /\
       (!j base. j < phi_prefix_length xs ==> ~MEM ((lbl,k+j),base) restores) ==>
       TAKE (phi_prefix_length xs) outcode = TAKE (phi_prefix_length xs) xs /\
       phi_prefix_length outcode = phi_prefix_length xs` by
       (rpt (pop_assum kall_tac) >>
        Induct >- simp[fmp_lower_indexed_def, venomExecSemanticsTheory.phi_prefix_length_def] >>
        rpt gen_tac >> simp[fmpLowerIndexedPropsTheory.fmp_lower_indexed_cons] >> strip_tac >> gvs[] >>
        Cases_on `h.inst_opcode = PHI`
        >- (`bases = []` by
              (drule fmpLowerIndexedPropsTheory.fmp_select_point_restores_once >> strip_tac >>
               qpat_x_assum `!j base. _` (qspec_then `0` mp_tac) >>
               simp[venomExecSemanticsTheory.phi_prefix_length_def] >>
               Cases_on `bases` >> gvs[] >> metis_tac[]) >>
            gvs[fmp_emit_restores_def] >>
            drule fmpStepRewriteOriginTheory.fmp_lower_inst_phi >> simp[] >> strip_tac >> gvs[] >>
            simp[venomExecSemanticsTheory.phi_prefix_length_def] >>
            first_x_assum drule >> impl_tac
            >- (map_every qx_gen_tac [`j`,`target`] >> strip_tac >> strip_tac >>
                drule fmpLowerIndexedPropsTheory.fmp_select_point_restores_once >> strip_tac >>
                `k + SUC j = j + SUC k` by decide_tac >>
                `MEM ((lbl,k + SUC j),target) restores` by metis_tac[] >>
                qpat_x_assum `!j base. _` (qspecl_then [`SUC j`,`target`] mp_tac) >>
                simp[venomExecSemanticsTheory.phi_prefix_length_def] >> metis_tac[]) >>
            simp[]) >>
        drule fmpStepRewriteOriginTheory.fmp_lower_inst_phi >> simp[] >> strip_tac >>
        drule fmpStepRewriteSupplyTheory.fmp_lower_inst_terminal >> strip_tac >>
        drule fmpStepRewriteOriginTheory.fmp_emit_restores_not_phi >> strip_tac >>
        Cases_on `prefix` >> Cases_on `head` >>
        gvs[venomExecSemanticsTheory.phi_prefix_length_def]) >>
     `TAKE p code = TAKE p bb.bb_instructions /\ phi_prefix_length code = p` by
       (`fmp_lower_indexed infos ctx runner lbl 0 walk_s rs bb.bb_instructions =
          SOME (code,left,walk_s')` by
          (qpat_assum `bb.bb_label = lbl` (pure_rewrite_tac o single o SYM) >>
           first_assum ACCEPT_TAC) >>
        qpat_assum `!xs k s restores outcode leftover sp'. _` (drule_at Any) >>
        qpat_assum `Abbrev (p = phi_prefix_length bb.bb_instructions)`
          (pure_rewrite_tac o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        impl_tac >- (simp[IgnAsm `bb.bb_label = lbl`] >> rpt strip_tac >>
          `FLOOKUP plan (lbl,j) = NONE` by (first_x_assum irule >> simp[]) >>
          qpat_assum `!k b. MEM ((bb.bb_label,k),b) rs <=> _`
            (fn th => qpat_assum `bb.bb_label = lbl`
              (fn eq => mp_tac (PURE_REWRITE_RULE [eq] th))) >>
          metis_tac[optionTheory.NOT_SOME_NONE]) >> simp[]) >>
     `p <= LENGTH bb.bb_instructions` by
       simp[Abbr `p`, venomExecProofsTheory.phi_prefix_length_le] >>
     `n = p` by (qpat_x_assum `n = _` mp_tac >> simp[]) >>
     qexistsl_tac [`TAKE p bb.bb_instructions`,`DROP p bb.bb_instructions`,`DROP p code`] >>
     conj_tac >- simp[] >>
     conj_tac >- (qpat_assum `TAKE p code = _` (pure_rewrite_tac o single o SYM) >> simp[]) >>
     simp[EVERY_EL, EL_TAKE, Abbr `rt`] >>
     rpt strip_tac >>
     `(EL n' bb.bb_instructions).inst_opcode = PHI` by
       metis_tac[venomExecProofsTheory.phi_prefix_length_el_phi, markerTheory.Abbrev_def] >>
     qpat_x_assum `(EL n' bb.bb_instructions).inst_opcode = DALLOCA` mp_tac >> simp[]) >>
  rename1 `bb.bb_instructions = pre ++ src_tail` >>
  rename1 `code = pre ++ raw_tail` >>
  `TAKE n code = pre /\ DROP n code = raw_tail` by
    (qpat_assum `LENGTH pre = n` (pure_rewrite_tac o single o SYM) >>
     simp[TAKE_APPEND1, DROP_APPEND1, DROP_LENGTH_TOO_LONG]) >>
  qexists_tac `bb with bb_instructions := pre ++ [seed] ++ raw_tail` >>
  conj_tac >- (qpat_x_assum `lookup_block lbl (fmp_install_entry_roots _ roots out) = _` mp_tac >>
               qpat_assum `TAKE n code = pre` (pure_rewrite_tac o single) >>
               qpat_assum `DROP n code = raw_tail` (pure_rewrite_tac o single) >> simp[]) >>
  asm "spliced" (qspecl_then [`pre`,`[]`,`src_tail`,`raw_tail`,`[seed]`] mp_tac) >>
  simp[basic_block_accfupds]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> irule fmp_cover_inserted_from_root_structural >>
  goal_assum (drule_at Any) >>
  goal_assum (drule_at Any) >>
  qexists_tac `runner` >> simp[]
QED
*)
Theorem fmp_cover_inserted_from_root:
  EVERY P [ASSIGN; ADD; NOT; AND; BUMP; INITIAL_FMP; FMP_PARAM; RETPC_PARAM] /\
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\ MEM fn C.ctx_functions /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\
  root =
    (if fn_is_context_entry ctx fn then
       if fn.fn_fmp_signature = NONE /\
          (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
                         info.fi_needs_fmp /\
                         fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
                         MEM lbl labels)
       then SOME (lbl,
              if fn_entry_label fn = SOME lbl then
                LENGTH (FILTER (\inst. is_param_opcode inst.inst_opcode)
                               bb.bb_instructions)
              else phi_prefix_length bb.bb_instructions)
       else NONE
     else fmp_stage_root infos ctx fn) /\
  (if idx = 0 then 0
   else fmp_stage_tidx (fmp_stage_plan infos ctx fn)
          root lbl bb.bb_instructions idx) <= i /\
  i < fmp_stage_tidx (fmp_stage_plan infos ctx fn)
        root lbl bb.bb_instructions (SUC idx) /\
  (i = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
         root lbl bb.bb_instructions idx +
       (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0) ==>
   MEM (EL idx bb.bb_instructions).inst_opcode [DALLOCA; RETPC_PARAM]) ==>
  ?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    i < LENGTH bb'.bb_instructions /\ P (EL i bb'.bb_instructions).inst_opcode
Proof
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `IS_SOME (fmp_stage_root infos ctx fn) <=>
     fn.fn_fmp_signature = NONE /\
     ?info. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp` by
    (eq_tac
     >- (Cases_on `FLOOKUP infos fn.fn_name` >> simp[fmp_stage_root_def] >>
         rename1 `FLOOKUP infos fn.fn_name = SOME info` >>
         Cases_on `fn.fn_fmp_signature = NONE` >> Cases_on `info.fi_needs_fmp` >> simp[]) >>
     strip_tac >>
     drule fmp_control_rewrite >>
     disch_then (qspec_then `info` mp_tac) >> simp[] >> strip_tac >>
     drule split_fmp_entry_reconstruct >> strip_tac >>
     drule_all fmp_control_root_layout >> simp[]) >>
  `(fn.fn_fmp_signature = NONE /\
    (?info labels. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp /\
                   fmp_entry_root_blocks infos fn = SOME labels /\ MEM lbl labels)) <=>
   (IS_SOME (fmp_stage_root infos ctx fn) /\
    (?labels. fmp_entry_root_blocks infos fn = SOME labels /\ MEM lbl labels))` by
    (qpat_x_assum `IS_SOME _ <=> _` (pure_rewrite_tac o single) >> metis_tac[]) >>
  qpat_x_assum `IS_SOME _ <=> _` kall_tac >>
  `root =
     if fn_is_context_entry ctx fn /\ IS_SOME (fmp_stage_root infos ctx fn) then
       (case fmp_entry_root_blocks infos fn of
          NONE => NONE
        | SOME labels =>
            if MEM lbl labels then
              SOME (lbl,
                if fn_entry_label fn = SOME lbl then
                  LENGTH (FILTER (\inst. is_param_opcode inst.inst_opcode) bb.bb_instructions)
                else phi_prefix_length bb.bb_instructions)
            else NONE)
     else fmp_stage_root infos ctx fn` by
    (qpat_x_assum `root = _` mp_tac >>
     qpat_assum `(fn.fn_fmp_signature = NONE /\ ?info labels. _) <=> _`
       (pure_rewrite_tac o single) >>
     Cases_on `fn_is_context_entry ctx fn` >> simp[] >>
     Cases_on `fmp_stage_root infos ctx fn` >>
     Cases_on `fmp_entry_root_blocks infos fn` >> simp[]) >>
  irule fmp_cover_inserted_from_root_structural >>
  goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
  qexistsl_tac [`ctx`,`fn`,`infos`,`runner`] >>
  qpat_x_assum `root = if _ /\ _ then _ else _` (pure_rewrite_tac o single o SYM) >>
  simp[]
QED
