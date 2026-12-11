(* Predicate-parametric assembly of the inserted-index classification. *)
Theory fmpStageCoverMemAssemble
Ancestors
  venomPassDispatcher
  fmpStageCoverMemWalk fmpStageCoverMemRoot fmpStageControl fmpStageControlLayout
  fmpStageControlWalk fmpStageRel fmpStepLayout fmpLowerDefs
  fmpLowerProps fmpReclaimDefs fmpWfDefs venomInst venomWf
  fmpStageControlErasedWalk fmpStageCoverMemSeedPhi
  fmpRestoreErase fmpRestoreErasePlan fmpRestoreEraseEntry fmpRestoreEraseShape
  fmpEntryRootPhase callLayoutDefs list rich_list finite_map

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

(* The endpoints of a raw SETFMP coincide; a retained instruction uses
   the interval of its projected index in the actual walk. *)
Theorem fmp_cover_raw_interval[local]:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  analyze_fmp_reclaims infos (strip_ctx_dalloca_restores ctx)
    (strip_dalloca_restores fn) = SOME plan /\
  fmp_lower_indexed infos (strip_ctx_dalloca_restores ctx) runner lbl 0 s rs
    (FILTER (\x. x.inst_opcode <> SETFMP) bb.bb_instructions) = SOME (out,left,s') /\
  ALL_DISTINCT (MAP FST rs) /\
  (!j b. MEM ((lbl,j),b) rs <=> FLOOKUP plan (lbl,j) = SOME b) /\
  P ASSIGN /\ P ADD /\ P NOT /\ P AND /\ P BUMP /\ P RETPC_PARAM /\
  k < LENGTH bb.bb_instructions /\
  fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions k <= h /\
  h < fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions (SUC k) /\
  (h = fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions k +
       (if (lbl,k) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0) ==>
   MEM (EL k bb.bb_instructions).inst_opcode [DALLOCA; RETPC_PARAM]) ==>
  h < LENGTH out /\ P (EL h out).inst_opcode
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!j. j <= LENGTH bb.bb_instructions ==>
       fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions j =
       SUM (GENLIST (\m. (if (lbl,m) IN FDOM plan then 1 else 0) +
          (if (EL m (FILTER (\x. x.inst_opcode <> SETFMP) bb.bb_instructions)).inst_opcode
           = DALLOCA then 4 else 1)) (fmp_erased_index bb.bb_instructions j))` by
    (rpt strip_tac >> irule fmp_stage_tidx_erased_width >> simp[]) >>
  pop_assum (mk_asm "width") >>
  drule fmp_erased_index_suc >> strip_tac >>
  `k <= LENGTH bb.bb_instructions /\ SUC k <= LENGTH bb.bb_instructions` by decide_tac >>
  Cases_on `(EL k bb.bb_instructions).inst_opcode = SETFMP`
  >- (asm "width" (qspec_then `k` assume_tac) >>
      asm "width" (qspec_then `SUC k` assume_tac) >> fs[]) >>
  drule_all fmp_erased_index_insts >> strip_tac >>
  qabbrev_tac `e = fmp_erased_index bb.bb_instructions k` >>
  qabbrev_tac `kept = FILTER (\x. x.inst_opcode <> SETFMP) bb.bb_instructions` >>
  `EVERY (\x. x.inst_opcode <> SETFMP) kept` by simp[Abbr `kept`, EVERY_MEM, MEM_FILTER] >>
  `e <= LENGTH kept /\ SUC e <= LENGTH kept` by decide_tac >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions k =
   fmp_stage_tidx plan NONE lbl kept e /\
   fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions (SUC k) =
   fmp_stage_tidx plan NONE lbl kept (SUC e)` by
    (asm "width" (qspec_then `k` assume_tac) >>
     asm "width" (qspec_then `SUC k` assume_tac) >>
     fs[fmp_cover_tidx_no_setfmp, arithmeticTheory.ADD1]) >>
  `((lbl,k) IN FDOM (fmp_stage_plan infos ctx fn) <=> (lbl,e) IN FDOM plan)` by
    (drule_all fmp_stage_plan_lookup >> disch_then (qspec_then `k` mp_tac) >>
     simp[GSYM markerTheory.Abbrev_def, FLOOKUP_DEF] >>
     Cases_on `(lbl,k) IN FDOM (fmp_stage_plan infos ctx fn)` >>
     Cases_on `(lbl,e) IN FDOM plan` >> simp[]) >>
  drule fmp_cover_walk_interval >>
  disch_then (qspecl_then [`plan`,`e`,`h`,`P`] mp_tac) >> fs[]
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
(* A shared prefix cancels from the filter for any retained parameter opcode. *)
Theorem fmp_cover_walk_parameter_tail[local]:
  fmp_lower_indexed infos ctx runner lbl 0 s rs (pre ++ src_tail) =
    SOME (pre ++ tail,left,s') /\
  FILTER (\x. is_param_opcode x.inst_opcode) src_tail = [] ==>
  FILTER (\x. is_param_opcode x.inst_opcode) tail = []
Proof
  simp[FILTER_EQ_NIL, EVERY_MEM] >> strip_tac >>
  qx_gen_tac `x` >> strip_tac >> CCONTR_TAC >>
  `MEM x.inst_opcode [GAS; PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by
    fs[is_param_opcode_iff] >>
  `FILTER (\y. y.inst_opcode = x.inst_opcode) src_tail = []` by
    (simp[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
  qpat_assum `MEM x.inst_opcode _`
    (mp_then Any mp_tac fmpStepRewriteTheory.fmp_lower_indexed_retained_opcodes) >>
  disch_then drule >> simp[FILTER_APPEND] >>
  disch_then (mp_tac o REWRITE_RULE [FILTER_EQ_NIL, EVERY_MEM]) >>
  disch_then (qspec_then `x` mp_tac) >> simp[]
QED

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
      `EVERY (\x. ~MEM x.inst_opcode [DALLOCA; SETFMP]) bb.bb_instructions` by
        (simp[EVERY_MEM] >> rpt strip_tac >>
         `MEM x (fn_insts fn)` by
           (simp[fn_insts_def] >>
            irule venomFnInstsProofsTheory.mem_fn_insts_blocks >>
            qexists_tac `bb` >> simp[]) >>
         qpat_x_assum `no_raw_fmp_ops fn` (mp_tac o REWRITE_RULE [no_raw_fmp_ops_def]) >>
         disch_then (qspec_then `x` mp_tac) >> simp[is_raw_fmp_opcode_def]) >>
      `FILTER (\x. x.inst_opcode <> SETFMP) bb.bb_instructions = bb.bb_instructions` by
        (simp[FILTER_EQ_ID, EVERY_MEM] >> rpt strip_tac >>
         qpat_assum `EVERY _ bb.bb_instructions`
           (mp_tac o Q.SPEC `x` o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
      `lookup_block lbl fn'.fn_blocks = SOME bb` by simp[fmp_strip_lookup_block] >>
      `!n. n <= LENGTH bb.bb_instructions ==>
            fmp_stage_tidx FEMPTY NONE lbl bb.bb_instructions n = n` by
        (mp_tac (Q.INST [`prefix` |-> `bb.bb_instructions`, `suffix` |-> `[]`,
                         `plan` |-> `FEMPTY`, `lbl` |-> `lbl`] fmp_cover_tidx_prefix) >>
         simp[]) >>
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
      `(EL idx bb.bb_instructions).inst_opcode <> DALLOCA` by
        (qpat_assum `EVERY _ bb.bb_instructions`
           (mp_tac o Q.SPEC `idx` o REWRITE_RULE [EVERY_EL]) >> simp[]) >>
      qexists_tac `bb` >> simp[] >>
      qpat_x_assum `i = fmp_stage_tidx _ _ _ _ _ + _ ==> _` mp_tac >> simp[]) >>
  qpat_x_assum `_ /\ ?info. _`
    (CONJUNCTS_THEN2 assume_tac
       (qx_choose_then `info` (CONJUNCTS_THEN assume_tac))) >>
  `idx <= LENGTH bb.bb_instructions` by decide_tac >>
  drule_all fmp_control_erased_walk_cut >>
  disch_then (qx_choosel_then
    [`efn`,`ectx`,`plan`,`users`,`oldpc`,`suffix`,`physical`,`newpc`,`s0`,`layout_s`,
     `s1`,`s2`,`blocks`,`out`,`roots`,`code`,`rs`,`walk_s`,`left`,`walk_s'`,
     `cut_rs`,`cut_s`] strip_assume_tac) >>
  qpat_x_assum `fmp_lower_indexed _ _ _ _ _ cut_s cut_rs _ = _` kall_tac >>
  `wf_function efn` by gvs[analyze_fmp_reclaims_def, AllCaseEqs()] >>
  `erase_dalloca_restores infos fn = strip_dalloca_restores fn` by fs[fmp_stage_lowered_def] >>
  `fn_is_context_entry ectx efn = fn_is_context_entry ctx fn /\
   fn_entry_label efn = fn_entry_label fn` by simp[] >>
  `efn.fn_fmp_signature = NONE /\ FLOOKUP infos efn.fn_name = SOME info` by
    simp[strip_dalloca_restores_def] >>
  `fmp_stage_root infos ectx efn = fmp_stage_root infos ctx fn` by
    (qpat_assum `efn = _` SUBST1_TAC >> qpat_assum `ectx = _` SUBST1_TAC >>
     irule fmp_stage_root_strip >>
     qpat_assum `efn = _` (fn th => once_rewrite_tac[GSYM th]) >> simp[]) >>
  drule split_fmp_entry_reconstruct >>
  disch_then (qx_choosel_then [`entry`,`rest`] strip_assume_tac) >>
  drule_all fmp_control_root_layout >> strip_tac >>
  drule_all fmp_lower_blocks_checked_entry_prefix >>
  disch_then (qx_choosel_then [`lentry`,`lrest`,`tail`] strip_assume_tac) >>
  drule fmp_lower_blocks_preserves_labels >> simp[] >> strip_tac >>
  `split_fmp_entry (strip_dalloca_restores fn) = SOME (FmpEntryLayout users oldpc suffix) /\
   wf_function (strip_dalloca_restores fn)` by
    (qpat_assum `efn = _` (pure_rewrite_tac o single o SYM) >> simp[]) >>
  drule_all fmp_checked_split_raw_entry >>
  disch_then (qx_choosel_then [`raw_entry`,`raw_rest`,`raw_suffix`] strip_assume_tac) >>
  qabbrev_tac `rp = fmp_stage_plan infos ctx fn` >>
  `analyze_fmp_reclaims infos (strip_ctx_dalloca_restores ctx) (strip_dalloca_restores fn) = SOME plan /\
   fmp_lower_indexed infos (strip_ctx_dalloca_restores ctx) runner lbl 0 walk_s rs
     (FILTER (\x. x.inst_opcode <> SETFMP) bb.bb_instructions) = SOME (code,left,walk_s') /\
   (!j b. MEM ((lbl,j),b) rs <=> FLOOKUP plan (lbl,j) = SOME b)` by metis_tac[] >>
  `!k h. k < LENGTH bb.bb_instructions /\
     fmp_stage_tidx rp NONE lbl bb.bb_instructions k <= h /\
     h < fmp_stage_tidx rp NONE lbl bb.bb_instructions (SUC k) /\
     (h = fmp_stage_tidx rp NONE lbl bb.bb_instructions k +
          (if (lbl,k) IN FDOM rp then 1 else 0) ==>
      MEM (EL k bb.bb_instructions).inst_opcode [DALLOCA; RETPC_PARAM]) ==>
     h < LENGTH code /\ P (EL h code).inst_opcode` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `Abbrev (rp = _)` (fn th =>
       drule_all (PURE_REWRITE_RULE [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]
         fmp_cover_raw_interval)) >> simp[]) >>
  pop_assum (mk_asm "raw") >>
  `lentry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
    (Cases_on `oldpc` >> simp[OPTION_TO_LIST_def]) >>
  `fn_entry_label fn = SOME entry.bb_label` by
    (qpat_assum `fn_entry_label efn = fn_entry_label fn` (SUBST1_TAC o SYM) >>
     pure_rewrite_tac[fn_entry_label_def, entry_block_def] >>
     qpat_assum `efn.fn_blocks = _` (pure_rewrite_tac o single) >> simp[]) >>
  `raw_entry.bb_label = entry.bb_label` by fs[fn_entry_label_def, entry_block_def] >>
  `lbl = entry.bb_label ==> bb = raw_entry /\ code = lentry.bb_instructions` by
    (strip_tac >>
     `raw_entry.bb_label = lbl /\ lentry.bb_label = lbl` by metis_tac[] >>
     `bb = raw_entry` by
       (qpat_assum `lookup_block lbl fn.fn_blocks = SOME bb` mp_tac >>
        qpat_assum `fn.fn_blocks = _` (pure_rewrite_tac o single) >>
        qpat_assum `raw_entry.bb_label = lbl`
          (fn th => pure_rewrite_tac[lookup_block_def, FIND_thm, th]) >> simp[]) >>
     `lookup_block lbl blocks = SOME lentry` by
       (qpat_assum `blocks = _` (pure_rewrite_tac o single) >>
        qpat_assum `lentry.bb_label = lbl`
          (fn th => pure_rewrite_tac[lookup_block_def, FIND_thm, th]) >> simp[]) >>
     `lentry = bb with bb_instructions := code` by gvs[] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `lentry = _` (pure_rewrite_tac o single) >>
     simp[basic_block_accfupds]) >>
  `fmp_stage_tidx rp NONE lbl bb.bb_instructions 0 = 0` by
    simp[fmp_stage_tidx_def] >>
  `(!n. fmp_stage_tidx rp rt lbl bb.bb_instructions n =
        fmp_stage_tidx rp NONE lbl bb.bb_instructions n) ==>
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
      EVERY (\x. ~MEM x.inst_opcode [DALLOCA; SETFMP]) (pre ++ old) /\
      (!j. j < LENGTH pre + LENGTH old ==> FLOOKUP rp (lbl,j) = NONE) /\
      LENGTH middle = LENGTH old + 1 /\ EVERY (\x. P x.inst_opcode) middle ==>
      i < LENGTH (pre ++ middle ++ after) /\
      P (EL i (pre ++ middle ++ after)).inst_opcode` by
    (map_every qx_gen_tac [`pre`,`old`,`sp_suffix`,`after`,`middle`] >>
     strip_tac >> irule fmp_cover_root_splice >> conj_tac >- simp[] >>
     qexistsl_tac [`idx`,`lbl`,`old`,`rp`,`sp_suffix`] >>
     qpat_assum `bb.bb_instructions = pre ++ old ++ sp_suffix`
       (pure_rewrite_tac o single o SYM) >>
     qpat_assum `code = pre ++ old ++ after` (pure_rewrite_tac o single o SYM) >>
     qpat_assum `rt = SOME _` (pure_rewrite_tac o single o SYM) >>
     conj_tac >- asm "raw" ACCEPT_TAC >>
     simp[IgnAsm `rt = SOME _`, IgnAsm `bb.bb_instructions = pre ++ old ++ sp_suffix`] >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  pop_assum (mk_asm "spliced") >>
  `lookup_block lbl blocks = SOME (bb with bb_instructions := code)` by
    (qpat_assum `bb.bb_label = lbl` (pure_rewrite_tac o single o SYM) >>
     first_assum ACCEPT_TAC) >>
  `fmp_stage_root infos ctx fn =
   (if info.fi_needs_fmp then SOME (entry.bb_label, LENGTH users + LENGTH (OPTION_TO_LIST oldpc))
    else NONE)` by metis_tac[] >>
  qpat_x_assum `blocks = lentry::lrest` SUBST_ALL_TAC >>
  `physical = NONE ==> out = lentry::lrest` by
    (strip_tac >> `newpc = oldpc` by
       (qpat_assum `physical = NONE ==> newpc = oldpc` irule >> first_assum ACCEPT_TAC) >>
     `fmp_install_root ectx efn (FmpRootLayout (LENGTH users) NONE oldpc s2)
        (lentry::lrest) = SOME (out,s2)` by metis_tac[] >>
     drule_all fmp_control_install_no_root >> simp[]) >>
  `physical = NONE \/ lbl <> entry.bb_label ==>
     lookup_block lbl out = SOME (bb with bb_instructions := code)` by
    (strip_tac
     >- (`out = lentry::lrest` by metis_tac[] >> simp[]) >>
     `lbl <> lentry.bb_label` by simp[] >>
     drule_all fmp_control_install_other >> simp[]) >>
  `EVERY (\x. is_param_opcode x.inst_opcode) (users ++ OPTION_TO_LIST oldpc)` by
    (`(case oldpc of NONE => [] | SOME j => [j]) = OPTION_TO_LIST oldpc` by
       (Cases_on `oldpc` >> simp[OPTION_TO_LIST_def]) >>
     qpat_assum `split_fmp_entry efn = _` (mp_tac o MATCH_MP split_fmp_entry_parameter_prefix) >>
     qpat_assum `(case oldpc of NONE => [] | SOME j => [j]) = OPTION_TO_LIST oldpc`
       (pure_rewrite_tac o single) >>
     simp[EVERY_MEM, is_param_opcode_iff, AC DISJ_COMM DISJ_ASSOC]) >>
  `EVERY (\x. ~MEM x.inst_opcode [DALLOCA; SETFMP]) (users ++ OPTION_TO_LIST oldpc)` by
    (pure_rewrite_tac[EVERY_MEM] >> qx_gen_tac `x` >> strip_tac >>
     qpat_assum `EVERY (\x. is_param_opcode x.inst_opcode) _`
       (mp_tac o Q.SPEC `x` o REWRITE_RULE [EVERY_MEM]) >>
     simp[is_param_opcode_iff] >> strip_tac >> simp[]) >>
  `lbl = entry.bb_label ==> !j. j < LENGTH users + LENGTH (OPTION_TO_LIST oldpc) ==>
     FLOOKUP rp (lbl,j) = NONE` by
    (strip_tac >> qx_gen_tac `j` >> strip_tac >>
     `bb = raw_entry` by metis_tac[] >>
     `FLOOKUP plan (lbl,j) = NONE` by
       (drule_all fmp_control_prefix_plan_absent >> simp[]) >>
     `FILTER (\x. x.inst_opcode <> SETFMP) (TAKE j (users ++ OPTION_TO_LIST oldpc)) =
      TAKE j (users ++ OPTION_TO_LIST oldpc)` by
       (simp[FILTER_EQ_ID] >> irule EVERY_TAKE >>
        qpat_assum `EVERY _ (users ++ OPTION_TO_LIST oldpc)` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
        simp[EVERY_MEM] >> metis_tac[]) >>
     `fmp_erased_index bb.bb_instructions j = j` by
       simp[fmp_erased_index_def, TAKE_APPEND1, LENGTH_TAKE] >>
     qpat_assum `lookup_block lbl fn.fn_blocks = SOME bb`
       (mp_then Any mp_tac fmp_stage_plan_lookup) >>
     disch_then drule >> disch_then (qspec_then `j` mp_tac) >>
     qpat_assum `fmp_erased_index bb.bb_instructions j = j` (pure_rewrite_tac o single) >>
     qpat_assum `FLOOKUP plan (lbl,j) = NONE` (pure_rewrite_tac o single) >>
     simp[Abbr `rp`]) >>
  (* With no seed map, only a physical root can change the raw block. *)
  reverse (Cases_on `fn_is_context_entry ctx fn /\ info.fi_needs_fmp`)
  >- (`~(fn_is_context_entry ectx efn /\ info.fi_needs_fmp)` by metis_tac[] >>
      `roots = FEMPTY` by
        (qpat_assum `if fn_is_context_entry ectx efn /\ info.fi_needs_fmp then _ else _` mp_tac >>
         qpat_assum `~(fn_is_context_entry ectx efn /\ info.fi_needs_fmp)`
           (fn th => pure_rewrite_tac[th, COND_CLAUSES]) >> simp[]) >>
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
      `fmp_install_root ectx efn (FmpRootLayout (LENGTH users) physical newpc layout_s)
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
      asm "spliced" (qspecl_then [`users`,`OPTION_TO_LIST oldpc`,`raw_suffix`,`tail`,`middle`] mp_tac) >>
      impl_tac >- (simp[Abbr `rt`] >> metis_tac[]) >> simp[]) >>
  `fn_is_context_entry ctx fn /\ info.fi_needs_fmp /\ physical = NONE` by metis_tac[] >>
  qpat_x_assum `if fn_is_context_entry ectx efn /\ info.fi_needs_fmp then _ else _` mp_tac >>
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
    (drule_all fmp_make_entry_roots_bound >>
     disch_then (qspec_then `0` strip_assume_tac) >> first_assum ACCEPT_TAC) >>
  `fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels` by
    (qpat_assum `efn = _` (pure_rewrite_tac o single o SYM) >> simp[]) >>
  qpat_assum `lookup_block lbl out = _` (mp_then (Pos hd) mp_tac fmp_install_entry_root_lookup) >>
  disch_then drule >>
  disch_then (qspec_then `THE (fn_entry_label fn)`
    (qx_choose_then `n` (strip_assume_tac o SRULE [basic_block_accfupds]))) >>
  (* The seed uses the same parameter or PHI cutoff before and after the walk. *)
  `?pre body after.
     bb.bb_instructions = pre ++ body /\ code = pre ++ after /\ LENGTH pre = n /\
     rt = SOME (lbl,n) /\ EVERY (\x. ~MEM x.inst_opcode [DALLOCA; SETFMP]) pre /\
     (!j. j < LENGTH pre ==> FLOOKUP rp (lbl,j) = NONE)` by
    ((Cases_on `lbl = entry.bb_label`
     >- (`bb = raw_entry /\ code = lentry.bb_instructions` by metis_tac[] >>
         `fn_entry_label fn = SOME lbl` by metis_tac[] >>
         qabbrev_tac `pre = users ++ OPTION_TO_LIST oldpc` >>
         `bb.bb_instructions = pre ++ raw_suffix /\ code = pre ++ tail` by
           simp[Abbr `pre`] >>
         `FILTER (\x. is_param_opcode x.inst_opcode) pre = pre` by
           simp[FILTER_EQ_ID, Abbr `pre`] >>
         `FILTER (\x. x.inst_opcode <> SETFMP) pre = pre` by
           (simp[FILTER_EQ_ID, EVERY_MEM, Abbr `pre`] >> fs[EVERY_MEM]) >>
         `LENGTH (FILTER (\x. is_param_opcode x.inst_opcode) bb.bb_instructions) =
          LENGTH pre` by
           (qpat_assum `split_fmp_entry fn = _` (mp_then (Pos hd) mp_tac fmp_control_entry_prefix) >>
            disch_then drule_all >> strip_tac >> simp[Abbr `pre`]) >>
         `FILTER (\x. is_param_opcode x.inst_opcode) raw_suffix = []` by
           (qpat_x_assum `LENGTH (FILTER _ bb.bb_instructions) = _` mp_tac >>
            simp[FILTER_APPEND, IgnAsm `bb = raw_entry`]) >>
         `FILTER (\x. is_param_opcode x.inst_opcode) suffix = []` by
           (qpat_assum `FILTER (\x. x.inst_opcode <> SETFMP) raw_suffix = suffix`
              (pure_rewrite_tac o single o SYM) >>
            qpat_assum `FILTER (\x. is_param_opcode x.inst_opcode) raw_suffix = []`
              (mp_tac o REWRITE_RULE [FILTER_EQ_NIL, EVERY_MEM]) >>
            simp[FILTER_EQ_NIL, EVERY_MEM, MEM_FILTER]) >>
         `fmp_lower_indexed infos ectx runner lbl 0 walk_s rs (pre ++ suffix) =
          SOME (pre ++ tail,left,walk_s')` by
           (qpat_assum `fmp_lower_indexed _ ectx _ _ 0 walk_s rs _ = SOME (code,_,_)` mp_tac >>
            qpat_assum `bb.bb_label = lbl` (pure_rewrite_tac o single) >>
            qpat_assum `bb.bb_instructions = pre ++ raw_suffix` (pure_rewrite_tac o single) >>
            qpat_assum `code = pre ++ tail` (pure_rewrite_tac o single) >>
            pure_rewrite_tac[FILTER_APPEND] >>
            qpat_assum `FILTER (\x. x.inst_opcode <> SETFMP) pre = pre`
              (pure_rewrite_tac o single) >>
            qpat_assum `FILTER (\x. x.inst_opcode <> SETFMP) raw_suffix = suffix`
              (pure_rewrite_tac o single) >>
            disch_then ACCEPT_TAC) >>
         `FILTER (\x. is_param_opcode x.inst_opcode) tail = []` by
           (drule_all fmp_cover_walk_parameter_tail >> simp[]) >>
         `n = LENGTH pre` by
           (qpat_assum `n = _` mp_tac >>
            simp[FILTER_APPEND, IgnAsm `code = lentry.bb_instructions`]) >>
         qexistsl_tac [`pre`,`raw_suffix`,`tail`] >>
         simp[FILTER_APPEND, Abbr `rt`, IgnAsm `bb = raw_entry`] >>
         fs[Abbr `pre`]) >>
     drule_all fmp_cover_seed_phi_prefix >> strip_tac >>
     qabbrev_tac `p = phi_prefix_length bb.bb_instructions` >>
     `p <= LENGTH bb.bb_instructions` by
       simp[Abbr `p`, venomExecProofsTheory.phi_prefix_length_le] >>
     `n = p` by (qpat_assum `n = _` mp_tac >> simp[]) >>
     qexistsl_tac [`TAKE p bb.bb_instructions`,`DROP p bb.bb_instructions`,`DROP p code`] >>
     conj_tac >- simp[] >>
     conj_tac >- (qpat_assum `TAKE p code = _` (pure_rewrite_tac o single o SYM) >> simp[]) >>
     simp[EVERY_EL, EL_TAKE, Abbr `rt`, Abbr `rp`] >>
     rpt strip_tac >>
     `(EL n' bb.bb_instructions).inst_opcode = PHI` by
       metis_tac[venomExecProofsTheory.phi_prefix_length_el_phi, markerTheory.Abbrev_def] >>
     simp[] >> (bossLib.gvs []))) >>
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
     disch_then (qspec_then `info` mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
     `wf_function efn` by gvs[analyze_fmp_reclaims_def, AllCaseEqs()] >>
     `erase_dalloca_restores infos fn = strip_dalloca_restores fn` by fs[fmp_stage_lowered_def] >>
     `efn.fn_fmp_signature = NONE /\ FLOOKUP infos efn.fn_name = SOME info` by
       simp[strip_dalloca_restores_def] >>
     `fmp_stage_root infos ectx efn = fmp_stage_root infos ctx fn` by
       (qpat_assum `efn = _` SUBST1_TAC >> qpat_assum `ectx = _` SUBST1_TAC >>
        irule fmp_stage_root_strip >>
        qpat_assum `efn = _` (fn th => once_rewrite_tac[GSYM th]) >> simp[]) >>
     drule split_fmp_entry_reconstruct >> strip_tac >>
     drule_all fmp_control_root_layout >> strip_tac >>
     qpat_assum `fmp_stage_root infos ectx efn = fmp_stage_root infos ctx fn`
       (SUBST1_TAC o SYM) >> simp[]) >>
  `(fn.fn_fmp_signature = NONE /\
    (?info labels. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp /\
                   fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\ MEM lbl labels)) <=>
   (IS_SOME (fmp_stage_root infos ctx fn) /\
    (?labels. fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\ MEM lbl labels))` by
    (qpat_x_assum `IS_SOME _ <=> _` (pure_rewrite_tac o single) >> metis_tac[]) >>
  qpat_x_assum `IS_SOME _ <=> _` kall_tac >>
  `root =
     if fn_is_context_entry ctx fn /\ IS_SOME (fmp_stage_root infos ctx fn) then
       (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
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
     Cases_on `fmp_entry_root_blocks infos (strip_dalloca_restores fn)` >> simp[]) >>
  irule fmp_cover_inserted_from_root_structural >>
  goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
  qexistsl_tac [`ctx`,`fn`,`infos`,`runner`] >>
  qpat_x_assum `root = if _ /\ _ then _ else _` (pure_rewrite_tac o single o SYM) >>
  simp[]
QED
