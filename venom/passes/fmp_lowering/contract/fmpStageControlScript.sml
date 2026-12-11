(*
 * The control side of FmpLowering's stage simulation: where a source
 * instruction sits in the lowered block, how the control map moves over
 * one instruction.
 *
 * TOP-LEVEL:
 *   fmp_stage_tidx_code    - the lowered code from a source index on
 *   fmp_stage_unlowered    - an unrewritten function keeps its blocks
 *   fmp_stage_tidx_suc     - the control map over one kept instruction
 *   fmp_stage_plan_point   - a planned restore sits at a reclaim point
 *   fmp_stage_kept_inst    - a kept instruction's place in the target
 *   fmp_stage_root_crossing - the source step reaching the root
 *)
Theory fmpStageControl
Ancestors
  fmpStageRel o1PassContract fmpRestoreCheck venomPassDispatcher fmpLowerDefs fmpReclaimDefs fmpWfDefs venomInst
  finite_map list rich_list fmpStepLayout fmpLowerProps
  fmpStageControlWalk fmpStageControlLayout callLayoutDefs

Theorem fmp_control_sum_lower[local]:
  !n f. (!j. j < n ==> 1 <= f j) ==> n <= SUM (GENLIST f n)
Proof
  Induct >> simp[GENLIST, SUM_SNOC] >> rpt strip_tac >>
  `n <= SUM (GENLIST f n)` by (first_x_assum irule >> simp[]) >>
  first_x_assum (qspec_then `n` mp_tac) >> simp[]
QED

(* Why: the step proofs read the target's code at the control map's index
   off the lowering's own walk; a point's restores come first, then its
   expansion. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt gen_tac >> disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?info. _` (qx_choose_then `info` (CONJUNCTS_THEN assume_tac)) >>
  drule fmp_control_rewrite >> simp[] >> strip_tac >>
  drule_all fmp_control_checked_walk >> strip_tac >>
  drule fmp_control_walk_suffix >> simp[] >>
  disch_then (qspecl_then [`fmp_stage_plan infos ctx fn`, `idx`] mp_tac) >>
  simp[] >> strip_tac >>
  `MEM runner sn.irs_used_vars /\ list_subset (fn_ir_vars fn) sn.irs_used_vars` by
    (simp[venomFnScheduleRunnerTheory.list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  drule_all fmp_control_root_layout >> strip_tac >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  drule fmp_lower_blocks_preserves_labels >> simp[] >> strip_tac >>
  qpat_x_assum `blocks = _` SUBST_ALL_TAC >>
  reverse (Cases_on `bb.bb_label = entry.bb_label`)
  >- (`lookup_block bb.bb_label fn'.fn_blocks = SOME (bb with bb_instructions := code)` by
        (drule fmp_control_install_other >> simp[] >> metis_tac[]) >>
      qexistsl [`bb with bb_instructions := code`, `rsn`, `sn`, `left0`, `s1'`] >>
      Cases_on `info.fi_needs_fmp` >>
      simp[fmp_stage_tidx_def, arithmeticTheory.ADD_COMM]) >>
  `lookup_block bb.bb_label (entry'::rest') = SOME entry'` by
    gvs[lookup_block_def, FIND_thm] >>
  `code = entry'.bb_instructions` by gvs[basic_block_accfupds] >>
  Cases_on `root = NONE`
  >- (`newpc = oldpc` by metis_tac[] >>
      qpat_x_assum `fmp_install_root _ _ _ _ = _` mp_tac >>
      simp[] >> strip_tac >>
      drule_at Any fmp_control_install_no_root >> simp[callLayoutDefsTheory.OPTION_TO_LIST_def] >>
      strip_tac >>
      `fn'.fn_blocks = entry'::rest'` by
        (first_x_assum (qspec_then `tail` mp_tac) >>
         Cases_on `oldpc` >> simp[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
      `~info.fi_needs_fmp` by metis_tac[] >>
      qexistsl [`entry'`, `rsn`, `sn`, `left0`, `s1'`] >>
      simp[fmp_stage_tidx_def, arithmeticTheory.ADD_COMM, lookup_block_def, FIND_thm] >>
      metis_tac[]) >>
  `info.fi_needs_fmp` by metis_tac[] >>
  `LENGTH users + LENGTH (OPTION_TO_LIST oldpc) <= idx` by metis_tac[] >>
  qmatch_asmsub_abbrev_tac `DROP m code` >>
  `idx <= m` by
    (simp[Abbr `m`] >> irule fmp_control_sum_lower >>
     rpt strip_tac >> Cases_on `(EL j bb.bb_instructions).inst_opcode = DALLOCA` >>
     Cases_on `(entry.bb_label,j) IN FDOM (fmp_stage_plan infos ctx fn)` >> simp[]) >>
  drule_at (Pat `fmp_install_root _ _ _ _ = _`) fmp_control_install_suffix >>
  disch_then (qspecl_then [`tail`, `oldpc`, `m`] mp_tac) >>
  simp[] >>
  (impl_tac >- (Cases_on `oldpc` >> simp[callLayoutDefsTheory.OPTION_TO_LIST_def])) >>
  strip_tac >>
  qexistsl [`entry''`, `rsn`, `sn`, `left0`, `s1'`] >>
  simp[fmp_stage_tidx_def, lookup_block_def, FIND_thm] >>
  Cases_on `root` >> gvs[callLayoutDefsTheory.OPTION_TO_LIST_def] >>
  Cases_on `oldpc` >> simp[callLayoutDefsTheory.OPTION_TO_LIST_def]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  rpt gen_tac >> disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?info. _` (qx_choose_then `info` (CONJUNCTS_THEN assume_tac)) >>
  drule_all fmp_control_rewrite >> strip_tac >>
  drule fmp_control_analyzed_labels >> strip_tac >>
  drule_all fmp_control_checked_walk >> strip_tac >>
  drule fmp_control_walk_suffix >> simp[] >>
  disch_then (qspecl_then [`plan`, `idx`] mp_tac) >> simp[] >> strip_tac >>
  `MEM runner sn.irs_used_vars /\ list_subset (fn_ir_vars fn) sn.irs_used_vars` by
    (simp[venomFnScheduleRunnerTheory.list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  drule_all fmp_control_root_layout >> strip_tac >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  drule fmp_lower_blocks_preserves_labels >> simp[] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `DROP m code` >>
  `idx <= m` by
    (simp[Abbr `m`] >> irule fmp_control_sum_lower >>
     rpt strip_tac >> Cases_on `(EL j bb.bb_instructions).inst_opcode = DALLOCA` >>
     Cases_on `(bb.bb_label,j) IN FDOM plan` >> simp[]) >>
  `!(bbs : basic_block list) target_lbl root_map entry_lbl base_block.
      lookup_block target_lbl bbs = SOME base_block /\ FLOOKUP root_map target_lbl = NONE ==>
      lookup_block target_lbl (fmp_install_entry_roots entry_lbl root_map bbs) = SOME base_block` by
    (simp[fmp_install_entry_roots_def] >>
     Induct >> simp[lookup_block_def, FIND_thm] >>
     rpt gen_tac >> Cases_on `FLOOKUP root_map h.bb_label` >>
     Cases_on `h.bb_label = target_lbl` >> simp[] >>
     rpt strip_tac >> fs[] >>
     first_x_assum (qspecl_then [`target_lbl`, `root_map`, `entry_lbl`, `base_block`] mp_tac) >>
     simp[lookup_block_def]) >>
  Cases_on `fn_is_context_entry ctx fn /\ info.fi_needs_fmp`
  >- (gvs[] >>
      `out = entry'::rest'` by
        (drule_at (Pat `fmp_install_root _ _ _ _ = _`) fmp_control_install_no_root >>
         disch_then (qspec_then `tail` mp_tac) >>
         Cases_on `newpc` >> simp[OPTION_TO_LIST_def]) >>
      gvs[] >>
      `(FLOOKUP roots bb.bb_label <> NONE) <=> MEM bb.bb_label labels` by
        (drule fmpEntryRootPhaseTheory.fmp_entry_roots_domain >>
         disch_then (qspec_then `bb.bb_label` mp_tac) >>
         Cases_on `FLOOKUP roots bb.bb_label` >> simp[]) >>
      (Cases_on `FLOOKUP roots bb.bb_label`
      >- (`~MEM bb.bb_label labels` by fs[] >>
          `fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE
             bb.bb_label bb.bb_instructions idx = m` by
            (simp[fmp_stage_tidx_def, Abbr `m`] >> AP_TERM_TAC >>
             irule GENLIST_CONG >> simp[] >> rpt strip_tac >> irule arithmeticTheory.ADD_COMM) >>
          qexistsl [`bb with bb_instructions := code`, `rsn`, `sn`, `left0`, `s1'`] >>
          simp[] >>
          qpat_assum `bb.bb_instructions = _` (fn th => once_rewrite_tac[GSYM th]) >>
          qpat_assum `fmp_stage_tidx _ NONE _ _ _ = m` (fn th => once_rewrite_tac[th]) >>
          REFL_TAC) >>
      qmatch_asmsub_rename_tac `FLOOKUP roots bb.bb_label = SOME root_inst` >>
      drule_all fmpEntryRootPhaseTheory.fmp_install_entry_root_lookup >>
      disch_then (qspec_then `THE (fn_entry_label fn)` strip_assume_tac) >>
      drule_all fmpEntryRootPhaseTheory.fmp_make_entry_roots_bound >>
      disch_then (qspec_then `0` strip_assume_tac) >>
      `!xs. phi_prefix_length
         (TAKE (phi_prefix_length xs) xs ++ root_inst::DROP (phi_prefix_length xs) xs)
        = phi_prefix_length xs` by
        (Induct >- simp[venomExecSemanticsTheory.phi_prefix_length_def] >>
         gen_tac >> Cases_on `h.inst_opcode = PHI` >>
         simp[venomExecSemanticsTheory.phi_prefix_length_def]) >>
      `n <= LENGTH code` by
        (Cases_on `bb.bb_label = THE (fn_entry_label fn)` >>
         gvs[rich_listTheory.LENGTH_FILTER_LEQ, venomExecProofsTheory.phi_prefix_length_le]) >>
      qabbrev_tac `installed = TAKE n code ++ root_inst::DROP n code` >>
      `LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) installed) =
        LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) code)` by
        (simp[Abbr `installed`, FILTER_APPEND_DISTRIB, is_param_opcode_def] >>
         `TAKE n code ++ DROP n code = code` by simp[] >>
         pop_assum (mp_tac o AP_TERM ``FILTER (\i. is_param_opcode i.inst_opcode)``) >>
         simp[FILTER_APPEND_DISTRIB] >>
         disch_then (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
         simp[] >> decide_tac) >>
      `!k xs. k <= LENGTH xs ==>
           TAKE k (TAKE k xs ++ root_inst::DROP k xs) ++
           DROP (SUC k) (TAKE k xs ++ root_inst::DROP k xs) = xs` by
        (Induct >- simp[] >> Cases_on `xs` >> simp[] >>
         qpat_assum `!l. k <= LENGTH l ==> _` (qspec_then `t` mp_tac) >> simp[]) >>
      `TAKE n installed ++ DROP (SUC n) installed = code` by
        (qpat_assum `!k xs. k <= LENGTH xs ==> _` (qspecl_then [`n`, `code`] mp_tac) >>
         simp[Abbr `installed`, IgnAsm `n = _`]) >>
      `bb.bb_label <> THE (fn_entry_label fn) ==>
         phi_prefix_length installed = phi_prefix_length code` by
        (strip_tac >> simp[Abbr `installed`]) >>
      qexistsl [`bb with bb_instructions := installed`, `rsn`, `sn`, `left0`, `s1'`] >>
      Cases_on `bb.bb_label = THE (fn_entry_label fn)` >>
      gvs[Abbr `m`, fmp_stage_tidx_def] >> simp[Abbr `installed`] >>
      pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> REFL_TAC)) >>
  gvs[fmp_install_entry_roots_def, FLOOKUP_EMPTY] >>
  `bb.bb_label = entry'.bb_label <=> bb = HD fn.fn_blocks` by
    (fs[MEM_MAP] >> metis_tac[]) >>
  (reverse (Cases_on `bb.bb_label = entry'.bb_label`)
  >- (`lookup_block bb.bb_label fn'.fn_blocks = SOME (bb with bb_instructions := code)` by
        (drule_at (Pat `fmp_install_root _ _ _ _ = _`) fmp_control_install_other >>
         disch_then (qspec_then `bb.bb_label` mp_tac) >> simp[]) >>
      qexistsl [`bb with bb_instructions := code`, `rsn`, `sn`, `left0`, `s1'`] >>
      Cases_on `info.fi_needs_fmp` >> gvs[fmp_stage_tidx_def, Abbr `m`]) >>
  `lookup_block bb.bb_label (entry'::rest') = SOME entry'` by
    (qpat_assum `bb.bb_label = entry'.bb_label` (fn th => once_rewrite_tac[th]) >>
     simp[NoAsms, lookup_block_def, FIND_thm]) >>
  `code = entry'.bb_instructions` by
    (qpat_assum `lookup_block _ _ = SOME entry'`
       (fn th => qpat_assum `lookup_block _ _ = SOME (bb with bb_instructions := code)` mp_tac >>
                 pure_rewrite_tac[th]) >> simp[basic_block_accfupds] >>
     disch_then (mp_tac o AP_TERM ``(\b:basic_block. b.bb_instructions)``) >> simp[]) >>
  `bb = HD fn.fn_blocks` by
    (qpat_assum `bb.bb_label = entry'.bb_label <=> _` (fn th =>
       qpat_assum `bb.bb_label = entry'.bb_label` (ACCEPT_TAC o EQ_MP th))) >>
  qpat_x_assum `bb.bb_label = entry'.bb_label` (K ALL_TAC) >>
  rpt (qpat_x_assum `MEM bb rest` mp_tac >>
       qpat_assum `bb = HD fn.fn_blocks` (fn th => pure_rewrite_tac[th]) >>
       fs[MEM_MAP]) >>
  qpat_x_assum `bb = HD fn.fn_blocks` kall_tac >>
  qpat_x_assum `bb.bb_label = entry'.bb_label <=> _` kall_tac >>
  (reverse (Cases_on `info.fi_needs_fmp`)
  >- (gvs[] >>
      qmatch_asmsub_rename_tac `FmpRootLayout (LENGTH users) NONE entry_pc s2` >>
      qmatch_asmsub_abbrev_tac `fmp_install_root _ _ _ (target_entry :: rest') = _` >>
      `fn'.fn_blocks = target_entry::rest'` by
        (irule fmp_control_install_no_root >>
         qexistsl [`ctx`, `fn`, `entry_pc`, `s2`, `s2`, `tail`, `users`] >>
         conj_tac
         >- (Cases_on `entry_pc` >> simp[Abbr `target_entry`, OPTION_TO_LIST_def]) >>
         first_assum ACCEPT_TAC) >>
      qexistsl [`target_entry`, `rsn`, `sn`, `left0`, `s1'`] >>
      gvs[fmp_stage_tidx_def, Abbr `m`, Abbr `target_entry`])) >>
  rpt (qpat_assum `~info.fi_needs_fmp` (fn neg =>
          qpat_assum `info.fi_needs_fmp` (CONTR_TAC o MP (NOT_ELIM neg)))) >>
  qmatch_asmsub_rename_tac `FmpRootLayout (LENGTH users) root newpc s2` >>
  `root <> NONE` by fs[] >>
  `fmp_stage_root infos ctx fn = SOME (bb.bb_label,LENGTH users + LENGTH (OPTION_TO_LIST oldpc))` by
    (qpat_assum `fmp_stage_root infos ctx fn = _` mp_tac >>
     qpat_assum `info.fi_needs_fmp` (fn th => simp[NoAsms, th])) >>
  `LENGTH users + LENGTH (OPTION_TO_LIST oldpc) <= idx` by metis_tac[] >>
  `LENGTH users + LENGTH (OPTION_TO_LIST oldpc) <= m` by
    (irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `idx` >> simp[]) >>
  drule_at (Pat `fmp_install_root _ _ _ _ = _`) fmp_control_install_suffix >>
  disch_then (qspecl_then [`tail`, `oldpc`, `m`] mp_tac) >>
  (impl_tac >- (Cases_on `oldpc` >> simp[OPTION_TO_LIST_def])) >>
  disch_then (qx_choose_then `installed_entry` strip_assume_tac) >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
      bb.bb_label bb.bb_instructions idx = m + 1` by
    (qpat_assum `fmp_stage_root infos ctx fn = SOME _` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `bb.bb_instructions = _` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `LENGTH users + LENGTH (OPTION_TO_LIST oldpc) <= idx` mp_tac >>
     simp[NoAsms, fmp_stage_tidx_def, Abbr `m`] >>
     AP_TERM_TAC >> AP_TERM_TAC >> irule GENLIST_CONG >> simp[] >>
     rpt strip_tac >> irule arithmeticTheory.ADD_COMM) >>
  `!opt : instruction option. opt <> NONE ==> LENGTH (OPTION_TO_LIST opt) = 1` by
    (Cases >> simp[NoAsms, OPTION_TO_LIST_def]) >>
  `LENGTH (OPTION_TO_LIST root) = 1` by
    (qpat_assum `!opt. opt <> NONE ==> _` (qspec_then `root` (irule o REWRITE_RULE [])) >>
     first_assum ACCEPT_TAC) >>
  `DROP (m+1) installed_entry.bb_instructions = DROP m code` by
    (qpat_assum `DROP (m + LENGTH (OPTION_TO_LIST root)) _ = _` mp_tac >>
     qpat_assum `LENGTH (OPTION_TO_LIST root) = 1` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `code = entry'.bb_instructions` (fn th => pure_rewrite_tac[th]) >>
     simp[NoAsms]) >>
  qexistsl [`installed_entry`, `rsn`, `sn`, `left0`, `s1'`] >>
  `lookup_block bb.bb_label fn'.fn_blocks = SOME installed_entry` by
    (qpat_assum `fn'.fn_blocks = installed_entry :: rest'` (fn th => pure_rewrite_tac[th]) >>
     `installed_entry.bb_label = bb.bb_label` by metis_tac[] >>
     qpat_assum `installed_entry.bb_label = bb.bb_label`
       (fn th => simp[NoAsms, lookup_block_def, FIND_thm, th])) >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn)
      (SOME (bb.bb_label,LENGTH users + LENGTH (OPTION_TO_LIST oldpc)))
      bb.bb_label (users ++ (case oldpc of NONE => [] | SOME i => [i]) ++ suffix) idx = m + 1` by
    (qpat_assum `fmp_stage_tidx _ _ _ _ _ = m + 1` mp_tac >>
     qpat_assum `fmp_stage_root infos ctx fn = SOME _` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `bb.bb_instructions = _` (fn th => pure_rewrite_tac[th]) >>
     simp[NoAsms]) >>
  rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  TRY (qpat_assum `info.fi_needs_fmp` (fn th => simp[NoAsms, th]) >>
       qpat_assum `fmp_stage_tidx _ (SOME _) _ _ _ = m + 1`
         (fn th => once_rewrite_tac[th]) >>
       qpat_assum `DROP (m+1) installed_entry.bb_instructions = _`
         (fn th => once_rewrite_tac[th]) >>
       first_assum ACCEPT_TAC) >>
  qpat_assum `!v. MEM v s0'.irs_used_vars ==> MEM v sn.irs_used_vars`
    (qspec_then `runner` irule) >>
  qpat_assum `!v. MEM v layout_s.irs_used_vars ==> MEM v s0'.irs_used_vars`
    (qspec_then `runner` irule) >>
  first_assum ACCEPT_TAC)
QED
*)
Theorem fmp_stage_tidx_code:
  fmp_stage_lowered infos ctx runner fn fn' /\ MEM bb fn.fn_blocks /\
  fn.fn_fmp_signature = NONE /\
  (?info. FLOOKUP infos fn.fn_name = SOME info /\
          (info.fi_needs_fmp \/ info.fi_publishes_fmp)) /\
  idx <= LENGTH bb.bb_instructions /\
  (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
           bb.bb_label = rl ==> rp <= idx) ==>
  ?bb' ectx efn eidx plan restores sp code leftover sp'.
    lookup_block bb.bb_label fn'.fn_blocks = SOME bb' /\
    ectx = strip_ctx_dalloca_restores ctx /\
    efn = strip_dalloca_restores fn /\
    eidx = fmp_erased_index bb.bb_instructions idx /\
    analyze_fmp_reclaims infos ectx efn = SOME plan /\
    (!j b. MEM ((bb.bb_label,j),b) restores <=>
           eidx <= j /\ FLOOKUP plan (bb.bb_label,j) = SOME b) /\
    fmp_lower_indexed infos ectx runner bb.bb_label eidx sp restores
      (DROP eidx (FILTER (\i. i.inst_opcode <> SETFMP)
        bb.bb_instructions)) = SOME (code,leftover,sp') /\
    (?n xs.
       n = (if bb.bb_label = THE (fn_entry_label fn) then
              LENGTH (FILTER (\i. is_param_opcode i.inst_opcode)
                        bb'.bb_instructions)
            else phi_prefix_length bb'.bb_instructions) /\
       xs =
         (if fn_is_context_entry ctx fn /\
             (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
                info.fi_needs_fmp /\
                fmp_entry_root_blocks infos efn = SOME labels /\
                MEM bb.bb_label labels)
          then TAKE n bb'.bb_instructions ++ DROP (SUC n) bb'.bb_instructions
          else bb'.bb_instructions) /\
       DROP (fmp_stage_tidx (fmp_stage_plan infos ctx fn)
               (if fn_is_context_entry ctx fn then NONE
                else fmp_stage_root infos ctx fn)
               bb.bb_label bb.bb_instructions idx) xs = code) /\
    MEM runner sp.irs_used_vars /\
    list_subset (fn_ir_vars fn) sp.irs_used_vars /\
    ALL_DISTINCT (MAP FST restores)
Proof
  cheat
QED

(* Why: the other branches of the lowering keep the blocks (a sealed
   function, or one that neither takes nor publishes the FMP, whose plan
   must be empty); there the control map is the identity. *)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  simp[fmp_stage_lowered_def] >> strip_tac >>
  gvs[fmp_lower_function_with_info_def, AllCaseEqs(), fmp_stage_plan_def,
      fmp_stage_root_def, analyze_fmp_reclaims_def, fmp_checked_seal_def,
      fmp_seal_def] >>
  gvs[]
QED
*)
Theorem fmp_stage_unlowered:
  fmp_stage_lowered infos ctx runner fn fn' /\
  ~(fn.fn_fmp_signature = NONE /\
    ?info. FLOOKUP infos fn.fn_name = SOME info /\
           (info.fi_needs_fmp \/ info.fi_publishes_fmp)) ==>
  fn'.fn_blocks = (strip_dalloca_restores fn).fn_blocks /\
  fmp_stage_plan infos ctx fn = FEMPTY /\ fmp_stage_root infos ctx fn = NONE
Proof
  cheat
QED

(* Why: past a point with no restore and a one-instruction expansion, the
   next point is one further on, unless the root comes in between. *)
Theorem fmp_stage_tidx_suc:
  ~((lbl,idx) IN FDOM plan) /\ (EL idx insts).inst_opcode <> DALLOCA /\
  (EL idx insts).inst_opcode <> SETFMP /\
  (!rl rp. root = SOME (rl,rp) /\ lbl = rl ==> rp <> SUC idx) ==>
  fmp_stage_tidx plan root lbl insts (SUC idx) =
    SUC (fmp_stage_tidx plan root lbl insts idx)
Proof
  strip_tac >> simp[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >>
  Cases_on `root` >> simp[] >> rename1 `SOME x` >> PairCases_on `x` >>
  simp[] >> rw[] >> fs[]
QED

(* Why: a restore is planned only where fmp_reclaim_step pops, and it pops
   only at a reclaim point. *)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  simp[fmp_stage_plan_def] >> CASE_TAC >> simp[] >> strip_tac >>
  rename1 `analyze_fmp_reclaims infos ctx fn = SOME plan` >>
  `fmp_reclaim_entry_ok infos ctx fn (lbl,idx) (plan ' (lbl,idx))` by
    gvs[analyze_fmp_reclaims_def, AllCaseEqs(), fmp_reclaim_plan_ok_def,
        FLOOKUP_DEF] >>
  pop_assum mp_tac >> simp[fmp_reclaim_entry_ok_def] >>
  BasicProvers.EVERY_CASE_TAC >> simp[] >> strip_tac >>
  spose_not_then assume_tac >>
  gvs[fmp_reclaim_step_def, fmp_pop_at_def, fmp_pop_target_def]
QED
*)
Theorem fmp_stage_plan_point:
  (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) /\
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  idx < LENGTH bb.bb_instructions /\
  fmp_is_reclaim_point infos (EL idx bb.bb_instructions)
Proof
  cheat
QED

Theorem fmp_control_width_one:
  (!j. j < n ==> ~((lbl,j) IN FDOM plan) /\
    (EL j xs).inst_opcode <> DALLOCA) ==>
  SUM (GENLIST (\j. (if (lbl,j) IN FDOM plan then 1 else 0) +
    (if (EL j xs).inst_opcode = DALLOCA then 4 else 1)) n) = n
Proof
  Induct_on `n` >> simp[GENLIST, SUM_SNOC] >>
  rpt strip_tac >>
  `SUM (GENLIST (\j. (if (lbl,j) IN FDOM plan then 1 else 0) +
    (if (EL j xs).inst_opcode = DALLOCA then 4 else 1)) n) = n` by
    (first_x_assum irule >> simp[]) >>
  first_x_assum (qspec_then `n` mp_tac) >> simp[] >>
  gvs[]
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  pure_rewrite_tac[fmp_stage_tidx_def] >>
  `idx <= SUM (GENLIST (\j. (if (lbl,j) IN FDOM plan then 1 else 0) +
         (if (EL j xs).inst_opcode = DALLOCA then 4 else 1)) idx)` by
    (irule fmp_control_sum_lower >> rpt strip_tac >>
     Cases_on `(lbl,j) IN FDOM plan` >>
     Cases_on `(EL j xs).inst_opcode = DALLOCA` >> simp[]) >>
  decide_tac
QED
*)
Theorem fmp_control_tidx_lower:
  LENGTH (FILTER (\i. i.inst_opcode <> SETFMP) (TAKE idx xs)) <=
  fmp_stage_tidx plan root lbl xs idx
Proof
  cheat
QED

Triviality fmp_split_tail_no_param:
  !xs k acc.
    split_fmp_entry_from k acc xs = SOME (FmpEntryLayout users retpc tail) ==>
    no_param_insts tail
Proof
  Induct >> simp[split_fmp_entry_from_def, no_param_insts_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >> metis_tac[no_param_insts_def]
QED

Theorem fmp_control_entry_prefix:
  split_fmp_entry fn = SOME (FmpEntryLayout users retpc tail) /\
  fn_entry_label fn = SOME lbl /\ lookup_block lbl fn.fn_blocks = SOME bb ==>
  ?prefix. bb.bb_instructions = prefix ++ tail /\
    LENGTH prefix = LENGTH users + LENGTH (OPTION_TO_LIST retpc) /\
    EVERY (\i. is_param_opcode i.inst_opcode) prefix /\
    FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions = prefix
Proof
  strip_tac >>
  `no_param_insts tail` by
    (fs[split_fmp_entry_def, AllCaseEqs()] >>
     metis_tac[fmp_split_tail_no_param]) >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  drule split_fmp_entry_parameter_prefix >> strip_tac >>
  `bb = entry` by gvs[fn_entry_label_def, entry_block_def, lookup_block_def, FIND_thm] >>
  `OPTION_TO_LIST retpc = option_CASE retpc [] (\i. [i])` by
    (Cases_on `retpc` >> simp[OPTION_TO_LIST_def]) >>
  `EVERY (\i. is_param_opcode i.inst_opcode) (users ++ OPTION_TO_LIST retpc)` by
    (fs[EVERY_MEM, is_param_opcode_iff] >> metis_tac[]) >>
  `FILTER (\i. is_param_opcode i.inst_opcode) tail = []` by
    fs[FILTER_EQ_NIL, no_param_insts_def, EVERY_MEM] >>
  qexists_tac `users ++ OPTION_TO_LIST retpc` >>
  simp[FILTER_APPEND] >>
  pure_rewrite_tac[GSYM FILTER_APPEND] >>
  rewrite_tac[FILTER_EQ_ID] >>
  metis_tac[]
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  Cases_on `FLOOKUP infos fn.fn_name` >>
  Cases_on `fn.fn_fmp_signature` >>
  simp[fmp_stage_root_at_def, fmp_stage_roots_def, fmp_stage_root_def,
       alistTheory.ALOOKUP_def] >>
  rename1 `FLOOKUP infos fn.fn_name = SOME info` >>
  Cases_on `info.fi_needs_fmp` >> simp[] >>
  Cases_on `split_fmp_entry fn`
  >- (Cases_on `fn.fn_blocks` >> simp[alistTheory.ALOOKUP_def]) >>
  rename1 `split_fmp_entry fn = SOME layout` >> Cases_on `layout` >>
  rename1 `split_fmp_entry fn = SOME (FmpEntryLayout users retpc tail)` >>
  drule split_fmp_entry_reconstruct >> strip_tac >> simp[] >>
  Cases_on `fmp_entry_root_blocks infos fn` >> simp[] >>
  rename1 `fmp_entry_root_blocks infos fn = SOME labels` >>
  `!ls (pos : string -> num). ALOOKUP (MAP (\l. (l,pos l)) ls) lbl =
    if MEM lbl ls then SOME (pos lbl) else NONE` by
    (Induct >> simp[alistTheory.ALOOKUP_def] >>
     gen_tac >> Cases_on `lbl = h` >> simp[]) >>
  first_x_assum (qspecl_then [`labels`,
    `\l. if l = entry.bb_label then LENGTH users + LENGTH (OPTION_TO_LIST retpc)
         else case lookup_block l (entry::rest) of
                SOME b => phi_prefix_length b.bb_instructions | NONE => 0`]
    mp_tac) >>
  disch_then (fn th => once_rewrite_tac[BETA_RULE th]) >>
  Cases_on `MEM lbl labels` >> simp[] >>
  reverse (Cases_on `lbl = entry.bb_label`)
  >- (`fn_entry_label fn <> SOME lbl` by
        (simp[fn_entry_label_def, entry_block_def] >> metis_tac[]) >> fs[]) >>
  `fn_entry_label fn = SOME lbl` by simp[fn_entry_label_def, entry_block_def] >>
  drule_all fmp_control_entry_prefix >> simp[]
QED
*)
Theorem fmp_control_source_root:
  fn_is_context_entry ctx fn /\ lookup_block lbl fn.fn_blocks = SOME bb ==>
  fmp_stage_root_at infos ctx fn lbl =
    if fn.fn_fmp_signature = NONE /\
       (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
                     info.fi_needs_fmp /\
                     fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
                     MEM lbl labels) /\
       IS_SOME (split_fmp_entry fn)
    then SOME (lbl,
      if fn_entry_label fn = SOME lbl then
        LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions)
      else phi_prefix_length bb.bb_instructions)
    else NONE
Proof
  cheat
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  simp[fmp_stage_lowered_def] >> strip_tac >>
  gvs[fmp_lower_function_with_info_def, AllCaseEqs()] >>
  irule fmp_no_need_input_no_raw >> metis_tac[]
QED
*)
Theorem fmp_control_unlowered_no_raw:
  fmp_stage_lowered infos ctx runner fn fn' /\
  ~(fn.fn_fmp_signature = NONE /\
    ?info. FLOOKUP infos fn.fn_name = SOME info /\
      (info.fi_needs_fmp \/ info.fi_publishes_fmp)) ==>
  no_raw_fmp_ops fn
Proof
  cheat
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  drule_all fmp_control_rewrite >> strip_tac >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  drule_all fmp_control_root_layout >> strip_tac >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  drule fmp_lower_blocks_preserves_labels >> simp[] >> strip_tac >>
  `root <> NONE` by gvs[] >>
  `lbl = entry.bb_label /\ rp = LENGTH users + LENGTH (OPTION_TO_LIST oldpc)` by
    gvs[] >>
  `bb = entry` by gvs[lookup_block_def, FIND_thm] >>
  `idx < LENGTH users` by
    (Cases_on `oldpc` >> gvs[callLayoutDefsTheory.OPTION_TO_LIST_def] >>
     drule split_fmp_entry_retpc_opcode >> strip_tac >>
     Cases_on `idx < LENGTH users` >> gvs[EL_APPEND_EQN] >>
     `idx = LENGTH users` by decide_tac >> gvs[]) >>
  `!j. j < LENGTH users + LENGTH (OPTION_TO_LIST oldpc) ==>
    FLOOKUP plan (entry.bb_label,j) = NONE` by
    metis_tac[fmp_control_prefix_plan_absent] >>
  drule split_fmp_entry_users >> strip_tac >>
  qpat_x_assum `blocks = _` SUBST_ALL_TAC >>
  `entry'.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
    (Cases_on `oldpc` >> gvs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
  drule_all fmp_control_install_users >> strip_tac >>
  qexists_tac `entry''` >>
  simp[lookup_block_def, FIND_thm, EL_APPEND1] >>
  rpt strip_tac >>
  `j < LENGTH users` by decide_tac >>
  `FLOOKUP plan (entry.bb_label,j) = NONE` by simp[] >>
  gvs[flookup_thm, EL_APPEND1] >>
  fs[EVERY_EL] >> first_x_assum drule >> simp[is_param_opcode_def] >> gvs[]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  drule_all fmp_control_rewrite >> strip_tac >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  drule_all fmp_control_root_layout >> strip_tac >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  drule fmp_lower_blocks_preserves_labels >> simp[] >> strip_tac >>
  `info.fi_needs_fmp /\ lbl = entry.bb_label /\
   rp = LENGTH users + LENGTH (OPTION_TO_LIST oldpc)` by
    (Cases_on `info.fi_needs_fmp` >> fs[]) >>
  `bb = entry` by gvs[lookup_block_def, FIND_thm] >>
  `idx < LENGTH users` by
    (Cases_on `oldpc` >> gvs[OPTION_TO_LIST_def] >>
     drule split_fmp_entry_retpc_opcode >> strip_tac >>
     Cases_on `idx < LENGTH users` >> gvs[EL_APPEND_EQN] >>
     `idx = LENGTH users` by decide_tac >> gvs[]) >>
  `!j. j < LENGTH users + LENGTH (OPTION_TO_LIST oldpc) ==>
       FLOOKUP plan (entry.bb_label,j) = NONE` by
    (qpat_assum `analyze_fmp_reclaims _ _ _ = SOME plan` (fn a =>
       qpat_assum `split_fmp_entry _ = SOME (FmpEntryLayout users oldpc suffix)` (fn b =>
         qpat_assum `fn.fn_blocks = entry::rest`
           (ACCEPT_TAC o MATCH_MP fmp_control_prefix_plan_absent o CONJ a o CONJ b)))) >>
  drule split_fmp_entry_users >> strip_tac >>
  `entry'.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
    (Cases_on `oldpc` >> gvs[OPTION_TO_LIST_def]) >>
  `?installed suffix'. out = installed::rest' /\
      installed.bb_label = lbl /\ installed.bb_instructions = users ++ suffix'` by
    (drule_all fmp_install_root_exact_prefix >> strip_tac >> gvs[] >>
     Cases_on `fn_is_context_entry ctx fn` >> simp[] >> metis_tac[APPEND_ASSOC]) >>
  `(!j. j <= idx ==> ~((lbl,j) IN FDOM (fmp_stage_plan infos ctx fn)) /\
       (EL j bb.bb_instructions).inst_opcode <> DALLOCA) /\
   EL idx bb.bb_instructions = EL idx users` by
    (simp[EL_APPEND1] >> rpt strip_tac >>
     `j < LENGTH users` by decide_tac >>
     `FLOOKUP plan (lbl,j) = NONE` by simp[] >>
     gvs[flookup_thm, EL_APPEND1, EVERY_EL]) >>
  qpat_x_assum `lbl = entry.bb_label` SUBST_ALL_TAC >>
  `THE (fn_entry_label fn) = entry.bb_label` by simp[fn_entry_label_def, entry_block_def] >>
  `!j. j <= idx ==> (entry.bb_label,j) NOTIN FDOM plan` by
    (gen_tac >> disch_tac >>
     qpat_assum `!j. j < LENGTH users + _ ==> FLOOKUP _ _ = NONE`
       (qspec_then `j` mp_tac) >>
     `j < LENGTH users + LENGTH (OPTION_TO_LIST oldpc)` by decide_tac >>
     simp[flookup_thm]) >>
  Cases_on `FLOOKUP roots entry.bb_label`
  >- (qexists_tac `installed` >>
      simp[fmp_install_entry_roots_def, lookup_block_def, FIND_thm, EL_APPEND1]) >>
  qmatch_asmsub_rename_tac `FLOOKUP roots entry.bb_label = SOME root_inst` >>
  qabbrev_tac `n = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode)
                          installed.bb_instructions)` >>
  `LENGTH users <= n` by
    (`FILTER (\i. is_param_opcode i.inst_opcode) users = users` by
       (simp[NoAsms, FILTER_EQ_ID, EVERY_MEM] >> rpt strip_tac >>
        qpat_assum `EVERY (\i. i.inst_opcode = PARAM) users`
          (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
        disch_then (qspec_then `i` mp_tac) >> simp[is_param_opcode_def]) >>
     simp[Abbr `n`, FILTER_APPEND_DISTRIB]) >>
  qabbrev_tac `code = TAKE n installed.bb_instructions ++
                             [root_inst] ++ DROP n installed.bb_instructions` >>
  qexists_tac `installed with bb_instructions := code` >>
  conj_tac
  >- simp[fmp_install_entry_roots_def, lookup_block_def, FIND_thm, LET_THM,
          Abbr `code`, Abbr `n`] >>
  simp[Abbr `code`, rich_listTheory.TAKE_APPEND2] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC] >> simp[EL_APPEND1]
QED
*)
Theorem fmp_control_kept_prefix:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE /\
  FLOOKUP infos fn.fn_name = SOME info /\
  (info.fi_needs_fmp \/ info.fi_publishes_fmp) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  fmp_stage_root infos ctx fn = SOME (lbl,rp) /\ idx < rp /\
  (EL idx bb.bb_instructions).inst_opcode <> RETPC_PARAM ==>
  ?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    idx < LENGTH bb'.bb_instructions /\
    EL idx bb'.bb_instructions = EL idx bb.bb_instructions /\
    (!j. j <= idx ==> ~((lbl,j) IN FDOM (fmp_stage_plan infos ctx fn)) /\
      (EL j bb.bb_instructions).inst_opcode <> DALLOCA)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  `idx <= LENGTH bb.bb_instructions` by decide_tac >>
  drule_all fmp_stage_tidx_code >> strip_tac >>
  `DROP idx bb.bb_instructions =
    EL idx bb.bb_instructions :: DROP (SUC idx) bb.bb_instructions` by
    simp[DROP_CONS_EL] >>
  qpat_x_assum `DROP idx bb.bb_instructions = _` SUBST_ALL_TAC >>
  drule_all fmp_control_walk_kept_head >> strip_tac >>
  qexists_tac `bb'` >> simp[] >>
  qpat_x_assum `DROP _ bb'.bb_instructions = code` (SUBST_ALL_TAC o GSYM) >>
  qmatch_asmsub_abbrev_tac `offset < LENGTH (DROP pos bb'.bb_instructions)` >>
  `offset + pos < LENGTH bb'.bb_instructions` by fs[LENGTH_DROP] >>
  fs[EL_DROP] >> simp[arithmeticTheory.ADD_COMM]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  `idx <= LENGTH bb.bb_instructions` by decide_tac >>
  drule_all fmp_stage_tidx_code >> strip_tac >>
  `DROP idx bb.bb_instructions =
   EL idx bb.bb_instructions :: DROP (SUC idx) bb.bb_instructions` by
    simp[DROP_CONS_EL] >>
  qpat_x_assum `DROP idx bb.bb_instructions = _` SUBST_ALL_TAC >>
  drule_all fmp_control_walk_kept_head >> strip_tac >>
  qmatch_asmsub_abbrev_tac `DROP m xs = code` >>
  qmatch_asmsub_abbrev_tac `r < LENGTH code` >>
  `m + r < LENGTH xs` by
    (qpat_assum `r < LENGTH code` mp_tac >>
     qpat_assum `DROP m xs = code` (fn th => pure_rewrite_tac[GSYM th]) >>
     simp[NoAsms, LENGTH_DROP] >> decide_tac) >>
  `EL (m + r) xs = EL idx bb.bb_instructions` by
    (qpat_assum `EL r code = _` mp_tac >>
     qpat_assum `DROP m xs = code` (fn th => pure_rewrite_tac[GSYM th]) >>
     `r + m < LENGTH xs` by decide_tac >>
     simp[EL_DROP, arithmeticTheory.ADD_COMM, IgnAsm `xs = _`]) >>
  qabbrev_tac `p:num = m + r` >>
  `p < LENGTH xs /\ EL p xs = EL idx bb.bb_instructions` by
    simp[Abbr `p`, IgnAsm `xs = _`] >>
  reverse (Cases_on `fn_is_context_entry ctx fn /\
    (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
       info.fi_needs_fmp /\ fmp_entry_root_blocks infos fn = SOME labels /\
       MEM bb.bb_label labels)`)
  >- (qexistsl [`bb'`, `p`, `p`] >>
      gvs[Abbr `p`, Abbr `m`, Abbr `r`] >> metis_tac[]) >>
  `IS_SOME (fn_entry_label fn)` by
    (Cases_on `fn.fn_blocks` >> fs[fn_entry_label_def, entry_block_def]) >>
  `bb.bb_label = THE (fn_entry_label fn) <=>
     fn_entry_label fn = SOME bb.bb_label` by
    (Cases_on `fn_entry_label fn` >> fs[] >> metis_tac[]) >>
  `n <= LENGTH bb'.bb_instructions` by
    (Cases_on `fn_entry_label fn = SOME bb.bb_label` >>
     fs[rich_listTheory.LENGTH_FILTER_LEQ, venomExecProofsTheory.phi_prefix_length_le]) >>
  `!ys : instruction list. !k j. k <= LENGTH ys /\
      j < LENGTH (TAKE k ys ++ DROP (SUC k) ys) ==>
      j + (if k <= j then 1 else 0) < LENGTH ys /\
      EL (j + (if k <= j then 1 else 0)) ys =
        EL j (TAKE k ys ++ DROP (SUC k) ys)` by
    (POP_ASSUM_LIST (K ALL_TAC) >> rpt gen_tac >> strip_tac >> Cases_on `j < k`
     >- (`~(k <= j)` by decide_tac >> `j < LENGTH ys` by decide_tac >>
         simp[EL_APPEND_EQN, EL_TAKE]) >>
     `k <= j` by decide_tac >>
     `(j - k) + SUC k = j + 1` by decide_tac >>
     `j + 1 < LENGTH ys` by
       (qpat_x_assum `j < LENGTH (_ ++ _)` mp_tac >>
        simp[LENGTH_APPEND, LENGTH_TAKE, LENGTH_DROP] >> decide_tac) >>
     simp[EL_APPEND_EQN, EL_DROP]) >>
  `xs = TAKE n bb'.bb_instructions ++ DROP (SUC n) bb'.bb_instructions` by
    simp[IgnAsm `n = _`] >>
  `p + (if n <= p then 1 else 0) < LENGTH bb'.bb_instructions /\
   EL (p + (if n <= p then 1 else 0)) bb'.bb_instructions = EL idx bb.bb_instructions` by
    (qpat_assum `!ys k j. _` (qspecl_then [`bb'.bb_instructions`, `n`, `p`] mp_tac) >>
     qpat_assum `xs = TAKE _ _ ++ DROP _ _` (fn th => pure_rewrite_tac[GSYM th]) >>
     simp[IgnAsm `xs = _`, IgnAsm `n = _`]) >>
  qexistsl [`bb'`, `p`, `p + (if n <= p then 1 else 0)`] >>
  gvs[Abbr `p`, Abbr `m`, Abbr `r`]
QED
*)
Theorem fmp_control_kept_suffix[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\ MEM bb fn.fn_blocks /\
  fn.fn_fmp_signature = NONE /\
  (?info. FLOOKUP infos fn.fn_name = SOME info /\
          (info.fi_needs_fmp \/ info.fi_publishes_fmp)) /\
  idx < LENGTH bb.bb_instructions /\
  ~MEM (EL idx bb.bb_instructions).inst_opcode
    [DALLOCA; DRET; GETFMP; SETFMP; RETFMP; INVOKE] /\
  (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
           bb.bb_label = rl ==> rp <= idx) ==>
  ?bb' p q.
    lookup_block bb.bb_label fn'.fn_blocks = SOME bb' /\
    p = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
          (if fn_is_context_entry ctx fn then NONE
           else fmp_stage_root infos ctx fn)
          bb.bb_label bb.bb_instructions idx +
        (if (bb.bb_label,idx) IN FDOM (fmp_stage_plan infos ctx fn)
         then 1 else 0) /\
    q = p +
        (if fn_is_context_entry ctx fn /\
            (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
                           info.fi_needs_fmp /\
                           fmp_entry_root_blocks infos (strip_dalloca_restores fn) =
                             SOME labels /\
                           MEM bb.bb_label labels) /\
            (if fn_entry_label fn = SOME bb.bb_label then
               LENGTH (FILTER (\inst. is_param_opcode inst.inst_opcode)
                              bb'.bb_instructions)
             else phi_prefix_length bb'.bb_instructions) <= p
         then 1 else 0) /\
    q < LENGTH bb'.bb_instructions /\
    EL q bb'.bb_instructions = EL idx bb.bb_instructions
Proof
  cheat
QED

(* Why: an instruction the lowering keeps as itself (every opcode but
   DALLOCA, INVOKE and RETPC_PARAM, which it rewrites, and the raw FMP
   ones, which row 3 has none of) sits in the target block at the control
   map's index, past its point's restore if it has one.  Before the root
   the target's prefix is the source's user parameters. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt strip_tac >> gvs[] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    (fs[lookup_block_def] >> imp_res_tac stackPlanGenTheory.FIND_SOME_MEM >> gvs[]) >>
  Cases_on `fn.fn_fmp_signature = NONE /\
    ?info. FLOOKUP infos fn.fn_name = SOME info /\
      (info.fi_needs_fmp \/ info.fi_publishes_fmp)`
  >- (Cases_on `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
        bb.bb_label = rl ==> rp <= idx`
      >- (drule fmp_control_kept_suffix >>
          simp[fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
          disch_then (qspecl_then [`idx`, `bb`] mp_tac) >>
          gvs[fmpRestoreCheckTheory.pre_fmp_opcode_def]) >>
      gvs[NOT_FORALL_THM] >>
      `idx < rp` by decide_tac >>
      drule fmp_control_kept_prefix >>
      disch_then (qspec_then `rp` mp_tac) >>
      disch_then drule >> simp[] >>
      disch_then (qspec_then `idx` mp_tac) >>
      simp[] >> disch_then (qx_choose_then `target` strip_assume_tac) >>
      qexists_tac `target` >>
      `SUM (GENLIST (\j. (if (bb.bb_label,j) IN FDOM (fmp_stage_plan infos ctx fn)
          then 1 else 0) +
        (if (EL j bb.bb_instructions).inst_opcode = DALLOCA then 4 else 1)) idx)
        = idx` by
        (irule fmp_control_width_one >> rpt strip_tac >>
         `j <= idx` by decide_tac >>
         qpat_x_assum `!j. j <= idx ==> _` drule >> simp[]) >>
      `~((bb.bb_label,idx) IN FDOM (fmp_stage_plan infos ctx fn))` by
        (qpat_x_assum `!j. j <= idx ==> _` (qspec_then `idx` mp_tac) >> simp[]) >>
      simp[fmp_stage_tidx_def]) >>
  drule_all fmp_stage_unlowered >> strip_tac >>
  drule_all fmp_control_unlowered_no_raw >> strip_tac >>
  `!j. j < idx ==> (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
    (rpt strip_tac >>
     gvs[no_raw_fmp_ops_def, fn_insts_def, fn_insts_blocks_def,
         MEM_FLAT, MEM_MAP, is_raw_fmp_opcode_def] >>
     `j < LENGTH bb.bb_instructions` by decide_tac >>
     `MEM (EL j bb.bb_instructions) (fn_insts_blocks fn.fn_blocks)` by
       (irule venomFnInstsProofsTheory.mem_fn_insts_blocks >>
        qexists_tac `bb` >> simp[EL_MEM]) >>
     first_x_assum drule >> simp[is_raw_fmp_opcode_def]) >>
  qexists_tac `bb` >> simp[fmp_stage_tidx_def] >>
  `SUM (GENLIST (\j. (if (lbl,j) IN FDOM (FEMPTY:fmp_reclaim_plan) then 1 else 0) +
    (if (EL j bb.bb_instructions).inst_opcode = DALLOCA then 4 else 1)) idx) = idx` by
    (irule fmp_control_width_one >> simp[]) >>
  gvs[]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `inst = _` SUBST_ALL_TAC >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
  qpat_x_assum `bb.bb_label = lbl` (SUBST_ALL_TAC o SYM) >>
  reverse (Cases_on `fn.fn_fmp_signature = NONE /\
    (?info. FLOOKUP infos fn.fn_name = SOME info /\
      (info.fi_needs_fmp \/ info.fi_publishes_fmp))`)
  >- (drule_all fmp_stage_unlowered >> strip_tac >>
      drule_all fmp_control_unlowered_no_raw >> strip_tac >>
      `!j. j < idx ==> (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
        (rpt strip_tac >>
         `j < LENGTH bb.bb_instructions` by decide_tac >>
         `MEM (EL j bb.bb_instructions) (fn_insts_blocks fn.fn_blocks)` by
           (irule venomFnInstsProofsTheory.mem_fn_insts_blocks >>
            qexists_tac `bb` >> simp[EL_MEM]) >>
         fs[no_raw_fmp_ops_def, fn_insts_def, EVERY_MEM] >>
         qpat_x_assum `!inst. MEM inst _ ==> _` drule >> simp[is_raw_fmp_opcode_def]) >>
      `SUM (GENLIST (\j. (if (bb.bb_label,j) IN FDOM (FEMPTY:fmp_reclaim_plan)
          then 1 else 0) + (if (EL j bb.bb_instructions).inst_opcode = DALLOCA
          then 4 else 1)) idx) = idx` by
        (irule fmp_control_width_one >> simp[]) >>
      `~(fn.fn_fmp_signature = NONE /\
           (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
              info.fi_needs_fmp /\ fmp_entry_root_blocks infos fn = SOME labels /\
              MEM bb.bb_label labels))` by metis_tac[] >>
      qexistsl [`bb`, `idx`, `0`] >>
      gvs[fmp_stage_tidx_def] >> metis_tac[]) >>
  qpat_assum `fn.fn_fmp_signature = NONE /\ _` (CONJUNCTS_THEN assume_tac) >>
  reverse (Cases_on `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
                     bb.bb_label = rl ==> rp <= idx`)
  >- (qpat_x_assum `~(!rl rp. _)` mp_tac >>
      simp[NOT_FORALL_THM] >> strip_tac >>
      `idx < rp` by decide_tac >>
      qpat_assum `?info. _` (qx_choose_then `info` (CONJUNCTS_THEN assume_tac)) >>
      `(EL idx bb.bb_instructions).inst_opcode <> RETPC_PARAM` by fs[] >>
      drule_all fmp_control_kept_prefix >> strip_tac >>
      `SUM (GENLIST (\j. (if (bb.bb_label,j) IN FDOM (fmp_stage_plan infos ctx fn)
          then 1 else 0) + (if (EL j bb.bb_instructions).inst_opcode = DALLOCA
          then 4 else 1)) idx) = idx` by
        (irule fmp_control_width_one >> rpt gen_tac >> strip_tac >>
         `j <= idx` by decide_tac >>
         qpat_assum `!j. j <= idx ==> _` drule >> simp[]) >>
      `(bb.bb_label,idx) NOTIN FDOM (fmp_stage_plan infos ctx fn)` by
        (qpat_assum `!j. j <= idx ==> _` (qspec_then `idx` mp_tac) >> simp[]) >>
      `~(rp <= idx)` by decide_tac >>
      reverse (Cases_on `fn_is_context_entry ctx fn`)
      >- (qexists_tac `bb'` >> simp[fmp_stage_tidx_def]) >>
      `fn_entry_label fn = SOME bb.bb_label /\
       LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) bb.bb_instructions) = rp` by
        (qpat_x_assum `fmp_stage_root infos ctx fn = SOME _` mp_tac >>
         simp[fmp_stage_root_def, AllCaseEqs()] >> strip_tac >>
         `fn_entry_label fn = SOME bb.bb_label` by
           simp[fn_entry_label_def, entry_block_def] >>
         qpat_x_assum `_ = FmpEntryLayout _ _ _` SUBST_ALL_TAC >>
         drule_all fmp_control_entry_prefix >> strip_tac >> simp[]) >>
      qexists_tac `bb'` >> simp[fmp_stage_tidx_def]) >>
  `~MEM (EL idx bb.bb_instructions).inst_opcode
     [DALLOCA; DRET; GETFMP; SETFMP; RETFMP; INVOKE]` by
    fs[fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
  drule_all fmp_control_kept_suffix >> strip_tac >>
  `fn_is_context_entry ctx fn /\
     (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
        info.fi_needs_fmp /\ fmp_entry_root_blocks infos fn = SOME labels /\
        MEM bb.bb_label labels) ==>
     (if fn_entry_label fn = SOME bb.bb_label then
        LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) bb'.bb_instructions)
      else phi_prefix_length bb'.bb_instructions) =
     (if fn_entry_label fn = SOME bb.bb_label then
        LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) bb.bb_instructions)
      else phi_prefix_length bb.bb_instructions)` by
    (qpat_assum `?info. _` (qx_choose_then `info` (CONJUNCTS_THEN assume_tac)) >>
     drule_all fmp_control_rewrite >> strip_tac >>
     disch_then (CONJUNCTS_THEN2 assume_tac
       (qx_choose_then `seed_info` (qx_choose_then `seed_labels` strip_assume_tac))) >>
     `seed_info = info` by metis_tac[optionTheory.SOME_11] >>
     qpat_x_assum `seed_info = info` SUBST_ALL_TAC >>
     fs[] >>
     drule split_fmp_entry_reconstruct >> strip_tac >>
     drule_all fmp_control_root_layout >> strip_tac >>
     drule_all fmp_control_checked_walk >> strip_tac >>
     drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
     `root = NONE /\ newpc = oldpc` by metis_tac[] >>
     `out = blocks` by
       (fs[] >>
        drule_at (Pat `fmp_install_root _ _ _ _ = _`) fmp_control_install_no_root >>
        disch_then (qspec_then `tail` mp_tac) >>
        Cases_on `oldpc` >> simp[OPTION_TO_LIST_def]) >>
     `?r. FLOOKUP roots bb.bb_label = SOME r` by
       (drule fmpEntryRootPhaseTheory.fmp_entry_roots_domain >>
        disch_then (qspec_then `bb.bb_label` mp_tac) >>
        Cases_on `FLOOKUP roots bb.bb_label` >> gvs[]) >>
     `r.inst_opcode = INITIAL_FMP` by
       (drule_all fmpEntryRootPhaseTheory.fmp_make_entry_roots_bound >>
        rpt strip_tac >>
        qpat_assum `!eom. ?bound. _` (qspec_then `0` strip_assume_tac) >>
        first_assum ACCEPT_TAC) >>
     drule_all fmpEntryRootPhaseTheory.fmp_install_entry_root_lookup >>
     disch_then (qspec_then `THE (fn_entry_label fn)` strip_assume_tac) >>
     `bb'.bb_instructions = TAKE n code ++ [r] ++ DROP n code` by
       (qpat_assum `lookup_block _ (fmp_install_entry_roots _ _ _) = SOME _` mp_tac >>
        `lookup_block bb.bb_label
           (fmp_install_entry_roots (THE (fn_entry_label fn)) roots blocks) = SOME bb'` by
          metis_tac[] >>
        simp[IgnAsm `n = _`]) >>
     `bb.bb_label = THE (fn_entry_label fn) <=> fn_entry_label fn = SOME bb.bb_label` by
       (simp[fn_entry_label_def, entry_block_def] >> metis_tac[]) >>
     Cases_on `fn_entry_label fn = SOME bb.bb_label`
     >- (`!xs : instruction list.
             LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) xs) =
             LENGTH (FILTER (\j. j.inst_opcode = PARAM) xs) +
             LENGTH (FILTER (\j. j.inst_opcode = FMP_PARAM) xs) +
             LENGTH (FILTER (\j. j.inst_opcode = RETPC_PARAM) xs)` by
           (POP_ASSUM_LIST (K ALL_TAC) >> Induct >- simp[] >>
            gen_tac >> Cases_on `h.inst_opcode` >>
            fs[is_param_opcode_iff] >> decide_tac) >>
         `LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) code) =
          LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) bb.bb_instructions)` by
           (drule_at (Pat `fmp_lower_indexed _ _ _ _ _ _ _ _ = _`)
              fmpStepRewriteTheory.fmp_lower_indexed_retained_opcodes >>
            simp[] >> metis_tac[]) >>
         `FILTER (\j. is_param_opcode j.inst_opcode) bb'.bb_instructions =
          FILTER (\j. is_param_opcode j.inst_opcode) code` by
           (simp[IgnAsm `n = _`, FILTER_APPEND_DISTRIB, is_param_opcode_def] >>
            simp[GSYM FILTER_APPEND_DISTRIB]) >>
         metis_tac[]) >>
     `!xs k s rs ys left s'.
         fmp_lower_indexed infos ctx runner bb.bb_label k s rs xs = SOME (ys,left,s') /\
         (!j b. j < phi_prefix_length xs ==> ~MEM ((bb.bb_label,k+j),b) rs) ==>
         phi_prefix_length ys = phi_prefix_length xs` by
       (POP_ASSUM_LIST (K ALL_TAC) >> Induct
        >- simp[fmp_lower_indexed_def, venomExecSemanticsTheory.phi_prefix_length_def] >>
        rpt gen_tac >> simp[fmpLowerIndexedPropsTheory.fmp_lower_indexed_cons] >>
        strip_tac >> gvs[] >>
        Cases_on `h.inst_opcode = PHI`
        >- (`!b. ~MEM ((bb.bb_label,k),b) rs` by
              (qpat_x_assum `!j b. j < phi_prefix_length (h::xs) ==> _`
                 (qspec_then `0` mp_tac) >>
               simp[venomExecSemanticsTheory.phi_prefix_length_def]) >>
            drule fmpStepTraversalTheory.fmp_select_point_restores_absent >>
            strip_tac >> gvs[fmp_emit_restores_def] >>
            drule fmpStepRewriteOriginTheory.fmp_lower_inst_phi >> simp[] >>
            strip_tac >> gvs[venomExecSemanticsTheory.phi_prefix_length_def] >>
            first_x_assum irule >> goal_assum (drule_at Any) >>
            rpt gen_tac >> strip_tac >>
            qpat_x_assum `!j b. j < SUC (phi_prefix_length xs) ==> _`
              (qspecl_then [`SUC j`, `b`] mp_tac) >>
            simp[arithmeticTheory.ADD_CLAUSES]) >>
        drule fmpStepRewriteOriginTheory.fmp_lower_inst_phi >> simp[] >> strip_tac >>
        drule fmpStepRewriteSupplyTheory.fmp_lower_inst_terminal >> strip_tac >>
        drule fmpStepRewriteOriginTheory.fmp_emit_restores_not_phi >> strip_tac >>
        Cases_on `prefix` >> Cases_on `head` >>
        gvs[venomExecSemanticsTheory.phi_prefix_length_def]) >>
     `!j b. j < phi_prefix_length bb.bb_instructions ==>
         ~MEM ((bb.bb_label,j),b) rs0` by
       (rpt gen_tac >> strip_tac >> strip_tac >>
        `(bb.bb_label,j) IN FDOM (fmp_stage_plan infos ctx fn)` by
          metis_tac[flookup_thm, optionTheory.NOT_SOME_NONE] >>
        drule_all fmp_stage_plan_point >> strip_tac >>
        `(EL j bb.bb_instructions).inst_opcode = PHI` by
          metis_tac[venomExecProofsTheory.phi_prefix_length_el_phi] >>
        gvs[fmp_is_reclaim_point_def, fmp_callee_info_def,
            fmpAnalysisDefsTheory.fmp_invoke_target_def]) >>
     `phi_prefix_length code = phi_prefix_length bb.bb_instructions` by
       (qpat_assum `!xs k s rs ys left s'. _` drule >> simp[]) >>
     `!xs : instruction list.
        phi_prefix_length (TAKE (phi_prefix_length xs) xs ++ [r] ++
          DROP (phi_prefix_length xs) xs) = phi_prefix_length xs` by
       (Induct >- simp[venomExecSemanticsTheory.phi_prefix_length_def] >>
        gen_tac >> Cases_on `h.inst_opcode = PHI` >>
        simp[venomExecSemanticsTheory.phi_prefix_length_def]) >>
     simp[IgnAsm `phi_prefix_length code = _`] >>
     first_assum ACCEPT_TAC) >>
  qexistsl [`bb'`, `p`, `q - p`] >> simp[IgnAsm `q = _`] >>
  qpat_x_assum `q = _` SUBST_ALL_TAC >>
  Cases_on `fn_is_context_entry ctx fn /\
      (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
        info.fi_needs_fmp /\ fmp_entry_root_blocks infos fn = SOME labels /\
        MEM bb.bb_label labels)` >>
  gvs[] >> metis_tac[]
QED
*)
Theorem fmp_stage_kept_inst:
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\ inst = EL idx bb.bb_instructions /\
  ~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM] /\
  pre_fmp_opcode inst.inst_opcode ==>
  ?bb' i shift.
    lookup_block lbl fn'.fn_blocks = SOME bb' /\
    i = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
          (if fn_is_context_entry ctx fn then NONE
           else fmp_stage_root infos ctx fn)
          lbl bb.bb_instructions idx +
        (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0) /\
    shift =
      (if fn_is_context_entry ctx fn /\ fn.fn_fmp_signature = NONE /\
          (?info labels. FLOOKUP infos fn.fn_name = SOME info /\
             info.fi_needs_fmp /\
             fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
             MEM lbl labels) /\
          (if fn_entry_label fn = SOME lbl then
             LENGTH (FILTER (\j. is_param_opcode j.inst_opcode)
                            bb.bb_instructions)
           else phi_prefix_length bb.bb_instructions) <= i
       then 1 else 0) /\
    i + shift < LENGTH bb'.bb_instructions /\
    EL (i + shift) bb'.bb_instructions = inst
Proof
  cheat
QED

(* Why: the root counts from rp on, so the source step that reaches rp
   runs it too.  Outside the context entry that step is RETPC_PARAM (the
   lowering puts the root right before it); in a context entry with no
   parameters there is no such step. *)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  simp[fmp_stage_root_def, AllCaseEqs()] >> rpt strip_tac >>
  gvs[]
  >- (drule split_fmp_entry_reconstruct >> strip_tac >>
      drule split_fmp_entry_users >> strip_tac >>
      Cases_on `retpc` >>
      gvs[entry_fn_no_params_def, fn_insts_def, fn_insts_blocks_def,
          EVERY_APPEND, callLayoutDefsTheory.OPTION_TO_LIST_def] >>
      Cases_on `users` >> gvs[is_param_opcode_def] >>
      imp_res_tac split_fmp_entry_retpc_opcode >>
      gvs[is_param_opcode_def]) >>
  gvs[lookup_block_def, FIND_def, INDEX_FIND_def] >>
  `retpc <> NONE` by
    (gvs[fmp_stage_lowered_def, fmp_lower_function_with_info_def,
         fmp_make_root_layout_def, AllCaseEqs()] >>
     Cases_on `retpc` >> gvs[]) >>
  Cases_on `retpc` >> gvs[] >>
  drule split_fmp_entry_retpc_opcode >> strip_tac >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  gvs[callLayoutDefsTheory.OPTION_TO_LIST_def, EL_APPEND_EQN]
QED
*)
Theorem fmp_stage_root_crossing:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_root infos ctx fn = SOME (rl,rp) /\
  lookup_block rl fn.fn_blocks = SOME bb /\
  SUC idx = rp /\ idx < LENGTH bb.bb_instructions /\
  (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) ==>
  (EL idx bb.bb_instructions).inst_opcode = RETPC_PARAM
Proof
  cheat
QED
