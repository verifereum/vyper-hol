Theory fmpStageFmpStepsRestoreBounds
Ancestors
  venomPassDispatcher fmpRestoreCheck
  fmpStageFmpStepsRestoreControl fmpStepLayout fmpLowerIndexedProps
  fmpLowerDefs fmpStageRel finite_map list rich_list venomInst arithmetic

Theorem fmp_restore_indexed_nonempty:
  fmp_lower_indexed infos ctx runner lbl idx sp restores (inst::insts) =
    SOME (code,leftover,sp') ==> code <> []
Proof
  simp[fmp_lower_indexed_cons, AllCaseEqs()] >> rpt strip_tac >>
  drule fmpStageControlWalkTheory.fmp_control_inst_length >>
  rw[] >> CCONTR_TAC >> gvs[]
QED

Theorem fmp_restore_postroot_bound:
  fmp_stage_lowered infos ctx runner fn fn' /\ MEM bb fn.fn_blocks /\
  fn.fn_fmp_signature = NONE /\
  (?info. FLOOKUP infos fn.fn_name = SOME info /\
          (info.fi_needs_fmp \/ info.fi_publishes_fmp)) /\
  idx < LENGTH bb.bb_instructions /\
  EXISTS (\i. i.inst_opcode <> SETFMP)
    (DROP idx bb.bb_instructions) /\
  (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
           bb.bb_label = rl ==> rp <= idx) ==>
  ?bb'. lookup_block bb.bb_label fn'.fn_blocks = SOME bb' /\
    fmp_stage_tidx (fmp_stage_plan infos ctx fn)
      (if fn_is_context_entry ctx fn /\ fmp_stage_root infos ctx fn <> NONE then
        case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
          NONE => NONE
        | SOME labels =>
            if ~MEM bb.bb_label labels then NONE
            else if fn_entry_label fn = SOME bb.bb_label then fmp_stage_root infos ctx fn
            else SOME (bb.bb_label,phi_prefix_length bb.bb_instructions)
      else fmp_stage_root infos ctx fn)
      bb.bb_label bb.bb_instructions idx <
      LENGTH bb'.bb_instructions
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `idx <= LENGTH bb.bb_instructions` by decide_tac >>
  drule fmpStageControlTheory.fmp_stage_tidx_code >>
  disch_then (qspecl_then [`idx`, `bb`] mp_tac) >>
  (impl_tac >- (simp[] >> first_assum ACCEPT_TAC)) >>
  disch_then strip_assume_tac >>
  `DROP eidx (FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions) =
    FILTER (\i. i.inst_opcode <> SETFMP) (DROP idx bb.bb_instructions)` by
    (`FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions =
      FILTER (\i. i.inst_opcode <> SETFMP) (TAKE idx bb.bb_instructions) ++
      FILTER (\i. i.inst_opcode <> SETFMP) (DROP idx bb.bb_instructions)` by
        simp[GSYM FILTER_APPEND, TAKE_DROP] >>
     qpat_assum `eidx = _` SUBST1_TAC >>
     qpat_assum `FILTER _ bb.bb_instructions = _` (fn th => once_rewrite_tac[th]) >>
     simp[fmpRestoreEraseTheory.fmp_erased_index_def, DROP_LENGTH_APPEND]) >>
  `code <> []` by
    (Cases_on `FILTER (\i. i.inst_opcode <> SETFMP) (DROP idx bb.bb_instructions)`
     >- (gvs[FILTER_EQ_NIL, EXISTS_MEM, EVERY_MEM] >> metis_tac[]) >>
     fs[] >> drule fmp_restore_indexed_nonempty >> simp[]) >>
  qexists_tac `bb'` >> simp[] >>
  qabbrev_tac `m = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (if fn_is_context_entry ctx fn then NONE else fmp_stage_root infos ctx fn)
    bb.bb_label bb.bb_instructions idx` >>
  `m < LENGTH xs` by metis_tac[DROP_EQ_NIL, NOT_LESS] >>
  reverse (ASM_CASES_TAC ``fn_is_context_entry ctx fn``)
  >- gvs[] >>
  qpat_x_assum `?info. FLOOKUP _ _ = SOME info /\ _`
    (qx_choose_then `info` (CONJUNCTS_THEN assume_tac)) >>
  drule_all fmpStageControlLayoutTheory.fmp_control_rewrite >> strip_tac >>
  `fn_is_context_entry ectx' efn'` by
    simp[fmpRestoreEraseEntryTheory.fmp_strip_context_entry] >>
  qpat_x_assum `info.fi_needs_fmp \/ info.fi_publishes_fmp` kall_tac >>
  reverse (Cases_on `info.fi_needs_fmp`) >- gvs[fmp_stage_root_def, Abbr `m`] >>
  `?labels. fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
     fmp_make_entry_roots (cfg_analyze (strip_dalloca_restores fn)) (strip_dalloca_restores fn).fn_bb_eom runner layout_s labels =
       SOME (roots,s1)` by
    (qpat_x_assum `if _ then (?labels. _) else _` mp_tac >> simp[]) >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `MEM bb fn.fn_blocks` kall_tac >>
  reverse (Cases_on `MEM bb.bb_label labels`) >- gvs[] >>
  `?j. MEM j bb'.bb_instructions /\ j.inst_opcode = INITIAL_FMP` by
    (`bb'.bb_label = bb.bb_label` by
       metis_tac[venomExecProofsTheory.lookup_block_label] >>
     drule venomExecProofsTheory.lookup_block_MEM >>
     qpat_assum `fn'.fn_blocks = _` (fn th => pure_rewrite_tac[th]) >>
     simp[fmp_install_entry_roots_def, MEM_MAP] >>
     strip_tac >> rename1 `MEM target_base (out : basic_block list)` >>
     `target_base.bb_label = bb.bb_label` by
       (qpat_assum `bb' = case FLOOKUP roots _ of _ => _ | _ => _`
          (mp_tac o AP_TERM ``\b:basic_block. b.bb_label``) >>
        Cases_on `FLOOKUP roots target_base.bb_label` >> simp[]) >>
     `IS_SOME (FLOOKUP roots target_base.bb_label)` by
       (drule fmpEntryRootPhaseTheory.fmp_entry_roots_domain >> simp[]) >>
     Cases_on `FLOOKUP roots target_base.bb_label` >- fs[] >>
     qmatch_asmsub_rename_tac `FLOOKUP roots target_base.bb_label = SOME root_inst` >>
     drule_all fmpEntryRootPhaseTheory.fmp_make_entry_roots_bound >>
     disch_then (qspec_then `0` strip_assume_tac) >>
     qexists_tac `root_inst` >> gvs[]) >>
  `n < LENGTH bb'.bb_instructions` by
    (qpat_x_assum `n = _` SUBST1_TAC >>
     Cases_on `bb.bb_label = THE (fn_entry_label fn)` >> simp[]
     >- (irule LENGTH_FILTER_LESS >> simp[EXISTS_MEM, is_param_opcode_def] >>
         qexists_tac `j` >> simp[is_param_opcode_def]) >>
     qpat_x_assum `MEM j bb'.bb_instructions`
       (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     rename1 `j = EL k bb'.bb_instructions` >> CCONTR_TAC >>
     `k < phi_prefix_length bb'.bb_instructions` by decide_tac >>
     drule venomExecProofsTheory.phi_prefix_length_el_phi >>
     qpat_assum `j = EL k bb'.bb_instructions` (SUBST1_TAC o SYM) >> simp[]) >>
  `m + 1 < LENGTH bb'.bb_instructions` by
    (`xs = TAKE n bb'.bb_instructions ++ DROP (SUC n) bb'.bb_instructions` by
       (qpat_assum `xs = if _ then _ else _` mp_tac >> simp[]) >>
     `n <= LENGTH bb'.bb_instructions` by decide_tac >>
     qpat_x_assum `n = _` kall_tac >>
     qpat_x_assum `m < LENGTH xs` mp_tac >>
     simp[LENGTH_TAKE, LENGTH_DROP] >> decide_tac) >>
  irule LESS_EQ_LESS_TRANS >> qexists_tac `m + 1` >> simp[] >>
  `!position. fmp_stage_tidx (fmp_stage_plan infos ctx fn) position
       bb.bb_label bb.bb_instructions idx <= m + 1` suffices_by simp[] >>
  Cases >- simp[Abbr `m`, fmp_stage_tidx_def] >>
  Cases_on `x` >> simp[Abbr `m`, fmp_stage_tidx_def] >> rw[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  drule_all fmpStageControlLayoutTheory.fmp_control_rewrite >> strip_tac >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  drule_all fmpStageControlLayoutTheory.fmp_control_root_layout >> strip_tac >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  drule fmp_lower_blocks_preserves_labels >> simp[] >> strip_tac >>
  `root <> NONE` by gvs[] >>
  `lbl = entry.bb_label /\ rp = LENGTH users + LENGTH (OPTION_TO_LIST oldpc)` by gvs[] >>
  `bb = entry` by gvs[lookup_block_def, FIND_thm] >>
  `!j. j < rp ==> FLOOKUP plan (lbl,j) = NONE` by
    metis_tac[fmpStageControlLayoutTheory.fmp_control_prefix_plan_absent] >>
  drule split_fmp_entry_parameter_prefix >> strip_tac >>
  qpat_x_assum `blocks = _` SUBST_ALL_TAC >>
  `entry'.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
    (Cases_on `oldpc` >> gvs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
  drule_all fmp_install_root_exact_prefix >> strip_tac >>
  qpat_x_assum `!s'' root rest fn ctx. _` (qspecl_then [`s2`, `root`, `rest'`, `fn`, `ctx`] assume_tac) >>
  fs[] >>
  `!j. j < idx ==> ~((entry.bb_label,j) IN FDOM plan) /\
       (EL j entry.bb_instructions).inst_opcode <> DALLOCA` by
    (rpt strip_tac >- (gvs[FLOOKUP_DEF] >> metis_tac[LESS_TRANS]) >>
     `j < LENGTH (users ++ OPTION_TO_LIST oldpc)` by simp[] >>
     `MEM (EL j (users ++ OPTION_TO_LIST oldpc)).inst_opcode
          [PARAM; RETPC_PARAM; FMP_PARAM]` by
       (drule split_fmp_entry_parameter_prefix >>
        pure_rewrite_tac[EVERY_EL] >>
        disch_then (qspec_then `j` mp_tac) >>
        fs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
     Cases_on `j < LENGTH users` >>
     gvs[callLayoutDefsTheory.OPTION_TO_LIST_def, EL_APPEND_EQN]) >>
  `fmp_stage_tidx plan (SOME (entry.bb_label,rp)) entry.bb_label entry.bb_instructions idx = idx` by
    (`SUM (GENLIST (\j. (if (entry.bb_label,j) IN FDOM plan then 1 else 0) +
        (if (EL j entry.bb_instructions).inst_opcode = DALLOCA then 4 else 1))
        idx) = idx` by
       (irule fmpStageControlTheory.fmp_control_width_one >> metis_tac[]) >>
     gvs[fmp_stage_tidx_def]) >>
  Cases_on `oldpc` >> Cases_on `newpc` >>
  gvs[callLayoutDefsTheory.OPTION_TO_LIST_def, lookup_block_def, FIND_thm] >>
  Cases_on `fn_is_context_entry ctx fn` >> simp[]
QED
*)
Theorem fmp_restore_preroot_bound:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE /\
  FLOOKUP infos fn.fn_name = SOME info /\
  (info.fi_needs_fmp \/ info.fi_publishes_fmp) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  fmp_stage_root infos ctx fn = SOME (lbl,rp) /\ idx < rp ==>
  ?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    fmp_stage_tidx (fmp_stage_plan infos ctx fn)
      (fmp_stage_root infos ctx fn) lbl bb.bb_instructions idx <
      LENGTH bb'.bb_instructions
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all fmpStageControlLayoutTheory.fmp_control_rewrite >> strip_tac >>
  `wf_function (strip_dalloca_restores fn)` by
    gvs[fmpReclaimDefsTheory.analyze_fmp_reclaims_def, AllCaseEqs()] >>
  `erase_dalloca_restores infos fn = strip_dalloca_restores fn` by
    fs[fmp_stage_lowered_def] >>
  qpat_x_assum `efn = _` SUBST_ALL_TAC >>
  qpat_x_assum `ectx = _` SUBST_ALL_TAC >>
  drule_all fmpStageControlTheory.fmp_control_raw_root_layout >> strip_tac >>
  drule split_fmp_entry_parameter_prefix >> strip_tac >>
  qabbrev_tac `prefix = users ++ option_CASE oldpc [] (\i. [i])` >>
  `LENGTH prefix = rp /\ bb.bb_instructions = prefix ++ raw_tail` by
    (Cases_on `oldpc` >> fs[Abbr `prefix`, callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
  `!j. j < idx ==> (lbl,j) NOTIN FDOM (fmp_stage_plan infos ctx fn) /\
      (EL j bb.bb_instructions).inst_opcode <> SETFMP /\
      (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
    (rpt gen_tac >> strip_tac >>
     `j < LENGTH prefix` by decide_tac >>
     `MEM (EL j bb.bb_instructions).inst_opcode [PARAM; RETPC_PARAM; FMP_PARAM]` by
       (qpat_assum `EVERY _ prefix` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
        simp[EL_APPEND1]) >>
     conj_tac
     >- (strip_tac >>
         mp_tac (Q.INST [`lbl` |-> `lbl`, `idx` |-> `j`, `infos` |-> `infos`,
                         `ctx` |-> `ctx`, `fn` |-> `fn`, `bb` |-> `bb`]
                    fmpStageControlTheory.fmp_stage_plan_point) >>
         simp[] >> strip_tac >>
         drule fmpStepReclaimTheory.fmp_reclaim_point_not_prefix >> gvs[MEM]) >>
     fs[MEM]) >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) (SOME (lbl,rp)) lbl
       bb.bb_instructions idx = idx` by
    (irule fmpStageControlTheory.fmp_control_tidx_unexpanded >> simp[]) >>
  `?target. lookup_block lbl fn'.fn_blocks = SOME target /\
      rp <= LENGTH target.bb_instructions` suffices_by
    (strip_tac >> qexists_tac `target` >> gvs[] >> decide_tac) >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  drule fmp_lower_blocks_preserves_labels >> simp[] >> strip_tac >>
  qpat_x_assum `blocks = _` SUBST_ALL_TAC >>
  `entry.bb_label = lbl` by
    gvs[fmpRestoreEraseTheory.strip_dalloca_restores_def] >>
  `entry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by
    (Cases_on `oldpc` >> fs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
  drule_all fmp_install_root_exact_prefix >>
  disch_then (qspecl_then [`s2`, `root`, `rest'`,
    `strip_dalloca_restores fn`, `strip_ctx_dalloca_restores ctx`] assume_tac) >>
  qmatch_asmsub_abbrev_tac `fmp_install_root _ _ _ _ = SOME (installed::rest',s2)` >>
  `out = installed::rest'` by
    (qpat_x_assum `fmp_install_root _ _ _ _ = SOME (out,s2)` mp_tac >> simp[]) >>
  `installed.bb_label = lbl /\ rp <= LENGTH installed.bb_instructions` by
    (`LENGTH (OPTION_TO_LIST newpc) = LENGTH (OPTION_TO_LIST oldpc)` by
       (Cases_on `oldpc` >> Cases_on `newpc` >> fs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
     simp[Abbr `installed`, fmpRestoreEraseTheory.strip_dalloca_restores_def] >>
     Cases_on `fn_is_context_entry ctx fn` >>
     simp[fmpRestoreEraseEntryTheory.fmp_strip_context_entry]) >>
  qpat_assum `fn'.fn_blocks = _` SUBST1_TAC >>
  qpat_assum `out = _` SUBST1_TAC >>
  qpat_x_assum `installed.bb_label = lbl` (SUBST_ALL_TAC o SYM) >>
  Cases_on `FLOOKUP roots installed.bb_label` >>
  simp[fmp_install_entry_roots_def, lookup_block_def, FIND_thm] >>
  qmatch_goalsub_abbrev_tac `LENGTH (TAKE cut installed.bb_instructions)` >>
  Cases_on `cut <= LENGTH installed.bb_instructions` >>
  simp[LENGTH_TAKE_EQ, LENGTH_DROP] >> decide_tac
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    (fs[lookup_block_def] >>
     drule venomInstTheory.FIND_MEM >> drule venomInstTheory.FIND_P >> simp[]) >>
  Cases_on `?info. FLOOKUP infos fn.fn_name = SOME info /\
                  (info.fi_needs_fmp \/ info.fi_publishes_fmp)`
  >- (Cases_on `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
                       bb.bb_label = rl ==> rp <= idx`
      >- (drule_all fmp_restore_postroot_bound >> simp[]) >>
      gvs[NOT_FORALL_THM] >>
      metis_tac[fmp_restore_preroot_bound, NOT_LESS_EQUAL]) >>
  `no_raw_fmp_ops fn` by
    (irule fmpStageControlTheory.fmp_control_unlowered_no_raw >>
     metis_tac[]) >>
  drule fmpStageControlTheory.fmp_stage_unlowered >>
  (impl_tac >- metis_tac[]) >> strip_tac >>
  qexists_tac `bb` >> simp[fmp_stage_tidx_def] >>
  irule LESS_EQ_LESS_TRANS >> qexists_tac `idx` >> simp[] >>
  `SUM (GENLIST (\j. (if (lbl,j) IN FDOM (FEMPTY:fmp_reclaim_plan)
      then 1 else 0) +
    (if (EL j bb.bb_instructions).inst_opcode = DALLOCA then 4 else 1)) idx) =
   idx` suffices_by simp[] >>
  irule fmpStageControlTheory.fmp_control_width_one >> rpt strip_tac >>
  simp[] >>
  `MEM (EL j bb.bb_instructions) (fn_insts fn)` by
    (simp[fn_insts_def] >> irule fmp_fn_insts_blocks_intro >>
     qexists_tac `bb` >> simp[] >> irule EL_MEM >> decide_tac) >>
  fs[no_raw_fmp_ops_def] >>
  first_x_assum drule >>
  Cases_on `(EL j bb.bb_instructions).inst_opcode = DALLOCA` >>
  simp[is_raw_fmp_opcode_def]
QED
*)
Theorem fmp_restore_active_bound:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\ pre_fmp_syntax_ok fn /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ idx < LENGTH bb.bb_instructions /\
  EXISTS (\i. i.inst_opcode <> SETFMP)
    (DROP idx bb.bb_instructions) ==>
  ?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    fmp_stage_tidx (fmp_stage_plan infos ctx fn)
      (if fn_is_context_entry ctx fn /\
          (?roots. fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME roots /\ ~MEM lbl roots)
       then NONE else fmp_stage_root infos ctx fn)
      lbl bb.bb_instructions idx < LENGTH bb'.bb_instructions
Proof
  rpt strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  Cases_on `?info. FLOOKUP infos fn.fn_name = SOME info /\
                  (info.fi_needs_fmp \/ info.fi_publishes_fmp)`
  >- (Cases_on `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
                         bb.bb_label = rl ==> rp <= idx`
      >- (drule_all fmp_restore_postroot_bound >> strip_tac >>
          qexists_tac `bb'` >> conj_tac >- metis_tac[] >>
          qpat_x_assum `bb.bb_label = lbl` (SUBST_ALL_TAC o SYM) >>
          irule LESS_EQ_LESS_TRANS >>
          qpat_assum `fmp_stage_tidx _ _ _ _ _ < _` (irule_at Any) >>
          reverse (Cases_on `fn_is_context_entry ctx fn`) >- simp[] >>
          Cases_on `fmp_stage_root infos ctx fn` >- simp[] >>
          qmatch_asmsub_rename_tac `fmp_stage_root infos ctx fn = SOME cut` >>
          PairCases_on `cut` >>
          `fn_entry_label fn = SOME cut0 /\
           ?info. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp` by
            (qpat_x_assum `fmp_stage_root infos ctx fn = SOME _` mp_tac >>
             simp[fmp_stage_root_def, AllCaseEqs(), fn_entry_label_def, entry_block_def] >>
             strip_tac >> Cases_on `FLOOKUP infos fn.fn_name` >> gvs[]) >>
          `?labels. fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels` by
            (drule fmpStageControlLayoutTheory.fmp_control_rewrite >>
             disch_then (qspec_then `info` mp_tac) >> simp[] >>
             metis_tac[]) >>
          Cases_on `MEM bb.bb_label labels` >> simp[] >>
          Cases_on `bb.bb_label = cut0` >> simp[fmp_stage_tidx_def] >>
          IF_CASES_TAC >> simp[]) >>
      qpat_x_assum `~(!rl rp. _)` (strip_assume_tac o SIMP_RULE (srw_ss()) [NOT_FORALL_THM]) >>
      qpat_x_assum `?info. FLOOKUP _ _ = SOME info /\ _`
        (qx_choose_then `info` (CONJUNCTS_THEN assume_tac)) >>
      `fmp_stage_root infos ctx fn = SOME (lbl,rp)` by metis_tac[] >>
      `idx < rp` by decide_tac >>
      drule_all fmp_restore_preroot_bound >> strip_tac >>
      qexists_tac `bb'` >> simp[] >>
      IF_CASES_TAC >> gvs[fmp_stage_tidx_def]) >>
  drule fmpStageControlTheory.fmp_control_unlowered_no_raw >>
  (impl_tac >- metis_tac[]) >> strip_tac >>
  drule fmpStageControlTheory.fmp_stage_unlowered >>
  (impl_tac >- metis_tac[]) >> strip_tac >>
  `strip_dalloca_restores fn = fn` by
    simp[fmpRestoreErasePropsTheory.strip_dalloca_restores_no_raw] >>
  `!j. j < idx ==> (lbl,j) NOTIN FDOM (FEMPTY : fmp_reclaim_plan) /\
      (EL j bb.bb_instructions).inst_opcode <> SETFMP /\
      (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
    (rpt gen_tac >> strip_tac >>
     `MEM (EL j bb.bb_instructions) (fn_insts fn)` by
       (simp[fn_insts_def] >> irule fmp_fn_insts_blocks_intro >>
        qexists_tac `bb` >> simp[] >> irule EL_MEM >> decide_tac) >>
     `~is_raw_fmp_opcode (EL j bb.bb_instructions).inst_opcode` by
       fs[no_raw_fmp_ops_def, EVERY_MEM] >>
     Cases_on `(EL j bb.bb_instructions).inst_opcode = SETFMP` >>
     Cases_on `(EL j bb.bb_instructions).inst_opcode = DALLOCA` >>
     fs[is_raw_fmp_opcode_def]) >>
  `fmp_stage_tidx FEMPTY NONE lbl bb.bb_instructions idx = idx` by
    (irule fmpStageControlTheory.fmp_control_tidx_unexpanded >> simp[]) >>
  qexists_tac `bb` >> fs[]
QED
