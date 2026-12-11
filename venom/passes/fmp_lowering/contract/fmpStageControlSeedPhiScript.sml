Theory fmpStageControlSeedPhi
Ancestors
  fmpRestoreEraseCertified fmpRestoreErasePlan fmpStageReclaimFresh
  fmpLowerReclaimPlan fmpReclaimDefs fmpRestoreErase fmpLowerDefs
  fmpEntryRootPhase fmpAnalysisDefs dfAnalyzeProps cfgAnalysisProps
  cfgHelpers cfgDefs venomWf venomInst venomExecSemantics venomExecProofs
  list arithmetic relation

(* A change to the cut requires an erased restore strictly inside the kept
   PHI prefix. Its erased coordinate counts only the retained instructions. *)
Theorem fmp_phi_strip_obstruction[local]:
  !xs. phi_prefix_length (FILTER (\i. i.inst_opcode <> SETFMP) xs) <>
       phi_prefix_length xs ==>
    ?k. k < LENGTH xs /\ (EL k xs).inst_opcode = SETFMP /\
        fmp_erased_index xs k <
          phi_prefix_length (FILTER (\i. i.inst_opcode <> SETFMP) xs)
Proof
  Induct >- simp[] >>
  gen_tac >> rename1 `h::xs` >>
  Cases_on `h.inst_opcode = SETFMP`
  >- (simp[phi_prefix_length_def] >> strip_tac >>
      qexists_tac `0` >> simp[fmp_erased_index_def]) >>
  Cases_on `h.inst_opcode = PHI` >> simp[phi_prefix_length_def] >>
  strip_tac >> first_x_assum drule >> strip_tac >>
  qexists_tac `SUC k` >> gvs[fmp_erased_index_def]
QED

Theorem fmp_seed_reachable[local]:
  fmp_entry_root_blocks infos fn = SOME labels /\ MEM lbl labels ==>
  ?ebb. entry_block fn = SOME ebb /\
    RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) ebb.bb_label lbl
Proof
  Cases_on `fn.fn_blocks` >- simp[fmp_entry_root_blocks_def] >>
  simp[fmp_entry_root_blocks_def, entry_block_def, LET_THM] >>
  strip_tac >>
  qpat_x_assum `(if _ then _ else _) = labels` mp_tac >>
  IF_CASES_TAC
  >- (strip_tac >> gvs[RTC_REFL]) >>
  strip_tac >> gvs[MEM_FILTER] >>
  qpat_x_assum `MEM lbl (cfg_analyze fn).cfg_dfs_pre` mp_tac >>
  simp[cfg_analyze_dfs_pre, cfg_analyze_succs, entry_block_def] >>
  disch_then (irule o MATCH_MP dfs_pre_walk_sound_thm)
QED

(* An edge entering the before-use region cannot leave a reachable block
   containing a DALLOCA: such a block puts every successor in after_use. *)
Theorem fmp_before_use_no_dalloca[local]:
  MEM bb fn.fn_blocks /\ MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
  MEM dst (cfg_succs_of (cfg_analyze fn) bb.bb_label) /\
  ~MEM dst (fmp_entry_after_use infos fn) ==>
  !j. j < LENGTH bb.bb_instructions ==>
      (EL j bb.bb_instructions).inst_opcode <> DALLOCA
Proof
  rpt strip_tac >>
  `MEM bb (fmp_entry_touch_blocks infos fn)` by
    (simp[fmp_entry_touch_blocks_def, MEM_FILTER, EXISTS_MEM] >>
     qexists_tac `EL j bb.bb_instructions` >>
     simp[EL_MEM, fmp_opcode_needs_fmp_def]) >>
  metis_tac[fmp_entry_touch_locks]
QED

Theorem fmp_before_use_edge_empty[local]:
  wf_function fn /\ fmp_reclaim_states infos fn = SOME states /\
  fmp_base_analyze (fn_insts fn) = SOME env /\
  MEM src (cfg_analyze fn).cfg_dfs_pre /\
  MEM dst (cfg_analyze fn).cfg_dfs_pre /\
  MEM dst (cfg_succs_of (cfg_analyze fn) src) /\
  ~MEM dst (fmp_entry_after_use infos fn) /\
  df_at NONE states src 0 = SOME start /\ start.frs_stack = [] ==>
  ?s. df_at NONE states dst 0 = SOME s /\ s.frs_stack = []
Proof
  strip_tac >>
  `?pb. MEM pb fn.fn_blocks /\ pb.bb_label = src` by
    metis_tac[dfAnalyzePropsTheory.cfg_dfs_pre_subset_fn_labels, fn_labels_def, MEM_MAP] >>
  `?sb. MEM sb fn.fn_blocks /\ sb.bb_label = dst` by
    metis_tac[dfAnalyzePropsTheory.cfg_dfs_pre_subset_fn_labels, fn_labels_def, MEM_MAP] >>
  gvs[] >>
  `!j. j < LENGTH pb.bb_instructions ==>
       (EL j pb.bb_instructions).inst_opcode <> DALLOCA` by
    metis_tac[fmp_before_use_no_dalloca] >>
  `?t. df_at NONE states pb.bb_label (LENGTH pb.bb_instructions) = SOME t /\
       t.frs_stack = []` by
    (irule fmp_reclaim_stack_at_dalloca_free_prefix >> simp[] >>
     metis_tac[]) >>
  drule_all reclaim_fresh_edge >> simp[]
QED

Theorem fmp_before_use_reachable_empty[local]:
  wf_function fn /\ fmp_reclaim_states infos fn = SOME states /\
  fmp_base_analyze (fn_insts fn) = SOME env /\ entry_block fn = SOME ebb /\
  RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) ebb.bb_label lbl /\
  ~MEM lbl (fmp_entry_after_use infos fn) ==>
  ?s. df_at NONE states lbl 0 = SOME s /\ s.frs_stack = []
Proof
  strip_tac >>
  qabbrev_tac `P = \l. MEM l (cfg_analyze fn).cfg_dfs_pre /\
    (~MEM l (fmp_entry_after_use infos fn) ==>
     ?s. df_at NONE states l 0 = SOME s /\ s.frs_stack = [])` >>
  `P lbl` suffices_by simp[Abbr `P`] >>
  irule RTC_lifts_invariants >>
  first_assum (irule_at Any) >>
  simp[Abbr `P`] >>
  conj_tac
  >- (drule cfg_analyze_preorder_entry_first >>
      Cases_on `(cfg_analyze fn).cfg_dfs_pre` >> simp[] >>
      metis_tac[reclaim_fresh_entry]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `MEM dst (cfg_succs_of (cfg_analyze fn) src)` >>
  `MEM dst (cfg_analyze fn).cfg_dfs_pre` by
    (drule cfg_dfs_pre_succs_closed >> simp[EVERY_MEM] >>
     disch_then irule >> simp[]) >>
  simp[] >> strip_tac >>
  `~MEM src (fmp_entry_after_use infos fn)` by
    (strip_tac >>
     `RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) src dst` by simp[] >>
     metis_tac[fmp_entry_after_use_closed]) >>
  first_x_assum drule >> strip_tac >>
  drule_all fmp_before_use_edge_empty >> simp[]
QED

Theorem fmp_control_seed_phi_strip:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  erase_dalloca_restores infos fn = strip_dalloca_restores fn /\
  wf_function (strip_dalloca_restores fn) /\
  fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
  MEM lbl labels ==>
  phi_prefix_length (FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions) =
  phi_prefix_length bb.bb_instructions
Proof
  strip_tac >> CCONTR_TAC >>
  drule fmp_phi_strip_obstruction >> strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  qabbrev_tac `efn = strip_dalloca_restores fn` >>
  qabbrev_tac `p = fmp_erased_index bb.bb_instructions k` >>
  qabbrev_tac `kept = FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions` >>
  `?env states v. fmp_base_analyze (fn_insts efn) = SOME env /\
     fmp_reclaim_states infos efn = SOME states /\
     fmp_restore_point_ok infos efn (liveness_analyze efn) env states lbl p kept v` by
    (qpat_x_assum `MEM bb fn.fn_blocks` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     rename1 `bb = EL bidx fn.fn_blocks` >>
     `MEM (bidx,k) (certified_dalloca_restores infos fn)` by
       (irule fmp_erased_restore_certified >> metis_tac[]) >>
     drule fmp_certified_restore_point >>
     rw[Abbr `efn`, Abbr `kept`, Abbr `p`] >> gvs[] >> metis_tac[]) >>
  qabbrev_tac `eb = bb with bb_instructions := kept` >>
  `lookup_block lbl efn.fn_blocks = SOME eb` by
    simp[Abbr `efn`, Abbr `eb`, Abbr `kept`, fmp_strip_lookup_block] >>
  `MEM eb efn.fn_blocks /\ eb.bb_label = lbl` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  drule_all fmp_seed_reachable >> strip_tac >>
  `~MEM lbl (fmp_entry_after_use infos efn)` by
    metis_tac[fmp_entry_roots_before_use] >>
  drule_all fmp_before_use_reachable_empty >> strip_tac >>
  `p <= LENGTH eb.bb_instructions /\
   (!j. j < p ==> (EL j eb.bb_instructions).inst_opcode <> DALLOCA)` by
    (simp[Abbr `eb`] >> conj_tac
     >- (mp_tac (Q.SPEC `kept` phi_prefix_length_le) >> decide_tac) >>
     rpt strip_tac >> `j < phi_prefix_length kept` by decide_tac >>
     drule phi_prefix_length_el_phi >> simp[]) >>
  `?t. df_at NONE states eb.bb_label p = SOME t /\ t.frs_stack = []` by
    (irule fmp_reclaim_stack_at_dalloca_free_prefix >> simp[] >>
     metis_tac[]) >>
  gvs[fmp_restore_point_ok_def]
QED
