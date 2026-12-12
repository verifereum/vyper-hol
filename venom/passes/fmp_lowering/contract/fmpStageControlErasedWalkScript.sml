(* The raw control index cuts the actual pre-installation lowering walk
   on the corresponding SETFMP-filtered block. *)
Theory fmpStageControlErasedWalk
Ancestors
  fmpStageControlLayout fmpStageControlWalk fmpRestoreErasePlan
  fmpRestoreEraseShape venomExecProofs venomFnScheduleRunner
  venomInst list

Theorem fmp_control_erased_walk_cut:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE /\
  FLOOKUP infos fn.fn_name = SOME info /\
  (info.fi_needs_fmp \/ info.fi_publishes_fmp) /\
  MEM bb fn.fn_blocks /\ idx <= LENGTH bb.bb_instructions ==>
  ?efn ectx plan users oldpc suffix root newpc s0 layout_s s1 s2 blocks out roots
    body rs0 sp0 leftover sp' restores sp.
    efn = strip_dalloca_restores fn /\ ectx = strip_ctx_dalloca_restores ctx /\
    analyze_fmp_reclaims infos ectx efn = SOME plan /\
    fmp_reclaim_input efn plan /\
    split_fmp_entry efn = SOME (FmpEntryLayout users oldpc suffix) /\
    fmp_make_root_layout ectx efn info runner s0 =
      SOME (FmpRootLayout (LENGTH users) root newpc layout_s) /\
    (if fn_is_context_entry ectx efn /\ info.fi_needs_fmp then
       ?labels. fmp_entry_root_blocks infos efn = SOME labels /\
         fmp_make_entry_roots (cfg_analyze efn) efn.fn_bb_eom
           runner layout_s labels = SOME (roots,s1)
     else roots = FEMPTY /\ s1 = layout_s) /\
    fmp_lower_blocks infos ectx runner s1 (fmp_plan_to_alist efn plan) efn.fn_blocks =
      SOME (FmpBlocksResult blocks [] s2) /\
    fmp_install_root ectx efn (FmpRootLayout (LENGTH users) root newpc s2) blocks =
      SOME (out,s2) /\
    fn'.fn_blocks = fmp_install_entry_roots (THE (fn_entry_label efn)) roots out /\
    (newpc = NONE <=> oldpc = NONE) /\
    lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
    lookup_block bb.bb_label blocks = SOME (bb with bb_instructions := body) /\
    ALL_DISTINCT (MAP FST rs0) /\
    (!j b. MEM ((bb.bb_label,j),b) rs0 <=> FLOOKUP plan (bb.bb_label,j) = SOME b) /\
    fmp_lower_indexed infos ectx runner bb.bb_label 0 sp0 rs0 (FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions) =
      SOME (body,leftover,sp') /\
    fmp_erased_index bb.bb_instructions idx <= fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE bb.bb_label bb.bb_instructions idx /\
    ALL_DISTINCT (MAP FST restores) /\
    (!j b. MEM ((bb.bb_label,j),b) restores <=>
           fmp_erased_index bb.bb_instructions idx <= j /\ FLOOKUP plan (bb.bb_label,j) = SOME b) /\
    fmp_lower_indexed infos ectx runner bb.bb_label
      (fmp_erased_index bb.bb_instructions idx) sp restores (DROP (fmp_erased_index bb.bb_instructions idx)
        (FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions)) =
      SOME (DROP (fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE
                    bb.bb_label bb.bb_instructions idx) body,leftover,sp') /\
    MEM runner sp.irs_used_vars /\ list_subset (fn_ir_vars fn) sp.irs_used_vars
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule fmp_control_rewrite >> disch_then (qspec_then `info` mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  qpat_x_assum `info.fi_needs_fmp \/ info.fi_publishes_fmp` kall_tac >>
  qexistsl [`efn`, `ectx`, `plan`, `users`, `oldpc`, `suffix`, `root`, `newpc`,
            `s0`, `layout_s`, `s1`, `s2`, `blocks`, `out`, `roots`] >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule venomExecProofsTheory.MEM_lookup_block >> simp[] >>
     drule fmp_control_analyzed_labels >> simp[GSYM fn_labels_def]) >>
  qabbrev_tac `kept = FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions` >>
  qabbrev_tac `ebb = bb with bb_instructions := kept` >>
  qabbrev_tac `eidx = fmp_erased_index bb.bb_instructions idx` >>
  qabbrev_tac `cut = fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE
                     bb.bb_label bb.bb_instructions idx` >>
  `lookup_block bb.bb_label efn.fn_blocks = SOME ebb` by
    simp[fmp_strip_lookup_block, Abbr `ebb`, Abbr `kept`] >>
  `MEM ebb efn.fn_blocks` by (drule lookup_block_MEM >> simp[]) >>
  drule_all fmp_control_checked_walk >>
  strip_tac >> fs[Abbr `ebb`] >>
  qmatch_asmsub_rename_tac `fmp_lower_indexed _ _ _ _ 0 walk_sp walk_rs _ =
                            SOME (walk_body,walk_left,walk_end)` >>
  `eidx <= LENGTH kept` by simp[Abbr `kept`, Abbr `eidx`, fmp_erased_index_le] >>
  `cut = SUM (GENLIST (\j. (if (bb.bb_label,j) IN FDOM plan then 1 else 0) +
                    (if (EL j kept).inst_opcode = DALLOCA then 4 else 1)) eidx)` by
    (`analyze_fmp_reclaims infos (strip_ctx_dalloca_restores ctx)
        (strip_dalloca_restores fn) = SOME plan` by metis_tac[] >>
     drule_all fmp_stage_tidx_erased_width >>
     simp[Abbr `cut`, Abbr `eidx`, Abbr `kept`]) >>
  `eidx <= cut` by
    (qpat_assum `cut = SUM _` SUBST1_TAC >>
     qmatch_goalsub_abbrev_tac `GENLIST width eidx` >>
     `LENGTH (GENLIST width eidx) <= SUM (GENLIST width eidx)` suffices_by simp[] >>
     `EVERY (\n. 0 < n) (GENLIST width eidx)` by
       (simp[EVERY_MEM, MEM_GENLIST, Abbr `width`] >>
        rpt strip_tac >> gvs[] >>
        qmatch_goalsub_rename_tac `EL point kept` >>
        Cases_on `(bb.bb_label,point) IN FDOM plan` >>
        Cases_on `(EL point kept).inst_opcode = DALLOCA` >> simp[]) >>
     pop_assum mp_tac >>
     qspec_tac (`GENLIST width eidx`, `widths`) >>
     Induct >> simp[] >> rpt strip_tac >> fs[] >> decide_tac) >>
  drule fmp_control_walk_suffix >> simp[] >>
  disch_then (qspecl_then [`plan`, `eidx`] mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`suffix_rs`, `suffix_sp`] strip_assume_tac) >>
  `MEM runner suffix_sp.irs_used_vars /\
   list_subset (fn_ir_vars fn) suffix_sp.irs_used_vars` by
    (simp[list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  qexistsl [`walk_body`, `walk_rs`, `walk_sp`, `walk_left`, `walk_end`,
            `suffix_rs`, `suffix_sp`] >>
  gvs[Abbr `eidx`, Abbr `cut`, Abbr `kept`]
QED
