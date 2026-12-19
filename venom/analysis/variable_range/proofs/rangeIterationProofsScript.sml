Theory rangeIterationProofs
Ancestors
  rangeAnalysisDefs cfgAnalysisProps dfAnalyzeDefs dfAnalyzeWidenDefs
  finite_map list While
Libs
  pairLib

(* A visited block not on the worklist has the recorded results of a
   visit whose incoming edge states agree with the current boundary map. *)
Definition range_fixpoint_P_def:
  range_fixpoint_P fn wl st ⇔
    (∀lbl. (df_widen_visits st lbl = 0 ⇔
            df_widen_boundary NONE st lbl = NONE)) ∧
    (∀lbl. fn_entry_label fn = SOME lbl ⇒
           df_widen_visits st lbl ≠ 0 ∨ MEM lbl wl) ∧
    (∀p lbl. df_widen_visits st p ≠ 0 ∧
             MEM lbl (cfg_succs_of (cfg_analyze fn) p) ⇒
             df_widen_visits st lbl ≠ 0 ∨ MEM lbl wl) ∧
    (∀lbl. df_widen_visits st lbl ≠ 0 ∧ ¬MEM lbl wl ⇒
      ∃before.
        let after = range_visit (cfg_analyze fn) (dfg_build_function fn)
                                fn.fn_blocks lbl before in
          df_widen_entry NONE st lbl = df_widen_entry NONE after lbl ∧
          df_widen_boundary NONE st lbl = df_widen_boundary NONE after lbl ∧
          (∀i. df_widen_at NONE st lbl i = df_widen_at NONE after lbl i) ∧
          (∀p. MEM p (cfg_preds_of (cfg_analyze fn) lbl) ⇒
               df_widen_boundary NONE st p = df_widen_boundary NONE before p))
End

Triviality fold_forward_other:
  ∀instrs transfer lbl idx acc im p i.
    p ≠ lbl ⇒
    FLOOKUP (SND (df_fold_forward transfer lbl instrs idx acc im)) (p,i) =
    FLOOKUP im (p,i)
Proof
  Induct >> simp[df_fold_forward_def, FLOOKUP_UPDATE] >>
  rpt strip_tac >> first_x_assum drule >>
  disch_then (qspecl_then [`transfer`, `idx + 1`,
    `transfer h acc`, `im |+ ((lbl,idx),acc)`, `i`] mp_tac) >>
  simp[FLOOKUP_UPDATE]
QED

Triviality foldl_slots_other:
  ∀is (im : (string # num, 'a) fmap) lbl v p i.
    p ≠ lbl ⇒
    FLOOKUP (FOLDL (λm j. m |+ ((lbl,j),v)) im is) (p,i) =
    FLOOKUP im (p,i)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum (qspecl_then [`im |+ ((lbl,h),v)`, `lbl`, `v`, `p`, `i`] mp_tac) >>
  simp[FLOOKUP_UPDATE]
QED

Triviality fold_forward_range_some:
  ∀instrs ctx lbl idx rs im.
    IS_SOME (FST (df_fold_forward (range_transfer_opt ctx)
      lbl instrs idx (SOME rs) im))
Proof
  Induct >> simp[df_fold_forward_def, range_transfer_opt_def]
QED

Triviality range_visit_self:
  ∀cfg dfg bbs lbl st.
    df_widen_visits (range_visit cfg dfg bbs lbl st) lbl =
      df_widen_visits st lbl + 1 ∧
    df_widen_boundary NONE (range_visit cfg dfg bbs lbl st) lbl ≠ NONE
Proof
  rpt gen_tac >> simp[range_visit_def] >>
  pairarg_tac >> simp[df_widen_visits_def, df_widen_boundary_def, FLOOKUP_UPDATE] >>
  Cases_on `fv` >> fs[] >>
  metis_tac[fold_forward_range_some, pairTheory.FST, optionTheory.IS_SOME_DEF]
QED

Triviality range_visit_other:
  ∀cfg dfg bbs lbl st p.
    p ≠ lbl ⇒
    df_widen_visits (range_visit cfg dfg bbs lbl st) p = df_widen_visits st p ∧
    df_widen_entry NONE (range_visit cfg dfg bbs lbl st) p = df_widen_entry NONE st p ∧
    df_widen_boundary NONE (range_visit cfg dfg bbs lbl st) p = df_widen_boundary NONE st p ∧
    (∀i. df_widen_at NONE (range_visit cfg dfg bbs lbl st) p i = df_widen_at NONE st p i)
Proof
  rpt strip_tac >>
  simp[range_visit_def] >>
  pairarg_tac >>
  simp[df_widen_visits_def, df_widen_entry_def, df_widen_boundary_def,
       df_widen_at_def, FLOOKUP_UPDATE, foldl_slots_other] >>
  `FLOOKUP im (p,i) = FLOOKUP st.dws_inst (p,i)` by
    metis_tac[fold_forward_other, pairTheory.SND] >>
  simp[]
QED
