Theory rangeIterationProofs
Ancestors
  rangeAnalysisDefs cfgAnalysisProps dfAnalyzeDefs dfAnalyzeWidenDefs
  finite_map list While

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
