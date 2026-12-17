(*
 * Generic Dataflow Analysis — option form
 *
 * The worklist loop of df_analyze_with as an OWHILE: SOME of the populated
 * result exactly when the worklist empties, NONE when it never does.
 * The caller supplies the equality used to compare boundary values.
 *
 * TOP-LEVEL:
 *   df_analyze_with_opt — df_analyze_with, NONE when the loop does not end
 *
 * Helper:
 *   wl_iterate_opt      — wl_iterate as an OWHILE
 *)

Theory dfAnalyzeOptDefs
Ancestors
  dfAnalyzeDefs

Definition wl_iterate_opt_def:
  wl_iterate_opt changed process deps wl0 st0 =
    OWHILE (λp. FST p <> []) (wl_step changed process deps) (wl0, st0)
End

(* Same setup as df_analyze_with (dfAnalyzeDefsScript.sml:247-273). *)
Definition df_analyze_with_opt_def:
  df_analyze_with_opt iteration dir bottom join transfer edge_transfer
                      ctx entry_val same_boundary fn =
    let cfg = cfg_analyze fn in
    let bbs = fn.fn_blocks in
    let lbls = MAP (λbb. bb.bb_label) bbs in
    let st0 = init_df_state bottom lbls in
    let process =
      df_process_block_with iteration dir bottom join transfer edge_transfer
                            ctx entry_val cfg bbs in
    let changed =
      (λlbl old new.
        ¬same_boundary (df_boundary bottom old lbl) (df_boundary bottom new lbl)) in
    let deps =
      (case dir of
         Forward => cfg_succs_of cfg
       | Backward => cfg_preds_of cfg) in
    let wl0 =
      if iteration.di_entry_only then
        (case fn_entry_label fn of NONE => [] | SOME lbl => [lbl])
      else
        (case dir of
           Forward => cfg.cfg_dfs_pre
         | Backward => cfg.cfg_dfs_post) in
    OPTION_MAP
      (λp. df_populate_inst_with iteration dir bottom join transfer
             edge_transfer ctx entry_val cfg bbs lbls (SND p))
      (wl_iterate_opt changed process deps wl0 st0)
End
