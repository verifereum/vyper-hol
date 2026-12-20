(* Scratch: Mem2Var store-line trial statements (repaired form). Statements only. *)
Theory o2M2vStoreTrialScratch
Ancestors
  relation sccpDefs cfgDefs dfAnalyzeDefs venomWf o2M2vStoreLineScratch

(* SCCP 5->6 carry, first obligation: a block SCCP marks executable has a
   contributing initialization edge.  Over landed SCCP definitions only
   (main 09e0b636f7): sccp_df_analyze, sccp_edge_transfer, sccp_bottom,
   const_meet, const_lookup (sccpDefs); df_at, df_boundary (dfAnalyzeDefs);
   cfg_preds_of, cfg_analyze (cfgDefs).  No new definition.

   E p l (the RTC relation in (a), the premise of (b)): p is a CFG predecessor of l whose exit value is executable and has
   l among its executable targets, so sccp_edge_transfer fn p l is not
   sccp_bottom and enters the join that sccp_joined takes at l.

   (a) Initialization: an executable block is reached from the entry through
       E edges.  The worklist reaches the least fixpoint from sccp_bottom, so
       no executable cycle justifies itself; the fixpoint equation (meet
       closure, sccp_boundary_fixpoint / sccp_inter_fwd) does not exclude
       one and does not give (a).  For a loop header, the last E edge of a
       shortest such chain is its initialization edge.
   (b) Contribution: for every E edge into the block, the block's entry
       value lies below the edge's transferred value in the constant
       lattice (const_meet J e = J, pointwise through const_lookup). *)

Theorem sccp_executable_has_contributing_edge:
  !fn lbl.
    wf_function fn /\
    MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
    (df_at sccp_bottom (sccp_df_analyze fn) lbl 0).sl_executable ==>
    (?e. fn_entry_label fn = SOME e /\
         (\p l. MEM p (cfg_preds_of (cfg_analyze fn) l) /\
                (df_boundary sccp_bottom (sccp_df_analyze fn) p).sl_executable /\
                FLOOKUP (df_boundary sccp_bottom (sccp_df_analyze fn) p).sl_targets
                  l <> NONE)^* e lbl) /\
    (!p x.
       MEM p (cfg_preds_of (cfg_analyze fn) lbl) /\
       (df_boundary sccp_bottom (sccp_df_analyze fn) p).sl_executable /\
       FLOOKUP (df_boundary sccp_bottom (sccp_df_analyze fn) p).sl_targets lbl
         <> NONE ==>
       const_meet
         (const_lookup (df_at sccp_bottom (sccp_df_analyze fn) lbl 0).sl_vals x)
         (const_lookup
            (sccp_edge_transfer fn p lbl
               (df_boundary sccp_bottom (sccp_df_analyze fn) p)).sl_vals x) =
       const_lookup (df_at sccp_bottom (sccp_df_analyze fn) lbl 0).sl_vals x)
Proof
  cheat
QED
