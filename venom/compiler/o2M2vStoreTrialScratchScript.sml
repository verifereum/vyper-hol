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

(* Q1: which way the const_meet order runs, and why the analysis value of
   v's JNZ condition cannot sit above the constant branch_forces computes.

   Order: a below b  <=>  const_meet a b = a   (sccpDefs:33-41).
   CL_Top is the top (meet identity), CL_Bottom the overdefined element and
   the least; sccp_bottom's values are all CL_Top (FEMPTY under
   const_lookup), so the branch_forces run starts at the top.

   The 5->6 sketch's inequality is  analysis below run  at every point of
   u and v (monotonicity from the top start, deliverable 1 (b) at the edge).
   At v's JNZ the run holds CL_Const c, so the analysis holds CL_Const c or
   CL_Bottom: the third order fact.  An element strictly above CL_Const c is
   CL_Top only, and it is excluded by the same inequality (fourth fact).
   No per-instruction argument about where the condition is defined is
   needed: only the transfer definitions' monotonicity.

   And the carry needs less than "not both targets": CL_Bottom does give
   both targets, and sccp_inst then keeps the JNZ (sccpDefs:327-336), so w
   stays a successor.  What would break the carry is a CL_Const selecting
   the other label, or a CL_Label; neither is below CL_Const c. *)

Theorem const_meet_top_identity:
  !x. const_meet CL_Top x = x /\ const_meet x CL_Top = x
Proof
  cheat
QED

Theorem const_meet_bottom_least:
  !x. const_meet CL_Bottom x = CL_Bottom
Proof
  cheat
QED

Theorem const_below_const:
  !a c. const_meet a (CL_Const c) = a <=> a = CL_Const c \/ a = CL_Bottom
Proof
  cheat
QED

Theorem const_top_not_below_const:
  !c. const_meet CL_Top (CL_Const c) <> CL_Top
Proof
  cheat
QED

Theorem sccp_bottom_vals_top:
  !x. const_lookup sccp_bottom.sl_vals x = CL_Top
Proof
  cheat
QED
