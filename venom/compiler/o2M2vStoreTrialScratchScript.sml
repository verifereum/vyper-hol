(* Scratch: Mem2Var store-line trial statements (repaired form). Statements only. *)
Theory o2M2vStoreTrialScratch
Ancestors
  relation sccpDefs cfgDefs dfAnalyzeDefs venomWf o2M2vStoreLineScratch
  invokeCopyFwdCommonDefs readonlyMemoryArgsDefs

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

(* Pre-walk context form of the Mem2Var store line: the guard's new class.
   An INVOKE operand in M (allocation output ao, row index k; the pre-walk
   form uses k = 0) at a position the callee may write that is not the
   return-buffer position.  C is the unit's context at the position where
   the form is read; fn is one of C.ctx_functions.

   "Mutable" is the landed readonly-memory-args analysis, exactly as the
   dispatcher feeds it to both forwarding passes
   (venomPassDispatcher:413-434): not icf_is_readonly_op
   (readonly_mem_analyze C) i pos.  "Return-buffer position" is pos = 1 under
   icf_invoke_has_ret_buf (icf_fn_meta_of C) C.ctx_functions i.  Together
   this is ircf_invoke_op_may_write (internalReturnCopyFwdDefs:41) with its
   return-buffer arm removed.  pos counts all operands (0 = callee label),
   as icf_is_readonly_op does. *)
Definition m2v_mutable_arg_guard_def:
  m2v_mutable_arg_guard C k fn ao <=>
    ?i pos v.
      MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
      0 < pos /\ pos < LENGTH i.inst_operands /\
      EL pos i.inst_operands = Var v /\ m2v_addr_member k fn ao v /\
      ~icf_is_readonly_op (readonly_mem_analyze C) i pos /\
      ~(pos = 1 /\
        icf_invoke_has_ret_buf (icf_fn_meta_of C) C.ctx_functions i)
End

(* branch_forces fn u v w: the landed SCCP evaluation, started from an
   executable empty lattice (every variable CL_Top), run through the
   instructions of u, then across the edge u -> v (sccp_edge_transfer: v's
   PHIs from u's values, targets reset), then through v, leaves exactly the
   target w; v ends in a JNZ.  With u = v the run starts at v and its PHIs
   stay CL_Top.  u <> v needs u to end in JMP [Label v].  Every step is
   sccp_transfer_inst / sccp_edge_transfer (sccpDefs:178, :261): no second
   evaluator. *)
Definition branch_forces_def:
  branch_forces fn u v w <=>
    let run = FOLDL (\lat i. sccp_transfer_inst fn i lat) in
    let start = sccp_bottom with sl_executable := T in
    ?vb. lookup_block v fn.fn_blocks = SOME vb /\
         vb.bb_instructions <> [] /\
         (LAST vb.bb_instructions).inst_opcode = JNZ /\
         if u = v then FDOM (run start vb.bb_instructions).sl_targets = {w}
         else
           ?ub. lookup_block u fn.fn_blocks = SOME ub /\
                ub.bb_instructions <> [] /\
                (LAST ub.bb_instructions).inst_opcode = JMP /\
                (LAST ub.bb_instructions).inst_operands = [Label v] /\
                FDOM (run (sccp_edge_transfer fn u v
                             (run start ub.bb_instructions))
                          vb.bb_instructions).sl_targets = {w}
End

(* The repair's disjunct, stated once for the caller line and the callee
   fact.  For allocation output ao at row k and an entry path: some block
   w_bb holds an ADD with an operand in W.  Rows 0 to 5: both operands are
   variables, and w_bb lies on the path or is forced from a block v before
   the path's last one, with u = v or u the block before v on the path.
   Rows 6 to 8: w_bb is reachable, and the other operand is unconstrained
   (SCCP at 5 -> 6 may turn it into a literal). *)
Definition m2v_add_witness_def:
  m2v_add_witness k fn ao path <=>
    ?w_bb i x y m.
      MEM w_bb fn.fn_blocks /\ MEM i w_bb.bb_instructions /\
      i.inst_opcode = ADD /\ i.inst_operands = [x; y] /\
      (x = Var m \/ y = Var m) /\ m2v_write_member k fn ao m /\
      if k <= 5 then
        (?a b. x = Var a /\ y = Var b) /\
        (MEM w_bb.bb_label path \/
         ?n. n < LENGTH path - 1 /\
             (branch_forces fn (EL n path) (EL n path) w_bb.bb_label \/
              0 < n /\
              branch_forces fn (EL (n - 1) path) (EL n path) w_bb.bb_label))
      else fn_reachable fn w_bb.bb_label
End
