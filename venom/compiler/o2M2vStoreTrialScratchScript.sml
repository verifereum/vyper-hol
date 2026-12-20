(* Scratch: Mem2Var store-line trial statements (repaired form). Statements only. *)
Theory o2M2vStoreTrialScratch
Ancestors
  relation sccpDefs cfgDefs dfAnalyzeDefs venomWf o2M2vStoreLineScratch
  context algebraicOptDefs affineFoldingDefs o2UnitShapeDefs
  venomFnScheduleRunner irSupply simplifyCfgDefs assignElimDefs mem2varDefs
  dfgDefs unitShapeDefs o1PassContract simplifyCfgReachuses
  venomWeakSsaDefs assignElimPassProofs venomPipelineRunner venomPassSchedule
  o2PtrRow paramLayout memLocDefs ptrDiscipline readonlyMemoryArgsDefs
  invokeCopyFwdCommonDefs compileUnit vyperCompiler vyperTypeContract
  functionInlinerDefs functionInlinerContract o2FunctionInlinerContract
  functionInlinerSiteInv functionInlinerPtrCheck fcgDefs o2PtrRowBase
  callLayoutDefs venomExecSemantics unitShapeDefs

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

(* ===================================================================== *)
(* Deliverable 5: the trial statements, in the road session's order.     *)
(* Every theorem text is suspended (cheat): nothing here is proved.       *)
(* ===================================================================== *)

(* ----- 1. Monotonicity, the exact form the 5->6 sketch uses ----------- *)

(* a below b (const_meet order) on values; executability equal.  Targets
   are not compared: the sketch reads targets only at v's JNZ, through
   const_below_const and sccp_inst's JNZ case. *)
Theorem sccp_transfer_inst_vals_mono:
  !fn inst a b.
    a.sl_executable = b.sl_executable /\
    (!x. const_meet (const_lookup a.sl_vals x) (const_lookup b.sl_vals x) =
         const_lookup a.sl_vals x) ==>
    (sccp_transfer_inst fn inst a).sl_executable =
    (sccp_transfer_inst fn inst b).sl_executable /\
    !x. const_meet (const_lookup (sccp_transfer_inst fn inst a).sl_vals x)
                   (const_lookup (sccp_transfer_inst fn inst b).sl_vals x) =
        const_lookup (sccp_transfer_inst fn inst a).sl_vals x
Proof
  cheat
QED

(* Both sides have the edge's target among their targets (u ends in
   JMP [Label v] on both). *)
Theorem sccp_edge_transfer_vals_mono:
  !fn u v a b.
    a.sl_executable = b.sl_executable /\
    FLOOKUP a.sl_targets v <> NONE /\ FLOOKUP b.sl_targets v <> NONE /\
    (!x. const_meet (const_lookup a.sl_vals x) (const_lookup b.sl_vals x) =
         const_lookup a.sl_vals x) ==>
    (sccp_edge_transfer fn u v a).sl_executable =
    (sccp_edge_transfer fn u v b).sl_executable /\
    !x. const_meet (const_lookup (sccp_edge_transfer fn u v a).sl_vals x)
                   (const_lookup (sccp_edge_transfer fn u v b).sl_vals x) =
        const_lookup (sccp_edge_transfer fn u v a).sl_vals x
Proof
  cheat
QED

(* ----- 2. SCCP 5 -> 6 carry ------------------------------------------- *)

(* Same text as the frozen carry (carries :5700), over the amended line.

   Disjunct case, lemma by lemma (L = landed, O = owed):
    1. O  sccp_transfer_inst_vals_mono, sccp_edge_transfer_vals_mono (above),
          and their FOLDL lift (local, by induction on the list).
    2. L  m2v_sccp_site_transport (carries :2460): output blocks are
          sccp_transform_block images, entry kept, an output path is an
          input path.  So the row-5 line applies to the row-6 path.
    3. O  output entry paths stay executable: for every entry path of the
          output, each block's df_at ... 0 is executable and each
          consecutive pair p -> l has l in p's df_boundary targets.  By
          induction along the path from the entry, using
          L sccp_transfer_term_succ_in_targets (sccpProofsBase:771),
          L sccp_inter_fwd / sccp_intra_fwd (sccpProofsBase:169-200),
          L sccp_boundary_fixpoint (sccpProofsBase:201) with
          L const_lookup_sccp_join (sccpConvergence:652): the boundary is
          below the exit value, and the output terminator is sccp_inst's
          image of the input one (sccpDefs:321-343).
    4. O  sccp_executable_has_contributing_edge, half (b) only
          (deliverable 1).  Half (a) is NOT used: the obligated row-6 path
          starts at the entry, so 3 walks it and every block on it comes with
          its predecessor on the path as an executable contributing edge.
          The chain from the entry is the path itself.  (a) would only be
          needed for an executable block given without a path.
    5. O  analysis below run at every index of u and v: start at the top
          (sccp_bottom_vals_top), 1 through u (df_at u 0 executable by 3),
          4 at the edge u -> v, 1 through v up to the JNZ.  For u = v, start
          at v from the top, without 4.
    6. O  const_below_const (q1_order): at the JNZ the analysis holds
          CL_Const c or CL_Bottom.
    7. L  sccp_inst on the JNZ (sccpDefs:327-336): CL_Const c gives
          JMP [Label w]; otherwise the JNZ stays.  Either way w is in v's
          successors in the output, so fn_cfg_edge g v w.
    8. L  fn_reachable (venomWf:581): the path's prefix to v plus the edge
          v -> w.  If w was on the path, the prefix alone.
    9. L  m2v_sccp_write_vars_not_const (carries :2433): the W operand
          stays a Var, so the output block holds an ADD with an operand in W.
          The other operand may become a literal (the rows 6-8 form allows
          it).
   10. L  W at row 6 from W at row 5: m2v_sccp_write_forward (carries :2611).
   The write case and the guard stay as in the frozen carry
   (m2v_sccp_guard_back :2656, m2v_sccp_writer_site :2630, plus the INVOKE
   sibling of the 19 Dec table). *)
Theorem m2v_store_line_sccp_carry:
  !fn fn'.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    fn_shape_ok_at ShapeO2 fn /\
    sccp_function fn = SOME fn' /\
    m2v_store_line 5 fn ==>
    m2v_store_line 6 fn'
Proof
  cheat
QED

(* ----- 3. Row 0: compile_copy_sarray_typed's loop forces its body ------ *)

(* The loop branch at count 1 (contextScript:771-797).  u is the block
   current on entry (ASSIGN [Lit 0w] [counter]; JMP [Label cond]), v the
   cond block, w the body.  In any function holding the three blocks,
   branch_forces holds and w has the ADD of dst.  Getting from the lowering
   output to row 0 is the pre-walk carry of branch_forces: owed. *)
Theorem compile_copy_sarray_typed_forces_body:
  !cenv dst dst_elem src src_elem cs cs'.
    ~(type_memory_bytes cenv dst_elem = type_memory_bytes cenv src_elem /\
      ~is_abi_dynamic cenv.ce_struct_fields dst_elem) /\
    compile_copy_sarray_typed cenv dst dst_elem src src_elem 1 cs = ((), cs') ==>
    ?ub vb wb y.
      MEM ub cs'.cs_blocks /\ MEM vb cs'.cs_blocks /\ MEM wb cs'.cs_blocks /\
      (?i. MEM i wb.bb_instructions /\ i.inst_opcode = ADD /\
           i.inst_operands = [dst; Var y]) /\
      !fn. lookup_block ub.bb_label fn.fn_blocks = SOME ub /\
           lookup_block vb.bb_label fn.fn_blocks = SOME vb /\
           lookup_block wb.bb_label fn.fn_blocks = SOME wb ==>
           branch_forces fn ub.bb_label vb.bb_label wb.bb_label
Proof
  cheat
QED

(* ----- 4. AlgebraicOptimization 4 -> 5 carry --------------------------- *)

(* Same text as the frozen carry (carries :5587), over the amended line.
   Disjunct case: AO keeps constant evaluation (a CL_Const input stays
   CL_Const under each peephole; LT [c; Lit 1w] to ISZERO, the JNZ flip
   swaps targets and keeps the forced one), keeps JMP terminators, and must
   not rewrite a two-Var ADD with a W operand (owed: read of ao_opt_addsub,
   algebraicOptDefs:330-334). *)
Theorem m2v_store_line_algebraic_opt_carry:
  !s fn fn' s'.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    EVERY o2_label_positions_ok (fn_insts fn) /\
    ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
    ao_transform_function_supply s fn = (fn',s') /\
    m2v_store_line 4 fn ==>
    m2v_store_line 5 fn'
Proof
  cheat
QED

(* ----- 5. AffineFolding 3 -> 4 keeps the R1 offsets -------------------- *)

(* A variable at net offset off from ao in the output was at the same
   offset in the input: AF refolds literal chains in place and keeps output
   names. *)
Theorem m2v_addr_at_affine_folding_back:
  !fn ao v off.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    m2v_addr_at 4 (af_transform_function fn) ao v off ==>
    m2v_addr_at 3 fn ao v off
Proof
  cheat
QED

Theorem m2v_return_size_line_affine_folding_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    m2v_return_size_line 3 fn ==>
    m2v_return_size_line 4 (af_transform_function fn)
Proof
  cheat
QED

(* ----- 6. Bridge, ADD case --------------------------------------------- *)

(* At row 8 a literal-32 allocation that Mem2Var promotes has no ADD with
   an operand in W, whatever the other operand.  This is the case the
   bridge m2v_store_line_promotable_wf_paths gains. *)
Theorem m2v_promotable_no_add_witness:
  !fn a ao i m x.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\
    a.inst_outputs = [ao] /\ a.inst_operands = [Lit (32w : bytes32)] /\
    m2v_can_promote_alloca ao (dfg_get_uses (dfg_build_function fn) ao) /\
    m2v_write_member 8 fn ao m /\
    MEM i (fn_insts fn) /\ i.inst_opcode = ADD /\
    (i.inst_operands = [Var m; x] \/ i.inst_operands = [x; Var m]) ==>
    F
Proof
  cheat
QED

(* ----- 7. The weakened witness across 6 -> 7 and 7 -> 8 ---------------- *)

(* From row 6 on the witness does not read the path. *)
Theorem m2v_add_witness_simplify_cfg_phi_carry:
  !fn a ao path path'.
    wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
    first_block_no_phi fn /\ scfg_jnz_condition_ok fn /\ ssa_weak fn /\
    MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    m2v_add_witness 6 fn ao path ==>
    m2v_add_witness 7 (simplify_cfg_fn fn) ao path'
Proof
  cheat
QED

(* AssignElimination may replace the W operand m by the end of its copy
   chain; W at row 8 is closed under that by the frozen carries' lemma
   m2v_ae_write_forward (carries, local):
     wf_function fn /\ wf_ssa fn /\ MEM a (fn_insts fn) /\
     a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] ==>
     !v. m2v_write_member 7 fn ao v ==>
         ?w. subst_op_map (assign_elim_copies fn) (Var v) = Var w /\
             m2v_write_member 8 (assign_elim_function fn) ao w
   It must be exported (it is [local]) for this carry to cite it. *)
Theorem m2v_add_witness_assign_elim_carry:
  !fn a ao path path'.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    assign_elim_pin_label_safe fn /\
    MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    m2v_add_witness 7 fn ao path ==>
    m2v_add_witness 8 (assign_elim_function fn) ao path'
Proof
  cheat
QED

(* ===================================================================== *)
(* Pre-walk guard-back: guard ON at a stage's output implies guard ON at  *)
(* its input, for the same ALLOCA in the same-named function.  Statements *)
(* only.  The inliner input -> row 0 transition is the last theorem.      *)
(*                                                                        *)
(* Owed per transition besides the per-pass guard-back: the analysis's    *)
(* verdict at a matched INVOKE slot, mutable at the output, is mutable at *)
(* the input (readonly_mem_analyze of both contexts), and the return-     *)
(* buffer test (icf_invoke_has_ret_buf with icf_fn_meta_of) agrees.       *)
(* ===================================================================== *)

(* Lowering output -> SimplifyCFG output. *)
Theorem m2v_ctx_guard_back_simplify_cfg:
  !rpolicy unit supply unit' supply' fn' a ao.
    EVERY wf_function unit.cu_context.ctx_functions /\
    EVERY fn_inst_wf unit.cu_context.ctx_functions /\
    run_pipeline_stage rpolicy (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') /\
    MEM fn' unit'.cu_context.ctx_functions /\
    MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    a.inst_operands = [Lit (32w : bytes32)] /\
    m2v_ctx_guard unit'.cu_context fn' ao ==>
    ?fn. MEM fn unit.cu_context.ctx_functions /\ fn.fn_name = fn'.fn_name /\
         MEM a (fn_insts fn) /\ m2v_ctx_guard unit.cu_context fn ao
Proof
  cheat
QED

(* SimplifyCFG output -> forwarding stage output (both forwarding passes,
   each function in turn on the partly rewritten unit). *)
Theorem m2v_ctx_guard_back_forwarding:
  !rpolicy unit supply unit' supply' fn' a ao.
    EVERY wf_function unit.cu_context.ctx_functions /\
    EVERY fn_inst_wf unit.cu_context.ctx_functions /\
    run_pipeline_stage rpolicy
      (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
      unit supply = SOME (unit',supply') /\
    MEM fn' unit'.cu_context.ctx_functions /\
    MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    a.inst_operands = [Lit (32w : bytes32)] /\
    m2v_ctx_guard unit'.cu_context fn' ao ==>
    ?fn. MEM fn unit.cu_context.ctx_functions /\ fn.fn_name = fn'.fn_name /\
         MEM a (fn_insts fn) /\ m2v_ctx_guard unit.cu_context fn ao
Proof
  cheat
QED

(* Forwarding output -> DretDesugar output. *)
Theorem m2v_ctx_guard_back_dret_desugar:
  !rpolicy unit supply unit' supply' fn' a ao.
    EVERY wf_function unit.cu_context.ctx_functions /\
    EVERY fn_inst_wf unit.cu_context.ctx_functions /\
    run_pipeline_stage rpolicy (PS_MapFunctions [CFP_Simple VP_DretDesugar])
      unit supply = SOME (unit',supply') /\
    MEM fn' unit'.cu_context.ctx_functions /\
    MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    a.inst_operands = [Lit (32w : bytes32)] /\
    m2v_ctx_guard unit'.cu_context fn' ao ==>
    ?fn. MEM fn unit.cu_context.ctx_functions /\ fn.fn_name = fn'.fn_name /\
         MEM a (fn_insts fn) /\ m2v_ctx_guard unit.cu_context fn ao
Proof
  cheat
QED

(* DretDesugar output -> inliner input (DiscardAnalyses, identity). *)
Theorem m2v_ctx_guard_back_discard:
  !rpolicy unit supply unit' supply' fn' a ao.
    run_pipeline_stage rpolicy PS_DiscardAnalyses unit supply =
      SOME (unit',supply') /\
    MEM fn' unit'.cu_context.ctx_functions /\
    MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    a.inst_operands = [Lit (32w : bytes32)] /\
    m2v_ctx_guard unit'.cu_context fn' ao ==>
    ?fn. MEM fn unit.cu_context.ctx_functions /\ fn.fn_name = fn'.fn_name /\
         MEM a (fn_insts fn) /\ m2v_ctx_guard unit.cu_context fn ao
Proof
  cheat
QED

(* ===================================================================== *)
(* Inliner input -> row 0 (the inliner's output).                         *)
(* ===================================================================== *)

(* The comparison fact (new definition): every variable the output of an
   LT or GT over two tracked variables flows to, through the opcodes
   m2v_addr_member follows at row 0, is used only by ISZERO, OR or ASSERT.
   That flow is the ISZERO/OR tree under the output, so it reaches no
   write address, INVOKE argument or return operand. *)
Definition m2v_ptr_compare_confined_def:
  m2v_ptr_compare_confined P fn <=>
    !i u w b v j.
      MEM i (fn_insts fn) /\ (i.inst_opcode = LT \/ i.inst_opcode = GT) /\
      i.inst_operands = [Var u; Var w] /\
      u IN fn_pv P fn /\ w IN fn_pv P fn /\ i.inst_outputs = [b] /\
      m2v_addr_member 0 fn b v /\ MEM j (fn_insts fn) /\
      MEM (Var v) j.inst_operands ==>
      j.inst_opcode = ISZERO \/ j.inst_opcode = OR \/ j.inst_opcode = ASSERT
End

(* Supplier at the lowering output, at the lowering's pointer list, under
   the checker's typing.  Proof route: the three LT/GT the decode emitters
   put on two pointers (abiEncoder:430, :440, :441) feed ISZERO or OR,
   which feed only ISZERO, OR or ASSERT (:430-432, :440-444); the other
   emitted LT/GT (range checks, loop tests, compile_compare, Min/Max) never
   have two tracked operands (lower_value_word_kind for value operands). *)
Theorem m2v_ptr_compare_confined_lowering:
  !deploy layouts target mods art exps rp rbc unit.
    check_contract deploy layouts target mods = SOME art /\
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp rbc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
    EVERY (m2v_ptr_compare_confined
             (\nm. set (ctx_ptr_param_list unit.cu_context nm)))
      unit.cu_context.ctx_functions
Proof
  cheat
QED

(* Carries to the inliner's input, by the use map: every use at the output
   of a variable the comparison output flows to is a use of it at the
   input, and no rewrite gives such a variable a new followed successor.
   DiscardAnalyses is the identity on functions and needs no carry. *)
Theorem m2v_ptr_compare_confined_simplify_cfg:
  !rpolicy unit supply unit' supply' P.
    EVERY wf_function unit.cu_context.ctx_functions /\
    EVERY fn_inst_wf unit.cu_context.ctx_functions /\
    EVERY (\fn. o2_ptr_ok P fn /\ m2v_ptr_compare_confined P fn)
      unit.cu_context.ctx_functions /\
    EVERY (o2_ptr_ok P) unit'.cu_context.ctx_functions /\
    run_pipeline_stage rpolicy (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') ==>
    EVERY (m2v_ptr_compare_confined P) unit'.cu_context.ctx_functions
Proof
  cheat
QED

Theorem m2v_ptr_compare_confined_forwarding:
  !rpolicy unit supply unit' supply' P.
    EVERY wf_function unit.cu_context.ctx_functions /\
    EVERY fn_inst_wf unit.cu_context.ctx_functions /\
    EVERY (\fn. o2_ptr_ok P fn /\ m2v_ptr_compare_confined P fn)
      unit.cu_context.ctx_functions /\
    EVERY (o2_ptr_ok P) unit'.cu_context.ctx_functions /\
    run_pipeline_stage rpolicy
      (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
      unit supply = SOME (unit',supply') ==>
    EVERY (m2v_ptr_compare_confined P) unit'.cu_context.ctx_functions
Proof
  cheat
QED

Theorem m2v_ptr_compare_confined_dret_desugar:
  !rpolicy unit supply unit' supply' P.
    EVERY wf_function unit.cu_context.ctx_functions /\
    EVERY fn_inst_wf unit.cu_context.ctx_functions /\
    EVERY (\fn. o2_ptr_ok P fn /\ m2v_ptr_compare_confined P fn)
      unit.cu_context.ctx_functions /\
    EVERY (o2_ptr_ok P) unit'.cu_context.ctx_functions /\
    run_pipeline_stage rpolicy (PS_MapFunctions [CFP_Simple VP_DretDesugar])
      unit supply = SOME (unit',supply') ==>
    EVERY (m2v_ptr_compare_confined P) unit'.cu_context.ctx_functions
Proof
  cheat
QED

(* The line moves from a context to its reachable part.  For a reachable
   function every context read in the guard, the reads and the writes is
   local to its reachable callees: icf_invoke_has_ret_buf looks up the
   callee by name (FIND, and the last binding in icf_fn_meta_of), and a
   callee of a reachable function present in C is reachable
   (fcg_analyze_reachable_sound, fcg_analyze_reachable_complete).  The
   readonly analysis is the one global read: rma_analyze_fn reads only the
   callee entries and the callee's presence, so the result over C cut to
   the reachable names is a post-fixpoint over reachable_ctx C and the
   result over reachable_ctx C is one over C; (A) at both contexts makes
   the two agree on reachable names.  (A) is the pair row's owed analysis
   lemma, taken as a hypothesis as in the inliner texts below. *)
Theorem m2v_store_line_pre_walk_reachable:
  !C.
    ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions) /\
    (!C0. ALL_DISTINCT (MAP (\f. f.fn_name) C0.ctx_functions) ==>
     !st. (!nm s k. FLOOKUP st nm = SOME s /\ k < LENGTH s /\ EL k s ==>
             ?f. MEM f C0.ctx_functions /\ f.fn_name = nm /\
                 k < LENGTH
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f) /\
                 EL k
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f)) ==>
          !nm k. rma_is_readonly st nm k ==>
                 rma_is_readonly (readonly_mem_analyze C0) nm k) /\
    m2v_store_line_pre_walk C ==>
    m2v_store_line_pre_walk (reachable_ctx C)
Proof
  cheat
QED

(* The guard-back across the inliner is stated per splice, so that the
   origin of a cloned allocation is the callee of that splice and its
   prefix is that splice's prefix, as the landed origin lemmas give them
   (inline_one_site_nonphi_origin, inline_call_site_fields_origin,
   clone_function_inst_origin).  Everything lives in the reachable part of
   each context: row 0 is stated after the unreachable-function prune.

   The INVOKE arms (return buffer, mutable argument) at the output of one
   inline_at_site step.  The last two hypotheses are the readonly-invoke
   pair row's owed analysis lemmas, taken as hypotheses, each naming that
   row as its supplier:
   - (A) on every context with distinct names: the analysis loop ends and
     its result lies above every post-fixpoint (owed: pair row,
     termination and greatest post-fixpoint of rma_analyze);
   - (B) the per-function analysis is monotone in the readonly state
     (owed: pair row, monotonicity of rma_analyze_fn). *)
Theorem m2v_ctx_guard_back_inline_invoke:
  !C reach callee site_id ist fns' ist' P fn' a ao.
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
    EVERY fn_inst_wf C.ctx_functions /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    EVERY (\fn. o2_ptr_ok P fn /\ m2v_ptr_compare_confined P fn)
      (reachable_ctx C).ctx_functions /\
    inline_at_site reach callee site_id C.ctx_functions ist = (fns',ist') /\
    (!C0. ALL_DISTINCT (MAP (\f. f.fn_name) C0.ctx_functions) ==>
     !st. (!nm s k. FLOOKUP st nm = SOME s /\ k < LENGTH s /\ EL k s ==>
             ?f. MEM f C0.ctx_functions /\ f.fn_name = nm /\
                 k < LENGTH
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f) /\
                 EL k
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f)) ==>
          !nm k. rma_is_readonly st nm k ==>
                 rma_is_readonly (readonly_mem_analyze C0) nm k) /\
    (!functions st st' defs info f k.
       (!nm j. rma_is_readonly st nm j ==> rma_is_readonly st' nm j) /\
       k < LENGTH (rma_analyze_fn functions st defs info f) /\
       EL k (rma_analyze_fn functions st defs info f) ==>
       k < LENGTH (rma_analyze_fn functions st' defs info f) /\
       EL k (rma_analyze_fn functions st' defs info f)) /\
    MEM fn' (reachable_ctx (C with ctx_functions := fns')).ctx_functions /\
    MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    a.inst_operands = [Lit (32w : bytes32)] /\
    ((?i v. MEM i (fn_insts fn') /\ i.inst_opcode = INVOKE /\
            1 < LENGTH i.inst_operands /\ EL 1 i.inst_operands = Var v /\
            m2v_addr_member 0 fn' ao v /\
            icf_invoke_has_ret_buf
              (icf_fn_meta_of (reachable_ctx (C with ctx_functions := fns')))
              (reachable_ctx (C with ctx_functions := fns')).ctx_functions i) \/
     m2v_mutable_arg_guard (reachable_ctx (C with ctx_functions := fns')) 0
       fn' ao) ==>
    ?fn. MEM fn (reachable_ctx C).ctx_functions /\ fn.fn_name = fn'.fn_name /\
      ((MEM a (fn_insts fn) /\ m2v_ctx_guard (reachable_ctx C) fn ao) \/
       ?a0 ao0.
         inline_one_site fn callee site_id ist = SOME (fn',ist') /\
         MEM a0 (fn_insts callee) /\ a0.inst_opcode = ALLOCA /\
         a0.inst_outputs = [ao0] /\ a0.inst_operands = [Lit (32w : bytes32)] /\
         ao = STRCAT (inline_prefix ist.is_inline_count) ao0 /\
         m2v_ctx_guard (reachable_ctx C) callee ao0)
Proof
  cheat
QED

(* The MSTORE arm at the output of one inline_at_site step.  A store the
   splice brings in through a parameter makes the slot mutable at the
   input (landed soundness of the readonly analysis), so no (A) or (B). *)
Theorem m2v_ctx_guard_back_inline_mstore:
  !C reach callee site_id ist fns' ist' P fn' a ao.
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
    EVERY fn_inst_wf C.ctx_functions /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    EVERY (\fn. o2_ptr_ok P fn /\ m2v_ptr_compare_confined P fn)
      (reachable_ctx C).ctx_functions /\
    inline_at_site reach callee site_id C.ctx_functions ist = (fns',ist') /\
    MEM fn' (reachable_ctx (C with ctx_functions := fns')).ctx_functions /\
    MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    a.inst_operands = [Lit (32w : bytes32)] /\
    (?st v x. MEM st (fn_insts fn') /\ st.inst_opcode = MSTORE /\
              st.inst_operands = [Var v; x] /\ m2v_addr_member 0 fn' ao v) ==>
    ?fn. MEM fn (reachable_ctx C).ctx_functions /\ fn.fn_name = fn'.fn_name /\
      ((MEM a (fn_insts fn) /\ m2v_ctx_guard (reachable_ctx C) fn ao) \/
       ?a0 ao0.
         inline_one_site fn callee site_id ist = SOME (fn',ist') /\
         MEM a0 (fn_insts callee) /\ a0.inst_opcode = ALLOCA /\
         a0.inst_outputs = [ao0] /\ a0.inst_operands = [Lit (32w : bytes32)] /\
         ao = STRCAT (inline_prefix ist.is_inline_count) ao0 /\
         m2v_ctx_guard (reachable_ctx C) callee ao0)
Proof
  cheat
QED

(* One inline_at_site step, whole: the two arm lemmas, by cases on
   m2v_ctx_guard at the output. *)
Theorem m2v_ctx_guard_back_inline_site:
  !C reach callee site_id ist fns' ist' P fn' a ao.
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
    EVERY fn_inst_wf C.ctx_functions /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    EVERY (\fn. o2_ptr_ok P fn /\ m2v_ptr_compare_confined P fn)
      (reachable_ctx C).ctx_functions /\
    inline_at_site reach callee site_id C.ctx_functions ist = (fns',ist') /\
    (!C0. ALL_DISTINCT (MAP (\f. f.fn_name) C0.ctx_functions) ==>
     !st. (!nm s k. FLOOKUP st nm = SOME s /\ k < LENGTH s /\ EL k s ==>
             ?f. MEM f C0.ctx_functions /\ f.fn_name = nm /\
                 k < LENGTH
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f) /\
                 EL k
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f)) ==>
          !nm k. rma_is_readonly st nm k ==>
                 rma_is_readonly (readonly_mem_analyze C0) nm k) /\
    (!functions st st' defs info f k.
       (!nm j. rma_is_readonly st nm j ==> rma_is_readonly st' nm j) /\
       k < LENGTH (rma_analyze_fn functions st defs info f) /\
       EL k (rma_analyze_fn functions st defs info f) ==>
       k < LENGTH (rma_analyze_fn functions st' defs info f) /\
       EL k (rma_analyze_fn functions st' defs info f)) /\
    MEM fn' (reachable_ctx (C with ctx_functions := fns')).ctx_functions /\
    MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
    a.inst_operands = [Lit (32w : bytes32)] /\
    m2v_ctx_guard (reachable_ctx (C with ctx_functions := fns')) fn' ao ==>
    ?fn. MEM fn (reachable_ctx C).ctx_functions /\ fn.fn_name = fn'.fn_name /\
      ((MEM a (fn_insts fn) /\ m2v_ctx_guard (reachable_ctx C) fn ao) \/
       ?a0 ao0.
         inline_one_site fn callee site_id ist = SOME (fn',ist') /\
         MEM a0 (fn_insts callee) /\ a0.inst_opcode = ALLOCA /\
         a0.inst_outputs = [ao0] /\ a0.inst_operands = [Lit (32w : bytes32)] /\
         ao = STRCAT (inline_prefix ist.is_inline_count) ao0 /\
         m2v_ctx_guard (reachable_ctx C) callee ao0)
Proof
  cheat
QED

(* M across one splice, from a caller pointer root (an allocation or a
   pointer parameter): a member at the output
   is a member at the input, or the image of a callee member reached
   through the parameter bound to an argument that is a member.  No member
   flows back through a return: the callee's tracked values are no return
   operands (the row) and its comparison trees end in ISZERO, OR, ASSERT
   (the fact). *)
Theorem m2v_addr_member_inline_caller:
  !P caller callee site_id ist caller' ist' ao v.
    wf_function caller /\ fn_inst_wf caller /\
    wf_function callee /\ fn_inst_wf callee /\
    o2_ptr_ok P caller /\ o2_ptr_ok P callee /\ param_layout_ok callee /\
    m2v_ptr_compare_confined P caller /\ m2v_ptr_compare_confined P callee /\
    (!j x. MEM j (fn_insts caller) /\
           (MEM x j.inst_outputs \/ MEM (Var x) j.inst_operands) ==>
           !s. x <> STRCAT (inline_prefix ist.is_inline_count) s) /\
    inline_one_site caller callee site_id ist = SOME (caller',ist') /\
    ao IN ptr_roots P caller /\
    m2v_addr_member 0 caller' ao v ==>
    m2v_addr_member 0 caller ao v \/
    ?call args k u pinst p v0.
      MEM call (fn_insts caller) /\ call.inst_id = site_id /\
      decode_invoke call = SOME (callee.fn_name,args) /\
      k < LENGTH args /\ EL k args = Var u /\ m2v_addr_member 0 caller ao u /\
      MEM pinst (fn_insts callee) /\ pinst.inst_opcode = PARAM /\
      param_inst_at k pinst /\ pinst.inst_outputs = [p] /\
      m2v_addr_member 0 callee p v0 /\
      v = STRCAT (inline_prefix ist.is_inline_count) v0
Proof
  cheat
QED

(* M across one splice, from a cloned allocation: the image of the
   callee's flow from the original allocation. *)
Theorem m2v_addr_member_inline_clone:
  !P caller callee site_id ist caller' ist' a0 ao0 v.
    wf_function caller /\ fn_inst_wf caller /\
    wf_function callee /\ fn_inst_wf callee /\
    o2_ptr_ok P caller /\ o2_ptr_ok P callee /\ param_layout_ok callee /\
    m2v_ptr_compare_confined P caller /\ m2v_ptr_compare_confined P callee /\
    (!j x. MEM j (fn_insts caller) /\
           (MEM x j.inst_outputs \/ MEM (Var x) j.inst_operands) ==>
           !s. x <> STRCAT (inline_prefix ist.is_inline_count) s) /\
    inline_one_site caller callee site_id ist = SOME (caller',ist') /\
    MEM a0 (fn_insts callee) /\ a0.inst_opcode = ALLOCA /\
    a0.inst_outputs = [ao0] /\
    m2v_addr_member 0 caller'
      (STRCAT (inline_prefix ist.is_inline_count) ao0) v ==>
    ?v0. v = STRCAT (inline_prefix ist.is_inline_count) v0 /\
         m2v_addr_member 0 callee ao0 v0
Proof
  cheat
QED

(* W across one splice, from a caller allocation: the caller's members stay
   members, and a callee member of the parameter bound to an argument in
   the caller's W enters W under the splice's prefix (PARAM becomes a singly
   defined ASSIGN of the argument).  Distinct ids name the inlined call. *)
Theorem m2v_write_member_inline_caller:
  !caller callee site_id ist caller' ist' a ao.
    wf_function caller /\ fn_inst_wf caller /\
    wf_function callee /\ fn_inst_wf callee /\ param_layout_ok callee /\
    ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts caller)) /\
    (!j x. MEM j (fn_insts caller) /\
           (MEM x j.inst_outputs \/ MEM (Var x) j.inst_operands) ==>
           !s. x <> STRCAT (inline_prefix ist.is_inline_count) s) /\
    inline_one_site caller callee site_id ist = SOME (caller',ist') /\
    MEM a (fn_insts caller) /\ a.inst_opcode = ALLOCA /\
    a.inst_outputs = [ao] ==>
    (!w. m2v_write_member 0 caller ao w ==> m2v_write_member 0 caller' ao w) /\
    (!call args k u pinst p w0.
       MEM call (fn_insts caller) /\ call.inst_id = site_id /\
       decode_invoke call = SOME (callee.fn_name,args) /\
       k < LENGTH args /\ EL k args = Var u /\ m2v_write_member 0 caller ao u /\
       MEM pinst (fn_insts callee) /\ pinst.inst_opcode = PARAM /\
       param_inst_at k pinst /\ pinst.inst_outputs = [p] /\
       m2v_write_member 0 callee p w0 ==>
       m2v_write_member 0 caller' ao
         (STRCAT (inline_prefix ist.is_inline_count) w0))
Proof
  cheat
QED

(* W across one splice, from a cloned allocation: the image of the callee's
   W under the splice's prefix. *)
Theorem m2v_write_member_inline_clone:
  !caller callee site_id ist caller' ist' a0 ao0 w0.
    wf_function caller /\ fn_inst_wf caller /\
    wf_function callee /\ fn_inst_wf callee /\
    (!j x. MEM j (fn_insts caller) /\
           (MEM x j.inst_outputs \/ MEM (Var x) j.inst_operands) ==>
           !s. x <> STRCAT (inline_prefix ist.is_inline_count) s) /\
    inline_one_site caller callee site_id ist = SOME (caller',ist') /\
    MEM a0 (fn_insts callee) /\ a0.inst_opcode = ALLOCA /\
    a0.inst_outputs = [ao0] /\ m2v_write_member 0 callee ao0 w0 ==>
    m2v_write_member 0 caller'
      (STRCAT (inline_prefix ist.is_inline_count) ao0)
      (STRCAT (inline_prefix ist.is_inline_count) w0)
Proof
  cheat
QED

(* The comparison fact across one inline_at_site step.  Clones keep their
   opcodes; a PARAM turned ASSIGN reads an INVOKE argument and a RET or
   RETFMP turned ASSIGN reads a return operand, neither of which a tree
   member is at the input; a comparison newly over two tracked operands
   would need a tracked argument at an untracked parameter (the row's
   INVOKE clause) or a tracked return operand (its operand clause). *)
Theorem m2v_ptr_compare_confined_inline_site:
  !C reach callee site_id ist fns' ist' P.
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
    EVERY fn_inst_wf C.ctx_functions /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    EVERY (\fn. o2_ptr_ok P fn /\ m2v_ptr_compare_confined P fn)
      (reachable_ctx C).ctx_functions /\
    inline_at_site reach callee site_id C.ctx_functions ist = (fns',ist') ==>
    EVERY (m2v_ptr_compare_confined P)
      (reachable_ctx (C with ctx_functions := fns')).ctx_functions
Proof
  cheat
QED

(* After a round inlines the candidate at every recorded site, no reachable
   function calls it, so removing it leaves the reachable part unchanged. *)
Theorem inline_candidate_remove_reachable_ctx:
  !C callee ist C' ist'.
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
    MEM callee (reachable_ctx C).ctx_functions /\
    0 < LENGTH (fcg_get_call_sites (fcg_analyze C) callee.fn_name) /\
    inline_candidate C (fcg_analyze C) callee ist = (C',ist') ==>
    reachable_ctx (remove_function callee.fn_name C') = reachable_ctx C'
Proof
  cheat
QED

(* The pre-walk line across one inline_at_site step, on the reachable
   part.  It reads the guard back through m2v_ctx_guard_back_inline_site
   and moves the line from the origin allocation to its copy. *)
Theorem m2v_store_line_pre_walk_inline_site:
  !C reach callee site_id ist fns' ist' P.
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
    EVERY fn_inst_wf C.ctx_functions /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    EVERY (\fn. o2_ptr_ok P fn /\ m2v_ptr_compare_confined P fn)
      (reachable_ctx C).ctx_functions /\
    inline_at_site reach callee site_id C.ctx_functions ist = (fns',ist') /\
    (!C0. ALL_DISTINCT (MAP (\f. f.fn_name) C0.ctx_functions) ==>
     !st. (!nm s k. FLOOKUP st nm = SOME s /\ k < LENGTH s /\ EL k s ==>
             ?f. MEM f C0.ctx_functions /\ f.fn_name = nm /\
                 k < LENGTH
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f) /\
                 EL k
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f)) ==>
          !nm k. rma_is_readonly st nm k ==>
                 rma_is_readonly (readonly_mem_analyze C0) nm k) /\
    (!functions st st' defs info f k.
       (!nm j. rma_is_readonly st nm j ==> rma_is_readonly st' nm j) /\
       k < LENGTH (rma_analyze_fn functions st defs info f) /\
       EL k (rma_analyze_fn functions st defs info f) ==>
       k < LENGTH (rma_analyze_fn functions st' defs info f) /\
       EL k (rma_analyze_fn functions st' defs info f)) /\
    m2v_store_line_pre_walk (reachable_ctx C) ==>
    m2v_store_line_pre_walk (reachable_ctx (C with ctx_functions := fns'))
Proof
  cheat
QED

(* The inliner stage: the pre-walk line on the reachable part of its input
   gives it on the reachable part of its output, which is the context the
   unreachable-function prune keeps.  Proof: induction over the rounds and,
   inside a round, over its sites, carrying the line, the comparison fact,
   reachability, and the inliner's shape and pointer facts by their
   per-splice carries; each removal by inline_candidate_remove_reachable_ctx. *)
Theorem m2v_store_line_pre_walk_inline:
  !rpolicy th unit supply unit' supply' P W.
    inliner_shape_ok_at ShapeO2 unit.cu_context /\
    inliner_input_guard unit.cu_context /\
    fmp_free_ctx unit.cu_context /\
    EVERY fn_inst_wf unit.cu_context.ctx_functions /\
    (!nm. W nm SUBSET P nm) /\
    inline_ptr_ok P W (reachable_ctx unit.cu_context) /\
    EVERY (\fn. fn_defs_reach_uses fn /\
                o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\
                ptr_defs_ok P fn /\ ptr_defs_ok P (reachable_fn fn))
      unit.cu_context.ctx_functions /\
    EVERY (m2v_ptr_compare_confined P)
      (reachable_ctx unit.cu_context).ctx_functions /\
    run_pipeline_stage rpolicy (PS_InlineFunctions th) unit supply =
      SOME (unit',supply') /\
    (!C0. ALL_DISTINCT (MAP (\f. f.fn_name) C0.ctx_functions) ==>
     !st. (!nm s k. FLOOKUP st nm = SOME s /\ k < LENGTH s /\ EL k s ==>
             ?f. MEM f C0.ctx_functions /\ f.fn_name = nm /\
                 k < LENGTH
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f) /\
                 EL k
                   (rma_analyze_fn C0.ctx_functions st (fn_var_defs f)
                      (collect_param_info (icf_fn_meta_of C0) f) f)) ==>
          !nm k. rma_is_readonly st nm k ==>
                 rma_is_readonly (readonly_mem_analyze C0) nm k) /\
    (!functions st st' defs info f k.
       (!nm j. rma_is_readonly st nm j ==> rma_is_readonly st' nm j) /\
       k < LENGTH (rma_analyze_fn functions st defs info f) /\
       EL k (rma_analyze_fn functions st defs info f) ==>
       k < LENGTH (rma_analyze_fn functions st' defs info f) /\
       EL k (rma_analyze_fn functions st' defs info f)) /\
    m2v_store_line_pre_walk (reachable_ctx unit.cu_context) ==>
    m2v_store_line_pre_walk (reachable_ctx unit'.cu_context)
Proof
  cheat
QED

(* CANDIDATE, NOT ADOPTED: m2v_addr_member's operation list as its own
   definition, so the return-buffer clause below reuses it.  The three
   non-root rules of m2v_addr_member, verbatim; on adoption m2v_addr_member
   is restated as a root rule plus one rule over this step. *)
Definition m2v_addr_step_def:
  m2v_addr_step k i u v <=>
    MEM (Var u) i.inst_operands /\ i.inst_outputs = [v] /\
    (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
     i.inst_opcode = PHI \/
     k <= 4 /\ is_sccp_foldable i.inst_opcode /\
     (i.inst_opcode = ADD \/ i.inst_opcode = SUB ==>
      ?w. MEM (Lit w) i.inst_operands))
End

(* CANDIDATE B, NOT ADOPTED: the return-buffer clause, allowed-uses form, by
   the letter, for a function g whose return buffer is its first user
   parameter p.  Every occurrence of a member of p's address class is one
   of: the address of a memory write the line counts (m2v_ctx_write's first
   arm), with no other operand of that write in the class; the
   return-buffer position of an INVOKE whose callee has one; an operand of a
   class-forming operation.  Not used by any statement here. *)
Definition m2v_ret_buf_uses_b_def:
  m2v_ret_buf_uses_b C g p <=>
    !i u.
      MEM i (fn_insts g) /\ MEM (Var u) i.inst_operands /\
      m2v_addr_member 0 g p u ==>
      (?ops w.
         mem_write_ops i = SOME ops /\ ops.iao_ofst = Var w /\
         m2v_write_member 0 g p w /\
         FILTER (\op. ?x. op = Var x /\ m2v_addr_member 0 g p x)
           i.inst_operands = [Var w]) \/
      (i.inst_opcode = INVOKE /\
       icf_invoke_has_ret_buf (icf_fn_meta_of C) C.ctx_functions i /\
       EVERY (\op. !x. op = Var x ==> ~m2v_addr_member 0 g p x)
         (DROP 2 i.inst_operands)) \/
      (?v. m2v_addr_step 0 i u v)
End

(* CANDIDATE A, NOT ADOPTED: the return-buffer parameter's class for the
   clause below only: the line's class steps plus ADD and SUB with any
   operands.  The line's class m2v_addr_member is untouched. *)
Inductive m2v_ret_buf_member:
[~root:]
  m2v_ret_buf_member g p p
[~step:]
  MEM i (fn_insts g) /\ MEM (Var u) i.inst_operands /\ i.inst_outputs = [v] /\
  (m2v_addr_step 0 i u v \/ i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
  m2v_ret_buf_member g p u ==>
  m2v_ret_buf_member g p v
End

(* CANDIDATE A, NOT ADOPTED: every operand position holding a member of the
   wider class is operand 0 of a memory write addressed by it, the
   return-buffer position of an INVOKE whose callee has one, or an operand
   of a step of the wider class.  Not used by any statement here. *)
Definition m2v_ret_buf_uses_a_def:
  m2v_ret_buf_uses_a C g p <=>
    !i pos u.
      MEM i (fn_insts g) /\ pos < LENGTH i.inst_operands /\
      EL pos i.inst_operands = Var u /\ m2v_ret_buf_member g p u ==>
      (pos = 0 /\ ?ops. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var u) \/
      (pos = 1 /\ i.inst_opcode = INVOKE /\
       icf_invoke_has_ret_buf (icf_fn_meta_of C) C.ctx_functions i) \/
      (?v. i.inst_outputs = [v] /\
           (m2v_addr_step 0 i u v \/ i.inst_opcode = ADD \/
            i.inst_opcode = SUB))
End
