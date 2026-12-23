Theory functionInlinerCalleeTaintStatements
Ancestors
  o2FunctionInlinerContract functionInlinerContract functionInlinerScopedGuard
  o2UnitShapeDefs o2PtrRow o2PtrRowBase
  functionInlinerSiteRun functionInlinerSiteReachCalls functionInlinerSiteReachSync
  functionInlinerSiteGuard functionInlinerSiteInv functionInlinerScopedCountDefs
  functionInlinerSiteRel functionInlinerDefs functionInlinerDecodeHeadroom
  frameJointTransition o1LowerDloadOccurrence o1PassContract
  taintAgreeReadWindow ptrTaintMonotonicity ptrDiscipline contextCodegenRel venomInst venomState venomWf
  functionInlinerSiteScalarStep functionInlinerSiteReachBranch o1LowerDloadShared
  unitTransformDefs codegenRel fcgDefs callLayoutDefs decodeAbortDefs memLocDefs lowerDloadDefs
  frameFiniteJointDecoration functionInlinerSpliceHistory compileUnit vyperCompiler vyperTypeContract venomCompilerWf
  venomPipelineRunner irSupply immSectionDead unitMemInv
  finite_map pred_set words list

(* Statement-only scratch. The closed quotations introduce no assumptions
   into HOL and save no theorems. *)
fun report_statement name tm =
  case free_vars tm of
    [] => (print (name ^ " (0 free variables)\n"); Parse.print_term tm; print "\n")
  | extra => raise Fail (name ^ ": free variables: " ^
                        String.concatWith ", " (map (fst o dest_var) extra))

val _ = report_statement "function_inliner_pass_correct_stmt_with_taint_at ShapeO2"
  (rhs (concl (REWRITE_CONV [function_inliner_pass_correct_stmt_with_taint_at_def,
     function_inliner_pass_correct_for_guard_at_def, shape_level_case_def,
     inliner_stage_inv_with_taint_at_def]
    ``!retaint. function_inliner_pass_correct_stmt_with_taint_at retaint ShapeO2``)));

val _ = report_statement "occ_frame_reachable_projection_with_taint"
``
  !retaint vs C stk PG G tn fn inst s n a U B HP H.
    occ_frame_reachable_at retaint vs C stk PG G tn fn inst s n a U B HP H ==>
    frame_reachable retaint vs C stk PG G tn fn inst s
``;

val _ = report_statement "guarded_frame_reachable_plain_with_taint"
``
  !retaint vs C stk PG G tn fn inst s.
    guarded_frame_reachable_at retaint vs C stk PG G tn fn inst s ==>
    frame_reachable retaint vs C stk PG G tn fn inst s
``;

val _ = report_statement "inl_frame_reachable_while_guarded_with_taint"
``
  !retaint Q vs C stk PG G tn fn i s. frame_reachable_while retaint Q vs C stk PG G tn fn i s ==>
    vs.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
    (!G tn fn i s. Q G tn fn i s ==> inliner_allocation_fits vs C i s) ==>
    guarded_frame_reachable_at retaint vs C stk PG G tn fn i s
``;

val _ = report_statement "inliner_checked_reachable_guarded_with_taint"
``
  !retaint vs C stk PG G tn fn i s.
    inliner_checked_reachable_at retaint vs C stk PG G tn fn i s ==>
    guarded_frame_reachable_at retaint vs C stk PG G tn fn i s
``;

val _ = report_statement "inliner_guarded_access_from_discipline_with_taint"
``
  !retaint lo C vs.
    ptr_discipline retaint lo C vs /\
    (!stk PG G tn fn inst s.
       frame_reachable_while retaint (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
         vs C stk PG G tn fn inst s /\ ~cut_safe_decode_stop G tn fn s ==>
       ptr_state_ok lo G tn fn inst s) /\
    inliner_uncut_rfp_checked_at retaint lo C vs ==>
    inliner_guarded_access_at retaint lo C vs
``;

val _ = report_statement "guarded_frame_reachable_occurrence_annotation_with_taint"
``
  !retaint vs C lo stk PG G tn fn inst s.
    vs.vs_allocas = FEMPTY /\
    (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
    inliner_guarded_access_at retaint lo C vs /\
    guarded_frame_reachable_at retaint vs C stk PG G tn fn inst s ==>
    ?n a U B HP H.
      occ_frame_reachable_at retaint vs C stk PG G tn fn inst s n a U B HP H /\
      occurrence_annotation_ok (dyn_floor C vs) n a U B HP H stk PG G s
``;

val _ = report_statement "inliner_site_inv_guarded_with_taint"
``
  !retaint D C vs ist.
    inliner_site_inv_with_taint retaint D C vs ist ==> inliner_guarded_site_inv_at retaint D C vs ist
``;

val _ = report_statement "inl_site_boundary_initial_state_with_taint"
``
  !retaint vs C C' q caller caller' callee site_id ist ist' p r lo site bb idx aid D.
    joint_initial vs C q /\ vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\
    C'.ctx_entry = C.ctx_entry /\
    lookup_function caller.fn_name C.ctx_functions = SOME caller /\
    (!nm. lookup_function nm C'.ctx_functions =
      if nm = caller.fn_name then SOME caller' else lookup_function nm C.ctx_functions) /\
    inline_one_site caller callee site_id ist = SOME (caller',ist') /\
    wf_function caller' /\
    p = inline_prefix ist.is_inline_count /\ r = return_block_label p ist.is_label_counter /\
    ~MEM (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      (fn_labels caller) /\
    (ctx_has_dalloca C ==> lo <= dyn_floor C vs) /\
    site = <|site_caller := caller; site_callee := callee; site_target := caller';
             site_block := bb; site_index := idx; site_prefix := p; site_return := r;
             site_alloca := aid|> ==>
    ?f a. inl_site_boundary_at retaint vs C C' lo D site q 1 0 [] FEMPTY [] FEMPTY
           f [] a [] FEMPTY FEMPTY /\
          (case q of JointConfig stk PG G tn fn i s oms om hs h =>
             a.ia_state = s)
``;

val _ = report_statement "inl_reach_sync_entry_with_taint"
``
  !retaint reach callee id C ist fns ist' C' vs D lo site name tf tlbl t ti.
    inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
    C' = C with ctx_functions := fns /\
    o1_run_state_ok vs /\ inliner_guarded_site_inv_at retaint D C vs ist /\
    inliner_guarded_access_at retaint lo C vs /\ inl_site_layout C C' id ist ist' site /\
    C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME tf /\
    fn_entry_label tf = SOME tlbl /\
    enters_block tf (vs with <|vs_prev_bb := NONE; vs_current_bb := tlbl; vs_inst_idx := 0|>) t /\
    active_inst tf ti t /\ vs.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) ==>
    inl_reach_sync_at retaint vs C C' lo D site
      <|rc_stack := []; rc_params := []; rc_prov := FEMPTY; rc_taint := entry_taint;
        rc_fn := tf; rc_inst := ti; rc_state := t|>
``;

val _ = report_statement "inl_reach_source_shape_at_with_taint"
``
  !retaint shape C vs stk PG G tn fn i s.
    inliner_shape_ok_at shape C /\ frame_reachable retaint vs C stk PG G tn fn i s ==>
    MEM fn (reachable_ctx C).ctx_functions /\ MEM i (fn_insts fn) /\
    o1_fn_shape_at shape (reachable_ctx C) fn /\ wf_function fn /\ fn_inst_wf fn /\
    fn_defs_reach_uses fn /\ fn_phis_cover_preds fn /\ opaque_use_ok fn /\
    inst_wf i /\ inst_shape_ok_at shape i
``;

val _ = report_statement "inl_reach_source_cursor_at_with_taint"
``
  !retaint shape C vs stk PG G tn fn i s.
    inliner_shape_ok_at shape C /\ o1_run_state_ok vs /\
    frame_reachable retaint vs C stk PG G tn fn i s ==>
    i.inst_opcode <> PHI /\
    !v. MEM (Var v) i.inst_operands ==> IS_SOME (lookup_var v s)
``;

val _ = report_statement "inline_site_reach_back_with_taint"
``
  !retaint D C C' vs reach callee site_id ist fns ist' lo.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    C' = C with ctx_functions := fns /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv_at retaint D C vs ist /\
    fixed_region_reserved lo C /\ inliner_guarded_access_at retaint lo C vs ==>
    (!tstk tPG tG ttn tfn ti t.
      inliner_checked_reachable_at retaint vs C' tstk tPG tG ttn tfn ti t /\
      inliner_headroom_at C' t /\ ~inliner_cut_safe_window tfn t ==>
      ?stk PG G tn fn inst s sites dyn clone_ids frame frames vmap.
        guarded_frame_reachable_at retaint vs C stk PG G tn fn inst s /\
        inliner_checked_reachable_at retaint vs C stk PG G tn fn inst s /\
        inliner_headroom_at C s /\
        (~cut_safe_decode_stop tG ttn tfn t ==> ~cut_safe_decode_stop G tn fn s) /\
        active_inst fn inst s /\ active_inst tfn ti t /\
        frame.if_fn = fn /\ frame.if_state = s /\
        frame.if_prov = G /\
        frame.if_tvar = tn.t_var /\ vmap = frame.if_var /\
        inl_R lo D tn sites dyn clone_ids (frame::frames) t /\
        s.vs_alloca_next <= t.vs_alloca_next /\
        ttn.t_stor SUBSET tn.t_stor /\ ttn.t_trans SUBSET tn.t_trans /\
        ttn.t_imm SUBSET tn.t_imm /\
        (~MEM ti.inst_opcode [ASSIGN; JMP; PHI] ==>
         inst.inst_opcode = ti.inst_opcode) /\
        (!u. MEM (Var u) ti.inst_operands /\ ti.inst_opcode <> ASSIGN ==>
          ?v. MEM (Var v) inst.inst_operands /\ vmap v = u /\
              op_taint ttn (Var u) SUBSET op_taint tn (Var v)) /\
        (~MEM ti.inst_opcode [ASSIGN; JMP; PHI; JNZ; DJMP] ==>
         ti.inst_operands =
           MAP (\op. case op of Var v => Var (vmap v) | _ => op)
               inst.inst_operands /\
         !op top.
           MEM op inst.inst_operands /\
           top = (case op of Var v => Var (vmap v) | _ => op) ==>
           op_taint ttn top SUBSET op_taint tn op /\
           (case op_prov G op of
              NONE => op_prov tG top = NONE
            | SOME (b0,z0) =>
                ?b1. op_prov tG top = SOME (b1,z0) /\
                     (case op_prov frame.if_occ op of
                        SOME id => FLOOKUP sites id = SOME (b0,b1,z0)
                      | NONE => FLOOKUP dyn (b0,z0) = SOME b1 \/ z0 = 0)) /\
           (op_prov G op = NONE /\ op_taint tn op = {} /\
            (!v. op = Var v ==> ~retpc_var fn v) ==>
            eval_operand top t = eval_operand op s)) /\
        (!u v b0 z0.
          MEM (Var u) inst.inst_operands /\ MEM (Var v) inst.inst_operands /\
          op_prov G (Var u) = SOME (b0,z0) /\ op_prov G (Var v) = SOME (b0,z0) /\
          0 < z0 /\ MEM ti.inst_opcode [LT; GT; EQ] ==>
          op_prov tG (Var (vmap u)) = op_prov tG (Var (vmap v))) /\
        (!writing tops off len.
          ~cut_safe_decode_stop tG ttn tfn t /\
          (~in_revert_forward tfn t \/ ~rfp_cut_safe_at tfn t) /\
          (if writing then mem_write_ops ti else mem_read_ops ti) = SOME tops /\
          MEM (off,len)
            ((if writing then source_memory_write_ranges else source_memory_read_ranges)
               ti t) /\ len <> 0 ==>
          ?ops base_off.
            (if writing then mem_write_ops inst else mem_read_ops inst) = SOME ops /\
            tops.iao_ofst = (case ops.iao_ofst of Var v => Var (vmap v) | op => op) /\
            MEM (base_off,len)
              ((if writing then source_memory_write_ranges else source_memory_read_ranges)
                 inst s) /\
            (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) /\
            (!j. j < len /\ off + j IN ttn.t_mem ==> base_off + j IN tn.t_mem) /\
            (case op_prov G ops.iao_ofst of
               NONE => op_prov tG tops.iao_ofst = NONE /\ off = base_off
             | SOME (b0,z0) =>
                 ?b1. op_prov tG tops.iao_ofst = SOME (b1,z0) /\
                      off + b0 = base_off + b1)) /\
        (!fuel t'.
          ti.inst_opcode <> INVOKE /\ step_inst fuel C' ti t = OK t' /\
          LENGTH t.vs_requests < LENGTH t'.vs_requests ==>
          ?fuel0 s'. inst.inst_opcode <> INVOKE /\
            step_inst fuel0 C inst s = OK s' /\
            LENGTH s.vs_requests < LENGTH s'.vs_requests)) /\
    (!t tt Rt. inliner_guarded_final_taint_at retaint vs C' t tt Rt ==>
      ?s tn R. inliner_guarded_final_taint_at retaint vs C s tn R /\
        s.vs_call_ctx.cc_address = t.vs_call_ctx.cc_address /\
        ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
        LENGTH s.vs_returndata = LENGTH t.vs_returndata /\
        (!i. i < LENGTH s.vs_returndata /\ i NOTIN R ==>
             EL i s.vs_returndata = EL i t.vs_returndata) /\
        tt.t_stor SUBSET tn.t_stor /\ tt.t_trans SUBSET tn.t_trans /\
        tt.t_imm SUBSET tn.t_imm /\ Rt SUBSET R)
``;

val _ = report_statement "inl_guarded_prefix_allocas_with_taint"
``
  !retaint vs C stk PG G tn fn i s lo.
    guarded_frame_reachable_at retaint vs C stk PG G tn fn i s /\
    o1_run_state_ok vs /\ fmp_free_ctx C /\ lo <= vs.vs_alloca_next ==>
    allocas_from lo s /\ (ctx_has_dalloca C ==> allocas_below_fmp s)
``;

val _ = report_statement "inline_site_checked_range_back_with_taint"
``
  !retaint reach callee site_id C ist fns ist' vs D lo tstk tPG tG ttn tfn ti t writing tops off len.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv_at retaint D C vs ist /\
    fixed_region_reserved lo C /\ inliner_guarded_access_at retaint lo C vs /\
    inliner_checked_reachable_at retaint vs (C with ctx_functions := fns)
      tstk tPG tG ttn tfn ti t /\
    inliner_headroom_at (C with ctx_functions := fns) t /\
    ~cut_safe_decode_stop tG ttn tfn t /\ ~inliner_cut_safe_window tfn t /\
    (~in_revert_forward tfn t \/ ~rfp_cut_safe_at tfn t) /\
    (if writing then mem_write_ops ti else mem_read_ops ti) = SOME tops /\
    MEM (off,len)
      ((if writing then source_memory_write_ranges else source_memory_read_ranges) ti t) /\
    len <> 0 /\ (lo < off + len \/ op_prov tG tops.iao_ofst <> NONE) ==>
    ?v b sz. tops.iao_ofst = Var v /\ FLOOKUP tG v = SOME (b,sz) /\
             b <= off /\ off + len <= b + sz
``;

val _ = report_statement "inline_site_comparison_back_with_taint"
``
  !retaint reach callee site_id C ist fns ist' vs D lo tstk tPG tG ttn tfn ti t.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv_at retaint D C vs ist /\
    fixed_region_reserved lo C /\ inliner_guarded_access_at retaint lo C vs /\
    inliner_checked_reachable_at retaint vs (C with ctx_functions := fns)
      tstk tPG tG ttn tfn ti t /\
    inliner_headroom_at (C with ctx_functions := fns) t /\
    ~cut_safe_decode_stop tG ttn tfn t /\ ~inliner_cut_safe_window tfn t /\
    (!ctx stk PG G tn fn inst s op b z.
       guarded_frame_reachable_at retaint vs ctx stk PG G tn fn inst s /\
       op_prov G op = SOME (b,z) ==> b + z < dimword (:256)) ==>
    !u w. (ti.inst_opcode = LT \/ ti.inst_opcode = GT \/ ti.inst_opcode = EQ) /\
          ti.inst_operands = [Var u; Var w] /\ (u IN FDOM tG \/ w IN FDOM tG) ==>
      ?c z x y. FLOOKUP tG u = SOME (c,z) /\ FLOOKUP tG w = SOME (c,z) /\
        0 < z /\ eval_operand (Var u) t = SOME x /\ eval_operand (Var w) t = SOME y /\
        c <= w2n x /\ w2n x <= c + z /\ c <= w2n y /\ w2n y <= c + z
``;

val _ = report_statement "inline_site_taint_outside_window_with_taint"
``
  !retaint reach callee site_id C ist fns ist' vs D lo tstk tPG tG ttn tfn ti t.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv_at retaint D C vs ist /\
    fixed_region_reserved lo C /\ inliner_guarded_access_at retaint lo C vs /\
    inliner_checked_reachable_at retaint vs (C with ctx_functions := fns)
      tstk tPG tG ttn tfn ti t /\
    inliner_headroom_at (C with ctx_functions := fns) t /\
    ~cut_safe_decode_stop tG ttn tfn t /\ ~inliner_cut_safe_window tfn t /\
    (!off len. MEM (off,len) (source_memory_read_ranges ti t) /\ len <> 0 ==>
       (~in_revert_forward tfn t \/ ~rfp_cut_safe_at tfn t) /\
       ?tops. mem_read_ops ti = SOME tops) ==>
    taint_ok tfn ttn ti t
``;

val _ = report_statement "inl_window_taint_while_at_with_taint"
``
  !retaint Q vs C stk PG G tn fn inst s shape.
    frame_reachable_while retaint Q vs C stk PG G tn fn inst s /\
    inliner_shape_ok_at shape C /\ inliner_cut_safe_window fn s /\
    (!stk' PG' G' tn' fn' inst' s'.
       frame_reachable_while retaint Q vs C stk' PG' G' tn' fn' inst' s' /\
       Q G' tn' fn' inst' s' /\ ~inliner_cut_safe_window fn' s' /\
       inst'.inst_opcode = RETURNDATACOPY ==>
       !op. MEM op inst'.inst_operands ==> op_taint tn' op = {}) ==>
    taint_ok fn tn inst s
``;

val _ = report_statement "inl_guarded_window_taint_with_taint"
``
  !retaint vs C stk PG G tn fn inst s.
    inliner_checked_reachable_at retaint vs C stk PG G tn fn inst s /\
    inliner_headroom_at C s /\ inliner_shape_ok C /\ inliner_cut_safe_window fn s /\
    (!stk' PG' G' tn' fn' inst' s'.
       inliner_checked_reachable_at retaint vs C stk' PG' G' tn' fn' inst' s' /\
       inliner_headroom_at C s' /\
       ~inliner_cut_safe_window fn' s' /\ inst'.inst_opcode = RETURNDATACOPY ==>
       !op. MEM op inst'.inst_operands ==> op_taint tn' op = {}) ==>
    taint_ok fn tn inst s
``;

val _ = report_statement "inline_site_guarded_access_with_taint"
``
  !retaint D C vs reach callee site_id ist fns ist' lo.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv_at retaint D C vs ist /\
    fixed_region_reserved lo C /\ inliner_guarded_access_at retaint lo C vs ==>
    inliner_guarded_access_at retaint lo (C with ctx_functions := fns) vs
``;

val _ = report_statement "inline_site_guarded_taint_transport_with_taint"
``
  !retaint D C vs reach callee site_id ist fns ist' lo.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv_at retaint D C vs ist /\
    fixed_region_reserved lo C /\ inliner_guarded_access_at retaint lo C vs ==>
    inliner_guarded_taint_at retaint D (C with ctx_functions := fns) vs
``;

val _ = report_statement "inline_site_guarded_inv_with_taint"
``
  !retaint D C vs reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv_at retaint D C vs ist ==>
    inliner_guarded_site_inv_at retaint D (C with ctx_functions := fns) vs ist'
``;

val _ = report_statement "guarded_site_frame_memory_ok_with_taint"
``
  !retaint vs C lo stk PG G tn fn inst s.
    o1_run_state_ok vs /\ inliner_shape_ok C /\ fmp_free_ctx C /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
      (reachable_ctx C).ctx_functions /\
    (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\ inliner_guarded_access_at retaint lo C vs /\
    guarded_frame_reachable_at retaint vs C stk PG G tn fn inst s ==>
    s.vs_alloca_next < dimword (:256) /\
    w2n s.vs_initial_fmp <= w2n s.vs_fmp /\
    (inliner_checked_reachable_at retaint vs C stk PG G tn fn inst s /\
     inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s ==>
     inst_mem_below_frontiers inst s \/ in_revert_forward fn s)
``;

val _ = report_statement "inl_boundary_affine_decoded_with_taint"
``
  !retaint mask f s G H tn i lo D sites dyn ids fs t fn vs C stk PG row_shape P fl B owners sp j HP.
    inl_frame_projection mask f s G H tn.t_var /\
    (!v. v IN mask ==> ~MEM (Var v) i.inst_operands) /\
    inl_R lo D tn sites dyn ids (f::fs) t /\ f.if_fn = fn /\
    frame_reachable retaint vs C stk PG G tn fn i s /\ EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
    occurrence_env_ok fl B owners H G /\
    taint_ok fn (tn with t_var := f.if_tvar) i s /\
    active_inst fn i s /\ opaque_use_ok fn /\ step_inst_base i s = OK sp /\
    inl_scalar_affine i.inst_opcode /\ inl_operands_mapped f.if_var i j ==>
    inl_scalar_decoded sites dyn f HP PG tn i j t
``;

val _ = report_statement "inl_reach_jump_phi_inputs_with_taint"
``
  !retaint C C' id ist ist' site f fs a i vs stk PG G staint tp target l tb.
    inl_site_layout C C' id ist ist' site /\
    inl_site_frame_position site f fs a /\
    active_inst f.if_fn i f.if_state /\
    EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
    frame_reachable retaint vs C stk PG G staint f.if_fn i f.if_state /\
    wf_function f.if_fn /\ fn_inst_wf f.if_fn /\ fn_defs_reach_uses f.if_fn /\
    (!bb j. MEM bb f.if_fn.fn_blocks /\ MEM j bb.bb_instructions /\ j.inst_opcode = PHI ==>
      EVERY (\op. !name. op = Label name ==> MEM name (fn_labels f.if_fn)) j.inst_operands) /\
    is_terminator i.inst_opcode /\ ~tp.vs_halted /\
    enters_block a.ia_fn tp target /\
    tp = jump_to ((if fs = [] then I else STRCAT site.site_prefix) l) a.ia_state /\
    lookup_block ((if fs = [] then I else STRCAT site.site_prefix) l) a.ia_fn.fn_blocks = SOME tb /\
    step_inst 0 C i f.if_state = OK (jump_to l f.if_state) ==>
    ?sb. lookup_block l f.if_fn.fn_blocks = SOME sb /\
      (fs = [] /\ f.if_fn = site.site_caller /\ l = site.site_block.bb_label ==>
        phi_prefix_length sb.bb_instructions <= site.site_index) /\
      LIST_REL (inl_reach_phi_selection (f with if_state := jump_to l f.if_state) tp)
        (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
        (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions)
``;

val _ = report_statement "cut_safe_decode_stop_down"
``
  !small large G fn s.
    taint_le $SUBSET small large /\ cut_safe_decode_stop G large fn s ==>
    cut_safe_decode_stop G small fn s
``;

val _ = report_statement "inliner_cut_safe_ptr_state_down"
``
  !lo C vs.
    (!stk PG G tn fn inst s.
       frame_reachable_while T (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
         vs C stk PG G tn fn inst s /\ ~cut_safe_decode_stop G tn fn s ==>
       ptr_state_ok lo G tn fn inst s) ==>
    (!stk PG G tn fn inst s.
       frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
         vs C stk PG G tn fn inst s /\ ~cut_safe_decode_stop G tn fn s ==>
       ptr_state_ok lo G tn fn inst s)
``;

val _ = report_statement "inliner_uncut_rfp_checked_down"
``
  !lo C vs.
    inliner_uncut_rfp_checked_at T lo C vs ==>
    inliner_uncut_rfp_checked_at F lo C vs
``;

val _ = report_statement "inliner_site_inv_f_from_taint"
``
  !retaint shape D C vs ist.
    inliner_site_inv_at_with_taint retaint shape D C vs ist ==>
    inliner_site_inv_at shape D C vs ist
``;

val _ = report_statement "src_inv_o2_entry_with_taint"
``
  !retaint D C vs P.
    src_inv_of retaint fn_ptr_ok D C vs /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn) /\
                no_ptr_eq P fn /\ no_ptr_eq P (reachable_fn fn) /\
                pre_fmp_syntax_ok (reachable_fn fn)) C.ctx_functions ==>
    src_inv_of retaint o2_ptr_ok D C vs /\
    EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\
                ptr_defs_ok P fn /\ ptr_defs_ok P (reachable_fn fn))
      C.ctx_functions
``;

val _ = report_statement "inliner_input_memory_ok_at_def"
  (concl (GEN_ALL inliner_input_memory_ok_at_def));

val _ = report_statement "o2_inliner_stage_inv_prune_with_taint"
``
  !retaint unit fcg D vs.
    fcg = fcg_analyze unit.cu_context /\
    ctx_wf (reachable_ctx unit.cu_context) /\
    wf_invoke_targets (reachable_ctx unit.cu_context) /\
    inliner_stage_inv_with_taint_at retaint ShapeO2 D unit.cu_context vs ==>
    inliner_stage_inv_with_taint_at retaint ShapeO2 D (prune_unit_fcg_unreachable unit fcg).cu_context vs
``;

val _ = report_statement "o2_walk_src_inv_from_lowering_with_taint"
``
  !retaint deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply fcg walk D vs.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\ unit_wf unit /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       PS_MapFunctions [CFP_Simple VP_DretDesugar];
       PS_InlineFunctions threshold;
       PS_DiscardAnalyses] unit (init_ir_supply unit) = SOME (pre,supply) /\
    fcg = fcg_analyze pre.cu_context /\
    walk = prune_unit_fcg_unreachable pre fcg /\
    dead_wf D /\ o1_run_state_ok vs /\
    raw_unit_memory_ok unit.cu_context vs /\
    ptr_discipline retaint (if deploy then imm_len_mods mods else 0) unit.cu_context vs /\
    taint_within retaint D unit.cu_context vs /\
    mem_inv dload_offset_ok unit.cu_context vs /\ mem_inv dload_headroom_ok unit.cu_context vs ==>
    src_inv_of retaint o2_ptr_ok D walk.cu_context vs
``;

(* The lowering certificate's conclusion, abstracted over its unit and entry state. *)
val _ = report_statement "o2_lowered_inliner_input_memory_at"
``\retaint (unit : compilation_unit) vs. inliner_input_memory_ok_at retaint unit.cu_context vs``;

val _ = report_statement "inl_scoped_site_checked_state_at"
``
  !shape vs C C' stk PG G tn fn i s id ist ist' site D lo.
    (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==>
       extend_decode_window_ok f b a m c r) /\
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C' stk PG G tn fn i s /\
    inl_site_layout C C' id ist ist' site /\ inliner_site_inv_at shape D C vs ist /\
    inliner_shape_ok_at shape C' /\ ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\
    ptr_discipline_of F (inliner_code_pred shape) lo C vs /\
    fixed_region_reserved lo C /\ inliner_uncut_rfp_checked lo C vs /\
    (!ks KP K kt kfn ki st.
      frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
        vs C ks KP K kt kfn ki st /\ ~cut_safe_decode_stop K kt kfn st ==>
      ptr_state_ok lo K kt kfn ki st) /\
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
    inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\ fmp_free_ctx C' /\
    (!fn inst st. raw_reachable vs C' fn inst st ==>
      inl_scoped_headroom_at (inl_restore_interior_at fn st) C' fn inst st) /\
    ~cut_safe_decode_stop G tn fn s ==>
    taint_ok fn tn i s /\
    !g. (~in_revert_forward g s ==> ~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
        access_ok lo G g i s
``;

val _ = report_statement "inl_scoped_inline_site_inv_with_taint"
``
  !retaint D C vs reach callee site_id ist fns ist' site.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns,ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\
    inliner_site_inv_at_with_taint retaint ShapeO2 D C vs ist /\
    inl_site_layout C (C with ctx_functions := fns) site_id ist ist' site /\
    (!f b a m c r. MEM f (reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
    inlined_frames_fit vs (C with ctx_functions := fns) /\
    inlined_dallocas_fit vs (C with ctx_functions := fns) /\
    (!fn inst st. raw_reachable vs (C with ctx_functions := fns) fn inst st ==>
       inl_scoped_headroom_at (inl_restore_interior_at fn st)
         (C with ctx_functions := fns) fn inst st) ==>
    inliner_site_inv_at_with_taint retaint ShapeO2 D (C with ctx_functions := fns) vs ist'
``;

(* Read the side certificate at the linked checkpoints and the terminal
   checkpoint. Neither the recorded histories nor their checked flag change. *)
val _ = report_statement "inl_splice_recorded_taint_side"
``
  \retaint vs C C' lo D explicit site start pre q root troot source target p tp links
    discarded annotations.
    joint_segment C start pre q /\
    inl_splice_recorded_path C C' site root troot source target p tp links /\
    LIST_REL
      (\(n,m) (s,t,w).
        ?sp tm sm dst.
          lower_budget_path F (D,lo,explicit,C) root (TAKE n source) sm sp /\
          lower_budget_path F (D,lo,explicit,C') troot (TAKE m target) tm dst /\
          sp.bp_fn = s.rc_fn /\ sp.bp_state = s.rc_state /\
          dst.bp_fn = t.rc_fn /\ dst.bp_state = t.rc_state /\
          LIST_REL (\cf cg. (cf with cf_tvar := FEMPTY) = (cg with cf_tvar := FEMPTY))
            sp.bp_stack s.rc_stack /\
          LIST_REL (\cf cg. (cf with cf_tvar := FEMPTY) = (cg with cf_tvar := FEMPTY))
            dst.bp_stack t.rc_stack /\
          frame_reachable retaint vs C s.rc_stack s.rc_params s.rc_prov
            s.rc_taint s.rc_fn s.rc_inst s.rc_state /\
          frame_reachable retaint vs C' t.rc_stack t.rc_params t.rc_prov
            t.rc_taint t.rc_fn t.rc_inst t.rc_state /\
          inl_reach_shared_taint s.rc_taint t.rc_taint /\
          inl_reach_mem_taint lo w.rw_sites w.rw_dyn s.rc_taint t.rc_taint /\
          w.rw_frame.if_fn = s.rc_fn /\
          inl_frame_projection (discarded w.rw_owner) w.rw_frame
            s.rc_state s.rc_prov w.rw_occ s.rc_taint.t_var /\
          w.rw_activation.ia_fn = t.rc_fn /\ w.rw_activation.ia_state = t.rc_state /\
          EVERY (\f. inl_reach_live_ghost (discarded f.if_owner) w.rw_sites w.rw_dyn
            f t.rc_prov t.rc_taint.t_var) (w.rw_frame::w.rw_coframes) /\
          inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
            (w.rw_frame::w.rw_coframes) t.rc_state /\
          inl_site_frame_position site w.rw_frame w.rw_coframes w.rw_activation /\
          (case w.rw_coframes of
           [] => inl_saved_activations_projected discarded vs C' lo D site
                   w.rw_sites w.rw_dyn w.rw_activation s.rc_stack w.rw_occ_stack w.rw_suspended
           | [g] => ?cf rest ofr other.
               s.rc_stack = cf::rest /\ w.rw_occ_stack = ofr::other /\
               inl_saved_frame_projected discarded g cf ofr /\
               inl_saved_activations_projected discarded vs C' lo D site
                 w.rw_sites w.rw_dyn w.rw_activation rest other w.rw_suspended
           | _ => F) /\
          LIST_REL (\(f,fs,a) cf.
            cf.cf_fn = a.ia_fn /\ cf.cf_inst = a.ia_inst /\ cf.cf_state = a.ia_state /\
            EVERY (\g. inl_reach_live_ghost (discarded g.if_owner)
              w.rw_sites w.rw_dyn g cf.cf_prov cf.cf_tvar) (f::fs))
            w.rw_suspended t.rc_stack)
      (links ++ [(LENGTH source,LENGTH target)]) annotations
``;

val _ = report_statement "function_inliner_scoped_pass_correct_at_legacy_guard"
``
  function_inliner_pass_correct_stmt_with_taint_at F ShapeO2 ==>
  function_inliner_pass_correct_stmt_at ShapeO2
``;
