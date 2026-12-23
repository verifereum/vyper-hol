Theory functionInlinerCalleeTaintStatements
Ancestors
  o2FunctionInlinerContract functionInlinerContract functionInlinerScopedGuard
  o2UnitShapeDefs o2PtrRow o2PtrRowBase o2StaticStageLift
  functionInlinerSiteRun functionInlinerSiteReachCalls functionInlinerSiteReachSync
  functionInlinerSiteGuard functionInlinerSiteInv functionInlinerScopedCountDefs
  functionInlinerSiteRel functionInlinerDefs functionInlinerDecodeHeadroom
  frameJointTransition o1LowerDloadOccurrence o1PassContract
  taintAgreeReadWindow ptrTaintMonotonicity ptrDiscipline contextCodegenRel venomInst venomState venomWf
  functionInlinerSiteScalarStep functionInlinerSiteReachBranch o1LowerDloadShared
  unitTransformDefs codegenRel fcgDefs callLayoutDefs decodeAbortDefs memLocDefs lowerDloadDefs
  frameFiniteJointDecoration functionInlinerSpliceHistory compileUnit vyperCompiler vyperTypeContract venomCompilerWf
  venomPipelineRunner irSupply immSectionDead unitMemInv
  memSafeRun ptrSafeRun functionInlinerScopedBoundaryReplay ptrDisciplineAgree
  finite_map pred_set words list

(* Statement-only scratch. The closed quotations introduce no assumptions
   into HOL and save no theorems. *)
fun report_statement name tm =
  case free_vars tm of
    [] => (print (name ^ " (0 free variables)\n");
           print (PP.pp_to_string 78 (Parse.pp_term_without_overloads_on [name]) tm);
           print "\n")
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

(* The first ShapeO2 path uses the O2 code predicate in the memory
   certificate. The two reachability clauses are the existing ones. *)
Overload inliner_o2_input_memory_ok_at[local] =
  ``\retaint C vs.
    (?lo. fixed_region_reserved lo C /\ ptr_discipline_of retaint o2_ptr_ok lo C vs /\
      !stk PG G tn fn inst s.
        frame_reachable_while retaint (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
          vs C stk PG G tn fn inst s ==>
        (ptr_state_ok lo G tn fn inst s \/ cut_safe_decode_stop G tn fn s) /\
        allocas_from lo s /\ (ctx_has_dalloca C ==> allocas_below_fmp s)) /\
    mem_inv (\ctx fn inst s.
      inst_mem_below_frontiers inst s \/ in_revert_forward fn s \/
      cut_safe_decode_read_at fn inst s) C vs``

fun report_at_f name tm =
  let val (mode, body) = dest_forall tm
  in report_statement name (subst [mode |-> boolSyntax.F] body)
  end

val _ = report_statement "inliner_o2_input_memory_ok_at"
``inliner_o2_input_memory_ok_at``;

val _ = report_statement "inliner_o2_input_memory_ok_at_F"
``\C vs. inliner_o2_input_memory_ok_at F C vs``;

val inliner_o2_pass_inputs =
``
    o1_run_state_ok vs /\ dead_wf D /\
    inliner_stage_inv_at ShapeO2 D C vs /\ inliner_scoped_input_guard C /\
    inlined_allocas_fit vs C' /\ inlined_dallocas_fit vs C' /\
    inliner_o2_input_memory_ok_at F C vs /\
    mem_inv (\ctx fn inst s.
      s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
      (ctx_has_dalloca ctx ==> w2n s.vs_fmp < 2 ** 254)) C' vs
``;

val _ = report_statement "function_inliner_scoped_pass_correct_F"
``
  !D C C' vs threshold.
    C' = function_inliner_ctx threshold C /\ ^inliner_o2_pass_inputs ==>
    ctx_sim D C C' vs vs /\ inliner_stage_inv_at ShapeO2 D C' vs
``;

val _ = report_statement "function_inliner_stage_contract_ShapeO2_F"
``
  !D C vs threshold.
    let C' = function_inliner_ctx threshold C in
    ^inliner_o2_pass_inputs ==>
    ctx_sim D C C' vs vs /\ inliner_stage_inv_at ShapeO2 D C' vs
``;

val _ = report_statement "function_inliner_static_shadow_carry_F"
``
  !s D C threshold.
    o1_run_state_ok s /\ dead_wf D /\
    inliner_stage_inv_at ShapeO2 D C s /\ inliner_scoped_input_guard C /\
    inlined_allocas_fit s (function_inliner_ctx threshold C) /\
    inlined_dallocas_fit s (function_inliner_ctx threshold C) /\
    inliner_o2_input_memory_ok_at F C s /\
    mem_inv (\ctx fn inst t.
      t.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
      (ctx_has_dalloca ctx ==> w2n t.vs_fmp < 2 ** 254))
      (function_inliner_ctx threshold C) s ==>
    static_shadow_carry C s (function_inliner_ctx threshold C) s
``;

val _ = report_statement "inliner_input_memory_ok_at_def"
  (concl (GEN_ALL inliner_input_memory_ok_at_def));

val o2_inliner_stage_inv_prune_with_taint =
``
  !retaint unit fcg D vs.
    fcg = fcg_analyze unit.cu_context /\
    ctx_wf (reachable_ctx unit.cu_context) /\
    wf_invoke_targets (reachable_ctx unit.cu_context) /\
    inliner_stage_inv_with_taint_at retaint ShapeO2 D unit.cu_context vs ==>
    inliner_stage_inv_with_taint_at retaint ShapeO2 D (prune_unit_fcg_unreachable unit fcg).cu_context vs
``;

val _ = report_statement "o2_inliner_stage_inv_prune_with_taint" o2_inliner_stage_inv_prune_with_taint;
val _ = report_at_f "o2_inliner_stage_inv_prune_F" o2_inliner_stage_inv_prune_with_taint;

val lowering_premises = ``
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\ unit_wf unit``;

val lowering_lo = ``if deploy then imm_len_mods mods else 0``;

val _ = report_statement "o2_inliner_stage_inv_input_F"
``
  !u3 D vs P W.
    inliner_shape_ok_at ShapeO2 u3.cu_context /\
    EVERY fn_defs_reach_uses u3.cu_context.ctx_functions /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\
                ptr_defs_ok P fn /\ ptr_defs_ok P (reachable_fn fn))
      u3.cu_context.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx u3.cu_context) /\
    src_inv_of F o2_ptr_ok D u3.cu_context vs ==>
    inliner_stage_inv_at ShapeO2 D u3.cu_context vs
``;

val o2_walk_src_inv_from_lowering_with_taint =
``
  !retaint deploy mods exps rp runtime_bc unit layouts addr art threshold
    u1 s1 u2 s2 u3 s3 u4 s4 pre supply fcg walk D vs.
    ^lowering_premises /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) /\
    run_pipeline_stage rp
      (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
      u1 s1 = SOME (u2,s2) /\
    u2.cu_context = u1.cu_context /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar])
      u2 s2 = SOME (u3,s3) /\
    run_pipeline_stage rp (PS_InlineFunctions threshold) u3 s3 = SOME (u4,s4) /\
    run_pipeline_stage rp PS_DiscardAnalyses u4 s4 = SOME (pre,supply) /\
    fcg = fcg_analyze pre.cu_context /\
    walk = prune_unit_fcg_unreachable pre fcg /\
    dead_wf D /\ o1_run_state_ok vs /\
    raw_unit_memory_ok unit.cu_context vs /\
    ptr_discipline retaint ^lowering_lo unit.cu_context vs /\
    taint_within retaint D unit.cu_context vs /\
    mem_inv dload_offset_ok unit.cu_context vs /\ mem_inv dload_headroom_ok unit.cu_context vs /\
    inliner_scoped_input_guard u3.cu_context /\
    inliner_o2_input_memory_ok_at retaint u3.cu_context vs /\
    inlined_allocas_fit vs u4.cu_context /\ inlined_dallocas_fit vs u4.cu_context /\
    mem_inv (\ctx fn inst s.
      s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
      (ctx_has_dalloca ctx ==> w2n s.vs_fmp < 2 ** 254)) u4.cu_context vs /\
    (!fn inst s. raw_reachable vs u4.cu_context fn inst s ==>
      inl_scoped_headroom_at (inl_restore_interior_at fn s) u4.cu_context fn inst s) ==>
    src_inv_of retaint o2_ptr_ok D walk.cu_context vs
``;

val _ = report_statement "o2_walk_src_inv_from_lowering_with_taint" o2_walk_src_inv_from_lowering_with_taint;
val _ = report_at_f "o2_walk_src_inv_from_lowering_F" o2_walk_src_inv_from_lowering_with_taint;

val o2_lowered_inliner_input_memory_at =
``
  !retaint deploy mods exps rp runtime_bc unit layouts addr art name fn lbl vs D.
    ^lowering_premises /\
    name = (if deploy then "__deploy" else "__entry") /\
    vs.vs_alloca_next = ^lowering_lo /\ w2n vs.vs_initial_fmp <= w2n vs.vs_fmp /\
    code_layout_valid vs /\
    (ctx_has_dalloca unit.cu_context ==>
     ^lowering_lo + unit_alloca_budget unit.cu_context +
       32 * ctx_dload_count unit.cu_context <= w2n vs.vs_initial_fmp) /\
    lookup_function name unit.cu_context.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl /\
    (!fuel. mem_safe_blocks fuel unit.cu_context fn
       (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) /\
    (!fuel. ptr_safe_blocks retaint D ^lowering_lo fuel unit.cu_context fn [] FEMPTY
       entry_taint (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) ==>
    inliner_o2_input_memory_ok_at retaint unit.cu_context vs
``;

val _ = report_statement "o2_lowered_inliner_input_memory_at" o2_lowered_inliner_input_memory_at;
val _ = report_at_f "o2_lowered_inliner_input_memory_at_F" o2_lowered_inliner_input_memory_at;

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

val inl_scoped_inline_site_inv_with_taint =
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

val _ = report_statement "inl_scoped_inline_site_inv_with_taint" inl_scoped_inline_site_inv_with_taint;
val _ = report_at_f "inl_scoped_inline_site_inv_at_F" inl_scoped_inline_site_inv_with_taint;

val _ = report_statement "function_inliner_scoped_pass_correct_at_legacy_guard"
``
  function_inliner_pass_correct_stmt_with_taint_at F ShapeO2 ==>
  function_inliner_pass_correct_stmt_at ShapeO2
``;

(* The chosen mode decorates the original configurations. Only the taint
   and the saved variable-taint fields may differ from the recording. *)
Overload inl_scoped_mode_cursor[local] =
  ``\q (c : inl_reach_cursor).
    case q of JointConfig stk PG G tn fn i s oms om hs h =>
      c.rc_params = PG /\ c.rc_prov = G /\ c.rc_fn = fn /\
      c.rc_inst = i /\ c.rc_state = s /\
      LIST_REL (\f g. (f with cf_tvar := FEMPTY) = (g with cf_tvar := FEMPTY))
        stk c.rc_stack``

Overload inl_scoped_mode_update[local] =
  ``\retaint ev (c : inl_reach_cursor) (d : inl_reach_cursor).
    case ev of
      NONE =>
        d.rc_stack =
          <| cf_fn := c.rc_fn; cf_inst := c.rc_inst; cf_state := c.rc_state;
             cf_params := c.rc_params; cf_prov := c.rc_prov;
             cf_tvar := c.rc_taint.t_var |> :: c.rc_stack /\
        d.rc_taint = callee_entry_taint retaint c.rc_prov c.rc_taint d.rc_fn c.rc_inst
    | SOME (OriginOrdinary fuel post) =>
        d.rc_stack = c.rc_stack /\
        d.rc_taint = mode_step_taint retaint c.rc_inst c.rc_state post c.rc_taint
    | SOME (OriginBlock fuel post) =>
        d.rc_stack = c.rc_stack /\ d.rc_taint = entry_taint_vars c.rc_fn post c.rc_taint
    | SOME (OriginResume fuel fn i s ret send post) =>
        (?f rest. c.rc_stack = f::rest /\ d.rc_stack = rest /\
          d.rc_taint = c.rc_taint with t_var :=
            DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
    | _ => F``

Overload inl_scoped_cut_ordinary[local] =
  ``\(c : inl_reach_cursor).
    ~cut_safe_decode_stop c.rc_prov c.rc_taint c.rc_fn c.rc_state /\
    ~inliner_cut_safe_window c.rc_fn c.rc_state /\
    ~in_revert_forward c.rc_fn c.rc_state``

Overload inl_scoped_step_checks[local] =
  ``\pending vs C G tn fn i s.
    inliner_allocation_fits vs C i s /\
    inl_scoped_headroom_at (pending fn s) C fn i s /\ ~cut_safe_decode_stop G tn fn s``

Overload inl_scoped_checked_reachable_at[local] =
  ``\retaint pending vs C stk PG G tn fn i s.
    vs.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
    frame_reachable_while retaint (inl_scoped_step_checks pending vs C) vs C stk PG G tn fn i s``

Overload inl_scoped_cursor_reachable[local] =
  ``\retaint pending vs C (c : inl_reach_cursor).
    inl_scoped_checked_reachable_at retaint pending vs C c.rc_stack
      c.rc_params c.rc_prov c.rc_taint c.rc_fn c.rc_inst c.rc_state``

val _ = report_statement "inl_scoped_checked_reachable_at"
``inl_scoped_checked_reachable_at``;

val _ = report_statement "inl_scoped_checked_reachable_at_F"
``
  !pending vs C stk PG G tn fn i s.
    inl_scoped_checked_reachable_at F pending vs C stk PG G tn fn i s <=>
    inl_scoped_checked_reachable pending vs C stk PG G tn fn i s
``;

Overload inl_scoped_mode_segment[local] =
  ``\retaint C q path qc cursors.
    joint_segment C q path qc /\
    LIST_REL inl_scoped_mode_cursor (q::MAP SND path) cursors /\
    (!k. k < LENGTH path ==>
       inl_scoped_mode_update retaint (FST (EL k path)) (EL k cursors) (EL (SUC k) cursors))``

val _ = report_statement "inl_scoped_checked_prefix_at"
``
  !retaint pending vs C q path qc cursors first.
    inl_scoped_mode_segment retaint C q path qc (first::cursors) /\
    inl_scoped_cursor_reachable retaint pending vs C first /\
    (!k. k < LENGTH path ==>
      inl_scoped_cut_ordinary (EL k (first::cursors)) /\
      (\c. inl_scoped_step_checks pending vs C
           c.rc_prov c.rc_taint c.rc_fn c.rc_inst c.rc_state) (EL k (first::cursors))) ==>
    inl_scoped_cursor_reachable retaint pending vs C (LAST (first::cursors))
``;

val _ = report_statement "inl_scoped_checked_reachable_from_fits_at"
``
  !retaint pending vs C stk PG G tn fn i s.
    EVERY wf_function C.ctx_functions /\ inlined_frames_fit vs C /\
    inlined_dallocas_fit vs C /\
    mem_inv (\ctx f i s. inl_scoped_headroom_at (pending f s) ctx f i s) C vs /\
    frame_reachable_while retaint (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
      vs C stk PG G tn fn i s ==>
    inl_scoped_checked_reachable_at retaint pending vs C stk PG G tn fn i s /\
    inl_scoped_headroom_at (pending fn s) C fn i s
``;

Overload inl_boundary_scoped_access_at[local] =
  ``\retaint vs C lo D.
    !c. inl_scoped_cursor_reachable retaint inl_restore_interior_at vs C c /\
      inl_scoped_headroom_at (inl_restore_interior_at c.rc_fn c.rc_state)
        C c.rc_fn c.rc_inst c.rc_state /\ inl_scoped_cut_ordinary c ==>
      access_ok lo c.rc_prov c.rc_fn c.rc_inst c.rc_state /\
      taint_ok c.rc_fn c.rc_taint c.rc_inst c.rc_state /\
      (~rfp_cut_safe_at c.rc_fn c.rc_state ==>
         access_ok lo c.rc_prov (c.rc_fn with fn_blocks := []) c.rc_inst c.rc_state) /\
      (!fuel post. active_inst c.rc_fn c.rc_inst c.rc_state /\
         c.rc_inst.inst_opcode <> INVOKE /\ step_inst fuel C c.rc_inst c.rc_state = OK post ==>
         inl_effect_request_scope D c.rc_taint c.rc_state (OK post))``

Overload inliner_scoped_site_inv_with_taint_at[local] =
  ``\retaint shape lo D C vs ist.
    inliner_shape_ok_at shape C /\ reserved_intervals_wf C.ctx_global_reserved /\
    EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\ fmp_free_ctx C /\
    fixed_region_reserved lo C /\ lo <= vs.vs_alloca_next /\ inliner_ptr_row_at shape C /\
    EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
    EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256)) (reachable_ctx C).ctx_functions /\
    inliner_site_fresh C ist /\ inl_boundary_scoped_access_at retaint vs C lo D /\
    (!c. inl_scoped_cursor_reachable retaint inl_restore_interior_at vs C c /\
      inl_scoped_headroom_at (inl_restore_interior_at c.rc_fn c.rc_state) C
        c.rc_fn c.rc_inst c.rc_state /\ inl_scoped_cut_ordinary c ==>
      dload_offset_ok C c.rc_fn c.rc_inst c.rc_state /\
      inl_halt_taint_at D c.rc_taint c.rc_inst c.rc_state)``

val _ = report_statement "inliner_site_inv_scoped_with_taint_at"
``
  !retaint shape D C vs ist.
    inliner_site_inv_at_with_taint retaint shape D C vs ist ==>
    ?lo. inliner_scoped_site_inv_with_taint_at retaint shape lo D C vs ist
``;

val _ = report_statement "inl_scoped_checked_ordinary_access_at"
``
  !retaint pending vs C stk PG G tn fn i s lo.
    (!stk PG G tn fn i s.
       frame_reachable_while retaint (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
         vs C stk PG G tn fn i s /\ ~cut_safe_decode_stop G tn fn s ==>
       ptr_state_ok lo G tn fn i s) /\
    inliner_uncut_rfp_checked_at retaint lo C vs /\
    inl_scoped_checked_reachable_at retaint pending vs C stk PG G tn fn i s /\
    ~cut_safe_decode_stop G tn fn s /\ ~rfp_cut_safe_at fn s ==>
    access_ok lo G (fn with fn_blocks := []) i s /\ taint_ok fn tn i s
``;

val _ = report_statement "inl_boundary_scoped_source_initial_at"
``
  !retaint vs C start c.
    joint_initial vs C start /\ inl_scoped_mode_cursor start c /\
    c.rc_stack = [] /\ c.rc_taint = entry_taint /\
    vs.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) ==>
    inl_scoped_cursor_reachable retaint inl_restore_interior_at vs C c
``;

val _ = report_statement "inl_boundary_scoped_source_step_at"
``
  !retaint vs C q ev q' c d.
    inl_scoped_cursor_reachable retaint inl_restore_interior_at vs C c /\
    joint_transition C q ev q' /\ inl_scoped_mode_cursor q c /\
    inl_scoped_mode_cursor q' d /\ inl_scoped_mode_update retaint ev c d /\
    inl_scoped_cut_ordinary c /\
    inl_scoped_step_checks inl_restore_interior_at vs C
      c.rc_prov c.rc_taint c.rc_fn c.rc_inst c.rc_state ==>
    inl_scoped_cursor_reachable retaint inl_restore_interior_at vs C d
``;

val _ = report_statement "inl_first_cut_saved_call_taint_at"
``
  !retaint Q vs C stk PG G tn fn i s.
    frame_reachable_while retaint Q vs C stk PG G tn fn i s /\
    (!ks KP K kt kfn ki st.
      frame_reachable_while retaint Q vs C ks KP K kt kfn ki st /\ Q K kt kfn ki st ==>
      taint_ok kfn kt ki st) ==>
    inl_boundary_saved_taint stk
``;

Overload inl_scoped_source_checks_at[local] =
  ``\lo D C (c : inl_reach_cursor).
    access_ok lo c.rc_prov c.rc_fn c.rc_inst c.rc_state /\
    taint_ok c.rc_fn c.rc_taint c.rc_inst c.rc_state /\
    (~rfp_cut_safe_at c.rc_fn c.rc_state ==>
      access_ok lo c.rc_prov (c.rc_fn with fn_blocks := []) c.rc_inst c.rc_state) /\
    inl_boundary_saved_taint c.rc_stack /\
    (ctx_has_dalloca C ==> allocas_below_fmp c.rc_state) /\
    (!fuel post. active_inst c.rc_fn c.rc_inst c.rc_state /\ c.rc_inst.inst_opcode <> INVOKE /\
      step_inst fuel C c.rc_inst c.rc_state = OK post ==>
      inl_effect_request_scope D c.rc_taint c.rc_state (OK post))``

val _ = report_statement "inl_boundary_scoped_source_checks_at"
``
  !retaint vs C lo D c.
    o1_run_state_ok vs /\ fmp_free_ctx C /\ inl_boundary_scoped_access_at retaint vs C lo D /\
    inl_scoped_cursor_reachable retaint inl_restore_interior_at vs C c /\
    inl_scoped_headroom_at (inl_restore_interior_at c.rc_fn c.rc_state) C
      c.rc_fn c.rc_inst c.rc_state /\ inl_scoped_cut_ordinary c /\
    inl_boundary_saved_taint c.rc_stack ==>
    inl_scoped_source_checks_at lo D C c
``;

val _ = report_statement "inl_boundary_scoped_source_advance_at"
``
  !retaint vs C C' lo D q ev q' c d t.
    o1_run_state_ok vs /\ fmp_free_ctx C /\ inl_boundary_scoped_access_at retaint vs C lo D /\
    inl_scoped_cursor_reachable retaint inl_restore_interior_at vs C c /\
    joint_transition C q ev q' /\ inl_scoped_mode_cursor q c /\
    inl_scoped_mode_cursor q' d /\ inl_scoped_mode_update retaint ev c d /\
    inl_scoped_cut_ordinary c /\ inl_scoped_cut_ordinary t /\
    inl_boundary_saved_taint c.rc_stack /\
    inl_scoped_headroom_at (inl_restore_interior_at t.rc_fn t.rc_state) C'
      t.rc_fn t.rc_inst t.rc_state /\
    (inl_scoped_headroom_at (inl_restore_interior_at t.rc_fn t.rc_state) C'
       t.rc_fn t.rc_inst t.rc_state ==>
     inl_scoped_headroom_at (inl_restore_interior_at c.rc_fn c.rc_state) C
       c.rc_fn c.rc_inst c.rc_state /\
     inliner_allocation_fits vs C c.rc_inst c.rc_state) ==>
    inl_scoped_source_checks_at lo D C c /\
    inl_scoped_cursor_reachable retaint inl_restore_interior_at vs C d
``;

(* The original path supplies the raw positions. Each linked pair keeps its
   projected allocation map and gains two chosen-mode cursor witnesses. *)
Overload inl_scoped_budget_cursor[local] =
  ``\p (c : inl_reach_cursor).
    p.bp_params = c.rc_params /\ p.bp_prov = c.rc_prov /\
    p.bp_fn = c.rc_fn /\ p.bp_state = c.rc_state /\
    LIST_REL (\f g. (f with cf_tvar := FEMPTY) = (g with cf_tvar := FEMPTY))
      p.bp_stack c.rc_stack``

Overload inl_splice_taint_point[local] =
  ``\retaint vs C C' lo D site discarded p tp
      (s : inl_reach_cursor) (t : inl_reach_cursor) (w : inl_reach_witness).
    inl_scoped_budget_cursor p s /\ inl_scoped_budget_cursor tp t /\
    frame_reachable retaint vs C s.rc_stack s.rc_params s.rc_prov
      s.rc_taint s.rc_fn s.rc_inst s.rc_state /\
    frame_reachable retaint vs C' t.rc_stack t.rc_params t.rc_prov
      t.rc_taint t.rc_fn t.rc_inst t.rc_state /\
    (?f fs suspended.
      inl_site_boundary_projected discarded vs C C' lo D site
        (JointConfig p.bp_stack p.bp_params p.bp_prov p.bp_taint
          p.bp_fn s.rc_inst p.bp_state [] FEMPTY [] [])
        w.rw_next w.rw_owner w.rw_occ_stack w.rw_births w.rw_occ_params w.rw_occ
        f fs w.rw_activation suspended w.rw_sites w.rw_dyn /\
      (f with if_tvar := FEMPTY) = (w.rw_frame with if_tvar := FEMPTY) /\
      LIST_REL (\g h. (g with if_tvar := FEMPTY) = (h with if_tvar := FEMPTY))
        fs w.rw_coframes /\
      LIST_REL
        (\(f,fs,a) (g,gs,b).
          a = b /\ (f with if_tvar := FEMPTY) = (g with if_tvar := FEMPTY) /\
          LIST_REL (\h k. (h with if_tvar := FEMPTY) = (k with if_tvar := FEMPTY)) fs gs)
        suspended w.rw_suspended) /\
    occurrence_annotation_ok (dyn_floor C vs)
      w.rw_next w.rw_owner w.rw_occ_stack w.rw_births w.rw_occ_params w.rw_occ
      s.rc_stack s.rc_params s.rc_prov s.rc_state /\
    w.rw_frame.if_fn = s.rc_fn /\ w.rw_frame.if_owner = w.rw_owner /\
    inl_frame_projection (discarded w.rw_owner) w.rw_frame
      s.rc_state s.rc_prov w.rw_occ s.rc_taint.t_var /\
    w.rw_activation.ia_fn = t.rc_fn /\ w.rw_activation.ia_inst = t.rc_inst /\
    w.rw_activation.ia_state = t.rc_state /\
    inl_at_activation vs C' w.rw_activation /\
    inl_site_frame_position site w.rw_frame w.rw_coframes w.rw_activation /\
    inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
      (w.rw_frame::w.rw_coframes) t.rc_state /\
    EVERY (\f. inl_available f.if_var f.if_state t.rc_state) (w.rw_frame::w.rw_coframes) /\
    ld_joint_erasure w.rw_sites w.rw_births /\
    ld_joint_geometry w.rw_sites FEMPTY lo (w.rw_owner::MAP (\f. f.of_owner) w.rw_occ_stack) /\
    (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo w.rw_sites FEMPTY) /\
    inl_dynamic_geometry (dyn_floor C vs) w.rw_dyn s.rc_state t.rc_state /\
    EVERY (\f. inl_reach_live_ghost (discarded f.if_owner) w.rw_sites w.rw_dyn
      f t.rc_prov t.rc_taint.t_var) (w.rw_frame::w.rw_coframes) /\
    inl_reach_shared_taint s.rc_taint t.rc_taint /\
    inl_reach_mem_taint lo w.rw_sites w.rw_dyn s.rc_taint t.rc_taint /\
    (case w.rw_coframes of
       [] =>
         inl_param_values w.rw_sites w.rw_dyn (w2n t.rc_state.vs_fmp)
           w.rw_occ_params s.rc_params s.rc_state.vs_params t.rc_state.vs_params /\
         inl_reach_param_ghost w.rw_sites w.rw_dyn w.rw_occ_params s.rc_params t.rc_params /\
         inl_saved_activations_projected discarded vs C' lo D site
           w.rw_sites w.rw_dyn w.rw_activation s.rc_stack w.rw_occ_stack w.rw_suspended
     | [g] => ?cf rest ofr other.
         s.rc_stack = cf::rest /\ w.rw_occ_stack = ofr::other /\
         inl_saved_frame_projected discarded g cf ofr /\
         inl_param_values w.rw_sites w.rw_dyn (w2n t.rc_state.vs_fmp)
           ofr.of_params cf.cf_params g.if_state.vs_params t.rc_state.vs_params /\
         inl_reach_param_ghost w.rw_sites w.rw_dyn ofr.of_params cf.cf_params t.rc_params /\
         inl_saved_activations_projected discarded vs C' lo D site
           w.rw_sites w.rw_dyn w.rw_activation rest other w.rw_suspended
     | _ => F) /\
    LIST_REL (\(f,fs,a) cf.
      cf.cf_fn = a.ia_fn /\ cf.cf_inst = a.ia_inst /\ cf.cf_state = a.ia_state /\
      EVERY (\g. inl_reach_live_ghost (discarded g.if_owner)
        w.rw_sites w.rw_dyn g cf.cf_prov cf.cf_tvar) (f::fs))
      w.rw_suspended t.rc_stack``

Overload inl_splice_taint_link[local] =
  ``\retaint vs C C' lo D explicit site root troot source target (n,m) (discarded,s,t,w).
    ?p tp marks tmarks.
      lower_budget_path F (D,lo,explicit,C) root (TAKE n source) marks p /\
      lower_budget_path F (D,lo,explicit,C') troot (TAKE m target) tmarks tp /\
      inl_splice_taint_point retaint vs C C' lo D site discarded p tp s t w``

Overload inl_splice_recorded_taint_side[local] =
  ``\retaint vs C C' lo D explicit site root troot source target p tp links annotations.
    lower_budget_entry_point vs C root /\ lower_budget_entry_point vs C' troot /\
    inl_splice_recorded_path C C' site root troot source target p tp links /\
    LIST_REL (inl_splice_taint_link retaint vs C C' lo D explicit site root troot
      source target) (links ++ [(LENGTH source,LENGTH target)]) annotations``

val _ = report_statement "inl_splice_taint_point"
``inl_splice_taint_point``;

val _ = report_statement "inl_splice_taint_link"
``inl_splice_taint_link``;

val _ = report_statement "inl_splice_recorded_taint_side"
``inl_splice_recorded_taint_side``;

(* Push and pop consume the paired prefix and its unchanged allocation
   maps. The retained call's operand-layout evidence is supplied separately. *)
val _ = report_statement "inl_splice_recorded_taint_push_at"
``
  !retaint vs C C' lo D site discarded p tp q tq s t w s' t'
    e te qsrc qsrc' ren.
    inl_splice_taint_point retaint vs C C' lo D site discarded p tp s t w /\
    (case e of BudgetCall n ep i fn cs eq => ep = p /\ eq = q | _ => F) /\
    inl_scoped_budget_cursor q s' /\ inl_scoped_budget_cursor tq t' /\
    joint_transition C qsrc NONE qsrc' /\
    inl_scoped_mode_cursor qsrc s /\ inl_scoped_mode_cursor qsrc' s' /\
    inl_scoped_mode_update retaint NONE s s' /\
    (case te of
       BudgetCall n ep j fn cs eq =>
         ep = tp /\ eq = tq /\ t.rc_inst = j /\
         t'.rc_taint = callee_entry_taint retaint t.rc_prov t.rc_taint t'.rc_fn j /\
         invoke_memory_return_buffer_operand t'.rc_fn j =
           OPTION_MAP (inl_map_operand ren)
             (invoke_memory_return_buffer_operand s'.rc_fn s.rc_inst) /\
         (!op. invoke_memory_return_buffer_operand s'.rc_fn s.rc_inst = SOME op ==>
           ?H. inl_reach_prov w.rw_sites w.rw_dyn (op_prov H op) (op_prov s.rc_prov op)
             (op_prov t.rc_prov (inl_map_operand ren op)))
     | BudgetStep n ep j fuel res eq =>
         ep = tp /\ eq = tq /\ j.inst_opcode = JMP /\
         t'.rc_taint.t_mem = t.rc_taint.t_mem
     | _ => F) ==>
    inl_reach_mem_taint lo w.rw_sites w.rw_dyn s'.rc_taint t'.rc_taint
``;

val _ = report_statement "inl_splice_recorded_taint_pop_at"
``
  !retaint vs C C' lo D site discarded p tp q tq s t w s' t'
    e te extra qsrc qsrc' fuel fn i ret send post.
    inl_splice_taint_point retaint vs C C' lo D site discarded p tp s t w /\
    (case e of BudgetReturn n ep j f r s0 b eq => ep = p /\ eq = q | _ => F) /\
    (case te of
       BudgetReturn n ep j f r s0 b eq => ep = tp /\ eq = tq /\ extra = []
     | BudgetStep n ep j k res eq => ep = tp /\
         EVERY (\ev. case ev of
           BudgetStep n pre j fuel res next => MEM j.inst_opcode [ASSIGN; JMP]
         | _ => F) (te::extra)
     | _ => F) /\
    inl_scoped_budget_cursor q s' /\ inl_scoped_budget_cursor tq t' /\
    joint_transition C qsrc (SOME (OriginResume fuel fn i s.rc_state ret send post)) qsrc' /\
    inl_scoped_mode_cursor qsrc s /\ inl_scoped_mode_cursor qsrc' s' /\
    inl_scoped_mode_update retaint (SOME (OriginResume fuel fn i s.rc_state ret send post)) s s' /\
    t'.rc_taint.t_mem = t.rc_taint.t_mem ==>
    inl_reach_mem_taint lo w.rw_sites w.rw_dyn s'.rc_taint t'.rc_taint
``;

Overload inl_splice_target_annotations[local] =
  ``\target_cursor links annotations.
    LIST_REL (\(n,m) (discarded,s,t,w). t = target_cursor m) links annotations``

val _ = report_statement "inl_splice_recorded_taint_side_ind_at"
``
  !retaint vs C C' lo D explicit site root troot source target p tp links target_cursor.
    lower_budget_entry_point vs C root /\ lower_budget_entry_point vs C' troot /\
    inl_splice_recorded_path C C' site root troot source target p tp links /\
    (?discarded s w. inl_splice_taint_point retaint vs C C' lo D site discarded
       root troot s (target_cursor 0) w) /\
    (!h th q tq ls e tail next tnext annotations.
      LENGTH th < LENGTH target /\
      inl_splice_recorded_taint_side retaint vs C C' lo D explicit site
        root troot h th q tq ls annotations /\
      inl_splice_target_annotations target_cursor (ls ++ [(LENGTH h,LENGTH th)]) annotations /\
      inl_splice_recorded_path C C' site root troot (h ++ [e]) (th ++ tail) next tnext
        (ls ++ [(LENGTH h,LENGTH th)]) ==>
      ?discarded s w. inl_splice_taint_point retaint vs C C' lo D site discarded
        next tnext s (target_cursor (LENGTH (th ++ tail))) w) ==>
    ?annotations.
      inl_splice_recorded_taint_side retaint vs C C' lo D explicit site
        root troot source target p tp links annotations /\
      inl_splice_target_annotations target_cursor
        (links ++ [(LENGTH source,LENGTH target)]) annotations
``;

(* The endpoint is selected by the recorded link and its chosen target
   cursor. Earlier visits to the same raw state cannot supply that cursor. *)
val _ = report_statement "inl_projected_scoped_reverse_boundary_with_taint_at"
``
  !retaint vs C C' lo D explicit site root troot h th p tp links annotations target_cursor t.
    inl_splice_recorded_taint_side retaint vs C C' lo D explicit site
      root troot h th p tp links annotations /\
    inl_splice_target_annotations target_cursor (links ++ [(LENGTH h,LENGTH th)]) annotations /\
    t = target_cursor (LENGTH th) ==>
    ?discarded s w. LAST annotations = (discarded,s,t,w) /\
      inl_splice_taint_point retaint vs C C' lo D site discarded p tp s t w
``;

Overload inl_scoped_ordinary_cursor_at[local] =
  ``\retaint vs C (c : inl_reach_cursor).
    inl_scoped_cursor_reachable retaint inl_restore_interior_at vs C c /\
    inl_scoped_headroom_at (inl_restore_interior_at c.rc_fn c.rc_state)
      C c.rc_fn c.rc_inst c.rc_state /\
    inl_scoped_cut_ordinary c``

val _ = report_statement "inl_boundary_scoped_frame_with_taint_at"
``
  !retaint vs C C' lo D site discarded p tp s t w.
    inl_splice_taint_point retaint vs C C' lo D site discarded p tp s t w /\
    inl_scoped_ordinary_cursor_at retaint vs C' t /\
    inl_scoped_cursor_reachable retaint inl_restore_interior_at vs C s /\
    inl_scoped_cut_ordinary s /\
    (inl_scoped_headroom_at (inl_restore_interior_at t.rc_fn t.rc_state)
       C' t.rc_fn t.rc_inst t.rc_state ==>
     inl_scoped_headroom_at (inl_restore_interior_at s.rc_fn s.rc_state)
       C s.rc_fn s.rc_inst s.rc_state) ==>
    inl_scoped_ordinary_cursor_at retaint vs C s /\ active_inst t.rc_fn t.rc_inst t.rc_state
``;

val _ = report_statement "inl_scoped_site_cursor_with_taint_at"
``
  !retaint vs C C' lo D explicit site root troot h th p tp links annotations target_cursor t.
    inl_splice_recorded_taint_side retaint vs C C' lo D explicit site
      root troot h th p tp links annotations /\
    inl_splice_target_annotations target_cursor (links ++ [(LENGTH h,LENGTH th)]) annotations /\
    t = target_cursor (LENGTH th) /\
    inl_scoped_ordinary_cursor_at retaint vs C' t /\
    (!discarded s w. LAST annotations = (discarded,s,t,w) ==>
       inl_scoped_ordinary_cursor_at retaint vs C s) ==>
    ?discarded s w. LAST annotations = (discarded,s,t,w) /\
      inl_splice_taint_point retaint vs C C' lo D site discarded p tp s t w /\
      inl_scoped_ordinary_cursor_at retaint vs C s
``;

val _ = report_statement "inl_scoped_site_matched_with_taint_at"
``
  !retaint shape vs C C' lo D ist site discarded p tp s t w.
    inliner_scoped_site_inv_with_taint_at retaint shape lo D C vs ist /\
    inl_splice_taint_point retaint vs C C' lo D site discarded p tp s t w /\
    inl_scoped_ordinary_cursor_at retaint vs C s /\
    inl_scoped_ordinary_cursor_at retaint vs C' t ==>
    active_inst t.rc_fn t.rc_inst t.rc_state /\
    access_ok lo s.rc_prov s.rc_fn s.rc_inst s.rc_state /\
    taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state /\
    dload_offset_ok C s.rc_fn s.rc_inst s.rc_state /\
    inl_halt_taint_at D s.rc_taint s.rc_inst s.rc_state /\
    (!fuel post. active_inst s.rc_fn s.rc_inst s.rc_state /\
      s.rc_inst.inst_opcode <> INVOKE /\ step_inst fuel C s.rc_inst s.rc_state = OK post ==>
      inl_effect_request_scope D s.rc_taint s.rc_state (OK post))
``;

Overload inl_scoped_ordinary_site_at[local] =
  ``\retaint shape vs C C' lo D id ist ist' site t.
    (!f b a m c r. MEM f (reachable_ctx C).ctx_functions ==>
       extend_decode_window_ok f b a m c r) /\
    inl_site_layout C C' id ist ist' site /\
    inliner_scoped_site_inv_with_taint_at retaint shape lo D C vs ist /\
    inliner_shape_ok_at shape C' /\ ctx_wf C' /\ fmp_free_ctx C' /\
    o1_run_state_ok vs /\ dead_wf D /\ inl_scoped_ordinary_cursor_at retaint vs C' t``

val _ = report_statement "inl_scoped_site_checked_range_with_taint_at"
``
  !retaint shape vs C C' lo D id ist ist' site t writing tops off len.
    inl_scoped_ordinary_site_at retaint shape vs C C' lo D id ist ist' site t /\
    (if writing then mem_write_ops t.rc_inst else mem_read_ops t.rc_inst) = SOME tops /\
    MEM (off,len)
      ((if writing then source_memory_write_ranges else source_memory_read_ranges)
        t.rc_inst t.rc_state) /\ len <> 0 ==>
    (lo < off+len \/ op_prov t.rc_prov tops.iao_ofst <> NONE ==>
      ?v c z. tops.iao_ofst = Var v /\ FLOOKUP t.rc_prov v = SOME (c,z) /\
        c <= off /\ off+len <= c+z) /\
    (~writing /\ (?k. k < len /\ off+k IN t.rc_taint.t_mem) ==>
      MEM t.rc_inst.inst_opcode [MLOAD; ILOAD; MCOPY; RETURN])
``;

val _ = report_statement "inl_scoped_site_checked_comparison_with_taint_at"
``
  !retaint shape vs C C' lo D id ist ist' site t u w.
    inl_scoped_ordinary_site_at retaint shape vs C C' lo D id ist ist' site t /\
    MEM t.rc_inst.inst_opcode [LT; GT; EQ] /\ t.rc_inst.inst_operands = [Var u; Var w] /\
    (u IN FDOM t.rc_prov \/ w IN FDOM t.rc_prov) ==>
    ?c z x y. FLOOKUP t.rc_prov u = SOME (c,z) /\ FLOOKUP t.rc_prov w = SOME (c,z) /\
      0 < z /\ eval_operand (Var u) t.rc_state = SOME x /\ eval_operand (Var w) t.rc_state = SOME y /\
      c <= w2n x /\ w2n x <= c+z /\ c <= w2n y /\ w2n y <= c+z
``;

val _ = report_statement "inl_scoped_site_checked_operand_taint_with_taint_at"
``
  !retaint shape vs C C' lo D id ist ist' site t.
    inl_scoped_ordinary_site_at retaint shape vs C C' lo D id ist ist' site t ==>
    taint_ok t.rc_fn (t.rc_taint with t_mem := {}) t.rc_inst t.rc_state
``;

val _ = report_statement "inl_scoped_site_checked_dload_with_taint_at"
``
  !retaint shape vs C C' lo D id ist ist' site t.
    inl_scoped_ordinary_site_at retaint shape vs C C' lo D id ist ist' site t ==>
    dload_offset_ok C' t.rc_fn t.rc_inst t.rc_state
``;

val _ = report_statement "inl_scoped_site_checked_request_with_taint_at"
``
  !retaint shape vs C C' lo D id ist ist' site t fuel post.
    inl_scoped_ordinary_site_at retaint shape vs C C' lo D id ist ist' site t /\
    t.rc_inst.inst_opcode <> INVOKE /\ step_inst fuel C' t.rc_inst t.rc_state = OK post /\
    LENGTH t.rc_state.vs_requests < LENGTH post.vs_requests ==>
    ?src st spost.
      t.rc_taint.t_stor SUBSET st.t_stor /\ t.rc_taint.t_trans SUBSET st.t_trans /\
      src.vs_call_ctx.cc_address = t.rc_state.vs_call_ctx.cc_address /\
      ld_shared_agree D src.vs_call_ctx.cc_address st src t.rc_state /\
      LENGTH src.vs_requests < LENGTH spost.vs_requests /\
      inl_effect_request_scope D st src (OK spost)
``;

val _ = report_statement "inl_scoped_site_checked_final_with_taint_at"
``
  !retaint shape vs C C' lo D id ist ist' site t fuel post.
    inl_scoped_ordinary_site_at retaint shape vs C C' lo D id ist ist' site t /\
    ~MEM t.rc_inst.inst_opcode [INVOKE; REVERT] /\
    step_inst fuel C' t.rc_inst t.rc_state = Halt post ==>
    ?sh tt R.
      sh.vs_call_ctx.cc_address = post.vs_call_ctx.cc_address /\
      ld_shared_agree D sh.vs_call_ctx.cc_address tt sh post /\
      LENGTH sh.vs_returndata = LENGTH post.vs_returndata /\
      (!k. k < LENGTH sh.vs_returndata /\ k NOTIN R ==>
           EL k sh.vs_returndata = EL k post.vs_returndata) /\
      inl_reach_shared_taint tt (mode_step_taint retaint t.rc_inst t.rc_state post t.rc_taint) /\
      ret_taint t.rc_taint t.rc_inst t.rc_state SUBSET R /\
      tt.t_stor SUBSET D.d_stor sh.vs_call_ctx.cc_address
                             (sh.vs_accounts sh.vs_call_ctx.cc_address).storage /\
      tt.t_trans SUBSET D.d_trans sh.vs_call_ctx.cc_address
                                (sh.vs_transient sh.vs_call_ctx.cc_address) /\
      tt.t_imm SUBSET D.d_imm sh.vs_immutables /\ R SUBSET D.d_ret sh.vs_returndata
``;

(* The site static clauses keep the same fixed pointer map across the edit. *)
Overload inl_o2_static_site_at[local] =
  ``\C reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns,ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
    EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions``

val _ = report_statement "inline_at_site_o2_ptr_row"
``
  !C reach callee site_id ist fns ist' P W.
    inl_o2_static_site_at C reach callee site_id ist fns ist' /\
    fmp_free_ctx C /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (inliner_fn_row ShapeO2 P) C.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C) ==>
    EVERY (inliner_fn_row ShapeO2 P) fns /\
    inline_ptr_ok P W (reachable_ctx (C with ctx_functions := fns))
``;

val _ = report_statement "inline_at_site_o2_shape"
``
  !C reach callee site_id ist fns ist' P.
    inl_o2_static_site_at C reach callee site_id ist fns ist' /\
    EVERY (inliner_fn_row ShapeO2 P) fns ==>
    inliner_shape_ok_at ShapeO2 (C with ctx_functions := fns) /\
    inliner_site_fresh (C with ctx_functions := fns) ist' /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx (C with ctx_functions := fns)).ctx_functions
``;

val _ = report_statement "inline_at_site_o2_inv_static"
``
  !C reach callee site_id ist fns ist' P W.
    inl_o2_static_site_at C reach callee site_id ist fns ist' /\
    EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\ fmp_free_ctx C /\
    (!nm. W nm SUBSET P nm) /\ EVERY (inliner_fn_row ShapeO2 P) C.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C) ==>
    inliner_shape_ok_at ShapeO2 (C with ctx_functions := fns) /\
    inliner_site_fresh (C with ctx_functions := fns) ist' /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
    EVERY inl_restore_discipline (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
    (?name fn lbl. C.ctx_entry = SOME name /\
      lookup_function name fns = SOME fn /\ fn_entry_label fn = SOME lbl) /\
    EVERY (\fn. fn.fn_eom = NONE) fns /\ fmp_free_ctx (C with ctx_functions := fns) /\
    EVERY (inliner_fn_row ShapeO2 P) fns /\
    inline_ptr_ok P W (reachable_ctx (C with ctx_functions := fns))
``;

Overload inl_reachable_prune_at[local] =
  ``\unit fcg.
    fcg = fcg_analyze unit.cu_context /\
    ctx_wf (reachable_ctx unit.cu_context) /\
    wf_invoke_targets (reachable_ctx unit.cu_context)``

val ptr_discipline_of_prune_reachable_at =
``
  !retaint P lo unit fcg vs.
    inl_reachable_prune_at unit fcg /\ ptr_discipline_of retaint P lo unit.cu_context vs ==>
    ptr_discipline_of retaint P lo (prune_unit_fcg_unreachable unit fcg).cu_context vs
``;

val _ = report_statement "ptr_discipline_of_prune_reachable_at" ptr_discipline_of_prune_reachable_at;
val _ = report_at_f "ptr_discipline_of_prune_reachable_at_F" ptr_discipline_of_prune_reachable_at;

val taint_within_prune_reachable_at =
``
  !retaint D unit fcg vs.
    inl_reachable_prune_at unit fcg /\ taint_within retaint D unit.cu_context vs ==>
    taint_within retaint D (prune_unit_fcg_unreachable unit fcg).cu_context vs
``;

val _ = report_statement "taint_within_prune_reachable_at" taint_within_prune_reachable_at;
val _ = report_at_f "taint_within_prune_reachable_at_F" taint_within_prune_reachable_at;

val _ = report_statement "inl_scoped_site_ordinary_state_with_taint_at"
``
  !retaint shape vs C C' lo D id ist ist' site t.
    inl_scoped_ordinary_site_at retaint shape vs C C' lo D id ist ist' site t ==>
    taint_ok t.rc_fn t.rc_taint t.rc_inst t.rc_state /\
    (!g. ~in_revert_forward g t.rc_state ==>
      access_ok lo t.rc_prov g t.rc_inst t.rc_state)
``;
