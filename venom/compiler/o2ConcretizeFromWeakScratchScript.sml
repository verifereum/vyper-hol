Theory o2ConcretizeFromWeakScratch
Ancestors
  o2ConcretizeCutScratch o2ClFinishedTrialScratch o1SafeUptoOf concretizePtrRow o2PassContract
  gasFocusConcretizeCutCoverage gasFocusConcretizeGhostCutHistory
  gasFocusConcretizeCutTaintWithin gasFocusConcretizeCutFrameAccess
  concretizeAnalysisMetadataSchedule[qualified] fnScheduleContextShape

fun close tm = list_mk_forall (free_vars tm, tm);

(* Weak header of focus_cut_paired_access_ranges. *)
val t1_body = ``
  ptr_paired_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
  concretize_view_mems_kept view C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_initial_state_ok vs /\
  vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs /\
  ptr_discipline_upto_of F fn_concretize_ptr_ok lo n C vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\ ptr_stage_placements C' positions /\
  gas_cut n vs at.po_state /\ ~in_revert_forward a.po_fn a.po_state /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
  ~decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  at.po_inst = a.po_inst /\
  ((mops = mem_read_ops a.po_inst /\
    rs = source_memory_read_ranges a.po_inst a.po_state /\
    rt = source_memory_read_ranges at.po_inst at.po_state) \/
   (mops = mem_write_ops a.po_inst /\
    rs = source_memory_write_ranges a.po_inst a.po_state /\
    rt = source_memory_write_ranges at.po_inst at.po_state)) /\
  MEM (off,len) rt /\ 0 < len ==>
  ?off_s. MEM (off_s,len) rs /\
    ((off = off_s /\ off_s + len <= lo /\
       (!ops. mops = SOME ops ==> op_prov a.po_prov ops.iao_ofst = NONE /\
                                  op_prov TG ops.iao_ofst = NONE)) \/
     (?ops x y. mops = SOME ops /\
       eval_operand ops.iao_ofst a.po_state = SOME x /\
       eval_operand ops.iao_ofst at.po_state = SOME y /\
       off_s = w2n x /\ off = w2n y /\
       ptr_lookup_transport births positions (op_prov TG ops.iao_ofst) {}
         (SOME x) (SOME y) /\
       ((x = y /\ op_prov TG ops.iao_ofst = NONE /\
           (w2n x + len <= lo \/ dyn_floor C vs <= w2n x)) \/
        (?v token aid b sz pa d owner output.
          ops.iao_ofst = Var v /\ FLOOKUP TG v = SOME (token,aid) /\
          FLOOKUP a.po_prov v = SOME (b,sz) /\
          EL (LENGTH h - 1) H = (tokens,registry,births,PT,TG,saved,entries) /\
          d <= LENGTH a.po_stack /\ EL (LENGTH a.po_stack - d) tokens = token /\
          FLOOKUP registry token = SOME owner /\ owner = (ptr_owner_view d a).cf_fn /\
          FLOOKUP (ptr_owner_view d a).cf_state.vs_allocas aid = SOME (b,sz) /\
          lookup_function owner.fn_name C'.ctx_functions = SOME output /\
          MEM (Allocation aid,pa,sz) output.fn_mems_used /\
          FLOOKUP births (token,aid) = SOME (b,sz) /\
          FLOOKUP positions (Allocation aid) = SOME (pa,sz) /\
          b <= w2n x /\ w2n x + len <= b + sz /\
          w2n y = pa + (w2n x - b) /\ pa + sz <= eom /\ w2n y + len <= eom))))``;
val weak_t1 = close t1_body;

(* Weak header of focus_concretize_cut_ghost_endpoint_ptr_safe. *)
val t2_body = ``
  ptr_paired_prefix R lp positions lo vs C C'
    h endpoint ht at done tokens registry births PT TG saved entries H calls ws /\
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
  concretize_view_mems_kept view C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY all_reachable C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\
  o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  alloca_frontier_upto n C vs /\ fixed_region_reserved lo C /\
  o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo n C vs /\ gas_cut n vs at.po_state /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  max_live_eom C' = SOME eom /\ (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) /\
  EVERY (\i. ~in_revert_forward (EL i h).po_fn (EL i h).po_state) done /\
  EVERY (\i. ~decode_stop (EL i h).po_prov (EL i h).po_taint
    (EL i h).po_fn (EL i h).po_state) done ==>
  ptr_dalloca_ghost_sample lo (dyn_floor C vs) FEMPTY births
    (\token aid. F) endpoint at /\
  (!v site. FLOOKUP at.po_prov v = SOME site ==> FLOOKUP TG v = NONE) /\
  (!v site. FLOOKUP TG v = NONE /\ FLOOKUP endpoint.po_prov v = SOME site ==>
    FLOOKUP at.po_prov v = SOME site) /\
  LENGTH PT = LENGTH endpoint.po_params /\
  LENGTH endpoint.po_params = LENGTH at.po_params /\
  (!k site. k < LENGTH endpoint.po_params ==>
    (EL k at.po_params = SOME site ==>
      EL k endpoint.po_params = SOME site /\ EL k PT = NONE /\
      EL k endpoint.po_state.vs_params = EL k at.po_state.vs_params) /\
    (EL k PT = NONE /\ EL k endpoint.po_params = SOME site ==>
      EL k at.po_params = SOME site)) /\
  LENGTH saved = LENGTH endpoint.po_stack /\
  LIST_REL (\((pt,tg),f) ft.
    ptr_dalloca_ghost_vars f.cf_prov f.cf_tvar f.cf_state
      ft.cf_prov ft.cf_tvar ft.cf_state /\
    (!v site. FLOOKUP ft.cf_prov v = SOME site ==> FLOOKUP tg v = NONE) /\
    (!v site. FLOOKUP tg v = NONE /\ FLOOKUP f.cf_prov v = SOME site ==>
      FLOOKUP ft.cf_prov v = SOME site) /\
    f.cf_inst.inst_outputs = ft.cf_inst.inst_outputs /\
    LENGTH pt = LENGTH f.cf_params /\ LENGTH f.cf_params = LENGTH ft.cf_params /\
    (!k site. k < LENGTH f.cf_params ==>
      (EL k ft.cf_params = SOME site ==>
        EL k f.cf_params = SOME site /\ EL k pt = NONE /\
        EL k f.cf_state.vs_params = EL k ft.cf_state.vs_params) /\
      (EL k pt = NONE /\ EL k f.cf_params = SOME site ==>
        EL k ft.cf_params = SOME site)))
    (ZIP (saved,endpoint.po_stack)) at.po_stack /\
  (!v token aid base size pos ix.
    ~in_revert_forward endpoint.po_fn endpoint.po_state /\
    endpoint.po_inst.inst_opcode <> ASSIGN /\
    MEM (Var v) endpoint.po_inst.inst_operands /\
    (inst_read_op endpoint.po_inst = SOME (Var v) \/
      endpoint.po_inst.inst_opcode = INVOKE) /\
    FLOOKUP TG v = SOME (token,aid) /\
    FLOOKUP endpoint.po_prov v = SOME (base,size) /\
    FLOOKUP births (token,aid) = SOME (base,size) /\
    FLOOKUP positions (Allocation aid) = SOME (pos,size) /\ ix < size ==>
    pos+ix IN at.po_taint.t_mem ==> base+ix IN endpoint.po_taint.t_mem)``;
val weak_t2 = close t2_body;

(* Weak header of focus_concretize_cut_taint_within. *)
val t3_body = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
  concretize_view_mems_kept view C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\ o1_initial_state_ok vs /\
  vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs /\
  o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo n C vs /\
  mem_inv (\ctx fn inst s. gas_cut n vs s ==> dload_headroom_ok ctx fn inst s) C vs /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
    raw_mem_ok C fn inst s /\ dload_offset_ok C fn inst s) /\
  alloca_frontier_upto n C vs /\
  EVERY ssa_form C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\ eom < 2 ** 254 /\
  (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) /\ dead_wf D ==>
  taint_within_upto F D n C' vs``;
val weak_t3 = close t3_body;

(* Weak header of focus_concretize_cut_fields_cut_headroom. *)
val t4_body = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
  concretize_view_mems_kept view C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_initial_state_ok vs /\
  vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs /\
  o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo n C vs /\
  mem_inv (\ctx fn inst s. gas_cut n vs s ==> dload_headroom_ok ctx fn inst s) C vs /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
    raw_mem_ok C fn inst s /\ dload_offset_ok C fn inst s) /\
  alloca_frontier_upto n C vs /\
  EVERY ssa_form C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\ eom < 2 ** 254 /\
  (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) ==>
  mem_inv (\ctx fn inst s. gas_cut n vs s ==> static_mem_ok eom ctx fn inst s) C' vs /\
  ?R lp positions.
    ptr_stage_placements C' positions /\
    !ht at. ptr_chrono_history vs C' ht at /\ gas_cut n vs at.po_state ==>
      w2n at.po_state.vs_initial_fmp <= w2n at.po_state.vs_fmp /\
      dalloca_no_wrap at.po_inst at.po_state /\
      ((?h a done tokens registry births PT TG saved entries H calls ws.
        ptr_paired_prefix R lp positions lo vs C C'
          h a ht at done tokens registry births PT TG saved entries H calls ws /\
        EVERY (\i. ~in_revert_forward (EL i h).po_fn (EL i h).po_state) done /\
        EVERY (\i. ~decode_stop (EL i h).po_prov (EL i h).po_taint
                                 (EL i h).po_fn (EL i h).po_state) done /\
        a.po_state.vs_inst_idx = at.po_state.vs_inst_idx /\
        at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst /\
        frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
          vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
        gas_cut n vs a.po_state /\
        (~decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
          access_ok lo a.po_prov a.po_fn a.po_inst a.po_state /\
          taint_ok a.po_fn a.po_taint a.po_inst a.po_state) /\
        allocas_from lo a.po_state /\
        (ctx_has_dalloca C ==> allocas_below_fmp a.po_state)) \/
       (?bb i j. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
        revert_forward_pair bb i j /\
        i < at.po_state.vs_inst_idx /\ at.po_state.vs_inst_idx <= j) \/
       (?bb. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
        pure_decode_run (DROP at.po_state.vs_inst_idx bb.bb_instructions) at.po_state /\
        EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT ht)))``;
val weak_t4 = close t4_body;

(* Weak header of focus_concretize_cut_frame_access_block. *)
val t5_body = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
  concretize_view_mems_kept view C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\ o1_initial_state_ok vs /\
  vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs /\
  o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo n C vs /\
  mem_inv (\ctx fn inst s. gas_cut n vs s ==> dload_headroom_ok ctx fn inst s) C vs /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
    raw_mem_ok C fn inst s /\ dload_offset_ok C fn inst s) /\
  alloca_frontier_upto n C vs /\
  EVERY ssa_form C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\ eom < 2 ** 254 /\
  (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) ==>
  !stk PG G tn fn inst s.
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C' stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
    gas_cut n vs s ==>
    access_ok eom G fn inst s /\ taint_ok fn tn inst s /\
    (!entry output bound. C'.ctx_entry = SOME entry /\
      lookup_function entry C'.ctx_functions = SOME output /\
      FLOOKUP output.fn_bb_eom
        (if stk = [] then s.vs_current_bb else (LAST stk).cf_state.vs_current_bb) = SOME bound ==>
      access_ok bound G fn inst s)``;
val weak_t5 = close t5_body;

(* The target quotations are read from the existing statements, at ShapeO2.
   Only their terms are used. *)
fun target th =
  let
    val body = concl (SPEC_ALL th)
    val shape = List.find (fn v => fst (dest_var v) = "shape") (free_vars body)
  in
    case shape of
      SOME v => close (subst [v |-> ``ShapeO2``] body)
    | NONE => raise Fail "expected the target shape parameter"
  end;

Theorem concretize_cut_taint_within_from_weak:
  ^weak_t3 ==> ^(target concretize_cut_taint_within)
Proof
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  strip_tac >> rpt gen_tac >>
  pop_assum (mp_tac o SPECL (free_vars t3_body)) >>
  strip_tac >> strip_tac >>
  first_x_assum match_mp_tac >>
  fs[fnScheduleContextShapeTheory.o1_ctx_shape_at_components]
QED

Theorem concretize_cut_fields_cut_headroom_from_weak:
  ^weak_t4 ==> ^(target concretize_cut_fields_cut_headroom)
Proof
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  strip_tac >> rpt gen_tac >>
  pop_assum (mp_tac o SPECL (free_vars t4_body)) >>
  strip_tac >> strip_tac >>
  first_x_assum match_mp_tac >>
  fs[fnScheduleContextShapeTheory.o1_ctx_shape_at_components]
QED

Theorem concretize_cut_frame_access_block_from_weak:
  ^weak_t5 ==> ^(target concretize_cut_frame_access_block)
Proof
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  strip_tac >> rpt gen_tac >>
  pop_assum (mp_tac o SPECL (free_vars t5_body)) >>
  strip_tac >> strip_tac >>
  first_x_assum match_mp_tac >>
  fs[fnScheduleContextShapeTheory.o1_ctx_shape_at_components]
QED


(* The local range target is quoted verbatim from the trial file. *)
val range_target = close ``
  cp_stage rpolicy view C form g eom /\
  cp_root36 D lo C form vs0 /\
  ptr_paired_prefix R lp positions lo vs0
    (all_at C form 36) (all_at C form 37)
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  ptr_stage_placements (all_at C form 37) positions /\
  ~in_revert_forward a.po_fn a.po_state /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs0 (all_at C form 36) a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
  ~decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  at.po_inst = a.po_inst /\
  ((mops = mem_read_ops a.po_inst /\
    rs = source_memory_read_ranges a.po_inst a.po_state /\
    rt = source_memory_read_ranges at.po_inst at.po_state) \/
   (mops = mem_write_ops a.po_inst /\
    rs = source_memory_write_ranges a.po_inst a.po_state /\
    rt = source_memory_write_ranges at.po_inst at.po_state)) /\
  MEM (off,len) rt /\ 0 < len ==>
  ?off_s. MEM (off_s,len) rs /\
    ((off = off_s /\ off_s + len <= lo /\
       (!ops. mops = SOME ops ==> op_prov a.po_prov ops.iao_ofst = NONE /\
                                  op_prov TG ops.iao_ofst = NONE)) \/
     (?ops x y. mops = SOME ops /\
       eval_operand ops.iao_ofst a.po_state = SOME x /\
       eval_operand ops.iao_ofst at.po_state = SOME y /\
       off_s = w2n x /\ off = w2n y /\
       ptr_lookup_transport births positions (op_prov TG ops.iao_ofst) {}
         (SOME x) (SOME y) /\
       ((x = y /\ op_prov TG ops.iao_ofst = NONE /\
           (w2n x + len <= lo \/ dyn_floor (all_at C form 36) vs0 <= w2n x)) \/
        (?v token aid b sz pa d owner output.
          ops.iao_ofst = Var v /\ FLOOKUP TG v = SOME (token,aid) /\
          FLOOKUP a.po_prov v = SOME (b,sz) /\
          EL (LENGTH h - 1) H = (tokens,registry,births,PT,TG,saved,entries) /\
          d <= LENGTH a.po_stack /\ EL (LENGTH a.po_stack - d) tokens = token /\
          FLOOKUP registry token = SOME owner /\ owner = (ptr_owner_view d a).cf_fn /\
          FLOOKUP (ptr_owner_view d a).cf_state.vs_allocas aid = SOME (b,sz) /\
          lookup_function owner.fn_name (all_at C form 37).ctx_functions = SOME output /\
          MEM (Allocation aid,pa,sz) output.fn_mems_used /\
          FLOOKUP births (token,aid) = SOME (b,sz) /\
          FLOOKUP positions (Allocation aid) = SOME (pa,sz) /\
          b <= w2n x /\ w2n x + len <= b + sz /\
          w2n y = pa + (w2n x - b) /\ pa + sz <= eom /\ w2n y + len <= eom))))``;

fun pair_args body =
  map (fn v =>
    case fst (dest_var v) of
      "C" => mk_var ("Xs", type_of v)
    | "C'" => mk_var ("Xt", type_of v)
    | "vs" => mk_var ("vs0", type_of v)
    | "n" => ``SUC (LENGTH (vs0:venom_state).vs_gas_readings)``
    | "endpoint" => mk_var ("a", type_of v)
    | _ => v) (free_vars body);

Theorem cp_paired_access_ranges_from_weak:
  ^weak_t1 ==> ^range_target
Proof
  strip_tac >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  fs[cp_stage_def, cp_root36_def, o2_safe_cut_def, o1PassContractTheory.o1_run_state_ok_def] >>
  qabbrev_tac `Xs = all_at C form 36` >>
  qabbrev_tac `Xt = all_at C form 37` >>
  `ptr_discipline_upto_of F fn_concretize_ptr_ok lo
      (SUC (LENGTH vs0.vs_gas_readings)) Xs vs0` by
    (fs[ptr_run_where_def, ptr_discipline_upto_of_def] >>
     conj_tac >-
       (qexists_tac `P` >> fs[listTheory.EVERY_MEM] >>
        metis_tac[o2_ptr_ok_concretize_clause]) >>
     first_assum ACCEPT_TAC) >>
  first_x_assum (mp_tac o SPECL (pair_args t1_body)) >>
  fs[fnScheduleContextShapeTheory.o1_ctx_shape_at_components]
QED

Theorem cp_pairing_record_support_from_weak:
  ^weak_t2 ==> ^(concl cp_pairing_record_support)
Proof
  strip_tac >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `cp_stage _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [cp_stage_def]) >>
  qpat_x_assum `cp_root36 _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE
      [cp_root36_def, o2_safe_cut_def, o1PassContractTheory.o1_run_state_ok_def]) >>
  qabbrev_tac `Xs = all_at C form 36` >>
  qabbrev_tac `Xt = all_at C form 37` >>
  `ptr_discipline_upto_of F fn_concretize_ptr_ok lo
      (SUC (LENGTH vs0.vs_gas_readings)) Xs vs0` by
    (fs[ptr_run_where_def, ptr_discipline_upto_of_def] >>
     conj_tac >-
       (qexists_tac `P` >> fs[listTheory.EVERY_MEM] >>
        metis_tac[o2_ptr_ok_concretize_clause]) >>
     first_assum ACCEPT_TAC) >>
  `o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo
      (SUC (LENGTH vs0.vs_gas_readings)) Xs vs0` by
    simp[o1_ptr_safe_upto_of_def] >>
  `EVERY wf_function Xs.ctx_functions` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def,
       o2PassContractTheory.o1_fn_shape_at_def, listTheory.EVERY_MEM] >>
  `EVERY wf_ssa Xs.ctx_functions /\ EVERY all_reachable Xs.ctx_functions` by
    (qpat_assum `EVERY (o2_fn_row_djmp_inv 36) _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[o2FnRowCheckTheory.o2_fn_row_djmp_inv_def,
          o2FnRowCheckTheory.o2_fn_row_def, listTheory.EVERY_MEM] >>
     metis_tac[]) >>
  `EVERY ssa_form Xs.ctx_functions` by
    fs[venomWfTheory.wf_ssa_def, listTheory.EVERY_MEM] >>
  `EVERY fn_defs_reach_uses Xs.ctx_functions` by
    (qpat_assum `EVERY wf_ssa _` mp_tac >>
     qpat_assum `EVERY wf_function _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[listTheory.EVERY_MEM] >>
     metis_tac[venomWfPropsTheory.wf_ssa_defs_reach_uses]) >>
  `mem_inv raw_mem_ok Xs vs0` by
    (qpat_assum `mem_inv _ Xs vs0` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[unitMemInvTheory.mem_inv_raw_reachable] >> metis_tac[]) >>
  `alloca_frontier_upto (SUC (LENGTH vs0.vs_gas_readings)) Xs vs0` by
    (qpat_assum `EVERY wf_function _` mp_tac >>
     qpat_assum `mem_inv raw_mem_ok _ _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     metis_tac[o1SafeUptoTheory.mem_inv_raw_alloca_frontier_upto]) >>
  `eom <= w2n vs0.vs_initial_fmp` by
    fs[o1PassContractTheory.fmp_variant_room_def] >>
  first_x_assum (mp_tac o SPECL (pair_args t2_body)) >>
  (impl_tac >- fs[fnScheduleContextShapeTheory.o1_ctx_shape_at_components]) >>
  strip_tac >>
  drule concretizePtrDallocaGhostInterfaceTheory.ptr_dalloca_ghost_sample_active_fields >>
  strip_tac >> rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED
