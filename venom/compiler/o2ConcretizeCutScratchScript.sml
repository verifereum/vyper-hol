(*
 * Scratch, statements only: ConcretizeMemLoc at position 37 with the O2
 * pointer row known only until the run has read n gas readings.  Every
 * Theorem whose proof is `cheat` is a statement, not a result.
 *
 * concretize_cut_static_row concludes the run facts and the code clause of
 * input_cut in o2FmpCutFormScratch.  The three statements before it are the
 * landed focus_concretize_cut_* lemmas over a weaker clause, either shape
 * and any view that keeps the callees' memory uses; the conclusions are the
 * landed ones.
 *)
Theory o2ConcretizeCutScratch
Ancestors
  o2FmpCallScalarScratch gasFocusConcretizeCutTaintWithin
  gasFocusConcretizeCutCoverage gasFocusConcretizeCutFrameAccess
  o2FnRowCheck o2PtrRow o2PassContract o1PassContract o1SafeUpto o1SafeUptoOf
  concretizePtrRow ptrStaticDiscipline ptrDiscipline pointerConfinedDefs taintAgreeReadWindow
  lowerDloadDefs unitMemInv unitTransformDefs contextRawReachable
  passSimulationDefs venomPassSchedule venomExecSemantics venomWf venomInst
  venomState gasEvents o1PassLift list o2PtrRunDriver decodeStopReach
  gasCount[qualified] concretizeLayoutCutSafe[qualified]
  concretizeAnalysisMetadataSchedule[qualified]
  concretizeStageStatic concretizeStageShape o1LowerDloadClosure pred_set
  frameRawProjection[qualified] venomWfProps[qualified]
  o2ConcretizeSuffixMetadataScratch concretizeLayoutStageSimulation[qualified]

(* ===== The cut predicate ===== *)

(* src_ok filters the source's states, tgt_ok the target's. *)
Definition ptr_run_where_def:
  ptr_run_where src_ok retaint (lo:num) ctx vs <=>
    lo <= vs.vs_alloca_next /\
    !stk PG G tn fn inst s.
      frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
        vs ctx stk PG G tn fn inst s /\ src_ok s ==>
      (ptr_state_ok lo G tn fn inst s \/ decode_stop G tn fn s) /\
      allocas_from lo s /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp s)
End

(* src_inv_of F o2_ptr_ok D C vs with every per-state clause asked only before
   the n-th reading.  A stage that deletes readings is given two lists that
   agree on the first n events only, and past them the target may take another
   branch and allocate more, so no stage can carry a headroom clause over the
   whole run. *)
Definition o2_safe_cut_def:
  o2_safe_cut D lo n C vs <=>
    reserved_intervals_wf C.ctx_global_reserved /\
    EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
    fmp_free_ctx C /\ fixed_region_reserved lo C /\
    (?P. EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn))
           C.ctx_functions) /\
    ptr_run_where (gas_cut n vs) F lo C vs /\ taint_within_upto F D n C vs /\
    mem_inv (\ctx fn inst s.
      gas_cut n vs s ==>
      raw_mem_ok ctx fn inst s /\ dload_offset_ok ctx fn inst s /\
      dload_headroom_ok ctx fn inst s) C vs
End

(* o1_safe_upto_alloca_frontier with the O2 cut. *)
Theorem o2_safe_cut_alloca_frontier:
  EVERY wf_function C.ctx_functions /\ o2_safe_cut D lo n C vs ==>
  alloca_frontier_upto n C vs
Proof
  rw[alloca_frontier_upto_def, o2_safe_cut_def, mem_inv_raw_reachable] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  first_x_assum drule >> simp[raw_mem_ok_def]
QED

(* What the O1 stage read from its row before the pass. *)
Theorem o2_fn_row_36_ssa_facts:
  wf_function fn /\ o2_fn_row_djmp_inv 36 fn ==>
  ssa_form fn /\ all_reachable fn /\ fn_defs_reach_uses fn
Proof
  simp[o2_fn_row_djmp_inv_def, o2_fn_row_def] >> strip_tac >>
  metis_tac[wf_ssa_def, venomWfPropsTheory.wf_ssa_defs_reach_uses]
QED

Theorem o2_run_half_cut_transfer[local]:
  (m <= n \/ LENGTH vs.vs_gas_readings < n) /\
  o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo n C vs /\
  alloca_frontier_upto n C vs ==>
  o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo m C vs /\
  alloca_frontier_upto m C vs
Proof
  strip_tac >>
  `!s. gas_cut m vs s ==> gas_cut n vs s` by
    (simp[gas_cut_def] >> decide_tac) >>
  fs[o1_ptr_safe_upto_of_def, ptr_discipline_upto_of_def,
     taint_within_upto_def, alloca_frontier_upto_def] >>
  rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

(* Whole-run safety is the cut one past the end of the readings, so a stage
   needs one text and not two. *)
Theorem o2_safe_cut_whole:
  src_inv_of F o2_ptr_ok D C vs <=>
  ?lo. o2_safe_cut D lo (SUC (LENGTH vs.vs_gas_readings)) C vs
Proof
  simp[src_inv_of_def, o2_safe_cut_def, ptr_run_where_def,
       taintAgreeReadWindowTheory.ptr_discipline_of_def, mem_inv_raw_reachable] >>
  eq_tac >> strip_tac
  >- (rename1 `fixed_region_reserved lower C` >>
      qexists_tac `lower` >> simp[] >> rpt conj_tac >>
      metis_tac[taint_within_upto_whole]) >>
  simp[] >> rpt conj_tac >> metis_tac[taint_within_upto_all]
QED

(* ===== The cut along a run ===== *)

(* A set of states closed under more readings left, which holds at a point of a
   run, holds at every earlier point and at the saved frames.  For
   frame_reachable take Q true (frame_reachable_unguarded). *)
Theorem frame_reachable_while_where:
  frame_reachable_while retaint Q vs C stk PG G tn fn i s /\
  (!u v:venom_state.
     LENGTH v.vs_gas_readings <= LENGTH u.vs_gas_readings /\ src_ok v ==>
     src_ok u) /\
  src_ok s ==>
  frame_reachable_while retaint
    (\G tn fn i s. Q G tn fn i s /\ src_ok s) vs C stk PG G tn fn i s /\
  EVERY (\f. src_ok f.cf_state) stk
Proof
  ONCE_REWRITE_TAC[GSYM AND_IMP_INTRO] >>
  map_every qid_spec_tac [`s`,`i`,`fn`,`tn`,`G`,`PG`,`stk`,`C`,`vs`,`Q`] >>
  ho_match_mp_tac frame_reachable_while_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> strip_tac
  >- (simp[] >> irule frame_reachable_while_entry >> metis_tac[])
  >- (`src_ok s` by
        (qpat_x_assum `!u v. _` irule >> goal_assum (drule_at Any) >> simp[] >>
         metis_tac[concretizeLayoutCutSafeTheory.step_inst_noninvoke_readings_le]) >>
      qpat_x_assum `_ ==> _` mp_tac >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      strip_tac >> fs[] >>
      irule frame_reachable_while_next >> simp[] >> metis_tac[])
  >- (drule concretizeLayoutCutSafeTheory.enters_block_readings >> strip_tac >>
      `i.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >>
      `src_ok s` by
        (qpat_x_assum `!u v. _` irule >> goal_assum (drule_at Any) >> simp[] >>
         metis_tac[concretizeLayoutCutSafeTheory.step_inst_noninvoke_readings_le]) >>
      qpat_x_assum `_ ==> _` mp_tac >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      strip_tac >> fs[] >>
      irule frame_reachable_while_block >> simp[] >> metis_tac[])
  >- (drule concretizeLayoutCutSafeTheory.enters_block_readings >>
      drule gasOracleReplayTheory.gas_setup_callee_readings >> strip_tac >> strip_tac >>
      `src_ok s` by metis_tac[arithmeticTheory.LESS_EQ_REFL] >> fs[] >>
      qpat_x_assum `_ ==> _` mp_tac >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      strip_tac >> fs[] >>
      irule frame_reachable_while_call >> simp[] >> metis_tac[]) >>
  `src_ok s` by
    (qpat_x_assum `!u v. _` irule >> goal_assum (drule_at Any) >> simp[] >>
     metis_tac[concretizeLayoutCutSafeTheory.return_readings_le]) >>
  qpat_x_assum `_ ==> _` mp_tac >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      strip_tac >> fs[] >>
      irule frame_reachable_while_ret >> simp[] >> metis_tac[]
QED

(* The same back along each rule of raw_reachable, whose next step may be a
   whole INVOKE. *)
Theorem raw_step_src_ok_back:
  (!u v:venom_state.
     LENGTH v.vs_gas_readings <= LENGTH u.vs_gas_readings /\ src_ok v ==>
     src_ok u) ==>
  (!fuel C i s t. step_inst fuel C i s = OK t /\ src_ok t ==> src_ok s) /\
  (!fn s t. enters_block fn s t /\ src_ok t ==> src_ok s) /\
  (!callee args s t. setup_callee callee args s = SOME t /\ src_ok t ==> src_ok s)
Proof
  strip_tac >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (mp_tac (Q.SPECL [`fuel`, `C`, `i`, `s`] (cj 1 gasCountTheory.gas_count_suffix)) >>
      simp[gasCountTheory.gas_count_suffix_def] >> strip_tac >>
      first_x_assum irule >> first_assum (irule_at Any) >> simp[])
  >- metis_tac[concretizeLayoutCutSafeTheory.enters_block_readings, arithmeticTheory.LESS_EQ_REFL] >>
  metis_tac[gasOracleReplayTheory.gas_setup_callee_readings, arithmeticTheory.LESS_EQ_REFL]
QED

(* The readings only shrink along a run, so a point before the n-th reading,
   or one step before a state that is, was reached through such points only.
   The step may halt.  frame_reachable is the guard that always holds
   (frame_reachable_unguarded). *)
Theorem frame_reachable_while_cut:
  frame_reachable_while retaint Q vs C stk PG G tn fn i s /\
  (gas_cut n vs s \/
   ?fuel t.
     i.inst_opcode <> INVOKE /\
     (step_inst fuel C i s = OK t \/ step_inst fuel C i s = Halt t \/
      ?v. step_inst fuel C i s = IntRet v t) /\
     gas_cut n vs t) ==>
  gas_cut n vs s /\
  frame_reachable_while retaint
    (\G tn fn i s. Q G tn fn i s /\ gas_cut n vs s) vs C stk PG G tn fn i s
Proof
  strip_tac >>
  `gas_cut n vs s` by
    (gvs[] >>
     mp_tac (Q.SPECL [`fuel`, `C`, `i`, `s`] (cj 1 gasCountTheory.gas_count_suffix)) >>
     simp[gasCountTheory.gas_count_suffix_def] >> strip_tac >> gvs[gas_cut_def]) >>
  drule (Q.INST [`src_ok` |-> `gas_cut n vs`] frame_reachable_while_where) >>
  disch_then (qspec_then `n` mp_tac) >>
  (impl_tac >- metis_tac[concretizeLayoutCutSafeTheory.gas_cut_readings_mono]) >>
  simp[]
QED

(* ===== The filtered pull-back ===== *)

(* E is the readings conjunct, in both arms. *)
Definition pullback_or_stopped_where_def:
  pullback_or_stopped_where E retaint Q vs C B stk' PG' G' tn' fn' j t <=>
    pullback_at retaint Q vs C
      (\stk PG G tn fn i s stk' PG' G' tn' fn' j t.
         B stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
         ~decode_stop G tn fn s /\ E s t)
      stk' PG' G' tn' fn' j t \/
    decode_stop G' tn' fn' t /\
    ?stk PG G tn fn i s.
      frame_reachable_while retaint Q vs C stk PG G tn fn i s /\
      alloc_bound_ok s t /\ E s t
End

Definition pulls_back_where_def:
  pulls_back_where tgt_ok E retaint vs vs' C C' B <=>
    !stk PG G tn fn i s.
      frame_reachable_while retaint (\G tn fn i s. ~decode_stop G tn fn s)
        vs' C' stk PG G tn fn i s /\ tgt_ok s ==>
      pullback_or_stopped_where E retaint
        (\G tn fn i s. ~decode_stop G tn fn s) vs C B stk PG G tn fn i s
End

(* ===== What a stage says of its two runs ===== *)

(* What a stage says of the two runs from one state.  A list of n or more
   readings decides the first n events only.  Past the end of the list every
   run is inside the cut, and all the events count. *)
Definition runs_agree_upto_def:
  runs_agree_upto D n C C' vs <=>
    (!fuel. ends_before n vs (run_context fuel C vs) ==>
       dead_result_rel D (run_context fuel C vs) (run_context fuel C' vs)) /\
    (!fuel u.
       run_context fuel C vs = Abort Revert_abort u /\ gas_cut n vs u ==>
       ?u'. run_context fuel C' vs = Abort Revert_abort u' /\
            u'.vs_returndata = u.vs_returndata) /\
    !name fn fn' lbl lbl' fuel evs.
      C.ctx_entry = SOME name /\
      lookup_function name C.ctx_functions = SOME fn /\
      fn_entry_label fn = SOME lbl /\
      lookup_function name C'.ctx_functions = SOME fn' /\
      fn_entry_label fn' = SOME lbl' /\
      gas_events_blocks fuel C fn
        (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl;
                   vs_inst_idx := 0|>) = evs ==>
      ?fuel' extra.
        gas_events_blocks fuel' C' fn'
          (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl';
                     vs_inst_idx := 0|>) =
        (if n <= LENGTH vs.vs_gas_readings then TAKE n evs else evs) ++ extra
End

(* ===== The clause both levels imply ===== *)

val clause = ``\P fn. fn_concretize_ptr_ok P fn``;

Theorem o2_ptr_ok_concretize_clause:
  o2_ptr_ok P fn ==> ^clause P fn
Proof
  strip_tac >> fs[o2_ptr_ok_def, fn_concretize_ptr_ok_def] >>
  `!inst. ptr_use_o2_ok P (fn_pv P fn) inst ==>
          ptr_use_static_o2_ok P (fn_pv P fn) inst` by
    (simp[ptr_use_o2_ok_def, ptr_use_static_o2_ok_def] >>
     metis_tac[]) >>
  `fn_static_o2_ptr_ok P fn` by
    (simp[fn_static_o2_ptr_ok_def] >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!i. MEM i (fn_insts fn) ==> _`
       (drule_then strip_assume_tac) >>
     gvs[] >> metis_tac[]) >>
  `!inst u w. MEM inst (fn_insts fn) /\
      MEM inst.inst_opcode [LT; GT; EQ] /\
      inst.inst_operands = [Var u; Var w] ==>
      (u IN fn_pv P fn <=> w IN fn_pv P fn)` by
    (rpt gen_tac >> strip_tac >>
     `ptr_use_o2_ok P (fn_pv P fn) inst` by
       (qpat_assum `!i. MEM i (fn_insts fn) ==> _`
          (drule_then strip_assume_tac) >>
        gvs[]) >>
     `~is_pointer_preserving_op inst.inst_opcode` by
       (fs[MEM, is_pointer_preserving_op_def]) >>
     qpat_x_assum `ptr_use_o2_ok P (fn_pv P fn) inst` mp_tac >>
     fs[MEM] >>
     simp[ptr_use_o2_ok_def, ptr_addr_only_def,
          memLocDefsTheory.mem_read_ops_def,
          memLocDefsTheory.mem_write_ops_def] >>
     metis_tac[]) >>
  fs[MEM] >> conj_tac >> first_assum ACCEPT_TAC
QED

(* ===== The input row up to the cut ===== *)

(* o1_ptr_safe_upto with the pointer clause Q, asked of the functions
   themselves only. *)
fun ptr_safe_cut Q = ``o1_ptr_safe_upto_of ^Q D lo n C vs``;

val mem_safe_cut = ``
  mem_inv (\ctx fn inst s. gas_cut n vs s ==> dload_headroom_ok ctx fn inst s)
    (C:venom_context) vs /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
     raw_mem_ok C fn inst s /\ dload_offset_ok C fn inst s)``;

val root_ok = ``
  o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs``;

(* ===== The three landed lemmas, generalised in place ===== *)

val prems = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc) view C C' /\
  concretize_view_mems_kept view C' /\
  o1_ctx_shape_at shape C /\ ^root_ok /\
  ^(ptr_safe_cut clause) /\ ^mem_safe_cut /\
  alloca_frontier_upto n C vs /\
  EVERY ssa_form C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\ eom < 2 ** 254 /\
  (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp)``;

fun landed th = #2 (dest_imp (concl (SPEC_ALL th)));

Theorem concretize_cut_taint_within:
  ^prems /\ o1_ctx_shape_at shape C' /\ dead_wf D ==> ^(landed focus_concretize_cut_taint_within)
Proof
  CONV_TAC (DEPTH_CONV ETA_CONV) >> strip_tac >>
  `o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C'` by
    (Cases_on `shape` >> fs[o2PassContractTheory.o1_ctx_shape_at_o1] >>
     metis_tac[o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2]) >>
  `ctx_inst_ids_distinct C` by fs[fnScheduleContextShapeTheory.o1_ctx_shape_at_components] >>
  drule_all focus_concretize_cut_taint_within >> simp[]
QED

Theorem concretize_cut_fields_cut_headroom:
  ^prems ==> ^(landed focus_concretize_cut_fields_cut_headroom)
Proof
  CONV_TAC (DEPTH_CONV ETA_CONV) >> strip_tac >>
  `o1_ctx_shape_at ShapeO2 C` by
    (Cases_on `shape` >> fs[o2PassContractTheory.o1_ctx_shape_at_o1] >>
     metis_tac[o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2]) >>
  `ctx_inst_ids_distinct C` by fs[fnScheduleContextShapeTheory.o1_ctx_shape_at_components] >>
  drule_all focus_concretize_cut_fields_cut_headroom >> simp[]
QED

Theorem concretize_cut_frame_access_block:
  ^prems /\ o1_ctx_shape_at shape C' ==>
  ^(landed focus_concretize_cut_frame_access_block)
Proof
  CONV_TAC (DEPTH_CONV ETA_CONV) >> strip_tac >>
  `o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C'` by
    (Cases_on `shape` >> fs[o2PassContractTheory.o1_ctx_shape_at_o1] >>
     metis_tac[o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2]) >>
  `ctx_inst_ids_distinct C` by fs[fnScheduleContextShapeTheory.o1_ctx_shape_at_components] >>
  mp_tac (SPEC_ALL focus_concretize_cut_frame_access_block) >> fs[]
QED

(* ===== The row ===== *)

(* The code half: concretize_stage_static_ptr_ok with the weaker clause. *)
Theorem concretize_stage_static_o2_ptr_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc) view C C' /\
  EVERY (fn_static_o2_ptr_ok P) C.ctx_functions ==>
  EVERY (fn_static_o2_ptr_ok P) C'.ctx_functions
Proof
  strip_tac >>
  `!observed supply fn out.
    fn_pass_step rpolicy (CFP_Simple VP_ConcretizeMemLoc) observed supply fn out /\
    fn_static_o2_ptr_ok P fn ==> fn_static_o2_ptr_ok P out.fpo_function` by
    (rpt strip_tac >>
     `!inst. MEM inst (fn_insts out.fpo_function) ==>
        MEM inst (fn_insts fn) \/
        (inst.inst_opcode = NOP /\ inst.inst_operands = []) \/
        (inst.inst_opcode = ASSIGN /\ ?w. inst.inst_operands = [Lit w])` by
       metis_tac[concretize_fn_pass_inst_cases] >>
     `fn_pv P out.fpo_function SUBSET fn_pv P fn` by
       metis_tac[concretize_fn_pass_fn_pv] >>
     `pre_fmp_syntax_ok fn ==> pre_fmp_syntax_ok out.fpo_function` by
       (strip_tac >> irule concretize_step_pre_fmp_syntax_ok >>
        fs[fn_static_o2_ptr_ok_def] >> metis_tac[affine_pointer_ops_empty_roots]) >>
     fs[fn_static_o2_ptr_ok_def] >> conj_tac
     >- (gen_tac >> strip_tac >>
         qpat_x_assum `!i. MEM i (fn_insts out.fpo_function) ==> _`
           (drule_then strip_assume_tac)
         >- (qpat_x_assum `!i. MEM i (fn_insts fn) ==> _`
               (drule_then strip_assume_tac)
             >- simp[] >>
             fs[ptr_use_static_o2_ok_def, SUBSET_DEF] >> metis_tac[]) >>
         fs[ptr_use_static_o2_ok_def]) >>
     fs[affine_pointer_ops_def, GSYM fn_pv_def, SUBSET_DEF] >>
     rpt gen_tac >> strip_tac >>
     `MEM inst (fn_insts out.fpo_function)` by
       (simp[fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >>
        metis_tac[]) >>
     first_x_assum drule >> strip_tac >> gvs[] >>
     `?bb'. MEM bb' fn.fn_blocks /\ MEM inst bb'.bb_instructions` by
       (gvs[fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >>
        metis_tac[]) >>
     metis_tac[]) >>
  fs[ctx_pass_stage_def, LIST_REL_EL_EQN, EVERY_EL] >> rpt strip_tac >>
  `n < LENGTH C.ctx_functions` by simp[] >>
  qpat_x_assum `!n. _ ==> ?observed s out. _`
    (qspec_then `n` mp_tac) >> simp[] >> strip_tac >>
  metis_tac[]
QED

(* The static half of cml_cut_stage below, over any root it is given. *)
Theorem concretize_cut_static_row:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37 (DROP 37 o2_fn_passes))
    C C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\
  EVERY (o2_fn_row_djmp_inv 36) C.ctx_functions /\
  (?names. callee_first names C.ctx_functions) /\
  dead_wf D /\ ^root_ok /\
  ^(ptr_safe_cut ``o2_ptr_ok``) /\ ^mem_safe_cut /\
  fmp_variant_room NONE C' vs /\ max_live_eom C' = SOME eom ==>
  fmp_free_ctx C' /\
  taint_within_upto F D n C' vs /\
  mem_inv (\ctx fn inst s. gas_cut n vs s ==> static_mem_ok eom ctx fn inst s)
    C' vs /\
  (!entry out.
     C'.ctx_entry = SOME entry /\ lookup_function entry C'.ctx_functions = SOME out ==>
     (!lbl bound. FLOOKUP out.fn_bb_eom lbl = SOME bound ==> bound <= eom) /\
     (!stk PG G tn fn inst s bound.
        frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
          vs C' stk PG G tn fn inst s /\ gas_cut n vs s /\
        FLOOKUP out.fn_bb_eom
          (if stk = [] then s.vs_current_bb else (LAST stk).cf_state.vs_current_bb) =
          SOME bound ==>
        decode_stop G tn fn s \/ access_ok bound G fn inst s)) /\
  ?P. EVERY (fn_static_o2_ptr_ok P) C'.ctx_functions /\
      !stk PG G tn fn inst s.
        frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
          vs C' stk PG G tn fn inst s /\ gas_cut n vs s ==>
        ptr_state_ok eom G tn fn inst s \/ decode_stop G tn fn s
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions /\ ctx_inst_ids_distinct C` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  `EVERY ssa_form C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
   EVERY fn_defs_reach_uses C.ctx_functions` by
    (fs[EVERY_MEM] >> metis_tac[o2_fn_row_36_ssa_facts]) >>
  `concretize_view_mems_kept
     (walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37 (DROP 37 o2_fn_passes)) C'` by
    (simp[concretizeAnalysisMetadataScheduleTheory.concretize_view_mems_kept_def] >>
     metis_tac[o2_walk_view_mems_kept]) >>
  `alloca_frontier_upto n C vs` by
    (rw[alloca_frontier_upto_def] >>
     drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
     first_x_assum drule >> simp[raw_mem_ok_def]) >>
  `eom < 2 ** 254 /\ (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp)` by
    fs[fmp_variant_room_def] >>
  `o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo n C vs` by
    (irule o1_ptr_safe_upto_of_mono >> qexists_tac `o2_ptr_ok` >>
     metis_tac[o2_ptr_ok_concretize_clause]) >>
  `EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\ fmp_free_ctx C` by
    fs[o1_ptr_safe_upto_of_def] >>
  `?P. EVERY (fn_static_o2_ptr_ok P) C.ctx_functions` by
    (qpat_assum `o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo n C vs`
       (strip_assume_tac o REWRITE_RULE [o1_ptr_safe_upto_of_def, ptr_discipline_upto_of_def]) >>
     qexists_tac `P` >> fs[EVERY_MEM, fn_concretize_ptr_ok_def]) >>
  `EVERY (\fn. EXISTS (\i. i.inst_opcode = SETFMP /\ pre_fmp_syntax_ok fn)
       (fn_insts fn) ==> affine_pointer_ops fn (ptr_roots (K {}) fn)) C.ctx_functions` by
    (fs[EVERY_MEM, fn_static_o2_ptr_ok_def] >> metis_tac[affine_pointer_ops_empty_roots]) >>
  `fmp_free_ctx C'` by (drule_all concretize_stage_fmp_free >> simp[]) >>
  `taint_within_upto F D n C' vs` by
    (drule_all focus_concretize_cut_taint_within >> simp[]) >>
  `mem_inv (\ctx fn inst s. gas_cut n vs s ==> static_mem_ok eom ctx fn inst s) C' vs` by
    (drule_all focus_concretize_cut_fields_cut_headroom >> simp[]) >>
  `EVERY (fn_static_o2_ptr_ok P) C'.ctx_functions` by
    (drule_all concretize_stage_static_o2_ptr_ok >> simp[]) >>
  mp_tac (Q.INST [`view` |-> `walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37 (DROP 37 o2_fn_passes)`]
    (SPEC_ALL focus_concretize_cut_frame_access_block)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  asm_rewrite_tac[] >> conj_tac
  >- (rpt strip_tac
      >- (irule concretizeStageBlockEndTheory.concretize_stage_block_end_le_max_live >>
          metis_tac[]) >>
      metis_tac[]) >>
  qexists_tac `P` >> simp[] >> rpt strip_tac >>
  simp[ptr_state_ok_def] >> metis_tac[]
QED

(* The half of cml_cut_stage beside concretize_cut_static_row, under the
   hypotheses of cml_cut_stage. *)
Theorem concretize_cut_runs_agree:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37 (DROP 37 o2_fn_passes))
    C C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\
  EVERY (o2_fn_row_djmp_inv 36) C.ctx_functions /\
  (?names. callee_first names C.ctx_functions) /\
  dead_wf D /\ o1_run_state_ok vs /\ o2_safe_cut D lo n C vs /\
  fmp_variant_room NONE C' vs ==>
  runs_agree_upto D n C C' vs
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions /\ ctx_inst_ids_distinct C` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  `alloca_frontier_upto n C vs` by metis_tac[o2_safe_cut_alloca_frontier] >>
  `EVERY ssa_form C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
   EVERY fn_defs_reach_uses C.ctx_functions` by
    (fs[EVERY_MEM] >> metis_tac[o2_fn_row_36_ssa_facts]) >>
  `EVERY pre_fmp_syntax_ok C.ctx_functions` by
    (fs[EVERY_MEM, o2_fn_row_djmp_inv_def, o2_fn_row_def] >> metis_tac[]) >>
  `concretize_view_mems_kept
     (walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37 (DROP 37 o2_fn_passes)) C'` by
    (simp[concretizeAnalysisMetadataScheduleTheory.concretize_view_mems_kept_def] >>
     metis_tac[o2_walk_view_mems_kept]) >>
  `o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo n C vs` by
    (fs[o2_safe_cut_def, ptr_run_where_def, o1_ptr_safe_upto_of_def,
        ptr_discipline_upto_of_def, EVERY_MEM] >>
     metis_tac[o2_ptr_ok_concretize_clause]) >>
  `reserved_intervals_wf C.ctx_global_reserved` by fs[o2_safe_cut_def] >>
  `?eom. max_live_eom C' = SOME eom` by
    metis_tac[concretize_stage_max_live_eom] >>
  `(!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
   (ctx_has_dalloca C ==> ?eom. max_live_eom C' = SOME eom /\
                               eom <= w2n vs.vs_initial_fmp)` by
    (fs[fmp_variant_room_def] >> metis_tac[]) >>
  `o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
   code_layout_valid vs` by fs[o1_run_state_ok_def] >>
  `EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\ fixed_region_reserved lo C /\
   ptr_discipline_upto_of F fn_concretize_ptr_ok lo n C vs /\
   taint_within_upto F D n C vs` by fs[o1_ptr_safe_upto_of_def] >>
  `!fuel. ends_before n vs (run_context fuel C vs) ==>
     dead_result_rel D (run_context fuel C vs) (run_context fuel C' vs) /\
     (!post tpost. run_context fuel C vs = Abort Revert_abort post /\
       run_context fuel C' vs = Abort Revert_abort tpost ==>
       tpost.vs_returndata = post.vs_returndata)` by
    (gen_tac >> mp_tac (Q.INST [
       `view` |-> `walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37 (DROP 37 o2_fn_passes)`]
       (SPEC_ALL concretizeLayoutStageSimulationTheory.layout_stage_terminating_context_rel_payload)) >> simp[] >> metis_tac[]) >>
  PURE_REWRITE_TAC [runs_agree_upto_def] >> rpt conj_tac
  >- (rpt strip_tac >> first_x_assum (qspec_then `fuel` mp_tac) >> simp[])
  >- (rpt strip_tac >>
      `ends_before n vs (run_context fuel C vs)` by simp[concretizeLayoutCutSafeTheory.ends_before_def] >>
      qpat_assum `!fuel. ends_before n vs (run_context fuel C vs) ==> _`
        (qspec_then `fuel` (fn th => strip_assume_tac
          (MATCH_MP th (ASSUME ``ends_before n vs (run_context fuel C vs)``)))) >>
      qpat_assum `run_context fuel C vs = Abort Revert_abort u` (fn eq =>
        qpat_assum `dead_result_rel D (run_context fuel C vs) _`
          (mp_tac o MATCH_MP dead_result_rel_revert_arm o REWRITE_RULE [eq])) >>
      strip_tac >> goal_assum (drule_at Any) >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `prefix = if n <= LENGTH vs.vs_gas_readings then TAKE n evs else evs` >>
  qabbrev_tac `m = if n <= LENGTH vs.vs_gas_readings then MIN n (LENGTH evs)
                       else LENGTH evs` >>
  `prefix = TAKE m evs` by
    (rw[Abbr `prefix`, Abbr `m`, arithmeticTheory.MIN_DEF] >>
     simp[TAKE_LENGTH_TOO_LONG]) >>
  `m <= LENGTH evs /\ (m <= n \/ LENGTH vs.vs_gas_readings < n)` by
    (simp[Abbr `m`, arithmeticTheory.MIN_DEF] >> decide_tac) >>
  `o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo m C vs /\
   alloca_frontier_upto m C vs` by metis_tac[o2_run_half_cut_transfer] >>
  mp_tac (Q.INST [
    `view` |-> `walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37 (DROP 37 o2_fn_passes)`,
    `n` |-> `m`,
    `s` |-> `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`]
    (SPEC_ALL concretizeLayoutStageSimulationTheory.layout_stage_prefix_events_eventually)) >>
  simp[] >> strip_tac >>
  qpat_x_assum `lbl' = lbl` SUBST_ALL_TAC >>
  qpat_x_assum `!fuel'. fuel0 <= fuel' ==> _`
    (qspec_then `fuel0` mp_tac) >> simp[] >> strip_tac >>
  qexistsl_tac [`fuel0`,
    `DROP m (gas_events_blocks fuel0 C' fn'
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>))`] >>
  qmatch_goalsub_abbrev_tac `DROP m actual` >>
  `TAKE m actual = TAKE m evs` by simp[Abbr `actual`] >>
  qpat_assum `TAKE m actual = TAKE m evs`
    (fn eq => ONCE_REWRITE_TAC [GSYM eq]) >>
  simp[]
QED

(* ConcretizeMemLoc, one text for the run before the n-th reading and for the
   whole run, at n = SUC (LENGTH vs.vs_gas_readings).  It concludes what
   input_cut in o2FmpCutFormScratch asks of the run, over
   fn_static_o2_ptr_ok, and not o1_static_inv.
   Suppliers at the whole run: o2_safe_cut_whole for the safety and
   runs_agree_upto_whole for the observations; the static end exists by
   concretize_stage_max_live_eom. *)
val cml_static = snd (dest_imp (concl (SPEC_ALL concretize_cut_static_row)));

Theorem cml_cut_stage:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy 37 (DROP 37 o2_fn_passes))
    C C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\
  EVERY (o2_fn_row_djmp_inv 36) C.ctx_functions /\
  (?names. callee_first names C.ctx_functions) /\
  dead_wf D /\ o1_run_state_ok vs /\ o2_safe_cut D lo n C vs /\
  fmp_variant_room NONE C' vs ==>
  (?eom. max_live_eom C' = SOME eom /\ ^cml_static) /\
  runs_agree_upto D n C C' vs
Proof
  strip_tac >> conj_tac
  >- (`reserved_intervals_wf C.ctx_global_reserved` by fs[o2_safe_cut_def] >>
      `?eom. max_live_eom C' = SOME eom` by
        metis_tac[concretize_stage_max_live_eom] >>
      qexists_tac `eom` >> simp[] >>
      `o1_ptr_safe_upto_of o2_ptr_ok D lo n C vs` by
        (fs[o2_safe_cut_def, o1_ptr_safe_upto_of_def,
            ptr_discipline_upto_of_def, ptr_run_where_def, EVERY_MEM] >>
         metis_tac[]) >>
      `mem_inv (\ctx fn inst s. gas_cut n vs s ==>
           dload_headroom_ok ctx fn inst s) C vs /\
       (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
          raw_mem_ok C fn inst s /\ dload_offset_ok C fn inst s)` by
        (fs[o2_safe_cut_def, mem_inv_raw_reachable] >> metis_tac[]) >>
      `o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
       code_layout_valid vs` by fs[o1_run_state_ok_def] >>
      irule concretize_cut_static_row >> metis_tac[]) >>
  metis_tac[concretize_cut_runs_agree]
QED
