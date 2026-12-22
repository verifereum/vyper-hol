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
  o2FnRowCheck o2PtrRow o2PassContract o1PassContract o1SafeUpto
  ptrStaticDiscipline ptrDiscipline pointerConfinedDefs taintAgreeReadWindow
  lowerDloadDefs unitMemInv unitTransformDefs contextRawReachable
  passSimulationDefs venomPassSchedule venomExecSemantics venomWf venomInst
  venomState list

(* ===== The clause both levels imply ===== *)

(* What the proofs over ConcretizeMemLoc read of fn_ptr_ok.  Against it: an
   operand may be the only use at both addresses of one instruction, and
   there is no clause on labels in ADD and SUB or on observed definitions. *)
val clause = ``
  \P (fn:ir_function).
    fn.fn_forced_alloc_positions = FEMPTY /\
    fn_static_o2_ptr_ok P fn /\ phi_ptr_ok P fn /\
    (!inst u w.
       MEM inst (fn_insts fn) /\ MEM inst.inst_opcode [LT; GT; EQ] /\
       inst.inst_operands = [Var u; Var w] ==>
       (u IN fn_pv P fn <=> w IN fn_pv P fn)) /\
    (!inst ops v.
       MEM inst (fn_insts fn) /\ mem_write_ops inst = SOME ops /\
       ops.iao_ofst = Var v ==>
       ~(v IN pointer_derived_vars fn (alloca_roots fn) /\
         v IN pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn)))``;

Theorem fn_ptr_ok_concretize_clause:
  fn_ptr_ok P fn ==> ^clause P fn
Proof
  cheat
QED

Theorem o2_ptr_ok_concretize_clause:
  o2_ptr_ok P fn ==> ^clause P fn
Proof
  cheat
QED

(* ===== The input row up to the cut ===== *)

(* o1_ptr_safe_upto with the pointer clause Q, asked of the functions
   themselves only. *)
fun ptr_safe_cut Q = ``
  reserved_intervals_wf C.ctx_global_reserved /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  fmp_free_ctx C /\ fixed_region_reserved lo C /\
  lo <= vs.vs_alloca_next /\
  (?P. EVERY (^Q P) C.ctx_functions) /\
  (!stk PG G tn fn inst s.
     frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
       vs C stk PG G tn fn inst s /\ gas_cut n vs s ==>
     (ptr_state_ok lo G tn fn inst s \/ decode_stop G tn fn s) /\
     allocas_from lo s /\
     (ctx_has_dalloca C ==> allocas_below_fmp s)) /\
  taint_within_upto F D n C vs``;

val mem_safe_cut = ``
  mem_inv (\ctx fn inst s. gas_cut n vs s ==> dload_headroom_ok ctx fn inst s)
    (C:venom_context) vs /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
     raw_mem_ok C fn inst s /\ dload_offset_ok C fn inst s)``;

val root_ok = ``
  o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs``;

(* ===== The three landed lemmas, generalised in place ===== *)

(* All that is read of the view: the callees seen have the memory uses of
   the output's callees. *)
val view_mems_kept = ``
  !fn observed name g'.
    view (C':venom_context) (fn:ir_function) (observed:compilation_unit) /\
    MEM name (fn_invoke_targets fn) /\
    lookup_function name C'.ctx_functions = SOME g' ==>
    ?g. lookup_function name observed.cu_context.ctx_functions = SOME g /\
        g.fn_name = g'.fn_name /\ g.fn_mems_used = g'.fn_mems_used``;

val prems = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc) view C C' /\
  ^view_mems_kept /\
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
  cheat
QED

Theorem concretize_cut_fields_cut_headroom:
  ^prems ==> ^(landed focus_concretize_cut_fields_cut_headroom)
Proof
  cheat
QED

Theorem concretize_cut_frame_access_block:
  ^prems /\ o1_ctx_shape_at shape C' ==>
  ^(landed focus_concretize_cut_frame_access_block)
Proof
  cheat
QED

(* ===== The row ===== *)

(* The code half: concretize_stage_static_ptr_ok with the weaker clause. *)
Theorem concretize_stage_static_o2_ptr_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc) view C C' /\
  EVERY (fn_static_o2_ptr_ok P) C.ctx_functions ==>
  EVERY (fn_static_o2_ptr_ok P) C'.ctx_functions
Proof
  cheat
QED

(* The static half of cml_run_stage with every run fact inside the cut. *)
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
  cheat
QED
