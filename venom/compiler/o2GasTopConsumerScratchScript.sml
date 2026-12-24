(*
 * Scratch statements: the consumer of o2_gas_chain for the gas top, in the
 * form the events path reads.  Every Theorem here is a statement only, its
 * proof is `cheat`.
 *
 * The events path holds, for each readings list, one fuel, a count n of the
 * source's events and the source's safety up to n.  Nothing here speaks of a
 * run that ends.
 *
 * Static entries are out: o1_run_state_ok excludes them.  O1's top takes
 * o1_initial_state_ok with a cc_static premise beside it, in
 * focus_producer_finalizer_static_own and
 * focus_finalizer_selected_request_replay_own.
 *)
Theory o2GasTopConsumerScratch
Ancestors
  o2GasChain o2RunStagesScratch o2PrefixStageFold o2StretchStageFold
  o1SafeUpto o2PtrRow o2PtrRowBase o2DseStale o2DynRootsDefs
  o2FmpLoweringHandoffDefs o2MiddleStretchDefs loadElimSites
  gasEventPadding gasEvents o2PolicySpec o2FnRowCheck o2PassContract
  o1PassContract o1PassLift o2UnitShapeDefs unitShapeDefs unitMemInv
  ptrDiscipline decodeStopReach frameExecutionHistory lowerDloadDefs
  dftGasFromListTraceDefs unitTransformDefs fcgDefs irSupply
  venomPipelineRunner venomWf venomExecSemantics venomInst venomState
  functionInlinerContract paramLayout
  o2MemMergeDloadAbsenceTrial venomPassSchedule
  compileUnit[qualified,ignore_grammar]
  vyperTypeContract[qualified,ignore_grammar] rich_list list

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

(* ===== The site facts at 16 and 25 (ii) ===== *)

(* le_sites_ok on the visits before the n-th reading.  Readings only shrink
   along a run, so those visits are a prefix of the trace. *)
Definition le_sites_upto_def:
  le_sites_upto n vs0 X fn s <=>
    !fuel vs rest.
      frame_visits [] (trace_function fuel X fn s) = vs ++ rest /\
      EVERY (\(e,f,inst,t). gas_cut n vs0 t) vs ==>
      dyn_sep vs /\
      (!k. k < LENGTH vs ==> le_static_sites_ok fn vs k) /\
      EVERY (\(e,f,inst,t). le_static_access_ok fn inst t) vs
End

Definition o2_stale_run_upto_def:
  o2_stale_run_upto n C vs <=>
    !stk PG G tn fn inst s hs h.
      frame_history vs C stk PG G tn fn inst s hs h /\
      frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG G tn fn inst s /\ gas_cut n vs s ==>
      dse_stale_access_ok (dse_stale_vars fn PG h) inst s
End

(* The restore discipline over the window that allows PHIs, as
   o2_restore_discipline_of_inl concludes it. *)
val discipline =
  mk_abs (``fn:ir_function``, snd (dest_imp (concl o2_restore_discipline_of_inl)));

(* o2_stale_run_ok_from_o2_restore before the n-th reading. *)
Theorem o2_stale_run_upto_of_safe:
  EVERY ^discipline C.ctx_functions /\ o1_ctx_shape_at ShapeO2 C /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ o2_safe_cut D lo n C vs ==>
  o2_stale_run_upto n C vs
Proof
  cheat
QED

(* o2_early_le_sites_ok before the n-th reading.  Its premises are the cut
   safety and rows, so neither site fact is asked of the top. *)
Theorem le_sites_upto_of_safe:
  o1_ctx_shape_at ShapeO2 C /\ EVERY wf_ssa C.ctx_functions /\
  o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\
  o2_safe_cut D lo n C vs /\ o2_stale_run_upto n C vs /\
  frame_reachable_while F (\G tn fn inst u. T) vs C stk PG G tn fn inst u /\
  fn_entry_state fn u ==>
  le_sites_upto n vs C fn u
Proof
  cheat
QED

(* ===== The entry at 56 (v) ===== *)

(* The entry function and its label from the shape at 56, which the schedule
   concludes at every stage. *)
Theorem o2_entry_at_56:
  o1_ctx_shape_at ShapeO2 (all_at C form 56) /\ C.ctx_entry = SOME name /\
  (!p g. MEM p [0; 56] /\ MEM g (ctx_fn_names C) ==> (form p g).fn_name = g) /\
  lookup_function name (all_at C form 0).ctx_functions = SOME fn ==>
  ?lbl. (all_at C form 56).ctx_entry = SOME name /\
        lookup_function name (all_at C form 56).ctx_functions =
          SOME (form 56 name) /\
        fn_entry_label (form 56 name) = SOME lbl
Proof
  cheat
QED

(* ===== The cut index (iv) ===== *)

(* The source has made m events and the target the kept ones of them.  Before
   the target's k-th reading the source is before its n-th.  The converse
   fails when the pass deletes the last events before n. *)
Theorem gas_cut_of_kept:
  k = LENGTH (FILTER (\e. ~del e) (TAKE n evs)) /\
  k <= LENGTH w.vs_gas_readings /\
  s.vs_gas_readings = DROP m vs.vs_gas_readings /\
  t.vs_gas_readings =
    DROP (LENGTH (FILTER (\e. ~del e) (TAKE m evs))) w.vs_gas_readings /\
  gas_cut k w t ==>
  gas_cut n vs s
Proof
  cheat
QED

(* ===== The consumer ===== *)

fun entry s l =
  ``^s with <|vs_prev_bb := NONE; vs_current_bb := ^l; vs_inst_idx := 0|>``;

val del = ``\e:string # num.
  ?p. MEM p [28; 33; 36; 45; 50; 55] /\
      ~?i. MEM i (fn_insts (form p (FST e))) /\ i.inst_id = SND e``;

val kept = ``\e:string # num.
  ~?p. MEM p [28; 33; 36; 45; 50; 55] /\
       ~?i. MEM i (fn_insts (form p (FST e))) /\ i.inst_id = SND e``;

(* o2_gas_chain's code hypotheses without its label at 56, which is a
   conclusion below. *)
val code_hyps =
  let
    val hyps = strip_conj (fst (dest_imp (concl o2_gas_chain)))
    val label = ``!name. C.ctx_entry = SOME name ==>
                         ?lbl. fn_entry_label (form 56 name) = SOME lbl``
    val rest = filter (not o aconv label) hyps
    val _ = length rest + 1 = length hyps orelse raise Fail "label not found"
  in list_mk_conj rest end;

val source_events = ``
  gas_events_blocks fuel (all_at C form 0) fn
    ^(entry ``vs:venom_state`` ``lbl:string``)``;

(* The facts of one readings list: vs is the source's entry state with that
   list, w the target's, and they agree on the first n events.
   Suppliers:
   - the discipline at 16 and 25: lowered_, prewalk_ and
     inliner_inl_restore_discipline to the walk's input, and the pass carries
     of o2RunStagesScratch; the carries 1 to 16 and 17 to 25 are not joined.
     It is a code antecedent gated by two reviews, the candidates review and
     the separation review: nothing is proved under it before both;
   - the shape at 56: the schedule's;
   - o2_safe_cut, the entry and n <= LENGTH: o2_pre_walk_upto below;
   - the agreement of the readings: no supplier.  The events path chooses the
     source's list from the target's and must pad it at the deleted events. *)
val upto_hyps = ``
  ^code_hyps /\
  o1_ctx_shape_at ShapeO2 (all_at C form 56) /\
  (!k. MEM k [16; 25] ==> EVERY ^discipline (all_at C form k).ctx_functions) /\
  o1_run_state_ok w /\
  (!k. k <= 37 ==> ctx_labels_bound (all_at C form k) w.vs_labels) /\
  "code_end" IN FDOM w.vs_labels /\
  (!ds. MEM ds (sections:data_section list) ==> ds.ds_label IN FDOM w.vs_labels) /\
  (!fn i l. MEM fn (all_at C form 28).ctx_functions /\ MEM i (fn_insts fn) /\
     MEM (Label l) (inst_value_operands i) ==>
     IS_SOME (FLOOKUP w.vs_labels l)) /\
  LENGTH w.vs_call_ctx.cc_calldata < dimword (:256) /\
  fmp_variant_room (SOME fmp) (all_at C form 56) w /\
  fmp_variant (SOME fmp) vs w /\
  dead_wf D /\ o2_safe_cut D lo n (all_at C form 0) vs /\
  C.ctx_entry = SOME name /\
  lookup_function name (all_at C form 0).ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  n <= LENGTH ^source_events /\
  gas_event_pad ^del (TAKE n ^source_events)
    vs.vs_gas_readings w.vs_gas_readings``;

(* At some fuel the context at 56 emits, first and in order, the kept ones
   among the source's first n events.  o2_gas_chain at one fuel and one
   readings list, with the safety asked only up to n. *)
Theorem o2_gas_chain_upto:
  ^upto_hyps ==>
  ?fuel' fn' lbl' extra.
    (all_at C form 56).ctx_entry = SOME name /\
    lookup_function name (all_at C form 56).ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl' /\
    gas_events_blocks fuel' (all_at C form 56) fn'
      ^(entry ``w:venom_state`` ``lbl':string``) =
    FILTER ^kept (TAKE n ^source_events) ++ extra
Proof
  cheat
QED

(* No DLOAD at 42, MemMerge's input, from upto_hyps' own code facts: the row at
   30, the stages to 37 and the stretch's steps to 42.
   Supplier: o2_no_dload_memmerge_input (o2MemMergeDloadAbsenceTrial, not on
   this branch), at f = form 30 g and target = form 42 g.  It counts positions
   the same way: its twelve steps are EL 30 to EL 41 of o2_fn_passes, and
   form 42 is what step 41 returns.  It speaks of one function's fn_steps, so
   what is left here is to chain the stages into them. *)
Theorem o2_no_dload_form_42:
  (!k. 30 <= k /\ k < 37 ==>
     ?view. ctx_pass_stage rpolicy (EL k o2_fn_passes) view
              (all_at C form k) (all_at C form (SUC k))) /\
  EVERY (o2_fn_row_djmp_inv 30) (all_at C form 30).ctx_functions /\
  (!p g. 38 <= p /\ p <= 42 /\ MEM g (ctx_fn_names C) ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g) ==>
  !g. MEM g (ctx_fn_names C) ==>
      EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
        (fn_insts (form 42 g))
Proof
  strip_tac >> gen_tac >> strip_tac >>
  `?j. j < LENGTH C.ctx_functions /\
       g = (EL j C.ctx_functions).fn_name` by
    metis_tac[ctx_fn_names_def, MEM_MAP, MEM_EL] >>
  `o2_fn_row 30 (form 30 g)` by
    (qpat_x_assum `EVERY (o2_fn_row_djmp_inv 30) _` mp_tac >>
     simp[all_at_def, EVERY_EL, EL_MAP] >>
     disch_then (qspec_then `j` mp_tac) >> simp[o2_fn_row_djmp_inv_def]) >>
  `!k. 30 <= k /\ k < 42 ==>
       ?seen s out. fn_pass_step rpolicy (EL k o2_fn_passes) seen s (form k g) out /\
                    out.fpo_function = form (SUC k) g` by
    (gen_tac >> strip_tac >> Cases_on `k < 37`
     >- (qpat_x_assum `!i. _ ==> ?view. ctx_pass_stage _ _ view _ _`
           (qspec_then `k` mp_tac) >> simp[] >>
         simp[ctx_pass_stage_def, all_at_def, LIST_REL_EL_EQN, EL_MAP] >>
         strip_tac >> first_x_assum (qspec_then `j` mp_tac) >>
         simp[] >> metis_tac[]) >>
     qpat_x_assum `!p g. _ ==> ?seen s out. fn_pass_step _ _ seen s _ out /\ _`
       (qspecl_then [`SUC k`, `g`] mp_tac) >>
     impl_tac >- (simp[] >> decide_tac) >> simp[]) >>
  `LENGTH o2_fn_passes = 60` by EVAL_TAC >>
  `!n k. 30 <= k /\ k + n <= 42 ==>
         fn_steps rpolicy (TAKE n (DROP k o2_fn_passes))
           (form k g) (form (k + n) g)` by
    (Induct >- simp[fn_steps_def] >>
     gen_tac >> strip_tac >>
     `DROP k o2_fn_passes = EL k o2_fn_passes :: DROP (SUC k) o2_fn_passes` by
       (irule DROP_CONS_EL >> decide_tac) >>
     simp[fn_steps_def] >>
     `30 <= SUC k /\ SUC k + n <= 42 /\ k < 42 /\
      SUC k + n = k + SUC n` by decide_tac >>
     metis_tac[]) >>
  qpat_x_assum `!n k. _ ==> fn_steps _ _ _ _`
    (qspecl_then [`12`, `30`] mp_tac) >> simp[] >>
  metis_tac[o2_no_dload_memmerge_input]
QED

(* The guard at 56 (iii).  o2_safe_cut stops at 37: fmp_free_ctx fails after
   FmpLowering.  From there the guard is the lowered row before the k-th
   reading, k the number of kept events: what O1's
   post_fmp_stages_cut_lowered_memory carries.  Reader: the stages at 57 to 60
   and codegen, which have no text at a cut.
   The three code facts are what o2_stretch_lowered_row_cut asks beyond
   upto_hyps: the row at 56 is the schedule's, the absence of DLOAD at 42 is
   o2_no_dload_form_42's, and the layout at 55 follows from upto_hyps' row at
   55, whose R12 is canonical_param_prefix, by
   canonical_param_prefix_param_layout_ok (paramLayout). *)
Theorem o2_lowered_cut_56:
  ^upto_hyps /\
  (!g. MEM g (ctx_fn_names C) ==>
     o2_fn_row_djmp_inv 56 (form 56 g) /\ param_layout_ok (form 55 g) /\
     EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
       (fn_insts (form 42 g))) /\
  max_live_eom (all_at C form 56) = SOME eom /\
  (w2n w.vs_initial_fmp = 0 \/ eom < w2n w.vs_initial_fmp) /\
  k = LENGTH (FILTER ^kept (TAKE n ^source_events)) /\
  k <= LENGTH w.vs_gas_readings ==>
  mem_inv (\ctx fn inst s. gas_cut k w s ==> lowered_mem_fact eom ctx fn inst s)
    (all_at C form 56) w
Proof
  cheat
QED

(* ===== From the lowering's output to the walk's input (vii) ===== *)

(* focus_source_pre_walk_prefix over the O2 pre-walk stages and the prune.
   An event names its function and instruction id, and the inliner gives a
   copied site its caller's name and a fresh id.  So the first n events are
   equal through a map of sites, which the code fixes before any readings
   list.  No supplier: no lemma follows events through the inliner.
   The source is asked more than O1's top gives, which is o1_safe_upto.  Once
   a callee is inlined its body runs with its caller's taint, so the pointer
   and taint clauses are asked at T as well; and the last two clauses are
   inliner_o2_input_memory_ok_at's before the n-th reading.  These four have
   no supplier at a cut.

   The inliner lays a callee's frame inside its caller's and copies its
   DLOADs, so a state that fits the lowered unit need not fit the walk.
   inliner_room is what function_inliner_pass_correct_for_guard_at asks of the
   inliner's output, pre.cu_context, with its two clauses on dynamic
   allocation asked before the n-th reading.  inlined_allocas_fit stays uncut:
   its supplier is static, o2_inliner_output_frontier_bound with the bound on
   vs.vs_alloca_next that o2_start_state_fmp gives.  o1_source_unit_ok,
   unit_entry_no_params, unit_defs_reach_uses and unit_fmp_unsealed follow
   from the lowering premise: lower_vyper_runtime_unit_source_unit_ok_mods and
   lowered_deploy_unit_source_shape_mods, and
   lower_vyper_runtime_unit_raw_shape_mods and its deploy twin. *)
val inliner_room = ``
  inlined_allocas_fit vs (pre:compilation_unit).cu_context /\
  mem_inv (\ctx fn inst s.
    gas_cut n vs s ==>
    dalloca_no_wrap inst s /\
    s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
    (ctx_has_dalloca ctx ==> w2n s.vs_fmp < 2 ** 254)) pre.cu_context vs``;

Theorem o2_pre_walk_upto:
  (if deploy then compileUnit$lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else compileUnit$lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  vyperTypeContract$check_contract deploy layouts addr mods = SOME art /\
  vyperTypeContract$exports_ok layouts addr mods exps /\ unit_wf unit /\
  run_pipeline_stages rp o2_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,supply) /\
  reachable_fcg_acyclic pre.cu_context (fcg_analyze pre.cu_context) /\
  walk = (prune_unit_fcg_unreachable pre
            (fcg_analyze pre.cu_context)).cu_context /\
  (!fn. MEM fn unit.cu_context.ctx_functions ==>
        LENGTH (fn_insts fn) < dimword (:256)) /\
  unit.cu_context.ctx_entry = SOME name /\
  lookup_function name unit.cu_context.ctx_functions = SOME entryfn /\
  fn_entry_label entryfn = SOME lbl ==>
  ?origin:string # num -> string # num.
    !D lo n vs fuel.
      dead_wf D /\ o1_run_state_ok vs /\ ^inliner_room /\
      o1_safe_upto D lo n unit.cu_context vs /\
      ptr_discipline_upto T lo n unit.cu_context vs /\
      taint_within_upto T D n unit.cu_context vs /\
      (!stk PG G tn fn inst s.
         frame_reachable_while T (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
           vs unit.cu_context stk PG G tn fn inst s /\ gas_cut n vs s ==>
         (ptr_state_ok lo G tn fn inst s \/ cut_safe_decode_stop G tn fn s) /\
         allocas_from lo s /\
         (ctx_has_dalloca unit.cu_context ==> allocas_below_fmp s)) /\
      (!fn inst s.
         raw_reachable vs unit.cu_context fn inst s /\ gas_cut n vs s ==>
         inst_mem_below_frontiers inst s \/ in_revert_forward fn s \/
         cut_safe_decode_read_at fn inst s) /\
      n <= LENGTH (gas_events_blocks fuel unit.cu_context entryfn
                     ^(entry ``vs:venom_state`` ``lbl:string``)) ==>
      o2_safe_cut D lo n walk vs /\
      ?fuel' fn' lbl'.
        walk.ctx_entry = SOME name /\
        lookup_function name walk.ctx_functions = SOME fn' /\
        fn_entry_label fn' = SOME lbl' /\
        n <= LENGTH (gas_events_blocks fuel' walk fn'
                       ^(entry ``vs:venom_state`` ``lbl':string``)) /\
        MAP origin (TAKE n (gas_events_blocks fuel' walk fn'
                       ^(entry ``vs:venom_state`` ``lbl':string``))) =
        TAKE n (gas_events_blocks fuel unit.cu_context entryfn
                  ^(entry ``vs:venom_state`` ``lbl:string``))
Proof
  cheat
QED
