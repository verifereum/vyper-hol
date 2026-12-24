(*
 * Scratch statements: the run driver with a filter on the states it speaks
 * of, the readings of paired states, and the clause of one stage kind
 * (RemoveUnused at 28, 33 and 36) before the n-th reading, up to
 * o2_gas_chain_upto.  Every Theorem here is a statement only, its proof is
 * `cheat`.
 *
 * Nothing here is a second body beside the whole-run texts: each filtered
 * definition gives today's at the filter that is always true, and gas_cut n
 * is always true at n above the length of the readings list.
 *)
Theory o2CutFilterScratch
Ancestors
  o2GasTopConsumerScratch o2GasCutRowsScratch o2GasChain o2PrefixStageFold
  o2StretchStageFold o2RunRemoveUnusedKeepGas o2RunRemoveUnusedDrop
  o2TransportDrop o2DsePair o2StaleRunCarry o2DseStale o2PtrRunDriver
  o2PtrRow o2PtrRowBase o2UnitShapeDefs o1SafeUpto o1PassContract o1PassLift
  o2PassContract o2FnRowCheck o1ContractLowerDloadTaint ptrDiscipline
  removeUnusedDefs removeUnusedProofs lowerDloadDefs unitShapeDefs unitMemInv
  unitTransformDefs contextRawReachable decodeStopReach decodeAbortDefs
  frameExecutionHistory gasEventPadding gasEvents gasOracleReplay
  o2MiddleStretchDefs o2FmpLoweringHandoffDefs venomPassSchedule venomWf
  venomExecSemantics venomInst venomState rich_list list

val not_stopped = ``\G tn fn (i:instruction) s. ~decode_stop G tn fn s``;

(* ===== The filtered run driver ===== *)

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

Definition boundary_run_ok_where_def:
  boundary_run_ok_where src_ok retaint lo vs C B <=>
    !stk PG G tn fn i s stk' PG' G' tn' fn' j t.
      frame_reachable_while retaint (\G tn fn i s. ~decode_stop G tn fn s)
        vs C stk PG G tn fn i s /\ src_ok s /\
      B stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
      ~decode_stop G tn fn s /\ ptr_state_ok lo G tn fn i s ==>
      (ptr_state_ok lo G' tn' fn' j t \/ decode_stop G' tn' fn' t) /\
      alloc_bound_ok s t
End

Definition pulls_back_plain_where_def:
  pulls_back_plain_where tgt_ok E retaint vs vs' C C' B <=>
    !stk PG G tn fn i s.
      frame_reachable_while retaint (\G tn fn i s. ~decode_stop G tn fn s)
        vs' C' stk PG G tn fn i s /\ tgt_ok s ==>
      pullback_at retaint (\G tn fn i s. ~decode_stop G tn fn s) vs C
        (\stk PG G tn fn i s stk' PG' G' tn' fn' j t.
           B stk PG G tn fn i s stk' PG' G' tn' fn' j t /\ E s t)
        stk PG G tn fn i s
End

Definition boundary_union_ok_where_def:
  boundary_union_ok_where src_ok retaint lo vs C B <=>
    !stk PG G tn fn i s stk' PG' G' tn' fn' j t.
      frame_reachable_while retaint (\G tn fn i s. ~decode_stop G tn fn s)
        vs C stk PG G tn fn i s /\ src_ok s /\
      B stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
      (ptr_state_ok lo G tn fn i s \/ decode_stop G tn fn s) ==>
      (ptr_state_ok lo G' tn' fn' j t \/ decode_stop G' tn' fn' t) /\
      t.vs_fmp = s.vs_fmp /\ t.vs_initial_fmp = s.vs_initial_fmp /\
      t.vs_alloca_next <= s.vs_alloca_next /\
      (allocas_from lo s ==> allocas_from lo t) /\
      (ctx_has_dalloca C /\ allocas_below_fmp s ==> allocas_below_fmp t)
End

(* The stale fact's pull-back.  stale_boundary_ok speaks of one pair and
   needs no filter. *)
Definition hist_pulls_back_where_def:
  hist_pulls_back_where tgt_ok E vs vs' C C' H <=>
    !stk' PG' G' tn' fn' j t hs' h'.
      frame_history vs' C' stk' PG' G' tn' fn' j t hs' h' /\
      frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
        vs' C' stk' PG' G' tn' fn' j t /\ tgt_ok t ==>
      (!stale. dse_stale_access_ok stale j t) \/
      ?stk PG G tn fn i s hs h.
        frame_history vs C stk PG G tn fn i s hs h /\
        frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
          vs C stk PG G tn fn i s /\
        H (fn,PG,h,i,s) (fn',PG',h',j,t) /\ E s t
End

(* Today's texts are the instances whose filter is always true. *)
Theorem run_driver_always_true:
  (!retaint lo C vs.
     ptr_run_where (K T) retaint lo C vs <=> ptr_run_ok retaint lo C vs) /\
  (!retaint vs vs' C C' B.
     pulls_back_where (K T) (K (K T)) retaint vs vs' C C' B <=>
     pulls_back retaint vs vs' C C' B) /\
  (!retaint lo vs C B.
     boundary_run_ok_where (K T) retaint lo vs C B <=>
     boundary_run_ok retaint lo vs C B) /\
  (!retaint vs vs' C C' B.
     pulls_back_plain_where (K T) (K (K T)) retaint vs vs' C C' B <=>
     pulls_back_plain retaint vs vs' C C' B) /\
  (!retaint lo vs C B.
     boundary_union_ok_where (K T) retaint lo vs C B <=>
     boundary_union_ok retaint lo vs C B) /\
  (!vs vs' C C' H.
     hist_pulls_back_where (K T) (K (K T)) vs vs' C C' H <=>
     hist_pulls_back vs vs' C C' H)
Proof
  cheat
QED

(* driver_ptr_run_carry, driver_ptr_run_carry_plain and
   driver_stale_run_carry.  The last antecedent is where the readings
   conjunct meets the two filters. *)
Theorem driver_ptr_run_carry_where:
  lo <= vs'.vs_alloca_next /\ ptr_run_where src_ok retaint lo C vs /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
  boundary_run_ok_where src_ok retaint lo vs C B /\
  pulls_back_where tgt_ok E retaint vs vs' C C' B /\
  (!s t. E s t /\ tgt_ok t ==> src_ok s) ==>
  ptr_run_where tgt_ok retaint lo C' vs'
Proof
  cheat
QED

Theorem driver_ptr_run_carry_plain_where:
  lo <= vs'.vs_alloca_next /\ ptr_run_where src_ok retaint lo C vs /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
  boundary_union_ok_where src_ok retaint lo vs C B /\
  pulls_back_plain_where tgt_ok E retaint vs vs' C C' B /\
  (!s t. E s t /\ tgt_ok t ==> src_ok s) ==>
  ptr_run_where tgt_ok retaint lo C' vs'
Proof
  cheat
QED

Theorem driver_stale_run_carry_upto:
  o2_stale_run_upto n C vs /\
  hist_pulls_back_where (gas_cut k vs') E vs vs' C C' H /\
  stale_boundary_ok H /\
  (!s t. E s t /\ gas_cut k vs' t ==> gas_cut n vs s) ==>
  o2_stale_run_upto k C' vs'
Proof
  cheat
QED

(* ===== The readings of a pair ===== *)

fun entry s l =
  ``^s with <|vs_prev_bb := NONE; vs_current_bb := ^l; vs_inst_idx := 0|>``;

fun events fuel ctx func s l = ``gas_events_blocks ^fuel ^ctx ^func ^(entry s l)``;

fun kept_of del xs = ``FILTER (\e:string # num. ~^del e) ^xs``;

val evs = events ``fuel:num`` ``C:venom_context`` ``fn:ir_function``
                 ``vs:venom_state`` ``lbl:string``;

val del = ``del:string # num -> bool``;
val src = ``vs.vs_gas_readings:256 word list``;
val tgt = ``vs'.vs_gas_readings:256 word list``;

val root = ``
  C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl``;

(* The source state has read m times and the target state once for each of
   those m events that is kept.  With nothing deleted and one initial state
   the two states have the same readings left.
   ru_keep_pair's `?n. keep_replay vs vs' n s t` is weaker: its n is not tied
   to the events, so it does not say that a target before its k-th reading
   has a source before its n-th. *)
Definition event_replay_def:
  event_replay del C vs vs' s t <=>
    ?name fn lbl fuel m.
      ^root /\ m <= LENGTH ^evs /\
      s.vs_gas_readings = DROP m vs.vs_gas_readings /\
      t.vs_gas_readings =
        DROP (LENGTH ^(kept_of del ``TAKE m ^evs``)) vs'.vs_gas_readings
End

(* The two filters of a stage that deletes readings.  From gas_cut_of_kept. *)
Theorem event_replay_cut:
  ^root /\ n <= LENGTH ^evs /\
  k = LENGTH ^(kept_of del ``TAKE n ^evs``) /\ k <= LENGTH ^tgt /\
  event_replay del C vs vs' s t /\ gas_cut k vs' t ==>
  gas_cut n vs s
Proof
  cheat
QED

(* ===== Safety before the n-th reading ===== *)

(* o2_safe_upto with the headroom clause cut as well.  A stage that deletes
   readings is given two lists that agree on the first n events only, and
   past them the target may take another branch and allocate more, so no
   stage can carry a headroom clause over the whole run.  LowerDload reads
   the headroom before the cut only, as O1's focus_lowering_cut_bridge
   does. *)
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

Theorem o2_safe_cut_of_upto:
  o2_safe_upto D lo n C vs ==> o2_safe_cut D lo n C vs
Proof
  cheat
QED

(* Whole-run safety is the cut one past the end of the readings, so a stage
   needs one text and not two. *)
Theorem o2_safe_cut_whole:
  src_inv_of F o2_ptr_ok D C vs <=>
  ?lo. o2_safe_cut D lo (SUC (LENGTH vs.vs_gas_readings)) C vs
Proof
  cheat
QED

(* Safety before the n-th reading depends on the first n readings only. *)
Theorem o2_safe_cut_readings:
  o2_safe_cut D lo n C vs /\
  gas_prefix n rs = gas_prefix n vs.vs_gas_readings /\ n <= LENGTH rs ==>
  o2_safe_cut D lo n C (vs with vs_gas_readings := rs)
Proof
  cheat
QED

(* o2_gas_fill keeping the first n readings of a list that pads the first n
   events.  The keep half's texts ask the padding at every fuel; at this list
   they have it. *)
Theorem gas_fill_from:
  ^root /\ n <= LENGTH ^evs /\ gas_event_pad del (TAKE n ^evs) ^src rt ==>
  ?rs.
    gas_prefix n rs = gas_prefix n ^src /\ n <= LENGTH rs /\
    !fuel. gas_event_pad del
             ^(events ``fuel:num`` ``C:venom_context`` ``fn:ir_function``
                 ``(vs:venom_state) with vs_gas_readings := rs`` ``lbl:string``)
             rs rt
Proof
  cheat
QED

(* ===== The stage clause ===== *)

(* One stage before the n-th reading.  st_ok is what the stage reads of the
   initial state besides its readings list. *)
Definition cut_step_def:
  cut_step st_ok del D lo C C' <=>
    !n vs vs' name fn lbl fuel.
      ^root /\ st_ok vs' /\ gas_variant vs vs' /\
      n <= LENGTH ^evs /\ gas_event_pad del (TAKE n ^evs) ^src ^tgt /\
      LENGTH ^(kept_of del ``TAKE n ^evs``) <= LENGTH ^tgt /\
      o2_safe_cut D lo n C vs ==>
      o2_safe_cut D lo (LENGTH ^(kept_of del ``TAKE n ^evs``)) C' vs' /\
      ?fuel' fn' lbl' extra.
        C'.ctx_entry = SOME name /\
        lookup_function name C'.ctx_functions = SOME fn' /\
        fn_entry_label fn' = SOME lbl' /\
        ^(events ``fuel':num`` ``C':venom_context`` ``fn':ir_function``
            ``vs':venom_state`` ``lbl':string``) =
        ^(kept_of del ``TAKE n ^evs``) ++ extra
End

(* Two stages.  The middle list is gas_event_pad_factor's. *)
Theorem cut_step_trans:
  (!s s'. gas_variant s s' /\ st_ok s ==> st_ok s') /\
  cut_step st_ok del1 D lo C C1 /\ cut_step st_ok del2 D lo C1 C2 ==>
  cut_step st_ok (\e. del1 e \/ del2 e) D lo C C2
Proof
  cheat
QED

(* ===== The chain ===== *)

fun at a = ``all_at C form ^a``;

(* The events a RemoveUnused among ps deletes. *)
fun stage_del ps = ``\e:string # num. ?p. MEM p ^ps /\
  ~?i. MEM i (fn_insts (form p (FST e))) /\ i.inst_id = SND e``;

val upto_hyps = fst (dest_imp (concl o2_gas_chain_upto));

(* The hypotheses of o2_gas_chain_upto that speak of the code alone. *)
val code_hyps =
  let
    val states = map fst (map dest_var [``vs:venom_state``, ``w:venom_state``])
    fun about_run h = List.exists
      (fn v => Lib.mem (fst (dest_var v)) ("n" :: "D" :: "name" :: states))
      (free_vars h)
  in list_mk_conj (filter (not o about_run) (strip_conj upto_hyps)) end;

(* What the chain is told of the target's initial state, its readings
   aside. *)
val state_hyps = ``\s:venom_state.
  o1_run_state_ok s /\
  (!k. k <= 37 ==> ctx_labels_bound (all_at C form k) s.vs_labels) /\
  (!fn i l. MEM fn (all_at C form 28).ctx_functions /\ MEM i (fn_insts fn) /\
     MEM (Label l) (inst_value_operands i) ==>
     IS_SOME (FLOOKUP s.vs_labels l))``;

(* Positions 1 to 36: cut_step_trans over one clause for each position. *)
Theorem o2_prefix_cut:
  ^code_hyps /\ dead_wf D ==>
  cut_step ^state_hyps ^(stage_del ``[28; 33; 36]``) D lo ^(at ``0``) ^(at ``36``)
Proof
  cheat
QED

(* Positions 37 to 56.  o2_gas_chain_upto is o2_prefix_cut and this one: v is
   the middle state, and a target list that ends before the k-th kept event
   is first extended by zeros, which gas_events_prefix_causal allows.  This
   half has no clause of a stage kind here. *)
Theorem o2_late_cut:
  ^code_hyps /\ dead_wf D /\ (^state_hyps) w /\
  "code_end" IN FDOM w.vs_labels /\
  (!ds. MEM ds (sections:data_section list) ==> ds.ds_label IN FDOM w.vs_labels) /\
  LENGTH w.vs_call_ctx.cc_calldata < dimword (:256) /\
  fmp_variant_room (SOME fmp) (all_at C form 56) w /\
  fmp_variant (SOME fmp) v w /\
  (all_at C form 36).ctx_entry = SOME name /\
  lookup_function name (all_at C form 36).ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  m <= LENGTH ^(events ``fuel:num`` (at ``36``) ``fn:ir_function``
                  ``v:venom_state`` ``lbl:string``) /\
  gas_event_pad ^(stage_del ``[45; 50; 55]``)
    (TAKE m ^(events ``fuel:num`` (at ``36``) ``fn:ir_function``
                ``v:venom_state`` ``lbl:string``))
    v.vs_gas_readings w.vs_gas_readings /\
  o2_safe_cut D lo m (all_at C form 36) v ==>
  ?fuel' fn' lbl' extra.
    (all_at C form 56).ctx_entry = SOME name /\
    lookup_function name (all_at C form 56).ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl' /\
    ^(events ``fuel':num`` (at ``56``) ``fn':ir_function``
        ``w:venom_state`` ``lbl':string``) =
    ^(kept_of (stage_del ``[45; 50; 55]``)
        ``TAKE m ^(events ``fuel:num`` (at ``36``) ``fn:ir_function``
                     ``v:venom_state`` ``lbl:string``)``) ++ extra
Proof
  cheat
QED

(* ===== RemoveUnused at 28, 33 and 36 ===== *)

(* o2_prefix_ru's hypotheses on the code. *)
val ru_code =
  let
    val hyps = strip_conj (fst (dest_imp (concl o2_prefix_ru)))
    fun about_run h = List.exists
      (fn v => Lib.mem (fst (dest_var v)) ["vs", "vs'"]) (free_vars h)
  in list_mk_conj (filter (not o about_run) hyps) end;

val ru_del = ``\e:string # num.
  ~?i. MEM i (fn_insts (form (k:num) (FST e))) /\ i.inst_id = SND e``;

val keep_ctx =
  ``remove_unused_context_with remove_unused_keep_alloca_op (all_at C form (k - 1))``;

val keep_del = ``\e:string # num.
  ?fn i. lookup_function (FST e) (all_at C form (k - 1)).ctx_functions = SOME fn /\
         MEM i (fn_insts fn) /\ i.inst_id = SND e /\ keep_deleted ^keep_ctx fn i``;

val ru_state = ``
  !s. st_ok s ==>
    o1_run_state_ok s /\ ctx_labels_bound (all_at C form (k - 1)) s.vs_labels``;

(* From the two halves by cut_step_trans and o2_ru_deleted_bridge. *)
Theorem o2_prefix_ru_cut:
  ^ru_code /\ ^ru_state ==>
  cut_step st_ok ^ru_del D lo (all_at C form (k - 1)) (all_at C form k)
Proof
  cheat
QED

Theorem o2_prefix_keep_cut:
  ^ru_code /\ ^ru_state ==>
  cut_step st_ok ^keep_del D lo (all_at C form (k - 1)) ^keep_ctx
Proof
  cheat
QED

(* ===== The keep half ===== *)

(* The hypotheses of ru_keep_pullback_cases: the padding at every fuel and no
   safety. *)
val keep_hyps = fst (dest_imp (concl ru_keep_pullback_cases));
val keep_pair = rand (rand (snd (dest_imp (concl ru_keep_pullback_cases))));
val removed = hd (snd (strip_comb keep_pair));

(* The readings conjunct on both arms.  ru_keep_pair is today's. *)
Theorem ru_keep_pulls_back_where:
  ^keep_hyps ==>
  pulls_back_where (K T) (event_replay ^removed C vs vs') F vs vs' C Ck ^keep_pair
Proof
  cheat
QED

(* ru_keep_boundary_run_ok with the shape in place of o2_src_pre, the one part
   of it that proof reads. *)
Theorem ru_keep_boundary_shape:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions ==>
  boundary_run_ok F lo vs C (ru_keep_pair del vs vs' C Ck)
Proof
  cheat
QED

(* ru_keep_run_rows before the cut.  The pointer clause is
   driver_ptr_run_carry_where at the two statements above and
   event_replay_cut.  o2_prefix_keep_cut is this one and
   ru_keep_event_prefix at gas_fill_from's list, with o2_safe_cut_readings. *)
Theorem ru_keep_safe_cut:
  ^keep_hyps /\ dead_wf D /\ o1_run_state_ok vs /\ ^root /\
  n <= LENGTH ^evs /\
  m = LENGTH ^(kept_of removed ``TAKE n ^evs``) /\ m <= LENGTH ^tgt /\
  o2_safe_cut D lo n C vs ==>
  o2_safe_cut D lo m Ck vs'
Proof
  cheat
QED

(* ===== The drop half ===== *)

(* One initial state on both sides and no deleted event, so the readings
   conjunct is that the paired states have the same readings left. *)
val same_readings =
  ``\(s:venom_state) (t:venom_state). s.vs_gas_readings = t.vs_gas_readings``;

(* Four parts of the drop half are ADMITTED BY NAME, as one debt: a form of
   drop_stop_clause before the cut.  Each has a whole-run text that takes
   drop_stop_clause, whose supplier o2_drop_stop_transfer is held and asks
   src_inv_of, so it does not serve here.
     ru_drop_pulls_back_cut     the pull-back      (ru_drop_next)
     ru_drop_ptr_run_cut        the pointer clause (ru_drop_ptr_run)
     ru_drop_mem_row_cut        the memory row     (ru_drop_reachable_mem)
     ru_drop_event_prefix_cut   the event prefix   (ru_drop_events_mutual) *)

(* drop_input with the cut safety in place of src_inv_of, and lo_facts, which
   it contains. *)
val drop_cut_base = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs /\ o2_safe_cut D lo n Ck vs``;

val drop_pull_back = ``
  pulls_back_plain_where (gas_cut n vs) ^same_readings F vs vs Ck C'
    (ru_drop_inv vs Ck C' lo D)``;

val drop_cut_input = list_mk_conj (strip_conj drop_cut_base @ [drop_pull_back]);

(* ADMITTED BY NAME. *)
Theorem ru_drop_pulls_back_cut:
  ^drop_cut_base ==> ^drop_pull_back
Proof
  cheat
QED

(* ru_drop_request_taint. *)
Theorem ru_drop_request_taint_cut:
  ^drop_cut_input ==>
  !stk' PG' G' tn' fn' j t fuel t'.
    frame_reachable F vs C' stk' PG' G' tn' fn' j t /\ gas_cut n vs t /\
    active_inst fn' j t /\
    j.inst_opcode <> INVOKE /\ step_inst fuel C' j t = OK t' /\
    LENGTH t.vs_requests < LENGTH t'.vs_requests ==>
    ?stk PG G tn fn i s s' fuel0.
      frame_reachable F vs Ck stk PG G tn fn i s /\ active_inst fn i s /\
      i.inst_opcode <> INVOKE /\ step_inst fuel0 Ck i s = OK s' /\
      LENGTH s.vs_requests < LENGTH s'.vs_requests /\
      t.vs_call_ctx.cc_address = s.vs_call_ctx.cc_address /\
      storage_agree_except
        (D.d_stor s.vs_call_ctx.cc_address
           (s.vs_accounts s.vs_call_ctx.cc_address).storage)
        (s.vs_accounts s.vs_call_ctx.cc_address).storage
        (t.vs_accounts t.vs_call_ctx.cc_address).storage /\
      storage_agree_except
        (D.d_trans s.vs_call_ctx.cc_address
           (s.vs_transient s.vs_call_ctx.cc_address))
        (s.vs_transient s.vs_call_ctx.cc_address)
        (t.vs_transient t.vs_call_ctx.cc_address) /\
      tn'.t_stor SUBSET tn.t_stor /\ tn'.t_trans SUBSET tn.t_trans /\
      s.vs_gas_readings = t.vs_gas_readings
Proof
  cheat
QED

(* ru_drop_final_taint.  A halting step reads no gas, so the readings of the
   halted states are those of the states before it. *)
Theorem ru_drop_final_taint_cut:
  ^drop_cut_input ==>
  !th tt Rt.
    final_taint F vs C' th tt Rt /\ gas_cut n vs th ==>
    ?sh sn Rs. final_taint F vs Ck sh sn Rs /\
      th.vs_call_ctx.cc_address = sh.vs_call_ctx.cc_address /\
      storage_agree_except
        (D.d_stor sh.vs_call_ctx.cc_address
           (sh.vs_accounts sh.vs_call_ctx.cc_address).storage)
        (sh.vs_accounts sh.vs_call_ctx.cc_address).storage
        (th.vs_accounts th.vs_call_ctx.cc_address).storage /\
      storage_agree_except
        (D.d_trans sh.vs_call_ctx.cc_address
           (sh.vs_transient sh.vs_call_ctx.cc_address))
        (sh.vs_transient sh.vs_call_ctx.cc_address)
        (th.vs_transient th.vs_call_ctx.cc_address) /\
      imms_agree_except D sh.vs_immutables th.vs_immutables /\
      LENGTH sh.vs_returndata = LENGTH th.vs_returndata /\
      (!k. k < LENGTH sh.vs_returndata /\ k NOTIN D.d_ret sh.vs_returndata ==>
        EL k sh.vs_returndata = EL k th.vs_returndata) /\
      tt.t_stor SUBSET sn.t_stor /\ tt.t_trans SUBSET sn.t_trans /\
      tt.t_imm SUBSET sn.t_imm /\ Rt SUBSET Rs /\
      sh.vs_gas_readings = th.vs_gas_readings
Proof
  cheat
QED

(* ADMITTED BY NAME. *)
Theorem ru_drop_ptr_run_cut:
  ^drop_cut_input ==> ptr_run_where (gas_cut n vs) F lo C' vs
Proof
  cheat
QED

(* ADMITTED BY NAME.  The last clause of o2_safe_cut at C'. *)
Theorem ru_drop_mem_row_cut:
  ^drop_cut_input ==>
  mem_inv (\ctx fn inst s.
    gas_cut n vs s ==>
    raw_mem_ok ctx fn inst s /\ dload_offset_ok ctx fn inst s /\
    dload_headroom_ok ctx fn inst s) C' vs
Proof
  cheat
QED

val keep_events = events ``fuel:num`` ``Ck:venom_context`` ``fn:ir_function``
                         ``vs:venom_state`` ``lbl:string``;

(* ADMITTED BY NAME.  cut_step's event conclusion with nothing deleted, from
   one initial state.  Like ru_drop_events_mutual it does not take the
   pull-back. *)
Theorem ru_drop_event_prefix_cut:
  ^drop_cut_base /\
  Ck.ctx_entry = SOME name /\ lookup_function name Ck.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\ n <= LENGTH ^keep_events ==>
  ?fuel' fn' lbl' extra.
    C'.ctx_entry = SOME name /\
    lookup_function name C'.ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl' /\
    ^(events ``fuel':num`` ``C':venom_context`` ``fn':ir_function``
        ``vs:venom_state`` ``lbl':string``) =
    TAKE n ^keep_events ++ extra
Proof
  cheat
QED

(* The drop half's clause, from the four admitted texts and, for the taint
   clause of o2_safe_cut, the two taint texts with
   taint_within_upto_transport. *)
Theorem o2_prefix_drop_cut:
  ^ru_code /\ ^ru_state ==>
  cut_step st_ok (K F) D lo ^keep_ctx (all_at C form k)
Proof
  cheat
QED

(* taint_within_observation_transport with the filters and the readings
   conjunct, over two initial states.  Its reader is the taint clause of
   o2_safe_cut at C', in both halves. *)
val transport_hyps =
  let
    fun widen (cut, read) tm =
      let
        val (vars, body) = strip_forall tm
        val (from, to) = dest_imp body
        val (wits, res) = strip_exists to
      in
        list_mk_forall (vars, mk_imp (mk_conj (from, cut),
          list_mk_exists (wits, mk_conj (res, read))))
      end
    val clause = widen (``gas_cut k vs' (t:venom_state)``,
                        ``E (s:venom_state) (t:venom_state) : bool``)
    val hyps = strip_conj (fst (dest_imp (concl taint_within_observation_transport)))
    val target = subst
      [``frame_reachable F vs C'`` |-> ``frame_reachable F vs' C'``,
       ``final_taint F vs C'`` |-> ``final_taint F vs' C'``]
    val _ = length hyps = 4 orelse raise Fail "taint transport changed"
  in list_mk_conj (map (target o clause) (List.drop (hyps, 2))) end;

Theorem taint_within_upto_transport:
  dead_wf D /\ taint_within_upto F D n C vs /\ ^transport_hyps /\
  (!s t. E s t /\ gas_cut k vs' t ==> gas_cut n vs s) ==>
  taint_within_upto F D k C' vs'
Proof
  cheat
QED

(* ===== Memory dead-store elimination: the stale pull-back ===== *)

(* dse_round_hist_pulls_back with the cut safety and the readings conjunct
   beside dse_round_hist_boundary. *)
val (dse_premises, dse_boundary) =
  let
    val (from, to) = dest_imp (concl dse_round_hist_pulls_back)
    fun cut_of h =
      if aconv h ``src_inv_of F o2_ptr_ok D C vs`` then ``o2_safe_cut D lo n C vs``
      else if aconv h ``o2_stale_run_ok C vs`` then ``o2_stale_run_upto n C vs``
      else h
    val hyps = strip_conj from
    val cut_hyps = map cut_of hyps
    val changed = filter (fn (a, b) => not (aconv a b)) (zip hyps cut_hyps)
    val _ = length changed = 2 orelse raise Fail "dead-store premises changed"
  in (list_mk_conj cut_hyps, rand to) end;

Theorem dse_round_hist_pulls_back_where:
  ^dse_premises ==>
  hist_pulls_back_where (gas_cut n vs) ^same_readings vs vs C C' ^dse_boundary
Proof
  cheat
QED
