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
  o2ConcretizeCutScratch frameReachableGasReplay dftGasToListReplay
  concretizeLayoutCutSafe removeUnusedGasProofs
  frameContinuationReplay o1ContractCfgNorm decodeAbortProps gasCount stateEquiv
  gasEventsFuel o2GasEventsCausal midRu45Padding

val not_stopped = ``\G tn fn (i:instruction) s. ~decode_stop G tn fn s``;

(* ===== The filtered run driver ===== *)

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
  simp[ptr_run_where_def,boundary_run_ok_where_def,pulls_back_where_def,alloc_bound_ok_def] >>
  qabbrev_tac `Q = \G tn fn (inst:instruction) s. ~decode_stop G tn fn s` >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum drule_all >>
  simp[pullback_or_stopped_where_def,pullback_at_def,alloc_bound_ok_def] >>
  strip_tac >> metis_tac[]
QED

Theorem driver_ptr_run_carry_unfiltered_scratch:
  lo <= vs'.vs_alloca_next /\ ptr_run_ok retaint lo C vs /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
  boundary_run_ok retaint lo vs C B /\ pulls_back retaint vs vs' C C' B ==>
  ptr_run_ok retaint lo C' vs'
Proof
  mp_tac (Q.INST [`src_ok` |-> `K T`,`tgt_ok` |-> `K T`,`E` |-> `K (K T)`]
    driver_ptr_run_carry_where) >>
  REWRITE_TAC [combinTheory.K_THM,ptr_run_where_def,ptr_run_ok_def,
    boundary_run_ok_where_def,boundary_run_ok_def,pulls_back_where_def,pulls_back_def,
    pullback_or_stopped_where_def,pullback_or_stopped_def]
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
  simp[event_replay_def] >> strip_tac >>
  qpat_x_assum `k = LENGTH _` mp_tac >> gvs[] >> strip_tac >>
  qabbrev_tac `start = ^(entry ``vs:venom_state`` ``lbl:string``)` >>
  rename1 `m <= LENGTH (gas_events_blocks replay_fuel C fn start)` >>
  qabbrev_tac `large = MAX fuel replay_fuel` >>
  `!a j. a <= large /\ j <= LENGTH (gas_events_blocks a C fn start) ==>
         TAKE j (gas_events_blocks large C fn start) =
         TAKE j (gas_events_blocks a C fn start)` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.SPECL [`a`, `C`, `fn`, `start`, `large`] (cj 3 gas_events_fuel_extension)) >>
     simp[] >> strip_tac >> simp[TAKE_APPEND1]) >>
  `TAKE n (gas_events_blocks large C fn start) = TAKE n (gas_events_blocks fuel C fn start) /\
   TAKE m (gas_events_blocks large C fn start) = TAKE m (gas_events_blocks replay_fuel C fn start)` by
    (rpt conj_tac >> first_x_assum irule >> simp[Abbr `large`]) >>
  irule (INST_TYPE [alpha |-> ``:string # num``] gas_cut_of_kept) >>
  qexistsl_tac [`del`, `gas_events_blocks large C fn start`, `k`, `m`, `t`, `vs'`] >>
  fs[]
QED

(* ===== Safety before the n-th reading ===== *)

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

Triviality raw_reachable_gas_replay:
  !vs C fn inst s. raw_reachable vs C fn inst s ==>
    ?m. s.vs_gas_readings = DROP m vs.vs_gas_readings /\
        !rs. gas_prefix m rs = gas_prefix m vs.vs_gas_readings ==>
          raw_reachable (vs with vs_gas_readings := rs) C fn inst
            (s with vs_gas_readings := DROP m rs)
Proof
  ho_match_mp_tac raw_reachable_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (qexists_tac `0` >>
      drule enters_block_readings >> simp[] >> strip_tac >>
      gen_tac >> irule raw_reachable_entry >> simp[] >>
      `(vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
         with vs_gas_readings := rs =
       (vs with vs_gas_readings := rs) with
         <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` by
        simp[venom_state_component_equality] >>
      metis_tac[enters_block_gas_update])
  >- (rename1 `step_inst fuel C inst s = OK t` >>
      rename1 `s.vs_gas_readings = DROP m vs.vs_gas_readings` >>
      drule step_ok_gas_replay >> strip_tac >>
      qabbrev_tac `k = gas_count_step fuel C inst s` >>
      qexists_tac `m + k` >> conj_tac >- simp[DROP_DROP_T, arithmeticTheory.ADD_COMM] >>
      gen_tac >> strip_tac >> drule remove_unused_gas_prefix_split >> strip_tac >>
      mp_tac (Q.SPECL [`vs with vs_gas_readings := rs`, `C`, `fn`, `inst`, `inst'`,
        `s with vs_gas_readings := DROP m rs`,
        `t with vs_gas_readings := DROP (m+k) rs`, `fuel`] raw_reachable_next) >>
      `(t with vs_gas_readings := DROP (m+k) rs) with vs_inst_idx := SUC s.vs_inst_idx =
       (t with vs_inst_idx := SUC s.vs_inst_idx) with vs_gas_readings := DROP (m+k) rs` by
        simp[venom_state_component_equality] >>
      pop_assum (fn eq => simp_tac (srw_ss()) [] >> PURE_ONCE_REWRITE_TAC [eq]) >>
      fs[DROP_DROP_T, arithmeticTheory.ADD_COMM] >> metis_tac[])
  >- (rename1 `step_inst fuel C inst s = OK t` >>
      rename1 `enters_block fn t u` >>
      rename1 `s.vs_gas_readings = DROP m vs.vs_gas_readings` >>
      drule step_ok_gas_replay >> strip_tac >>
      drule enters_block_readings >> strip_tac >>
      qabbrev_tac `k = gas_count_step fuel C inst s` >>
      qexists_tac `m + k` >> conj_tac >- simp[DROP_DROP_T, arithmeticTheory.ADD_COMM] >>
      gen_tac >> strip_tac >> drule remove_unused_gas_prefix_split >> strip_tac >>
      drule enters_block_gas_update >>
      disch_then (qspec_then `DROP (m + k) rs` assume_tac) >>
      mp_tac (Q.SPECL [`vs with vs_gas_readings := rs`, `C`, `fn`, `inst`, `inst'`,
        `s with vs_gas_readings := DROP m rs`, `t with vs_gas_readings := DROP (m+k) rs`,
        `u with vs_gas_readings := DROP (m+k) rs`, `fuel`] raw_reachable_block) >>
      simp[DROP_DROP_T, arithmeticTheory.ADD_COMM] >> metis_tac[]) >>
  drule gas_setup_callee_readings >> drule enters_block_readings >> rpt strip_tac >>
  rename1 `s.vs_gas_readings = DROP m vs.vs_gas_readings` >>
  qexists_tac `m` >> simp[] >> rpt strip_tac >>
  drule enters_block_gas_update >> disch_then (qspec_then `DROP m rs` assume_tac) >>
  irule raw_reachable_callee >> simp[] >>
  qexistsl_tac [`args`, `fn`, `cs with vs_gas_readings := DROP m rs`,
                `inst`, `nm`, `ops`, `s with vs_gas_readings := DROP m rs`] >>
  simp[gas_setup_callee]
QED

Triviality cut_gas_replay_index:
  s.vs_gas_readings = DROP m rs /\ n <= LENGTH rs /\
  gas_cut n (vs with vs_gas_readings := rs) s /\
  gas_prefix n rs = gas_prefix n vs.vs_gas_readings ==>
  gas_cut n vs (s with vs_gas_readings := DROP m vs.vs_gas_readings) /\
  gas_prefix m vs.vs_gas_readings = gas_prefix m rs /\
  gas_prefix 1 (DROP m vs.vs_gas_readings) = gas_prefix 1 s.vs_gas_readings
Proof
  strip_tac >> fs[gas_cut_def] >>
  `m < n` by (qpat_x_assum `LENGTH rs < _` mp_tac >>
                asm_simp_tac std_ss [LENGTH_DROP] >> decide_tac) >>
  conj_tac >- (simp[LENGTH_DROP] >> decide_tac) >>
  `m + 1 <= n` by decide_tac >>
  drule_all remove_unused_gas_prefix_agree_mono >>
  disch_then (mp_tac o MATCH_MP (Q.SPECL [`m`, `1`, `rs`, `vs.vs_gas_readings`]
    remove_unused_gas_prefix_split)) >> simp[]
QED

Triviality cut_frame_gas_replay:
  frame_reachable_while F Q (vs with vs_gas_readings := rs) C stk PG G tn fn inst s /\
  (!G tn fn i s zs. Q G tn fn i (s with vs_gas_readings := zs) <=> Q G tn fn i s) /\
  gas_cut n (vs with vs_gas_readings := rs) s /\ n <= LENGTH rs /\
  gas_prefix n rs = gas_prefix n vs.vs_gas_readings ==>
  ?stk' zs. frame_reachable_while F Q vs C stk' PG G tn fn inst
              (s with vs_gas_readings := zs) /\
            gas_cut n vs (s with vs_gas_readings := zs) /\
            gas_prefix 1 zs = gas_prefix 1 s.vs_gas_readings
Proof
  strip_tac >> drule_all frame_reachable_while_gas_replay >> simp[] >> strip_tac >>
  drule_all cut_gas_replay_index >> strip_tac >>
  first_x_assum (qspec_then `vs.vs_gas_readings` mp_tac) >>
  `vs with vs_gas_readings := vs.vs_gas_readings = vs` by
    simp[venom_state_component_equality] >>
  simp[] >> metis_tac[]
QED

Triviality cut_gas_state_safety[simp]:
  (ptr_state_ok lo G tn fn i (s with vs_gas_readings := rs) <=>
   ptr_state_ok lo G tn fn i s) /\
  (raw_mem_ok C fn i (s with vs_gas_readings := rs) <=> raw_mem_ok C fn i s)
Proof
  `source_memory_read_ranges i (s with vs_gas_readings := rs) =
   source_memory_read_ranges i s` by (irule supply_read_ranges_cong >> simp[]) >>
  `codegenRel$source_memory_write_ranges i (s with vs_gas_readings := rs) =
   codegenRel$source_memory_write_ranges i s` by (irule supply_write_ranges_cong >> simp[]) >>
  simp[ptr_state_ok_def, access_ok_def, taint_ok_def, raw_mem_ok_def,
       contextCodegenRelTheory.in_revert_forward_def, inst_mem_ok_in_fn_def,
       inst_mem_below_frontiers_def, dalloca_no_wrap_def, decode_read_at_gas_readings]
QED

(* Safety before the n-th reading depends on the first n readings only. *)
Theorem o2_safe_cut_readings:
  o2_safe_cut D lo n C vs /\
  gas_prefix n rs = gas_prefix n vs.vs_gas_readings /\ n <= LENGTH rs ==>
  o2_safe_cut D lo n C (vs with vs_gas_readings := rs)
Proof
  simp[o2_safe_cut_def] >> strip_tac >> simp[] >> rpt conj_tac
  >- (fs[ptr_run_where_def] >> rpt gen_tac >> strip_tac >>
      drule cut_frame_gas_replay >> simp[decode_stop_gas_readings] >>
      disch_then (qspec_then `n` mp_tac) >> simp[] >> strip_tac >>
      qpat_x_assum `!stk PG G tn fn inst s. _ ==> (ptr_state_ok _ _ _ _ _ _ \/ _) /\ _`
        (qspecl_then [`stk'`, `PG`, `G`, `tn`, `fn`, `inst`,
          `s with vs_gas_readings := zs`] mp_tac) >>
      simp[decode_stop_gas_readings, allocas_from_def, allocas_below_fmp_def] >> metis_tac[])
  >- (fs[taint_within_upto_def, GSYM frame_reachable_unguarded] >>
      conj_tac >> rpt gen_tac >> strip_tac >>
      drule cut_frame_gas_replay >> simp[] >>
      disch_then (qspec_then `n` mp_tac) >> simp[] >> strip_tac >>
      `gas_count_step fuel C inst s <= 1` by
        (simp[Once gas_count_step_def] >> Cases_on `inst.inst_opcode = GAS` >> simp[]) >>
      `~(?err. step_inst fuel C inst s = Error err)` by simp[] >>
      drule step_gas_replay >> strip_tac >>
      `gas_prefix (gas_count_step fuel C inst s) zs =
       gas_prefix (gas_count_step fuel C inst s) s.vs_gas_readings` by
        metis_tac[remove_unused_gas_prefix_agree_mono] >>
      qpat_x_assum `!ys. _ ==> lift_result _ _ _ _ _` (qspec_then `zs` mp_tac) >>
      Cases_on `step_inst fuel C inst (s with vs_gas_readings := zs)` >>
      fs[lift_result_def] >> strip_tac >>
      FIRST [rename1 `step_inst fuel C inst s = OK t`, rename1 `step_inst fuel C inst s = Halt t`] >>
      map_every (fn pat => qpat_assum pat (qspecl_then [`stk'`, `PG`, `G`, `tn`,
        `fn`, `inst`, `s with vs_gas_readings := zs`, `fuel`,
        `t with vs_gas_readings := DROP (gas_count_step fuel C inst s) zs`] mp_tac))
        [`!a b c d e f g h i. _ ==> d.t_stor SUBSET _ /\ _`,
         `!a b c d e f g h i. _ ==> (step_taint _ _ _ _).t_stor SUBSET _ /\ _`] >>
      simp[ret_taint_def])
  >> fs[mem_inv_raw_reachable] >> rpt gen_tac >> rpt strip_tac >>
  drule raw_reachable_gas_replay >> simp[] >> strip_tac >>
  drule_all cut_gas_replay_index >> strip_tac >>
  first_x_assum (qspec_then `vs.vs_gas_readings` mp_tac) >>
  `vs with vs_gas_readings := vs.vs_gas_readings = vs` by
    simp[venom_state_component_equality] >>
  simp[] >> strip_tac >> res_tac >> fs[dload_offset_ok_def, dload_headroom_ok_def] >> FIRST_ASSUM ACCEPT_TAC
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
  strip_tac >>
  qabbrev_tac `start = ^(entry ``vs:venom_state`` ``lbl:string``)` >>
  qabbrev_tac `es = TAKE n (gas_events_blocks fuel C fn start)` >>
  qabbrev_tac `pre = gas_prefix n vs.vs_gas_readings` >>
  qabbrev_tac `rtail = DROP (LENGTH ^(kept_of del ``es:(string # num) list``)) rt` >>
  qspecl_then [`rtail`, `pre`] (qx_choose_then `tail` assume_tac)
    (Q.INST [`s` |-> `start`, `C` |-> `C`, `fn` |-> `fn`, `del` |-> `del`]
      keep_padding_tail) >>
  qabbrev_tac `rs = pre ++ tail` >>
  `LENGTH pre = n /\ gas_prefix n rs = pre /\ DROP n rs = tail` by
    simp[Abbr `rs`, Abbr `pre`, remove_unused_gas_prefix_append,
         remove_unused_gas_prefix_length] >>
  `LENGTH es = n` by fs[Abbr `es`, Abbr `start`, LENGTH_TAKE_EQ] >>
  `!xs readings rest target. gas_event_pad del xs readings target ==>
      gas_event_pad del xs (gas_prefix (LENGTH xs) readings ++ rest) target` by
    (Induct >> simp[gas_event_pad_def] >> rpt gen_tac >> Cases_on `readings` >>
     Cases_on `del h` >>
     simp[gas_event_pad_def, gas_prefix_suc, GSYM arithmeticTheory.ADD1,
          SIMP_RULE (srw_ss()) [] (Q.INST [`n` |-> `0`] gas_prefix_suc)] >>
     metis_tac[]) >>
  `gas_event_pad del es rs rt` by
    (fs[Abbr `rs`, Abbr `pre`] >> metis_tac[]) >>
  qabbrev_tac `E = \f. gas_events_blocks f C fn (start with vs_gas_readings := rs)` >>
  `TAKE n (E fuel) = es` by
    (mp_tac (Q.SPECL [`fuel`, `C`, `fn`, `start`, `n`, `rs`] (cj 3 gas_events_prefix_causal)) >>
     simp[Abbr `pre`, Abbr `start`] >>
     disch_then (mp_tac o AP_TERM ``TAKE n : (string # num) list -> (string # num) list``) >>
     simp[Abbr `es`, TAKE_TAKE_T]) >>
  `!a b. a <= b ==> isPREFIX (E a) (E b)` by
    (simp[Abbr `E`, IS_PREFIX_APPEND] >> metis_tac[cj 3 gas_events_fuel_extension]) >>
  qexists_tac `rs` >> conj_tac >- fs[Abbr `pre`] >>
  conj_tac >- simp[Abbr `rs`] >>
  qx_gen_tac `f` >>
  `^(events ``f:num`` ``C:venom_context`` ``fn:ir_function``
          ``(vs:venom_state) with vs_gas_readings := rs`` ``lbl:string``) = E f` by
    (simp[Abbr `E`] >> AP_TERM_TAC >> simp[Abbr `start`, venom_state_component_equality]) >>
  simp[] >>
  `isPREFIX (E f) es \/ isPREFIX es (E f)` by
    (`isPREFIX es (E (MAX f fuel)) /\ isPREFIX (E f) (E (MAX f fuel))` by
       (conj_tac >- (irule isPREFIX_TRANS >> qexists_tac `E fuel` >>
                    simp[] >> metis_tac[IS_PREFIX_APPEND, TAKE_DROP]) >> simp[]) >>
     metis_tac[prefixes_is_prefix_total]) >>
  pop_assum strip_assume_tac >- metis_tac[gas_event_pad_prefix] >>
  fs[IS_PREFIX_APPEND] >>
  qpat_assum `!j. gas_event_pad _ (DROP _ _) _ _` (qspec_then `f` mp_tac) >>
  fs[gas_event_pad_append, Abbr `rtail`, Abbr `E`] >>
  qpat_assum `LENGTH es = n` (SUBST1_TAC o GSYM) >>
  simp_tac bool_ss [DROP_LENGTH_APPEND]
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
      (fn v => Lib.mem (fst (dest_var v))
                 ("n" :: "D" :: "name" :: "fn" :: "lbl" :: states))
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
  ^code_hyps /\ o2_late_ptr_row (all_at C form 38) /\
  dead_wf D /\ (^state_hyps) w /\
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

(* step_inst_noninvoke_readings_le with the Halt case added; at the port the
   two are one text.  A step that halts reads no gas, so the cut on a halted
   state is the cut on the frame before it. *)
Theorem step_inst_noninvoke_readings_halt:
  inst.inst_opcode <> INVOKE /\
  (step_inst fuel ctx inst s = OK t \/ step_inst fuel ctx inst s = IntRet v t \/
   step_inst fuel ctx inst s = Halt t) ==>
  LENGTH t.vs_gas_readings <= LENGTH s.vs_gas_readings /\
  (step_inst fuel ctx inst s = Halt t ==>
   t.vs_gas_readings = s.vs_gas_readings)
Proof
  strip_tac
  >- (simp[] >> metis_tac[step_inst_noninvoke_readings_le])
  >- (simp[] >> metis_tac[step_inst_noninvoke_readings_le]) >>
  `t.vs_gas_readings = s.vs_gas_readings` suffices_by simp[] >>
  gvs[step_inst_non_invoke] >>
  Cases_on `inst.inst_opcode = GAS`
  >- gvs[step_inst_base_def, exec_gas_def, AllCaseEqs()] >>
  mp_tac (Q.INST [`inst` |-> `inst`, `s` |-> `s`] gas_count_base) >>
  simp[gas_count_suffix_def]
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

Theorem final_taint_upto_bounds[local]:
  taint_within_upto F D n C vs /\ final_taint F vs C h tn R /\
  gas_cut n vs h ==>
  tn.t_stor SUBSET D.d_stor h.vs_call_ctx.cc_address
    (h.vs_accounts h.vs_call_ctx.cc_address).storage /\
  tn.t_trans SUBSET D.d_trans h.vs_call_ctx.cc_address
    (h.vs_transient h.vs_call_ctx.cc_address) /\
  tn.t_imm SUBSET D.d_imm h.vs_immutables /\ R SUBSET D.d_ret h.vs_returndata
Proof
  simp[final_taint_def] >> strip_tac >>
  rename1 `step_inst fuel C inst s = Halt h` >>
  `LENGTH h.vs_gas_readings <= LENGTH s.vs_gas_readings` by
    metis_tac[step_inst_noninvoke_readings_halt] >>
  drule_all_then assume_tac gas_cut_readings_mono >>
  drule_all taint_within_upto_halt >> simp[]
QED

Theorem taint_within_upto_transport:
  dead_wf D /\ taint_within_upto F D n C vs /\ ^transport_hyps /\
  (!s t. E s t /\ gas_cut k vs' t ==> gas_cut n vs s) ==>
  taint_within_upto F D k C' vs'
Proof
  strip_tac >> rewrite_tac[taint_within_upto_def] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      rename1 `step_inst fuel C' inst t = OK t'` >>
      qpat_x_assum `!stk PG G tt fn j t fuel t'. _`
        (drule_all_then strip_assume_tac) >>
      rename1 `E s t` >>
      `gas_cut n vs s` by metis_tac[] >>
      drule_all_then strip_assume_tac taint_within_upto_request >>
      conj_tac
      >- (irule lowerDloadRequestObservationTheory.dead_stor_taint_transport >> goal_assum drule >> simp[] >>
          metis_tac[]) >>
      irule lowerDloadRequestObservationTheory.dead_trans_taint_transport >> goal_assum drule >> simp[] >>
      metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `step_inst fuel C' inst t = Halt h` >>
  rename1 `frame_reachable F vs' C' stk PG G tn fn inst t` >>
  `final_taint F vs' C' h (step_taint inst t h tn) (ret_taint tn inst t)` by
    metis_tac[final_taint_def] >>
  `h.vs_gas_readings = t.vs_gas_readings` by
    metis_tac[step_inst_noninvoke_readings_halt] >>
  `gas_cut k vs' h` by fs[gas_cut_def] >>
  qpat_x_assum `!t tt Rt. _` (drule_all_then strip_assume_tac) >>
  rename1 `E s h` >>
  `gas_cut n vs s` by metis_tac[] >>
  drule_all_then strip_assume_tac final_taint_upto_bounds >>
  conj_tac
  >- (irule lowerDloadRequestObservationTheory.dead_stor_taint_transport >> goal_assum drule >> simp[] >>
      metis_tac[]) >>
  conj_tac
  >- (irule lowerDloadRequestObservationTheory.dead_trans_taint_transport >> goal_assum drule >> simp[] >>
      metis_tac[]) >>
  conj_tac
  >- (irule dead_imm_taint_transport >> goal_assum drule >> metis_tac[]) >>
  irule dead_ret_taint_transport >> goal_assum drule >> metis_tac[]
QED

(* ===== The keep half ===== *)

(* The hypotheses of ru_keep_pullback_cases: the padding at every fuel and no
   safety. *)
val keep_hyps = fst (dest_imp (concl ru_keep_pullback_cases));
val keep_pair = rand (snd (dest_imp (concl ru_keep_pulls_back)));
val removed = hd (snd (strip_comb keep_pair));

(* The readings conjunct on both arms.  ru_keep_pair is today's. *)
Theorem ru_keep_pulls_back_where:
  ^keep_hyps ==>
  pulls_back_where (K T) (event_replay ^removed C vs vs') F vs vs' C Ck ^keep_pair
Proof
  strip_tac >>
  drule_all_then (ASSUME_TAC o MATCH_MP frame_pullback_rel) ru_keep_pullback_cases >>
  simp_tac std_ss [pulls_back_where_def,combinTheory.K_THM] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (drule_then mp_tac) >>
  simp_tac std_ss [pullback_or_stopped_where_def,pullback_at_def,event_replay_def,BETA_THM] >>
  strip_tac >> metis_tac[]
QED

(* ru_keep_boundary_run_ok with the shape in place of o2_src_pre, the one part
   of it that proof reads. *)
Theorem ru_keep_boundary_shape:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions ==>
  boundary_run_ok F lo vs C (ru_keep_pair del vs vs' C Ck)
Proof
  strip_tac >> irule ru_keep_boundary_run_ok_of_shape >> simp[]
QED

(* ===== The three cut texts ru_keep_safe_cut cites ===== *)

(* The two pull-back hypotheses of taint_within_upto_transport at the kept
   context, with event_replay as its E. *)
val keep_taint_pullbacks = strip_conj (subst
  [``C':venom_context`` |-> ``Ck:venom_context``,
   ``E:venom_state -> venom_state -> bool`` |->
     ``event_replay ^removed C vs vs'``] transport_hyps);

Theorem ru_keep_observation_partner[local]:
  ^keep_hyps /\
  frame_reachable F vs' Ck stk' PG' G' tn' fn' j t /\
  ~MEM j.inst_opcode [MLOAD; ILOAD; SHA3] /\
  ~pure_decode_opcode j.inst_opcode /\ j.inst_opcode <> ASSERT /\
  j.inst_opcode <> NOP ==>
  ?stk PG G tn fn i s.
    frame_reachable F vs C stk PG G tn fn i s /\
    ru_keep_pair ^removed vs vs' C Ck stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    event_replay ^removed C vs vs' s t
Proof
  strip_tac >>
  drule_all_then strip_assume_tac frame_reachable_while_not_decode_stop >>
  drule_all_then assume_tac ru_keep_pulls_back_where >>
  qpat_x_assum `pulls_back_where _ _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [pulls_back_where_def,combinTheory.K_THM]) >>
  disch_then (qspecl_then [`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`] mp_tac) >>
  simp[pullback_or_stopped_where_def,pullback_at_def] >>
  metis_tac[frame_reachable_while_unrestricted]
QED

Theorem ru_keep_request_pullback:
  ^keep_hyps ==> ^(el 1 keep_taint_pullbacks)
Proof
  strip_tac >>
  map_every qx_gen_tac [`stk'`,`PG'`,`G'`,`tt`,`fn'`,`j`,`t`,`fuel`,`t'`] >>
  disch_then (map_every ASSUME_TAC o List.concat o map CONJUNCTS o CONJUNCTS) >>
  `~MEM j.inst_opcode [MLOAD; ILOAD; SHA3] /\ ~pure_decode_opcode j.inst_opcode /\
   j.inst_opcode <> ASSERT /\ j.inst_opcode <> NOP` by
    (mp_tac (Q.INST [`inst` |-> `j`, `ctx` |-> `Ck`, `s` |-> `t`]
       decode_window_no_taint_observations) >>
     metis_tac[prim_recTheory.LESS_REFL]) >>
  drule_all_then strip_assume_tac ru_keep_observation_partner >>
  rename1 `frame_reachable F vs C stk PG G tn fn i s` >>
  `keep2_pair Ck keep_paired stk PG G tn fn i s stk' PG' G' tt fn' j t` by
    fs[ru_keep_pair_def] >>
  drule_all_then strip_assume_tac o2RunRemoveUnusedKeepTheory.ru_kept_inputs >>
  `keep2_result_rel fn fn' (step_inst fuel C i s) (step_inst fuel Ck j t)` by
    metis_tac[ru_pair_step] >>
  `?u. step_inst fuel C i s = OK u /\ keep2_state_agrees fn fn' u t'` by
    (Cases_on `step_inst fuel C i s` >> gvs[o2RunAssignElimTheory.keep2_result_rel_def]) >>
  `s.vs_requests = t.vs_requests /\ u.vs_requests = t'.vs_requests /\
   s.vs_accounts = t.vs_accounts /\ s.vs_transient = t.vs_transient /\
   s.vs_call_ctx = t.vs_call_ctx` by
    fs[o2RunKeepBoundaryTheory.keep2_state_agrees_def,stateFrameTheory.execution_frame_def,venom_state_component_equality] >>
  `tt.t_stor = tn.t_stor /\ tt.t_trans = tn.t_trans` by
    (fs[o2RunKeepBoundaryTheory.keep2_ghosts_def] >>
     qpat_assum `tt with t_var := FEMPTY = tn with t_var := FEMPTY`
       (mp_tac o Q.AP_TERM `\tn. (tn.t_stor,tn.t_trans)`) >> simp[]) >>
  qexistsl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`u`,`fuel`] >>
  simp[storage_agree_except_def,word_agree_except_def] >>
  metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active]
QED

(* The readings conjunct is on the two halted states. *)
Theorem ru_keep_final_taint_pullback:
  ^keep_hyps ==> ^(el 2 keep_taint_pullbacks)
Proof
  strip_tac >> map_every qx_gen_tac [`h'`,`tt`,`Rt`] >> strip_tac >>
  qpat_x_assum `final_taint F _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [final_taint_def]) >>
  rename1 `step_inst fuel Ck j t = Halt h'` >>
  rename1 `frame_reachable F vs' Ck stk' PG' G' T0 fn' j t` >>
  `~MEM j.inst_opcode [MLOAD; ILOAD; SHA3] /\ ~pure_decode_opcode j.inst_opcode /\
   j.inst_opcode <> ASSERT /\ j.inst_opcode <> NOP` by
    (mp_tac (Q.INST [`inst` |-> `j`, `ctx` |-> `Ck`, `s` |-> `t`]
       decode_window_no_taint_observations) >>
     metis_tac[]) >>
  drule_all_then strip_assume_tac ru_keep_observation_partner >>
  rename1 `frame_reachable F vs C stk PG G tn fn i s` >>
  `keep2_pair Ck keep_paired stk PG G tn fn i s stk' PG' G' T0 fn' j t` by
    fs[ru_keep_pair_def] >>
  drule_all_then strip_assume_tac o2RunRemoveUnusedKeepTheory.ru_kept_inputs >>
  `keep2_result_rel fn fn' (step_inst fuel C i s) (step_inst fuel Ck j t)` by
    metis_tac[ru_pair_step] >>
  `?h. step_inst fuel C i s = Halt h /\
       execution_frame (h with vs_gas_readings := []) =
       execution_frame (h' with vs_gas_readings := [])` by
    (Cases_on `step_inst fuel C i s` >> gvs[o2RunAssignElimTheory.keep2_result_rel_def]) >>
  `h.vs_gas_readings = s.vs_gas_readings /\ h'.vs_gas_readings = t.vs_gas_readings` by
    metis_tac[step_inst_noninvoke_readings_halt] >>
  `event_replay ^removed C vs vs' h h'` by
    (qpat_assum `event_replay _ C vs vs' s t` mp_tac >>
     rewrite_tac[event_replay_def] >> asm_rewrite_tac[]) >>
  `step_taint j t h' T0 with t_var := FEMPTY =
   step_taint i s h tn with t_var := FEMPTY /\
   ret_taint T0 j t = ret_taint tn i s` by metis_tac[ru_pair_step] >>
  `tt.t_stor = (step_taint i s h tn).t_stor /\
   tt.t_trans = (step_taint i s h tn).t_trans /\
   tt.t_imm = (step_taint i s h tn).t_imm` by
    (qpat_assum `step_taint _ _ _ _ with t_var := FEMPTY = _`
      (mp_tac o Q.AP_TERM `\tn. (tn.t_stor,tn.t_trans,tn.t_imm)`) >> simp[]) >>
  `h.vs_accounts = h'.vs_accounts /\ h.vs_transient = h'.vs_transient /\
   h.vs_call_ctx = h'.vs_call_ctx /\ h.vs_immutables = h'.vs_immutables /\
   h.vs_returndata = h'.vs_returndata` by
    (qpat_assum `execution_frame (h with vs_gas_readings := []) = _`
      (ACCEPT_TAC o SIMP_RULE (srw_ss()) [stateFrameTheory.execution_frame_def] o
       Q.AP_TERM `\s. (s.vs_accounts,s.vs_transient,s.vs_call_ctx,s.vs_immutables,s.vs_returndata)`)) >>
  qexistsl_tac [`h`,`step_taint i s h tn`,`ret_taint tn i s`] >>
  simp[storage_agree_except_def,word_agree_except_def,imms_agree_except_def] >>
  simp[final_taint_def] >>
  qexistsl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`fuel`] >>
  simp[] >> metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active]
QED

(* ru_keep_mem_inv before the cut, without o2_src_pre: the memory clause of
   o2_safe_cut on both sides.  The filter antecedent is the last one of
   taint_within_upto_transport; event_replay_cut gives it, and at two cuts
   past the end of the readings it always holds. *)
val mem_cut = last (strip_conj (rhs (snd (strip_forall (concl o2_safe_cut_def)))));

Theorem ru_keep_mem_inv_upto:
  ^keep_hyps /\
  (!s t. event_replay ^removed C vs vs' s t /\ gas_cut m vs' t ==>
         gas_cut n vs s) /\
  ^mem_cut ==>
  ^(subst [``n:num`` |-> ``m:num``, ``C:venom_context`` |-> ``Ck:venom_context``,
           ``vs:venom_state`` |-> ``vs':venom_state``] mem_cut)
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
  rewrite_tac[o2_safe_cut_def] >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  drule_all_then (map_every ASSUME_TAC o CONJUNCTS)
    o2RunRemoveUnusedKeepTheory.ru_keep_half_code_row >>
  `!s t. event_replay ^removed C vs vs' s t /\ gas_cut m vs' t ==>
         gas_cut n vs s` by (rpt strip_tac >> metis_tac[event_replay_cut]) >>
  drule_all_then assume_tac ru_keep_pulls_back_where >>
  map_every (fn th =>
    mp_tac (Q.INST [`D` |-> `D`, `k` |-> `m`] th) >>
    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
    disch_then assume_tac) [ru_keep_request_pullback,ru_keep_final_taint_pullback] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (irule (Q.INST [`src_ok` |-> `gas_cut n vs`,
           `E` |-> `event_replay ^removed C vs vs'`,
           `B` |-> `^keep_pair`, `C` |-> `C`, `vs` |-> `vs`]
         driver_ptr_run_carry_where) >>
      `lo <= vs'.vs_alloca_next` by
        (fs[ptr_run_where_def,gas_variant_def] >>
         qpat_assum `vs' = _` (mp_tac o Q.AP_TERM `\s. s.vs_alloca_next`) >> simp[]) >>
      `ctx_has_dalloca Ck ==> ctx_has_dalloca C` by
        metis_tac[o2RemoveUnusedKeepOrderTheory.ru_no_new_dalloca] >>
      `boundary_run_ok F lo vs C ^keep_pair` by
        metis_tac[ru_keep_boundary_shape] >>
      fs[pulls_back_where_def,boundary_run_ok_where_def,boundary_run_ok_def] >>
      metis_tac[])
  >- (mp_tac (Q.INST [`C'` |-> `Ck`, `k` |-> `m`,
                     `E` |-> `event_replay ^removed C vs vs'`]
         taint_within_upto_transport) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  mp_tac ru_keep_mem_inv_upto >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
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

(* ===== The three carriers of the same-state step ===== *)

(* What cut_step's readers ask of the entry function of the two contexts. *)
val entry_kept = ``
  C'.ctx_entry = C.ctx_entry /\
  !name fn lbl.
    C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl ==>
    ?fn' lbl'. lookup_function name C'.ctx_functions = SOME fn' /\
               fn_entry_label fn' = SOME lbl'``;

(* The memory clause of o2_safe_cut, from a pull-back in one of the two
   driver forms and the three memory rows at one pair.
   pullback_mem_coverage and pullback_plain_coverage before the cut, with
   mem_inv_transport.  Reader: mem_cut at C' in the same-state step; vs' is
   free for a stage that deletes readings. *)
val at_frames = inst [alpha |-> ``:call_frame list``,
                       beta |-> ``:(num # num) option list``];

fun mem_carry (boundary, pulls) = ``
  ^entry_kept /\ o1_ctx_shape_at ShapeO2 C /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
  ctx_dload_count C' <= ctx_dload_count C /\
  o2_safe_cut D lo n C vs /\
  ^(at_frames boundary) (gas_cut n vs) F lo vs C B /\
  ^pulls (gas_cut k vs') E F vs vs' C C' B /\
  (!s t. E s t /\ gas_cut k vs' t ==> gas_cut n vs s) /\
  (!stk PG G tn fn i s stk' PG' G' tn' fn' j t.
     frame_reachable F vs C stk PG G tn fn i s /\ gas_cut n vs s /\
     B stk PG G tn fn i s stk' PG' G' tn' fn' j t /\ E s t ==>
     (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' j t) /\
     (dload_offset_ok C fn i s ==> dload_offset_ok C' fn' j t) /\
     (dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' j t)) ==>
  ^(subst [``n:num`` |-> ``k:num``, ``C:venom_context`` |-> ``C':venom_context``,
           ``vs:venom_state`` |-> ``vs':venom_state``] mem_cut)``;

Theorem mem_row_carry_where:
  ^(mem_carry (``boundary_run_ok_where``, ``pulls_back_where``))
Proof
  cheat
QED

Theorem mem_row_carry_plain_where:
  ^(mem_carry (``boundary_union_ok_where``, ``pulls_back_plain_where``))
Proof
  cheat
QED

(* The five code conjuncts of o2_safe_cut over one step of the walk before
   ConcretizeMemLoc, and the entry fact.  The pointer conjunct is the pass's
   own static text, <pass>_stage_static_o2_ptr_ok; the other four are read
   off ctx_pass_stage and the pre-FMP clause of the row. *)
val code_cut = list_mk_conj (List.take
  (strip_conj (rhs (snd (strip_forall (concl o2_safe_cut_def)))), 5));

Theorem code_row_carry:
  j < 36 /\ EL j o2_fn_passes = pass /\ ctx_pass_stage rpolicy pass view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\
  (!P. EVERY (\fn. o2_ptr_ok P fn) C.ctx_functions ==>
       ?P'. EVERY (\fn. o2_ptr_ok P' fn /\ o2_ptr_ok P' (reachable_fn fn))
              C'.ctx_functions) /\
  ^code_cut ==>
  ^(subst [``C:venom_context`` |-> ``C':venom_context``] code_cut) /\
  ^entry_kept
Proof
  cheat
QED

(* The whole-run agreement gives the agreement before every reading.  It
   serves a pass whose runs agree with no safety of the input. *)
Theorem runs_agree_upto_of_whole:
  runs_agree_upto D (SUC (LENGTH vs.vs_gas_readings)) C C' vs ==>
  runs_agree_upto D n C C' vs
Proof
  cheat
QED
