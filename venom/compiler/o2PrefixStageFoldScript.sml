(*
 * Scratch fold of the O2 gas stage before FmpLowering (positions 1 to
 * 37) over placeholder leaves.  Every Theorem whose proof is `cheat`
 * below is a placeholder for an open leaf, not a result.
 *
 * Rows: the source invariant over the O2 code predicate at 0 to 36, and
 * at 37 the static row the stretch stage's root takes.  Static inputs
 * come from the walk's function row instance `o2_fn_row_djmp_inv` at
 * each position; the RemoveUnused leaves read only the bare `o2_fn_row`
 * it contains.  RemoveUnused at 28, 33 and 36 deletes GAS; every other
 * position keeps the state.
 *)
Theory o2PrefixStageFold
Ancestors
  o1SafeUpto[qualified] concretizeLayoutCutSafe[qualified] passSimulationDefs
  o2ConcretizeCutScratch o2RunStagesScratch o2RunRemoveUnusedDrop
  o2FnRowCheck o2MiddleStretchDefs o2FmpLoweringHandoffDefs o2PtrRow
  o2PtrRunDriver o2DseStale o2RunKeepBoundary o2TransportDrop
  removeUnusedProofs o2PassContract
  o1PassContract o1PassLift ptrDiscipline o2DataLabelRefs mem2varDefs
  makeSsaCurrentPlacementDefs loadElimSites gasEventPadding gasEvents
  o2RunRemoveUnusedKeepGas midRu45Padding gasEventsFuel gasOracleReplay
  gasEventPaddingCompose o1DretDesugarContract
  removeUnusedGasProofs stateEquiv rich_list
  dftRunRel venomPassSchedule venomWf venomExecSemantics venomInst list
Libs o2RunStageTermsLib

(* ===== Clause templates ===== *)

fun at a = ``all_at C form ^a``;

fun entry s lbl =
  ``^s with <|vs_prev_bb := NONE; vs_current_bb := ^lbl; vs_inst_idx := 0|>``;

(* A revert of the run in X is a revert in Y with the same payload. *)
fun revert_in X Y s t = ``
  !fuel u. run_context fuel ^X ^s = Abort Revert_abort u ==>
    ?u'. run_context fuel ^Y ^t = Abort Revert_abort u' /\
         u'.vs_returndata = u.vs_returndata``;

(* For every fuel, errored and out-of-fuel runs included, the entry
   events in Y extend the kept entry events in X. *)
fun prefix_in X Y kept s t = ``
  !name fn fn' lbl lbl' fuel.
    ^X.ctx_entry = SOME name /\
    lookup_function name ^X.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl /\
    lookup_function name ^Y.ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl' ==>
    ?fuel' extra.
      gas_events_blocks fuel' ^Y fn' ^(entry t ``lbl':string``) =
      ^(kept ``gas_events_blocks fuel ^X fn ^(entry s ``lbl:string``)``) ++
      extra``;

(* The readings at s pad those at t along the entry events in X. *)
fun pad_in X del s t = ``
  !name fn lbl fuel.
    ^X.ctx_entry = SOME name /\
    lookup_function name ^X.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl ==>
    gas_event_pad ^del
      (gas_events_blocks fuel ^X fn ^(entry s ``lbl:string``))
      ^s.vs_gas_readings ^t.vs_gas_readings``;

fun revert a b = revert_in (at a) (at b);
fun prefix a b = prefix_in (at a) (at b);
fun pad a = pad_in (at a);

fun same xs = xs;
fun filtered del xs =
  let val (e, body) = dest_abs del
      val kept = if is_neg body then dest_neg body else mk_neg body
  in ``FILTER ^(mk_abs (e, kept)) ^xs`` end;

(* RemoveUnused at k deletes an event whose id is gone from its owner. *)
fun ru_del k = ``\e:string # num.
  ~?i. MEM i (fn_insts (form ^k (FST e))) /\ i.inst_id = SND e``;

val stage_del = ``\e:string # num. ?p. MEM p [28; 33; 36] /\
  ~?i. MEM i (fn_insts (form p (FST e))) /\ i.inst_id = SND e``;

(* The keep half's context at k and its deleted set over the source. *)
val keep_ctx =
  ``remove_unused_context_with remove_unused_keep_alloca_op (all_at C form (k - 1))``;
val keep_del = ``\e:string # num.
  ?fn i. lookup_function (FST e) (all_at C form (k - 1)).ctx_functions = SOME fn /\
         MEM i (fn_insts fn) /\ i.inst_id = SND e /\ keep_deleted ^keep_ctx fn i``;

(* The walk's function row R at position j; the stage takes the
   jump-table instance. *)
fun rows_at R j = ``EVERY (^R ^j) (all_at C form ^j).ctx_functions``;
fun rows j = rows_at ``o2_fn_row_djmp_inv`` j;
fun bare_rows j = rows_at ``o2_fn_row`` j;

(* LoadElimination's run-level site facts over every frame entry the run
   in X from s reaches.  Supplier under ruling. *)
fun le_run X s = ``
  !stk PG G tn fn inst u.
    frame_reachable_while F (\G tn fn inst u. T) ^s ^X stk PG G tn fn inst u /\
    fn_entry_state fn u ==> le_sites_ok ^X fn u``;

(* Every label a value operand of X's code names is bound in L. *)
fun value_labels X L = ``
  !fn i l. MEM fn ^X.ctx_functions /\ MEM i (fn_insts fn) /\
    MEM (Label l) (inst_value_operands i) ==> IS_SOME (FLOOKUP ^L l)``;

(* Each step of pass from X to Y runs from a supply whose used ids are
   below its counter. *)
fun ok_supply_steps pass X Y = ``
  LIST_REL (\fn fn'. ?observed s out.
      fn_pass_step rpolicy ^pass observed s fn out /\ ir_supply_inst_ok s /\
      out.fpo_function = fn')
    ^X.ctx_functions ^Y.ctx_functions``;

(* The walk view at the output of the step at index j. *)
fun walk_view j = ``walk_view_at ShapeO2 o2_fn_row_djmp_inv rpolicy ^j (DROP ^j o2_fn_passes)``;

val names_kept =
  ``!j g. j <= 37 /\ MEM g (ctx_fn_names C) ==> (form j g).fn_name = g``;

val vs = ``vs:venom_state``;
val vs' = ``vs':venom_state``;
val k = ``k:num``;
val k1 = ``k - 1``;

(* ===== Placeholder leaves ===== *)

(* SimplifyCFG at 1 keeps the O2 source row. *)
Theorem o2_prefix_first:
  ctx_pass_stage rpolicy (EL 0 o2_fn_passes) view
    (all_at C form 0) (all_at C form 1) /\
  o1_ctx_shape_at ShapeO2 (all_at C form 0) /\ ^(rows ``0``) /\ dead_wf D /\
  ^(o2RunStageTermsLib.scfg_no_djmp ``0:num`` (at ``0:num``)) /\
  o1_run_state_ok vs /\ src_inv_of F o2_ptr_ok D (all_at C form 0) vs ==>
  ctx_sim_fuel I D (all_at C form 0) (all_at C form 1) vs vs /\
  src_inv_of F o2_ptr_ok D (all_at C form 1) vs /\
  ^(revert ``0`` ``1`` vs vs) /\ ^(prefix ``0`` ``1`` same vs vs)
Proof
  strip_tac >>
  mp_tac (Q.INST [`j` |-> `0n`, `C` |-> `all_at C form 0`,
                  `C'` |-> `all_at C form 1`] scfg_run_stage) >>
  fs[o2_fn_passes_def] >>
  disch_then (fn th => first_assum (ACCEPT_TAC o MP th))
QED

(* The same-state positions the per-pass run stages supply, with their
   guarded antecedents, and the step supplies, asked at every position
   (AlgebraicOptimization reads them); MakeSSA at 2 and 10 the invoke arity and ptr_defs_ok (at row 1
   from the inliner's O2 stage invariant, then simplify_cfg_ptr_defs_ok_o2;
   at row 9 from m2v_stage_static_o2_ptr_ok),
   Mem2Var at 9 and MakeSSA at 10 their input rows, LowerDload at 27
   callee_first, LoadElimination at 17 and 26 its run sites, and memory
   dead-store elimination at 29 the value-operand labels.  Those two passes
   and CSE at 34 read the stale-pointer fact at their input, as
   o2_run_stage_family does.  No DLOAD or
   DLOADBYTES at 29 is the row's own conjunct (27 <= k <= 30). *)
Theorem o2_prefix_mid:
  2 <= k /\ k <= 36 /\ ~MEM k [24; 25; 28; 30; 31; 33; 36] /\
  ctx_pass_stage rpolicy (EL (k - 1) o2_fn_passes) view
    (all_at C form (k - 1)) (all_at C form k) /\
  o1_ctx_shape_at ShapeO2 (all_at C form (k - 1)) /\ ^(rows k1) /\ dead_wf D /\
  ^(o2RunStageTermsLib.scfg_no_djmp k1 (at k1)) /\
  (MEM (k - 1) [1; 9] ==>
     ctx_invoke_param_arity_ok (all_at C form (k - 1)) /\
     ?P. EVERY (\fn. o2_ptr_ok P fn /\ ptr_defs_ok P fn)
           (all_at C form (k - 1)).ctx_functions) /\
  (k - 1 = 26 ==> ?names. callee_first names (all_at C form 26).ctx_functions) /\
  ^(ok_supply_steps ``EL (k - 1) o2_fn_passes`` (at k1) (at k)) /\
  (k = 9 ==>
     EVERY m2v_promotable_wf (all_at C form (k - 1)).ctx_functions /\
     EVERY m2v_return_size_bounded (all_at C form (k - 1)).ctx_functions) /\
  (k = 29 ==> ^(value_labels (at k1) ``vs.vs_labels``)) /\
  o1_run_state_ok vs /\ src_inv_of F o2_ptr_ok D (all_at C form (k - 1)) vs /\
  (MEM (k - 1) [16; 25] ==> ^(le_run (at k1) vs)) /\
  (MEM (k - 1) [16; 25; 28; 33] ==>
     o2_stale_run_ok (all_at C form (k - 1)) vs) ==>
  ctx_sim_fuel I D (all_at C form (k - 1)) (all_at C form k) vs vs /\
  src_inv_of F o2_ptr_ok D (all_at C form k) vs /\
  ^(revert k1 k vs vs) /\ ^(prefix k1 k same vs vs)
Proof
  strip_tac >>
  `k = 27 ==> ?names. callee_first names (all_at C form (k - 1)).ctx_functions` by
    (strip_tac >> `k - 1 = 26` by decide_tac >> metis_tac[]) >>
  `MEM k [17; 26; 29; 34] ==> o2_stale_run_ok (all_at C form (k - 1)) vs` by
    (strip_tac >> qpat_assum `MEM (k - 1) [16; 25; 28; 33] ==> _` irule >>
     fs[MEM] >> decide_tac) >>
  `k = 29 ==> !fn i. MEM fn (all_at C form (k - 1)).ctx_functions /\
        MEM i (fn_insts fn) ==> i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES` by
    (strip_tac >> rpt gen_tac >> strip_tac >>
     `27 <= k - 1 /\ k - 1 <= 30` by decide_tac >>
     qpat_assum `EVERY (o2_fn_row_djmp_inv (k - 1)) _`
       (mp_tac o Q.SPEC `fn` o REWRITE_RULE [EVERY_MEM]) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     simp_tac (srw_ss()) [o2_fn_row_djmp_inv_def, o2_fn_row_def, EVERY_MEM, ASSUME ``k = 29n``] >>
     strip_tac >>
     qpat_assum `!e. MEM e (fn_insts fn) ==> e.inst_opcode <> DLOAD /\ _`
       (ACCEPT_TAC o C MATCH_MP (ASSUME ``MEM i (fn_insts fn)``) o Q.SPEC `i`)) >>
  mp_tac o2_run_stage_family >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[MEM]) >>
  disch_then ACCEPT_TAC
QED

(* The forwarding closure at 24 and 25 over the walk view.  Held. *)
Theorem o2_prefix_forwarding:
  MEM k [24; 25] /\
  ctx_pass_stage rpolicy (EL (k - 1) o2_fn_passes) view
    (all_at C form (k - 1)) (all_at C form k) /\
  view = ^(walk_view k) /\
  o1_ctx_shape_at ShapeO2 (all_at C form (k - 1)) /\ ^(rows k1) /\ dead_wf D /\
  o1_run_state_ok vs /\ src_inv_of F o2_ptr_ok D (all_at C form (k - 1)) vs ==>
  ctx_sim_fuel I D (all_at C form (k - 1)) (all_at C form k) vs vs /\
  src_inv_of F o2_ptr_ok D (all_at C form k) vs /\
  ^(revert k1 k vs vs) /\ ^(prefix k1 k same vs vs)
Proof
  cheat
QED

(* Storage and transient dead-store elimination at 30 and 31. *)
Theorem o2_prefix_dse_store:
  MEM k [30; 31] /\
  ctx_pass_stage rpolicy (EL (k - 1) o2_fn_passes) view
    (all_at C form (k - 1)) (all_at C form k) /\
  o1_ctx_shape_at ShapeO2 (all_at C form (k - 1)) /\ ^(rows k1) /\ dead_wf D /\
  o1_run_state_ok vs /\ src_inv_of F o2_ptr_ok D (all_at C form (k - 1)) vs ==>
  ctx_sim_fuel I D (all_at C form (k - 1)) (all_at C form k) vs vs /\
  src_inv_of F o2_ptr_ok D (all_at C form k) vs /\
  ^(revert k1 k vs vs) /\ ^(prefix k1 k same vs vs)
Proof
  cheat
QED

(* The ask of the RemoveUnused keep half at 28, 33 and 36: from the
   source to the keep context, over every padding of the target along
   the keep half's own deleted set. *)
Theorem o2_prefix_keep:
  MEM k [28; 33; 36] /\
  ctx_pass_stage rpolicy (EL (k - 1) o2_fn_passes) view
    (all_at C form (k - 1)) (all_at C form k) /\
  o1_ctx_shape_at ShapeO2 (all_at C form (k - 1)) /\ ^(bare_rows k1) /\ dead_wf D /\
  o1_run_state_ok vs' /\ gas_variant vs vs' /\
  ^(pad_in (at k1) keep_del vs vs') /\
  ctx_labels_bound (all_at C form (k - 1)) vs.vs_labels /\
  src_inv_of F o2_ptr_ok D (all_at C form (k - 1)) vs ==>
  ctx_sim_fuel I D (all_at C form (k - 1)) ^keep_ctx vs vs' /\
  src_inv_of F o2_ptr_ok D ^keep_ctx vs' /\
  ^(revert_in (at k1) keep_ctx vs vs') /\
  ^(prefix_in (at k1) keep_ctx (filtered keep_del) vs vs')
Proof
  strip_tac >>
  qabbrev_tac `X = all_at C form (k - 1)` >>
  qabbrev_tac `kept_ctx = remove_unused_context_with remove_unused_keep_alloca_op X` >>
  `EL (k - 1) o2_fn_passes = CFP_Simple VP_RemoveUnusedVariables` by
    (qpat_assum `MEM k [28; 33; 36]` (mp_tac o REWRITE_RULE [MEM]) >>
     strip_tac >> gvs[venomPassScheduleTheory.o2_fn_passes_def]) >>
  `EVERY wf_ssa X.ctx_functions` by
    (qpat_assum `MEM k [28; 33; 36]` (mp_tac o REWRITE_RULE [MEM]) >>
     strip_tac >> fs[o2_fn_row_def, EVERY_MEM]) >>
  `o1_run_state_ok vs` by metis_tac[gas_variant_run_state_ok] >>
  qpat_assum `src_inv_of F o2_ptr_ok D X vs`
    (strip_assume_tac o REWRITE_RULE [src_inv_of_def, ptr_discipline_of_run_ok]) >>
  `o2_src_pre D lo X vs` by
    (simp[o2RunAssignElimTheory.o2_src_pre_def, ptr_discipline_of_run_ok] >>
     fs[EVERY_MEM, o1_ctx_shape_at_def, o1_fn_shape_at_def] >>
     metis_tac[wf_ssa_def, venomWfPropsTheory.wf_ssa_defs_reach_uses]) >>
  mp_tac (BETA_RULE (Q.INST [`C` |-> `X`, `Ck` |-> `kept_ctx`, `C'` |-> `all_at C form k`]
    ru_keep_run_rows)) >>
  impl_tac >- gvs[Abbr `X`, Abbr `kept_ctx`, ETA_THM] >> strip_tac >>
  mp_tac (Q.INST [`C` |-> `X`, `Ck` |-> `kept_ctx`] o2RunRemoveUnusedKeepTheory.ru_keep_half_code_row) >>
  impl_tac >- (simp[Abbr `kept_ctx`, ETA_THM] >> metis_tac[]) >> strip_tac >>
  `src_inv_of F o2_ptr_ok D kept_ctx vs'` by
    (simp[src_inv_of_def, ptr_discipline_of_run_ok] >> metis_tac[]) >>
  mp_tac (BETA_RULE (Q.INST [`C` |-> `X`, `Ck` |-> `kept_ctx`, `C'` |-> `all_at C form k`]
    ru_keep_sim_padding)) >>
  impl_tac >- gvs[Abbr `X`, Abbr `kept_ctx`, ETA_THM] >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`C` |-> `X`, `Ck` |-> `kept_ctx`] ru_keep_event_prefix)) >>
  impl_tac >- gvs[Abbr `X`, Abbr `kept_ctx`, ETA_THM] >>
  gvs[Abbr `X`, Abbr `kept_ctx`, ETA_THM]
QED

(* The drop half: from the keep context to the pass output, one state. *)
(* Split of o2_prefix_drop, typed by the road by hand.  Place: in
   venom/compiler/o2PrefixStageFoldScript.sml directly BEFORE
   `Theorem o2_prefix_drop`, whose own text stays byte for byte as it is
   (its proof is owed from the three statements below; o2_prefix_ru keeps
   citing it).  Add o2TransportDrop to Ancestors if drop_rel is not in scope.

   The pair is main's drop_rel (venom/compiler/o2TransportDropScript.sml:68),
   source side the keep context, target side the pass output.

   o2_drop_stop_transfer and o2_drop_revert_forward_returndata are a held
   family: admitted, names only.  Nobody opens, restates, weakens,
   strengthens or proves them, and nobody reasons about either visit kind
   beyond citing them.  o2_prefix_drop_from_held is the remainder: the old
   statement with the two clauses as hypotheses.  It is a changed statement
   and goes to no prover before the road's reader has read it.

   Why these are not the clauses already typed for other passes
   (m2v_forward_kept_revert_returndata, phi_stop_transfer and the two PhiElim
   halves): same kinds of fact, but each is over its own pass's pair
   relation, and drop_rel moves allocation sites and has its own arm for the
   revert window, so neither follows from the others by shape. *)

val drop_hyps = ``
  MEM k [28; 33; 36] /\
  ctx_pass_stage rpolicy (EL (k - 1) o2_fn_passes) view
    (all_at C form (k - 1)) (all_at C form k) /\
  o1_ctx_shape_at ShapeO2 (all_at C form (k - 1)) /\ ^(bare_rows k1) /\ dead_wf D /\
  o1_run_state_ok vs /\ src_inv_of F o2_ptr_ok D ^keep_ctx vs``;

val drop_stop_clause = ``
  !lo stk PG G tn fn i s stk' PG' G' tn' fn' j t.
    fixed_region_reserved lo ^keep_ctx /\
    ptr_discipline_of F o2_ptr_ok lo ^keep_ctx vs /\
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs ^keep_ctx
      stk PG G tn fn i s /\
    drop_rel vs ^keep_ctx (all_at C form k) lo D
      stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    decode_stop G tn fn s ==>
    decode_stop G' tn' fn' t``;

val drop_revert_clause = ``
  !lo stk PG G tn fn i s stk' PG' G' tn' fn' j t u.
    fixed_region_reserved lo ^keep_ctx /\
    ptr_discipline_of F o2_ptr_ok lo ^keep_ctx vs /\
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs ^keep_ctx
      stk PG G tn fn i s /\
    drop_rel vs ^keep_ctx (all_at C form k) lo D
      stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    in_revert_forward fn s /\ i.inst_opcode = REVERT /\
    step_inst_base i s = Abort Revert_abort u ==>
    ?u'. step_inst_base j t = Abort Revert_abort u' /\
         u'.vs_returndata = u.vs_returndata``;

(* Held family, admitted: a decode stop of the keep context's run is one of
   the output's. *)
Theorem o2_drop_stop_transfer:
  ^drop_hyps ==> ^drop_stop_clause
Proof
  cheat
QED

(* Held family, admitted: the REVERT of a revert forwarding returns the same
   bytes on both sides. *)
Theorem o2_drop_revert_forward_returndata:
  ^drop_hyps ==> ^drop_revert_clause
Proof
  cheat
QED

(* The remainder of the drop half, over the two clauses. *)
Theorem o2_prefix_drop_from_held:
  ^drop_hyps /\ ^drop_stop_clause /\ ^drop_revert_clause ==>
  ctx_sim_fuel I D ^keep_ctx (all_at C form k) vs vs /\
  src_inv_of F o2_ptr_ok D (all_at C form k) vs /\
  ^(revert_in keep_ctx (at k) vs vs) /\ ^(prefix_in keep_ctx (at k) same vs vs)
Proof
  strip_tac >>
  `EL (k - 1) o2_fn_passes = CFP_Simple VP_RemoveUnusedVariables` by
    (qpat_assum `MEM k [28; 33; 36]` (mp_tac o REWRITE_RULE [MEM]) >>
     strip_tac >> gvs[venomPassScheduleTheory.o2_fn_passes_def]) >>
  `EVERY wf_ssa (all_at C form (k - 1)).ctx_functions` by
    (`2 <= k - 1 /\ k - 1 <= 59 /\ ~MEM (k - 1) [6; 9; 12; 20; 21; 22; 38; 41]` by
       (qpat_assum `MEM k [28; 33; 36]` (mp_tac o REWRITE_RULE [MEM]) >>
        simp[MEM] >> decide_tac) >>
     simp_tac std_ss [EVERY_MEM] >> rpt strip_tac >>
     rename1 `MEM (g:ir_function) _` >>
     qpat_assum `EVERY (o2_fn_row _) _`
       (mp_tac o Q.SPEC `g` o REWRITE_RULE [EVERY_MEM]) >>
     asm_rewrite_tac[] >>
     disch_then (mp_tac o cj 8 o REWRITE_RULE [o2_fn_row_def]) >>
     asm_rewrite_tac[]) >>
  mp_tac (Q.INST [`C` |-> `all_at C form (k - 1)`,
      `C'` |-> `all_at C form k`, `Ck` |-> `^keep_ctx`]
      o2RunRemoveUnusedDropTheory.ru_drop_stage_from_clauses) >>
  impl_tac
  >- (asm_rewrite_tac [ETA_AX] >>
      rpt conj_tac >~ [`ctx_pass_stage _ _ _ _ _`] >- metis_tac[] >>
      rpt gen_tac >> strip_tac >>
      drule_then assume_tac o2RunRemoveUnusedDropTheory.ru_drop_inv_drop_rel >>
      metis_tac[]) >>
  strip_tac >> asm_rewrite_tac[]
QED

Theorem o2_prefix_drop:
  MEM k [28; 33; 36] /\
  ctx_pass_stage rpolicy (EL (k - 1) o2_fn_passes) view
    (all_at C form (k - 1)) (all_at C form k) /\
  o1_ctx_shape_at ShapeO2 (all_at C form (k - 1)) /\ ^(bare_rows k1) /\ dead_wf D /\
  o1_run_state_ok vs /\ src_inv_of F o2_ptr_ok D ^keep_ctx vs ==>
  ctx_sim_fuel I D ^keep_ctx (all_at C form k) vs vs /\
  src_inv_of F o2_ptr_ok D (all_at C form k) vs /\
  ^(revert_in keep_ctx (at k) vs vs) /\ ^(prefix_in keep_ctx (at k) same vs vs)
Proof
  strip_tac >>
  mp_tac o2_drop_stop_transfer >> impl_tac >- asm_rewrite_tac[] >>
  disch_tac >>
  mp_tac o2_drop_revert_forward_returndata >> impl_tac >- asm_rewrite_tac[] >>
  disch_tac >>
  mp_tac o2_prefix_drop_from_held >> asm_rewrite_tac[]
QED

fun gas_event_origin X =
  ``\e:string # num. ?g i.
      lookup_function (FST e) ^X.ctx_functions = SOME g /\
      MEM i (fn_insts g) /\ i.inst_opcode = GAS /\ i.inst_id = SND e``;

Theorem o2_prefix_gas_event_origin:
  (!fuel X owner i s. !g.
     lookup_function owner X.ctx_functions = SOME g /\ MEM i (fn_insts g) ==>
     EVERY ^(gas_event_origin ``X:venom_context``) (gas_events_step fuel X owner i s)) /\
  (!fuel X owner bb s. !g.
     lookup_function owner X.ctx_functions = SOME g /\ MEM bb g.fn_blocks ==>
     EVERY ^(gas_event_origin ``X:venom_context``) (gas_events_block fuel X owner bb s)) /\
  (!fuel X g s.
     lookup_function g.fn_name X.ctx_functions = SOME g ==>
     EVERY ^(gas_event_origin ``X:venom_context``) (gas_events_blocks fuel X g s))
Proof
  ho_match_mp_tac gas_events_defs_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
      Cases_on `i.inst_opcode = GAS`
      >- (simp[Once gas_events_step_def] >> metis_tac[]) >>
      Cases_on `i.inst_opcode = INVOKE` >> simp[Once gas_events_step_def] >>
      Cases_on `decode_invoke i` >> simp[] >> PairCases_on `x` >> simp[] >>
      Cases_on `lookup_function x0 X.ctx_functions` >> simp[] >>
      rename1 `lookup_function x0 X.ctx_functions = SOME callee` >>
      Cases_on `eval_operands x1 s` >> simp[] >>
      Cases_on `setup_callee callee x s` >> simp[] >>
      metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name])
  >- (rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
      once_rewrite_tac[gas_events_block_def] >>
      Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
      rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
      `MEM i (fn_insts g)` by
        (irule venomFnInstsProofsTheory.MEM_fn_insts >> qexists_tac `bb` >> simp[] >>
         fs[get_instruction_def] >> metis_tac[EL_MEM]) >>
      conj_tac >- metis_tac[] >>
      Cases_on `step_inst fuel X i s` >> simp[] >>
      Cases_on `is_terminator i.inst_opcode` >> simp[] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  once_rewrite_tac[gas_events_blocks_def] >>
  Cases_on `fuel` >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb g.fn_blocks` >> simp[] >>
  rename1 `lookup_block s.vs_current_bb g.fn_blocks = SOME bb` >>
  Cases_on `eval_phis s bb.bb_instructions` >> simp[] >>
  rename1 `eval_phis _ _ = OK phis` >>
  conj_tac >- metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  Cases_on `run_block_non_phis n X bb (phis with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  simp[] >> rename1 `run_block_non_phis _ _ _ _ = OK out` >>
  Cases_on `out.vs_halted` >> simp[] >> metis_tac[]
QED

Triviality o2_prefix_lookup_all_at:
  (!nm. MEM nm (ctx_fn_names C) ==> (form j nm).fn_name = nm) ==>
  lookup_function nm (all_at C form j).ctx_functions =
    if MEM nm (ctx_fn_names C) then SOME (form j nm) else NONE
Proof
  simp[all_at_def, ctx_fn_names_def] >>
  qspec_tac (`C.ctx_functions`, `fns`) >>
  Induct >> rw[lookup_function_def, FIND_thm] >> gvs[lookup_function_def]
QED

Triviality o2_prefix_alloca_drop_members:
  unused_alloca_drop before_fn after_fn ==>
  (!i. MEM i (fn_insts after_fn) ==> MEM i (fn_insts before_fn)) /\
  (!i. MEM i (fn_insts before_fn) /\ i.inst_opcode <> ALLOCA ==>
       MEM i (fn_insts after_fn))
Proof
  simp[o2RemoveUnusedDropRelationTheory.unused_alloca_drop_def] >> strip_tac >>
  simp[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  metis_tac[]
QED

(* On every event the source emits, the keep half's deleted set and the
   stage's agree. *)
Theorem o2_ru_deleted_bridge:
  MEM k [28; 33; 36; 57] /\
  ctx_pass_stage rpolicy (EL (k - 1) o2_fn_passes) view
    (all_at C form (k - 1)) (all_at C form k) /\
  o1_ctx_shape_at ShapeO2 (all_at C form (k - 1)) /\ ^(bare_rows k1) /\
  (!j g. (j = k - 1 \/ j = k) /\ MEM g (ctx_fn_names C) ==> (form j g).fn_name = g) /\
  (all_at C form (k - 1)).ctx_entry = SOME name /\
  lookup_function name (all_at C form (k - 1)).ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  MEM e (gas_events_blocks fuel (all_at C form (k - 1)) fn ^(entry vs ``lbl:string``)) ==>
  (^keep_del e <=> ^(ru_del k) e)
Proof
  strip_tac >>
  qabbrev_tac `X = all_at C form (k - 1)` >>
  qabbrev_tac `kept_ctx = remove_unused_context_with remove_unused_keep_alloca_op X` >>
  qabbrev_tac `Y = all_at C form k` >>
  `fn.fn_name = name` by metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
  `^(gas_event_origin ``X:venom_context``) e` by
    (mp_tac (Q.SPECL [`fuel`, `X`, `fn`, `^(entry vs ``lbl:string``)`]
        (cj 3 o2_prefix_gas_event_origin)) >>
     impl_tac >- asm_rewrite_tac[] >>
     simp_tac std_ss [EVERY_MEM] >> disch_then irule >> first_assum ACCEPT_TAC) >>
  pop_assum (qx_choose_then `g:ir_function` (qx_choose_then `gas:instruction` strip_assume_tac) o BETA_RULE) >>
  `27 <= k - 1 /\ k <= 57` by
    (qpat_assum `MEM k [28; 33; 36; 57]` (mp_tac o REWRITE_RULE [MEM]) >> decide_tac) >>
  `EL (k - 1) o2_fn_passes = CFP_Simple VP_RemoveUnusedVariables` by
    (qpat_assum `MEM k [28; 33; 36; 57]` (mp_tac o REWRITE_RULE [MEM]) >>
     strip_tac >> gvs[venomPassScheduleTheory.o2_fn_passes_def]) >>
  `MEM (FST e) (ctx_fn_names C)` by
    (qpat_x_assum `lookup_function (FST e) X.ctx_functions = SOME g` mp_tac >>
     `!nm. MEM nm (ctx_fn_names C) ==> (form (k - 1) nm).fn_name = nm` by
       (rpt strip_tac >> first_x_assum irule >> simp[] >> decide_tac) >>
     simp[Abbr `X`, o2_prefix_lookup_all_at] >>
     Cases_on `MEM (FST e) (ctx_fn_names C)` >> simp[]) >>
  `lookup_function (FST e) Y.ctx_functions = SOME (form k (FST e))` by
    (`!nm. MEM nm (ctx_fn_names C) ==> (form k nm).fn_name = nm` by
       (rpt strip_tac >> first_x_assum irule >> simp[] >> decide_tac) >>
     simp[Abbr `Y`, o2_prefix_lookup_all_at]) >>
  `g.fn_name = FST e` by metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
  `MEM g X.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `fn_inst_ids_distinct g` by
    (qpat_assum `o1_ctx_shape_at ShapeO2 X`
       (mp_tac o REWRITE_RULE [o1_ctx_shape_at_def, EVERY_MEM, o1_fn_shape_at_def,
          wf_function_def]) >>
     metis_tac[]) >>
  `EVERY wf_ssa X.ctx_functions` by
    (`2 <= k - 1 /\ k - 1 <= 59` by decide_tac >>
     `~MEM (k - 1) [6; 9; 12; 20; 21; 22; 38; 41]` by
       (qpat_assum `MEM k [28; 33; 36; 57]` mp_tac >> PURE_REWRITE_TAC [MEM] >> decide_tac) >>
     fs[EVERY_MEM, o2_fn_row_def] >> metis_tac[]) >>
  qabbrev_tac `kg = remove_unused_function_with remove_unused_keep_alloca_op g` >>
  `lookup_function (FST e) kept_ctx.ctx_functions = SOME kg` by
    fs[Abbr `kept_ctx`, Abbr `kg`, removeUnusedCorrectnessProofsTheory.lookup_function_ru_context] >>
  `unused_alloca_drop kg (form k (FST e))` by
    (simp[Abbr `kg`] >> irule o2RunRemoveUnusedKeepTheory.ru_keep_half_drops >>
     qexistsl_tac [`X`, `Y`, `rpolicy`, `view`] >> fs[ETA_AX]) >>
  drule_then strip_assume_tac o2_prefix_alloca_drop_members >>
  `!i. MEM i (fn_insts kg) ==> MEM i (fn_insts g)` by
    (mp_tac (Q.INST [`fn'` |-> `kg`, `fn` |-> `g`,
        `preserve` |-> `remove_unused_keep_alloca_op`]
        o2RemoveUnusedKeepShapeTheory.ru_function_inst_members) >>
     simp[Abbr `kg`]) >>
  `!i. MEM i (fn_insts g) /\ i.inst_id = SND e ==> i = gas` by
    metis_tac[algebraicOptSupplyProofsTheory.ao_fn_inst_id_injective] >>
  qpat_assum `Abbrev (kept_ctx = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_assum `Abbrev (X = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  `gas.inst_opcode <> ALLOCA` by simp[] >>
  asm_simp_tac std_ss [keep_deleted_def] >>
  metis_tac[]
QED

Theorem gas_event_pad_cong:
  !es src tgt.
    (!e. MEM e es ==> (d1 e <=> d2 e)) ==>
    (gas_event_pad d1 es src tgt <=> gas_event_pad d2 es src tgt)
Proof
  Induct >> rw[gas_event_pad_def]
QED

(* RemoveUnused at 28, 33 and 36 over the stage's deleted set: owed from
   o2_prefix_keep, o2_prefix_drop, o2_ru_deleted_bridge,
   gas_event_pad_cong and ctx_sim_fuel_trans. *)
Theorem o2_prefix_ru:
  MEM k [28; 33; 36] /\
  ctx_pass_stage rpolicy (EL (k - 1) o2_fn_passes) view
    (all_at C form (k - 1)) (all_at C form k) /\
  o1_ctx_shape_at ShapeO2 (all_at C form (k - 1)) /\ ^(bare_rows k1) /\ ^names_kept /\
  dead_wf D /\ o1_run_state_ok vs' /\ gas_variant vs vs' /\
  ^(pad k1 (ru_del k) vs vs') /\
  ctx_labels_bound (all_at C form (k - 1)) vs.vs_labels /\
  src_inv_of F o2_ptr_ok D (all_at C form (k - 1)) vs ==>
  ctx_sim_fuel I D (all_at C form (k - 1)) (all_at C form k) vs vs' /\
  src_inv_of F o2_ptr_ok D (all_at C form k) vs' /\
  ^(revert k1 k vs vs') /\ ^(prefix k1 k (filtered (ru_del k)) vs vs')
Proof
  strip_tac >>
  `^(pad_in (at k1) keep_del vs vs')` by
    (rpt gen_tac >> strip_tac >>
     qabbrev_tac `es = gas_events_blocks fuel (all_at C form (k - 1)) fn ^(entry vs ``lbl:string``)` >>
     `!e. MEM e es ==> (^keep_del e <=> ^(ru_del k) e)` by
       (rpt strip_tac >> irule o2_ru_deleted_bridge >>
        `k <= 37 /\ k - 1 <= 37` by (fs[MEM] >> decide_tac) >>
        metis_tac[Abbr `es`, MEM]) >>
     drule gas_event_pad_cong >> disch_then (qspecl_then [`vs.vs_gas_readings`,`vs'.vs_gas_readings`] SUBST1_TAC) >>
     simp[Abbr `es`] >> first_x_assum irule >> simp[]) >>
  `ctx_sim_fuel I D (all_at C form (k - 1)) ^keep_ctx vs vs' /\
   src_inv_of F o2_ptr_ok D ^keep_ctx vs' /\
   ^(revert_in (at k1) keep_ctx vs vs') /\
   ^(prefix_in (at k1) keep_ctx (filtered keep_del) vs vs')` by
    (irule o2_prefix_keep >> (metisTools.METIS_TAC [])) >>
  `ctx_sim_fuel I D ^keep_ctx (all_at C form k) vs' vs' /\
   src_inv_of F o2_ptr_ok D (all_at C form k) vs' /\
   ^(revert_in keep_ctx (at k) vs' vs') /\
   ^(prefix_in keep_ctx (at k) same vs' vs')` by
    (irule o2_prefix_drop >> metis_tac[]) >>
  conj_tac >- (drule_all ctx_sim_fuel_trans >> simp[combinTheory.I_o_ID]) >>
  conj_tac >- simp[] >>
  conj_tac >- metis_tac[] >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `mid = remove_unused_function_with remove_unused_keep_alloca_op fn` >>
  `lookup_function name (^keep_ctx).ctx_functions = SOME mid` by
    simp[removeUnusedCorrectnessProofsTheory.lookup_function_ru_context,Abbr `mid`] >>
  `fn_entry_label mid = SOME lbl` by
    simp[removeUnusedCorrectnessProofsTheory.ru_function_entry_label,Abbr `mid`] >>
  qpat_assum `^(prefix_in (at k1) keep_ctx (filtered keep_del) vs vs')`
    (qspecl_then [`name`,`fn`,`mid`,`lbl`,`lbl`,`fuel`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `fuel_mid` (qx_choose_then `extra_mid` assume_tac)) >>
  qpat_assum `^(prefix_in keep_ctx (at k) same vs' vs')`
    (qspecl_then [`name`,`mid`,`fn'`,`lbl`,`lbl'`,`fuel_mid`] mp_tac) >>
  impl_tac >- simp[removeUnusedProofsTheory.remove_unused_context_with_def] >>
  disch_then (qx_choose_then `fuel_out` (qx_choose_then `extra_out` assume_tac)) >>
  qexistsl_tac [`fuel_out`,`extra_mid ++ extra_out`] >>
  qabbrev_tac `es = gas_events_blocks fuel (all_at C form (k - 1)) fn ^(entry vs ``lbl:string``)` >>
  `!e. MEM e es ==> (^keep_del e <=> ^(ru_del k) e)` by
    (rpt strip_tac >> irule o2_ru_deleted_bridge >>
        `k <= 37 /\ k - 1 <= 37` by (fs[MEM] >> decide_tac) >>
        metis_tac[Abbr `es`, MEM]) >>
  `^(filtered keep_del ``es:(string # num) list``) = ^(filtered (ru_del k) ``es:(string # num) list``)` by
    (pure_rewrite_tac[rich_listTheory.FILTER_EQ] >> BETA_TAC >> metis_tac[]) >>
  simp[APPEND_ASSOC]
QED

(* The static invariant with the O2 pointer clause: o1_static_inv's body,
   fn_static_o2_ptr_ok in place of fn_static_ptr_ok. *)
fun static_end X s = subst
  [``fn_static_ptr_ok`` |-> ``fn_static_o2_ptr_ok``,
   ``C:venom_context`` |-> X, ``vs:venom_state`` |-> s]
  (rhs (concl (SPEC_ALL o1_static_inv_def)));

val uncut = subst [``retaint:bool`` |-> F]
  (snd (dest_imp (concl (SPEC_ALL scfg_run_stage))));
val uncut_runs = list_mk_conj
  (filter (not o same_const ``src_inv_of`` o fst o strip_comb)
     (strip_conj uncut));

(* At the whole-run index the step is the uncut stage. *)
Theorem runs_agree_upto_whole:
  runs_agree_upto D (SUC (LENGTH vs.vs_gas_readings)) C C' vs <=> ^uncut_runs
Proof
  `!r. ends_before (SUC (LENGTH vs.vs_gas_readings)) vs r <=> terminates r` by
    (Cases >> simp[concretizeLayoutCutSafeTheory.ends_before_def, terminates_def]) >>
  simp[runs_agree_upto_def, ctx_sim_fuel_def]
QED

(* ConcretizeMemLoc at 37 gives the static row the stretch root takes. *)
Theorem o2_prefix_last:
  ctx_pass_stage rpolicy (EL 36 o2_fn_passes) ^(walk_view ``37``)
    (all_at C form 36) (all_at C form 37) /\
  o1_ctx_shape_at ShapeO2 (all_at C form 36) /\ ^(rows ``36``) /\
  o1_ctx_shape_at ShapeO2 (all_at C form 37) /\
  (?names. callee_first names (all_at C form 36).ctx_functions) /\ dead_wf D /\
  o1_run_state_ok vs /\ src_inv_of F o2_ptr_ok D (all_at C form 36) vs /\
  fmp_variant_room NONE (all_at C form 37) vs ==>
  ctx_sim_fuel I D (all_at C form 36) (all_at C form 37) vs vs /\
  ^(static_end ``all_at C form 37`` ``vs:venom_state``) /\
  ^(revert ``36`` ``37`` vs vs) /\ ^(prefix ``36`` ``37`` same vs vs)
Proof
  strip_tac >>
  `EL 36 o2_fn_passes = CFP_Simple VP_ConcretizeMemLoc` by EVAL_TAC >>
  fs[] >>
  drule (iffLR o2_safe_cut_whole) >> strip_tac >>
  mp_tac (Q.INST [`C` |-> `all_at C form 36`, `C'` |-> `all_at C form 37`,
      `n` |-> `SUC (LENGTH vs.vs_gas_readings)`] cml_cut_stage) >>
  impl_tac >- metis_tac[] >>
  simp[runs_agree_upto_whole] >> strip_tac >>
  gvs[unitMemInvTheory.mem_inv_raw_reachable] >>
  metis_tac[o1SafeUptoTheory.taint_within_upto_all]
QED

Triviality gas_event_pad_source_prefix:
  !es xs ys rt.
    gas_prefix (LENGTH es) xs = gas_prefix (LENGTH es) ys ==>
    (gas_event_pad del es xs rt <=> gas_event_pad del es ys rt)
Proof
  Induct >> simp[gas_event_pad_def] >> rpt gen_tac >>
  Cases_on `xs` >> Cases_on `ys` >> Cases_on `del h` >>
  simp[gas_event_pad_def, gas_prefix_suc, GSYM arithmeticTheory.ADD1,
       SIMP_RULE (srw_ss()) [] (Q.INST [`n` |-> `0`] gas_prefix_suc)] >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Triviality gas_events_at_completed_fuel:
  ~(?err. run_blocks done X g s = Error err) ==>
  isPREFIX (gas_events_blocks fuel X g s) (gas_events_blocks done X g s) /\
  (~(?err. run_blocks fuel X g s = Error err) ==>
    gas_events_blocks fuel X g s = gas_events_blocks done X g s)
Proof
  strip_tac >> Cases_on `fuel <= done`
  >- (mp_tac (Q.SPECL [`fuel`, `X`, `g`, `s`, `done`]
        (cj 3 gas_events_fuel_extension)) >>
      simp[IS_PREFIX_APPEND] >> metis_tac[]) >>
  `done <= fuel` by decide_tac >>
  mp_tac (Q.SPECL [`done`, `X`, `g`, `s`, `fuel`]
    (cj 3 gas_events_fuel_extension)) >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Triviality gas_fill_completed:
  ~(?err. run_blocks done X g s = Error err) /\
  (!fuel. gas_event_pad del (gas_events_blocks fuel X g s) s.vs_gas_readings rt) ==>
  ?rs.
    (!fuel. gas_event_pad del
       (gas_events_blocks fuel X g (s with vs_gas_readings := rs)) rs rt) /\
    !fuel. ~(?err. run_blocks fuel X g (s with vs_gas_readings := rs) = Error err) ==>
      DROP (LENGTH (gas_events_blocks fuel X g (s with vs_gas_readings := rs))) rs =
      DROP (LENGTH (FILTER (\e. ~del e)
                     (gas_events_blocks fuel X g (s with vs_gas_readings := rs)))) rt
Proof
  strip_tac >>
  qabbrev_tac `es = gas_events_blocks done X g s` >>
  qabbrev_tac `tail = DROP (LENGTH (FILTER (\e. ~del e) es)) rt` >>
  qabbrev_tac `rs = gas_prefix (LENGTH es) s.vs_gas_readings ++ tail` >>
  `gas_prefix (LENGTH es) rs = gas_prefix (LENGTH es) s.vs_gas_readings /\
   DROP (LENGTH es) rs = tail` by simp[Abbr `rs`, remove_unused_gas_prefix_append] >>
  `!fuel. gas_prefix (LENGTH (gas_events_blocks fuel X g s)) rs =
           gas_prefix (LENGTH (gas_events_blocks fuel X g s)) s.vs_gas_readings` by
    (gen_tac >> irule remove_unused_gas_prefix_agree_mono >>
     qexists_tac `LENGTH es` >> simp[] >>
     drule (Q.INST [`fuel` |-> `fuel`] gas_events_at_completed_fuel) >>
     simp[Abbr `es`] >> metis_tac[IS_PREFIX_LENGTH]) >>
  `!fuel. gas_events_blocks fuel X g (s with vs_gas_readings := rs) =
           gas_events_blocks fuel X g s` by metis_tac[gas_events_blocks_prefix_equal] >>
  `~(?err. run_blocks done X g (s with vs_gas_readings := rs) = Error err)` by
    (mp_tac (Q.INST [`fuel` |-> `done`, `C` |-> `X`, `fn` |-> `g`, `gs` |-> `rs`]
       gas_blocks_prefix_result) >>
     simp[] >>
     Cases_on `run_blocks done X g s` >>
     Cases_on `run_blocks done X g (s with vs_gas_readings := rs)` >>
     gvs[lift_result_def]) >>
  qexists_tac `rs` >> conj_tac
  >- (simp[] >> metis_tac[gas_event_pad_source_prefix]) >>
  rpt strip_tac >>
  `gas_events_blocks fuel X g (s with vs_gas_readings := rs) = es` suffices_by
    simp[Abbr `tail`] >>
  mp_tac (Q.INST [`s` |-> `s with vs_gas_readings := rs`]
    gas_events_at_completed_fuel) >> fs[Abbr `es`] >> metis_tac[]
QED

(* Source readings that pad the target's for every fuel and, on every
   normal exit, leave exactly the target's unread tail. *)
Theorem o2_gas_fill:
  !del X g s rt. ?rs.
    (!fuel. gas_event_pad del
              (gas_events_blocks fuel X g (s with vs_gas_readings := rs)) rs rt) /\
    (!fuel.
       ((?ir u. run_blocks fuel X g (s with vs_gas_readings := rs) = IntRet ir u) \/
        (?u. run_blocks fuel X g (s with vs_gas_readings := rs) = Halt u)) ==>
       DROP (gas_count_blocks fuel X g (s with vs_gas_readings := rs)) rs =
       DROP (LENGTH (FILTER (\e. ~del e)
               (gas_events_blocks fuel X g (s with vs_gas_readings := rs)))) rt)
Proof
  rpt gen_tac >>
  qspecl_then [`rt`, `[]`] (qx_choose_then `rs` assume_tac)
    (Q.INST [`C` |-> `X`, `fn` |-> `g`] keep_padding_tail) >>
  fs[] >>
  Cases_on `?done. ~(?err. run_blocks done X g
                  (s with vs_gas_readings := rs) = Error err)`
  >- (pop_assum (qx_choose_then `done` assume_tac) >>
      mp_tac (Q.INST [`s` |-> `s with vs_gas_readings := rs`] gas_fill_completed) >>
      impl_tac >- fs[] >>
      disch_then (qx_choose_then `rs'` strip_assume_tac) >>
      fs[venomStateTheory.venom_state_fupdfupds] >>
      qexists_tac `rs'` >> simp[GSYM gas_events_length] >>
      rpt strip_tac >> first_x_assum irule >> simp[]) >>
  qexists_tac `rs` >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `~(?done. _)`
    (mp_tac o SIMP_RULE pure_ss [NOT_EXISTS_THM, NOT_CLAUSES]) >>
  disch_then (qspec_then `fuel` mp_tac) >> simp[]
QED

Triviality o2_prefix_root_lookup:
  o1_ctx_shape_at ShapeO2 X /\ X.ctx_entry = SOME nm ==>
  ?fn lbl. lookup_function nm X.ctx_functions = SOME fn /\
           fn_entry_label fn = SOME lbl
Proof
  simp[o1_ctx_shape_at_def, ctx_wf_def, ctx_has_entry_def, ctx_fn_names_def] >>
  strip_tac >> Cases_on `lookup_function nm X.ctx_functions`
  >- gvs[lookup_function_not_mem] >>
  rename1 `lookup_function nm X.ctx_functions = SOME fn` >>
  drule_then assume_tac lookup_function_MEM >>
  qpat_assum `EVERY (o1_fn_shape_at ShapeO2 X) _`
    (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then (qspec_then `fn` mp_tac) >>
  simp[o1_fn_shape_at_def, wf_function_def, fn_has_entry_def] >>
  Cases_on `fn.fn_blocks` >> simp[fn_entry_label_def, entry_block_def]
QED

Triviality o2_prefix_events_trans:
  o1_ctx_shape_at ShapeO2 Y /\ X.ctx_entry = Y.ctx_entry /\
  ^(prefix_in ``X:venom_context`` ``Y:venom_context``
      (filtered ``\e:string # num. (del1 e:bool)``) ``s:venom_state`` ``u:venom_state``) /\
  ^(prefix_in ``Y:venom_context`` ``Z:venom_context``
      (filtered ``\e:string # num. (del2 e:bool)``) ``u:venom_state`` ``w:venom_state``) /\
  ^(pad_in ``X:venom_context`` ``del1:string # num -> bool`` ``s:venom_state`` ``u:venom_state``) /\
  ^(pad_in ``Y:venom_context`` ``del2:string # num -> bool`` ``u:venom_state`` ``w:venom_state``) ==>
  ^(pad_in ``X:venom_context`` ``\e:string # num. del1 e \/ del2 e`` ``s:venom_state`` ``w:venom_state``) /\
  ^(prefix_in ``X:venom_context`` ``Z:venom_context``
      (filtered ``\e:string # num. del1 e \/ del2 e``) ``s:venom_state`` ``w:venom_state``)
Proof
  strip_tac >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `Y.ctx_entry = SOME name` by metis_tac[] >>
      drule_all o2_prefix_root_lookup >>
      disch_then (qx_choose_then `g` (qx_choose_then `lab` strip_assume_tac)) >>
      qpat_assum `^(prefix_in ``X:venom_context`` ``Y:venom_context`` (filtered ``\e:string # num. (del1 e:bool)``) ``s:venom_state`` ``u:venom_state``)`
        (qspecl_then [`name`, `fn`, `g`, `lbl`, `lab`, `fuel`] mp_tac) >>
      impl_tac >- simp[] >>
      disch_then (qx_choose_then `middle_fuel:num`
        (qx_choose_then `middle_extra:(string # num) list` assume_tac)) >>
      irule gas_event_pad_compose >> qexistsl_tac [`middle_extra`, `u.vs_gas_readings`] >>
      conj_tac >- metis_tac[] >>
      pop_assum (fn th => REWRITE_TAC [GSYM th]) >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `Y.ctx_entry = SOME name` by metis_tac[] >>
  drule_all o2_prefix_root_lookup >>
  disch_then (qx_choose_then `g` (qx_choose_then `lab` strip_assume_tac)) >>
  qpat_assum `^(prefix_in ``X:venom_context`` ``Y:venom_context`` (filtered ``\e:string # num. (del1 e:bool)``) ``s:venom_state`` ``u:venom_state``)`
    (qspecl_then [`name`, `fn`, `g`, `lbl`, `lab`, `fuel`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `middle_fuel:num`
    (qx_choose_then `middle_extra:(string # num) list` assume_tac)) >>
  qpat_assum `^(prefix_in ``Y:venom_context`` ``Z:venom_context`` (filtered ``\e:string # num. (del2 e:bool)``) ``u:venom_state`` ``w:venom_state``)`
    (qspecl_then [`name`, `g`, `fn'`, `lab`, `lbl'`, `middle_fuel`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `target_fuel:num`
    (qx_choose_then `target_extra:(string # num) list` assume_tac)) >>
  qexistsl_tac [`target_fuel`, `FILTER (\e. ~del2 e) middle_extra ++ target_extra`] >>
  fs[FILTER_APPEND, FILTER_FILTER, APPEND_ASSOC] >>
  simp[FILTER_EQ, CONJ_COMM]
QED

Theorem o2_prefix_choose_readings:
  o1_ctx_shape_at ShapeO2 X ==>
  ?u. gas_variant u w /\
      ^(pad_in ``X:venom_context`` ``del:string # num -> bool``
           ``u:venom_state`` ``w:venom_state``)
Proof
  strip_tac >> Cases_on `X.ctx_entry`
  >- (qexists_tac `w` >> simp[gas_variant_refl]) >>
  rename1 `X.ctx_entry = SOME name` >>
  drule_all o2_prefix_root_lookup >>
  disch_then (qx_choose_then `fn` (qx_choose_then `lbl` strip_assume_tac)) >>
  qspecl_then [`del`, `X`, `fn`, `^(entry ``w:venom_state`` ``lbl:string``)`,
               `w.vs_gas_readings`] mp_tac o2_gas_fill >>
  disch_then (qx_choose_then `rs` strip_assume_tac) >>
  qexists_tac `w with vs_gas_readings := rs` >>
  fs[gas_variant_def, venomStateTheory.venom_state_fupdcanon,
     venomStateTheory.venom_state_fupdfupds]
QED

Triviality o2_prefix_pad_identity:
  !es gs. gas_event_pad (\e. F) es gs gs
Proof
  Induct >> simp[gas_event_pad_def]
QED

Triviality o2_prefix_labels:
  gas_variant u w ==> u.vs_labels = w.vs_labels
Proof
  rewrite_tac[gas_variant_def] >>
  disch_then (mp_tac o AP_TERM ``\s:venom_state. s.vs_labels``) >> simp[]
QED

Triviality o2_prefix_sim_identity:
  o1_ctx_shape_at ShapeO2 C ==> ctx_sim_fuel I D C C s s
Proof
  strip_tac >> irule ctx_sim_refl >> rpt strip_tac >>
  drule_then assume_tac lookup_function_MEM >>
  drule_then assume_tac ctxLookupAgreeHelpersTheory.lookup_function_selected_name >>
  fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  metis_tac[]
QED

fun prefix_step_del j = ``\e:string # num. MEM ^j [28; 33; 36] /\
  ~?i. MEM i (fn_insts (form ^j (FST e))) /\ i.inst_id = SND e``;

fun prefix_fold_del j = ``\e:string # num. ?p. p <= ^j /\ MEM p [28; 33; 36] /\
  ~?i. MEM i (fn_insts (form p (FST e))) /\ i.inst_id = SND e``;

(* The composition step over any row family: same-state positions at
   one state, RemoveUnused over every padding, the paddings chosen
   backwards from the target by o2_gas_fill.  Run facts are read before
   the first RemoveUnused, where the state is the source's; label facts
   at every position, where each state has the target's labels.  One source
   state serves every D. *)
val prefix_fold_hyps = ``
  (!D k vs. dead_wf D /\ 1 <= k /\ k <= 37 /\ ~MEM k [28; 33; 36] /\
     o1_run_state_ok vs /\ Row D (k - 1) (all_at C form (k - 1)) vs /\
     (k - 1 < 27 ==> Run (k - 1) (all_at C form (k - 1)) vs) /\
     Lbl (k - 1) (all_at C form (k - 1)) vs.vs_labels /\
     (k = 37 ==> fmp_variant_room NONE (all_at C form 37) vs) ==>
     ctx_sim_fuel I D (all_at C form (k - 1)) (all_at C form k) vs vs /\
     Row D k (all_at C form k) vs /\
     ^(revert k1 k vs vs) /\ ^(prefix k1 k same vs vs)) /\
  (!D k vs vs'. dead_wf D /\ MEM k [28; 33; 36] /\
     o1_run_state_ok vs' /\ gas_variant vs vs' /\
     ^(pad k1 (ru_del k) vs vs') /\
     ctx_labels_bound (all_at C form (k - 1)) vs.vs_labels /\
     Row D (k - 1) (all_at C form (k - 1)) vs ==>
     ctx_sim_fuel I D (all_at C form (k - 1)) (all_at C form k) vs vs' /\
     Row D k (all_at C form k) vs' /\
     ^(revert k1 k vs vs') /\ ^(prefix k1 k (filtered (ru_del k)) vs vs')) /\
  (!k. k <= 37 ==> o1_ctx_shape_at ShapeO2 (all_at C form k))``;

Theorem o2_prefix_fold_inv:
  ^prefix_fold_hyps ==>
  !n. n <= 37 ==> !w. o1_run_state_ok w /\
         (!j. j <= 37 ==> ctx_labels_bound (all_at C form j) w.vs_labels) /\
         (!j. j <= 37 ==> Lbl j (all_at C form j) w.vs_labels) ==>
     ?s. gas_variant s w /\ (n < 28 ==> s = w) /\
         !D. dead_wf D /\ Row D 0 (all_at C form 0) s /\
             (!k. Run k (all_at C form k) s) /\
             (n = 37 ==> fmp_variant_room NONE (all_at C form 37) w) ==>
             ctx_sim_fuel I D (all_at C form 0) (all_at C form n) s w /\
             Row D n (all_at C form n) w /\ ^(revert ``0`` ``n:num`` ``s:venom_state`` ``w:venom_state``) /\
             ^(pad ``0`` (prefix_fold_del ``n:num``) ``s:venom_state`` ``w:venom_state``) /\
             ^(prefix ``0`` ``n:num`` (filtered (prefix_fold_del ``n:num``))
                ``s:venom_state`` ``w:venom_state``)
Proof
  strip_tac >>
  `!k w. 1 <= k /\ k <= 37 /\ o1_run_state_ok w /\
          (!j. j <= 37 ==> ctx_labels_bound (all_at C form j) w.vs_labels) /\
          (!j. j <= 37 ==> Lbl j (all_at C form j) w.vs_labels) ==>
    ?mid. gas_variant mid w /\ (k < 28 ==> mid = w) /\
        ^(pad k1 (prefix_step_del k) ``mid:venom_state`` ``w:venom_state``) /\
        !D. dead_wf D /\ Row D (k - 1) (all_at C form (k - 1)) mid /\
            (k - 1 < 27 ==> Run (k - 1) (all_at C form (k - 1)) mid) /\
            (k = 37 ==> fmp_variant_room NONE (all_at C form 37) w) ==>
            ctx_sim_fuel I D (all_at C form (k - 1)) (all_at C form k) mid w /\
            Row D k (all_at C form k) w /\ ^(revert k1 k ``mid:venom_state`` ``w:venom_state``) /\
            ^(prefix k1 k (filtered (prefix_step_del k)) ``mid:venom_state`` ``w:venom_state``)` by
    (rpt gen_tac >> strip_tac >> Cases_on `MEM k [28; 33; 36]`
     >- (`o1_ctx_shape_at ShapeO2 (all_at C form (k - 1))` by
           (first_x_assum irule >> decide_tac) >>
         mp_tac (Q.INST [`X` |-> `all_at C form (k - 1)`,
           `del` |-> `^(ru_del k)`, `w` |-> `w`] o2_prefix_choose_readings) >>
         impl_tac >- first_assum ACCEPT_TAC >>
         disch_then (qx_choose_then `mid:venom_state` strip_assume_tac) >>
         drule_then assume_tac o2_prefix_labels >>
         `~(k < 28)` by
           (qpat_assum `MEM k [28; 33; 36]` (mp_tac o REWRITE_RULE [MEM]) >> decide_tac) >>
         qexists_tac `mid` >> asm_rewrite_tac[] >> gen_tac >> strip_tac >>
         qpat_assum `!D k vs vs'. _` (qspecl_then [`D`, `k`, `mid`, `w`] mp_tac) >>
         impl_tac >- (simp[] >> first_x_assum irule >> decide_tac) >>
         disch_then ACCEPT_TAC) >>
     qexists_tac `w` >>
     qpat_assum `~MEM k [28; 33; 36]`
       (fn th => simp_tac std_ss [th, gas_variant_refl, o2_prefix_pad_identity, FILTER_T]) >>
     gen_tac >> strip_tac >>
     qpat_assum `!D k vs. dead_wf D /\ 1 <= k /\ _ ==> _` (qspecl_then [`D`, `k`, `w`] mp_tac) >>
     impl_tac >- (simp[] >> first_x_assum irule >> decide_tac) >>
     disch_then ACCEPT_TAC) >>
    (qpat_x_assum `!D k vs. dead_wf D /\ 1 <= k /\ _ ==> _` (K ALL_TAC) >>
     qpat_x_assum `!D k vs vs'. _` (K ALL_TAC) >>
     Induct
     >- (simp_tac (srw_ss()) [MEM, gas_variant_refl, o2_prefix_pad_identity] >>
         rpt strip_tac
         >- (irule o2_prefix_sim_identity >>
             qpat_assum `!k. k <= 37 ==> o1_ctx_shape_at _ _` irule >> decide_tac) >>
         qexistsl_tac [`fuel`, `[]`] >> gvs[]) >>
     rpt strip_tac >>
     `n <= 37` by decide_tac >>
     `n <> 37` by decide_tac >>
     `SUC n - 1 = n` by simp[] >>
     qpat_assum `!k w. 1 <= k /\ _ ==> _` (qspecl_then [`SUC n`, `w`] mp_tac) >>
     impl_tac >- simp[] >>
     qpat_assum `SUC n - 1 = n` (fn th => PURE_REWRITE_TAC [th]) >>
     disch_then (qx_choose_then `mid:venom_state` strip_assume_tac) >>
     `o1_run_state_ok mid` by metis_tac[gas_variant_run_state_ok] >>
     drule_then assume_tac o2_prefix_labels >>
     qpat_assum `n <= 37 ==> !w. _` mp_tac >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `mid:venom_state` mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (qx_choose_then `s:venom_state` strip_assume_tac) >>
     qexists_tac `s` >>
     `gas_variant s w` by metis_tac[gas_variant_trans] >>
     `SUC n < 28 ==> s = w` by (strip_tac >> `n < 28` by decide_tac >> metis_tac[]) >>
     asm_rewrite_tac[] >> gen_tac >> strip_tac >>
     `Row D n (all_at C form n) mid /\
      ctx_sim_fuel I D (all_at C form 0) (all_at C form n) s mid /\
      ^(revert ``0`` ``n:num`` ``s:venom_state`` ``mid:venom_state``) /\
      ^(pad ``0`` (prefix_fold_del ``n:num``) ``s:venom_state`` ``mid:venom_state``) /\
      ^(prefix ``0`` ``n:num`` (filtered (prefix_fold_del ``n:num``))
          ``s:venom_state`` ``mid:venom_state``)` by
       (qpat_assum `!D. _ ==> ctx_sim_fuel I D _ _ s mid /\ _` (qspec_then `D` mp_tac) >>
        simp[]) >>
     `n < 27 ==> Run n (all_at C form n) mid` by
       (strip_tac >> `n < 28` by decide_tac >> metis_tac[]) >>
     qpat_assum `!D. _ ==> ctx_sim_fuel I D _ _ mid w /\ _` (qspec_then `D` mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >> strip_tac >>
     conj_tac >-
       (irule (REWRITE_RULE [combinTheory.I_o_ID]
          (Q.INST [`f` |-> `I:num -> num`, `g` |-> `I:num -> num`] ctx_sim_fuel_trans)) >>
        asm_rewrite_tac[] >> qexistsl_tac [`all_at C form n`, `mid`] >> asm_rewrite_tac[]) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- metis_tac[] >>
     `o1_ctx_shape_at ShapeO2 (all_at C form n)` by metis_tac[] >>
     `(all_at C form 0).ctx_entry = (all_at C form n).ctx_entry` by simp[all_at_def] >>
     `^(prefix_fold_del ``SUC n``) =
       (\e. ^(prefix_fold_del ``n:num``) e \/ ^(prefix_step_del ``SUC n``) e)` by
       (`!p. p <= SUC n <=> p <= n \/ p = SUC n` by decide_tac >>
        simp[FUN_EQ_THM] >> metis_tac[]) >>
     mp_tac (BETA_RULE (Q.INST [`X` |-> `all_at C form 0`, `Y` |-> `all_at C form n`,
        `Z` |-> `all_at C form (SUC n)`, `u` |-> `mid:venom_state`,
        `del1` |-> `^(prefix_fold_del ``n:num``)`,
        `del2` |-> `^(prefix_step_del ``SUC n``)`] o2_prefix_events_trans)) >>
     impl_tac >- asm_rewrite_tac[] >>
     qpat_assum `^(prefix_fold_del ``SUC n``) = _`
       (fn th => PURE_REWRITE_TAC [GSYM (BETA_RULE (REWRITE_RULE [FUN_EQ_THM] th))]) >>
     disch_then ACCEPT_TAC)
QED

Theorem o2_prefix_compose:
  ^prefix_fold_hyps ==>
  !w. o1_run_state_ok w /\
      (!k. k <= 37 ==> ctx_labels_bound (all_at C form k) w.vs_labels) /\
      (!k. k <= 37 ==> Lbl k (all_at C form k) w.vs_labels) ==>
      ?vs. gas_variant vs w /\
           (!D.
            dead_wf D /\ Row D 0 (all_at C form 0) vs /\
            (!k. Run k (all_at C form k) vs) /\
            fmp_variant_room NONE (all_at C form 37) w ==>
            ctx_sim_fuel I D (all_at C form 0) (all_at C form 37) vs w /\
            Row D 37 (all_at C form 37) w /\
            ^(revert ``0`` ``37`` vs ``w:venom_state``) /\
            ^(pad ``0`` stage_del vs ``w:venom_state``) /\
            ^(prefix ``0`` ``37`` (filtered stage_del) vs ``w:venom_state``))
Proof
  strip_tac >>
  mp_tac o2_prefix_fold_inv >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspec_then `37` mp_tac) >>
  `!p. MEM p [28; 33; 36] ==> p <= 37` by
    (simp_tac (srw_ss()) [MEM] >> decide_tac) >>
  `^(prefix_fold_del ``37:num``) = ^stage_del` by
    (simp_tac std_ss [FUN_EQ_THM] >>
     pop_assum (fn th => POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[th])) >>
  qpat_assum `^(prefix_fold_del ``37:num``) = _`
    (fn th => PURE_REWRITE_TAC [th, BETA_RULE (REWRITE_RULE [FUN_EQ_THM] th)]) >>
  simp_tac (srw_ss()) []
QED

(* ===== The stage ===== *)

fun position_facts (g as (asl, _)) =
  (qpat_assum `!k. k < 37 ==> ?view. _` (qspec_then `k - 1` mp_tac) >>
   impl_tac >- decide_tac >>
   `SUC (k - 1) = k` by decide_tac >> pop_assum SUBST1_TAC >> strip_tac) g;

fun static_facts (g as (asl, _)) =
  (`o1_ctx_shape_at ShapeO2 (all_at C form (k - 1)) /\
    EVERY (o2_fn_row_djmp_inv (k - 1)) (all_at C form (k - 1)).ctx_functions` by
     (conj_tac
      >- (qpat_assum `!k. k <= 37 ==> o1_ctx_shape_at _ _` irule >> decide_tac) >>
      qpat_assum `!k. k <= 37 ==> EVERY (o2_fn_row_djmp_inv k) _` irule >>
      decide_tac)) g;

fun rewrite_with facts =
  RULE_ASSUM_TAC (REWRITE_RULE (COND_CLAUSES :: facts)) >>
  REWRITE_TAC (COND_CLAUSES :: facts);

(* Main's stage form from the walk input to position 37.  No equality of
   remaining readings at the exit: a context run's normal exit is a halt,
   nothing reads after it and dead_result_rel ignores readings; the
   stretch stage's entry equality is met where its state at 37 is chosen.
   The padding sits under the input row, beside the event prefix that
   composes it.
   Suppliers of the antecedents, owed: the row family at every k is the
   walk's row step contracts with row 0 at the walk input (the step
   contracts are stated for the o2_fn_row_djmp_inv instance, from which
   fn_steps_from_mono lifted to the stage starts; row 0's instance comes
   from no DJMP at the walk input in the linear arm, the table arm is
   owed); shape and the steps come from the
   schedule's chains (o2_chain_form); the invoke arity at 1 and 9 is
   o2_walk_invoke_param_arity in o2CodeRowsScratch; ptr_defs_ok at 1 is the
   inliner's O2 stage invariant,
   then simplify_cfg_ptr_defs_ok_o2, at 9 m2v_stage_static_o2_ptr_ok;
   the step supplies at 1 to 37 are
   owed by the walk member's supply part; Mem2Var's promotion and return-size rows at 8 and
   MakeSSA's non-degeneracy row at 9 are owed row lines; the
   value-operand labels at 28 are the top's ctx_labels_bound there except
   CODECOPY's data label, owed; callee_first at 26 and 36 is owed (O1's
   walk_callee_first carried along the O2 walk); LoadElimination's run sites
   at 16 and 25 have their supplier under ruling. *)
val prefix_hyps = ``
  (!k. k < 37 ==>
     ?view. ctx_pass_stage rpolicy (EL k o2_fn_passes) view
              (all_at C form k) (all_at C form (SUC k)) /\
            (MEM k [23; 24; 36] ==> view = ^(walk_view ``SUC k``))) /\
  (!k. k <= 37 ==> o1_ctx_shape_at ShapeO2 (all_at C form k)) /\
  (!k. k <= 37 ==> EVERY (o2_fn_row_djmp_inv k) (all_at C form k).ctx_functions) /\
  (!k. ^(o2RunStageTermsLib.scfg_no_djmp k (at k))) /\
  (!j g. j <= 37 /\ MEM g (ctx_fn_names C) ==> (form j g).fn_name = g) /\
  (!k. MEM k [1; 9] ==>
     ctx_invoke_param_arity_ok (all_at C form k) /\
     ?P. EVERY (\fn. o2_ptr_ok P fn /\ ptr_defs_ok P fn)
           (all_at C form k).ctx_functions) /\
  (!k. MEM k [26; 36] ==> ?names. callee_first names (all_at C form k).ctx_functions) /\
  (!k. 1 <= k /\ k <= 37 ==>
     ^(ok_supply_steps ``EL (k - 1) o2_fn_passes`` (at k1) (at k))) /\
  EVERY m2v_promotable_wf (all_at C form 8).ctx_functions /\
  EVERY m2v_return_size_bounded (all_at C form 8).ctx_functions``;

(* ===== The stale fact ===== *)

(* The walk row with the stale fact beside src_inv_of up to 33, the last
   input that asks it.  The fold's row is read at the fold's own state of
   each form, so this conjunct is the slot at 28 and 33 as well as at 16 and
   25, and the run slot keeps the site facts only. *)
(* The stale fact across the pass at k, from the fold's state s of form
   k - 1 to its state t of form k: one state, except that RemoveUnused at 28
   and 33 changes the readings, where s and t are related as in
   prefix_fold_hyps.
   Route: per pass hist_thread_stale_run_carry; the four inputs that ask the
   fact, 16, 25, 28 and 33, are met by o2_prefix_stale_fold.
   Givers:
   - at form 0: o2_stale_run_ok_at_input.  It asks inl_restore_discipline
     there: lowered_, prewalk_ and inliner_inl_restore_discipline, admitted
     in o2RunStagesScratch;
   - make_ssa_retained_phis_non_degenerate at 9, asked by
     make_ssa_hist_thread_steps: o2_make_ssa_input_retained, from the row and
     the shape at 9;
   - o1_run_state_ok s: the fold's, by gas_variant_run_state_ok from t.
   The per-pass steps are owed by name. *)
Theorem o2_walk_stale_run_ok:
  ^prefix_hyps /\ 1 <= k /\ k <= 33 /\ dead_wf D /\
  o1_run_state_ok s /\ o1_run_state_ok t /\
  src_inv_of F o2_ptr_ok D (all_at C form (k - 1)) s /\
  (k - 1 = 28 ==> ^(value_labels (at ``28``) ``s.vs_labels``)) /\
  (if MEM k [28; 33] then
     gas_variant s t /\ ctx_labels_bound (all_at C form (k - 1)) s.vs_labels /\
     ^(pad ``k - 1n`` (ru_del ``k:num``) ``s:venom_state`` ``t:venom_state``)
   else t = s) /\
  o2_stale_run_ok (all_at C form (k - 1)) s ==>
  o2_stale_run_ok (all_at C form k) t
Proof
  cheat
QED

(* The same across RemoveUnused at 28 and 33 alone, two states: o2_prefix_ru's
   antecedents, over every padding of the target, and the stale fact.  Giver of
   o2_walk_stale_run_ok at those two k. *)
Theorem o2_prefix_ru_stale_run_ok:
  MEM k [28; 33] /\
  ctx_pass_stage rpolicy (EL (k - 1) o2_fn_passes) view
    (all_at C form (k - 1)) (all_at C form k) /\
  o1_ctx_shape_at ShapeO2 (all_at C form (k - 1)) /\ ^(bare_rows k1) /\ ^names_kept /\
  dead_wf D /\
  o1_run_state_ok vs' /\ gas_variant vs vs' /\
  ^(pad k1 (ru_del k) vs vs') /\
  ctx_labels_bound (all_at C form (k - 1)) vs.vs_labels /\
  src_inv_of F o2_ptr_ok D (all_at C form (k - 1)) vs /\
  o2_stale_run_ok (all_at C form (k - 1)) vs ==>
  o2_stale_run_ok (all_at C form k) vs'
Proof
  cheat
QED

fun specialize_stale_rows th =
  BETA_RULE (Q.SPECL [`\D k X w. if k = 37
                                then ^(static_end ``X:venom_context`` ``w:venom_state``)
                                else src_inv_of F o2_ptr_ok D X w /\
                                     (k <= 33 ==> o2_stale_run_ok X w)`,
                                `\j X s. MEM j [16; 25] ==> ^(le_run ``X:venom_context`` ``s:venom_state``)`,
                                `\j X L. j = 28 ==> ^(value_labels ``X:venom_context`` (mk_var ("L", type_of ``(s:venom_state).vs_labels``)))`]
                       (Q.GENL [`Row`, `Run`, `Lbl`] th));

val prefix_compose_rows =
  rpt conj_tac
      >- (rpt gen_tac >> strip_tac >> static_facts >>
          Cases_on `k = 37`
          >- (pop_assum SUBST_ALL_TAC >>
              rewrite_with [DECIDE ``37 - 1 = 36 /\ (36 = 37 <=> F)``] >>
              qpat_assum `!k. k < 37 ==> ?view. _` (qspec_then `36` mp_tac) >>
              impl_tac >- decide_tac >> strip_tac >>
              qpat_x_assum `MEM 36 _ ==> _` mp_tac >> impl_tac >- simp[] >>
              disch_then SUBST_ALL_TAC >>
              RULE_ASSUM_TAC (REWRITE_RULE [DECIDE ``SUC 36 = 37``]) >>
              `MEM 36 [26; 36]` by simp[] >>
              irule o2_prefix_last >> metis_tac[]) >>
          `k <= 36` by decide_tac >>
          Q.SUBGOAL_THEN `(k - 1 = 37 <=> F) /\ (k = 37 <=> F)`
            (fn th => rewrite_with [th]) >- decide_tac >>
          `k <= 33 ==> o2_stale_run_ok (all_at C form k) vs` by
            (strip_tac >>
             `k - 1 <= 33` by decide_tac >>
             `~MEM k [28; 33]` by fs[] >>
             mp_tac (Q.INST [`s` |-> `vs`, `t` |-> `vs`] o2_walk_stale_run_ok) >>
             impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
             disch_then ACCEPT_TAC) >>
          asm_rewrite_tac[] >> position_facts >>
          Cases_on `k = 1`
          >- (pop_assum SUBST_ALL_TAC >>
              rewrite_with [DECIDE ``1 - 1 = 0 /\ (1 = 37 <=> F) /\ (0 = 37 <=> F)``] >>
              qpat_assum `!k. ^(o2RunStageTermsLib.scfg_no_djmp k (at k))`
                (qspec_then `0` assume_tac) >>
              irule o2_prefix_first >> metis_tac[]) >>
          `2 <= k /\ k <= 36` by decide_tac >>
          Cases_on `MEM k [24; 25]`
          >- (`MEM (k - 1) [23; 24; 36]` by (gvs[] >> simp[]) >>
              irule o2_prefix_forwarding >> metis_tac[]) >>
          Cases_on `MEM k [30; 31]`
          >- (irule o2_prefix_dse_store >> metis_tac[]) >>
          `(MEM (k - 1) [16; 25] ==> k - 1 < 27) /\
           (MEM (k - 1) [16; 25; 28; 33] ==> k - 1 <= 33) /\
           (k - 1 = 26 ==> MEM 26 [26; 36]) /\
           (k = 9 ==> k - 1 = 8) /\ (k = 10 ==> k - 1 = 9) /\
           (k = 29 ==> k - 1 = 28)` by (rw[] >> simp[]) >>
          `~MEM k [24; 25; 28; 30; 31; 33; 36]` by fs[] >>
          qpat_assum `!k. ^(o2RunStageTermsLib.scfg_no_djmp k (at k))`
            (qspec_then `k - 1` assume_tac) >>
          irule o2_prefix_mid >> metis_tac[])
      >- (rpt gen_tac >> strip_tac >>
          `1 <= k /\ k <= 36` by gvs[] >>
          static_facts >> position_facts >>
          Q.SUBGOAL_THEN `(k - 1 = 37 <=> F) /\ (k = 37 <=> F)`
            (fn th => rewrite_with [th]) >- gvs[] >>
          `EVERY (o2_fn_row (k - 1)) (all_at C form (k - 1)).ctx_functions` by
            metis_tac[EVERY_MONOTONIC, o2_fn_row_djmp_inv_def] >>
          `k <= 33 ==> o2_stale_run_ok (all_at C form k) vs'` by
            (strip_tac >>
             `MEM k [28; 33] /\ k - 1 <= 33` by (fs[MEM] >> decide_tac) >>
             mp_tac o2_prefix_ru_stale_run_ok >>
             impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
             disch_then ACCEPT_TAC) >>
          asm_rewrite_tac[] >> irule o2_prefix_ru >> metis_tac[])
      >- first_assum ACCEPT_TAC >>
      first_assum ACCEPT_TAC;

Theorem o2_prefix_stage:
  (!k. k < 37 ==>
     ?view. ctx_pass_stage rpolicy (EL k o2_fn_passes) view
              (all_at C form k) (all_at C form (SUC k)) /\
            (MEM k [23; 24; 36] ==> view = ^(walk_view ``SUC k``))) /\
  (!k. k <= 37 ==> o1_ctx_shape_at ShapeO2 (all_at C form k)) /\
  (!k. k <= 37 ==> EVERY (o2_fn_row_djmp_inv k) (all_at C form k).ctx_functions) /\
  (!k. ^(o2RunStageTermsLib.scfg_no_djmp k (at k))) /\
  (!j g. j <= 37 /\ MEM g (ctx_fn_names C) ==> (form j g).fn_name = g) /\
  (!k. MEM k [1; 9] ==>
     ctx_invoke_param_arity_ok (all_at C form k) /\
     ?P. EVERY (\fn. o2_ptr_ok P fn /\ ptr_defs_ok P fn)
           (all_at C form k).ctx_functions) /\
  (!k. MEM k [26; 36] ==> ?names. callee_first names (all_at C form k).ctx_functions) /\
  (!k. 1 <= k /\ k <= 37 ==>
     ^(ok_supply_steps ``EL (k - 1) o2_fn_passes`` (at k1) (at k))) /\
  EVERY m2v_promotable_wf (all_at C form 8).ctx_functions /\
  EVERY m2v_return_size_bounded (all_at C form 8).ctx_functions ==>
  !w. o1_run_state_ok w /\
      (!k. k <= 37 ==> ctx_labels_bound (all_at C form k) w.vs_labels) /\
      ^(value_labels (at ``28``) ``w.vs_labels``) ==>
      ?vs.
        gas_variant vs w /\
        (!D.
         dead_wf D /\ src_inv_of F o2_ptr_ok D (all_at C form 0) vs /\
         (!k. MEM k [16; 25] ==> ^(le_run (at k) vs)) /\
         o2_stale_run_ok (all_at C form 0) vs /\
         fmp_variant_room NONE (all_at C form 37) w ==>
         ctx_sim_fuel I D (all_at C form 0) (all_at C form 37) vs w /\
         ^(static_end ``all_at C form 37`` ``w:venom_state``) /\
         (!fuel u.
            run_context fuel (all_at C form 0) vs = Abort Revert_abort u ==>
            ?u'. run_context fuel (all_at C form 37) w = Abort Revert_abort u' /\
                 u'.vs_returndata = u.vs_returndata) /\
         (!name fn lbl fuel.
            (all_at C form 0).ctx_entry = SOME name /\
            lookup_function name (all_at C form 0).ctx_functions = SOME fn /\
            fn_entry_label fn = SOME lbl ==>
            gas_event_pad
              (\e. ?p. MEM p [28; 33; 36] /\
                       ~?i. MEM i (fn_insts (form p (FST e))) /\ i.inst_id = SND e)
              (gas_events_blocks fuel (all_at C form 0) fn
                 (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>))
              vs.vs_gas_readings w.vs_gas_readings) /\
         (!name fn fn' lbl lbl' fuel.
            (all_at C form 0).ctx_entry = SOME name /\
            lookup_function name (all_at C form 0).ctx_functions = SOME fn /\
            fn_entry_label fn = SOME lbl /\
            lookup_function name (all_at C form 37).ctx_functions = SOME fn' /\
            fn_entry_label fn' = SOME lbl' ==>
            ?fuel' extra.
              gas_events_blocks fuel' (all_at C form 37) fn'
                (w with <|vs_prev_bb := NONE; vs_current_bb := lbl'; vs_inst_idx := 0|>) =
              FILTER
                (\e. ~?p. MEM p [28; 33; 36] /\
                          ~?i. MEM i (fn_insts (form p (FST e))) /\ i.inst_id = SND e)
                (gas_events_blocks fuel (all_at C form 0) fn
                   (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) ++
              extra))
Proof
  strip_tac >>
  mp_tac (specialize_stale_rows o2_prefix_compose) >>
  impl_tac >- prefix_compose_rows >>
  rewrite_with [DECIDE ``(0 = 37 <=> F) /\ 0 <= 33``] >>
  strip_tac >> gen_tac >> strip_tac >>
  first_x_assum (qspec_then `w` mp_tac) >>
  impl_tac >- (rw[] >> metis_tac[]) >>
  disch_then (qx_choose_then `vs` strip_assume_tac) >>
  qexists_tac `vs` >> asm_rewrite_tac[] >>
  metis_tac[]
QED

(* o2_prefix_fold_inv at that row.  Its conclusion at n = 28 and n = 33 has
   the stale fact at the state w of those forms.  Of the row's antecedents
   only the stale fact at form 0 is asked, not at 16 and 25. *)
Theorem o2_prefix_stale_fold:
  ^prefix_hyps ==>
  ^(snd (dest_imp (concl (specialize_stale_rows o2_prefix_fold_inv))))
Proof
  strip_tac >> mp_tac (specialize_stale_rows o2_prefix_fold_inv) >>
  impl_tac >- prefix_compose_rows >> disch_then ACCEPT_TAC
QED

Theorem o2_prefix_row_36:
  ^prefix_hyps ==>
  !w. o1_run_state_ok w /\
      (!k. k <= 37 ==> ctx_labels_bound (all_at C form k) w.vs_labels) /\
      ^(value_labels (at ``28``) ``w.vs_labels``) ==>
      ?vs. gas_variant vs w /\
        !D. dead_wf D /\ src_inv_of F o2_ptr_ok D (all_at C form 0) vs /\
            (!k. MEM k [16; 25] ==> ^(le_run (at k) vs)) /\
            o2_stale_run_ok (all_at C form 0) vs ==>
            src_inv_of F o2_ptr_ok D (all_at C form 36) w
Proof
  strip_tac >>
  mp_tac o2_prefix_stale_fold >>
  impl_tac >- asm_rewrite_tac[] >>
  rewrite_with [DECIDE ``0 = 37 <=> F``] >>
  disch_then (qspec_then `36` mp_tac) >>
  simp_tac (srw_ss()) [] >>
  strip_tac >> gen_tac >> strip_tac >>
  first_x_assum (qspec_then `w` mp_tac) >>
  impl_tac >- (rw[] >> metis_tac[]) >>
  disch_then (qx_choose_then `vs` strip_assume_tac) >>
  qexists_tac `vs` >> asm_rewrite_tac[] >> metis_tac[]
QED
