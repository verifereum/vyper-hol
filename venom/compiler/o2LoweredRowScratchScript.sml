(*
 * Scratch, statements only: the lowered memory row (o1_lowered_inv) at form
 * 56, as a conclusion of the stretch from FmpLowering to FmpPrune.  Every
 * Theorem whose proof is `cheat` is a statement, not a result.  Positions
 * count from 1: position p takes form (p - 1) to form p by
 * EL (p - 1) o2_fn_passes.
 *
 * The row is per function, with the callees at form 56, like the stretch.  It
 * covers every state a frame reaches, in the frame and in the frames it calls.
 *)
Theory o2LoweredRowScratch
Ancestors
  o2FmpLoweringHandoffDefs o2MiddleStretchDefs o2ScfgDjumpInvariantDefs
  o2MiddleStretch o2StretchStageFold o2PrefixStageFold
  o1PassContract o1PassLift o2UnitShapeDefs o2FnRowCheck fcgDefs dftRunRel
  gasEventPadding gasEvents contextRawReachable contextCodegenRel unitMemInv
  o2DynRootsDefs o2DynSepTransport dftGasFromListTraceDefs ctxLookupAgree
  stackPlanGen passSimulationDefs memLocDefs o1SafeUpto loadElimSites paramLayout
  venomPassSchedule venomWf venomInst venomState list
  o2FmpHandoffDynSep o2FmpHandoffFrame decodeAbortDefs decodeStopReach
  o2LateRow invokeCopyFwdCommonDefs o2DynSepGuards o2DynSepComposeScratch
  o2RunKeepBoundary midRu45Steps midRu45Blocks midRu45Runs
  o2RunRemoveUnusedKeep o2RemoveUnusedKeepOrder midRu45Padding
  o2RunAssignElim o2Keep2Step o2RemoveUnusedKeepShape removeUnusedCorrectnessProofs
  removeUnusedDefs venomFnInstsProofs contextCodegenRelProps gasEventsFuel gasCount
  venomExecProofs venomExecProps venomInstProps rich_list arithmetic
  dftGasFromListTraceNames stateEquiv o1ContractSue cfgTransformProps
  removeUnusedProofs removeUnusedGasProofs stateFrame
  o2LateSccp sccpCorrectnessProofs sccpDefs
  assignElimDefs assignElimStructure assignElimReach assignElimStep passSharedDefs
  stateEquivProps o2AssignElimWindow venomInstructionLookup o2UnitShapeProps
  o1MakeSsaParams codegenRel venomWfProps o2Keep2Access o2RunAssignElimCarry execEquivParamProps

(* ===== The rows, spelt over landed definitions ===== *)

val g = ``g:string``;
val form = ``form : num -> string -> ir_function``;
val s = ``s:venom_state``;
val t = ``t:venom_state``;

(* t applied to xs, reduced; and with a filter that is always true left out. *)
fun ap t xs = foldl (fn (x,f) => beta_conv (mk_comb (f,x))
                       handle HOL_ERR _ => mk_comb (f,x)) t xs;
val every = ``\v:venom_state. T``;
fun within ok v tm = if aconv ok every then tm else mk_conj (tm, ap ok [v]);
fun conjs tms = list_mk_conj (List.concat (map strip_conj tms));

(* Every state in ok reached from f's entry state, callees included, keeps the
   lowered memory fact.  The uncut row and the row before the n-th reading are
   its instances at every and at gas_cut n st. *)
fun lowered_where ok X f st = ``
  !s1 fn inst v.
    ^(within ok ``v:venom_state``
        ``enters_block ^f ^st s1 /\ frag_reachable ^X ^f s1 fn inst v``) ==>
    lowered_mem_fact eom ^X fn inst v``;

val lowered = lowered_where every;

(* The premise of disjoint_ranges_lowered_mem_ok on the static end and st's
   initial fmp.  Plan success gives it: generate_context_plan_spill_coverage. *)
fun spill_gap st = ``
  w2n ^st.vs_initial_fmp = 0 \/ eom < w2n ^st.vs_initial_fmp``;

(* g at form q, in its stretch context. *)
fun at_form row q = row ``stretch_ctx C form ^q g`` ``^form ^q g``;

(* h's entry at form 37 and at form q, related as the stretch relates them,
   with the readings of the GAS instructions in del taken out. *)
fun related X' h q del = ``
  fmp_stretch_root D (all_at C form 37) ^X' vs' fmp eom gs /\
  fmp_stretch_entry D (all_at C form 37) (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn pr fl (form 37 ^h) (form ^q ^h) ei s t /\
  (!fuel. gas_event_pad ^del
            (gas_events_blocks fuel (all_at C form 37) (form 37 ^h) s)
            s.vs_gas_readings t.vs_gas_readings)``;

(* The row of h at form 56, from every related entry. *)
fun row_56 X' h del = ``
  !D gs sm lo stk PG G tn pr fl ei s t.
    ^(related X' h ``56n`` del) ==> ^(lowered X' ``^form 56 ^h`` t)``;

(* The readings RemoveUnused takes out, over the whole stretch. *)
val removed_gas = ``
  \e:string # num.
     ?p. MEM p [45n; 50; 55] /\
         ~?i. MEM i (fn_insts (^form p (FST e))) /\ i.inst_id = SND e``;

(* What the walk gives of g's forms between positions a and b, and the
   callees' rows at 56. *)
fun forms a b = ``
  MEM g (ctx_fn_names C) /\
  (!q h. 37 <= q /\ q <= 56 /\ MEM h (ctx_fn_names C) ==>
     (form q h).fn_name = h) /\
  (!q. 37 <= q /\ q <= 56 ==>
     callee_first names (MAP (form q) (ctx_fn_names C))) /\
  (!q. ^a < q /\ q <= ^b ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (q - 1) o2_fn_passes) observed sp
         (form (q - 1) g) out /\
       out.fpo_function = form q g /\
       (MEM q [39; 48] ==> ir_supply_inst_ok sp)) /\
  (!q. ^a <= q /\ q <= ^b ==>
     o1_fn_shape_at ShapeO2 (stretch_ctx C form q g) (form q g) /\
     o2_fn_row_djmp_inv q (form q g)) /\
  (!q. ^a <= q /\ q < ^b ==>
     EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
       (stretch_ctx C form q g).ctx_functions) /\
  (!h. MEM h (ctx_fn_names C) ==> o2_fn_row_djmp_inv 56 (form 56 h))``;

(* At form 56 every stretch context is the one with all functions at 56. *)
Theorem stretch_ctx_56:
  MEM h (ctx_fn_names C) /\
  (!h. MEM h (ctx_fn_names C) ==> (form 56 h).fn_name = h) ==>
  stretch_ctx C form 56 h = all_at C form 56
Proof
  strip_tac >>
  `(form 56 h).fn_name = h` by metis_tac[] >>
  simp[stretch_ctx_def,ctx_with_fn_def,all_at_def,
       venom_context_component_equality,o1FnScheduleDecompTheory.replace_fn_def,
       MAP_COMPOSE,combinTheory.o_DEF,MAP_EQ_f] >>
  rpt strip_tac >>
  rename1 `MEM g0 C.ctx_functions` >>
  `MEM g0.fn_name (ctx_fn_names C)` by
    (simp[ctx_fn_names_def,MEM_MAP] >> metis_tac[]) >>
  `(form 56 g0.fn_name).fn_name = g0.fn_name` by metis_tac[] >>
  Cases_on `g0.fn_name = h` >> asm_rewrite_tac[]
QED

(* The root conditions read their target context at the entry's name and the
   static ends only, so they hold at g's stretch context at any form that keeps
   g's end iff they hold with all functions at 56.  Each pass from 38 on keeps
   the end: FSLE_Preserve, as in ctx_pass_stage_max_live_eom. *)
Theorem fmp_stretch_root_all_at_56:
  (!h. MEM h (ctx_fn_names C) ==> (form 56 h).fn_name = h) /\
  (form p g).fn_name = g /\ (form p g).fn_eom = (form 56 g).fn_eom ==>
  (fmp_stretch_root D X (stretch_ctx C form p g) vs' fmp eom gs <=>
   fmp_stretch_root D X (all_at C form 56) vs' fmp eom gs)
Proof
  strip_tac >>
  `collect_fn_eoms (stretch_ctx C form p g).ctx_functions =
   collect_fn_eoms (all_at C form 56).ctx_functions` by
    (irule o1ComposeSupportTheory.collect_fn_eoms_rel >>
     simp[stretch_ctx_def,ctx_with_fn_def,all_at_def,LIST_REL_EL_EQN,
          o1ScheduleDecompHelpersTheory.replace_fn_EL,EL_MAP] >>
     rpt strip_tac >>
     rename1 `j < LENGTH C.ctx_functions` >>
     `MEM (EL j C.ctx_functions).fn_name (ctx_fn_names C)` by
       (simp[ctx_fn_names_def,MEM_MAP] >> metis_tac[EL_MEM]) >>
     ` (form 56 (EL j C.ctx_functions).fn_name).fn_name =
         (EL j C.ctx_functions).fn_name` by metis_tac[] >>
     simp[] >> CASE_TAC >> fs[]) >>
  `max_live_eom (stretch_ctx C form p g) = max_live_eom (all_at C form 56)` by
    (qpat_x_assum `collect_fn_eoms _ = _` mp_tac >>
     simp[max_live_eom_def,stretch_ctx_def,ctx_with_fn_def,all_at_def]) >>
  simp[fmp_stretch_root_def,fmp_variant_room_def] >>
  simp[stretch_ctx_def,ctx_with_fn_def,all_at_def]
QED

(* The FmpLowering step of g, in fmp_handoff_dyn_sep's form.  The names at 37
   and 56 are the stretch's own conjunct: a callee looked up in either context
   is that name's form. *)
val lowering_step = ``
  MEM g (ctx_fn_names C) /\
  lookup_function g (all_at C form 37).ctx_functions = SOME (form 37 g) /\
  lookup_function g (stretch_ctx C form 38 g).ctx_functions = SOME (form 38 g) /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp (form 37 g) out /\
  out.fpo_function = form 38 g /\
  (!q h. MEM q [37; 56] /\ MEM h (ctx_fn_names C) ==>
     (form q h).fn_name = h) /\
  fmp_lowering_view (stretch_ctx C form 38 g) (form 37 g) observed /\
  fmp_stretch_callees Del (all_at C form 37) (stretch_ctx C form 38 g)
    vs' fmp eom (form 37 g) /\
  ^(related ``stretch_ctx C form 38 g`` g ``38n``
      ``\e. FST e <> g /\ (Del : string # num -> bool) e``)``;

(* fn's own-frame visits at one fuel. *)
fun visits fuel X f st = ``
  o2DynRootsDefs$frame_visits []
    (dftGasFromListTraceDefs$trace_function ^fuel ^X ^f ^st)``;

(* ===== Position 38 ===== *)

(* FmpLowering gives the row from the static facts at form 37, which
   fmp_stretch_root holds, and from the callees' rows at form 56. *)
Theorem fmp_lowering_lowered_row:
  ^lowering_step /\
  (!nm. MEM nm (fn_invoke_targets (form 37 g)) ==>
     ^(row_56 ``stretch_ctx C form 38 g`` ``nm:string``
         ``Del : string # num -> bool``)) ==>
  ^(at_form lowered ``38n`` t)
Proof
  cheat
QED

(* What the assembly of fmp_lowering_lowered_row cites beside
   fmp_handoff_kept_mem, fmp_dyn_entry_intro and fmp_handoff_dyn_map. *)

(* The callee leg, at a call visit of g's lowered run.  The conclusion is what
   the row's callee hypothesis asks, at the state the call sets up.  Beyond the
   visit relation it needs the padding at that visit, which the walk carries
   (fmp_dyn_block_point, by frame_gas_link) and fmp_handoff_dyn_map does not
   export; so it starts from the entry, whose padding the row has.
   nm <> g comes from callee_first in fmp_stretch_root, by
   ld_list_precedes_irrefl. *)
Theorem fmp_lowering_call_visit:
  ^lowering_step /\
  MEM (e,form 38 g,i,u)
    ^(visits ``fuel:num`` ``stretch_ctx C ^form 38 g`` ``^form 38 g`` t) /\
  i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\
  eval_operands ops u = SOME args /\
  lookup_function nm (stretch_ctx C form 38 g).ctx_functions = SOME h /\
  setup_callee h args u = SOME ct ==>
  nm <> g /\ h = form 56 nm /\ MEM nm (fn_invoke_targets (form 37 g)) /\
  ?sm lo stk PG G tn pr fl ei cs.
    ^(subst [s |-> ``cs:venom_state``, t |-> ``ct:venom_state``]
        (related ``stretch_ctx C ^form 38 g`` ``nm:string`` ``56n``
           ``Del : string # num -> bool``))
Proof
  cheat
QED

(* The two bounds of fmp_handoff_kept_mem are the row's. *)
Theorem fmp_dyn_visit_bounds:
  fmp_dyn_visit fr D pt (ev,fn,inst,u) ==>
  max_live_eom fr.hfr_target = SOME fr.hfr_eom /\
  w2n pt.fdp_target.vs_initial_fmp = w2n fr.hfr_root.vs_initial_fmp
Proof
  cheat
QED

(* fmp_dyn_expansion_no_access, on ranges. *)
Theorem fmp_dyn_expansion_no_ranges:
  fmp_dyn_expansion fr pt xs /\ MEM inst xs ==> inst_mem_ranges inst u = []
Proof
  cheat
QED

(* fmp_dyn_pure_decode_no_access, on ranges. *)
Theorem fmp_dyn_pure_decode_no_ranges:
  pure_decode_run (inst::rest) u ==> inst_mem_ranges inst u = []
Proof
  cheat
QED

(* A visit that touches memory outside the two exemptions is the kept one.  At
   a call both instructions are INVOKE, which has no range of its own. *)
Theorem fmp_dyn_visit_ranges_kept:
  fmp_dyn_visit fr D pt (ev,fn,inst,u) /\ ~mem_check_exempt fn inst u ==>
  inst_mem_ranges inst u = [] \/ inst = pt.fdp_inst /\ u = pt.fdp_target
Proof
  cheat
QED

(* fmp_handoff_kept_mem's three side conditions at a kept visit, from
   fmp_dyn_kept_decode_exempt and fmp_dyn_kept_revert_exempt once those are
   exported. *)
Theorem fmp_dyn_kept_not_exempt:
  fmp_dyn_visit fr D pt (ev,fn,pt.fdp_inst,pt.fdp_target) /\
  ~mem_check_exempt fn pt.fdp_inst pt.fdp_target /\
  inst_mem_ranges pt.fdp_inst pt.fdp_target <> [] ==>
  ~decode_stop pt.fdp_prov pt.fdp_taint fr.hfr_fn
     (fmp_handoff_align pt.fdp_source pt.fdp_target) /\
  ~in_revert_forward fr.hfr_fn
     (fmp_handoff_align pt.fdp_source pt.fdp_target) /\
  pt.fdp_inst.inst_opcode <> PHI
Proof
  cheat
QED

(* ===== Positions 39 to 55 ===== *)

(* The input's gas events, and those a pass deletes. *)
fun events X f s = ``gas_events_blocks fuel ^X ^f ^s``;

val removed_at = ``
  \e:string # num.
     FST e = g /\ ~?i. MEM i (fn_insts (^form p g)) /\ i.inst_id = SND e``;

val nothing = ``\e:string # num. F``;

fun kept_count del tm = ``LENGTH (FILTER (\e. ~^del e) ^tm)``;

(* The source state v has read m times from s's readings, the target state u
   once from rs for each of those m events that is kept. *)
fun replay del X f s rs = ``
  \(v:venom_state) (u:venom_state).
    ?fuel m.
      m <= LENGTH ^(events X f s) /\
      v.vs_gas_readings = DROP m ^s.vs_gas_readings /\
      u.vs_gas_readings =
        DROP ^(kept_count del ``TAKE m ^(events X f s)``) ^rs``;

(* rs pads the events before every target state in ok.  At every this is the
   padding of the whole run; at a gas cut, that of its first n events. *)
fun padded_where ok del X f s rs = ``
  !fuel m (u:venom_state).
    ^(within ok ``u:venom_state`` ``
        m <= LENGTH ^(events X f s) /\
        u.vs_gas_readings =
          DROP ^(kept_count del ``TAKE m ^(events X f s)``) ^rs``) ==>
    gas_event_pad ^del (TAKE m ^(events X f s)) ^s.vs_gas_readings ^rs``;

(* A state with at least the readings of one in ok is in ok.  Readings only
   shrink along a run, so ok holds on an initial part of it. *)
fun closed ok = ``
  !(v:venom_state) (u:venom_state).
    ^ok u /\ LENGTH u.vs_gas_readings <= LENGTH v.vs_gas_readings ==> ^ok v``;

fun linked E src_ok tgt_ok = ``
  !(v:venom_state) (u:venom_state).
    ^(ap E [``v:venom_state``, ``u:venom_state``]) /\ ^tgt_ok u ==> ^src_ok v``;

(* frag_reachable takes any block with the current label, gas_events_blocks the
   first, so the two agree only where labels are distinct
   (active_inst_lookup_distinct).  The supplier is wf_function, here the shape
   clause of the stretch at every form from 38 on. *)
fun distinct_labels X = ``
  EVERY (\h. ALL_DISTINCT (fn_labels h)) ((^X).ctx_functions)``;

(* le_sites_ok on the visits in ok. *)
fun le_sites_where ok X f st = ``
  !fuel vs.
    vs = FILTER (\(e,fn,inst,v). ^(ap ok [``v:venom_state``]))
           ^(visits ``fuel:num`` X f st) ==>
    dyn_sep vs /\
    (!k. k < LENGTH vs ==> le_static_sites_ok ^f vs k) /\
    EVERY (\(e,fn,inst,v). le_static_access_ok ^f inst v) vs``;

(* The run-free premises, common to the filtered row and its two readings.
   - bound labels: a deleted instruction with an unbound label stops only the
     input's run;
   - 39, MakeSSA: every parameter the function reads is in range.  At a callee
     frame from the arity conjunct of o2_stretch_lowered_row; the entry function
     has no parameters, by its shape;
   - 43, MemMerge: no DLOAD, a hypothesis of the stage, and spill_gap. *)
val mid_side = [``39 <= p``, ``p <= 55n``, forms ``p - 1n`` ``p:num``, ``
  fn_entry_state (^form (p - 1) g) s /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  ctx_labels_bound (stretch_ctx C ^form (p - 1) g) s.vs_labels /\
  (^(distinct_labels ``stretch_ctx C ^form (p - 1) g``)) /\
  (p = 39 ==> make_ssa_params_in_range (^form 38 g) s) /\
  (p = 43 ==>
     EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
       (fn_insts (^form 42 g)) /\
     (^(spill_gap s))) /\
  (p = 44 ==> ~s.vs_call_ctx.cc_static)``];

val src_X = ``stretch_ctx C ^form (p - 1) g``;
val src_f = ``^form (p - 1) g``;
val src_ok = ``src_ok : venom_state -> bool``;
val tgt_ok = ``tgt_ok : venom_state -> bool``;
val rs = ``rs : bytes32 list``;

fun where_premises p = subst [``p:num`` |-> p] (conjs (mid_side @ [
  ``MEM p [44n; 53] ==> ^(le_sites_where src_ok src_X src_f s)``,
  closed src_ok, closed tgt_ok,
  linked (replay removed_at src_X src_f s rs) src_ok tgt_ok,
  padded_where tgt_ok removed_at src_X src_f s rs,
  at_form (lowered_where src_ok) ``p - 1n`` s]));

fun where_row p =
  at_form (lowered_where tgt_ok) p ``s with vs_gas_readings := ^rs``;

(* Position 44, LoadElimination: mid_lowered_row_where at p = 44, admitted as
   it stands. *)
Theorem le_lowered_row_where:
  ^(where_premises ``44n``) ==> ^(where_row ``44n``)
Proof
  cheat
QED

(* mid_lowered_row_where with both filters always true. *)
Theorem mid_lowered_row:
  ^(conjs (mid_side @ [
      ``MEM p [44n; 53] ==> le_sites_ok ^src_X ^src_f s``,
      ``!fuel. gas_event_pad ^removed_at ^(events src_X src_f s)
                 s.vs_gas_readings ^rs``,
      at_form lowered ``p - 1n`` s])) ==>
  ^(at_form lowered ``p:num`` ``s with vs_gas_readings := ^rs``)
Proof
  cheat
QED

(* At a position whose event clause deletes nothing, no event of the input's
   run is one of removed_at: the padded_where premise above is then the one at
   nothing.  The run is that of form (p - 1) g from s, the pass's own input,
   not the stretch's entry run.  The clause is the position's fixed filling. *)
Theorem mid_input_events_kept:
  mid_fn_rel Guard ^nothing ^src_X (stretch_ctx C ^form p g)
    ^src_f (^form p g) /\
  Guard ^src_X ^src_f s /\
  fn_entry_state ^src_f s /\ fn_entry_state (^form p g) s /\
  lookup_function g (stretch_ctx C ^form p g).ctx_functions =
    SOME (^form p g) ==>
  !fuel. EVERY (\e. ~^removed_at e) ^(events src_X src_f s)
Proof
  cheat
QED

(* Position 53, CSE, before the cut: the first m events of the input's run
   are none of removed_at when a state that has read m times from s is in
   src_ok.  Those are the events that padded_where reads at a target state u:
   linked puts in src_ok every v that has read m times.
   mid_input_events_kept does not serve here, for its clause asks the site
   facts on the whole run.  mid_lowered_row_where at 53 holds every hypothesis
   on s and src_ok.  Givers:
   - the forms from 52 to 53 and the entry state: where_premises, whose forms
     are a part of o2_stretch_lowered_row's (this file, admitted);
   - the site facts in src_ok: cse53_cut_sites (o2CutStageScratch, admitted, at
     d6a9ecf7cf9a), which takes their carry from 44 to 52 as a hypothesis with
     no giver;
   - src_ok closed: gas_cut_def at a gas cut;
   - m within the events: the target state's own premise in padded_where;
   - v in src_ok with its readings: linked, from replay_gas_cut (this file,
     proved), at the source state that has read m times. *)
Theorem cse_cut_input_events_kept:
  ^(conjs [forms ``52n`` ``53n``, ``fn_entry_state (^form 52 g) s``,
      le_sites_where src_ok ``stretch_ctx C ^form 52 g`` ``^form 52 g`` s,
      closed src_ok]) ==>
  !fuel m v.
    m <= LENGTH ^(events ``stretch_ctx C ^form 52 g`` ``^form 52 g`` s) /\
    v.vs_gas_readings = DROP m s.vs_gas_readings /\ ^src_ok v ==>
    EVERY (\e. ~^(subst [``p:num`` |-> ``53n``] removed_at) e)
      (TAKE m ^(events ``stretch_ctx C ^form 52 g`` ``^form 52 g`` s))
Proof
  cheat
QED

(* The two filters of a cut are linked, and rs pads up to the target's cut.
   With no fuel reaching n events, k is free and every state is inside. *)
Triviality gas_cut_filter_mono:
  !n m. n <= m ==> !P xs.
    LENGTH (FILTER P (TAKE n xs)) <= LENGTH (FILTER P (TAKE m xs))
Proof
  Induct >> simp[] >> Cases_on `m` >> simp[] >>
  rpt strip_tac >> Cases_on `xs` >> simp[] >>
  Cases_on `P h` >> simp[] >> metis_tac[]
QED

Theorem replay_gas_cut:
  (!fuel. gas_event_pad del (TAKE n (gas_events_blocks fuel X f s))
            s.vs_gas_readings rs) /\
  (!fuel. n <= LENGTH (gas_events_blocks fuel X f s) ==>
     k = LENGTH (FILTER (\e. ~del e) (TAKE n (gas_events_blocks fuel X f s))) /\
     k <= LENGTH rs) ==>
  ^(linked (replay ``del : string # num -> bool`` ``X:venom_context``
              ``f:ir_function`` s rs)
      ``gas_cut n s`` ``gas_cut k (s with vs_gas_readings := rs)``) /\
  ^(padded_where ``gas_cut k (s with vs_gas_readings := rs)``
      ``del : string # num -> bool`` ``X:venom_context`` ``f:ir_function`` s rs)
Proof
  simp[gas_cut_def] >> strip_tac >> conj_tac
  >- (rpt strip_tac >>
      `LENGTH u.vs_gas_readings = LENGTH rs -
       LENGTH (FILTER (\e. ~del e) (TAKE m (gas_events_blocks fuel X f s)))` by
        asm_rewrite_tac[LENGTH_DROP] >>
      `LENGTH v.vs_gas_readings = LENGTH s.vs_gas_readings - m` by
        asm_rewrite_tac[LENGTH_DROP] >>
      `m < n` by
        (spose_not_then assume_tac >>
         `n <= m /\ n <= LENGTH (gas_events_blocks fuel X f s)` by decide_tac >>
         first_x_assum drule >> strip_tac >>
         `LENGTH (FILTER (\e. ~del e) (TAKE n (gas_events_blocks fuel X f s))) <=
          LENGTH (FILTER (\e. ~del e) (TAKE m (gas_events_blocks fuel X f s)))` by
           (irule gas_cut_filter_mono >> simp[]) >>
         decide_tac) >> decide_tac) >>
  rpt strip_tac >>
  `LENGTH u.vs_gas_readings = LENGTH rs -
   LENGTH (FILTER (\e. ~del e) (TAKE m (gas_events_blocks fuel X f s)))` by
    asm_rewrite_tac[LENGTH_DROP] >>
  `m < n` by
    (spose_not_then assume_tac >>
     `n <= m /\ n <= LENGTH (gas_events_blocks fuel X f s)` by decide_tac >>
     first_x_assum drule >> strip_tac >>
     `LENGTH (FILTER (\e. ~del e) (TAKE n (gas_events_blocks fuel X f s))) <=
      LENGTH (FILTER (\e. ~del e) (TAKE m (gas_events_blocks fuel X f s)))` by
       (irule gas_cut_filter_mono >> simp[]) >>
     decide_tac) >>
  irule midRu45PaddingTheory.gas_event_pad_prefix >>
  qexists_tac `TAKE n (gas_events_blocks fuel X f s)` >> simp[] >>
  simp[rich_listTheory.IS_PREFIX_APPEND] >>
  qexists_tac `DROP m (TAKE n (gas_events_blocks fuel X f s))` >>
  `m <= n` by decide_tac >>
  `TAKE m (TAKE n (gas_events_blocks fuel X f s)) =
   TAKE m (gas_events_blocks fuel X f s)` by simp[rich_listTheory.TAKE_TAKE_T] >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >> simp[]
QED

(* mid_lowered_row_where at a cut, through replay_gas_cut: the row known only
   before the input's n-th reading holds before the output's k-th, k the number
   of the first n events the pass keeps.  On main the same is
   post_fmp_stages_cut_lowered_memory (gasFocusPostFmpCutLoweredMemory:8).
   Read by the callees' premise of fmp_lowering_lowered_row_cut. *)
Theorem mid_lowered_row_cut:
  ^(conjs (mid_side @ [
      ``MEM p [44n; 53] ==> ^(le_sites_where ``gas_cut n ^s`` src_X src_f s)``,
      ``!fuel. gas_event_pad ^removed_at (TAKE n ^(events src_X src_f s))
                 s.vs_gas_readings ^rs``,
      ``!fuel. n <= LENGTH ^(events src_X src_f s) ==>
          k = LENGTH (FILTER (\e. ~^removed_at e)
                        (TAKE n ^(events src_X src_f s))) /\
          k <= LENGTH ^rs``,
      at_form (lowered_where ``gas_cut n ^s``) ``p - 1n`` s])) ==>
  ^(at_form (lowered_where ``gas_cut k (^s with vs_gas_readings := ^rs)``)
      ``p:num`` ``s with vs_gas_readings := ^rs``)
Proof
  cheat
QED

(* ===== The row from a pass's access pairing ===== *)

Triviality frag_active_step_ctx_agree:
  ctx_agree R ctx ctx' /\ fn_calls_within R fn /\ active_inst fn inst s ==>
  step_inst fuel ctx inst s = step_inst fuel ctx' inst s
Proof
  strip_tac >> drule_all fn_calls_within_active >> strip_tac >>
  drule run_defs_ctx_agree >> strip_tac >> metis_tac[]
QED

Triviality frag_reachable_ctx_agree_forward:
  !ctx h s0 fn inst s. frag_reachable ctx h s0 fn inst s ==>
    !R ctx'. ctx_agree R ctx ctx' /\ fn_calls_within R h ==>
      frag_reachable ctx' h s0 fn inst s /\ fn_calls_within R fn
Proof
  ho_match_mp_tac frag_reachable_ind >> rpt conj_tac
  >- (rpt strip_tac >> simp[frag_reachable_start])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      first_x_assum drule_all >> strip_tac >>
      rename1 `step_inst fuel ctx inst s = OK stepped` >>
      `step_inst fuel ctx' inst s = OK stepped` by metis_tac[frag_active_step_ctx_agree] >>
      simp[] >> irule frag_reachable_next >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      first_x_assum drule_all >> strip_tac >>
      rename1 `step_inst fuel ctx inst s = OK stepped` >>
      `step_inst fuel ctx' inst s = OK stepped` by metis_tac[frag_active_step_ctx_agree] >>
      simp[] >> irule frag_reachable_block >> metis_tac[])
  >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  drule_all fn_calls_within_active >> strip_tac >>
  rename1 `lookup_function nm ctx.ctx_functions = SOME callee` >>
  `lookup_function nm ctx'.ctx_functions = SOME callee /\ fn_calls_within R callee` by
    metis_tac[ctx_agree_invoke, fn_calls_within_def] >>
  simp[] >> irule frag_reachable_callee >> metis_tac[]
QED

(* The callee leg of a middle step.  R is \h. list_precedes h g names: its first
   premise is stretch_contexts_agree_on_callees, its second comes by
   ctx_agree_selected_calls, or by stretch_function_callee_scope for g itself.
   lowered_mem_fact reads nothing of its context, so this carries a callee's
   row across.  Belongs beside raw_reachable_ctx_agree. *)
Theorem frag_reachable_ctx_agree:
  ctx_agree R X X' /\ fn_calls_within R h ==>
  (frag_reachable X h s1 fn inst v <=> frag_reachable X' h s1 fn inst v)
Proof
  metis_tac[frag_reachable_ctx_agree_forward, ctx_agree_sym]
QED

(* No pass in the next two.  A state the row covers is reached in f's own
   frame, or behind a call that frame reaches.  A state the frame reaches is a
   visit: frame_reach_trace_function_visit (o2HistoryTraceBridge). *)
Triviality frag_reachable_own_or_call_ind:
  !X f s1 fn inst v. frag_reachable X f s1 fn inst v ==>
  !s. enters_block f s s1 ==>
  fn = f /\ frame_reach X f s inst v \/
  ?i u nm ops h args cs s2.
    frame_reach X f s i u /\ i.inst_opcode = INVOKE /\
    decode_invoke i = SOME (nm,ops) /\
    lookup_function nm X.ctx_functions = SOME h /\
    eval_operands ops u = SOME args /\ setup_callee h args u = SOME cs /\
    enters_block h cs s2 /\ frag_reachable X h s2 fn inst v
Proof
  ho_match_mp_tac frag_reachable_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- metis_tac[frame_reach_start]
  >- (first_x_assum drule >> strip_tac
      >- (disj1_tac >> simp[] >> metis_tac[frame_reach_next]) >>
      disj2_tac >> metis_tac[frag_reachable_next])
  >- (first_x_assum drule >> strip_tac
      >- (disj1_tac >> simp[] >> metis_tac[frame_reach_block]) >>
      disj2_tac >> metis_tac[frag_reachable_block]) >>
  first_x_assum drule >> strip_tac >> disj2_tac
  >- metis_tac[frag_reachable_start] >>
  metis_tac[frag_reachable_callee]
QED

Theorem frag_reachable_own_or_call:
  enters_block f s s1 /\ frag_reachable X f s1 fn inst v ==>
  fn = f /\ frame_reach X f s inst v \/
  ?i u nm ops h args cs s2.
    frame_reach X f s i u /\ i.inst_opcode = INVOKE /\
    decode_invoke i = SOME (nm,ops) /\
    lookup_function nm X.ctx_functions = SOME h /\
    eval_operands ops u = SOME args /\ setup_callee h args u = SOME cs /\
    enters_block h cs s2 /\ frag_reachable X h s2 fn inst v
Proof
  rpt strip_tac >> drule frag_reachable_own_or_call_ind >> simp[]
QED

(* The filtered form of lowered_row_same_readings, on the states themselves:
   f's run on rs, up to a state in ok, is its run on s's own readings.  Read
   for the readings' change at a pass that deletes no GAS, and for a callee of
   RemoveUnused, which has no deleted event. *)
Triviality replay_prefix_from_pad:
  ^(conjs [closed ``ok : venom_state -> bool``,
    padded_where ``ok : venom_state -> bool`` nothing ``X:venom_context``
        ``f:ir_function`` s rs]) ==>
  !n fuel u. ok u /\ u.vs_gas_readings = DROP n rs /\
    n <= LENGTH (gas_events_blocks fuel X f (s with vs_gas_readings := rs)) ==>
    n <= LENGTH (gas_events_blocks fuel X f s) /\
    gas_prefix n s.vs_gas_readings = gas_prefix n rs
Proof
  strip_tac >> Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  `ok (u with vs_gas_readings := DROP n rs)` by
    (first_x_assum irule >> qexists_tac `u` >> simp[LENGTH_DROP] >> decide_tac) >>
  `n <= LENGTH (gas_events_blocks fuel X f s) /\
   gas_prefix n s.vs_gas_readings = gas_prefix n rs` by
    (first_x_assum irule >> conj_tac >- decide_tac >>
     qexists_tac `u with vs_gas_readings := DROP n rs` >> simp[]) >>
  `TAKE (SUC n) (gas_events_blocks fuel X f (s with vs_gas_readings := rs)) =
   TAKE (SUC n) (gas_events_blocks fuel X f s)` by
    metis_tac[CONJUNCT2 (CONJUNCT2 o2GasEventsCausalTheory.gas_events_prefix_causal)] >>
  `SUC n <= LENGTH (gas_events_blocks fuel X f s)` by
    (pop_assum (mp_tac o AP_TERM ``LENGTH : (string # num) list -> num``) >>
     simp[LENGTH_TAKE_EQ] >> decide_tac) >>
  `gas_event_pad (\e. F) (TAKE (SUC n) (gas_events_blocks fuel X f s))
       s.vs_gas_readings rs` by
    (first_x_assum irule >> simp[LENGTH_TAKE] >> qexists_tac `u` >> simp[]) >>
  fs[midRu45PaddingTheory.gas_event_pad_kept_prefix,LENGTH_TAKE_EQ] >> gvs[]
QED

val cursor_events = ``\n X fn u.
  case lookup_block u.vs_current_bb fn.fn_blocks of
    NONE => []
  | SOME bb => gas_events_block n X fn.fn_name bb u ++
    (case exec_block n X bb u of
       OK w => if w.vs_halted then [] else gas_events_blocks n X fn w
     | _ => [])``;

Triviality cursor_events_enter:
  enters_block f s u ==>
  ^cursor_events n X f u = gas_events_blocks (SUC n) X f s
Proof
  rw[enters_block_def] >>
  metis_tac[gasEventsTheory.gas_events_blocks_current_entry]
QED

Triviality cursor_events_mono:
  n <= m ==> LENGTH (^cursor_events n X f u) <= LENGTH (^cursor_events m X f u)
Proof
  strip_tac >> drule gasEventsFuelTheory.gas_events_current_fuel_prefix >>
  disch_then (qspecl_then [`u`,`f`,`X`] strip_assume_tac) >> simp[]
QED

Triviality cursor_step_next:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i u /\
  ~is_terminator i.inst_opcode /\ step_inst k X i u = OK post ==>
  !n. ?m. gas_count_step k X i u +
    LENGTH (^cursor_events n X fn (post with vs_inst_idx := SUC u.vs_inst_idx)) <=
    LENGTH (^cursor_events m X fn u)
Proof
  strip_tac >> gen_tac >> qexists_tac `k+n` >>
  drule_all dftGasToListReachBoundaryTheory.active_inst_lookup_distinct >> strip_tac >>
  `k <= k+n /\ n <= k+n` by decide_tac >>
  `step_inst (k+n) X i u = OK post /\
   gas_events_step (k+n) X fn.fn_name i u = gas_events_step k X fn.fn_name i u` by
    (mp_tac (Q.SPECL [`k`,`X`,`fn.fn_name`,`i`,`u`,`k+n`]
       (CONJUNCT1 gasEventsFuelTheory.gas_events_fuel_extension)) >> simp[]) >>
  drule_all gasEventsFuelTheory.gas_events_current_nonterminator >>
  simp[GSYM gasEventsTheory.gas_events_length] >> strip_tac >>
  drule cursor_events_mono >> disch_then (qspecl_then
    [`post with vs_inst_idx := SUC u.vs_inst_idx`,`fn`,`X`] mp_tac) >> simp[gasEventsTheory.gas_events_length] >> decide_tac
QED

Triviality cursor_step_block:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i u /\
  is_terminator i.inst_opcode /\ step_inst k X i u = OK post /\
  ~post.vs_halted /\ enters_block fn post w ==>
  !n. ?m. gas_count_step k X i u + LENGTH (^cursor_events n X fn w) <=
    LENGTH (^cursor_events m X fn u)
Proof
  strip_tac >> gen_tac >> qexists_tac `k+SUC n` >>
  drule_all dftGasToListReachBoundaryTheory.active_inst_lookup_distinct >> strip_tac >>
  `k <= k+SUC n /\ SUC n <= k+SUC n` by decide_tac >>
  `step_inst (k+SUC n) X i u = OK post /\
   gas_events_step (k+SUC n) X fn.fn_name i u = gas_events_step k X fn.fn_name i u` by
    (mp_tac (Q.SPECL [`k`,`X`,`fn.fn_name`,`i`,`u`,`k+SUC n`]
       (CONJUNCT1 gasEventsFuelTheory.gas_events_fuel_extension)) >> simp[]) >>
  `gas_events_block (k+SUC n) X fn.fn_name bb u = gas_events_step k X fn.fn_name i u` by
    simp[Once gas_events_block_def] >>
  `exec_block (k+SUC n) X bb u = OK post` by
    simp[Once venomExecSemanticsTheory.exec_block_def] >>
  drule cursor_events_enter >> disch_then (qspecl_then [`n`,`X`] assume_tac) >>
  mp_tac (Q.SPECL [`SUC n`,`X`,`fn`,`post`,`k+SUC n`]
    (CONJUNCT2 (CONJUNCT2 gasEventsFuelTheory.gas_events_fuel_extension))) >>
  simp[] >> strip_tac >>
  simp[GSYM gasEventsTheory.gas_events_length] >> gvs[] >> simp[gasEventsTheory.gas_events_length] >> decide_tac
QED

Triviality cursor_step_call:
  ALL_DISTINCT (fn_labels caller) /\ active_inst caller call_i u /\
  call_i.inst_opcode = INVOKE /\ decode_invoke call_i = SOME (nm,ops) /\
  lookup_function nm X.ctx_functions = SOME callee /\
  eval_operands ops u = SOME args /\ setup_callee callee args u = SOME cs /\
  enters_block callee cs w ==>
  !n. LENGTH (^cursor_events n X callee w) <= LENGTH (^cursor_events (SUC n) X caller u)
Proof
  strip_tac >> gen_tac >>
  drule_all dftGasToListReachBoundaryTheory.active_inst_lookup_distinct >> strip_tac >>
  drule cursor_events_enter >> disch_then (qspecl_then [`n`,`X`] assume_tac) >>
  simp[] >> simp[Once gas_events_block_def,gas_events_step_def] >> CASE_TAC >> simp[] >>
  CASE_TAC >> simp[] >> CASE_TAC >> simp[]
QED

Triviality frag_step_gas_replay:
  step_inst k X i u = OK post /\
  gas_prefix (gas_count_step k X i u) ys =
    gas_prefix (gas_count_step k X i u) u.vs_gas_readings ==>
  post.vs_gas_readings = DROP (gas_count_step k X i u) u.vs_gas_readings /\
  step_inst k X i (u with vs_gas_readings := ys) =
    OK (post with vs_gas_readings := DROP (gas_count_step k X i u) ys)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`k`,`X`,`i`,`u`,`k`,`ys`]
    removeUnusedGasProofsTheory.remove_unused_step_successful_prefix_threshold) >>
  simp[] >> Cases_on `step_inst k X i (u with vs_gas_readings := ys)` >>
  simp[stateEquivTheory.lift_result_def] >> strip_tac >>
  mp_tac (Q.SPECL [`k`,`X`,`i`,`u`] (CONJUNCT1 gasCountTheory.gas_count_suffix)) >>
  simp[gasCountTheory.gas_count_suffix_def]
QED

Triviality frag_replay_count:
  !X f s0 fn i u. frag_reachable X f s0 fn i u ==>
  !entry. enters_block f entry s0 /\ ALL_DISTINCT (fn_labels f) /\
    EVERY (\h. ALL_DISTINCT (fn_labels h)) X.ctx_functions ==>
  ALL_DISTINCT (fn_labels fn) /\
  ?m. u.vs_gas_readings = DROP m entry.vs_gas_readings /\
     (!n. ?fuel. m + LENGTH (^cursor_events n X fn u) <=
       LENGTH (gas_events_blocks fuel X f entry)) /\
     (!ys. gas_prefix m ys = gas_prefix m entry.vs_gas_readings ==>
       frag_reachable X f (s0 with vs_gas_readings := ys) fn i
         (u with vs_gas_readings := DROP m ys))
Proof
  ho_match_mp_tac frag_reachable_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- (simp[] >> qexists_tac `0` >>
      drule concretizeLayoutCutSafeTheory.enters_block_readings >> strip_tac >> simp[] >>
      conj_tac >- (gen_tac >> qexists_tac `SUC n` >> drule cursor_events_enter >> simp[]) >>
      simp[dftGasToListReplayTheory.active_inst_gas_update,frag_reachable_start])
  >- (first_x_assum drule_all >> strip_tac >> simp[] >>
      rename1 `step_inst k X i u = OK post` >>
      qabbrev_tac `c = gas_count_step k X i u` >>
      qexists_tac `m+c` >>
      `post.vs_gas_readings = DROP c u.vs_gas_readings` by
        (mp_tac (Q.SPECL [`k`,`X`,`i`,`u`] (CONJUNCT1 gasCountTheory.gas_count_suffix)) >>
         simp[gasCountTheory.gas_count_suffix_def,Abbr`c`]) >>
      conj_tac >- simp[rich_listTheory.DROP_DROP_T,arithmeticTheory.ADD_COMM] >>
      conj_tac
      >- (gen_tac >> drule_all cursor_step_next >> disch_then (qspec_then `n` strip_assume_tac) >>
          qpat_x_assum `!n. ?fuel. _` (qspec_then `m'` strip_assume_tac) >>
          qexists_tac `fuel` >> fs[Abbr`c`] >> decide_tac) >>
      rpt strip_tac >> drule removeUnusedGasProofsTheory.remove_unused_gas_prefix_split >>
      strip_tac >>
      `step_inst k X i (u with vs_gas_readings := DROP m ys) =
        OK (post with vs_gas_readings := DROP (m+c) ys)` by
        (mp_tac (Q.INST [`ys` |-> `DROP m ys`] frag_step_gas_replay) >>
         simp[Abbr`c`,rich_listTheory.DROP_DROP_T,arithmeticTheory.ADD_COMM]) >>
      first_x_assum drule >> strip_tac >>
      rename1 `active_inst fn next (post with vs_inst_idx := SUC u.vs_inst_idx)` >>
      mp_tac (Q.SPECL [`X`,`f`,`s0 with vs_gas_readings := ys`,`fn`,`i`,`next`,
        `u with vs_gas_readings := DROP m ys`,`post with vs_gas_readings := DROP (m+c) ys`,`k`]
        frag_reachable_next) >> fs[active_inst_def] >> metis_tac[])
  >- (first_x_assum drule_all >> strip_tac >> simp[] >>
      rename1 `step_inst k X i u = OK post` >>
      rename1 `enters_block fn post w` >>
      qabbrev_tac `c = gas_count_step k X i u` >> qexists_tac `m+c` >>
      `post.vs_gas_readings = DROP c u.vs_gas_readings` by
        (mp_tac (Q.SPECL [`k`,`X`,`i`,`u`] (CONJUNCT1 gasCountTheory.gas_count_suffix)) >>
         simp[gasCountTheory.gas_count_suffix_def,Abbr`c`]) >>
      qpat_assum `enters_block fn post w` (assume_tac o MATCH_MP concretizeLayoutCutSafeTheory.enters_block_readings) >>
      conj_tac >- simp[rich_listTheory.DROP_DROP_T,arithmeticTheory.ADD_COMM] >>
      conj_tac
      >- (gen_tac >> drule_all cursor_step_block >> disch_then (qspec_then `n` strip_assume_tac) >>
          qpat_x_assum `!n. ?fuel. _` (qspec_then `m'` strip_assume_tac) >>
          qexists_tac `fuel` >> fs[Abbr`c`] >> decide_tac) >>
      rpt strip_tac >> drule removeUnusedGasProofsTheory.remove_unused_gas_prefix_split >>
      strip_tac >>
      `step_inst k X i (u with vs_gas_readings := DROP m ys) =
        OK (post with vs_gas_readings := DROP (m+c) ys)` by
        (mp_tac (Q.INST [`ys` |-> `DROP m ys`] frag_step_gas_replay) >>
         simp[Abbr`c`,rich_listTheory.DROP_DROP_T,arithmeticTheory.ADD_COMM]) >>
      first_x_assum drule >> strip_tac >> irule frag_reachable_block >>
      simp[dftGasToListReplayTheory.active_inst_gas_update] >>
      qexistsl_tac [`k`,`i`,`u with vs_gas_readings := DROP m ys`,
                   `post with vs_gas_readings := DROP (m+c) ys`] >>
      simp[dftGasToListReplayTheory.active_inst_gas_update] >>
      metis_tac[dftGasToListReplayTheory.enters_block_gas_update]) >>
  first_x_assum drule_all >> strip_tac >>
  rename1 `lookup_function nm X.ctx_functions = SOME h` >>
  `ALL_DISTINCT (fn_labels h)` by
    (fs[EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
  simp[] >> qexists_tac `m` >>
  drule gasOracleReplayTheory.gas_setup_callee_readings >> strip_tac >>
  qpat_assum `enters_block h cs _` (assume_tac o MATCH_MP concretizeLayoutCutSafeTheory.enters_block_readings) >>
  conj_tac >- simp[] >>
  conj_tac
  >- (gen_tac >> drule_all cursor_step_call >> disch_then (qspec_then `n` assume_tac) >>
      qpat_x_assum `!n. ?fuel. _` (qspec_then `SUC n` strip_assume_tac) >>
      qexists_tac `fuel` >> fs[] >> decide_tac) >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  irule frag_reachable_callee >>
  simp[dftGasToListReplayTheory.active_inst_gas_update] >>
  qexistsl_tac [`args`,`fn`,`cs with vs_gas_readings := DROP m ys`,`i`,`nm`,`ops`,
               `u with vs_gas_readings := DROP m ys`] >>
  simp[gasOracleReplayTheory.gas_setup_callee,dftGasToListReplayTheory.active_inst_gas_update] >>
  metis_tac[dftGasToListReplayTheory.enters_block_gas_update]
QED

Theorem frag_reachable_replay:
  ^(conjs [``ALL_DISTINCT (fn_labels f)``, distinct_labels ``X:venom_context``,
      closed ``ok : venom_state -> bool``,
      padded_where ``ok : venom_state -> bool`` nothing ``X:venom_context``
        ``f:ir_function`` s rs]) /\
  enters_block f (s with vs_gas_readings := rs) s1 /\
  frag_reachable X f s1 fn inst u /\ ok u ==>
  ?s2 v.
    enters_block f s s2 /\ frag_reachable X f s2 fn inst v /\
    u = v with vs_gas_readings := u.vs_gas_readings /\
    ^(ap (replay nothing ``X:venom_context`` ``f:ir_function`` s rs)
        [``v:venom_state``, ``u:venom_state``])
Proof
  strip_tac >> drule_all frag_replay_count >> strip_tac >>
  qpat_x_assum `!n. ?fuel. _` (qspec_then `0` strip_assume_tac) >>
  `m <= LENGTH (gas_events_blocks fuel X f (s with vs_gas_readings := rs))` by
    decide_tac >>
  `m <= LENGTH (gas_events_blocks fuel X f s) /\
   gas_prefix m s.vs_gas_readings = gas_prefix m rs` by
    (irule replay_prefix_from_pad >> simp[] >> qexistsl_tac [`ok`,`u`] >> fs[] >> rpt conj_tac >> metis_tac[]) >>
  qpat_x_assum `!ys. gas_prefix m ys = _ ==> _`
    (qspec_then `s.vs_gas_readings` mp_tac) >> simp[] >> strip_tac >>
  qexistsl_tac [`s1 with vs_gas_readings := s.vs_gas_readings`,
    `u with vs_gas_readings := DROP m s.vs_gas_readings`] >> simp[] >>
  conj_tac >- (drule dftGasToListReplayTheory.enters_block_gas_update >>
    disch_then (qspec_then `s.vs_gas_readings` mp_tac) >> simp[]) >>
  conj_tac >- (qpat_assum `u.vs_gas_readings = DROP m _`
    (fn th => PURE_REWRITE_TAC[GSYM (SIMP_RULE (srw_ss()) [] th)]) >> simp[]) >>
  qexistsl_tac [`fuel`,`m`] >> simp[LENGTH_TAKE_EQ]

QED

(* Readings that agree at every event of f's run keep the row, so the pairing of
   a pass that deletes no GAS instruction is stated at one state. *)
Theorem lowered_row_same_readings:
  ALL_DISTINCT (fn_labels f) /\ (^(distinct_labels ``X:venom_context``)) /\
  (!fuel. gas_event_pad (\e. F) (gas_events_blocks fuel X f s)
            s.vs_gas_readings rs) /\
  ^(lowered ``X:venom_context`` ``f:ir_function`` s) ==>
  ^(lowered ``X:venom_context`` ``f:ir_function``
      ``s with vs_gas_readings := rs``)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`ok` |-> `\w:venom_state. T`, `u` |-> `v`]
    frag_reachable_replay) >> simp[] >>
  impl_tac >-
    (rpt strip_tac >> irule midRu45PaddingTheory.gas_event_pad_prefix >>
     qexists_tac `gas_events_blocks fuel X f s` >> simp[] >>
     simp[rich_listTheory.IS_PREFIX_APPEND] >>
     qexists_tac `DROP m (gas_events_blocks fuel X f s)` >> simp[]) >>
  disch_then (qx_choosel_then [`s2`,`w`] strip_assume_tac) >>
  `lowered_mem_fact eom X fn inst w` by metis_tac[] >>
  qpat_x_assum `v = w with vs_gas_readings := _`
    (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  asm_rewrite_tac[dftContractGasTheory.lowered_mem_fact_gas_readings]
QED

(* Reader: le_sites_replay, whose dyn_sep and le_static_access_ok ask
   mem_check_exempt on both reading variants.  The other half of
   mem_check_exempt is decode_read_at_gas_readings (decodeAbortProps), whose
   form this copies. *)
Theorem in_revert_forward_gas_readings:
  in_revert_forward fn (s with vs_gas_readings := gs) <=> in_revert_forward fn s
Proof
  simp[in_revert_forward_def]
QED

Triviality mem_check_exempt_gas_readings:
  mem_check_exempt f i (v with vs_gas_readings := rs) <=> mem_check_exempt f i v
Proof
  simp[mem_check_exempt_def,in_revert_forward_gas_readings,
       decodeAbortPropsTheory.decode_read_at_gas_readings]
QED

(* The readings may differ past the cut. The common visit prefix either
   covers both lists, or consumes more than the agreed event count. *)
val erase_visit = ``\((e,f,i,u):list_visit). (e,f,i,u with vs_gas_readings := [])``;
val gas_visit = ``\((e,f,i,u):list_visit). i.inst_opcode = GAS``;
fun visit_cut n xs ys = ``
  ?pre a b. ^xs = pre ++ a /\ ^ys = pre ++ b /\
    ((a = [] /\ b = []) \/ ^n < LENGTH (FILTER ^gas_visit pre))``;
fun erased tr = ``MAP ^erase_visit ^tr``;

Triviality erased_gas_count:
  !tr. LENGTH (FILTER ^gas_visit ^(erased ``tr:list_visit list``)) =
       LENGTH (trace_gas tr)
Proof
  Induct >> simp[] >> gen_tac >> PairCases_on `h` >> simp[visit_gas_def] >>
  rename1 `i.inst_opcode = GAS` >> Cases_on `i.inst_opcode = GAS` >> simp[]
QED

Triviality visit_cut_equal:
  ^(visit_cut ``n:num`` ``xs:list_visit list`` ``xs:list_visit list``)
Proof
  qexistsl_tac [`xs`,`[]`,`[]`] >> simp[]
QED

Triviality visit_cut_append:
  ^(visit_cut ``n:num`` ``xs:list_visit list`` ``ys:list_visit list``) /\
  (xs = ys /\ LENGTH (FILTER ^gas_visit xs) <= n ==>
   ^(visit_cut ``n - LENGTH (FILTER ^gas_visit xs)`` ``us:list_visit list`` ``vs:list_visit list``)) ==>
  ^(visit_cut ``n:num`` ``(xs:list_visit list) ++ us`` ``(ys:list_visit list) ++ vs``)
Proof
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`pre`,`a`,`b`] (map_every assume_tac o CONJUNCTS)) assume_tac) >>
  Cases_on `n < LENGTH (FILTER ^gas_visit (pre:list_visit list))`
  >- (qexistsl_tac [`pre`,`a ++ us`,`b ++ vs`] >> simp[]) >>
  `a = [] /\ b = []` by metis_tac[] >>
  qpat_x_assum `_ ==> ?pre a b. _` mp_tac >>
  impl_tac >- (gvs[] >> decide_tac) >>
  disch_then (qx_choosel_then [`pre2`,`a2`,`b2`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`pre ++ pre2`,`a2`,`b2`] >> gvs[listTheory.FILTER_APPEND_DISTRIB] >> decide_tac
QED

Triviality trace_block_gas_replay:
  exec_block k X bb u = OK post /\
  gas_prefix (gas_count_block k X bb u) ys =
    gas_prefix (gas_count_block k X bb u) u.vs_gas_readings ==>
  post.vs_gas_readings = DROP (gas_count_block k X bb u) u.vs_gas_readings /\
  exec_block k X bb (u with vs_gas_readings := ys) =
    OK (post with vs_gas_readings := DROP (gas_count_block k X bb u) ys)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`k`,`X`,`bb`,`u`,`k`,`ys`]
    removeUnusedGasProofsTheory.remove_unused_block_successful_prefix_threshold) >>
  simp[] >> Cases_on `exec_block k X bb (u with vs_gas_readings := ys)` >>
  simp[stateEquivTheory.lift_result_def] >> strip_tac >>
  mp_tac (Q.SPECL [`k`,`X`,`bb`,`u`] (CONJUNCT1 (CONJUNCT2 gasCountTheory.gas_count_suffix))) >>
  simp[gasCountTheory.gas_count_suffix_def]
QED

fun trace_cut_pair tr = visit_cut ``n:num`` (erased tr)
  (erased (subst [``s:venom_state`` |-> ``s with vs_gas_readings := ys``] tr));

Triviality trace_cut_cons:
  ^(visit_cut ``n:num`` ``xs:list_visit list`` ``ys:list_visit list``) /\
  ~^gas_visit h ==> ^(visit_cut ``n:num`` ``(h:list_visit)::xs`` ``(h:list_visit)::ys``)
Proof
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`pre`,`a`,`b`] (map_every assume_tac o CONJUNCTS)) assume_tac) >>
  qexistsl_tac [`h::pre`,`a`,`b`] >> simp[]
QED

Triviality trace_cut_replay:
  (!p d fuel X f i s. !n ys.
    gas_prefix n ys = gas_prefix n s.vs_gas_readings ==>
    ^(trace_cut_pair ``((p,d,i.inst_id),f,i,s)::dftGasFromListTraceDefs$trace_step p d fuel X f i s``)) /\
  (!p d fuel X f bb s. !n ys.
    gas_prefix n ys = gas_prefix n s.vs_gas_readings ==>
    ^(trace_cut_pair ``dftGasFromListTraceDefs$trace_block p d fuel X f bb s``)) /\
  (!p d fuel X f s. !n ys.
    gas_prefix n ys = gas_prefix n s.vs_gas_readings ==>
    ^(trace_cut_pair ``dftGasFromListTraceDefs$trace_blocks p d fuel X f s``))
Proof
  ho_match_mp_tac dftGasFromListTraceDefsTheory.trace_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "blocks"
QED

Resume trace_cut_replay[step]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  PURE_ONCE_REWRITE_TAC[CONJUNCT1 dftGasFromListTraceDefsTheory.trace_defs] >>
  Cases_on `i.inst_opcode = INVOKE` >> simp[]
  >- (Cases_on `decode_invoke i` >> simp[]
      >- irule visit_cut_equal >> PairCases_on `x` >> simp[] >>
      Cases_on `lookup_function x0 X.ctx_functions` >> simp[]
      >- irule visit_cut_equal >>
      Cases_on `eval_operands x1 s` >> simp[] >- irule visit_cut_equal >>
      rename1 `lookup_function x0 X.ctx_functions = SOME h` >>
      rename1 `eval_operands x1 s = SOME args` >>
      Cases_on `setup_callee h args s` >> simp[gasOracleReplayTheory.gas_setup_callee]
      >- irule visit_cut_equal >>
      irule trace_cut_cons >> simp[] >>
      drule gasOracleReplayTheory.gas_setup_callee_readings >> strip_tac >> metis_tac[]) >>
  irule visit_cut_equal
QED

Resume trace_cut_replay[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (PURE_ONCE_REWRITE_TAC[CONJUNCT1 (CONJUNCT2 dftGasFromListTraceDefsTheory.trace_defs)] >>
      simp[] >> irule visit_cut_equal) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  `dftGasFromListTraceDefs$trace_block p d fuel X f bb s =
    (((p,d,i.inst_id),f,i,s)::dftGasFromListTraceDefs$trace_step p d fuel X f i s) ++
    (case step_inst fuel X i s of OK post =>
       if is_terminator i.inst_opcode then [] else
       dftGasFromListTraceDefs$trace_block p d fuel X f bb (post with vs_inst_idx := SUC s.vs_inst_idx)
      | _ => [])` by simp[Once dftGasFromListTraceDefsTheory.trace_defs] >>
  `dftGasFromListTraceDefs$trace_block p d fuel X f bb (s with vs_gas_readings := ys) =
    (((p,d,i.inst_id),f,i,s with vs_gas_readings := ys)::
      dftGasFromListTraceDefs$trace_step p d fuel X f i (s with vs_gas_readings := ys)) ++
    (case step_inst fuel X i (s with vs_gas_readings := ys) of OK post =>
       if is_terminator i.inst_opcode then [] else
       dftGasFromListTraceDefs$trace_block p d fuel X f bb (post with vs_inst_idx := SUC s.vs_inst_idx)
      | _ => [])` by simp[Once dftGasFromListTraceDefsTheory.trace_defs] >>
  PURE_ASM_REWRITE_TAC[MAP_APPEND] >>
  qabbrev_tac `a = ^(erased ``((p,d,i.inst_id),f,i,s)::dftGasFromListTraceDefs$trace_step p d fuel X f i s``)` >>
  qabbrev_tac `b = ^(erased ``((p,d,i.inst_id),f,i,s with vs_gas_readings := ys)::dftGasFromListTraceDefs$trace_step p d fuel X f i (s with vs_gas_readings := ys)``)` >>
  irule visit_cut_append >> conj_tac
  >- (UNABBREV_ALL_TAC >> metis_tac[]) >>
  strip_tac >>
  `gas_count_step fuel X i s = LENGTH (FILTER ^gas_visit a) /\
   gas_count_step fuel X i (s with vs_gas_readings := ys) = LENGTH (FILTER ^gas_visit b)` by
    (simp[Abbr`a`,Abbr`b`,erased_gas_count,dftGasFromListReadingsTheory.trace_gas_lengths]) >>
  qabbrev_tac `c = gas_count_step fuel X i s` >>
  `gas_prefix c ys = gas_prefix c s.vs_gas_readings` by
    metis_tac[removeUnusedGasProofsTheory.remove_unused_gas_prefix_agree_mono] >>
  `c <= n` by metis_tac[] >>
  `c + (n-c) = n` by decide_tac >>
  `gas_prefix (n-c) (DROP c ys) = gas_prefix (n-c) (DROP c s.vs_gas_readings)` by
    (mp_tac (Q.SPECL [`c`,`n-c`,`ys`,`s.vs_gas_readings`]
      removeUnusedGasProofsTheory.remove_unused_gas_prefix_split) >>
     PURE_ASM_REWRITE_TAC[] >> simp[]) >>
  `!post. step_inst fuel X i s = OK post ==>
    step_inst fuel X i (s with vs_gas_readings := ys) = OK (post with vs_gas_readings := DROP c ys) /\
    post.vs_gas_readings = DROP c s.vs_gas_readings` by
    (rpt strip_tac >> fs[Abbr`c`] >> metis_tac[frag_step_gas_replay]) >>
  `!post. step_inst fuel X i (s with vs_gas_readings := ys) = OK post ==>
    step_inst fuel X i s = OK (post with vs_gas_readings := DROP c s.vs_gas_readings)` by
    (rpt strip_tac >> mp_tac (Q.INST [`u` |-> `s with vs_gas_readings := ys`,
      `ys` |-> `s.vs_gas_readings`, `k` |-> `fuel`,`i` |-> `i`,`X` |-> `X`,
      `post` |-> `post`] frag_step_gas_replay) >> simp[Abbr`c`] >> metis_tac[]) >>
  Cases_on `is_terminator i.inst_opcode`
  >- (Cases_on `step_inst fuel X i s` >>
      Cases_on `step_inst fuel X i (s with vs_gas_readings := ys)` >> simp[] >> irule visit_cut_equal) >>
  Cases_on `step_inst fuel X i s` >> simp[]
  >- (rename1 `step_inst fuel X i s = OK post` >> fs[] >>
      qpat_assum `!nn rr. gas_prefix nn rr = gas_prefix nn (DROP _ s.vs_gas_readings) ==> _`
        (qspecl_then [`n-c`,`DROP c ys`] mp_tac) >>
      impl_tac >- (fs[] >> metis_tac[]) >>
      disch_then (qx_choosel_then [`pre`,`a'`,`b'`] (map_every assume_tac o CONJUNCTS)) >>
      qexistsl_tac [`pre`,`a'`,`b'`] >>
      `LENGTH (FILTER ^gas_visit (b:list_visit list)) = c` by metis_tac[] >>
      qpat_assum `LENGTH (FILTER ^gas_visit (b:list_visit list)) = c`
        (fn th => PURE_REWRITE_TAC[th]) >>
      rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
      Cases_on `a' = [] /\ b' = []` >- (disj1_tac >> first_assum ACCEPT_TAC) >>
      disj2_tac >>
      `n-c < LENGTH (FILTER ^gas_visit (pre:list_visit list))` by metis_tac[] >>
      decide_tac) >>
  Cases_on `step_inst fuel X i (s with vs_gas_readings := ys)` >> fs[] >>
  irule visit_cut_equal
QED

Resume trace_cut_replay[blocks]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `fuel` >- (simp[Once dftGasFromListTraceDefsTheory.trace_defs] >> irule visit_cut_equal) >>
  rename1 `SUC k` >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks` >>
  ONCE_REWRITE_TAC[CONJUNCT2 (CONJUNCT2 dftGasFromListTraceDefsTheory.trace_defs)] >> simp[] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  mp_tac (Q.SPECL [`bb.bb_instructions`,`s`] gasOracleReplayTheory.gas_eval_phis) >>
  simp[gasOracleReplayTheory.gas_replay_at_def] >> disch_then (qspec_then `ys` mp_tac) >>
  Cases_on `eval_phis s bb.bb_instructions` >>
  Cases_on `eval_phis (s with vs_gas_readings := ys) bb.bb_instructions` >>
  simp[stateEquivTheory.lift_result_def] >>
  strip_tac >>
  rename1 `eval_phis s bb.bb_instructions = OK sp` >>
  `sp.vs_gas_readings = s.vs_gas_readings` by metis_tac[gasCountTheory.gas_count_phis_ok] >>
  qabbrev_tac `u = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  `u.vs_gas_readings = s.vs_gas_readings /\
   (sp with <|vs_gas_readings := ys; vs_inst_idx := phi_prefix_length bb.bb_instructions|>) =
       u with vs_gas_readings := ys /\
   (sp with <|vs_inst_idx := phi_prefix_length bb.bb_instructions; vs_gas_readings := ys|>) =
       u with vs_gas_readings := ys` by simp[Abbr`u`,venom_state_component_equality] >>
  `u with vs_gas_readings := s.vs_gas_readings = u` by
    simp[venom_state_component_equality] >>
  simp[] >> irule visit_cut_append >> conj_tac
  >- (qpat_assum `!fuel' bb' sp. _` (qspecl_then [`k`,`bb`,`sp`] mp_tac) >>
      impl_tac >- simp[] >> disch_then (qspecl_then [`n`,`ys`] mp_tac) >>
      simp[Abbr`u`]) >>
  qabbrev_tac `a = ^(erased ``dftGasFromListTraceDefs$trace_block p (SUC d) k X f bb u``)` >>
  qabbrev_tac `b = ^(erased ``dftGasFromListTraceDefs$trace_block p (SUC d) k X f bb (u with vs_gas_readings := ys)``)` >>
  strip_tac >>
  `gas_count_block k X bb u = LENGTH (FILTER ^gas_visit a) /\
   gas_count_block k X bb (u with vs_gas_readings := ys) = LENGTH (FILTER ^gas_visit b)` by
    simp[Abbr`a`,Abbr`b`,erased_gas_count,dftGasFromListReadingsTheory.trace_gas_lengths] >>
  qabbrev_tac `c = gas_count_block k X bb u` >>
  `gas_prefix c ys = gas_prefix c u.vs_gas_readings` by
    metis_tac[removeUnusedGasProofsTheory.remove_unused_gas_prefix_agree_mono] >>
  `c <= n` by metis_tac[] >>
  `c + (n-c) = n` by decide_tac >>
  `gas_prefix (n-c) (DROP c ys) = gas_prefix (n-c) (DROP c u.vs_gas_readings)` by
    (mp_tac (Q.SPECL [`c`,`n-c`,`ys`,`u.vs_gas_readings`]
      removeUnusedGasProofsTheory.remove_unused_gas_prefix_split) >> simp[]) >>
  `!post. exec_block k X bb u = OK post ==>
    exec_block k X bb (u with vs_gas_readings := ys) = OK (post with vs_gas_readings := DROP c ys) /\
    post.vs_gas_readings = DROP c u.vs_gas_readings` by
    (rpt strip_tac >> fs[Abbr`c`] >> metis_tac[trace_block_gas_replay]) >>
  `!post. exec_block k X bb (u with vs_gas_readings := ys) = OK post ==>
    exec_block k X bb u = OK (post with vs_gas_readings := DROP c u.vs_gas_readings)` by
    (rpt strip_tac >> mp_tac (Q.INST [`u` |-> `u with vs_gas_readings := ys`,
      `ys` |-> `u.vs_gas_readings`, `k` |-> `k`,`bb` |-> `bb`,`X` |-> `X`,
      `post` |-> `post`] trace_block_gas_replay) >> simp[Abbr`c`] >> metis_tac[]) >>
  Cases_on `run_block_non_phis k X bb u` >> simp[]
  >- (rename1 `run_block_non_phis k X bb u = OK post` >> fs[] >>
      Cases_on `post.vs_halted` >- (simp[] >> irule visit_cut_equal) >>
      simp[] >>
      qpat_assum `~post.vs_halted ==> !nn rr. _` (mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`n-c`,`DROP c ys`] mp_tac) >>
      impl_tac >- metis_tac[] >>
      disch_then (qx_choosel_then [`pre`,`a'`,`b'`] (map_every assume_tac o CONJUNCTS)) >>
      qexistsl_tac [`pre`,`a'`,`b'`] >>
      `LENGTH (FILTER ^gas_visit (b:list_visit list)) = c` by metis_tac[] >>
      qpat_assum `LENGTH (FILTER ^gas_visit (b:list_visit list)) = c`
        (fn th => PURE_REWRITE_TAC[th]) >>
      rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
      Cases_on `a' = [] /\ b' = []` >- (disj1_tac >> first_assum ACCEPT_TAC) >>
      disj2_tac >>
      `n-c < LENGTH (FILTER ^gas_visit (pre:list_visit list))` by metis_tac[] >>
      decide_tac) >>
  Cases_on `run_block_non_phis k X bb (u with vs_gas_readings := ys)` >> fs[] >>
  irule visit_cut_equal
QED

Finalise trace_cut_replay

Triviality trace_function_cut_replay:
  fn_entry_state f s /\ gas_prefix n ys = gas_prefix n s.vs_gas_readings ==>
  ^(trace_cut_pair ``dftGasFromListTraceDefs$trace_function fuel X f s``)
Proof
  strip_tac >> fs[fn_entry_state_def,dftGasFromListTraceDefsTheory.trace_function_def] >>
  `s with <|vs_current_bb := s.vs_current_bb; vs_inst_idx := 0|> = s` by
    simp[venom_state_component_equality] >>
  `(s with <|vs_current_bb := s.vs_current_bb; vs_inst_idx := 0; vs_gas_readings := ys|>) =
     s with vs_gas_readings := ys` by simp[venom_state_component_equality] >>
  `(s with <|vs_current_bb := s.vs_current_bb; vs_gas_readings := ys|>) =
     s with vs_gas_readings := ys` by simp[venom_state_component_equality] >>
  simp[] >> MATCH_MP_TAC (Q.SPECL [`[]`,`0`,`fuel`,`X`,`f`,`s`,`n`,`ys`]
    (CONJUNCT2 (CONJUNCT2 trace_cut_replay))) >> first_assum ACCEPT_TAC
QED

Triviality trace_function_visit_count:
  fn_entry_state f s /\ j < LENGTH (dftGasFromListTraceDefs$trace_function fuel X f s) ==>
  (SND (SND (SND (EL j (dftGasFromListTraceDefs$trace_function fuel X f s))))).vs_gas_readings =
      DROP (LENGTH (trace_gas (TAKE j (dftGasFromListTraceDefs$trace_function fuel X f s)))) s.vs_gas_readings /\
  LENGTH (trace_gas (TAKE j (dftGasFromListTraceDefs$trace_function fuel X f s))) <=
    LENGTH (gas_events_blocks fuel X f s)
Proof
  strip_tac >> fs[fn_entry_state_def,dftGasFromListTraceDefsTheory.trace_function_def] >>
  `s with <|vs_current_bb := s.vs_current_bb; vs_inst_idx := 0|> = s` by
    simp[venom_state_component_equality] >>
  qpat_x_assum `j < LENGTH _` mp_tac >> simp[] >> strip_tac >> conj_tac
  >- (irule (CONJUNCT2 (CONJUNCT2 dftPacketObservedGasHeadTheory.trace_visit_readings)) >>
      first_assum ACCEPT_TAC) >>
  `TAKE j (dftGasFromListTraceDefs$trace_blocks [] 0 fuel X f s) ++
   DROP j (dftGasFromListTraceDefs$trace_blocks [] 0 fuel X f s) =
   dftGasFromListTraceDefs$trace_blocks [] 0 fuel X f s` by simp[] >>
  pop_assum (mp_tac o AP_TERM ``\vs:list_visit list. LENGTH (trace_gas vs)``) >>
  simp[dftGasFromListReadingsTheory.trace_gas_lengths,gasEventsTheory.gas_events_length]
QED

Triviality cut_covers_visit:
  ^(visit_cut ``n:num`` ``xs:list_visit list`` ``ys:list_visit list``) /\
  j < LENGTH xs /\ LENGTH (FILTER ^gas_visit (TAKE j xs)) <= n ==>
  j < LENGTH ys /\ TAKE (SUC j) xs = TAKE (SUC j) ys
Proof
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`pre`,`a`,`b`] (map_every assume_tac o CONJUNCTS)) strip_assume_tac) >>
  Cases_on `j < LENGTH (pre:list_visit list)`
  >- (simp[listTheory.TAKE_APPEND1] >> decide_tac) >>
  `LENGTH pre <= j` by decide_tac >>
  Cases_on `a = [] /\ b = []` >- gvs[] >>
  `n < LENGTH (FILTER ^gas_visit (pre:list_visit list))` by metis_tac[] >>
  qpat_x_assum `LENGTH (FILTER _ (TAKE j xs)) <= n` mp_tac >>
  simp[rich_listTheory.TAKE_APPEND2,FILTER_APPEND_DISTRIB] >> decide_tac
QED

(* A selected visit, including its entire preceding visit sequence, can be
   replayed under the same fuel. All readings before it are counted. *)
Triviality le_selected_trace_prefix:
  ^(conjs [``fn_entry_state f ^s``,closed tgt_ok,
    padded_where tgt_ok nothing ``X:venom_context`` ``f:ir_function`` s rs]) /\
  xs = dftGasFromListTraceDefs$trace_function fuel X f (s with vs_gas_readings := rs) /\
  ys = dftGasFromListTraceDefs$trace_function fuel X f s /\
  j < LENGTH xs /\ tgt_ok (SND (SND (SND (EL j xs)))) ==>
  j < LENGTH ys /\ TAKE (SUC j) ^(erased ``xs:list_visit list``) =
                  TAKE (SUC j) ^(erased ``ys:list_visit list``)
Proof
  strip_tac >>
  `fn_entry_state f (s with vs_gas_readings := rs)` by fs[fn_entry_state_def] >>
  mp_tac (Q.INST [`s` |-> `s with vs_gas_readings := rs`, `fuel` |-> `fuel`,
      `X` |-> `X`,`f` |-> `f`,`j` |-> `j`] trace_function_visit_count) >>
  impl_tac >- metis_tac[] >> simp[] >> strip_tac >>
  qabbrev_tac `m = LENGTH (trace_gas (TAKE j xs))` >>
  `m <= LENGTH (gas_events_blocks fuel X f s) /\
   gas_prefix m s.vs_gas_readings = gas_prefix m rs` by
    (irule replay_prefix_from_pad >> simp[] >> conj_tac
     >- metis_tac[] >>
     qexistsl_tac [`tgt_ok`,`SND (SND (SND (EL j xs)))`] >>
     fs[Abbr`m`] >> metis_tac[]) >>
  mp_tac (Q.INST [`s` |-> `s with vs_gas_readings := rs`,`ys` |-> `s.vs_gas_readings`,
     `n` |-> `m`,`fuel` |-> `fuel`,`f` |-> `f`,`X` |-> `X`]
      trace_function_cut_replay) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (assume_tac o SIMP_RULE (srw_ss()) [venom_state_component_equality]) >>
  mp_tac (Q.INST [`xs` |-> `^(erased ``xs:list_visit list``)`,
    `ys` |-> `^(erased ``ys:list_visit list``)`,`n` |-> `m`,`j` |-> `j`] cut_covers_visit) >>
  PURE_REWRITE_TAC[LENGTH_MAP, GSYM listTheory.MAP_TAKE, erased_gas_count] >>
  impl_tac >- (conj_tac >- metis_tac[] >> simp[]) >>
  simp[listTheory.MAP_TAKE]
QED

Theorem selected_visit_linked:
  ^(conjs [``fn_entry_state f ^s``,closed tgt_ok,
    padded_where tgt_ok nothing ``X:venom_context`` ``f:ir_function`` s rs,
    linked (replay nothing ``X:venom_context`` ``f:ir_function`` s rs) src_ok tgt_ok]) /\
  xs = dftGasFromListTraceDefs$trace_function fuel X f (s with vs_gas_readings := rs) /\
  ys = dftGasFromListTraceDefs$trace_function fuel X f s /\
  j < LENGTH xs /\ tgt_ok (SND (SND (SND (EL j xs)))) ==>
  j < LENGTH ys /\ src_ok (SND (SND (SND (EL j ys)))) /\
  TAKE (SUC j) ^(erased ``xs:list_visit list``) =
    TAKE (SUC j) ^(erased ``ys:list_visit list``)
Proof
  strip_tac >>
  drule_all le_selected_trace_prefix >> strip_tac >> simp[] >>
  `TAKE j ^(erased ``xs:list_visit list``) = TAKE j ^(erased ``ys:list_visit list``)` by
    (qpat_assum `TAKE (SUC j) _ = _` (mp_tac o AP_TERM ``TAKE j : list_visit list -> list_visit list``) >>
     simp[listTheory.TAKE_TAKE_MIN,arithmeticTheory.MIN_DEF]) >>
  `LENGTH (trace_gas (TAKE j xs)) = LENGTH (trace_gas (TAKE j ys))` by
    (qpat_assum `TAKE j _ = _`
      (mp_tac o BETA_RULE o AP_TERM ``\vs:list_visit list. LENGTH (FILTER ^gas_visit vs)``) >>
     PURE_REWRITE_TAC[GSYM listTheory.MAP_TAKE,erased_gas_count] >> simp[]) >>
  `fn_entry_state f (s with vs_gas_readings := rs)` by fs[fn_entry_state_def] >>
  `(SND (SND (SND (EL j ys)))).vs_gas_readings =
     DROP (LENGTH (trace_gas (TAKE j ys))) s.vs_gas_readings /\
   LENGTH (trace_gas (TAKE j ys)) <= LENGTH (gas_events_blocks fuel X f s)` by
    metis_tac[trace_function_visit_count] >>
  `(SND (SND (SND (EL j xs)))).vs_gas_readings =
     DROP (LENGTH (trace_gas (TAKE j ys))) rs` by
    (mp_tac (Q.INST [`s` |-> `s with vs_gas_readings := rs`,`f` |-> `f`,
      `fuel` |-> `fuel`,`X` |-> `X`,`j` |-> `j`] trace_function_visit_count) >>
     fs[] >> metis_tac[]) >>
  qpat_assum `!v u. (?(fuel:num) m. _) /\ tgt_ok u ==> src_ok v` irule >>
  qexists_tac `SND (SND (SND (EL j xs)))` >> simp[] >>
  qexistsl_tac [`fuel`,`LENGTH (trace_gas (TAKE j ys))`] >> fs[LENGTH_TAKE] >> metis_tac[]
QED

Triviality filter_initial:
  !xs (P:'a -> bool).
    (!j k. j <= k /\ k < LENGTH xs /\ P (EL k xs) ==> P (EL j xs)) ==>
    FILTER P xs = TAKE (LENGTH (FILTER P xs)) xs
Proof
  Induct >> simp[] >> rpt strip_tac >>
  `FILTER P xs = TAKE (LENGTH (FILTER P xs)) xs` by
    (first_x_assum irule >> rpt strip_tac >>
     first_x_assum (qspecl_then [`SUC j`,`SUC k`] mp_tac) >> simp[]) >>
  Cases_on `P h` >> simp[] >>
  `FILTER P xs = []` by
    (simp[FILTER_EQ_NIL,EVERY_EL] >> rpt strip_tac >>
     first_x_assum (qspecl_then [`0`,`SUC n`] mp_tac) >> simp[]) >>
  simp[]
QED

val visit_state = ``\v:list_visit. SND (SND (SND v))``;
fun visit_ok ok = ``\v:list_visit. ^ok (^visit_state v)``;
val own_visit = ``\((p,d,id),f,i,u):list_visit. p = []``;

Triviality erase_frame_filter:
  ^(erased ``FILTER ^own_visit vs``) =
  FILTER ^own_visit ^(erased ``vs:list_visit list``)
Proof
  Induct_on `vs` >> simp[] >> gen_tac >> PairCases_on `h` >> simp[] >>
  Cases_on `h0 = []` >> simp[]
QED

Triviality selected_visit_filter_prefix:
  ^(conjs [``fn_entry_state f ^s``,closed tgt_ok,
    padded_where tgt_ok nothing ``X:venom_context`` ``f:ir_function`` s rs,
    linked (replay nothing ``X:venom_context`` ``f:ir_function`` s rs) src_ok tgt_ok]) ==>
  ?tail. ^(erased ``FILTER ^(visit_ok src_ok) ^(visits ``fuel:num`` ``X:venom_context`` ``f:ir_function`` s)``) =
    ^(erased ``FILTER ^(visit_ok tgt_ok) ^(visits ``fuel:num`` ``X:venom_context`` ``f:ir_function``
      ``s with vs_gas_readings := rs``)``) ++ tail
Proof
  strip_tac >>
  qabbrev_tac `xs = dftGasFromListTraceDefs$trace_function fuel X f (s with vs_gas_readings := rs)` >>
  qabbrev_tac `ys = dftGasFromListTraceDefs$trace_function fuel X f s` >>
  qabbrev_tac `n = LENGTH (FILTER ^(visit_ok tgt_ok) xs)` >>
  `n <= LENGTH xs` by simp[Abbr`n`,rich_listTheory.LENGTH_FILTER_LEQ] >>
  `fn_entry_state f (s with vs_gas_readings := rs)` by fs[fn_entry_state_def] >>
  `FILTER ^(visit_ok tgt_ok) xs = TAKE n xs` by
    (simp[Abbr`n`] >> irule filter_initial >> simp[combinTheory.o_DEF] >>
     rpt strip_tac >>
     `j < LENGTH xs` by decide_tac >>
     `(SND (SND (SND (EL j xs)))).vs_gas_readings = DROP (LENGTH (trace_gas (TAKE j xs))) rs /\
      (SND (SND (SND (EL k xs)))).vs_gas_readings = DROP (LENGTH (trace_gas (TAKE k xs))) rs` by
       (fs[Abbr`xs`] >> mp_tac (Q.INST [`s` |-> `s with vs_gas_readings := rs`,
          `j` |-> `j`,`fuel` |-> `fuel`,`X` |-> `X`,`f` |-> `f`] trace_function_visit_count) >>
        mp_tac (Q.INST [`s` |-> `s with vs_gas_readings := rs`,
          `j` |-> `k`,`fuel` |-> `fuel`,`X` |-> `X`,`f` |-> `f`] trace_function_visit_count) >> simp[]) >>
     `LENGTH (trace_gas (TAKE j xs)) <= LENGTH (trace_gas (TAKE k xs))` by
       (`TAKE j (TAKE k xs) = TAKE j xs` by (Cases_on `j = k` >> fs[listTheory.TAKE_TAKE_MIN,arithmeticTheory.MIN_DEF]) >>
        `TAKE j xs ++ DROP j (TAKE k xs) = TAKE k xs` by metis_tac[listTheory.TAKE_DROP] >>
        pop_assum (mp_tac o BETA_RULE o AP_TERM ``\vs:list_visit list. LENGTH (trace_gas vs)``) >> simp[]) >>
     first_x_assum irule >> qexists_tac `SND (SND (SND (EL k xs)))` >> simp[LENGTH_DROP] >> decide_tac) >>
  `EVERY ^(visit_ok tgt_ok) (TAKE n xs)` by
    (qpat_assum `FILTER _ xs = TAKE n xs` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
     simp[EVERY_FILTER]) >>
  `!j. j < n ==> j < LENGTH ys /\ ^(visit_ok src_ok) (EL j ys) /\
      TAKE (SUC j) ^(erased ``xs:list_visit list``) = TAKE (SUC j) ^(erased ``ys:list_visit list``)` by
    (gen_tac >> disch_tac >> `j < LENGTH xs` by decide_tac >>
     `^(visit_ok tgt_ok) (EL j xs)` by
       (qpat_assum `EVERY _ (TAKE n xs)` (mp_tac o REWRITE_RULE[EVERY_EL]) >>
        disch_then (qspec_then `j` mp_tac) >> simp[LENGTH_TAKE,rich_listTheory.EL_TAKE]) >>
     simp[combinTheory.o_DEF] >> irule selected_visit_linked >>
     asm_rewrite_tac[] >> qexistsl_tac [`X`,`f`,`fuel`,`rs`,`s`,`tgt_ok`] >>
     fs[Abbr`xs`,Abbr`ys`,combinTheory.o_DEF] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `n <= LENGTH ys /\ ^(erased ``TAKE n (xs:list_visit list)``) = ^(erased ``TAKE n (ys:list_visit list)``)` by
    (Cases_on `n = 0` >> simp[] >>
     first_x_assum (qspec_then `n-1` mp_tac) >> simp[listTheory.MAP_TAKE] >>
     `SUC (n-1) = n` by decide_tac >> simp[] >> decide_tac) >>
  `FILTER ^(visit_ok src_ok) ys = TAKE n ys ++ FILTER ^(visit_ok src_ok) (DROP n ys)` by
    (`TAKE n ys ++ DROP n ys = ys` by simp[] >>
     pop_assum (mp_tac o AP_TERM ``FILTER ^(visit_ok src_ok)``) >>
     simp[FILTER_APPEND_DISTRIB] >>
     `FILTER ^(visit_ok src_ok) (TAKE n ys) = TAKE n ys` by
       (simp[FILTER_EQ_ID,EVERY_EL,rich_listTheory.EL_TAKE] >> metis_tac[]) >> fs[]) >>
  qexists_tac `^(erased ``FILTER ^own_visit (FILTER ^(visit_ok src_ok) (DROP n ys))``)` >>
  simp[o2DynRootsDefsTheory.frame_visits_def] >>
  `!P Q (l:list_visit list). FILTER P (FILTER Q l) = FILTER Q (FILTER P l)` by
    simp[rich_listTheory.FILTER_FILTER,CONJ_COMM] >>
  pop_assum (fn th => ONCE_REWRITE_TAC[th]) >>
  simp[combinTheory.o_DEF,Abbr`xs`,Abbr`ys`] >>
  fs[combinTheory.o_DEF,FILTER_APPEND_DISTRIB,MAP_APPEND,erase_frame_filter] >>
  PURE_REWRITE_TAC[GSYM erase_frame_filter] >>
  simp[rich_listTheory.FILTER_FILTER,CONJ_COMM]
QED

Triviality site_readings:
  !R (v:list_visit) g r h.
    visit_roots R (^erase_visit v) = visit_roots R v /\
    visit_step R (^erase_visit v) = visit_step R v /\
    (gen_access R (^erase_visit v) g r <=> gen_access R v g r) /\
    (visit_exempt (^erase_visit v) <=> visit_exempt v) /\
    (!aid. (case ^erase_visit v of (e,h,i,u) => FLOOKUP u.vs_allocas aid) =
           (case v of (e,h,i,u) => FLOOKUP u.vs_allocas aid)) /\
    ((\(e,f,i,u). le_static_access_ok h i u) (^erase_visit v) <=>
     (\(e,f,i,u). le_static_access_ok h i u) v)
Proof
  rpt gen_tac >> PairCases_on `v` >> PairCases_on `r` >>
  `!op. eval_operand op (v5 with vs_gas_readings := []) = eval_operand op v5` by
    (Cases >> simp[eval_operand_def,lookup_var_def]) >>
  simp[visit_roots_def,visit_step_def,block_entry_visit_def,entry_roots_def,
       gen_step_def,dyn_alloc_site_def,gen_access_def,visit_exempt_def,
       le_static_access_ok_def,mem_check_exempt_gas_readings,
       source_memory_read_ranges_def,codegenRelTheory.source_memory_write_ranges_def,
       memory_range_of_operands_def,dret_memory_read_ranges_def,
       codegenRelTheory.fixed_source_write_range_def,
       codegenRelTheory.sized_source_write_range_def]
QED

Triviality erased_roots_fold:
  !vs R. FOLDL visit_step R ^(erased ``vs:list_visit list``) = FOLDL visit_step R vs
Proof
  Induct >> simp[site_readings]
QED

Triviality erased_roots_at:
  k < LENGTH vs ==> roots_at ^(erased ``vs:list_visit list``) k = roots_at vs k
Proof
  simp[roots_at_def,GSYM MAP_TAKE,erased_roots_fold,EL_MAP,site_readings]
QED

Triviality erased_sites_prefix:
  ^(erased ``xs:list_visit list``) = ^(erased ``ys:list_visit list``) ++ tail /\
  dyn_sep xs /\
  (!k. k < LENGTH xs ==> le_static_sites_ok f xs k) /\
  EVERY (\(e,h,i,u). le_static_access_ok f i u) xs ==>
  dyn_sep ys /\
  (!k. k < LENGTH ys ==> le_static_sites_ok f ys k) /\
  EVERY (\(e,h,i,u). le_static_access_ok f i u) ys
Proof
  strip_tac >>
  `LENGTH ys <= LENGTH xs` by
    (qpat_assum `MAP _ xs = _` (mp_tac o AP_TERM ``LENGTH:list_visit list -> num``) >>
     simp[]) >>
  `!k. k < LENGTH ys ==> ^erase_visit (EL k xs) = ^erase_visit (EL k ys) /\
       roots_at xs k = roots_at ys k` by
    (rpt strip_tac >> `k < LENGTH xs` by decide_tac
     >- (qpat_assum `MAP _ xs = _` (mp_tac o AP_TERM ``EL k:list_visit list -> list_visit``) >>
         simp[EL_APPEND_EQN,EL_MAP]) >>
     mp_tac (Q.INST [`vs` |-> `xs`] erased_roots_at) >>
     mp_tac (Q.INST [`vs` |-> `ys`] erased_roots_at) >>
     simp[roots_at_def,EL_APPEND_EQN,listTheory.TAKE_APPEND1]) >>
  `!k g. gen_demanded ys k g ==> gen_demanded xs k g` by
    (rw[gen_demanded_def] >> `j < LENGTH xs` by decide_tac >>
     qexistsl_tac [`j`,`r`] >> asm_rewrite_tac[] >> metis_tac[site_readings]) >>
  conj_tac >-
    (fs[dyn_sep_def] >> rpt strip_tac >> `k < LENGTH xs` by decide_tac >>
     metis_tac[site_readings]) >>
  conj_tac >-
    (rw[le_static_sites_ok_def] >> `k < LENGTH xs` by decide_tac >>
     fs[le_static_sites_ok_def] >>
     metis_tac[site_readings]) >>
  fs[EVERY_EL] >> rpt strip_tac >> `n < LENGTH xs` by decide_tac >>
  metis_tac[site_readings]
QED

(* The same for the site facts at LoadElimination's and CSE's inputs: from the
   entry on s's readings to the entry on rs.  The visits start at f's entry,
   the padding at s. *)
Theorem le_sites_replay:
  ^(conjs [``fn_entry_state f ^s``, closed tgt_ok,
      padded_where tgt_ok nothing ``X:venom_context`` ``f:ir_function`` s rs,
      linked (replay nothing ``X:venom_context`` ``f:ir_function`` s rs)
        src_ok tgt_ok,
      le_sites_where src_ok ``X:venom_context`` ``f:ir_function`` s]) ==>
  ^(le_sites_where tgt_ok ``X:venom_context`` ``f:ir_function``
      ``s with vs_gas_readings := rs``)
Proof
  strip_tac >> rpt gen_tac >> disch_tac >>
  `!ok (xs:list_visit list). FILTER (\(e,h,i,u). ok u) xs =
       FILTER (\v. ok (SND (SND (SND v)))) xs` by
    (gen_tac >> Induct >> simp[] >> gen_tac >> PairCases_on `h` >> simp[]) >>
  pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  mp_tac (Q.INST [`fuel` |-> `fuel`] selected_visit_filter_prefix) >>
  impl_tac >- (fs[] >> rpt conj_tac >> rpt strip_tac >> metis_tac[]) >>
  disch_then (qx_choose_then `tail` assume_tac) >>
  qpat_assum `!fuel vs. _` (qspecl_then [`fuel`,
    `FILTER ^(visit_ok src_ok) ^(visits ``fuel:num`` ``X:venom_context`` ``f:ir_function`` s)`] mp_tac) >>
  simp[] >> strip_tac >>
  irule erased_sites_prefix >>
  qexistsl_tac [`tail`,`FILTER ^(visit_ok src_ok) ^(visits ``fuel:num`` ``X:venom_context`` ``f:ir_function`` s)`] >>
  fs[]
QED

(* A visit of the frame is a state the row covers: the other direction of
   frame_reach_trace_function_visit. *)
Theorem visit_frag_reachable:
  wf_function f /\ fn_entry_state f s /\
  MEM (e,f,i,u) ^(visits ``fuel:num`` ``X:venom_context`` ``f:ir_function`` s) ==>
  ?s1. enters_block f s s1 /\ frag_reachable X f s1 f i u
Proof
  rpt strip_tac >>
  qabbrev_tac `vs = o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_function fuel X f s)` >>
  `vs = o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_function fuel X f s)` by
    simp[Abbr`vs`] >>
  drule_all loadElimFrameVisitsTheory.le_frame_visits_execution >> strip_tac >>
  `!j. j < LENGTH vs ==> ?d k w. EL j vs = (d,f,k,w) /\ active_inst f k w` by
    (rpt strip_tac >>
     qpat_assum `!j. j < LENGTH vs ==> ?e i u bb. _` (qspec_then `j` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qx_choosel_then [`d`,`k`,`w`,`bb`] strip_assume_tac) >>
     qexistsl_tac [`d`,`k`,`w`] >> asm_rewrite_tac[] >>
     simp[active_inst_def] >> qexists_tac `bb` >>
     asm_rewrite_tac[] >> metis_tac[selected_block_mem,venomExecProofsTheory.lookup_block_label]) >>
  `!j. j < LENGTH vs ==>
    ?d k w s1. EL j vs = (d,f,k,w) /\ enters_block f s s1 /\
      frag_reachable X f s1 f k w` by
    (Induct >> strip_tac
     >- (`vs <> []` by (strip_tac >> fs[]) >>
         `?d k w. EL 0 vs = (d,f,k,w) /\ enters_block f s w` by metis_tac[] >>
         `active_inst f k w` by metis_tac[pairTheory.PAIR_EQ] >>
         qexistsl_tac [`d`,`k`,`w`,`w`] >> asm_rewrite_tac[] >>
         irule frag_reachable_start >> first_assum ACCEPT_TAC) >>
     `j < LENGTH vs` by decide_tac >>
     `?d k w s1. EL j vs = (d,f,k,w) /\ enters_block f s s1 /\
       frag_reachable X f s1 f k w` by metis_tac[] >>
     qpat_assum `!j. j < LENGTH vs ==> ?e i u bb. _` (qspec_then `j` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qx_choosel_then [`d0`,`k0`,`w0`,`bb`] strip_assume_tac) >>
     `k0 = k /\ w0 = w` by metis_tac[pairTheory.PAIR_EQ] >>
     qpat_x_assum `SUC j < LENGTH vs ==> _` mp_tac >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qx_choosel_then [`d1`,`k1`,`w1`,`n`,`post`] strip_assume_tac) >>
     `active_inst f k w /\ active_inst f k1 w1` by metis_tac[pairTheory.PAIR_EQ] >>
     qexistsl_tac [`d1`,`k1`,`w1`,`s1`] >> asm_rewrite_tac[] >>
     metis_tac[frag_reachable_next,frag_reachable_block]) >>
  qpat_x_assum `MEM _ vs` (strip_assume_tac o PURE_REWRITE_RULE [MEM_EL]) >>
  first_x_assum drule >> metis_tac[pairTheory.PAIR_EQ]
QED

(* What the row reads of a non-exempt target visit (i,u) that touches memory or
   calls: a non-exempt source visit (k,v) with the same ranges and initial fmp,
   E between the two states, and at a call the same callee and arguments, with
   the entry states related by callee.  Nothing says k = i. *)
val touches = ``
  inst_mem_ranges i u <> [] /\ ~mem_check_exempt f' i u \/
  i.inst_opcode = INVOKE``;

fun same_call callee = ``
  i.inst_opcode = INVOKE ==>
  !nm ops args h ct.
    decode_invoke i = SOME (nm,ops) /\ eval_operands ops u = SOME args /\
    lookup_function nm X.ctx_functions = SOME h /\
    setup_callee h args u = SOME ct ==>
    k.inst_opcode = INVOKE /\
    ?ops' cs. decode_invoke k = SOME (nm,ops') /\
              eval_operands ops' v = SOME args /\
              setup_callee h args v = SOME cs /\ ^callee``;

val source_visit = ``
  MEM (d,f,k,v)
    ^(visits ``fuel:num`` ``X:venom_context`` ``f:ir_function`` s)``;

(* A visit of f' from s', in ok, that the row reads. *)
fun target_visit ok s' = conjs [within ok ``u:venom_state``
  ``MEM (e,f',i,u) ^(visits ``fuel':num`` ``X':venom_context``
                       ``f':ir_function`` s')``];

val same_access = ``
  inst_mem_ranges i u = inst_mem_ranges k v /\
  u.vs_initial_fmp = v.vs_initial_fmp``;

(* An INVOKE has no ranges, and nothing is asked of its exemption. *)
val exemption = ``
  inst_mem_ranges i u <> [] /\ ~mem_check_exempt f' i u ==>
  ~mem_check_exempt f k v``;

fun access_pairing ok E callee s' = ``
  !fuel' e i u.
    ^(target_visit ok s') /\ (^touches) ==>
    ?fuel d k v.
      ^(conjs [source_visit, same_access]) /\ (^exemption) /\
      ^(ap E [``v:venom_state``, ``u:venom_state``]) /\
      ^(same_call callee)``;

(* The exemption clause of access_pairing, as a premise: if a visit outside the
   exemptions has a matching source visit, it has one outside them.  given is
   what the pass's simulation says of the clause at the match. *)
fun exempt_kept given ok E s' =
  let val matching = [source_visit, same_access,
                      ap E [``v:venom_state``, ``u:venom_state``]] in ``
  !fuel' e i u.
    ^(target_visit ok s') /\ inst_mem_ranges i u <> [] /\
    ~mem_check_exempt f' i u /\
    (?fuel d k v. ^(conjs (matching @ given))) ==>
    ?fuel d k v. ^(conjs matching) /\ ~mem_check_exempt f k v``
  end;

val nothing_given = [] : term list;

(* The two forms of callee.  At RemoveUnused the entries are equal up to
   readings only, so each state the callee reaches from ct in ok is one it
   reaches from cs, with E again.  Everywhere else the entries are equal, and
   the first form follows when E relates every state to itself. *)
fun callee_paired ok E = ``
  !s2 fn inst w.
    ^(within ok ``w:venom_state``
        ``enters_block h ct s2 /\ frag_reachable X h s2 fn inst w``) ==>
    ?s1 z.
      enters_block h cs s1 /\ frag_reachable X h s1 fn inst z /\
      w = z with vs_gas_readings := w.vs_gas_readings /\
      ^(ap E [``z:venom_state``, ``w:venom_state``])``;

val callee_equal = ``cs:venom_state = ct``;

val same_readings = ``
  \(v:venom_state) (u:venom_state). v.vs_gas_readings = u.vs_gas_readings``;

(* What the row asks of one pass: at each visit it reads, the source's facts
   give the target's, and a call is paired with a call. *)
fun fact_carried src_ok tgt_ok E s' = ``
  !fuel' e i u.
    ^(target_visit tgt_ok s') /\ (^touches) ==>
    ((!fuel d k v. ^(within src_ok ``v:venom_state`` source_visit) ==>
         lowered_mem_fact eom X f k v) ==>
     lowered_mem_fact eom X' f' i u) /\
    (i.inst_opcode = INVOKE ==>
     ?fuel d k v.
       ^source_visit /\ ^(ap E [``v:venom_state``, ``u:venom_state``]) /\
       ^(same_call (callee_paired tgt_ok E)))``;

val E = ``E : venom_state -> venom_state -> bool``;
val s' = ``s':venom_state``;

(* The generic lemma: no pass in it.  s and s' are the two entry states.  A
   state in tgt_ok behind a call has the call itself in tgt_ok by closed. *)
Triviality frag_active_point:
  !X f s0 fn i v. frag_reachable X f s0 fn i v ==> active_inst fn i v
Proof
  ho_match_mp_tac frag_reachable_ind >> simp[]
QED

Triviality frag_ok_readings_le:
  step_inst fuel X i u = OK w ==>
  LENGTH w.vs_gas_readings <= LENGTH u.vs_gas_readings
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`fuel`,`X`,`i`,`u`] (CONJUNCT1 gasCountTheory.gas_count_suffix)) >>
  simp[gasCountTheory.gas_count_suffix_def]
QED

Triviality frag_readings_le:
  !X f s0 fn i v. frag_reachable X f s0 fn i v ==>
  LENGTH v.vs_gas_readings <= LENGTH s0.vs_gas_readings
Proof
  ho_match_mp_tac frag_reachable_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> simp[]
  >- (drule frag_ok_readings_le >> decide_tac)
  >- (drule frag_ok_readings_le >> drule concretizeLayoutCutSafeTheory.enters_block_readings >>
      simp[] >> decide_tac) >>
  drule gasOracleReplayTheory.gas_setup_callee_readings >> drule concretizeLayoutCutSafeTheory.enters_block_readings >>
  simp[] >> decide_tac
QED

Triviality frag_exempt_lowered:
  mem_check_exempt f i u ==> lowered_mem_fact eom X f i u
Proof
  rw[mem_check_exempt_def,lowered_mem_fact_def,lowered_mem_ok_def] >> asm_rewrite_tac[]
QED

Theorem paired_lowered_row:
  ctx_agree R X X' /\ fn_calls_within R f' /\
  wf_function f /\ fn_entry_state f s /\
  wf_function f' /\ fn_entry_state f' s' /\
  ^(conjs [closed tgt_ok, linked E src_ok tgt_ok,
      fact_carried src_ok tgt_ok E s',
      lowered_where src_ok ``X:venom_context`` ``f:ir_function`` s]) ==>
  ^(lowered_where tgt_ok ``X':venom_context`` ``f':ir_function`` s')
Proof
  rpt strip_tac >>
  `!fuel d k v. MEM (d,f,k,v) (o2DynRootsDefs$frame_visits []
       (dftGasFromListTraceDefs$trace_function fuel X f s)) /\ src_ok v ==>
      lowered_mem_fact eom X f k v` by
    (rpt strip_tac >> drule_all visit_frag_reachable >> metis_tac[]) >>
  drule_all frag_reachable_own_or_call >> strip_tac
  >- (gvs[] >>
      Cases_on `mem_check_exempt f' inst v`
      >- metis_tac[frag_exempt_lowered] >>
      Cases_on `inst_mem_ranges inst v = []`
      >- simp[lowered_mem_fact_def,lowered_mem_ok_def] >>
      `?fuel' e. MEM (e,f',inst,v) (o2DynRootsDefs$frame_visits []
            (dftGasFromListTraceDefs$trace_function fuel' X' f' s'))` by
        (drule_all o2HistoryTraceBridgeTheory.frame_reach_trace_function_visit >> metis_tac[MEM_EL]) >>
      qpat_x_assum `!fuel' e i u. (_ /\ _) /\ _ ==> _ /\ _`
        (qspecl_then [`fuel'`,`e`,`inst`,`v`] mp_tac) >> simp[] >> metis_tac[]) >>
  `LENGTH v.vs_gas_readings <= LENGTH u.vs_gas_readings` by
    (drule frag_readings_le >> drule concretizeLayoutCutSafeTheory.enters_block_readings >>
     drule gasOracleReplayTheory.gas_setup_callee_readings >> simp[]) >>
  `tgt_ok u` by metis_tac[] >>
  `?fuel' e. MEM (e,f',i,u) (o2DynRootsDefs$frame_visits []
           (dftGasFromListTraceDefs$trace_function fuel' X' f' s'))` by
    (drule_all o2HistoryTraceBridgeTheory.frame_reach_trace_function_visit >> metis_tac[MEM_EL]) >>
  `active_inst f' i u` by metis_tac[frame_reach_active] >>
  `inst_calls_within R i` by metis_tac[fn_calls_within_active] >>
  `lookup_function nm X.ctx_functions = SOME h /\ fn_calls_within R h` by
    (drule ctx_agree_invoke >> disch_then drule_all >>
     simp[fn_calls_within_def] >> metis_tac[]) >>
  `frag_reachable X h s2 fn inst v` by
    metis_tac[frag_reachable_ctx_agree] >>
  qpat_x_assum `!fuel' e i u. (_ /\ _) /\ _ ==> _ /\ _`
    (qspecl_then [`fuel'`,`e`,`i`,`u`] mp_tac) >> simp[] >>
  disch_then (CONJUNCTS_THEN2 (K ALL_TAC)
    (qx_choosel_then [`fuel`,`d`,`k`,`sv`] strip_assume_tac)) >>
  qpat_x_assum `!s2 fn inst w. _ ==> ?s1 z. _`
    (qspecl_then [`s2`,`fn`,`inst`,`v`] mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`se`,`z`] strip_assume_tac) >>
  `src_ok z` by metis_tac[] >>
  `?sr. enters_block f s sr /\ frag_reachable X f sr f k sv` by
    metis_tac[visit_frag_reachable] >>
  `active_inst f k sv` by metis_tac[frag_active_point] >>
  `frag_reachable X f sr fn inst z` by
    (irule frag_reachable_trans >> qexistsl_tac [`h`,`se`] >> simp[] >>
     rpt strip_tac >> irule frag_reachable_callee >> metis_tac[]) >>
  `lowered_mem_fact eom X fn inst z` by metis_tac[] >>
  `lowered_mem_fact eom X' fn inst z` by
    fs[lowered_mem_fact_def,lowered_mem_ok_def] >>
  qpat_x_assum `v = z with vs_gas_readings := _`
    (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  asm_rewrite_tac[dftContractGasTheory.lowered_mem_fact_gas_readings]
QED

(* Its supplier, for every pass but LoadElimination and MemMerge. *)
Theorem access_pairing_carries:
  ^(conjs [linked E src_ok tgt_ok,
      access_pairing tgt_ok E (callee_paired tgt_ok E) s']) ==>
  ^(fact_carried src_ok tgt_ok E s')
Proof
  strip_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `!fuel' e i u. _ ==> ?fuel d k v. _`
    (qspecl_then [`fuel'`,`e`,`i`,`u`] mp_tac) >> simp[] >> strip_tac >>
  `src_ok v` by metis_tac[] >> conj_tac
  >- (strip_tac >> Cases_on `mem_check_exempt f' i u`
      >- metis_tac[frag_exempt_lowered] >>
      Cases_on `inst_mem_ranges i u = []`
      >- simp[lowered_mem_fact_def,lowered_mem_ok_def] >>
      `~mem_check_exempt f k v` by metis_tac[] >>
      `lowered_mem_fact eom X f k v` by metis_tac[] >>
      fs[lowered_mem_fact_def,lowered_mem_ok_def,mem_check_exempt_def] >> metis_tac[]) >>
  strip_tac >> qexistsl_tac [`fuel`,`d`,`k`,`v`] >> simp[]
QED

(* The output's entry state at MemMerge and CSE.  At the other positions the
   pass has its own text for the entry label. *)
Theorem mm_cse_entry_label:
  MEM p [43n; 53] /\
  fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ o2_fn_row_djmp_inv (p - 1) f ==>
  fn_entry_label f' = fn_entry_label f
Proof
  cheat
QED

(* From a per-visit statement of o2DynSepTransport to an access_pairing, for
   every pass.  The simulation gives the exemption clause at a matched visit
   with an access through a variable, and nothing else of the pairing: the
   ranges, a literal offset, the initial fmp, E and the call are the pass's
   own.  n is m j there; at a target-only visit that reads, which
   dyn_visit_sim_roots allows, it is another visit. *)
Theorem visit_sim_access_pairing:
  (!fuel'. ?fuel V St m vs ws.
     vs = ^(visits ``fuel:num`` ``X:venom_context`` ``f:ir_function`` s) /\
     ws = ^(visits ``fuel':num`` ``X':venom_context`` ``f':ir_function`` s') /\
     (dyn_visit_sim V St m vs ws \/
      dyn_visit_sim_roots V empty_roots empty_roots St m vs ws) /\
     !j e i u.
       ^(conjs [within tgt_ok ``u:venom_state``
            ``j < LENGTH ws /\ EL j (ws : list_visit list) = (e,f',i,u)``]) /\ (^touches) ==>
       ?n d k v.
         ^(conjs [``n < LENGTH vs /\ EL n (vs : list_visit list) = (d,f,k,v)``, same_access]) /\
         (n = m j /\ ~St j /\
          (?ops a r.
             (mem_write_ops i = SOME ops /\
                MEM r (source_memory_write_ranges i u) \/
              mem_read_ops i = SOME ops /\
                MEM r (source_memory_read_ranges i u)) /\
             ops.iao_ofst = Var a) \/
          (^exemption)) /\
         ^(ap E [``v:venom_state``, ``u:venom_state``]) /\
         ^(same_call ``callee (h:ir_function) (cs:venom_state) (ct:venom_state) : bool``)) ==>
  ^(access_pairing tgt_ok E
      ``callee (h:ir_function) (cs:venom_state) (ct:venom_state) : bool`` s')
Proof
  strip_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `!fuel'. ?fuel V St m vs ws. _`
    (qspec_then `fuel'` (qx_choosel_then [`fuel`,`V`,`St`,`m`,`vs`,`ws`]
      (map_every assume_tac o CONJUNCTS))) >>
  `?j. j < LENGTH ws /\ EL j ws = (e,f',i,u)` by metis_tac[MEM_EL] >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `!j e i u. _ ==> ?n d k v. _`
    (qspecl_then [`j`,`e`,`i`,`u`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  disch_then (qx_choosel_then [`n`,`d`,`k`,`v`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`fuel`,`d`,`k`,`v`] >>
  `MEM (d,f,k,v) (frame_visits [] (trace_function fuel X f s))` by metis_tac[MEM_EL] >>
  simp[] >> rpt strip_tac >>
  qpat_x_assum `(_ /\ _ /\ _) \/ _` strip_assume_tac >>
  fs[contextCodegenRelTheory.mem_check_exempt_def] >>
  `visit_pair_ok V (e,f',i,u) (d,f,k,v) \/
   ?R' R. visit_pair_roots_ok V R' R (e,f',i,u) (d,f,k,v)` by
    (fs[dyn_visit_sim_def,dyn_visit_sim_roots_def] >> metis_tac[]) >>
  fs[visit_pair_ok_def,visit_pair_roots_ok_def] >> metis_tac[]
QED

(* Which visits of a map lie inside a cut.  ws and vs are the target's and the
   source's visits, m the map, P the target visits it relates and pair how.
   The first premise is the pass's own: a source visit has at least as many
   readings left as its target visit.  RemoveUnused's pairs do not meet it. *)
Theorem visit_pair_gas_cut:
  (!e f i u d g k v.
     pair (e,f,i,u) (d,g,k,v) ==>
     LENGTH u.vs_gas_readings <= LENGTH v.vs_gas_readings) /\
  (!j. P j ==> pair (EL j ws) (EL (m j) vs)) ==>
  !j n st e f i u d g k v.
    P j /\ EL j ws = (e,f,i,u) /\ EL (m j) vs = (d,g,k,v) /\
    gas_cut n st u ==>
    gas_cut n st v
Proof
  rpt strip_tac >>
  `pair (e,f,i,u) (d,g,k,v)` by metis_tac[] >>
  qpat_x_assum `!e f i u d g k v. _` drule >> fs[gas_cut_def]
QED

(* The premises of a pass's *_dyn_sep_guard, less the guard, the padding and the
   late pointer row: the pairing speaks of no root. *)
fun guard_premises th =
  filter (fn c => not (is_exists c orelse is_forall c orelse
                       can (match_term ``dyn_sep_guard X f s``) c))
    (strip_conj (#1 (dest_imp (concl (SPEC_ALL th)))));

(* ===== Positions 45, 50 and 55, RemoveUnused ===== *)

val removed_by = ``
  \e:string # num.
     FST e = f.fn_name /\ ~?i. MEM i (fn_insts f') /\ i.inst_id = SND e``;

val ru_replay = replay removed_by ``X:venom_context`` ``f:ir_function`` s rs;

val ru_premises = conjs (guard_premises ru_dyn_sep_guard @
      [``MEM f X.ctx_functions``, distinct_labels ``X:venom_context``, closed ``ok : venom_state -> bool``,
       padded_where ``ok : venom_state -> bool`` removed_by ``X:venom_context``
         ``f:ir_function`` s rs]);

val ru_target_visit = ``
  MEM (e,f',i,u) (o2DynRootsDefs$frame_visits []
    (dftGasFromListTraceDefs$trace_function fuel' X' f' (s with vs_gas_readings := rs))) /\
  (ok : venom_state -> bool) u``;

(* The two visits are at the same instruction.  The source state has read
   pre, the target state the events of pre that are kept. *)
val paired_visit = ``
  MEM (d,f,i,v) (o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_function fuel X f s)) /\
  keep2_state_agrees f f' v u /\
  (?k. LENGTH pre <= LENGTH (gas_events_blocks k X f s) /\
       TAKE (LENGTH pre) (gas_events_blocks k X f s) = pre) /\
  v.vs_gas_readings = DROP (LENGTH pre) s.vs_gas_readings /\
  u.vs_gas_readings = DROP (LENGTH (FILTER (\e. ~^removed_by e) pre)) rs``;

val ru_kept = ``\i. MEM i (fn_insts fn')``;
val ru_del_eq = ``del = (\e. FST e = fn.fn_name /\ ~?j. MEM j (fn_insts fn') /\ j.inst_id = SND e)``;
val ru_pre = ``wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  fn_entry_state fn root /\ MEM fn C.ctx_functions /\
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  ctx_agree R C D /\ fn_calls_within R fn /\ ~R fn.fn_name /\ ^ru_del_eq``;

Triviality ru_visit_next_reachable:
  wf_function fn /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  frame_reach C fn root i s /\ ~is_terminator i.inst_opcode /\
  step_inst fuel C i s = OK u ==>
  ?j. get_instruction bb (SUC s.vs_inst_idx) = SOME j /\
      frame_reach C fn root j (u with vs_inst_idx := SUC s.vs_inst_idx) /\
      lookup_block u.vs_current_bb fn.fn_blocks = SOME bb
Proof
  strip_tac >>
  `u.vs_current_bb = s.vs_current_bb` by metis_tac[venomInstPropsTheory.step_preserves_control_flow] >>
  `bb_well_formed bb` by metis_tac[venomExecProofsTheory.lookup_block_MEM,venomExecProofsTheory.wf_function_bb_well_formed] >>
  `SUC s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (fs[get_instruction_def] >> metis_tac[venomExecPropsTheory.non_terminator_not_last]) >>
  qexists_tac `EL (SUC s.vs_inst_idx) bb.bb_instructions` >>
  simp[get_instruction_def] >>
  irule (cj 2 frame_reach_rules) >>
  conj_tac >- (irule contextCodegenRelPropsTheory.lookup_instruction_active >> qexists_tac `bb` >> simp[get_instruction_def]) >>
  qexistsl_tac [`fuel`,`i`] >> simp[]
QED

Triviality ru_visit_drop_head:
  get_instruction bb k = SOME i ==>
  DROP k bb.bb_instructions = i::DROP (SUC k) bb.bb_instructions
Proof
  simp[get_instruction_def,DROP_CONS_EL]
QED

Triviality ru_trace_step_empty:
  o2DynRootsDefs$frame_visits path (dftGasFromListTraceDefs$trace_step path depth fuel ctx fn inst s) = []
Proof
  simp[frame_visits_def,FILTER_EQ_NIL,EVERY_MEM,pairTheory.FORALL_PROD] >>
  rpt strip_tac >>
  drule_then mp_tac (SIMP_RULE bool_ss [EVERY_MEM]
    (cj 1 dftGasFromListTraceNamesTheory.trace_regions)) >>
  simp[dftGasFromListTraceNamesTheory.frame_not_below_self]
QED

fun ru_block_visits ctx func bb s = ``o2DynRootsDefs$frame_visits []
  (dftGasFromListTraceDefs$trace_block [] depth fuel ^ctx ^func ^bb ^s)``;
val ru_source_block = ru_block_visits ``C:venom_context`` ``fn:ir_function`` ``bb:basic_block`` s;
val ru_target_block = ru_block_visits ``D:venom_context`` ``fn':ir_function`` ``bb':basic_block`` t;
(* For each padded target visit, the source event prefix is the events
   before the matching visit. The prefix can extend through its own step
   at any larger fuel. *)
Triviality ru_trace_block_cons:
  get_instruction bb s.vs_inst_idx = SOME i ==>
  o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_block [] depth fuel C fn bb s) =
    (([],depth,i.inst_id),fn,i,s) ::
    (case step_inst fuel C i s of OK u =>
       if is_terminator i.inst_opcode then [] else
       o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_block [] depth fuel C fn bb
          (u with vs_inst_idx := SUC s.vs_inst_idx))
     | _ => [])
Proof
  strip_tac >> drule dftGasFromListTraceDefsTheory.trace_block_visit >>
  disch_then (fn th => ONCE_REWRITE_TAC[th]) >>
  simp[frame_visits_def,FILTER_APPEND_DISTRIB,REWRITE_RULE[frame_visits_def] ru_trace_step_empty] >>
  Cases_on `step_inst fuel C i s` >> simp[frame_visits_def] >>
  Cases_on `is_terminator i.inst_opcode` >> simp[]
QED

Triviality ru_padded_block_visits:
  !s t i tail.
    ^ru_pre /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME i /\ frame_reach C fn root i s /\
    ctx_labels_bound C s.vs_labels /\
    DROP t.vs_inst_idx bb'.bb_instructions = FILTER ^ru_kept (DROP s.vs_inst_idx bb.bb_instructions) /\
    keep2_state_agrees fn fn' s t /\
    gas_event_pad del (gas_events_block fuel C fn.fn_name bb s ++ tail)
      s.vs_gas_readings t.vs_gas_readings ==>
    !e j w. MEM (e,fn',j,w) ^ru_target_block ==>
      ?d v pre extra.
        MEM (d,fn,j,v) ^ru_source_block /\ keep2_state_agrees fn fn' v w /\
        gas_events_block fuel C fn.fn_name bb s = pre ++ extra /\
        v.vs_gas_readings = DROP (LENGTH pre) s.vs_gas_readings /\
        w.vs_gas_readings = DROP (LENGTH (FILTER (\e. ~del e) pre)) t.vs_gas_readings /\
        (!k. ?l. isPREFIX (pre ++ gas_events_step k C fn.fn_name j v)
                      (gas_events_block l C fn.fn_name bb s))
Proof
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `v = s.vs_inst_idx` SUBST_ALL_TAC >>
  rpt gen_tac >>
  disch_then (map_every ASSUME_TAC o List.concat o map CONJUNCTS o CONJUNCTS) >>
  `fn'.fn_name = fn.fn_name` by metis_tac[ru_function_fn_name] >>
  `ctx_agree R C C` by metis_tac[ctx_agree_def] >>
  `MEM i (fn_insts fn)` by (fs[get_instruction_def] >> metis_tac[lookup_block_MEM,MEM_fn_insts,EL_MEM]) >>
  `inst_calls_within R i` by fs[fn_calls_within_def,EVERY_MEM] >>
  `DROP s.vs_inst_idx bb.bb_instructions = i::DROP (SUC s.vs_inst_idx) bb.bb_instructions` by metis_tac[ru_visit_drop_head] >>
  `gas_events_block fuel C fn.fn_name bb s =
    gas_events_step fuel C fn.fn_name i s ++
    (case step_inst fuel C i s of OK z =>
      if is_terminator i.inst_opcode then []
      else gas_events_block fuel C fn.fn_name bb (z with vs_inst_idx := SUC s.vs_inst_idx)
     | _ => [])` by metis_tac[gas_events_block_at] >>
  rpt gen_tac >> disch_tac >>
  Cases_on `MEM i (fn_insts fn')`
  >- suspend "kept"
  >> suspend "deleted"
QED

Resume ru_padded_block_visits[kept]:
  `DROP t.vs_inst_idx bb'.bb_instructions = i::FILTER ^ru_kept (DROP (SUC s.vs_inst_idx) bb.bb_instructions)` by
    (qpat_assum `DROP t.vs_inst_idx _ = _` mp_tac >>
     qpat_assum `DROP s.vs_inst_idx _ = _` (fn th => PURE_REWRITE_TAC [th]) >> simp[]) >>
  `get_instruction bb' t.vs_inst_idx = SOME i` by metis_tac[ru_get_drop] >>
  `DROP (SUC t.vs_inst_idx) bb'.bb_instructions = FILTER ^ru_kept (DROP (SUC s.vs_inst_idx) bb.bb_instructions)` by
    metis_tac[ru_visit_drop_head,CONS_11] >>
  qpat_x_assum `fn' = remove_unused_function_with _ _` (ASSUME_TAC o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  qpat_x_assum `del = _` (ASSUME_TAC o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  `^ru_source_block = (([],depth,i.inst_id),fn,i,s)::(case step_inst fuel C i s of OK u =>
     if is_terminator i.inst_opcode then [] else
       o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_block [] depth fuel C fn bb
         (u with vs_inst_idx := SUC s.vs_inst_idx)) | _ => [])` by
    simp[ru_trace_block_cons] >>
  `^ru_target_block = (([],depth,i.inst_id),fn',i,t)::(case step_inst fuel D i t of OK u =>
     if is_terminator i.inst_opcode then [] else
       o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_block [] depth fuel D fn' bb'
         (u with vs_inst_idx := SUC t.vs_inst_idx)) | _ => [])` by
    simp[ru_trace_block_cons] >>
  qpat_assum `^ru_target_block = _` (fn th =>
    qpat_x_assum `MEM (e,fn',j,w) _` (mp_tac o PURE_REWRITE_RULE [th])) >>
  simp_tac (srw_ss()) [] >> strip_tac
  >- (gvs[] >>
      `!k. ?l. isPREFIX (gas_events_step k C fn.fn_name i s) (gas_events_block l C fn.fn_name bb s)` by
        (gen_tac >> qexists_tac `k` >> simp[Once gas_events_block_def,IS_PREFIX_APPEND]) >>
      qexistsl_tac [`([],depth,i.inst_id)`,`s`,`[]`,
         `gas_events_block fuel C fn.fn_name bb s`] >>
      simp[ru_trace_block_cons] >> fs[]) >>
  qabbrev_tac `rest = (case step_inst fuel C i s of OK z =>
      if is_terminator i.inst_opcode then []
      else gas_events_block fuel C fn.fn_name bb (z with vs_inst_idx := SUC s.vs_inst_idx)
     | _ => []) ++ tail` >>
  `gas_event_pad del (gas_events_step fuel C fn.fn_name i s ++ rest)
    s.vs_gas_readings t.vs_gas_readings` by
    (qpat_assum `gas_event_pad del (gas_events_block _ _ _ _ _ ++ _) _ _` mp_tac >>
     qpat_assum `gas_events_block fuel C fn.fn_name bb s = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[Abbr `rest`,APPEND_ASSOC]) >>
  `EVERY (\e. ~del e) (gas_events_step fuel C fn.fn_name i s)` by
    (irule ru45_kept_events >> fs[] >> metis_tac[]) >>
  `FILTER (\e. ~del e) (gas_events_step fuel C fn.fn_name i s) = gas_events_step fuel C fn.fn_name i s` by
    simp[FILTER_EQ_ID] >>
  `gas_events_step fuel D fn.fn_name i t = gas_events_step fuel C fn.fn_name i s /\
    keep2_result_rel fn fn' (step_inst fuel C i s) (step_inst fuel D i t) /\
    lift_result (\u v. gas_event_pad del rest u.vs_gas_readings v.vs_gas_readings)
                (\u v. gas_event_pad del rest u.vs_gas_readings v.vs_gas_readings)
                (\u v. gas_event_pad del rest u.vs_gas_readings v.vs_gas_readings)
      (step_inst fuel C i s) (step_inst fuel D i t)` by
    (irule ru45_kept_step >> fs[] >> metis_tac[]) >>
  Cases_on `step_inst fuel C i s` >> Cases_on `step_inst fuel D i t` >>
  fs[keep2_result_rel_def,lift_result_def,Abbr`rest`,FILTER_APPEND] >>
  rename1 `step_inst fuel C i s = OK u` >> rename1 `step_inst fuel D i t = OK v` >>
  Cases_on `is_terminator i.inst_opcode` >> fs[] >>
  drule_all ru_visit_next_reachable >>
  disch_then (qx_choose_then `i1` strip_assume_tac) >>
  qabbrev_tac `u1 = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `v1 = v with vs_inst_idx := SUC t.vs_inst_idx` >>
  `keep2_state_agrees fn fn' u1 v1` by metis_tac[ru_keep2_idx,markerTheory.Abbrev_def] >>
  `DROP v1.vs_inst_idx bb'.bb_instructions = FILTER ^ru_kept (DROP u1.vs_inst_idx bb.bb_instructions)` by simp[Abbr`u1`,Abbr`v1`] >>
  `gas_event_pad del (gas_events_block fuel C fn.fn_name bb u1 ++ tail) u1.vs_gas_readings v1.vs_gas_readings` by
    simp[Abbr`u1`,Abbr`v1`] >>
  `ctx_labels_bound C u1.vs_labels` by (simp[Abbr`u1`] >> metis_tac[ctx_labels_bound_step]) >>
  qpat_x_assum `!y. _ ==> !s. _` (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- (fs[get_instruction_def] >> decide_tac) >>
  disch_then (qspec_then `u1` mp_tac) >>
  impl_tac >- simp[Abbr`u1`] >>
  disch_then (qspecl_then [`v1`,`i1`,`tail`] mp_tac) >>
  impl_tac >- simp[ETA_THM,Abbr`u1`,Abbr`v1`] >>
  disch_then (qspecl_then [`e`,`j`,`w`] mp_tac) >>
  impl_tac >- fs[Abbr`v1`] >>
  disch_then (qx_choosel_then [`d`,`z`,`pre`,`extra`] strip_assume_tac) >>
  qexistsl_tac [`d`,`z`,`gas_events_step fuel C fn.fn_name i s ++ pre`,`extra`] >>
  `u1.vs_gas_readings = DROP (LENGTH (gas_events_step fuel C fn.fn_name i s)) s.vs_gas_readings /\
    v1.vs_gas_readings = DROP (LENGTH (gas_events_step fuel C fn.fn_name i s)) t.vs_gas_readings` by
    (mp_tac (Q.SPECL [`fuel`,`C`,`i`,`s`] (cj 1 gas_count_suffix)) >>
     mp_tac (Q.SPECL [`fuel`,`D`,`i`,`t`] (cj 1 gas_count_suffix)) >>
     simp[gas_count_suffix_def,gas_events_length,Abbr`u1`,Abbr`v1`] >>
     metis_tac[cj 1 gas_events_length]) >>
  simp[Abbr`u1`,FILTER_APPEND,LENGTH_APPEND,DROP_DROP_T,ADD_COMM,APPEND_ASSOC] >>
  gen_tac >> first_x_assum (qspec_then `k` strip_assume_tac) >>
  qexists_tac `MAX fuel l` >>
  `step_inst (MAX fuel l) C i s = OK u /\
   gas_events_step (MAX fuel l) C fn.fn_name i s = gas_events_step fuel C fn.fn_name i s` by
    (mp_tac (Q.SPECL [`fuel`,`C`,`fn.fn_name`,`i`,`s`,`MAX fuel l`]
       (cj 1 gasEventsFuelTheory.gas_events_fuel_extension)) >> simp[]) >>
  simp[Once gas_events_block_def,APPEND_ASSOC] >>
  fs[IS_PREFIX_APPEND] >>
  mp_tac (Q.SPECL [`l`,`C`,`fn.fn_name`,`bb`,`u with vs_inst_idx := SUC s.vs_inst_idx`,`MAX fuel l`]
    (cj 2 gasEventsFuelTheory.gas_events_fuel_extension)) >> simp[] >>
  disch_then (qx_choose_then `more` strip_assume_tac o CONJUNCT1) >>
  qexists_tac `l' ++ more` >> simp[APPEND_ASSOC]
QED

Resume ru_padded_block_visits[deleted]:
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by
    metis_tac[ru45_deleted_total] >>
  `?u. step_inst fuel C i s = OK u` by metis_tac[ru45_deleted_total] >>
  `keep2_state_agrees fn fn' u t` by
    (irule ru_deleted_ok_state >> qexistsl_tac [`C`,`fuel`,`i`,`s`] >>
     simp[] >> metis_tac[ru45_deleted_total,ru_deleted_outputs]) >>
  `FILTER (\e. ~del e) (gas_events_step fuel C fn.fn_name i s) = []` by
    (irule ru45_deleted_events >> fs[] >> metis_tac[]) >>
  drule_all ru_visit_next_reachable >>
  disch_then (qx_choose_then `i1` strip_assume_tac) >>
  qabbrev_tac `u1 = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  `keep2_state_agrees fn fn' u1 t` by
    (qpat_assum `keep2_state_agrees fn fn' u t`
       (mp_tac o Q.INST [`a` |-> `SUC s.vs_inst_idx`,`b` |-> `t.vs_inst_idx`] o MATCH_MP ru_keep2_idx) >>
     simp[Abbr `u1`,venom_state_component_equality]) >>
  `DROP t.vs_inst_idx bb'.bb_instructions = FILTER ^ru_kept (DROP u1.vs_inst_idx bb.bb_instructions)` by
    (qpat_assum `DROP t.vs_inst_idx _ = _` mp_tac >>
     qpat_assum `DROP s.vs_inst_idx _ = _` (fn th => PURE_REWRITE_TAC [th]) >> simp[Abbr `u1`]) >>
  `gas_events_block fuel C fn.fn_name bb s = gas_events_step fuel C fn.fn_name i s ++ gas_events_block fuel C fn.fn_name bb u1` by
    simp[Abbr `u1`] >>
  `u1.vs_gas_readings = DROP (LENGTH (gas_events_step fuel C fn.fn_name i s)) s.vs_gas_readings` by
    (mp_tac (Q.SPECL [`fuel`,`C`,`i`,`s`] (cj 1 gas_count_suffix)) >>
     simp[gas_count_suffix_def,gas_events_length,Abbr `u1`]) >>
  `gas_event_pad del (gas_events_step fuel C fn.fn_name i s ++ (gas_events_block fuel C fn.fn_name bb u1 ++ tail)) s.vs_gas_readings t.vs_gas_readings` by
    metis_tac[APPEND_ASSOC] >>
  `gas_event_pad del (gas_events_block fuel C fn.fn_name bb u1 ++ tail) u1.vs_gas_readings t.vs_gas_readings` by
    (qpat_assum `gas_event_pad del (gas_events_step _ _ _ _ _ ++ _) _ _`
       (mp_tac o MATCH_MP (iffLR (SPEC_ALL gas_event_pad_append))) >>
     qpat_assum `FILTER _ (gas_events_step _ _ _ _ _) = []` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `u1.vs_gas_readings = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     simp_tac std_ss [LENGTH,DROP_0]) >>
  `ctx_labels_bound C u1.vs_labels` by (simp[Abbr `u1`] >> metis_tac[ctx_labels_bound_step]) >>
  qpat_x_assum `fn' = remove_unused_function_with _ _` (ASSUME_TAC o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  qpat_x_assum `del = _` (ASSUME_TAC o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  qpat_x_assum `!y. _ ==> !s. _` (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- (fs[get_instruction_def] >> decide_tac) >>
  disch_then (qspec_then `u1` mp_tac) >>
  impl_tac >- simp[Abbr `u1`] >>
  disch_then (qspecl_then [`t`,`i1`,`tail`] mp_tac) >>
  impl_tac >- (simp[ETA_THM,Abbr `u1`]) >>
  disch_then (qspecl_then [`e`,`j`,`w`] mp_tac) >> asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`d`,`z`,`pre`,`extra`] strip_assume_tac) >>
  qexistsl_tac [`d`,`z`,`gas_events_step fuel C fn.fn_name i s ++ pre`,`extra`] >>
  `^ru_source_block =
    (([],depth,i.inst_id),fn,i,s)::o2DynRootsDefs$frame_visits []
       (dftGasFromListTraceDefs$trace_block [] depth fuel C fn bb (u with vs_inst_idx := SUC s.vs_inst_idx))` by
    (mp_tac (Q.INST [`C` |-> `C`,`fn` |-> `fn`,`fuel` |-> `fuel`,`depth` |-> `depth`,
      `bb` |-> `bb`,`s` |-> `s`,`i` |-> `i`] ru_trace_block_cons) >> simp[Abbr `u1`]) >>
  fs[FILTER_APPEND,DROP_DROP_T,ADD_COMM,APPEND_ASSOC] >>
  gen_tac >> first_x_assum (qspec_then `k` strip_assume_tac) >>
  qexists_tac `MAX fuel l` >>
  `step_inst (MAX fuel l) C i s = OK u /\
   gas_events_step (MAX fuel l) C fn.fn_name i s = gas_events_step fuel C fn.fn_name i s` by
    (mp_tac (Q.SPECL [`fuel`,`C`,`fn.fn_name`,`i`,`s`,`MAX fuel l`]
       (cj 1 gasEventsFuelTheory.gas_events_fuel_extension)) >> simp[]) >>
  simp[Once gas_events_block_def,APPEND_ASSOC] >>
  fs[IS_PREFIX_APPEND] >>
  mp_tac (Q.SPECL [`l`,`C`,`fn.fn_name`,`bb`,`u with vs_inst_idx := SUC s.vs_inst_idx`,`MAX fuel l`]
    (cj 2 gasEventsFuelTheory.gas_events_fuel_extension)) >> simp[] >>
  disch_then (qx_choose_then `more` strip_assume_tac o CONJUNCT1) >>
  qexists_tac `l' ++ more` >> simp[APPEND_ASSOC]
QED

Finalise ru_padded_block_visits


Triviality ru_trace_blocks_enter:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  eval_phis s bb.bb_instructions = OK sp /\
  u = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions ==>
  o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_blocks [] depth (SUC fuel) C fn s) =
    o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_block [] (SUC depth) fuel C fn bb u) ++
    (case exec_block fuel C bb u of OK z => if z.vs_halted then [] else
       o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_blocks [] (SUC depth) fuel C fn z) | _ => [])
Proof
  strip_tac >> gvs[] >>
  simp[Once dftGasFromListTraceDefsTheory.trace_defs,frame_visits_def,FILTER_APPEND_DISTRIB] >>
  Cases_on `exec_block fuel C bb (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >> simp[] >>
  rename1 `exec_block _ _ _ _ = OK z` >> Cases_on `z.vs_halted` >> simp[]
QED

val ru_entry_ok = ``(!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  ?sp. eval_phis s bb.bb_instructions = OK sp) /\
  (!i u. enters_block fn s u /\ active_inst fn i u ==> frame_reach C fn root i u)``;

fun ru_run_visits ctx func fuel depth st = ``o2DynRootsDefs$frame_visits []
  (dftGasFromListTraceDefs$trace_blocks [] ^depth ^fuel ^ctx ^func ^st)``;
val ru_source_run = ru_run_visits ``C:venom_context`` ``fn:ir_function`` ``fuel:num`` ``depth:num`` s;
val ru_target_run = ru_run_visits ``D:venom_context`` ``fn':ir_function`` ``fuel:num`` ``depth:num`` t;

Triviality ru_padded_run_visits:
  !fuel s t depth.
    ^ru_pre /\ ^ru_entry_ok /\ ctx_labels_bound C s.vs_labels /\
    keep2_state_agrees fn fn' s t /\
    gas_event_pad del (gas_events_blocks fuel C fn s) s.vs_gas_readings t.vs_gas_readings ==>
    !e j w. MEM (e,fn',j,w) ^ru_target_run ==>
      ?d z pre extra.
        MEM (d,fn,j,z) ^ru_source_run /\ keep2_state_agrees fn fn' z w /\
        gas_events_blocks fuel C fn s = pre ++ extra /\
        z.vs_gas_readings = DROP (LENGTH pre) s.vs_gas_readings /\
        w.vs_gas_readings = DROP (LENGTH (FILTER (\e. ~del e) pre)) t.vs_gas_readings /\
        (!k. ?l. isPREFIX (pre ++ gas_events_step k C fn.fn_name j z)
                      (gas_events_blocks l C fn s))
Proof
  Induct >- simp[frame_visits_def,dftGasFromListTraceDefsTheory.trace_blocks_zero] >>
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o List.concat o map CONJUNCTS o CONJUNCTS) >>
  `s.vs_current_bb = t.vs_current_bb` by fs[keep2_state_lookup] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (`lookup_block t.vs_current_bb fn'.fn_blocks = NONE` by
        (fs[lookup_block_NONE,GSYM fn_labels_def] >> metis_tac[ru_function_labels]) >>
      simp[Once dftGasFromListTraceDefsTheory.trace_defs,frame_visits_def]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  drule_all ru_lookup_block_filter >> strip_tac >>
  rename1 `lookup_block s.vs_current_bb fn'.fn_blocks = SOME bb'` >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` by metis_tac[] >>
  `?sp. eval_phis s bb.bb_instructions = OK sp` by metis_tac[] >>
  `!i j. i < j /\ j < LENGTH bb.bb_instructions /\
      (EL j bb.bb_instructions).inst_opcode = PHI ==> (EL i bb.bb_instructions).inst_opcode = PHI` by
    metis_tac[remove_unused_wf_phi_prefix] >>
  `?tp. eval_phis t bb'.bb_instructions = OK tp /\ keep2_state_agrees fn fn' sp tp` by
    (qpat_assum `bb'.bb_instructions = _` (fn th => PURE_REWRITE_TAC [th]) >>
     irule ru_phi_filter >>
     `EVERY (\i. MEM i (fn_insts fn)) bb.bb_instructions` by
       (simp[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
     `!i v. MEM i bb.bb_instructions /\ ~MEM i (fn_insts fn') /\ MEM v i.inst_outputs ==>
        ~MEM v (fn_ir_vars fn')` by metis_tac[MEM_fn_insts,ru_deleted_outputs] >>
     metis_tac[]) >>
  qabbrev_tac `u = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `v = tp with vs_inst_idx := phi_prefix_length bb'.bb_instructions` >>
  `DROP v.vs_inst_idx bb'.bb_instructions = FILTER ^ru_kept (DROP u.vs_inst_idx bb.bb_instructions)` by
    (simp_tac (srw_ss()) [Abbr `u`,Abbr `v`] >>
     qpat_assum `bb'.bb_instructions = _` (fn th => PURE_REWRITE_TAC [th]) >>
     irule ru_phi_suffix_filter >> metis_tac[]) >>
  `keep2_state_agrees fn fn' u v` by
    (simp_tac std_ss [Abbr `u`,Abbr `v`] >> metis_tac[ru_keep2_idx]) >>
  `u.vs_gas_readings = s.vs_gas_readings /\ v.vs_gas_readings = t.vs_gas_readings` by
    (simp_tac (srw_ss()) [Abbr `u`,Abbr `v`] >> metis_tac[gas_count_phis_ok]) >>
  `u.vs_current_bb = s.vs_current_bb /\ u.vs_inst_idx = phi_prefix_length bb.bb_instructions` by
    (simp[Abbr `u`] >> metis_tac[eval_phis_preserves_current_bb]) >>
  `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[] >>
  `ctx_labels_bound C u.vs_labels` by (simp[Abbr `u`] >> metis_tac[eval_phis_preserves_labels]) >>
  `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
  `?i. get_instruction bb u.vs_inst_idx = SOME i` by
    simp[get_instruction_def,phi_prefix_length_lt_wf] >>
  `active_inst fn i u` by (irule lookup_instruction_active >> qexists_tac `bb` >> simp[]) >>
  `enters_block fn s u` by (simp[enters_block_def,Abbr `u`] >> metis_tac[]) >>
  `frame_reach C fn root i u` by metis_tac[] >>
  qabbrev_tac `rest = case exec_block fuel C bb u of OK z =>
    if z.vs_halted then [] else gas_events_blocks fuel C fn z
    | _ => []` >>
  `gas_events_blocks (SUC fuel) C fn s = gas_events_block fuel C fn.fn_name bb u ++ rest` by
    (CONV_TAC (LHS_CONV (REWR_CONV gas_events_blocks_def)) >> simp[Abbr `u`,Abbr `rest`]) >>
  `gas_event_pad del (gas_events_block fuel C fn.fn_name bb u ++ rest) u.vs_gas_readings v.vs_gas_readings` by metis_tac[] >>

  `o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_blocks [] depth (SUC fuel) C fn s) =
    o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_block [] (SUC depth) fuel C fn bb u) ++
    (case exec_block fuel C bb u of OK z => if z.vs_halted then [] else
       o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_blocks [] (SUC depth) fuel C fn z) | _ => [])` by
    (irule ru_trace_blocks_enter >> simp[Abbr`u`] >> metis_tac[]) >>
  `o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_blocks [] depth (SUC fuel) D fn' t) =
    o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_block [] (SUC depth) fuel D fn' bb' v) ++
    (case exec_block fuel D bb' v of OK z => if z.vs_halted then [] else
       o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_blocks [] (SUC depth) fuel D fn' z) | _ => [])` by
    (irule ru_trace_blocks_enter >> simp[Abbr`v`] >> metis_tac[]) >>
  rpt gen_tac >>
  qpat_assum `o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_blocks [] depth (SUC fuel) D fn' t) = _`
    (fn th => PURE_REWRITE_TAC [th]) >>
  simp_tac std_ss [MEM_APPEND] >> strip_tac
  >- suspend "own"
  >> suspend "later"
QED

Resume ru_padded_run_visits[own]:
  mp_tac (Q.INST [`depth` |-> `SUC depth`] (Q.SPECL [`u`,`v`,`i`,`rest`] ru_padded_block_visits)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`e`,`j`,`w`] mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`d`,`z`,`pre`,`extra`] strip_assume_tac) >>
  qexistsl_tac [`d`,`z`,`pre`,`extra ++ rest`] >>
  simp[MEM_APPEND,APPEND_ASSOC] >>
  gen_tac >> first_x_assum (qspec_then `k` strip_assume_tac) >>
  qexists_tac `SUC l` >>
  simp[Once gas_events_blocks_def,GSYM APPEND_ASSOC,Abbr`u`] >>
  fs[IS_PREFIX_APPEND] >> metis_tac[APPEND_ASSOC]
QED

Resume ru_padded_run_visits[later]:
  `gas_events_block fuel D fn'.fn_name bb' v = FILTER (\e. ~del e) (gas_events_block fuel C fn.fn_name bb u) /\
   keep2_result_rel fn fn' (exec_block fuel C bb u) (exec_block fuel D bb' v) /\
   lift_result (\a b. gas_event_pad del rest a.vs_gas_readings b.vs_gas_readings)
               (\a b. gas_event_pad del rest a.vs_gas_readings b.vs_gas_readings)
               (\a b. gas_event_pad del rest a.vs_gas_readings b.vs_gas_readings)
     (exec_block fuel C bb u) (exec_block fuel D bb' v) /\
   (!z. exec_block fuel C bb u = OK z ==>
      ?j a. frame_reach C fn root j a /\ is_terminator j.inst_opcode /\ step_inst fuel C j a = OK z)` by
    (mp_tac (Q.SPECL [`u`,`v`,`i`,`rest`] ru45_block) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp_tac std_ss [BETA_THM]) >>
  qpat_x_assum `fn' = remove_unused_function_with _ _` (ASSUME_TAC o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  qpat_x_assum `del = _` (ASSUME_TAC o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>

  Cases_on `exec_block fuel C bb u` >> Cases_on `exec_block fuel D bb' v` >>
  fs[keep2_result_rel_def,lift_result_def,Abbr`rest`] >>
  rename1 `exec_block fuel C bb u = OK us` >> rename1 `exec_block fuel D bb' v = OK vt` >>
  `us.vs_halted = vt.vs_halted` by fs[keep2_state_lookup,execution_frame_def] >>
  Cases_on `vt.vs_halted` >> fs[] >>
  `ctx_labels_bound C us.vs_labels` by metis_tac[exec_block_preserves_labels] >>
  rename1 `step_inst fuel C q a0 = OK us` >>
  `active_inst fn q a0 /\ sue_frame_defined fn a0` by
    (qpat_assum `frame_reach C fn root q a0` (mp_tac o MATCH_MP sue_frame_reach_defined) >> simp[]) >>
  `!b. lookup_block us.vs_current_bb fn.fn_blocks = SOME b ==> ?sp. eval_phis us b.bb_instructions = OK sp` by
    (rpt strip_tac >> irule ru_phi_source_success >> metis_tac[]) >>
  `!i z. enters_block fn us z /\ active_inst fn i z ==> frame_reach C fn root i z` by
    (rpt strip_tac >> irule (cj 3 frame_reach_rules) >> metis_tac[]) >>
  qpat_assum `!s t depth. _ ==> _` (qspecl_then [`us`,`vt`,`SUC depth`] mp_tac) >>
  impl_tac >- (simp[ETA_THM,markerTheory.Abbrev_def]) >>
  disch_then (qspecl_then [`e`,`j`,`w`] mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`d`,`z`,`pre`,`extra`] strip_assume_tac) >>
  qexistsl_tac [`d`,`z`,`gas_events_block fuel C fn.fn_name bb u ++ pre`,`extra`] >>
  `us.vs_gas_readings = DROP (LENGTH (gas_events_block fuel C fn.fn_name bb u)) u.vs_gas_readings /\
    vt.vs_gas_readings = DROP (LENGTH (FILTER (\e. ~del e) (gas_events_block fuel C fn.fn_name bb u))) v.vs_gas_readings` by
    (mp_tac (Q.SPECL [`fuel`,`C`,`bb`,`u`] (cj 2 gas_count_suffix)) >>
     mp_tac (Q.SPECL [`fuel`,`D`,`bb'`,`v`] (cj 2 gas_count_suffix)) >>
     simp[gas_count_suffix_def,gas_events_length] >> metis_tac[cj 2 gas_events_length]) >>
  simp[MEM_APPEND,FILTER_APPEND,LENGTH_APPEND,DROP_DROP_T,ADD_COMM,APPEND_ASSOC] >>
  gen_tac >> first_x_assum (qspec_then `k` strip_assume_tac) >>
  qexists_tac `SUC (MAX fuel l)` >>
  `exec_block (MAX fuel l) C bb u = OK us /\
   gas_events_block (MAX fuel l) C fn.fn_name bb u = gas_events_block fuel C fn.fn_name bb u` by
    (mp_tac (Q.SPECL [`fuel`,`C`,`fn.fn_name`,`bb`,`u`,`MAX fuel l`]
      (cj 2 gasEventsFuelTheory.gas_events_fuel_extension)) >> simp[]) >>
  simp[Once gas_events_blocks_def,Abbr`u`,APPEND_ASSOC] >>
  fs[IS_PREFIX_APPEND] >>
  mp_tac (Q.SPECL [`l`,`C`,`fn`,`us`,`MAX fuel l`]
    (cj 3 gasEventsFuelTheory.gas_events_fuel_extension)) >> simp[] >>
  disch_then (qx_choose_then `more` strip_assume_tac o CONJUNCT1) >>
  qexists_tac `l' ++ more` >> simp[APPEND_ASSOC]
QED

Finalise ru_padded_run_visits


Triviality ru_full_pad:
  !es:(string # num) list. !src. ?rs. gas_event_pad del es src rs /\
                LENGTH rs = LENGTH (FILTER (\e. ~del e) es)
Proof
  Induct >- (gen_tac >> qexists_tac `[]` >> simp[gas_event_pad_def]) >>
  rpt gen_tac >> Cases_on `del h` >> simp[gas_event_pad_def] >>
  first_x_assum (qspec_then `DROP 1 src` strip_assume_tac) >>
  Cases_on `src`
  >- (qexists_tac `0w::rs` >> fs[SIMP_RULE (srw_ss()) [] (Q.INST [`n` |-> `0`] gasOracleReplayTheory.gas_prefix_suc),gasOracleReplayTheory.gas_prefix_def]) >>
  rename1 `gas_event_pad del es (DROP 1 (g::gs)) rs` >>
  qexists_tac `g::rs` >> fs[SIMP_RULE (srw_ss()) [] (Q.INST [`n` |-> `0`] gasOracleReplayTheory.gas_prefix_suc),gasOracleReplayTheory.gas_prefix_def]
QED

Theorem ru_pad_prefix_unique:
  !es src rs1 rs2.
    gas_event_pad del es src rs1 /\ gas_event_pad del es src rs2 ==>
    gas_prefix (LENGTH (FILTER (\e. ~del e) es)) rs1 =
    gas_prefix (LENGTH (FILTER (\e. ~del e) es)) rs2
Proof
  Induct >- simp[gas_event_pad_def,gasOracleReplayTheory.gas_prefix_def] >>
  rpt gen_tac >> Cases_on `del h` >> simp[gas_event_pad_def]
  >- metis_tac[] >>
  strip_tac >>
  `gas_prefix (LENGTH (FILTER (\e. ~del e) es)) (DROP 1 rs1) =
   gas_prefix (LENGTH (FILTER (\e. ~del e) es)) (DROP 1 rs2)` by metis_tac[] >>
  `gas_prefix 1 rs1 = gas_prefix 1 rs2` by metis_tac[] >>
  Cases_on `rs1` >> Cases_on `rs2` >>
  fs[gasOracleReplayTheory.gas_prefix_suc,
    SIMP_RULE (srw_ss()) [] (Q.INST [`n` |-> `0`] gasOracleReplayTheory.gas_prefix_suc)]
QED

Triviality ru_kept_prefix_length:
  !es n. n <= LENGTH (FILTER P es) ==>
    ?m. m <= LENGTH es /\ LENGTH (FILTER P (TAKE m es)) = n
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `n` >- (strip_tac >> qexists_tac `0` >> simp[]) >>
  Cases_on `P h` >> simp[] >> strip_tac
  >- (first_x_assum drule >> strip_tac >> qexists_tac `SUC m` >> simp[]) >>
  first_x_assum drule >> strip_tac >> qexists_tac `SUC m` >> simp[]
QED

Triviality ru_entry_reach:
  first_block_no_phi fn /\ fn_entry_state fn s ==>
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
       ?sp. eval_phis s bb.bb_instructions = OK sp) /\
  (!i u. enters_block fn s u /\ active_inst fn i u ==> frame_reach C fn s i u)
Proof
  strip_tac >> conj_tac >-
    (fs[fn_entry_state_def] >> Cases_on `fn.fn_blocks` >>
     fs[fn_entry_label_def,entry_block_def,first_block_no_phi_def,lookup_block_def,FIND_thm] >>
     metis_tac[eval_phis_no_phis]) >>
  metis_tac[cj 1 frame_reach_rules]
QED

Triviality ru_entry_trace:
  fn_entry_state fn s ==>
  dftGasFromListTraceDefs$trace_function fuel C fn s =
  dftGasFromListTraceDefs$trace_blocks [] 0 fuel C fn s
Proof
  simp[fn_entry_state_def,dftGasFromListTraceDefsTheory.trace_function_def] >>
  strip_tac >> simp[venom_state_component_equality]
QED


Triviality ru_filter_take_le:
  !xs n. LENGTH (FILTER P (TAKE n xs)) <= LENGTH (FILTER P xs)
Proof
  Induct >> simp[] >> rpt gen_tac >> Cases_on `n` >> simp[] >>
  Cases_on `P h` >> simp[]
QED

Triviality ru_cut_visit:
  ^(visit_cut ``MIN n N:num`` ``xs:list_visit list`` ``ys:list_visit list``) /\
  j < LENGTH xs /\ LENGTH (FILTER ^gas_visit (TAKE j xs)) = n /\
  LENGTH (FILTER ^gas_visit ys) = N ==>
  n <= N /\ j < LENGTH ys /\ TAKE (SUC j) xs = TAKE (SUC j) ys
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  `n <= N` by
    (Cases_on `n <= N` >> simp[] >>
     qpat_x_assum `?pre a b. _`
       (qx_choosel_then [`pre`,`a`,`b`] (map_every assume_tac o CONJUNCTS)) >>
     `LENGTH (FILTER ^gas_visit (pre:list_visit list)) <= N` by
       (qpat_x_assum `LENGTH (FILTER _ ys) = N` mp_tac >>
        simp[FILTER_APPEND_DISTRIB]) >>
     `MIN n N = N` by simp[MIN_DEF] >>
     `a = [] /\ b = []` by metis_tac[NOT_LESS_EQUAL] >>
     `xs = ys` by fs[] >>
     `LENGTH (FILTER ^gas_visit (TAKE j xs)) <= LENGTH (FILTER ^gas_visit xs)` by irule ru_filter_take_le >>
     gvs[]) >>
  simp[] >> irule cut_covers_visit >> conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `MIN n N` >> conj_tac >- first_assum ACCEPT_TAC >> simp[MIN_DEF]
QED

Triviality ru_cut_pad:
  ^(conjs [closed ``ok:venom_state -> bool``,
     padded_where ``ok:venom_state -> bool`` removed_by ``X:venom_context`` ``f:ir_function`` s rs]) /\
  ok u /\ u.vs_gas_readings = DROP n rs /\
  es = gas_events_blocks fuel X f s /\
  N = LENGTH (FILTER (\e. ~^removed_by e) es) /\
  gas_event_pad ^removed_by es s.vs_gas_readings rs0 ==>
  gas_prefix (MIN n N) rs = gas_prefix (MIN n N) rs0
Proof
  strip_tac >>
  `?m. m <= LENGTH es /\
       LENGTH (FILTER (\e. ~^removed_by e) (TAKE m es)) = MIN n N` by
    (irule ru_kept_prefix_length >> simp[]) >>
  `ok (u with vs_gas_readings := DROP (MIN n N) rs)` by
    (qpat_assum `!v u. ok u /\ _ ==> ok v` irule >>
     qexists_tac `u` >> simp[LENGTH_DROP,MIN_DEF]) >>
  `gas_event_pad ^removed_by (TAKE m es) s.vs_gas_readings rs` by
    (qpat_assum `!fuel m u. _ ==> gas_event_pad _ _ _ _`
       (qspecl_then [`fuel`,`m`,`u with vs_gas_readings := DROP (MIN n N) rs`] mp_tac) >>
     gvs[]) >>
  `gas_event_pad ^removed_by (TAKE m es) s.vs_gas_readings rs0` by
    (irule gas_event_pad_prefix >> qexists_tac `es` >> simp[IS_PREFIX_APPEND] >>
     metis_tac[TAKE_DROP]) >>
  qpat_assum `gas_event_pad ^removed_by (TAKE m es) s.vs_gas_readings rs` (fn th1 =>
    qpat_assum `gas_event_pad ^removed_by (TAKE m es) s.vs_gas_readings rs0`
      (mp_tac o MATCH_MP (SPEC_ALL ru_pad_prefix_unique) o CONJ th1)) >> simp[]
QED

(* Reader: ru_access_pairing, with ru_exempt_kept below, keep2_state_agrees
   and the suffix arithmetic (gas_event_pad_append, gas_event_pad_kept_prefix,
   frag_replay_count).
   In the tree already, for one frame f in X against f' in X':
   - keep2_state_agrees and the filtered events, for a run, a block and a
     step: ru45_run, ru45_block, ru45_kept_step.  They ask the padding of all
     events of that run, block or step.
   - the same events of a callee from two agreeing states:
     keep2_invoke_events.
   On whole contexts only: ru_keep_pullback_cases (the state agreement) and
   ru_keep_event_prefix (the filtered events).
   New: the statement at one visit inside the run, the padding only up to a
   state in ok, the prefix pre, and the callee's events after pre. *)
Theorem ru_visit_pullback:
  ^ru_premises ==>
  !fuel' e i u.
    ^ru_target_visit /\ (inst_mem_ranges i u <> [] /\ ~mem_check_exempt f' i u \/ i.inst_opcode = INVOKE) ==>
    ?fuel d v pre.
      ^paired_visit /\
      (i.inst_opcode = INVOKE ==>
       !nm ops args h cs.
         decode_invoke i = SOME (nm,ops) /\ eval_operands ops v = SOME args /\
         lookup_function nm X.ctx_functions = SOME h /\
         setup_callee h args v = SOME cs ==>
         !k n. n <= LENGTH (gas_events_blocks k X h cs) ==>
           ?l. LENGTH pre + n <= LENGTH (gas_events_blocks l X f s) /\
               TAKE (LENGTH pre + n) (gas_events_blocks l X f s) =
                 pre ++ TAKE n (gas_events_blocks k X h cs))
Proof
  strip_tac >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `f' = remove_unused_function_with remove_unused_keep_alloca_op f` by metis_tac[ru45_actual_pass] >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_phi f` by fs[o2PassContractTheory.o1_fn_shape_at_def] >>
  `fn_entry_label f = fn_entry_label f'` by metis_tac[ru_function_entry_label] >>
  `fn_entry_state f' (s with vs_gas_readings := rs)` by fs[fn_entry_state_def] >>
  `(!bb. lookup_block s.vs_current_bb f.fn_blocks = SOME bb ==> ?sp. eval_phis s bb.bb_instructions = OK sp) /\
   (!j z. enters_block f s z /\ active_inst f j z ==> frame_reach X f s j z)` by metis_tac[ru_entry_reach] >>
  qabbrev_tac `es = gas_events_blocks fuel' X f s` >>
  qabbrev_tac `N = LENGTH (FILTER (\e. ~^removed_by e) es)` >>
  `?rs0. gas_event_pad ^removed_by es s.vs_gas_readings rs0 /\ LENGTH rs0 = N` by
    (mp_tac (Q.SPECL [`es`,`s.vs_gas_readings`] (Q.INST [`del` |-> `^removed_by`] ru_full_pad)) >> simp[Abbr`N`]) >>
  qabbrev_tac `s0 = s with vs_gas_readings := rs0` >>
  `fn_entry_state f' s0` by fs[Abbr`s0`,fn_entry_state_def] >>
  `keep2_state_agrees f f' s s0` by simp[Abbr`s0`,keep2_state_lookup,lookup_var_def] >>
  `s0.vs_gas_readings = rs0` by simp[Abbr`s0`] >>
  `gas_events_blocks fuel' X' f' s0 = FILTER (\e. ~^removed_by e) es` by
    (mp_tac (Q.INST [`C` |-> `X`,`D` |-> `X'`,`fn` |-> `f`,`fn'` |-> `f'`,`root` |-> `s`,
        `del` |-> `^removed_by`] ru45_run) >>
     disch_then (qspecl_then [`fuel'`,`s`,`s0`] mp_tac) >>
     impl_tac >- (simp_tac std_ss [BETA_THM] >> gvs[Abbr`es`]) >> simp[Abbr`es`]) >>
  qpat_x_assum `f' = remove_unused_function_with _ _`
    (ASSUME_TAC o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  qabbrev_tac `xs = dftGasFromListTraceDefs$trace_function fuel' X' f' (s with vs_gas_readings := rs)` >>
  qabbrev_tac `ys = dftGasFromListTraceDefs$trace_function fuel' X' f' s0` >>
  `MEM (e,f',i,u) xs /\ FST e = []` by (PairCases_on `e` >> fs[frame_visits_def,MEM_FILTER,Abbr`xs`]) >>
  `?j. j < LENGTH xs /\ EL j xs = (e,f',i,u)` by metis_tac[MEM_EL] >>
  qabbrev_tac `n = LENGTH (trace_gas (TAKE j xs))` >>
  `u.vs_gas_readings = DROP n rs` by
    (mp_tac (Q.INST [`s` |-> `s with vs_gas_readings := rs`,`fuel` |-> `fuel'`,
       `X` |-> `X'`,`f` |-> `f'`,`j` |-> `j`] trace_function_visit_count) >>
     fs[Abbr`n`,Abbr`xs`]) >>
  `gas_prefix (MIN n N) rs = gas_prefix (MIN n N) rs0` by
    (mp_tac (Q.INST [`fuel` |-> `fuel'`] ru_cut_pad) >>
     impl_tac >- (simp_tac std_ss [BETA_THM] >> rpt conj_tac >>
       TRY (first_assum ACCEPT_TAC) >> fs[Abbr`es`,Abbr`N`]) >> simp[]) >>
  `LENGTH (trace_gas ys) = N` by
    (simp[Abbr`ys`,ru_entry_trace] >>
     REWRITE_TAC[dftGasFromListReadingsTheory.trace_gas_lengths,GSYM gas_events_length] >> fs[Abbr`N`]) >>
  `n <= N /\ j < LENGTH ys /\
     TAKE (SUC j) ^(erased ``xs:list_visit list``) =
     TAKE (SUC j) ^(erased ``ys:list_visit list``)` by
    (mp_tac (Q.INST [`xs` |-> `^(erased ``xs:list_visit list``)`,
                     `ys` |-> `^(erased ``ys:list_visit list``)`] ru_cut_visit) >>
     impl_tac >- (conj_tac >-
       (mp_tac (Q.INST [`s` |-> `s with vs_gas_readings := rs`,`ys` |-> `rs0`,
         `n` |-> `MIN n N`,`fuel` |-> `fuel'`,`X` |-> `X'`,`f` |-> `f'`]
          trace_function_cut_replay) >>
        simp[Abbr`xs`,Abbr`ys`,Abbr`s0`] >> metis_tac[]) >>
       PURE_REWRITE_TAC[LENGTH_MAP,GSYM listTheory.MAP_TAKE,erased_gas_count] >>
       simp[Abbr`n`]) >> simp[LENGTH_MAP]) >>
  `LENGTH (trace_gas (TAKE j ys)) = n` by
    (qpat_assum `TAKE (SUC j) _ = _`
       (mp_tac o AP_TERM ``TAKE j : list_visit list -> list_visit list``) >>
     simp[listTheory.TAKE_TAKE_MIN,MIN_DEF] >>
     disch_then (mp_tac o BETA_RULE o AP_TERM ``\vs:list_visit list. LENGTH (FILTER ^gas_visit vs)``) >>
     PURE_REWRITE_TAC[GSYM listTheory.MAP_TAKE,erased_gas_count] >> simp[Abbr`n`]) >>
  `^erase_visit (EL j ys) = (e,f',i,u with vs_gas_readings := [])` by
    (qpat_assum `TAKE (SUC j) _ = _`
      (mp_tac o Q.AP_TERM `EL j : list_visit list -> list_visit`) >>
     simp[EL_TAKE,EL_MAP]) >>
  qabbrev_tac `w = SND (SND (SND (EL j ys)))` >>
  `EL j ys = (e,f',i,w) /\ w with vs_gas_readings := [] = u with vs_gas_readings := []` by
    (qpat_x_assum `^erase_visit (EL j ys) = _` mp_tac >>
     Cases_on `EL j ys` >> rename1 `EL j ys = (a,b)` >> PairCases_on `b` >>
     simp[Abbr`w`]) >>
  `MEM (e,f',i,w) (o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_blocks [] 0 fuel' X' f' s0))` by
    (`MEM (e,f',i,w) ys` by metis_tac[MEM_EL] >>
     `ys = dftGasFromListTraceDefs$trace_blocks [] 0 fuel' X' f' s0` by
       simp[Abbr`ys`,ru_entry_trace] >>
     PairCases_on `e` >> gvs[frame_visits_def,MEM_FILTER]) >>
  `w.vs_gas_readings = DROP n rs0` by
    (mp_tac (Q.INST [`s` |-> `s0`,`fuel` |-> `fuel'`,`X` |-> `X'`,`f` |-> `f'`,`j` |-> `j`] trace_function_visit_count) >>
     fs[Abbr`ys`]) >>
  mp_tac (Q.INST [`C` |-> `X`,`D` |-> `X'`,`fn` |-> `f`,`fn'` |-> `f'`,`root` |-> `s`,
      `del` |-> `^removed_by`] ru_padded_run_visits) >>
  disch_then (qspecl_then [`fuel'`,`s`,`s0`,`0`] mp_tac) >>
  impl_tac >- gvs[markerTheory.Abbrev_def,Abbr`es`] >>
  disch_then (qspecl_then [`e`,`i`,`w`] mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`d`,`v`,`pre`,`extra`] strip_assume_tac) >>
  `LENGTH (FILTER (\e. ~^removed_by e) pre) <= N` by
    (fs[Abbr`N`,Abbr`es`,FILTER_APPEND_DISTRIB] >> decide_tac) >>
  `n = LENGTH (FILTER (\e. ~^removed_by e) pre)` by
    (qpat_assum `w.vs_gas_readings = DROP n rs0` (mp_tac o AP_TERM ``LENGTH : (256 word) list -> num``) >>
     fs[LENGTH_DROP] >> decide_tac) >>
  qexistsl_tac [`fuel'`,`d`,`v`,`pre`] >>
  `w = u with vs_gas_readings := w.vs_gas_readings` by fs[venom_state_component_equality] >>
  `keep2_state_agrees f f' v u` by
    (qpat_assum `keep2_state_agrees f f' v w` mp_tac >>
     qpat_assum `w = u with vs_gas_readings := _` (fn th => ONCE_REWRITE_TAC [th]) >>
     simp[keep2_state_lookup,lookup_var_def]) >>
  `MEM (d,f,i,v) (o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_function fuel' X f s))` by
    simp[ru_entry_trace] >>
  conj_tac >-
    (simp[] >> qexists_tac `fuel'` >> fs[Abbr`es`,TAKE_LENGTH_APPEND]) >>
  rpt strip_tac >>
  qpat_assum `!k. ?l. isPREFIX _ _` (qspec_then `k` strip_assume_tac) >>
  qexists_tac `l` >>
  fs[gas_events_step_def,IS_PREFIX_APPEND] >>
  simp[LENGTH_APPEND,rich_listTheory.TAKE_APPEND2,TAKE_LENGTH_APPEND,listTheory.TAKE_APPEND1]
QED

(* Reader: the guarded exemption clause of ru_access_pairing, at the visit
   ru_visit_pullback gives.  Supplier: NONE.  A named admitted text: nobody
   proves toward it. *)
Theorem ru_exempt_kept:
  ^ru_premises ==>
  !fuel' e i u fuel d v pre.
    ^ru_target_visit /\ ^paired_visit ==>
    inst_mem_ranges i u <> [] /\ ~mem_check_exempt f' i u ==>
    ~mem_check_exempt f i v
Proof
  cheat
QED

(* The output runs on rs, the readings with the deleted ones taken out. *)
Triviality ru_shared_eval:
  MEM i (fn_insts f) /\ MEM i (fn_insts f') /\ keep2_state_agrees f f' v u ==>
  !op. MEM op i.inst_operands ==> eval_operand op v = eval_operand op u
Proof
  strip_tac >> gen_tac >> Cases_on `op` >> simp[eval_operand_def] >> strip_tac >>
  fs[keep2_state_lookup,execution_frame_def] >>
  metis_tac[irSupplyTheory.fn_ir_vars_member,fn_insts_mem_block,operand_var_in_inst_uses]
QED

Triviality ru_callee_pad:
  ^(conjs [closed ``ok:venom_state -> bool``,
     padded_where ``ok:venom_state -> bool`` removed_by ``X:venom_context`` ``f:ir_function`` s rs]) /\
  (!k n. n <= LENGTH (gas_events_blocks k X h cs) ==>
     ?l. LENGTH pre + n <= LENGTH (gas_events_blocks l X f s) /\
         TAKE (LENGTH pre + n) (gas_events_blocks l X f s) =
           pre ++ TAKE n (gas_events_blocks k X h cs)) /\
  (!k. EVERY (\e. ~^removed_by e) (gas_events_blocks k X h cs)) /\
  cs.vs_gas_readings = DROP (LENGTH pre) s.vs_gas_readings /\
  ct.vs_gas_readings = DROP (LENGTH (FILTER (\e. ~^removed_by e) pre)) rs ==>
  ^(padded_where ``ok:venom_state -> bool`` nothing ``X:venom_context``
      ``h:ir_function`` ``cs:venom_state`` ``ct.vs_gas_readings``)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `?l. LENGTH pre + m <= LENGTH (gas_events_blocks l X f s) /\
       TAKE (LENGTH pre + m) (gas_events_blocks l X f s) =
         pre ++ TAKE m (gas_events_blocks fuel X h cs)` by metis_tac[] >>
  `FILTER (\e. ~^removed_by e) (TAKE m (gas_events_blocks fuel X h cs)) =
     TAKE m (gas_events_blocks fuel X h cs)` by
    (simp[FILTER_EQ_ID] >> irule EVERY_TAKE >> fs[]) >>
  qpat_assum `!fuel m u. _ ==> gas_event_pad _ _ _ _`
    (qspecl_then [`l`,`LENGTH pre + m`,`u`] mp_tac) >>
  impl_tac >-
    (fs[FILTER_APPEND_DISTRIB,LENGTH_TAKE_EQ,rich_listTheory.DROP_DROP_T,
        arithmeticTheory.ADD_COMM]) >>
  simp[gas_event_pad_append] >> strip_tac >>
  `EVERY (\e. ~^removed_by e) (TAKE m (gas_events_blocks fuel X h cs))` by
    (irule EVERY_TAKE >> simp[]) >>
  fs[gas_event_pad_kept_prefix]
QED

Theorem ru_access_pairing:
  ^ru_premises ==>
  ^(access_pairing ``ok : venom_state -> bool`` ru_replay
      (callee_paired ``ok : venom_state -> bool`` ru_replay)
      ``s with vs_gas_readings := ^rs``)
Proof
  strip_tac >> rpt gen_tac >> disch_tac >>
  mp_tac ru_visit_pullback >> impl_tac >-
    (fs[] >> conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`fuel'`,`e`,`i`,`u`] mp_tac) >>
  impl_tac >- (simp_tac std_ss [BETA_THM] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`fuel`,`d`,`v`,`pre`] (map_every assume_tac o
    List.concat o map CONJUNCTS o CONJUNCTS)) >>
  `MEM i (fn_insts f) /\ MEM i (fn_insts f')` by
    metis_tac[loadElimFrameVisitsTheory.le_frame_visits_insts] >>
  `!op. MEM op i.inst_operands ==> eval_operand op v = eval_operand op u` by
    metis_tac[ru_shared_eval] >>
  `inst_wf i /\ i.inst_opcode <> DRET` by
    (fs[o2PassContractTheory.o1_fn_shape_at_def,fn_inst_wf_def,dretDesugarDefsTheory.no_dret_def] >>
     metis_tac[fn_insts_mem_block]) >>
  `inst_mem_ranges i u = inst_mem_ranges i v` by
    (mp_tac (Q.INST [`f` |-> `I:operand -> operand`,`s` |-> `v`,`t` |-> `u`]
       o2Keep2AccessTheory.keep2_ranges_map) >>
     simp[inst_mem_ranges_def] >> metis_tac[]) >>
  `u.vs_initial_fmp = v.vs_initial_fmp` by fs[keep2_state_lookup,execution_frame_def] >>
  qexistsl_tac [`fuel`,`d`,`i`,`v`] >>
  conj_tac >- simp[] >>
  conj_tac >-
    (strip_tac >> mp_tac ru_exempt_kept >>
     impl_tac >- (fs[] >> conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`fuel'`,`e`,`i`,`u`,`fuel`,`d`,`v`,`pre`] mp_tac) >>
     fs[] >> impl_tac >- (qexists_tac `k` >> simp[]) >> simp[]) >>
  conj_tac >-
    (qpat_assum `?k. LENGTH pre <= _ /\ _` (qx_choose_then `k` strip_assume_tac) >>
     qexistsl_tac [`k`,`LENGTH pre`] >> simp[]) >>
  rpt strip_tac >> simp[] >>
  `i.inst_operands = Label nm::ops` by
    fs[venomExecSemanticsTheory.decode_invoke_def,AllCaseEqs()] >>
  `eval_operands ops v = eval_operands ops u` by
    (mp_tac (Q.INST [`f` |-> `I:operand -> operand`,`s` |-> `u`,`t` |-> `v`]
      o2RunAssignElimCarryTheory.ae_eval_operands_map) >> simp[] >> disch_then irule >> metis_tac[MEM]) >>
  `R nm` by
    (qpat_assum `fn_calls_within R f` (mp_tac o Q.SPEC `i` o
       SIMP_RULE std_ss [fn_calls_within_def,EVERY_MEM,inst_calls_within_def]) >>
     simp[] >> disch_then (qspecl_then [`nm`,`ops`] mp_tac) >> simp[]) >>
  `R h.fn_name /\ fn_calls_within R h /\ MEM h X.ctx_functions /\ ctx_agree R X X` by
    (fs[ctx_agree_def] >> metis_tac[lookup_function_MEM,ctxLookupAgreeHelpersTheory.lookup_function_selected_name]) >>
  `setup_callee h args (v with vs_gas_readings := u.vs_gas_readings) = SOME ct` by
    (mp_tac (Q.INST [`s'` |-> `v with vs_gas_readings := u.vs_gas_readings`,
       `s` |-> `u`,`g` |-> `h`,`f` |-> `h`] setup_callee_execution_frame) >>
     impl_tac >- fs[keep2_state_lookup,execution_frame_def] >> simp[]) >>
  `?cs. setup_callee h args v = SOME cs /\ ct = cs with vs_gas_readings := u.vs_gas_readings` by
    (qpat_x_assum `setup_callee h args (v with vs_gas_readings := _) = _` mp_tac >>
     Cases_on `setup_callee h args v` >> simp[gasOracleReplayTheory.gas_setup_callee] >> metis_tac[]) >>
  qexists_tac `cs` >> simp[] >>
  `ct.vs_gas_readings = u.vs_gas_readings` by simp[] >>
  `cs.vs_gas_readings = v.vs_gas_readings` by metis_tac[gasOracleReplayTheory.gas_setup_callee_readings] >>
  `!k. EVERY (\e. ~^removed_by e) (gas_events_blocks k X h cs)` by
    (gen_tac >> mp_tac (Q.SPECL [`k`,`X`,`h`,`cs`,`R`] (cj 3 midRu45ScopeTheory.gas_events_closed_scope)) >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  `!k n. n <= LENGTH (gas_events_blocks k X h cs) ==>
     ?l. LENGTH pre + n <= LENGTH (gas_events_blocks l X f s) /\
         TAKE (LENGTH pre + n) (gas_events_blocks l X f s) = pre ++ TAKE n (gas_events_blocks k X h cs)` by
    metis_tac[] >>
  `^(padded_where ``ok:venom_state -> bool`` nothing ``X:venom_context``
      ``h:ir_function`` ``cs:venom_state`` ``ct.vs_gas_readings``)` by
    (mp_tac ru_callee_pad >> impl_tac >-
       (simp_tac std_ss [BETA_THM] >> rpt conj_tac >> fs[]) >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`f` |-> `h`,`s` |-> `cs`,`rs` |-> `ct.vs_gas_readings`,
      `s1` |-> `s2`,`u` |-> `w`,`fn` |-> `fn`,`inst` |-> `inst`] frag_reachable_replay) >>
  impl_tac >- (fs[EVERY_MEM] >> rpt conj_tac >> metis_tac[]) >>
  disch_then (qx_choosel_then [`s1'`,`z`] strip_assume_tac) >>
  qexistsl_tac [`s1'`,`z`] >> simp[] >>
  rename1 `n <= LENGTH (gas_events_blocks k X h cs)` >>
  `?l. LENGTH pre + n <= LENGTH (gas_events_blocks l X f s) /\
       TAKE (LENGTH pre + n) (gas_events_blocks l X f s) =
         pre ++ TAKE n (gas_events_blocks k X h cs)` by metis_tac[] >>
  qexistsl_tac [`l`,`LENGTH pre + n`] >>
  `FILTER (\e. ~^removed_by e) (TAKE n (gas_events_blocks k X h cs)) =
     TAKE n (gas_events_blocks k X h cs)` by
    (simp[FILTER_EQ_ID] >> irule EVERY_TAKE >> fs[]) >>
  fs[FILTER_APPEND_DISTRIB,rich_listTheory.DROP_DROP_T,LENGTH_TAKE_EQ,arithmeticTheory.ADD_COMM]
QED

(* ===== Position 53, CSE ===== *)

fun with_sites premises = conjs (premises @
  [closed ``ok : venom_state -> bool``,
   le_sites_where ``ok : venom_state -> bool`` ``X:venom_context``
     ``f:ir_function`` s]);

val cse_premises = with_sites [``
  fn_pass_step rpolicy (CFP_CSE 20) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ fn_entry_state f ^s /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts f) /\
  EVERY (\h. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts h))
    X.ctx_functions /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f'``];

val cse_exempt = exempt_kept nothing_given ``ok : venom_state -> bool``
  same_readings s;

(* The supplier of cse_access_pairing's last premise. *)
Theorem cse_exempt_kept:
  ^cse_premises ==> ^cse_exempt
Proof
  cheat
QED

Theorem cse_access_pairing:
  ^(conjs [cse_premises, cse_exempt]) ==>
  ^(access_pairing ``ok : venom_state -> bool`` same_readings callee_equal s)
Proof
  cheat
QED

(* ===== The other positions, from 39 to 54 ===== *)

(* No filter: with same_readings, a filter that reads only the readings holds at
   v when it holds at u. *)
val ordinary = access_pairing every same_readings callee_equal s;

fun ordinary_text th = mk_imp (conjs (guard_premises th), ordinary);

(* 39 *)
Triviality visit_frame_reach:
  wf_function f /\ fn_entry_state f s /\
  MEM (e,f,i,u) (frame_visits [] (trace_function fuel X f s)) ==>
  frame_reach X f s i u
Proof
  strip_tac >>
  qabbrev_tac `vs = frame_visits [] (trace_function fuel X f s)` >>
  `vs = frame_visits [] (trace_function fuel X f s)` by simp[Abbr `vs`] >>
  drule_all loadElimFrameVisitsTheory.le_frame_visits_execution >> strip_tac >>
  `!j. j < LENGTH vs ==> ?d k w. EL j vs = (d,f,k,w) /\ active_inst f k w` by
    (rpt strip_tac >>
     qpat_assum `!j. j < LENGTH vs ==> ?e i u bb. _` (qspec_then `j` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qx_choosel_then [`d`,`k`,`w`,`bb`] strip_assume_tac) >>
     qexistsl_tac [`d`,`k`,`w`] >> asm_rewrite_tac[] >>
     simp[active_inst_def] >> qexists_tac `bb` >>
     asm_rewrite_tac[] >> metis_tac[selected_block_mem,venomExecProofsTheory.lookup_block_label]) >>
  `!j. j < LENGTH vs ==> ?d k w. EL j vs = (d,f,k,w) /\ frame_reach X f s k w` by
    (Induct >> strip_tac
     >- (`vs <> []` by (strip_tac >> fs[]) >>
         `?d k w. EL 0 vs = (d,f,k,w) /\ enters_block f s w` by metis_tac[] >>
         `active_inst f k w` by metis_tac[pairTheory.PAIR_EQ] >>
         qexistsl_tac [`d`,`k`,`w`] >> asm_rewrite_tac[] >>
         metis_tac[frame_reach_start]) >>
     `j < LENGTH vs` by decide_tac >>
     `?d k w. EL j vs = (d,f,k,w) /\ frame_reach X f s k w` by metis_tac[] >>
     qpat_assum `!j. j < LENGTH vs ==> ?e i u bb. _` (qspec_then `j` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qx_choosel_then [`d0`,`k0`,`w0`,`bb`] strip_assume_tac) >>
     `k0 = k /\ w0 = w` by metis_tac[pairTheory.PAIR_EQ] >>
     qpat_x_assum `SUC j < LENGTH vs ==> _` mp_tac >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qx_choosel_then [`d1`,`k1`,`w1`,`n`,`post`] strip_assume_tac) >>
     `active_inst f k1 w1` by metis_tac[pairTheory.PAIR_EQ] >>
     qexistsl_tac [`d1`,`k1`,`w1`] >> asm_rewrite_tac[] >>
     metis_tac[frame_reach_next,frame_reach_block]) >>
  qpat_x_assum `MEM _ vs` (strip_assume_tac o PURE_REWRITE_RULE [MEM_EL]) >>
  first_x_assum drule >> metis_tac[pairTheory.PAIR_EQ]
QED

Theorem make_ssa_access_pairing:
  ^(ordinary_text make_ssa_dyn_sep_guard)
Proof
  strip_tac >>
  `make_ssa_precondition f` by
    (irule firstRepeatMakeSsaRetainedTheory.o2_make_ssa_input_precondition >>
     conj_tac >- (qexists_tac `38` >> simp[]) >> metis_tac[]) >>
  drule lowerDloadPtrStaticTheory.fn_pass_step_input_covers_fn >> strip_tac >>
  `make_ssa_current_fn sp f = (f',out.fpo_supply)` by
    gvs[o1PassContractTheory.fn_pass_step_def,
        venomPassDispatcherTheory.execute_configured_fn_pass_def,
        venomPassDispatcherTheory.fn_pass_output_def,AllCaseEqs()] >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ first_block_no_phi f` by
    fs[o2PassContractTheory.o1_fn_shape_at_def] >>
  `wf_function f'` by metis_tac[o1MakeSsaStructuralShapeTheory.make_ssa_current_fn_wf_function] >>
  `fn_entry_state f' s` by
    (fs[fn_entry_state_def] >> metis_tac[o1MakeSsaCfgTheory.make_ssa_current_fn_entry_label]) >>
  `ctx_bisim X X` by simp[simplifyCfgSimToolsTheory.ctx_bisim_refl] >>
  `frame_sim s.vs_labels X X f f'` by
    (irule makeSsaCurrentSimTheory.make_ssa_current_fn_frame_sim >> metis_tac[]) >>
  `frame_sim_rf s.vs_labels X X f f'` by
    (irule makeSsaCurrentFrameRfTheory.make_ssa_current_fn_frame_sim_rf >> metis_tac[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `frame_visits [] (trace_function fuel' X f' s) = frame_visits [] (trace_function fuel' X' f' s)` by
    (irule scfg_frame_trace_ctx_agree >> qexists_tac `R` >> simp[]) >>
  `frame_reach X f' s i u` by metis_tac[visit_frame_reach] >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (`?k v. frame_reach X f s k v /\ mem_corr k v i u /\ call_corr k v i u` by
        fs[frame_sim_def] >>
      `?fuel d. MEM (d,f,k,v) (frame_visits [] (trace_function fuel X f s))` by
        metis_tac[o2HistoryTraceBridgeTheory.frame_reach_trace_function_visit,MEM_EL] >>
      `execution_frame u = execution_frame v` by
        (qpat_assum `call_corr k v i u` mp_tac >>
         PURE_REWRITE_TAC [call_corr_def] >> metis_tac[]) >>
      `!h args. setup_callee h args v = setup_callee h args u` by
        (rpt gen_tac >> irule setup_callee_execution_frame >> metis_tac[]) >>
      qexistsl_tac [`fuel`,`d`,`k`,`v`] >>
      fs[mem_corr_def,call_corr_def,inst_mem_ranges_def,
         source_memory_read_ranges_def,codegenRelTheory.source_memory_write_ranges_def] >>
      rpt strip_tac >> gvs[] >> metis_tac[]) >>
  `?k v. frame_reach X f s k v /\ ~mem_check_exempt f k v /\ mem_corr k v i u` by
    fs[frame_sim_rf_def] >>
  `?fuel d. MEM (d,f,k,v) (frame_visits [] (trace_function fuel X f s))` by
    metis_tac[o2HistoryTraceBridgeTheory.frame_reach_trace_function_visit,MEM_EL] >>
  qexistsl_tac [`fuel`,`d`,`k`,`v`] >> fs[mem_corr_def] >> gvs[]
QED

(* 40 and 51 *)
Theorem phi_elim_access_pairing:
  ^(mk_imp (conjs (filter (not o aconv ``o2_fn_row 39 f``)
      (guard_premises phi_elim_dyn_sep_guard)), ordinary))
Proof
  cheat
QED

(* 41 *)
Theorem sccp_access_pairing:
  ^(ordinary_text sccp_dyn_sep_guard)
Proof
  strip_tac >>
  `sccp_function f = SOME f'` by
    gvs[o1PassContractTheory.fn_pass_step_def,venomPassDispatcherTheory.execute_configured_fn_pass_def,
        venomPassDispatcherTheory.fn_pass_output_def,AllCaseEqs()] >>
  `wf_function f /\ fn_inst_wf f /\ no_dret f` by fs[o2PassContractTheory.o1_fn_shape_at_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `frame_visits [] (trace_function fuel' X f' s) =
   frame_visits [] (trace_function fuel' X' f' s)` by
    (irule scfg_frame_trace_ctx_agree >> qexists_tac `R` >> simp[]) >>
  `MEM (e,f',i,u) (frame_visits [] (trace_function fuel' X f' s))` by metis_tac[] >>
  mp_tac (Q.INST [`g` |-> `f'`,`fuel` |-> `fuel'`] sccp_function_visits_align) >>
  impl_tac >- simp[] >>
  disch_then (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  qpat_x_assum `MEM _ (frame_visits [] (trace_function fuel' X f' s))`
    (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  qpat_x_assum `!n. _ ==> _` (qspec_then `n` mp_tac) >>
  impl_tac >- metis_tac[] >>
  qabbrev_tac `a = EL n (frame_visits [] (trace_function fuel' X f s))` >>
  PairCases_on `a` >>
  qpat_assum `(e,f',i,u) = EL n _`
    (fn th => FULL_SIMP_TAC (srw_ss()) [GSYM th]) >> strip_tac >>
  `MEM (e,f,a4,u) (frame_visits [] (trace_function fuel' X f s))` by metis_tac[MEM_EL] >>
  `MEM a4 (fn_insts f)` by metis_tac[loadElimFrameVisitsTheory.le_frame_visits_insts] >>
  `a4.inst_opcode <> DRET` by fs[dretDesugarDefsTheory.no_dret_def] >>
  mp_tac (Q.INST [`g` |-> `f`,`h` |-> `f'`,`i` |-> `a4`,`j` |-> `i`,
    `s` |-> `u`,`t` |-> `u`,`d` |-> `e`] sccp_aligned_access) >>
  simp_tac std_ss [pairTheory.UNCURRY] >>
  (impl_tac >- (simp_tac std_ss [ASSUME ``f' = sccp_fn f``, ASSUME ``a4.inst_opcode <> DRET``] >>
               qexists_tac `bb` >> gvs[]) >> strip_tac) >>
  `mem_check_exempt f a4 u ==> mem_check_exempt f' i u` by
    (PURE_REWRITE_TAC [mem_check_exempt_def] >> disch_then DISJ_CASES_TAC
     >- (disj1_tac >> irule sccp_revert_forward_transfer >> metis_tac[]) >>
     disj2_tac >>
     mp_tac (Q.INST [`g` |-> `f'`,`s` |-> `u`,`i` |-> `a4`] sccp_decode_read_transfer) >>
     gvs[]) >>
  qexistsl_tac [`fuel'`,`e`,`a4`,`u`] >> simp[] >> metis_tac[]
QED

(* 42 *)
Theorem scfg_access_pairing:
  ^(ordinary_text scfg_dyn_sep_guard)
Proof
  cheat
QED

(* 46 *)
Theorem bo_access_pairing:
  ^(ordinary_text bo_dyn_sep_guard)
Proof
  strip_tac >> drule lowerDloadPtrStaticTheory.fn_pass_step_input_covers_fn >> strip_tac >>
  qpat_x_assum `fn_pass_step _ _ _ _ _ _` (mp_tac o cj 2 o REWRITE_RULE [o1PassContractTheory.fn_pass_step_def]) >>
  simp[venomPassDispatcherTheory.execute_configured_fn_pass_def,
    branchOptDefsTheory.branch_opt_function_supply_def,AllCaseEqs()] >> strip_tac >>
  drule branchOptCorrectnessTheory.bo_supply_blocks_rewrite >> strip_tac >>
  qabbrev_tac `mask = set out.fpo_supply.irs_used_vars DIFF set sp.irs_used_vars` >>
  `DISJOINT mask (set (fn_ir_vars f))` by
    (fs[Abbr `mask`,pred_setTheory.IN_DISJOINT,venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
        venomFnScheduleRunnerTheory.list_subset_def,EVERY_MEM] >>
     gen_tac >> Cases_on `MEM x (fn_ir_vars f)` >> simp[] >> res_tac) >>
  `LIST_REL (bo_block_rewrite f mask) f.fn_blocks f'.fn_blocks` by
    gvs[Abbr `mask`,venomPassDispatcherTheory.fn_pass_output_def] >>
  `fn_entry_label f' = fn_entry_label f` by
    (Cases_on `f.fn_blocks` >> Cases_on `f'.fn_blocks` >>
     gvs[fn_entry_label_def,entry_block_def] >> metis_tac[branchOptProofsTheory.bo_block_rewrite_label]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `frame_visits [] (trace_function fuel' X f' s) = frame_visits [] (trace_function fuel' X' f' s)` by
    (irule scfg_frame_trace_ctx_agree >> qexists_tac `R` >> simp[]) >>
  `?d v. MEM (d,f,i,v) (frame_visits [] (trace_function fuel' X f s)) /\
     state_equiv mask v u /\ (mem_check_exempt f i v ==> mem_check_exempt f' i u)` by
    (drule ssaBoundaryStateTheory.boundary_state_entry >> disch_then (qspec_then `bo_iszero_fact f` assume_tac) >>
     fs[o2PassContractTheory.o1_fn_shape_at_def,dretDesugarDefsTheory.no_dret_def,fn_entry_state_def] >>
     `s with <|vs_current_bb := s.vs_current_bb; vs_inst_idx := 0|> = s` by
       simp[venom_state_component_equality] >>
     `fn_entry_label f' = SOME s.vs_current_bb` by metis_tac[] >>
     `trace_function fuel' X f s = trace_blocks [] 0 fuel' X f s` by
       (simp[dftGasFromListTraceDefsTheory.trace_function_def] >> metis_tac[]) >>
     fs[dftGasFromListTraceDefsTheory.trace_function_def] >>
     mp_tac (BETA_RULE (Q.SPECL [`fuel'`,`X`,`f`,`f'`,`s`,`s`,`mask`,`[]`,`0`,`0`] bo_function_access_visits)) >>
     (impl_tac >- simp[stateEquivPropsTheory.state_equiv_refl,EVERY_MEM] >>
      disch_then (qspecl_then [`e`,`i`,`u`] mp_tac) >>
      fs[inst_mem_ranges_def] >> metis_tac[])) >>
  `MEM i (fn_insts f)` by metis_tac[loadElimFrameVisitsTheory.le_frame_visits_insts] >>
  `!x. MEM (Var x) i.inst_operands ==> x NOTIN mask` by
    (fs[pred_setTheory.IN_DISJOINT] >> metis_tac[irSupplyTheory.fn_ir_vars_member,fn_insts_mem_block,operand_var_in_inst_uses]) >>
  `!op. MEM op i.inst_operands ==> eval_operand op u = eval_operand op v` by
    (rpt strip_tac >> metis_tac[stateEquivProofsTheory.eval_operand_equiv]) >>
  `inst_wf i /\ i.inst_opcode <> DRET` by
    (fs[o2PassContractTheory.o1_fn_shape_at_def,fn_inst_wf_def,dretDesugarDefsTheory.no_dret_def,EVERY_MEM] >>
     metis_tac[fn_insts_mem_block]) >>
  `inst_mem_ranges i u = inst_mem_ranges i v` by
    (mp_tac (Q.INST [`f` |-> `I:operand -> operand`,`s` |-> `v`,`t` |-> `u`] o2Keep2AccessTheory.keep2_ranges_map) >>
     simp[inst_mem_ranges_def] >> metis_tac[]) >>
  `u.vs_initial_fmp = v.vs_initial_fmp /\ v.vs_gas_readings = u.vs_gas_readings` by
    fs[state_equiv_def,execution_equiv_def,execution_frame_def] >>
  qexistsl_tac [`fuel'`,`d`,`i`,`v`] >> simp[] >> conj_tac >- metis_tac[] >>
  rpt strip_tac >> simp[] >>
  `i.inst_operands = Label nm::ops` by fs[venomExecSemanticsTheory.decode_invoke_def,AllCaseEqs()] >>
  `eval_operands ops v = eval_operands ops u` by
    (irule stateEquivProofsTheory.eval_operands_state_equiv >> qexists_tac `mask` >> simp[] >> metis_tac[MEM]) >>
  `setup_callee h args v = setup_callee h args u` by metis_tac[stateEquivProofsTheory.setup_callee_state_equiv] >>
  metis_tac[]
QED

(* 47 *)
Triviality af_touch_identity:
  af_transform_inst dfg vi k = i /\
  (inst_mem_ranges i u <> [] \/ i.inst_opcode = INVOKE) ==> i = k
Proof
  simp[affineFoldingDefsTheory.af_transform_inst_def] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `af_rewrite_inst dfg vi k` >> simp[] >> strip_tac >>
  drule affineFoldingProofsTheory.af_rewrite_inst_cases >>
  strip_tac >> gvs[inst_mem_ranges_def,source_memory_read_ranges_def,
                    codegenRelTheory.source_memory_write_ranges_def]
QED

Theorem af_access_pairing:
  ^(ordinary_text af_dyn_sep_guard)
Proof
  strip_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `f' = af_transform_function f` by
    gvs[o1PassContractTheory.fn_pass_step_def,venomPassDispatcherTheory.execute_configured_fn_pass_def,
        venomPassDispatcherTheory.fn_pass_output_def] >>
  `frame_visits [] (trace_function fuel' X (af_transform_function f) s) =
   frame_visits [] (trace_function fuel' X' (af_transform_function f) s)` by
    (irule scfg_frame_trace_ctx_agree >> qexists_tac `R` >> fs[]) >>
  qpat_x_assum `MEM (e,f',i,u) _` mp_tac >>
  asm_rewrite_tac[] >>
  qpat_assum `frame_visits [] (trace_function fuel' X _ s) = _`
    (fn th => PURE_REWRITE_TAC [GSYM th]) >> strip_tac >>
  mp_tac (Q.INST [`fuel` |-> `fuel'`] af_function_visits_align) >>
  impl_tac >- fs[o2PassContractTheory.o1_fn_shape_at_def] >>
  disch_then (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  qpat_x_assum `MEM _ (frame_visits [] (trace_function fuel' X _ s))`
    (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  qpat_x_assum `!n. _ ==> _` (qspec_then `n` mp_tac) >>
  impl_tac >- metis_tac[] >>
  qabbrev_tac `a = EL n (frame_visits [] (trace_function fuel' X f s))` >>
  PairCases_on `a` >>
  qpat_assum `(e,_,i,u) = EL n _`
    (fn th => FULL_SIMP_TAC (srw_ss()) [GSYM th]) >> strip_tac >>
  qpat_x_assum `a5 = u` SUBST_ALL_TAC >>
  `bb.bb_label = u.vs_current_bb` by metis_tac[lookup_block_label] >>
  mp_tac (Q.SPECL [`f.fn_blocks`, `(af_transform_function f).fn_blocks`,
    `\b t. t.bb_label = b.bb_label /\ LIST_REL (af_inst_image f) b.bb_instructions t.bb_instructions`,
    `u.vs_current_bb`] branchOptCheckProofsTheory.lookup_block_LIST_REL) >>
  simp[affineFoldingProofsTheory.af_transform_blocks] >> strip_tac >>
  `?dfg vi. af_transform_inst dfg vi a4 = i` by
    (fs[LIST_REL_EL_EQN,get_instruction_def,AllCaseEqs()] >>
     qpat_assum `!n. n < LENGTH bb.bb_instructions ==> _`
       (qspec_then `u.vs_inst_idx` mp_tac) >> simp[] >> metis_tac[]) >>
  `i = a4` by metis_tac[af_touch_identity] >>
  `mem_check_exempt f i u ==> mem_check_exempt f' i u` by
    (mp_tac (Q.INST [`i` |-> `a4`,`j` |-> `i`,`u` |-> `u`,`b` |-> `bb`] af_visit_exempt) >>
     simp[o2FmpLoweringHandoffDefsTheory.visit_exempt_def] >>
     fs[o2PassContractTheory.o1_fn_shape_at_def] >>
     metis_tac[]) >>
  `MEM (e,f,i,u) (frame_visits [] (trace_function fuel' X f s))` by metis_tac[MEM_EL] >>
  qexistsl_tac [`fuel'`,`e`,`i`,`u`] >> simp[] >> metis_tac[]
QED

(* 48 *)
Theorem ao_access_pairing:
  ^(ordinary_text ao_dyn_sep_guard)
Proof
  cheat
QED

(* 49.  The visits of a run that fails the first of two merged asserts are
   target-only up to the merged one, and touch no memory. *)
Theorem ac_access_pairing:
  ^(ordinary_text ac_dyn_sep_guard)
Proof
  cheat
QED

(* 52 and 54 *)
Triviality ae_access_visit:
  wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ fn_entry_state f s /\
  EVERY o2_label_positions_ok (fn_insts f) /\ f' = assign_elim_function f /\
  MEM (e,f',i,u) (frame_visits [] (trace_function fuel X f' s)) ==>
  ?d k v bb tb.
    MEM (d,f,k,v) (frame_visits [] (trace_function fuel X f s)) /\
    frame_reach X f s k v /\ ~is_forwardable_assign (phi_used_vars f) k /\
    state_equiv (FDOM (assign_elim_copy f)) v (u with vs_inst_idx := v.vs_inst_idx) /\
    lookup_block v.vs_current_bb f.fn_blocks = SOME bb /\
    lookup_block u.vs_current_bb f'.fn_blocks = SOME tb /\
    get_instruction bb v.vs_inst_idx = SOME k /\ get_instruction tb u.vs_inst_idx = SOME i /\
    DROP u.vs_inst_idx tb.bb_instructions =
      FLAT (MAP (assign_elim_inst (phi_used_vars f) (assign_elim_copies f))
        (DROP v.vs_inst_idx bb.bb_instructions))
Proof
  strip_tac >> qpat_x_assum `f' = _` SUBST_ALL_TAC >>
  `s with <|vs_current_bb := s.vs_current_bb; vs_inst_idx := 0|> = s` by
    fs[fn_entry_state_def,venom_state_component_equality] >>
  qspecl_then [`fuel`,`[]`,`0`,`X`,`f`,`s`,`s`,`s`] mp_tac ae_frame_trace_align >>
  impl_tac >- simp[frame_reach_rules,state_equiv_refl] >>
  disch_then (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] LIST_REL_MEM_IMP)) >>
  disch_then (qspec_then `(e,assign_elim_function f,i,u)` mp_tac) >>
  fs[dftGasFromListTraceDefsTheory.trace_function_def,fn_entry_state_def,pin_entry_label,venom_state_component_equality] >>
  `s with vs_current_bb := s.vs_current_bb = s` by simp[venom_state_component_equality] >>
  impl_tac >- (qpat_x_assum `MEM (e,_,i,u) _` mp_tac >> simp[]) >>
  disch_then (qx_choose_then `z` strip_assume_tac) >>
  PairCases_on `z` >> gvs[MEM_FILTER,ae_deleted_def] >> metis_tac[]
QED

Theorem ae_access_pairing:
  ^(ordinary_text ae_dyn_sep_guard)
Proof
  strip_tac >>
  `f' = assign_elim_function f` by
    gvs[o1PassContractTheory.fn_pass_step_def,venomPassDispatcherTheory.execute_configured_fn_pass_def,
        venomPassDispatcherTheory.fn_pass_output_def] >>
  `wf_function f /\ fn_inst_wf f /\ EVERY o2_label_positions_ok (fn_insts f)` by
    fs[o2PassContractTheory.o1_fn_shape_at_def,fn_shape_ok_at_def,inst_shape_ok_at_def,EVERY_MEM] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `frame_visits [] (trace_function fuel' X f' s) =
   frame_visits [] (trace_function fuel' X' f' s)` by
    (irule scfg_frame_trace_ctx_agree >> qexists_tac `R` >> simp[]) >>
  mp_tac (Q.INST [`fuel` |-> `fuel'`] ae_access_visit) >> impl_tac >- metis_tac[] >>
  disch_then (qx_choosel_then [`d`,`k`,`v`,`bb`,`tb`] strip_assume_tac) >>
  `u.vs_current_bb = v.vs_current_bb /\ execution_frame v = execution_frame u` by
    fs[state_equiv_def,execution_equiv_def,execution_frame_def,venom_state_component_equality] >>
  `u.vs_initial_fmp = v.vs_initial_fmp /\ u.vs_gas_readings = v.vs_gas_readings` by
    fs[execution_frame_def,venom_state_component_equality] >>
  `MEM bb f.fn_blocks /\ bb.bb_label = v.vs_current_bb` by
    metis_tac[lookup_block_MEM,lookup_block_label] >>
  `v.vs_inst_idx < LENGTH bb.bb_instructions /\ EL v.vs_inst_idx bb.bb_instructions = k` by
    fs[get_instruction_def] >>
  `inst_wf k /\ k.inst_opcode <> DRET` by
    (`MEM k bb.bb_instructions` by metis_tac[EL_MEM] >>
     fs[o2PassContractTheory.o1_fn_shape_at_def,fn_inst_wf_def,dretDesugarDefsTheory.no_dret_def,EVERY_MEM] >>
     metis_tac[fn_insts_def,mem_fn_insts_blocks]) >>
  `i = if k.inst_opcode = PHI then k else subst_operands_map (assign_elim_copies f) k` by
    (`DROP v.vs_inst_idx bb.bb_instructions = k::DROP (SUC v.vs_inst_idx) bb.bb_instructions` by
       metis_tac[DROP_CONS_EL] >>
     qpat_x_assum `DROP u.vs_inst_idx _ = _` mp_tac >>
     Cases_on `k.inst_opcode = PHI` >> simp[assign_elim_inst_def] >> strip_tac >>
     metis_tac[get_instruction_drop,optionTheory.SOME_11]) >>
  `i.inst_opcode = k.inst_opcode` by (Cases_on `k.inst_opcode = PHI` >> fs[subst_operands_map_def]) >>
  `k.inst_opcode <> PHI` by
    (strip_tac >> gvs[inst_mem_ranges_def,source_memory_read_ranges_def,source_memory_write_ranges_def]) >>
  `i = k with inst_operands := MAP (subst_op_map (assign_elim_copies f)) k.inst_operands` by
    fs[subst_operands_map_def] >>
  `ssa_form f /\ fn_defs_reach_uses f` by metis_tac[wf_ssa_def,wf_ssa_defs_reach_uses] >>
  qabbrev_tac `opmap = subst_op_map (assign_elim_copies f)` >>
  `!op. MEM op k.inst_operands ==> eval_operand (opmap op) u = eval_operand op v` by
    (rpt strip_tac >>
     `eval_operand (opmap op) v = eval_operand op v` by
       metis_tac[assign_elim_frame_subst_operand,Abbr `opmap`] >>
     `eval_operand (opmap op) v = eval_operand (opmap op) (u with vs_inst_idx := v.vs_inst_idx)` by
       (irule eval_operand_equiv >> qexists_tac `FDOM (assign_elim_copy f)` >>
        simp[] >> metis_tac[assign_elim_frame_subst_operand,Abbr `opmap`]) >>
     pop_assum mp_tac >> Cases_on `opmap op` >> simp[eval_operand_def,lookup_var_def]) >>
  `inst_mem_ranges i u = inst_mem_ranges k v` by
    (mp_tac (Q.INST [`i` |-> `k`,`f` |-> `opmap`,`s` |-> `v`,`t` |-> `u`]
      o2Keep2AccessTheory.keep2_ranges_map) >>
     impl_tac >- simp[Abbr `opmap`,subst_op_map_def] >> simp[inst_mem_ranges_def]) >>
  qexistsl_tac [`fuel'`,`d`,`k`,`v`] >> simp[] >>
  conj_tac >-
    (simp[contextCodegenRelTheory.mem_check_exempt_def] >>
     metis_tac[ae_decode_read_shift,ae_revert_forward_shift]) >>
  rpt strip_tac >>
  `?lbl rest. k.inst_operands = Label lbl::rest` by fs[inst_wf_def] >>
  `nm = lbl /\ ops = MAP opmap rest` by
    fs[venomExecSemanticsTheory.decode_invoke_def,Abbr `opmap`,subst_op_map_def] >>
  `eval_operands (MAP opmap rest) u = eval_operands rest v` by
    (irule o2RunAssignElimCarryTheory.ae_eval_operands_map >> fs[]) >>
  `setup_callee h args v = setup_callee h args u` by (irule setup_callee_execution_frame >> fs[execution_frame_def,venom_state_component_equality]) >>
  fs[venomExecSemanticsTheory.decode_invoke_def] >> metis_tac[]
QED

(* ===== Position 43, MemMerge: the second arm ===== *)

(* Ranges need not be equal there.  Instead every byte that the target visit
   (i,u) of f' touches is touched by some visit in vs, which are f's visits,
   outside the two exemptions.  Which visits those are is left open. *)
fun covered vs = ``
  !off len a.
    MEM (off,len) (inst_mem_ranges i u) /\ off <= a /\ a < off + len ==>
    ?n d k v off' len'.
      n < LENGTH ^vs /\ EL n ^vs = (d,f,k,v) /\ ~mem_check_exempt f k v /\
      v.vs_initial_fmp = u.vs_initial_fmp /\
      MEM (off',len') (inst_mem_ranges k v) /\ off' <= a /\ a < off' + len'``;

(* The arm of the generic lemma: no pass in it. *)
Theorem covered_lowered_mem_fact:
  (^(spill_gap ``u:venom_state``)) /\ ^(covered ``vs : list_visit list``) /\
  (!n d k v. n < LENGTH vs /\ EL n vs = (d,f,k,v) ==>
     lowered_mem_fact eom X f k v) ==>
  lowered_mem_fact eom X' f' i u
Proof
  cheat
QED

(* The covering visits have at least the target visit's readings, so a closed
   filter that holds at u holds at each of them.  A call is paired with a call,
   at equal entries. *)
val visit_cover = ``
  !fuel' e i u.
    ^(target_visit every s) /\ (^touches) ==>
    ?fuel.
      (~mem_check_exempt f' i u ==>
       ^(covered ``
           FILTER (\(d,fn,k,v).
                     LENGTH (u:venom_state).vs_gas_readings <=
                     LENGTH (v:venom_state).vs_gas_readings)
             ^(visits ``fuel:num`` ``X:venom_context`` ``f:ir_function`` s)``)) /\
      (i.inst_opcode = INVOKE ==>
       ?d k v.
         ^source_visit /\
         ^(ap same_readings [``v:venom_state``, ``u:venom_state``]) /\
         ^(same_call callee_equal))``;

(* MemMerge is read by name and premises only: the readings clause is typed,
   not judged. *)
Theorem mm_lowered_visit_cover:
  fn_pass_step rpolicy (CFP_MemMerge F) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ all_reachable f /\
  fn_entry_state f ^s /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
    (fn_insts f) ==>
  ^visit_cover
Proof
  cheat
QED

Theorem visit_initial_fmp:
  wf_function f /\ fn_entry_state f s /\
  MEM (e,f,i,u) ^(visits ``fuel:num`` ``X:venom_context`` ``f:ir_function`` s) ==>
  u.vs_initial_fmp = s.vs_initial_fmp
Proof
  cheat
QED

(* What paired_lowered_row asks, from a cover: access_pairing_carries for the
   passes whose target visits are covered and not matched.  Both runs start at
   s. *)
Theorem visit_cover_carries:
  wf_function f' /\ fn_entry_state f' s /\
  ^(conjs [spill_gap s, closed ``ok : venom_state -> bool``, visit_cover]) ==>
  ^(fact_carried ``ok : venom_state -> bool`` ``ok : venom_state -> bool``
      same_readings s)
Proof
  cheat
QED

(* Readings at a position with no removed events: the filtered source
   row transfers to the target readings at the same function. *)
Triviality kept_where_readings:
  ^(conjs [``ALL_DISTINCT (fn_labels f)``,
      distinct_labels ``X:venom_context``, closed tgt_ok,
      linked (replay ``del:string # num -> bool`` ``X:venom_context``
        ``f:ir_function`` s rs) src_ok tgt_ok,
      padded_where tgt_ok ``del:string # num -> bool`` ``X:venom_context``
        ``f:ir_function`` s rs,
      ``!fuel. EVERY (\e. ~del e) (gas_events_blocks fuel X f s)``,
      lowered_where src_ok ``X:venom_context`` ``f:ir_function`` s]) ==>
  ^(lowered_where tgt_ok ``X:venom_context`` ``f:ir_function``
      ``s with vs_gas_readings := rs``)
Proof
  strip_tac >>
  `!fuel m. EVERY (\e. ~del e) (TAKE m (gas_events_blocks fuel X f s))` by
    (rpt gen_tac >> irule EVERY_TAKE >> simp[]) >>
  `!fuel m. FILTER (\e. ~del e) (TAKE m (gas_events_blocks fuel X f s)) =
            TAKE m (gas_events_blocks fuel X f s)` by simp[FILTER_EQ_ID] >>
  `^(padded_where tgt_ok nothing ``X:venom_context`` ``f:ir_function`` s rs)` by
    (rpt gen_tac >> strip_tac >>
     `gas_event_pad del (TAKE m (gas_events_blocks fuel X f s))
          s.vs_gas_readings rs` by
       (qpat_assum `!fuel m u. _ ==> gas_event_pad del _ _ _`
          (qspecl_then [`fuel`,`m`,`u`] mp_tac) >> fs[]) >>
     mp_tac (Q.INST [`d1` |-> `del:string # num -> bool`, `d2` |-> `\e. F`]
       (Q.ISPECL [`TAKE m (gas_events_blocks fuel X f s)`,
          `s.vs_gas_readings`,`rs:bytes32 list`] gas_event_pad_cong)) >> fs[EVERY_MEM] >>
     metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`ok` |-> `tgt_ok`, `u` |-> `v`] frag_reachable_replay) >>
  simp[] >> impl_tac >- (fs[] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`s2`,`w`] strip_assume_tac) >>
  `src_ok w` by
    (qpat_x_assum `!v u. _ ==> src_ok v` (qspecl_then [`w`,`v`] irule) >>
     simp[] >> metis_tac[]) >>
  `lowered_mem_fact eom X fn inst w` by metis_tac[] >>
  qpat_x_assum `v = w with vs_gas_readings := _`
    (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  asm_rewrite_tac[dftContractGasTheory.lowered_mem_fact_gas_readings]
QED

Triviality mid_lowered_row_where_43:
  ^(where_premises ``43n``) ==> ^(where_row ``43n``)
Proof
  simp[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `(form 42 g).fn_name = g /\ (form 43 g).fn_name = g /\
   callee_first names (MAP (form 42) (ctx_fn_names C)) /\
   callee_first names (MAP (form 43) (ctx_fn_names C)) /\
   callee_first names (MAP (form 56) (ctx_fn_names C))` by simp[] >>
  `lookup_function g (stretch_ctx C form 42 g).ctx_functions = SOME (form 42 g) /\
   lookup_function g (stretch_ctx C form 43 g).ctx_functions = SOME (form 43 g)` by
    (conj_tac >> irule lookup_stretch_self >> simp[]) >>
  `fn_calls_within (\h. list_precedes h g names) (form 42 g) /\
   fn_calls_within (\h. list_precedes h g names) (form 43 g)` by
    (conj_tac >> irule stretch_function_callee_scope >> simp[] >> qexists_tac `C` >> simp[]) >>
  `ctx_agree (\h. list_precedes h g names)
       (stretch_ctx C form 42 g) (stretch_ctx C form 43 g)` by
    (irule stretch_contexts_agree_on_callees >> simp[]) >>
  qpat_x_assum `!q. _ ==> ?observed sp out. _` (qspec_then `43` mp_tac) >>
  simp[] >> strip_tac >>
  `o1_fn_shape_at ShapeO2 (stretch_ctx C form 42 g) (form 42 g) /\
   o2_fn_row_djmp_inv 42 (form 42 g)` by simp[] >>
  `o1_fn_shape_at ShapeO2 (stretch_ctx C form 43 g) (form 43 g) /\
   o2_fn_row_djmp_inv 43 (form 43 g)` by simp[] >>
  `fn_entry_label (form 43 g) = fn_entry_label (form 42 g)` by
    (mp_tac (Q.INST [`p` |-> `43`, `f` |-> `form 42 (g:string)`,
       `f'` |-> `form 43 (g:string)`, `X` |-> `stretch_ctx C form 42 g`]
       mm_cse_entry_label) >> simp[]) >>
  `fn_entry_state (form 43 g) s` by fs[fn_entry_state_def] >>
  `EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
      (stretch_ctx C form 42 g).ctx_functions` by simp[] >>
  `fn_pass_step rpolicy (CFP_MemMerge F) observed sp (form 42 g) out` by
    fs[venomPassScheduleTheory.o2_fn_passes_def] >>
  `mid_fn_rel (\X f u. u = s) (\e. F)
      (stretch_ctx C form 42 g) (stretch_ctx C form 43 g)
        (form 42 g) (form 43 g)` by
    (irule mid_mm43_fixed_filling >> simp[] >>
     conj_tac >- (qexists_tac `names` >> simp[]) >>
     qexistsl_tac [`observed`,`out`,`rpolicy`,`sp`] >> simp[]) >>
  `!fuel. EVERY (\e. ~(FST e = g /\
           ~?i. MEM i (fn_insts (form 43 g)) /\ i.inst_id = SND e))
      (gas_events_blocks fuel (stretch_ctx C form 42 g) (form 42 g) s)` by
    (mp_tac (Q.INST [`p` |-> `43`, `Guard` |-> `\(X:venom_context) (f:ir_function) (u:venom_state). u = s`]
      mid_input_events_kept) >> simp[CONJ_COMM]) >>
  `wf_function (form 42 g) /\ wf_function (form 43 g)` by
    fs[o2PassContractTheory.o1_fn_shape_at_def] >>
  `wf_ssa (form 42 g) /\ all_reachable (form 42 g)` by
    fs[o2_fn_row_djmp_inv_def,o2_fn_row_def] >>
  `ALL_DISTINCT (fn_labels (form 42 g))` by fs[wf_function_def] >>
  `^(at_form (lowered_where tgt_ok) ``42n`` ``s with vs_gas_readings := rs``)` by
    (mp_tac (Q.INST [`f` |-> `form 42 (g:string)`,
       `X` |-> `stretch_ctx C form 42 g`,
       `del` |-> `\e. FST e = g /\
          ~?i. MEM i (fn_insts (form 43 g)) /\ i.inst_id = SND e`]
       kept_where_readings) >> fs[CONJ_COMM] >> metis_tac[]) >>
  `fn_entry_state (form 42 g) (s with vs_gas_readings := rs) /\
   fn_entry_state (form 43 g) (s with vs_gas_readings := rs)` by
    fs[fn_entry_state_def] >>
  mp_tac (Q.INST [`f` |-> `form 42 (g:string)`, `f'` |-> `form 43 (g:string)`,
    `X` |-> `stretch_ctx C form 42 g`, `X'` |-> `stretch_ctx C form 43 g`,
    `s` |-> `s with vs_gas_readings := rs`,
    `R` |-> `\h. list_precedes h (g:string) names`] mm_lowered_visit_cover) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`f` |-> `form 42 (g:string)`, `f'` |-> `form 43 (g:string)`,
    `X` |-> `stretch_ctx C form 42 g`, `X'` |-> `stretch_ctx C form 43 g`,
    `s` |-> `s with vs_gas_readings := rs`, `ok` |-> `tgt_ok`] visit_cover_carries) >>
  impl_tac >- (fs[] >> conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `!v u. v.vs_gas_readings = u.vs_gas_readings /\ tgt_ok u ==> tgt_ok v` by
    (rpt strip_tac >> qpat_assum `!v u. tgt_ok u /\ _ ==> tgt_ok v`
        (qspecl_then [`v`,`u`] mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`f` |-> `form 42 (g:string)`, `f'` |-> `form 43 (g:string)`,
    `X` |-> `stretch_ctx C form 42 g`, `X'` |-> `stretch_ctx C form 43 g`,
    `s` |-> `s with vs_gas_readings := rs`, `s'` |-> `s with vs_gas_readings := rs`,
    `src_ok` |-> `tgt_ok`, `E` |-> `\v u. v.vs_gas_readings = u.vs_gas_readings`,
    `R` |-> `\h. list_precedes h (g:string) names`] paired_lowered_row) >>
  impl_tac >- (fs[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]
QED

(* The stretch supplies the same entry geometry and callee scope on
   both sides of each middle pass. *)
Triviality mid_where_forms:
  ^(conjs [forms ``p - 1n`` ``p:num``,
    ``39 <= p /\ p <= 55 /\ fn_entry_state (^form (p - 1) g) s``]) ==>
  ?observed sp out.
    fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
      (form (p - 1) g) out /\
    out.fpo_function = form p g /\
    (MEM p [39;48] ==> ir_supply_inst_ok sp) /\
    (form (p - 1) g).fn_name = g /\
    lookup_function g (stretch_ctx C form (p - 1) g).ctx_functions =
      SOME (form (p - 1) g) /\
    lookup_function g (stretch_ctx C form p g).ctx_functions =
      SOME (form p g) /\
    fn_calls_within (\h. list_precedes h g names) (form (p - 1) g) /\
    fn_calls_within (\h. list_precedes h g names) (form p g) /\
    ctx_agree (\h. list_precedes h g names) (stretch_ctx C form (p - 1) g)
      (stretch_ctx C form p g) /\
    fn_entry_state (form p g) s /\
    wf_function (form (p - 1) g) /\ wf_function (form p g) /\
    ALL_DISTINCT (fn_labels (form (p - 1) g)) /\
    o1_fn_shape_at ShapeO2 (stretch_ctx C form (p - 1) g) (form (p - 1) g) /\
    o2_fn_row_djmp_inv (p - 1) (form (p - 1) g) /\
    EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
      (stretch_ctx C form (p - 1) g).ctx_functions
Proof
  strip_tac >>
  `37 <= p - 1 /\ p - 1 < p /\ p - 1 <= p /\
   37 <= p /\ p <= 56 /\ p - 1 <= 56` by decide_tac >>
  `(form (p - 1) g).fn_name = g /\ (form p g).fn_name = g /\
    callee_first names (MAP (form (p - 1)) (ctx_fn_names C)) /\
    callee_first names (MAP (form p) (ctx_fn_names C)) /\
    callee_first names (MAP (form 56) (ctx_fn_names C))` by simp[] >>
  `o1_fn_shape_at ShapeO2 (stretch_ctx C form (p - 1) g) (form (p - 1) g) /\
    o1_fn_shape_at ShapeO2 (stretch_ctx C form p g) (form p g) /\
    o2_fn_row_djmp_inv (p - 1) (form (p - 1) g)` by simp[] >>
  `fn_entry_label (form (p - 1) g) = SOME g /\
   fn_entry_label (form p g) = SOME g /\
   wf_function (form (p - 1) g) /\ wf_function (form p g)` by
     fs[o2PassContractTheory.o1_fn_shape_at_def,fn_shape_ok_at_def] >>
  `fn_entry_state (form p g) s` by fs[fn_entry_state_def] >>
  `ALL_DISTINCT (fn_labels (form (p - 1) g))` by fs[wf_function_def] >>
  `fn_calls_within (\h. list_precedes h g names) (form (p - 1) g) /\
   fn_calls_within (\h. list_precedes h g names) (form p g)` by
    (conj_tac >> irule stretch_function_callee_scope >> simp[] >>
     qexists_tac `C` >> simp[]) >>
  `ctx_agree (\h. list_precedes h g names) (stretch_ctx C form (p - 1) g)
       (stretch_ctx C form p g)` by
    (irule stretch_contexts_agree_on_callees >> simp[]) >>
  `lookup_function g (stretch_ctx C form (p - 1) g).ctx_functions =
      SOME (form (p - 1) g) /\
    lookup_function g (stretch_ctx C form p g).ctx_functions = SOME (form p g)` by
    (conj_tac >> irule lookup_stretch_self >> simp[]) >>
  qpat_assum `!q. _ ==> ?observed sp out. _` (qspec_then `p` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`observed`,`sp`,`out`] strip_assume_tac) >>
  qexistsl_tac [`observed`,`sp`,`out`] >> fs[] >> first_assum ACCEPT_TAC
QED

Triviality ordinary_pairing_carries:
  ^(conjs [closed tgt_ok, ordinary]) ==>
  ^(fact_carried tgt_ok tgt_ok same_readings s)
Proof
  strip_tac >>
  mp_tac (Q.INST [`src_ok` |-> `tgt_ok`, `s'` |-> `s:venom_state`,
                  `E` |-> `\v u. v.vs_gas_readings = u.vs_gas_readings`]
      access_pairing_carries) >>
  impl_tac >- (simp_tac std_ss [BETA_THM] >> conj_tac
    >- (rpt strip_tac >> qpat_assum `!v u. tgt_ok u /\ _ ==> tgt_ok v`
          (qspecl_then [`v`,`u`] mp_tac) >> simp[]) >>
    rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
    qpat_assum `!fuel' e i u. _ ==> ?fuel d k v. _`
      (qspecl_then [`fuel'`,`e`,`i`,`u`] mp_tac) >>
    simp[] >> disch_then (qx_choosel_then [`fuel`,`d`,`k`,`v`] strip_assume_tac) >>
    qexistsl_tac [`fuel`,`d`,`k`,`v`] >> simp[] >>
    rpt strip_tac >> fs[] >>
    rpt strip_tac >> qexistsl_tac [`s2`,`w`] >>
    asm_rewrite_tac[] >> simp[venom_state_component_equality]) >>
  simp[]
QED

Triviality mid_lowered_row_where_ordinary:
  MEM p [39;40;41;42;46;47;48;49;51;52;54] /\
  ^(where_premises ``p:num``) ==> ^(where_row ``p:num``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac mid_where_forms >> impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`observed`,`sp`,`out`]
    (map_every assume_tac o CONJUNCTS)) >>
  `mid_fn_rel (\X f u. u = s) (\e. F)
      (stretch_ctx C form (p - 1) g) (stretch_ctx C form p g)
      (form (p - 1) g) (form p g)` by
    (qpat_assum `MEM p [39;40;41;42;46;47;48;49;51;52;54]`
       (strip_assume_tac o REWRITE_RULE [MEM]) >>
     gvs[venomPassScheduleTheory.o2_fn_passes_def] >>
     fs[o2_fn_row_djmp_inv_def,o2_fn_row_def]
     >- (mp_tac (Q.INST [`Guard` |-> `\(X:venom_context) (f:ir_function) (u:venom_state). u = s`]
         mid_ssa39_fixed_filling) >> simp[o2_fn_row_djmp_inv_def,o2_fn_row_def] >>
         qpat_assum `!q. _ ==> o1_fn_shape_at ShapeO2 _ _ /\ _`
           (qspec_then `38` mp_tac) >> simp[] >> strip_tac >>
         disch_then (fn th => first_assum (ACCEPT_TAC o MP th)))
     >- (mp_tac (Q.INST [`Guard` |-> `\(X:venom_context) (f:ir_function) (u:venom_state). u = s`, `p` |-> `40`, `q` |-> `39`] mid_phi_fixed_filling) >> simp[o2_fn_row_djmp_inv_def,o2_fn_row_def])
     >- (mp_tac (Q.INST [`Guard` |-> `\(X:venom_context) (f:ir_function) (u:venom_state). u = s`] mid_sccp41_fixed_filling) >> simp[o2_fn_row_djmp_inv_def,o2_fn_row_def])
     >- (mp_tac (Q.INST [`Guard` |-> `\(X:venom_context) (f:ir_function) (u:venom_state). u = s`] mid_scfg42_fixed_filling) >> simp[o2_fn_row_djmp_inv_def,o2_fn_row_def])
     >- (mp_tac (Q.INST [`Guard` |-> `\(X:venom_context) (f:ir_function) (u:venom_state). u = s`] mid_bo46_fixed_filling) >> simp[o2_fn_row_djmp_inv_def,o2_fn_row_def])
     >- (mp_tac (Q.INST [`Guard` |-> `\(X:venom_context) (f:ir_function) (u:venom_state). u = s`] mid_af47_fixed_filling) >> simp[o2_fn_row_djmp_inv_def,o2_fn_row_def])
     >- (mp_tac (Q.INST [`Guard` |-> `\(X:venom_context) (f:ir_function) (u:venom_state). u = s`] mid_ao48_fixed_filling) >> simp[o2_fn_row_djmp_inv_def,o2_fn_row_def])
     >- (mp_tac (Q.INST [`Guard` |-> `\(X:venom_context) (f:ir_function) (u:venom_state). u = s`] mid_ac49_fixed_filling) >> simp[o2_fn_row_djmp_inv_def,o2_fn_row_def])
     >- (mp_tac (Q.INST [`Guard` |-> `\(X:venom_context) (f:ir_function) (u:venom_state). u = s`, `p` |-> `51`, `q` |-> `50`] mid_phi_fixed_filling) >> simp[o2_fn_row_djmp_inv_def,o2_fn_row_def])
     >- (mp_tac (Q.INST [`Guard` |-> `\(X:venom_context) (f:ir_function) (u:venom_state). u = s`, `p` |-> `52`, `q` |-> `51`] mid_ae_fixed_filling) >> simp[o2_fn_row_djmp_inv_def,o2_fn_row_def])
     >- (mp_tac (Q.INST [`Guard` |-> `\(X:venom_context) (f:ir_function) (u:venom_state). u = s`, `p` |-> `54`, `q` |-> `53`] mid_ae_fixed_filling) >> simp[o2_fn_row_djmp_inv_def,o2_fn_row_def])) >>
  `!fuel. EVERY (\e. ~^removed_at e) ^(events src_X src_f s)` by
    (mp_tac (Q.INST [`Guard` |-> `\(X:venom_context) (f:ir_function) (u:venom_state). u = s`]
       mid_input_events_kept) >> simp[CONJ_COMM]) >>
  `^(at_form (lowered_where tgt_ok) ``p - 1n`` ``s with vs_gas_readings := rs``)` by
    (mp_tac (Q.INST [`f` |-> `form (p - 1) (g:string)`,
       `X` |-> `stretch_ctx C form (p - 1) g`, `del` |-> `\e. FST e = g /\ ~?i. MEM i (fn_insts (form (p:num) g)) /\ i.inst_id = SND e`]
       kept_where_readings) >>
     simp_tac std_ss [BETA_THM] >> impl_tac >-
       (RULE_ASSUM_TAC (SIMP_RULE std_ss [BETA_THM,CONJ_COMM]) >>
        simp_tac std_ss [BETA_THM,CONJ_COMM] >> rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  `fn_entry_state (^src_f) (s with vs_gas_readings := rs) /\
   fn_entry_state (form p g) (s with vs_gas_readings := rs)` by fs[fn_entry_state_def] >>
  `^(subst [``f:ir_function`` |-> src_f,
             ``f':ir_function`` |-> ``^form p g``,
             ``X:venom_context`` |-> src_X,
             ``X':venom_context`` |-> ``stretch_ctx C ^form p g``,
             s |-> ``s with vs_gas_readings := rs``] ordinary)` by
    (qpat_assum `MEM p [39;40;41;42;46;47;48;49;51;52;54]`
      (strip_assume_tac o REWRITE_RULE [MEM]) >>
     gvs[venomPassScheduleTheory.o2_fn_passes_def] >>
     fs[o2_fn_row_djmp_inv_def,o2_fn_row_def]
     >- (mp_tac (Q.INST [`f` |-> `form 38 (g:string)`, `f'` |-> `form 39 (g:string)`,
         `X` |-> `stretch_ctx C form 38 g`, `X'` |-> `stretch_ctx C form 39 g`,
         `s` |-> `s with vs_gas_readings := rs`, `R` |-> `\h. list_precedes h (g:string) names`]
         make_ssa_access_pairing) >> simp[o2_fn_row_def] >>
         qpat_assum `!q. _ ==> o1_fn_shape_at ShapeO2 _ _ /\ _`
           (qspec_then `38` mp_tac) >> simp[] >> strip_tac >>
         disch_then (fn th => first_assum (ACCEPT_TAC o MP th)))
     >- (mp_tac (Q.INST [`f` |-> `form 39 (g:string)`, `f'` |-> `form 40 (g:string)`,
         `X` |-> `stretch_ctx C form 39 g`, `X'` |-> `stretch_ctx C form 40 g`,
         `s` |-> `s with vs_gas_readings := rs`, `R` |-> `\h. list_precedes h (g:string) names`]
         phi_elim_access_pairing) >> simp[])
     >- (mp_tac (Q.INST [`f` |-> `form 40 (g:string)`, `f'` |-> `form 41 (g:string)`,
         `X` |-> `stretch_ctx C form 40 g`, `X'` |-> `stretch_ctx C form 41 g`,
         `s` |-> `s with vs_gas_readings := rs`, `R` |-> `\h. list_precedes h (g:string) names`]
         sccp_access_pairing) >> simp[])
     >- (mp_tac (Q.INST [`f` |-> `form 41 (g:string)`, `f'` |-> `form 42 (g:string)`,
         `X` |-> `stretch_ctx C form 41 g`, `X'` |-> `stretch_ctx C form 42 g`,
         `s` |-> `s with vs_gas_readings := rs`, `R` |-> `\h. list_precedes h (g:string) names`]
         scfg_access_pairing) >> simp[])
     >- (mp_tac (Q.INST [`f` |-> `form 45 (g:string)`, `f'` |-> `form 46 (g:string)`,
         `X` |-> `stretch_ctx C form 45 g`, `X'` |-> `stretch_ctx C form 46 g`,
         `s` |-> `s with vs_gas_readings := rs`, `R` |-> `\h. list_precedes h (g:string) names`]
         bo_access_pairing) >> simp[])
     >- (mp_tac (Q.INST [`f` |-> `form 46 (g:string)`, `f'` |-> `form 47 (g:string)`,
         `X` |-> `stretch_ctx C form 46 g`, `X'` |-> `stretch_ctx C form 47 g`,
         `s` |-> `s with vs_gas_readings := rs`, `R` |-> `\h. list_precedes h (g:string) names`]
         af_access_pairing) >> simp[])
     >- (mp_tac (Q.INST [`f` |-> `form 47 (g:string)`, `f'` |-> `form 48 (g:string)`,
         `X` |-> `stretch_ctx C form 47 g`, `X'` |-> `stretch_ctx C form 48 g`,
         `s` |-> `s with vs_gas_readings := rs`, `R` |-> `\h. list_precedes h (g:string) names`]
         ao_access_pairing) >> simp[])
     >- (mp_tac (Q.INST [`f` |-> `form 48 (g:string)`, `f'` |-> `form 49 (g:string)`,
         `X` |-> `stretch_ctx C form 48 g`, `X'` |-> `stretch_ctx C form 49 g`,
         `s` |-> `s with vs_gas_readings := rs`, `R` |-> `\h. list_precedes h (g:string) names`]
         ac_access_pairing) >> simp[])
     >- (mp_tac (Q.INST [`f` |-> `form 50 (g:string)`, `f'` |-> `form 51 (g:string)`,
         `X` |-> `stretch_ctx C form 50 g`, `X'` |-> `stretch_ctx C form 51 g`,
         `s` |-> `s with vs_gas_readings := rs`, `R` |-> `\h. list_precedes h (g:string) names`]
         phi_elim_access_pairing) >> simp[])
     >- (mp_tac (Q.INST [`f` |-> `form 51 (g:string)`, `f'` |-> `form 52 (g:string)`,
         `X` |-> `stretch_ctx C form 51 g`, `X'` |-> `stretch_ctx C form 52 g`,
         `s` |-> `s with vs_gas_readings := rs`, `R` |-> `\h. list_precedes h (g:string) names`]
         ae_access_pairing) >> simp[])
     >- (mp_tac (Q.INST [`f` |-> `form 53 (g:string)`, `f'` |-> `form 54 (g:string)`,
         `X` |-> `stretch_ctx C form 53 g`, `X'` |-> `stretch_ctx C form 54 g`,
         `s` |-> `s with vs_gas_readings := rs`, `R` |-> `\h. list_precedes h (g:string) names`]
         ae_access_pairing) >> simp[])) >>
  mp_tac (Q.INST [`f` |-> `form (p - 1) (g:string)`, `f'` |-> `form (p:num) (g:string)`,
    `X` |-> `stretch_ctx C form (p - 1) g`, `X'` |-> `stretch_ctx C form p g`,
    `s` |-> `s with vs_gas_readings := rs`] ordinary_pairing_carries) >>
  impl_tac >- (conj_tac
    >- (qpat_assum `!v u. _ ==> tgt_ok v` mp_tac >> simp[CONJ_COMM])
    >> qpat_assum `!fuel' e i u. _ ==> ?fuel d k v. _` mp_tac >>
       simp[CONJ_COMM]) >> strip_tac >>
  `!v u. v.vs_gas_readings = u.vs_gas_readings /\ tgt_ok u ==> tgt_ok v` by
    (rpt strip_tac >> qpat_assum `!v u. tgt_ok u /\ _ ==> tgt_ok v`
        (qspecl_then [`v`,`u`] mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`f` |-> `form (p - 1) (g:string)`, `f'` |-> `form (p:num) (g:string)`,
    `X` |-> `stretch_ctx C form (p - 1) g`, `X'` |-> `stretch_ctx C form p g`,
    `s` |-> `s with vs_gas_readings := rs`, `s'` |-> `s with vs_gas_readings := rs`,
    `src_ok` |-> `tgt_ok`, `E` |-> `\v u. v.vs_gas_readings = u.vs_gas_readings`,
    `R` |-> `\h. list_precedes h (g:string) names`] paired_lowered_row) >>
  impl_tac >- (RULE_ASSUM_TAC (SIMP_RULE std_ss [BETA_THM,CONJ_COMM]) >>
    asm_simp_tac std_ss [BETA_THM,CONJ_COMM] >>
    rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]
QED

Triviality mid_lowered_row_where_ru:
  MEM p [45;50;55] /\ ^(where_premises ``p:num``) ==> ^(where_row ``p:num``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac mid_where_forms >> impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`observed`,`sp`,`out`]
    (map_every assume_tac o CONJUNCTS)) >>
  `EL (p - 1) o2_fn_passes = CFP_Simple VP_RemoveUnusedVariables /\
   wf_ssa (^src_f) /\ EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (^src_f))` by
    (qpat_assum `MEM p [45;50;55]` (strip_assume_tac o REWRITE_RULE [MEM]) >>
     gvs[venomPassScheduleTheory.o2_fn_passes_def,o2_fn_row_djmp_inv_def,o2_fn_row_def]) >>
  `fn_pass_step rpolicy (CFP_Simple VP_RemoveUnusedVariables) observed sp
      (form (p - 1) g) out` by fs[] >>
  `MEM (^src_f) (^src_X).ctx_functions` by metis_tac[lookup_function_MEM] >>
  `~list_precedes (^src_f).fn_name g names` by simp[o1LowerDloadStackFunctionsTheory.ld_list_precedes_irrefl] >>
  `fn_entry_state (form p g) (s with vs_gas_readings := rs)` by fs[fn_entry_state_def] >>
  mp_tac (Q.INST [`f` |-> `form (p - 1) (g:string)`, `f'` |-> `form (p:num) (g:string)`,
    `X` |-> `stretch_ctx C form (p - 1) g`, `X'` |-> `stretch_ctx C form p g`,
    `R` |-> `\h. list_precedes h (g:string) names`, `ok` |-> `tgt_ok`]
    ru_access_pairing) >>
  impl_tac >- (RULE_ASSUM_TAC (SIMP_RULE std_ss [BETA_THM,CONJ_COMM]) >>
    asm_simp_tac std_ss [BETA_THM,CONJ_COMM] >>
    rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  mp_tac (Q.INST [`f` |-> `form (p - 1) (g:string)`, `f'` |-> `form (p:num) (g:string)`,
    `X` |-> `stretch_ctx C form (p - 1) g`, `X'` |-> `stretch_ctx C form p g`,
    `s'` |-> `s with vs_gas_readings := rs`,
    `E` |-> `^(replay removed_at src_X src_f s rs)`]
      access_pairing_carries) >>
  impl_tac >- (conj_tac
    >- (qpat_assum `!v u. _ ==> src_ok v` mp_tac >> simp[CONJ_COMM])
    >> qpat_assum `!fuel' e i u. _ ==> ?fuel d k v. _` mp_tac >>
       simp[CONJ_COMM]) >> strip_tac >>
  mp_tac (Q.INST [`f` |-> `form (p - 1) (g:string)`, `f'` |-> `form (p:num) (g:string)`,
    `X` |-> `stretch_ctx C form (p - 1) g`, `X'` |-> `stretch_ctx C form p g`,
    `s'` |-> `s with vs_gas_readings := rs`, `R` |-> `\h. list_precedes h (g:string) names`,
    `E` |-> `^(replay removed_at src_X src_f s rs)`]
      paired_lowered_row) >>
  impl_tac >- (RULE_ASSUM_TAC (SIMP_RULE std_ss [BETA_THM,CONJ_COMM]) >>
    asm_simp_tac std_ss [BETA_THM,CONJ_COMM] >>
    rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]
QED

(* A closed target filter contains the state at the shorter kept-event
   count. Linking that state back makes the cut's kept-prefix fact usable. *)
Triviality cut_kept_replay:
  ^(conjs [closed tgt_ok,
      linked (replay ``del:string # num -> bool`` ``X:venom_context``
        ``f:ir_function`` s rs) src_ok tgt_ok,
      padded_where tgt_ok ``del:string # num -> bool`` ``X:venom_context``
        ``f:ir_function`` s rs,
      ``!fuel m v. m <= LENGTH (gas_events_blocks fuel X f s) /\
         v.vs_gas_readings = DROP m s.vs_gas_readings /\ src_ok v ==>
         EVERY (\e. ~del e) (TAKE m (gas_events_blocks fuel X f s))``]) ==>
  ^(conjs [linked (replay nothing ``X:venom_context``
      ``f:ir_function`` s rs) src_ok tgt_ok,
      padded_where tgt_ok nothing ``X:venom_context`` ``f:ir_function`` s rs])
Proof
  strip_tac >>
  `!fuel m u. tgt_ok u /\ m <= LENGTH (gas_events_blocks fuel X f s) /\
       u.vs_gas_readings = DROP m rs ==>
       EVERY (\e. ~del e) (TAKE m (gas_events_blocks fuel X f s))` by
    (rpt gen_tac >> strip_tac >>
     qabbrev_tac `n = LENGTH (FILTER (\e. ~del e)
       (TAKE m (gas_events_blocks fuel X f s)))` >>
     `n <= m` by (simp[Abbr `n`,LENGTH_TAKE_EQ] >>
       metis_tac[rich_listTheory.LENGTH_FILTER_LEQ,LENGTH_TAKE_EQ]) >>
     `tgt_ok (u with vs_gas_readings := DROP n rs)` by
       (qpat_assum `!v u. _ ==> tgt_ok v`
         (qspecl_then [`u with vs_gas_readings := DROP n rs`,`u`] irule) >>
        simp[LENGTH_DROP] >> decide_tac) >>
     `src_ok (s with vs_gas_readings := DROP m s.vs_gas_readings)` by
       (qpat_assum `!v u. _ ==> src_ok v`
          (qspecl_then [`s with vs_gas_readings := DROP m s.vs_gas_readings`,
                       `u with vs_gas_readings := DROP n rs`] mp_tac) >>
        impl_tac >- (simp[] >> qexistsl_tac [`fuel`,`m`] >> simp[Abbr `n`]) >>
        simp[]) >>
     qpat_assum `!fuel m v. _ ==> EVERY _ _`
       (qspecl_then [`fuel`,`m`,`s with vs_gas_readings := DROP m s.vs_gas_readings`]
          mp_tac) >> simp[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> fs[LENGTH_TAKE_EQ] >>
      `EVERY (\e. ~del e) (TAKE m (gas_events_blocks fuel X f s))` by
        (qpat_assum `!fuel m u. _ ==> EVERY _ _`
           (qspecl_then [`fuel`,`m`,`u`] mp_tac) >> simp[]) >>
      `FILTER (\e. ~del e) (TAKE m (gas_events_blocks fuel X f s)) =
         TAKE m (gas_events_blocks fuel X f s)` by simp[FILTER_EQ_ID] >>
      qpat_assum `!v u. _ ==> src_ok v` (qspecl_then [`v`,`u`] mp_tac) >>
      impl_tac >- (simp[] >> qexistsl_tac [`fuel`,`m`] >>
         simp[FILTER_EQ_ID,LENGTH_TAKE_EQ]) >> simp[]) >>
  rpt gen_tac >> strip_tac >> fs[LENGTH_TAKE_EQ] >>
  `EVERY (\e. ~del e) (TAKE m (gas_events_blocks fuel X f s))` by
    (qpat_assum `!fuel m u. _ ==> EVERY _ _`
       (qspecl_then [`fuel`,`m`,`u`] mp_tac) >> simp[]) >>
  `FILTER (\e. ~del e) (TAKE m (gas_events_blocks fuel X f s)) =
     TAKE m (gas_events_blocks fuel X f s)` by simp[FILTER_EQ_ID] >>
  `gas_event_pad del (TAKE m (gas_events_blocks fuel X f s)) s.vs_gas_readings rs` by
    (qpat_assum `!fuel m u. _ ==> gas_event_pad del _ _ _`
       (qspecl_then [`fuel`,`m`,`u`] mp_tac) >>
     simp[FILTER_EQ_ID,LENGTH_TAKE_EQ]) >>
  mp_tac (Q.INST [`d1` |-> `del:string # num -> bool`, `d2` |-> `\e. F`]
       (Q.ISPECL [`TAKE m (gas_events_blocks fuel X f s)`,
          `s.vs_gas_readings`,`rs:bytes32 list`] gas_event_pad_cong)) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Triviality mid_lowered_row_where_53:
  ^(where_premises ``53n``) ==> ^(where_row ``53n``)
Proof
  simp[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`p` |-> `53`] mid_where_forms) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`observed`,`sp`,`out`]
    (map_every assume_tac o CONJUNCTS)) >>
  `fn_pass_step rpolicy (CFP_CSE 20) observed sp (form 52 g) out /\
   wf_ssa (form 52 g) /\ EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (form 52 g))` by
    fs[venomPassScheduleTheory.o2_fn_passes_def,o2_fn_row_djmp_inv_def,o2_fn_row_def] >>
  mp_tac cse_cut_input_events_kept >> impl_tac >- (simp[] >> metis_tac[]) >>
  strip_tac >>
  mp_tac (Q.INST [`X` |-> `stretch_ctx C form 52 g`, `f` |-> `form 52 (g:string)`,
      `del` |-> `\e. FST e = g /\ ~?i. MEM i (fn_insts (form 53 g)) /\ i.inst_id = SND e`]
      cut_kept_replay) >>
  impl_tac >- (fs[CONJ_COMM] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `^(at_form (lowered_where tgt_ok) ``52n`` ``s with vs_gas_readings := rs``)` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`X` |-> `stretch_ctx C form 52 g`, `f` |-> `form 52 (g:string)`,
       `ok` |-> `tgt_ok`, `u` |-> `v`] frag_reachable_replay) >>
     simp[] >> impl_tac >- (fs[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qx_choosel_then [`s2`,`w`] strip_assume_tac) >>
     `src_ok w` by
       (qpat_x_assum `!v u. _ ==> src_ok v` (qspecl_then [`w`,`v`] irule) >>
        simp[] >> metis_tac[]) >>
     `lowered_mem_fact eom (stretch_ctx C form 52 g) fn inst w` by metis_tac[] >>
     qpat_x_assum `v = w with vs_gas_readings := _`
       (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     asm_rewrite_tac[dftContractGasTheory.lowered_mem_fact_gas_readings]) >>
  mp_tac (Q.INST [`X` |-> `stretch_ctx C form 52 g`, `f` |-> `form 52 (g:string)`]
      le_sites_replay) >>
  impl_tac >- (fs[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `fn_entry_state (form 52 g) (s with vs_gas_readings := rs) /\
   fn_entry_state (form 53 g) (s with vs_gas_readings := rs)` by fs[fn_entry_state_def] >>
  mp_tac (Q.INST [`f` |-> `form 52 (g:string)`, `f'` |-> `form 53 (g:string)`,
     `X` |-> `stretch_ctx C form 52 g`, `X'` |-> `stretch_ctx C form 53 g`,
     `s` |-> `s with vs_gas_readings := rs`, `R` |-> `\h. list_precedes h (g:string) names`,
     `ok` |-> `tgt_ok`] cse_exempt_kept) >>
  impl_tac >- (fs[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  mp_tac (Q.INST [`f` |-> `form 52 (g:string)`, `f'` |-> `form 53 (g:string)`,
     `X` |-> `stretch_ctx C form 52 g`, `X'` |-> `stretch_ctx C form 53 g`,
     `s` |-> `s with vs_gas_readings := rs`, `R` |-> `\h. list_precedes h (g:string) names`,
     `ok` |-> `tgt_ok`] cse_access_pairing) >>
  impl_tac >- (fs[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `!v u. v.vs_gas_readings = u.vs_gas_readings /\ tgt_ok u ==> tgt_ok v` by
    (rpt strip_tac >> qpat_assum `!v u. tgt_ok u /\ _ ==> tgt_ok v`
        (qspecl_then [`v`,`u`] mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`f` |-> `form 52 (g:string)`, `f'` |-> `form 53 (g:string)`,
    `X` |-> `stretch_ctx C form 52 g`, `X'` |-> `stretch_ctx C form 53 g`,
    `s` |-> `s with vs_gas_readings := rs`, `s'` |-> `s with vs_gas_readings := rs`,
    `src_ok` |-> `tgt_ok`, `E` |-> `\v u. v.vs_gas_readings = u.vs_gas_readings`]
      access_pairing_carries) >>
  impl_tac >- (fs[] >> rpt conj_tac
    >- first_assum ACCEPT_TAC >>
    rpt gen_tac >> strip_tac >>
    qpat_assum `!fuel' e i u. _ ==> ?fuel d k v. _`
       (qspecl_then [`fuel'`,`e`,`i`,`u`] mp_tac) >>
    simp[] >> disch_then (qx_choosel_then [`fuel`,`d`,`k`,`v`] strip_assume_tac) >>
    qexistsl_tac [`fuel`,`d`,`k`,`v`] >> simp[] >>
    rpt strip_tac >> fs[] >>
    rpt strip_tac >> qexistsl_tac [`s2`,`w`] >>
    asm_rewrite_tac[] >> simp[venom_state_component_equality]) >> strip_tac >>
  mp_tac (Q.INST [`f` |-> `form 52 (g:string)`, `f'` |-> `form 53 (g:string)`,
    `X` |-> `stretch_ctx C form 52 g`, `X'` |-> `stretch_ctx C form 53 g`,
    `s` |-> `s with vs_gas_readings := rs`, `s'` |-> `s with vs_gas_readings := rs`,
    `src_ok` |-> `tgt_ok`, `E` |-> `\v u. v.vs_gas_readings = u.vs_gas_readings`,
    `R` |-> `\h. list_precedes h (g:string) names`] paired_lowered_row) >>
  impl_tac >- (fs[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]
QED

(* One pass, one body.  src_ok filters the input's states and tgt_ok the
   output's.  The readings are those of mid_fn_rel: the ones of deleted GAS
   instructions are taken out, and only RemoveUnused deletes one.
   - 43, 44 and 53 match a target visit with a source visit that has at least
     its readings, so they need closed;
   - 44 and 53 read the site facts on the visits in src_ok only.  From the
     whole-run le_sites_ok: dyn_sep_guard_cut_prefix for dyn_sep, restriction
     for the other two parts. *)
Theorem mid_lowered_row_where:
  ^(where_premises ``p:num``) ==> ^(where_row ``p:num``)
Proof
  Cases_on `p = 43` >- (pop_assum SUBST_ALL_TAC >> ACCEPT_TAC mid_lowered_row_where_43) >>
  Cases_on `p = 44` >- (pop_assum SUBST_ALL_TAC >> ACCEPT_TAC le_lowered_row_where) >>
  Cases_on `p = 53` >- (pop_assum SUBST_ALL_TAC >> ACCEPT_TAC mid_lowered_row_where_53) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `MEM p [45;50;55]`
  >- (mp_tac mid_lowered_row_where_ru >> impl_tac >- asm_rewrite_tac[] >> simp[]) >>
  `MEM p (GENLIST (\n. n + 39) 17)` by
    (simp[MEM_GENLIST] >> qexists_tac `p - 39` >> decide_tac) >>
  `GENLIST (\n. n + 39) 17 =
     [39;40;41;42;43;44;45;46;47;48;49;50;51;52;53;54;55]` by EVAL_TAC >>
  `MEM p [39;40;41;42;46;47;48;49;51;52;54]` by
    (qpat_assum `GENLIST _ 17 = _` (fn th =>
       qpat_assum `MEM p (GENLIST _ 17)`
         (strip_assume_tac o REWRITE_RULE [th,MEM])) >>
     gvs[]) >>
  mp_tac mid_lowered_row_where_ordinary >> impl_tac >- asm_rewrite_tac[] >> simp[]
QED

(* ===== Position 56 ===== *)

(* The entry of the input is the output's, with the hidden parameter put back.
   Its value is free: no instruction uses it.  The bound on t's parameters is
   fmp_prune_params_rel's, which fmp_prune_frame_sim asks. *)
val prune_premises = ``
  fn_pass_step rpolicy (CFP_Simple VP_FmpPrune) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ param_layout_ok f /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  fn_entry_state f' t /\ fn_entry_state f s /\
  LENGTH (fn_user_param_insts f') +
    (if IS_SOME (fn_hidden_fmp_param f') then 1 else 0) <=
    LENGTH t.vs_params /\
  s = (if f' = f then t
       else t with vs_params :=
              TAKE (LENGTH (fn_user_param_insts f')) t.vs_params ++ [w] ++
              DROP (LENGTH (fn_user_param_insts f')) t.vs_params)``;

(* The revert-forward half of the clause is fmp_prune_frame_sim's; what is left
   is the decode-read half. *)
val prune_exempt = exempt_kept
  [``in_revert_forward f v ==> in_revert_forward f' u``]
  every same_readings t;

(* The supplier of fmp_prune_access_pairing's last premise. *)
Theorem fmp_prune_decode_kept:
  ^prune_premises ==> ^prune_exempt
Proof
  cheat
QED

(* Both the uncut row below and fmp_prune_lowered_row_cut read this one text. *)
Theorem fmp_prune_access_pairing:
  ^(conjs [prune_premises, prune_exempt]) ==>
  ^(access_pairing every same_readings callee_equal t)
Proof
  cheat
QED

(* FmpPrune takes out an unused fmp parameter, so g's entry states at forms 55
   and 56 differ: the row goes from every entry related at form 55 to every
   entry related at form 56. *)
Theorem fmp_prune_lowered_row:
  ^(forms ``55n`` ``56n``) /\ param_layout_ok (form 55 g) /\
  (!nm. MEM nm (ctx_fn_names C) /\ MEM g (fn_invoke_targets (form 37 nm)) ==>
     LENGTH (fn_user_param_insts (form 56 g)) =
       LENGTH (fn_user_param_insts (form 37 g))) /\
  (!D gs sm lo stk PG G tn pr fl ei s t.
     ^(related ``stretch_ctx C form 55 g`` g ``55n`` removed_gas) ==>
     ^(at_form lowered ``55n`` t)) ==>
  ^(row_56 ``stretch_ctx C form 56 g`` g removed_gas)
Proof
  cheat
QED

(* ===== The stretch's conclusion ===== *)

(* What the walk and the initial state give the stretch; then the walk's rows at
   56, the layout at 55, no DLOAD at 42, and last the site fact at
   LoadElimination's and CSE's inputs.
   The arity at 38 is for position 39.  Its giver is
   fmp_stage_output_invoke_param_arity (o2StretchStageFold, admitted), over the
   stage from 37 to 38; the step hypothesis at 38 here has neither that stage's
   walk view nor fmp_free_ctx and the shape at 37. *)
val stretch = ``
  ALL_DISTINCT names /\ (!n. MEM n names <=> MEM n (ctx_fn_names C)) /\
  (!p g. 37 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==> (form p g).fn_name = g) /\
  (!p g. 38 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g /\
       (p = 38 ==>
        fmp_lowering_view (stretch_ctx C form 38 g) (form 37 g) observed) /\
       (MEM p [39; 48] ==> ir_supply_inst_ok sp)) /\
  (!p. 37 <= p /\ p <= 56 ==>
     callee_first names (MAP (form p) (ctx_fn_names C))) /\
  (!p g. 38 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==>
     o1_fn_shape_at ShapeO2 (stretch_ctx C form p g) (form p g) /\
     o2_fn_row_djmp_inv p (form p g)) /\
  (!p g. 38 <= p /\ p < 56 /\ MEM g (ctx_fn_names C) ==>
     EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
       (stretch_ctx C form p g).ctx_functions) /\
  (!g nm. MEM g (ctx_fn_names C) /\ MEM nm (ctx_fn_names C) /\
          MEM nm (fn_invoke_targets (form 37 g)) ==>
     LENGTH (fn_user_param_insts (form 56 nm)) =
       LENGTH (fn_user_param_insts (form 37 nm)) /\
     ?sig. (form 56 nm).fn_fmp_signature = SOME sig /\ ~sig.fms_publishes) /\
  (!p g. 38 <= p /\ p <= 55 /\ MEM g (ctx_fn_names C) ==>
     (form p g).fn_fmp_signature = (form 55 g).fn_fmp_signature) /\
  (!g. MEM g (ctx_fn_names C) ==>
     ?runner.
       DISJOINT (COMPL {runner}) (icf_multi_defined_vars (form 38 g)) /\
       !i. MEM i (fn_insts (form 38 g)) /\ MEM (Var runner) i.inst_operands ==>
           (i.inst_opcode = BUMP /\
            ?size. i.inst_operands = [Var runner; size] /\ size <> Var runner) \/
           (i.inst_opcode = INVOKE /\
            ?front. i.inst_operands = front ++ [Var runner] /\
                    ~MEM (Var runner) front)) /\
  (!p g (L:string |-> bytes32). 38 <= p /\ p < 56 /\ MEM g (ctx_fn_names C) /\
     "code_end" IN FDOM L /\
     (!ds. MEM ds (sections:data_section list) ==> ds.ds_label IN FDOM L) ==>
     ctx_labels_bound (stretch_ctx C form p g) L) /\
  ctx_invoke_param_arity_ok (all_at C form 38) /\
  o2_late_ptr_row (all_at C form 38) /\
  "code_end" IN FDOM vs'.vs_labels /\
  (!ds. MEM ds sections ==> ds.ds_label IN FDOM vs'.vs_labels) /\
  ~vs'.vs_call_ctx.cc_static /\
  LENGTH vs'.vs_call_ctx.cc_calldata < dimword (:256) /\
  (!g. MEM g (ctx_fn_names C) ==> param_layout_ok (form 55 g)) /\
  (!g. MEM g (ctx_fn_names C) ==>
     EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
       (fn_insts (form 42 g))) /\
  (!q g. MEM q [43; 52] /\ MEM g (ctx_fn_names C) ==>
     !D gs sm lo stk PG G tn pr fl ei s t.
       ^(related ``stretch_ctx C form q g`` g ``q:num``
           ``\e:string # num.
                 if FST e = g then
                   ~?i. MEM i (fn_insts (form (q:num) g)) /\ i.inst_id = SND e
                 else ^removed_gas e``) ==>
       le_sites_ok (stretch_ctx C form q g) (form q g) t)``;

(* Every function's row at form 56, by callee_first.  An entry related to
   vs' has its initial fmp, so spill_gap is one fact for the stretch. *)
Theorem o2_stretch_lowered_row:
  ^stretch /\ (^(spill_gap ``vs':venom_state``)) ==>
  !g. MEM g (ctx_fn_names C) ==>
      ^(row_56 ``stretch_ctx C form 56 g`` g removed_gas)
Proof
  cheat
QED

(* o1_lowered_inv at form 56, read at the entry function.  gs is the source
   filling the run relation is read at.  The max_live_eom conjunct is part of
   fmp_stretch_root.  spill_gap is in the conclusion, for a caller with the
   plan to close. *)
Theorem o2_lowered_inv_56:
  ^stretch /\ C.ctx_entry = SOME entry /\
  lookup_function entry (all_at C form 37).ctx_functions = SOME (form 37 entry) /\
  fn_entry_label (form 37 entry) = SOME lbl /\
  fmp_stretch_root D (all_at C form 37) (all_at C form 56) vs' fmp eom gs /\
  (!fuel. gas_event_pad ^removed_gas
            (gas_events_blocks fuel (all_at C form 37) (form 37 entry)
               (fmp_src_root vs' fmp gs with
                  <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>))
            gs vs'.vs_gas_readings) ==>
  (^(spill_gap ``vs':venom_state``)) ==>
  o1_lowered_inv (all_at C form 56) vs'
Proof
  cheat
QED
