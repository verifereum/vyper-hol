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
  o1PassContract o1PassLift o2UnitShapeDefs o2FnRowCheck fcgDefs dftRunRel
  gasEventPadding gasEvents contextRawReachable contextCodegenRel unitMemInv
  o2DynRootsDefs o2DynSepTransport dftGasFromListTraceDefs ctxLookupAgree
  stackPlanGen passSimulationDefs memLocDefs o1SafeUpto loadElimSites paramLayout
  venomPassSchedule venomWf venomInst venomState list
  o2FmpHandoffDynSep o2FmpHandoffFrame decodeAbortDefs decodeStopReach

(* ===== The rows, spelt over landed definitions ===== *)

val g = ``g:string``;
val form = ``form : num -> string -> ir_function``;
val s = ``s:venom_state``;
val t = ``t:venom_state``;

(* Every state reached from f's entry state, callees included, keeps the
   lowered memory fact. *)
fun lowered X f st = ``
  !s1 fn inst v.
    enters_block ^f ^st s1 /\ frag_reachable ^X ^f s1 fn inst v ==>
    lowered_mem_fact eom ^X fn inst v``;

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

(* The readings RemoveUnused takes out: the deletion set of
   o2_stretch_stage. *)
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
       out.fpo_function = form q g) /\
  (!q. ^a <= q /\ q <= ^b ==>
     o1_fn_shape_at ShapeO2 (stretch_ctx C form q g) (form q g) /\
     o2_fn_row_djmp_inv q (form q g)) /\
  (!h. MEM h (ctx_fn_names C) ==> o2_fn_row_djmp_inv 56 (form 56 h))``;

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

(* ===== Positions 39 to 55, one state ===== *)

(* One pass.  The readings are those of mid_fn_rel: the ones of deleted GAS
   instructions are taken out, and only RemoveUnused deletes one.
   - bound labels: a deleted instruction with an unbound label stops only the
     input's run;
   - 43, MemMerge: no DLOAD (o2_no_dload_memmerge_input) and spill_gap;
   - 44, LoadElimination: the fold's premises, supplied by
     stretch_entry_le_sites;
   - 53, CSE: cse_late_run_stage's site premise. *)
Theorem mid_lowered_row:
  39 <= p /\ p <= 55 /\ ^(forms ``p - 1n`` ``p:num``) /\
  fn_entry_state (form (p - 1) g) s /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  ctx_labels_bound (stretch_ctx C form (p - 1) g) s.vs_labels /\
  (p = 43 ==>
     EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
       (fn_insts (form 42 g)) /\
     (^(spill_gap s))) /\
  (p = 44 ==> ~s.vs_call_ctx.cc_static) /\
  (MEM p [44; 53] ==>
     le_sites_ok (stretch_ctx C form (p - 1) g) (form (p - 1) g) s) /\
  (!fuel. gas_event_pad
            (\e. FST e = g /\
                 ~?i. MEM i (fn_insts (form p g)) /\ i.inst_id = SND e)
            (gas_events_blocks fuel (stretch_ctx C form (p - 1) g)
               (form (p - 1) g) s)
            s.vs_gas_readings rs) /\
  ^(at_form lowered ``p - 1n`` s) ==>
  ^(at_form lowered ``p:num`` ``s with vs_gas_readings := rs``)
Proof
  cheat
QED

(* ===== Positions 39 to 55 at a cut ===== *)

(* lowered, asked only at states whose run from st has read fewer than n of
   st's gas readings: the filter of post_fmp_stages_cut_lowered_memory. *)
fun lowered_upto n X f st = ``
  !s1 fn inst v.
    enters_block ^f ^st s1 /\ frag_reachable ^X ^f s1 fn inst v /\
    gas_cut ^n ^st v ==>
    lowered_mem_fact eom ^X fn inst v``;

val removed_at = ``
  \e:string # num.
     FST e = g /\ ~?i. MEM i (fn_insts (^form p g)) /\ i.inst_id = SND e``;

val events_in = ``
  gas_events_blocks fuel (stretch_ctx C ^form (p - 1) g) (^form (p - 1) g) s``;

(* le_sites_ok on the visits inside the cut, an initial part of the list. *)
fun le_sites_upto n X f st = ``
  !fuel vs.
    vs = FILTER (\(e,fn,inst,v). gas_cut ^n ^st v)
           ^(visits ``fuel:num`` X f st) ==>
    dyn_sep vs /\
    (!k. k < LENGTH vs ==> le_static_sites_ok ^f vs k) /\
    EVERY (\(e,fn,inst,v). le_static_access_ok ^f inst v) vs``;

(* mid_lowered_row with the row known only before the input's n-th reading.
   It holds before the output's k-th: k is the number of the first n events
   the pass keeps, so k = n where it deletes no GAS.  A run that never makes n
   events leaves k free, and every state is inside.
   44 and 53 read le_sites_ok on the visits inside the cut only.  Its
   supplier is the filter step from the whole-run le_sites_ok:
   dyn_sep_guard_cut_prefix for dyn_sep, restriction for the other two parts.
   Where only the cut run is known, that fact has no supplier.
   Generalises mid_lowered_row, and on main
   post_fmp_stages_cut_lowered_memory (gasFocusPostFmpCutLoweredMemory:8).
   Read by the callees' premise of fmp_lowering_lowered_row_cut. *)
Theorem mid_lowered_row_cut:
  39 <= p /\ p <= 55 /\ ^(forms ``p - 1n`` ``p:num``) /\
  fn_entry_state (form (p - 1) g) s /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  ctx_labels_bound (stretch_ctx C form (p - 1) g) s.vs_labels /\
  (p = 43 ==>
     EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
       (fn_insts (form 42 g)) /\
     (^(spill_gap s))) /\
  (p = 44 ==> ~s.vs_call_ctx.cc_static) /\
  (MEM p [44; 53] ==>
     ^(le_sites_upto ``n:num`` ``stretch_ctx C ^form (p - 1) g``
         ``^form (p - 1) g`` s)) /\
  (!fuel. gas_event_pad ^removed_at (TAKE n ^events_in) s.vs_gas_readings rs) /\
  (!fuel. n <= LENGTH ^events_in ==>
     k = LENGTH (FILTER (\e. ~^removed_at e) (TAKE n ^events_in)) /\
     k <= LENGTH rs) /\
  ^(at_form (lowered_upto ``n:num``) ``p - 1n`` s) ==>
  ^(at_form (lowered_upto ``k:num``) ``p:num`` ``s with vs_gas_readings := rs``)
Proof
  cheat
QED

(* ===== The row from a pass's visit map ===== *)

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
  cheat
QED

(* Readings that agree at every event of f's run keep the row, so the map of a
   pass that deletes no GAS instruction is stated at one state. *)
Theorem lowered_row_same_readings:
  (!fuel. gas_event_pad (\e. F) (gas_events_blocks fuel X f s)
            s.vs_gas_readings rs) /\
  ^(lowered ``X:venom_context`` ``f:ir_function`` s) ==>
  ^(lowered ``X:venom_context`` ``f:ir_function``
      ``s with vs_gas_readings := rs``)
Proof
  cheat
QED

(* What mid_lowered_row reads of a target visit (i,u) and its source visit
   (k,v), compared as evaluated: the ranges, the initial fmp, and at a call the
   callee's name, arguments and entry state.  Nothing says k = i. *)
val same_access = ``
  inst_mem_ranges i u = inst_mem_ranges k v /\
  u.vs_initial_fmp = v.vs_initial_fmp /\
  (i.inst_opcode = INVOKE ==>
     !nm ops args h cs.
       decode_invoke i = SOME (nm,ops) /\ eval_operands ops u = SOME args /\
       setup_callee h args u = SOME cs ==>
       k.inst_opcode = INVOKE /\
       ?ops'. decode_invoke k = SOME (nm,ops') /\
              eval_operands ops' v = SOME args /\
              setup_callee h args v = SOME cs)``;

(* A pass's map between two visit lists, every target fuel with a source fuel;
   pair relates the visits that touch memory or call. *)
fun visit_map V pair = ``
  !fuel'. ?fuel St m.
    dyn_visit_sim_roots ^V empty_roots empty_roots St m
      ^(visits ``fuel:num`` ``X:venom_context`` ``f:ir_function`` s)
      ^(visits ``fuel':num`` ``X':venom_context`` ``f':ir_function`` s) /\
    !j e i u.
      j < LENGTH ^(visits ``fuel':num`` ``X':venom_context``
                     ``f':ir_function`` s) /\
      EL j ^(visits ``fuel':num`` ``X':venom_context`` ``f':ir_function`` s) =
        (e,f',i,u) /\
      (inst_mem_ranges i u <> [] \/ i.inst_opcode = INVOKE) ==>
      ~St j /\
      ?d k v.
        EL (m j) ^(visits ``fuel:num`` ``X:venom_context`` ``f:ir_function`` s) =
          (d,f,k,v) /\ ^pair``;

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

(* One step of a pass that keeps every reading, and f's own variables. *)
fun pass_step pass = ``
  fn_pass_step rpolicy (CFP_Simple ^pass) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ fn_entry_state f ^s /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f'``;

val own_vars = ``\v u. v = u /\ u IN set (fn_ir_vars f)``;

(* The two maps.  First conjunct: the pass's dyn_sep_guard step.  Second:
   mid_lowered_row at the position. *)

(* Position 41, SCCP. *)
Theorem sccp_lowered_visit_map:
  ^(pass_step ``VP_SCCP``) ==> ^(visit_map own_vars same_access)
Proof
  cheat
QED

(* Position 49, AssertCombiner.  The visits of a run that fails the first of
   two merged asserts are target-only up to the merged one. *)
Theorem ac_lowered_visit_map:
  ^(pass_step ``VP_AssertCombiner``) ==> ^(visit_map own_vars same_access)
Proof
  cheat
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

(* The premises are those of mm_dyn_sep_guard without dyn_sep_guard X f s.
   That text is not on this branch: o2MemMergeVisitScratch:3149 at fe40241dfb
   (bot/sol/o2-row42-stop-proofs2). *)
Theorem mm_lowered_visit_cover:
  fn_pass_step rpolicy (CFP_MemMerge F) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ all_reachable f /\
  fn_entry_state f ^s /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
    (fn_insts f) ==>
  !fuel'. ?fuel. !j e i u.
    j < LENGTH ^(visits ``fuel':num`` ``X':venom_context``
                   ``f':ir_function`` s) /\
    EL j ^(visits ``fuel':num`` ``X':venom_context`` ``f':ir_function`` s) =
      (e,f',i,u) /\ ~mem_check_exempt f' i u ==>
    ^(covered (visits ``fuel:num`` ``X:venom_context`` ``f:ir_function`` s)) /\
    (i.inst_opcode = INVOKE ==>
       ?n d k v.
         n < LENGTH ^(visits ``fuel:num`` ``X:venom_context``
                        ``f:ir_function`` s) /\
         EL n ^(visits ``fuel:num`` ``X:venom_context`` ``f:ir_function`` s) =
           (d,f,k,v) /\ ^same_access)
Proof
  cheat
QED

(* ===== Position 56 ===== *)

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

(* Premises as in o2_stretch_stage, with the walk's rows for its wf_ssa.  The
   last one is the site fact at LoadElimination's and CSE's inputs. *)
val stretch = ``
  ALL_DISTINCT names /\ (!n. MEM n names <=> MEM n (ctx_fn_names C)) /\
  (!p g. 37 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==> (form p g).fn_name = g) /\
  (!p g. 38 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g /\
       (p = 38 ==>
        fmp_lowering_view (stretch_ctx C form 38 g) (form 37 g) observed)) /\
  (!p. 37 <= p /\ p <= 56 ==>
     callee_first names (MAP (form p) (ctx_fn_names C))) /\
  (!p g. 38 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==>
     o1_fn_shape_at ShapeO2 (stretch_ctx C form p g) (form p g) /\
     o2_fn_row_djmp_inv p (form p g)) /\
  (!g. MEM g (ctx_fn_names C) ==> param_layout_ok (form 55 g)) /\
  (!g nm. MEM g (ctx_fn_names C) /\ MEM nm (ctx_fn_names C) /\
          MEM nm (fn_invoke_targets (form 37 g)) ==>
     LENGTH (fn_user_param_insts (form 56 nm)) =
       LENGTH (fn_user_param_insts (form 37 nm)) /\
     ?sig. (form 56 nm).fn_fmp_signature = SOME sig /\ ~sig.fms_publishes) /\
  (!p g. 38 <= p /\ p <= 55 /\ MEM g (ctx_fn_names C) ==>
     (form p g).fn_fmp_signature = (form 55 g).fn_fmp_signature) /\
  (!p g (s:venom_state). 38 <= p /\ p < 56 /\ MEM g (ctx_fn_names C) /\
     ctx_labels_bound (all_at C form 37) s.vs_labels ==>
     ctx_labels_bound (stretch_ctx C form p g) s.vs_labels) /\
  (!g. MEM g (ctx_fn_names C) ==>
     EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
       (fn_insts (form 42 g))) /\
  ctx_labels_bound (all_at C form 37) vs'.vs_labels /\
  ~vs'.vs_call_ctx.cc_static /\
  LENGTH vs'.vs_call_ctx.cc_calldata < dimword (:256) /\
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
