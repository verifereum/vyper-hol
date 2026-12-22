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
  stackPlanGen passSimulationDefs memLocDefs
  venomPassSchedule venomWf venomInst venomState list
  o2LateSccp sccpDefs o2PassContract venomExecProps venomExecSemantics dretDesugarDefs
  venomPassDispatcher venomFnInstsProofs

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

(* Every access of f's own frame at a literal address ends at or below the
   static end. *)
fun literal X f st = ``
  !inst v ops w off len.
    frame_reach ^X ^f ^st inst v /\ ~mem_check_exempt ^f inst v /\ len <> 0 /\
    ops.iao_ofst = Lit w /\
    (mem_write_ops inst = SOME ops /\
     MEM (off,len) (source_memory_write_ranges inst v) \/
     mem_read_ops inst = SOME ops /\
     MEM (off,len) (source_memory_read_ranges inst v)) ==>
    off + len <= eom``;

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

(* The FmpLowering step of g, in fmp_handoff_dyn_sep's form. *)
val lowering_step = ``
  MEM g (ctx_fn_names C) /\
  lookup_function g (all_at C form 37).ctx_functions = SOME (form 37 g) /\
  lookup_function g (stretch_ctx C form 38 g).ctx_functions = SOME (form 38 g) /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp (form 37 g) out /\
  out.fpo_function = form 38 g /\
  fmp_lowering_view (stretch_ctx C form 38 g) (form 37 g) observed /\
  fmp_stretch_callees Del (all_at C form 37) (stretch_ctx C form 38 g)
    vs' fmp eom (form 37 g) /\
  ^(related ``stretch_ctx C form 38 g`` g ``38n``
      ``\e. FST e <> g /\ (Del : string # num -> bool) e``)``;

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

(* The bound on literal addresses, read at MemMerge's input: a merged copy
   covers the union of the ranges it replaces, and two ranges that keep the
   lowered fact can meet at eom.  Not a carry per pass: SCCP makes a computed
   address a literal, so the bound comes from form 37's access facts. *)
Theorem stretch_literal_row_38_42:
  ^lowering_step /\ ^(forms ``38n`` ``42n``) /\
  LENGTH t.vs_call_ctx.cc_calldata < dimword (:256) ==>
  !p. 38 <= p /\ p <= 42 ==> ^(at_form literal ``p:num`` t)
Proof
  cheat
QED

(* ===== Positions 39 to 55, one state ===== *)

(* One pass.  The readings are those of mid_fn_rel: the ones of deleted GAS
   instructions are taken out, and only RemoveUnused deletes one.
   - bound labels: a deleted instruction with an unbound label stops only the
     input's run;
   - 43, MemMerge: no DLOAD (o2_no_dload_memmerge_input) and the bound on
     literal addresses;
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
     ^(at_form literal ``42n`` s)) /\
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

(* ===== The row from a pass's visit map ===== *)

(* fn's own-frame visits at one fuel. *)
fun visits fuel X f st = ``
  o2DynRootsDefs$frame_visits []
    (dftGasFromListTraceDefs$trace_function ^fuel ^X ^f ^st)``;

(* No pass in the next three.  A state the row covers is reached in f's own
   frame, or behind a call that frame reaches. *)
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

(* The converse of trace_function_frame_reach, one adapter for every visit
   map. *)
Theorem frame_reach_trace_function:
  wf_function f /\ fn_entry_state f s /\ frame_reach X f s inst v ==>
  ?fuel d. MEM (([],d,inst.inst_id),f,inst,v)
             ^(visits ``fuel:num`` ``X:venom_context`` ``f:ir_function`` s)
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

(* One step of a pass that keeps every reading, and f's own variables. *)
fun pass_step pass = ``
  fn_pass_step rpolicy (CFP_Simple ^pass) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ fn_entry_state f ^s /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f'``;

val own_vars = ``\v u. v = u /\ u IN set (fn_ir_vars f)``;

(* The two maps.  First conjunct: the pass's dyn_sep_guard step.  Second:
   mid_lowered_row at the position. *)

Theorem sccp_lowered_visit_accesses:
  ^(pass_step ``VP_SCCP``) ==>
  !fuel j e i u.
    j < LENGTH ^(visits ``fuel:num`` ``X':venom_context`` ``f':ir_function`` s) /\
    EL j ^(visits ``fuel:num`` ``X':venom_context`` ``f':ir_function`` s) = (e,f',i,u) ==>
    roots_at ^(visits ``fuel:num`` ``X':venom_context`` ``f':ir_function`` s) j =
      roots_at ^(visits ``fuel:num`` ``X:venom_context`` ``f:ir_function`` s) j /\
    ?d k v. EL j ^(visits ``fuel:num`` ``X:venom_context`` ``f:ir_function`` s) = (d,f,k,v) /\
      ^same_access
Proof
  strip_tac >>
  `sccp_function f = SOME f'` by
    gvs[fn_pass_step_def,execute_configured_fn_pass_def,fn_pass_output_def,AllCaseEqs()] >>
  `wf_function f /\ fn_inst_wf f /\ no_dret f` by fs[o1_fn_shape_at_def] >>
  rpt gen_tac >>
  `^(visits ``fuel:num`` ``X':venom_context`` ``f':ir_function`` s) =
    ^(visits ``fuel:num`` ``X:venom_context`` ``f':ir_function`` s)` by
    metis_tac[scfg_frame_trace_ctx_agree] >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`g` |-> `f'`,`fuel` |-> `fuel`] sccp_function_visits_align) >>
  simp[LIST_REL_EL_EQN] >> strip_tac >> conj_tac
  >- (sym_tac >> irule sccp_function_visits_roots_eq >> simp[]) >>
  first_x_assum (qspec_then `j` mp_tac) >> simp[] >>
  qabbrev_tac `x = EL j ^(visits ``fuel:num`` ``X:venom_context`` ``f:ir_function`` s)` >>
  PairCases_on `x` >> strip_tac >> qexistsl_tac [`e`,`x4`,`u`] >>
  simp[] >>
  `x4.inst_opcode <> DRET` by
    (fs[no_dret_def,EVERY_MEM,get_instruction_def,AllCaseEqs()] >>
     metis_tac[MEM_fn_insts,lookup_block_MEM,EL_MEM]) >>
  drule_all sccp_aligned_access >> gvs[] >> metis_tac[]
QED

(* Position 41, SCCP. *)
Theorem sccp_lowered_visit_map:
  ^(pass_step ``VP_SCCP``) ==> ^(visit_map own_vars same_access)
Proof
  strip_tac >> gen_tac >>
  qexistsl_tac [`fuel'`,`K F`,`I`] >> simp[] >> conj_tac
  >- (`sccp_function f = SOME f'` by
        gvs[fn_pass_step_def,execute_configured_fn_pass_def,fn_pass_output_def,AllCaseEqs()] >>
      `^(visits ``fuel':num`` ``X':venom_context`` ``f':ir_function`` s) =
        ^(visits ``fuel':num`` ``X:venom_context`` ``f':ir_function`` s)` by
        metis_tac[scfg_frame_trace_ctx_agree] >>
      simp[] >> irule sccp_function_visits_sim >> fs[o1_fn_shape_at_def]) >>
  rpt strip_tac >> mp_tac sccp_lowered_visit_accesses >> simp[] >>
  disch_then (qspecl_then [`fuel'`,`j`,`e`,`i`,`u`] mp_tac) >> simp[]
QED

(* Position 49, AssertCombiner.  The visits of a run that fails the first of
   two merged asserts are target-only up to the merged one. *)
Theorem ac_lowered_visit_map:
  ^(pass_step ``VP_AssertCombiner``) ==> ^(visit_map own_vars same_access)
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

(* Every function's row at form 56, by callee_first. *)
Theorem o2_stretch_lowered_row:
  ^stretch ==>
  !g. MEM g (ctx_fn_names C) ==>
      ^(row_56 ``stretch_ctx C form 56 g`` g removed_gas)
Proof
  cheat
QED

(* o1_lowered_inv at form 56, read at the entry function.  gs is the source
   filling the run relation is read at.  The max_live_eom conjunct is part of
   fmp_stretch_root. *)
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
  o1_lowered_inv (all_at C form 56) vs'
Proof
  cheat
QED
