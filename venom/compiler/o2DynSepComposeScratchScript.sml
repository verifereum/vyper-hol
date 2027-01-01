(*
 * Scratch, statements only: the separation guard after FmpLowering, per pass
 * and composed.  Every Theorem whose proof is `cheat` is a statement, not a
 * result.  Positions count from 1: position p takes form (p - 1) to form p by
 * EL (p - 1) o2_fn_passes.
 *
 * The guard is read at the inputs of positions 44 (LoadElimination) and 53
 * (CSE).  The composition is three segments, 38 to 43, 44 to 47 and 48 to 52.
 * o2_dyn_sep_guard_43_52 joins the last two through 44 and 48.
 *)
Theory o2DynSepComposeScratch
Ancestors
  dftPacketObservedGasHead
  o1SafeUpto o2LateRow o2PtrRow pointerConfinedDefs dftGasFromListTraceDefs o2DynRootsDefs o2DynSepGuards o2DynSepTransport o2FmpLoweringHandoffDefs
  o2MiddleStretchDefs o2ScfgDjumpInvariantDefs o1PassContract o1PassLift
  o2UnitShapeDefs o2FnRowCheck venomWeakSsaDefs ctxLookupAgree fcgDefs dftRunRel gasEventPadding gasEvents
  loadElimSites invokeCopyFwdCommonDefs
  venomPassSchedule venomWf venomInst venomState list
  o2ScfgDjumpSccpShape[qualified,ignore_grammar]
  o2LateSccp[qualified,ignore_grammar] o2RunStagesScratch[qualified,ignore_grammar]
  o2MemMergeVisitScratch[qualified,ignore_grammar]

(* ===== One carry per pass, in ae_dyn_sep_guard's form ===== *)

(* Position 39.  FmpLowering's output is not SSA; the walk's row 38 is
   MakeSSA's input.  Giver of the supply premise: the stage's step clause at
   39. *)
Theorem make_ssa_dyn_sep_guard:
  fn_pass_step rpolicy (CFP_Simple VP_MakeSSA) observed sp f out /\
  out.fpo_function = f' /\ ir_supply_inst_ok sp /\
  o1_fn_shape_at ShapeO2 X f /\ o2_fn_row 38 f /\ fn_entry_state f s /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  dyn_sep_guard X f s ==>
  dyn_sep_guard X' f' s
Proof
  cheat
QED

(* Position 42.  SCCP's output is weak SSA only (row 41): it keeps the
   blocks it cuts off.  From scfg_dyn_visit_sim and dyn_sep_guard_transport,
   both proved. *)
Theorem scfg_dyn_sep_guard:
  fn_pass_step rpolicy (CFP_Simple VP_SimplifyCFG) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ ssa_weak f /\ scfg_djmp_inv F f /\
  fn_entry_state f s /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  dyn_sep_guard X f s ==>
  dyn_sep_guard X' f' s
Proof
  strip_tac >>
  `simplify_cfg_fn_ok f` by
    (irule o2ScfgDjumpSccpShapeTheory.scfg_fn_ok_weak_ssa >>
     fs[o2PassContractTheory.o1_fn_shape_at_def]) >>
  fs[ssa_weak_def] >>
  match_mp_tac (Q.INST [`V` |-> `$=`, `X` |-> `X`,
    `f` |-> `f`, `s` |-> `s`] dyn_sep_guard_transport) >>
  conj_tac >- (gen_tac >> drule_all scfg_dyn_visit_sim >>
                disch_then (qspec_then `fuel'` strip_assume_tac) >>
                qexistsl_tac [`fuel`,`St`,`m`] >>
                irule dyn_visit_sim_roots_of >> simp[]) >>
  first_assum ACCEPT_TAC
QED

(* Positions 40 and 51. *)
Theorem phi_elim_dyn_sep_guard:
  fn_pass_step rpolicy (CFP_Simple VP_PhiElimination) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ o2_fn_row 39 f /\ wf_ssa f /\ fn_entry_state f s /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  dyn_sep_guard X f s ==>
  dyn_sep_guard X' f' s
Proof
  cheat
QED

(* Position 41. *)
Theorem sccp_dyn_sep_guard:
  fn_pass_step rpolicy (CFP_Simple VP_SCCP) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ fn_entry_state f s /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  dyn_sep_guard X f s ==>
  dyn_sep_guard X' f' s
Proof
  strip_tac >>
  `f' = sccpCorrectnessProofs$sccp_fn f` by metis_tac[o2RunStagesScratchTheory.sccp_pass_step_function] >>
  `sccpDefs$sccp_function f = SOME f'` by
    (fs[o1PassContractTheory.fn_pass_step_def,venomPassDispatcherTheory.execute_configured_fn_pass_def] >>
     Cases_on `sccpDefs$sccp_function f` >> gvs[venomPassDispatcherTheory.fn_pass_output_def]) >>
  gvs[o2PassContractTheory.o1_fn_shape_at_def] >>
  match_mp_tac (Q.INST [`V` |-> `\v u. v = u /\ u IN set (fn_ir_vars f)`,
    `X` |-> `X`, `f` |-> `f`, `s` |-> `s`] dyn_sep_guard_transport) >>
  conj_tac >- (gen_tac >>
    `frame_visits [] (trace_function fuel' X (sccpCorrectnessProofs$sccp_fn f) s) =
     frame_visits [] (trace_function fuel' X' (sccpCorrectnessProofs$sccp_fn f) s)` by
      metis_tac[scfg_frame_trace_ctx_agree] >>
    pop_assum (fn th => PURE_REWRITE_TAC [GSYM th]) >>
    qexistsl_tac [`fuel'`,`K F`,`I`] >>
    irule o2LateSccpTheory.sccp_function_visits_sim >> simp[]) >>
  first_assum ACCEPT_TAC
QED

(* Position 43.  MemMerge is read by name and premises only.  Giver of the
   opcode premise: o2_no_dload_form_42 (o2GasChain), from the row
   at 30 and the steps to 42 by o2_no_dload_memmerge_input. *)


(* Position 49.  A run that fails the first of two merged asserts goes on in
   the output up to the merged one; what it visits there has no memory
   effect. *)
Theorem ac_dyn_sep_guard:
  fn_pass_step rpolicy (CFP_Simple VP_AssertCombiner) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ fn_entry_state f s /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  dyn_sep_guard X f s ==>
  dyn_sep_guard X' f' s
Proof
  cheat
QED

(* Positions 45 and 50.  RemoveUnused deletes GAS instructions, so the output
   runs on the readings with the deleted ones taken out, not on the input's
   state.  Suppliers:
   - no ALLOCA, no MEMTOP, bound labels: mid_ru45_fixed_filling's premises;
     a deleted instruction with an unbound label stops only the input's run;
   - ~R f.fn_name: list_precedes is irreflexive; without it a call back to f
     has the events of the old f on both sides;
   - the padding: the fold's intermediate filling. *)
Theorem ru_dyn_sep_guard:
  fn_pass_step rpolicy (CFP_Simple VP_RemoveUnusedVariables) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ fn_entry_state f s /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts f) /\
  EVERY (\h. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts h)) X.ctx_functions /\
  ctx_labels_bound X s.vs_labels /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  ~R f.fn_name /\
  (!fuel. gas_event_pad
            (\e. FST e = f.fn_name /\
                 ~?i. MEM i (fn_insts f') /\ i.inst_id = SND e)
            (gas_events_blocks fuel X f s) s.vs_gas_readings rs) /\
  dyn_sep_guard X f s ==>
  dyn_sep_guard X' f' (s with vs_gas_readings := rs)
Proof
  cheat
QED

(* ===== The guard on a cut prefix ===== *)

Triviality dyn_sep_prefix_append:
  dyn_sep (xs ++ ys) ==> dyn_sep xs
Proof
  disch_tac >>
  `!i. i < LENGTH xs ==> roots_at (xs ++ ys) i = roots_at xs i /\
                          EL i (xs ++ ys) = EL i xs` by
    simp[roots_at_def, TAKE_APPEND1, rich_listTheory.EL_APPEND1] >>
  `!i g. gen_demanded xs i g ==> gen_demanded (xs ++ ys) i g` by
    (rw[gen_demanded_def] >> qexistsl_tac [`j`, `r`] >> simp[]) >>
  qpat_x_assum `dyn_sep _` (mp_tac o REWRITE_RULE [dyn_sep_def]) >>
  rewrite_tac[dyn_sep_def] >> strip_tac >> gen_tac >> disch_tac >>
  first_x_assum (qspec_then `k` mp_tac) >> simp[] >> metis_tac[]
QED

Triviality filter_initial_segment:
  !xs P. (!i j. i <= j /\ j < LENGTH xs /\ P (EL j xs) ==> P (EL i xs)) ==>
    ?ys. xs = FILTER P xs ++ ys
Proof
  Induct >> simp[] >> rpt gen_tac >> disch_tac >>
  Cases_on `P h` >> simp[]
  >- (first_x_assum irule >> rpt strip_tac >>
      first_x_assum (qspecl_then [`SUC i`, `SUC j`] mp_tac) >> simp[]) >>
  `FILTER P xs = []` by
    (simp[FILTER_EQ_NIL, EVERY_EL] >> rpt strip_tac >>
     first_x_assum (qspecl_then [`0`, `SUC n`] mp_tac) >> simp[]) >>
  simp[]
QED

Triviality trace_function_gas_cut_earlier:
  i <= j /\ j < LENGTH (trace_function fuel X fn s) /\
  gas_cut n vs (SND (SND (SND (EL j (trace_function fuel X fn s))))) ==>
  gas_cut n vs (SND (SND (SND (EL i (trace_function fuel X fn s)))))
Proof
  Cases_on `fn_entry_label fn` >> simp[trace_function_def] >>
  rename1 `fn_entry_label fn = SOME lbl` >>
  qabbrev_tac `start = s with <|vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  qabbrev_tac `visits = trace_blocks [] 0 fuel X fn start` >>
  strip_tac >>
  `i < LENGTH visits` by decide_tac >>
  `!k. k < LENGTH visits ==>
      (SND (SND (SND (EL k visits)))).vs_gas_readings =
      DROP (LENGTH (trace_gas (TAKE k visits))) start.vs_gas_readings` by
    simp[Abbr`visits`, cj 3 trace_visit_readings] >>
  `i + (j - i) = j` by decide_tac >>
  `TAKE j visits = TAKE i visits ++ TAKE (j - i) (DROP i visits)` by
    metis_tac[TAKE_SUM] >>
  qpat_x_assum `gas_cut n vs _` mp_tac >> simp[gas_cut_def] >> decide_tac
QED

(* The visits of fn's own frame inside the cut.  The reference state vs is
   free, so a cut counted from an outer run's entry is covered. *)
Theorem dyn_sep_guard_cut_prefix:
  dyn_sep_guard X fn s ==>
  !n vs fuel.
    dyn_sep (FILTER (\(e,f,inst,t). gas_cut n vs t)
               (o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_function fuel X fn s)))
Proof
  simp[dyn_sep_guard_def] >> strip_tac >> rpt gen_tac >>
  qmatch_goalsub_abbrev_tac `FILTER cut (frame_visits [] visits)` >>
  `dyn_sep (frame_visits [] visits)` by simp[Abbr`visits`] >>
  `?suffix. visits = FILTER cut visits ++ suffix` by
    (irule filter_initial_segment >>
     simp[Abbr`cut`, Abbr`visits`, pairTheory.UNCURRY] >>
     rpt gen_tac >> strip_tac >> irule trace_function_gas_cut_earlier >>
     qexists_tac `j` >> simp[]) >>
  `FILTER cut (frame_visits [] visits) = frame_visits [] (FILTER cut visits)` by
    simp[frame_visits_def, rich_listTheory.FILTER_FILTER, CONJ_COMM] >>
  `frame_visits [] visits =
    frame_visits [] (FILTER cut visits) ++ frame_visits [] suffix` by
    (qpat_x_assum `visits = _ ++ _` (mp_tac o AP_TERM ``frame_visits []``) >>
     simp[frame_visits_def, FILTER_APPEND_DISTRIB]) >>
  qpat_x_assum `FILTER cut (frame_visits [] visits) = _` SUBST1_TAC >>
  irule dyn_sep_prefix_append >> qexists_tac `frame_visits [] suffix` >>
  pop_assum (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC
QED

(* ===== The composition ===== *)

(* What the walk gives of g's forms between positions a and b.  The SSA fact
   is the walk's row at each form, not wf_ssa: forms 38 and 41 do not have
   wf_ssa. *)
fun walked a b = ``
  MEM g (ctx_fn_names C) /\
  (!q h. 38 <= q /\ q <= 56 /\ MEM h (ctx_fn_names C) ==>
     (form q h).fn_name = h) /\
  (!q. 38 <= q /\ q <= 56 ==>
     callee_first names (MAP (form q) (ctx_fn_names C))) /\
  (!q. ^a < q /\ q <= ^b ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (q - 1) o2_fn_passes) observed sp
         (form (q - 1) g) out /\
       out.fpo_function = form q g /\ (q = 39 ==> ir_supply_inst_ok sp)) /\
  (!q. ^a <= q /\ q <= ^b ==>
     o1_fn_shape_at ShapeO2 (stretch_ctx C form q g) (form q g) /\
     o2_fn_row_djmp_inv q (form q g))``;

(* With no MEMTOP in the callees, which are at form 56: LoadElimination's and
   RemoveUnused's guards ask it.  Giver: o2_stretch_stage's own antecedent,
   for every p with 38 <= p < 56. *)
fun forms a b = ``
  ^(walked a b) /\
  (!q. ^a <= q /\ q <= ^b ==>
     EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
       (stretch_ctx C form q g).ctx_functions)``;

(* The filling after RemoveUnused has taken form q to form q', with the
   label premise of its carry at form q; the rows give the opcode ones. *)
fun removed q q' = ``
  ctx_labels_bound (stretch_ctx C form ^q g) s.vs_labels /\
  (!fuel. gas_event_pad
            (\e. FST e = g /\
                 ~?i. MEM i (fn_insts (form ^q' g)) /\ i.inst_id = SND e)
            (gas_events_blocks fuel (stretch_ctx C form ^q g) (form ^q g) s)
            s.vs_gas_readings rs)``;

(* FmpLowering's output to LoadElimination's input, one state.  Rows cited:
   39 make_ssa, 40 phi_elim, 41 sccp, 42 scfg, 43 mm.
   Giver of no DLOAD at 42: as at o2MemMergeVisitScratchTheory.mm_dyn_sep_guard. *)
Triviality stretch_guard_same_entry:
  o1_fn_shape_at ShapeO2 X f /\ o1_fn_shape_at ShapeO2 Y h /\
  f.fn_name = h.fn_name /\ fn_entry_state f s ==>
  fn_entry_state h s
Proof
  simp[o2PassContractTheory.o1_fn_shape_at_def,o2UnitShapeDefsTheory.fn_shape_ok_at_def,o1PassLiftTheory.fn_entry_state_def] >>
  strip_tac >> gvs[]
QED

Theorem o2_dyn_sep_guard_38_43:
  ^(walked ``38n`` ``43n``) /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
    (fn_insts (form 42 g)) /\
  fn_entry_state (form 38 g) s /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  dyn_sep_guard (stretch_ctx C form 38 g) (form 38 g) s ==>
  !p. 38 <= p /\ p <= 43 ==>
      dyn_sep_guard (stretch_ctx C form p g) (form p g) s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> rpt strip_tac >>
  qpat_assum `MEM g (ctx_fn_names C)` (fn memth =>
    qpat_assum `!q h. 38 <= q /\ q <= 56 /\ MEM h _ ==> _`
      (fn th => map_every (fn n => assume_tac (SIMP_RULE (srw_ss()) [memth]
        (Q.SPECL [n,`g`] th)))
        [`38:num`,`39:num`,`40:num`,`41:num`,`42:num`,`43:num`])) >>
  qpat_assum `!q. 38 <= q /\ q <= 56 ==> _`
    (fn th => map_every (fn n => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC n th)))
      [`38:num`,`39:num`,`40:num`,`41:num`,`42:num`,`43:num`,`56:num`]) >>
  qpat_assum `!q. 38 <= q /\ q <= 43 ==> _`
    (fn th => map_every (fn n => strip_assume_tac
      (SIMP_RULE (srw_ss()) [o2FnRowCheckTheory.o2_fn_row_djmp_inv_def] (Q.SPEC n th)))
      [`38:num`,`39:num`,`40:num`,`41:num`,`42:num`,`43:num`]) >>
  qpat_assum `!q. 38 < q /\ q <= 43 ==> _`
    (fn th => map_every (fn n => strip_assume_tac
      (SIMP_RULE (srw_ss()) [venomPassScheduleTheory.o2_fn_passes_def] (Q.SPEC n th)))
      [`39:num`,`40:num`,`41:num`,`42:num`,`43:num`]) >>
  qabbrev_tac `R = \h. list_precedes h g names` >>
  `!q. 38 <= q /\ q <= 43 ==> fn_calls_within R (form q g)` by
    (simp[Abbr `R`] >> rpt strip_tac >>
     `q <= 56` by decide_tac >>
     metis_tac[o2MiddleStretchTheory.stretch_function_callee_scope]) >>
  `!q. 38 <= q /\ q < 43 ==>
      ctx_agree R (stretch_ctx C form q g) (stretch_ctx C form (SUC q) g)` by
    (simp[Abbr `R`] >> rpt strip_tac >>
     `q <= 56 /\ 38 <= SUC q /\ SUC q <= 56` by decide_tac >>
     metis_tac[o2MiddleStretchTheory.stretch_contexts_agree_on_callees]) >>
  qpat_x_assum `!q. 38 <= q /\ q <= 43 ==> fn_calls_within R _`
    (fn th => map_every (fn n => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC n th)))
      [`38:num`,`39:num`,`40:num`,`41:num`,`42:num`,`43:num`]) >>
  qpat_x_assum `!q. 38 <= q /\ q < 43 ==> ctx_agree R _ _`
    (fn th => map_every (fn n => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC n th)))
      [`38:num`,`39:num`,`40:num`,`41:num`,`42:num`]) >>
  `wf_ssa (form 39 g) /\ wf_ssa (form 40 g) /\ ssa_weak (form 41 g) /\
    wf_ssa (form 42 g) /\ all_reachable (form 42 g)` by fs[o2FnRowCheckTheory.o2_fn_row_def] >>
  `fn_entry_state (form 39 g) s` by metis_tac[stretch_guard_same_entry] >>
  `fn_entry_state (form 40 g) s` by metis_tac[stretch_guard_same_entry] >>
  `fn_entry_state (form 41 g) s` by metis_tac[stretch_guard_same_entry] >>
  `fn_entry_state (form 42 g) s` by metis_tac[stretch_guard_same_entry] >>
  `dyn_sep_guard (stretch_ctx C form 39 g) (form 39 g) s` by
    metis_tac[make_ssa_dyn_sep_guard] >>
  `dyn_sep_guard (stretch_ctx C form 40 g) (form 40 g) s` by
    metis_tac[phi_elim_dyn_sep_guard] >>
  `dyn_sep_guard (stretch_ctx C form 41 g) (form 41 g) s` by
    metis_tac[sccp_dyn_sep_guard] >>
  `dyn_sep_guard (stretch_ctx C form 42 g) (form 42 g) s` by
    metis_tac[scfg_dyn_sep_guard] >>
  `dyn_sep_guard (stretch_ctx C form 43 g) (form 43 g) s` by
    metis_tac[o2MemMergeVisitScratchTheory.mm_dyn_sep_guard] >>
  `p = 38 \/ p = 39 \/ p = 40 \/ p = 41 \/ p = 42 \/ p = 43` by decide_tac >>
  gvs[]
QED

(* LoadElimination's output to AlgebraicOptimization's input.  Rows cited:
   45 ru, 46 bo_dyn_sep_guard, 47 af_dyn_sep_guard. *)
Theorem o2_dyn_sep_guard_44_47:
  ^(forms ``44n`` ``47n``) /\ ^(removed ``44n`` ``45n``) /\
  fn_entry_state (form 44 g) s /\
  dyn_sep_guard (stretch_ctx C form 44 g) (form 44 g) s ==>
  !p. 45 <= p /\ p <= 47 ==>
      dyn_sep_guard (stretch_ctx C form p g) (form p g)
        (s with vs_gas_readings := rs)
Proof
  cheat
QED

(* AlgebraicOptimization's output to CSE's input.  Rows cited: 49 ac, 50 ru,
   51 phi_elim, 52 ae_dyn_sep_guard. *)
Theorem o2_dyn_sep_guard_48_52:
  ^(forms ``48n`` ``52n``) /\ ^(removed ``49n`` ``50n``) /\
  fn_entry_state (form 48 g) s /\
  dyn_sep_guard (stretch_ctx C form 48 g) (form 48 g) s ==>
  !p. 50 <= p /\ p <= 52 ==>
      dyn_sep_guard (stretch_ctx C form p g) (form p g)
        (s with vs_gas_readings := rs)
Proof
  cheat
QED

(* ===== Positions 44 to 52 ===== *)

(* The late pointer row of o2LatePtrUseScratch: affine over the roots, and a
   pointer is an operand only of a pointer-preserving operation, a call, a
   comparison, the frame pointer's operations, or a memory address.  Supplier
   at forms 43 and 47: o2_late_ptr_use_37_47. *)
fun late_ptr_use f = ``
  ?P. affine_pointer_ops ^f (o2_roots P ^f) /\
      !inst v.
        MEM inst (fn_insts ^f) /\ MEM (Var v) inst.inst_operands /\
        v IN pointer_derived_vars ^f (o2_roots P ^f) ==>
        is_pointer_preserving_op inst.inst_opcode \/
        MEM inst.inst_opcode [INVOKE; SETFMP; BUMP; LT; GT; EQ] \/
        ptr_addr_only v inst``;

(* Position 44.  The output keeps a part of the input's accesses.  A load
   becomes an ASSIGN of a stored value or of a PHI of such values: the pointer
   row keeps a pointer out of a stored value, so no variable gains a root.
   The guard at the input is also the site fact that makes the two runs
   agree.  Suppliers: no ALLOCA and no MEMTOP, forms at 43; labels
   and the non-static entry, mid_le44_fixed_filling's Guard. *)
Theorem le_dyn_sep_guard:
  fn_pass_step rpolicy (CFP_Simple VP_LoadElimination) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ fn_entry_state f s /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts f) /\
  EVERY (\h. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts h)) X.ctx_functions /\
  ^(late_ptr_use ``f:ir_function``) /\
  ctx_labels_bound X s.vs_labels /\ ~s.vs_call_ctx.cc_static /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  dyn_sep_guard X f s ==>
  dyn_sep_guard X' f' s
Proof
  cheat
QED

(* Position 44, the visit relation: the first antecedent of
   dyn_sep_guard_transport at LoadElimination, with V equality on the input's
   variables.  Open part: the target visits after a source visit that
   visit_exempt lets off.  le_round_alignment says nothing on those. *)
Theorem le_dyn_visit_sim_roots:
  fn_pass_step rpolicy (CFP_Simple VP_LoadElimination) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ fn_entry_state f s /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts f) /\
  EVERY (\h. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts h)) X.ctx_functions /\
  ^(late_ptr_use ``f:ir_function``) /\
  ctx_labels_bound X s.vs_labels /\ ~s.vs_call_ctx.cc_static /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  dyn_sep_guard X f s ==>
  !fuel'. ?fuel St m.
    dyn_visit_sim_roots (\v u. v = u /\ u IN set (fn_ir_vars f)) empty_roots empty_roots
      St m
      (frame_visits [] (trace_function fuel X f s))
      (frame_visits [] (trace_function fuel' X' f' s))
Proof
  cheat
QED

(* Position 48.  No memory access changes.  An operation that becomes an
   ASSIGN of its operand is none of those the pointer row lets a pointer
   into, ADD and SUB apart, which keep the root.  Suppliers: ir_supply_inst_ok,
   the step clause at 48, as at mid_ao48_fixed_filling; labels, its Guard. *)
Theorem ao_dyn_sep_guard:
  fn_pass_step rpolicy (CFP_Simple VP_AlgebraicOptimization) observed sp f out /\
  out.fpo_function = f' /\ ir_supply_inst_ok sp /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ fn_entry_state f s /\
  ^(late_ptr_use ``f:ir_function``) /\
  ctx_labels_bound X s.vs_labels /\
  ctx_agree R X X' /\ fn_calls_within R f /\ fn_calls_within R f' /\
  dyn_sep_guard X f s ==>
  dyn_sep_guard X' f' s
Proof
  cheat
QED

fun labels_at q = ``ctx_labels_bound (stretch_ctx C form ^q g) s.vs_labels``;

(* The filling after RemoveUnused has taken form q to form q', from the
   readings r to r'. *)
fun removed_from r r' q q' = ``
  !fuel. gas_event_pad
           (\e. FST e = g /\
                ~?i. MEM i (fn_insts (form ^q' g)) /\ i.inst_id = SND e)
           (gas_events_blocks fuel (stretch_ctx C form ^q g) (form ^q g)
              (s with vs_gas_readings := ^r)) ^r ^r'``;

(* LoadElimination's input to CSE's input.  RemoveUnused deletes GAS at 45
   and 50, so the readings change there.  Rows cited: 44 le, then
   o2_dyn_sep_guard_44_47, 48 ao, then o2_dyn_sep_guard_48_52. *)
Theorem o2_dyn_sep_guard_43_52:
  ^(forms ``43n`` ``52n``) /\
  (?observed sp out.
     fn_pass_step rpolicy (EL 47 o2_fn_passes) observed sp (form 47 g) out /\
     ir_supply_inst_ok sp /\ out.fpo_function = form 48 g) /\
  ^(late_ptr_use ``(form:num -> string -> ir_function) 43 g``) /\
  ^(late_ptr_use ``(form:num -> string -> ir_function) 47 g``) /\
  ^(labels_at ``43n``) /\ ^(labels_at ``44n``) /\
  ^(labels_at ``47n``) /\ ^(labels_at ``49n``) /\
  ~s.vs_call_ctx.cc_static /\
  ^(removed_from ``s.vs_gas_readings`` ``rs45:bytes32 list`` ``44n`` ``45n``) /\
  ^(removed_from ``rs45:bytes32 list`` ``rs50:bytes32 list`` ``49n`` ``50n``) /\
  fn_entry_state (form 43 g) s /\
  dyn_sep_guard (stretch_ctx C form 43 g) (form 43 g) s ==>
  !p. 44 <= p /\ p <= 52 ==>
      dyn_sep_guard (stretch_ctx C form p g) (form p g)
        (s with vs_gas_readings :=
           if p = 44 then s.vs_gas_readings else if p <= 49 then rs45 else rs50)
Proof
  cheat
QED

(* ===== The sites fact at an entry of the relation up to 52 ===== *)

(* The gas events of g's run at form 37 that are gone at form q: a callee's
   own, and those of g that RemoveUnused has deleted up to position q.  As in
   o2_stretch_stage's induction. *)
fun gone_by q = ``\e.
  FST e <> (g:string) /\ (Del : string # num -> bool) e \/
  FST e = g /\ ?r. MEM r [45; 50; 55] /\ r <= ^q /\
                  ~?i. MEM i (fn_insts ((form : num -> string -> ir_function) r g)) /\
                      i.inst_id = SND e``;

(* stretch_entry_le_sites at 52.  From the handoff's separation at 38, through
   o2_dyn_sep_guard_38_43 and o2_dyn_sep_guard_43_52, to the site fact by
   le_sites_ok_dyn_sep_guard.  Suppliers beyond that text's:
   - the readings after 45 and after 50 are factored out of the one padding
     here; the relations at 44, 49 and 52 are the stage's induction at those
     positions;
   - the rows and the MEMTOP conjunct, 38 to 55: o2_stretch_stage's
     antecedent.  The syntax fact FmpLowering's input needs is in
     fmp_stretch_root, by fmp_free_ctx;
   - the late pointer row: o2_late_ptr_use_37_47, from the static invariant in
     fmp_stretch_root;
   - labels and the non-static entry: the stage's antecedents, as at 44;
   - no ALLOCA at 52: stretch_alloca_absence. *)
Theorem stretch_entry_le_sites_52:
  MEM g (ctx_fn_names C) /\
  (!p g. 37 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==> (form p g).fn_name = g) /\
  (!p g. 38 <= p /\ p <= 56 /\ MEM g (ctx_fn_names C) ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g /\
       (p = 38 ==>
        fmp_lowering_view (stretch_ctx C form 38 g) (form 37 g) observed) /\
       (MEM p [39; 48] ==> ir_supply_inst_ok sp)) /\
  (!p g. 38 <= p /\ p < 56 /\ MEM g (ctx_fn_names C) ==>
     o1_fn_shape_at ShapeO2 (stretch_ctx C form p g) (form p g) /\
     o2_fn_row_djmp_inv p (form p g) /\
     EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
       (stretch_ctx C form p g).ctx_functions) /\
  (!p. 37 <= p /\ p <= 56 ==>
     callee_first names (MAP (form p) (ctx_fn_names C))) /\
  (!p g. 38 <= p /\ p <= 55 /\ MEM g (ctx_fn_names C) ==>
     (form p g).fn_fmp_signature = (form 55 g).fn_fmp_signature) /\
  (?runner.
     DISJOINT (COMPL {runner}) (icf_multi_defined_vars (form 38 g)) /\
     !i. MEM i (fn_insts (form 38 g)) /\ MEM (Var runner) i.inst_operands ==>
         (i.inst_opcode = BUMP /\
          ?size. i.inst_operands = [Var runner; size] /\ size <> Var runner) \/
         (i.inst_opcode = INVOKE /\
          ?front. i.inst_operands = front ++ [Var runner] /\
                  ~MEM (Var runner) front)) /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (form 52 g)) /\
  LENGTH vs'.vs_call_ctx.cc_calldata < dimword (:256) /\
  ~u.vs_call_ctx.cc_static /\
  (!q. MEM q [43; 44; 47; 49] ==>
     ctx_labels_bound (stretch_ctx C form q g) u.vs_labels) /\
  fmp_stretch_callees Del (all_at C form 37) (stretch_ctx C form 38 g)
    vs' fmp eom (form 37 g) /\
  (!q. MEM q [44; 49; 52] ==>
     fmp_stretch_fn_rel ^(gone_by ``q:num``) (all_at C form 37)
       (stretch_ctx C form q g) vs' fmp eom (form 37 g) (form q g)) /\
  fmp_stretch_root D (all_at C form 37) (stretch_ctx C form 52 g) vs' fmp eom gs /\
  fmp_stretch_entry D (all_at C form 37) (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn pr fl (form 37 g) (form 52 g) ei s u /\
  (!fuel. gas_event_pad ^(gone_by ``52n``)
            (gas_events_blocks fuel (all_at C form 37) (form 37 g) s)
            s.vs_gas_readings u.vs_gas_readings) ==>
  le_sites_ok (stretch_ctx C form 52 g) (form 52 g) u
Proof
  cheat
QED
