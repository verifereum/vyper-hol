(*
 * Scratch, statements only: the separation guard after FmpLowering, per pass
 * and composed.  Every Theorem whose proof is `cheat` is a statement, not a
 * result.  Positions count from 1: position p takes form (p - 1) to form p by
 * EL (p - 1) o2_fn_passes.
 *
 * The guard is read at the inputs of positions 44 (LoadElimination) and 53
 * (CSE).  The composition is three segments, 38 to 43, 44 to 47 and 48 to 52.
 * LoadElimination at 44 and AlgebraicOptimization at 48 have no carry here.
 *)
Theory o2DynSepComposeScratch
Ancestors
  o1SafeUpto dftGasFromListTraceDefs o2DynRootsDefs o2DynSepGuards o2DynSepTransport o2FmpLoweringHandoffDefs
  o2MiddleStretchDefs o2ScfgDjumpInvariantDefs o1PassContract o1PassLift
  o2UnitShapeDefs o2FnRowCheck venomWeakSsaDefs ctxLookupAgree fcgDefs dftRunRel gasEventPadding gasEvents
  venomPassSchedule venomWf venomInst venomState list

(* ===== One carry per pass, in ae_dyn_sep_guard's form ===== *)

(* Position 39.  FmpLowering's output is not SSA; the walk's row 38 is
   MakeSSA's input. *)
Theorem make_ssa_dyn_sep_guard:
  fn_pass_step rpolicy (CFP_Simple VP_MakeSSA) observed sp f out /\
  out.fpo_function = f' /\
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
  cheat
QED

(* Positions 40 and 51. *)
Theorem phi_elim_dyn_sep_guard:
  fn_pass_step rpolicy (CFP_Simple VP_PhiElimination) observed sp f out /\
  out.fpo_function = f' /\
  o1_fn_shape_at ShapeO2 X f /\ wf_ssa f /\ fn_entry_state f s /\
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
  cheat
QED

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

(* The visits of fn's own frame inside the cut.  The reference state vs is
   free, so a cut counted from an outer run's entry is covered. *)
Theorem dyn_sep_guard_cut_prefix:
  dyn_sep_guard X fn s ==>
  !n vs fuel.
    dyn_sep (FILTER (\(e,f,inst,t). gas_cut n vs t)
               (o2DynRootsDefs$frame_visits [] (dftGasFromListTraceDefs$trace_function fuel X fn s)))
Proof
  cheat
QED

(* ===== The composition ===== *)

(* What the walk gives of g's forms between positions a and b.  The SSA fact
   is the walk's row at each form, not wf_ssa: forms 38 and 41 do not have
   wf_ssa.  The rows at 56 are the callees'. *)
fun forms a b = ``
  MEM g (ctx_fn_names C) /\
  (!q h. 38 <= q /\ q <= 56 /\ MEM h (ctx_fn_names C) ==>
     (form q h).fn_name = h) /\
  (!q. 38 <= q /\ q <= 56 ==>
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
   39 make_ssa, 40 phi_elim, 41 sccp, 42 scfg, 43 mm_dyn_sep_guard.
   No DLOAD at 42: o2_no_dload_memmerge_input. *)
Theorem o2_dyn_sep_guard_38_43:
  ^(forms ``38n`` ``43n``) /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
    (fn_insts (form 42 g)) /\
  fn_entry_state (form 38 g) s /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  dyn_sep_guard (stretch_ctx C form 38 g) (form 38 g) s ==>
  !p. 38 <= p /\ p <= 43 ==>
      dyn_sep_guard (stretch_ctx C form p g) (form p g) s
Proof
  cheat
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
