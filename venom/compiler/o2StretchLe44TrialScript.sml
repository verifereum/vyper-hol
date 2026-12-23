(*
 * Scratch trial text for LoadElimination at position 44 of the O2 gas
 * stretch: the entry discharge of its site fact and its backward half.
 * Every Theorem below is cheated: each is a statement to be proved, not a
 * result.  load_elim_backward_half takes the non-static entry as its own
 * hypothesis; it is not a premise of the stage or of a filling.
 *)
Theory o2StretchLe44Trial
Ancestors
  loadElimCorrectness loadElimSites o2FmpLoweringHandoffDefs
  o2MiddleStretchDefs o1PassContract venomPassSchedule venomWf
  o2ScfgDjumpInvariantDefs o2FnRowCheck invokeCopyFwdCommonDefs pred_set

(* TRIAL (i): dynamic separation at one entry state survives each pass from
   39 to 43. *)
Theorem mid_dyn_sep_carry:
  39 <= p /\ p <= 43 /\ MEM g (ctx_fn_names C) /\
  lookup_function g (stretch_ctx C form (p - 1) g).ctx_functions =
    SOME (form (p - 1) g) /\
  lookup_function g (stretch_ctx C form p g).ctx_functions = SOME (form p g) /\
  fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp (form (p - 1) g) out /\
  out.fpo_function = form p g /\ (p = 39 ==> ir_supply_inst_ok sp) /\
  o1_fn_shape_at ShapeO2 (stretch_ctx C form (p - 1) g) (form (p - 1) g) /\
  o2_fn_row_djmp_inv (p - 1) (form (p - 1) g) /\
  (!k. 37 <= k /\ k <= 56 ==> callee_first names (MAP (form k) (ctx_fn_names C))) /\
  fn_entry_state (form (p - 1) g) s /\ fn_entry_state (form p g) s /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  (p = 39 ==>
   ?runner.
     DISJOINT (COMPL {runner}) (icf_multi_defined_vars (form 38 g)) /\
     !i. MEM i (fn_insts (form 38 g)) /\ MEM (Var runner) i.inst_operands ==>
         (i.inst_opcode = BUMP /\
          ?size. i.inst_operands = [Var runner; size] /\ size <> Var runner) \/
         (i.inst_opcode = INVOKE /\
          ?front. i.inst_operands = front ++ [Var runner] /\
                  ~MEM (Var runner) front)) /\
  dyn_sep_guard (stretch_ctx C form (p - 1) g) (form (p - 1) g) s ==>
  dyn_sep_guard (stretch_ctx C form p g) (form p g) s
Proof
  cheat
QED

(* TRIAL (i): with no ALLOCA the static site facts are vacuous, so the
   LoadElimination site fact is dynamic separation. *)
Theorem le_sites_ok_dyn_sep_guard:
  wf_function fn /\ ssa_form fn /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) /\
  dyn_sep_guard X fn s ==>
  le_sites_ok X fn s
Proof
  strip_tac >>
  `alloca_roots fn = {} /\ le_static_ids fn = {}` by
    (simp[pointerConfinedDefsTheory.alloca_roots_def,le_static_ids_def,pred_setTheory.EXTENSION] >> fs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  `ptr_bp_origins fn (bp_analyze (cfg_analyze fn) fn)` by
    metis_tac[le_unbounded_bp_origins] >>
  fs[le_sites_ok_def,dyn_sep_guard_def,le_static_sites_ok_def,listTheory.EVERY_MEM,
     pairTheory.FORALL_PROD] >>
  rpt strip_tac >>
  simp[le_static_access_ok_def] >> rpt strip_tac >>
  `ptr_bp_alloc_roots fn aid SUBSET alloca_roots fn` by
    metis_tac[concretizePtrBPOriginsTheory.ptr_bp_alloc_roots_static] >>
  `ptr_bp_alloc_roots fn aid = {}` by metis_tac[pred_setTheory.SUBSET_EMPTY] >>
  fs[concretizePtrBPOriginsTheory.ptr_bp_origins_def,concretizePtrTaggedOriginsTheory.pointer_derived_vars_empty] >>
  qpat_x_assum `!v aid off. _ ==> _` (qspecl_then [`v`,`aid`,`delta`] mp_tac) >>
  simp[concretizePtrTaggedOriginsTheory.pointer_derived_vars_empty]
QED

(* TRIAL (ii): a terminating LoadElimination run has a source run that does
   not error at the same fuel. *)
Theorem load_elim_backward_half:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> MEMTOP) /\
  EVERY (\f. !inst. MEM inst (fn_insts f) ==> inst.inst_opcode <> MEMTOP)
    X.ctx_functions /\
  ir_supply_covers_fn su fn /\
  FINITE R /\ affine_pointer_ops fn R /\
  (!inst out rest.
     MEM inst (fn_insts fn) /\
     (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
      inst.inst_opcode = BUMP) /\
     inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok fn R /\ non_ptr_store_ok fn R /\
  fn_entry_state fn s /\ ~s.vs_call_ctx.cc_static /\
  le_sites_ok X fn s /\
  terminates (run_blocks fuel X (FST (load_elim_function_supplied su fn)) s) ==>
  terminates (run_blocks fuel X fn s)
Proof
  strip_tac >>
  mp_tac (Q.INST [`C` |-> `X`,`R` |-> `R`] loadElimRoundCompositionTheory.le_load_elim_supplied_run) >>
  impl_tac >-
    (fs[listTheory.EVERY_MEM] >> rpt conj_tac >>
     FIRST [first_assum ACCEPT_TAC,metis_tac[loadElimRoundNamesTheory.le_round_name_bound_covers_fn]]) >>
  Cases_on `run_blocks fuel X fn s` >>
  Cases_on `run_blocks fuel X (FST (load_elim_function_supplied su fn)) s` >>
  fs[stateEquivTheory.lift_result_def,passSimulationDefsTheory.terminates_def]
QED
