(*
 * Scratch statements of the whole-context simulations of the passes that
 * have only a function-level one, and of AffineFolding.  Every Theorem
 * whose proof is `cheat` is a statement only, not a result.
 *
 * None takes o1_run_state_ok, whose ~cc_static fails at a static entry:
 * each names the state facts its proof uses, so one statement serves the
 * pass's run stage and the static chain.
 *
 * Suppliers of the premises all nine share:
 * - ctx_pass_stage: the consumer's own antecedent;
 * - entry_fn_no_return, wf_function, fn_inst_wf: o1_ctx_shape_at ShapeO2 C;
 * - no variables, not halted: o1_initial_state_ok.
 *)
Theory o2WholeContextSimScratch
Ancestors
  o2FnRowCheck o2PtrRow o2PassContract o1PassContract o1PassLift
  unitTransformDefs taintAgreeReadWindow loadElimSites ptrDiscipline
  dftRunRel mem2varDefs o2UnitShapeDefs fmpWfDefs irSupply
  venomPassSchedule venomPassDispatcher passSimulationDefs
  venomExecSemantics venomState venomInst venomWf list

(* The simulation of pass from C to C' at one state and one fuel, with the
   payload of a revert kept, under the function facts fns (of fn), the
   context facts ctxs and the state facts states. *)
fun sim pass fns ctxs states =
  mk_imp (list_mk_conj (
    [``ctx_pass_stage rpolicy ^pass view C C'``,
     ``!name fn. C.ctx_entry = SOME name /\
                 lookup_function name C.ctx_functions = SOME fn ==>
                 entry_fn_no_return fn``,
     ``EVERY (\fn. ^(list_mk_conj (``wf_function fn`` :: ``fn_inst_wf fn`` :: fns)))
         C.ctx_functions``]
    @ ctxs @ [``vs.vs_vars = FEMPTY``, ``~vs.vs_halted``] @ states),
  ``ctx_sim_fuel I D C C' vs vs /\
    !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
      ?t. run_context fuel C' vs = Abort Revert_abort t /\
          t.vs_returndata = s.vs_returndata``);

val ssa = ``wf_ssa fn``;

(* ===== Equal frames at every result: the landed fn_bisim_fuel lift ===== *)

(* af_stage_sim_fuel over the two conjuncts its proof takes of
   o1_run_state_ok.
   - wf_ssa: R8 at the inputs 3, 14, 46. *)
Theorem af_whole_context_sim:
  ^(sim ``CFP_Simple VP_AffineFolding`` [ssa] [] [])
Proof
  cheat
QED

(* From ao_transform_function_correct.
   - wf_ssa: R8 at the inputs 4, 15, 47;
   - o2_label_positions_ok: the shape;
   - ir_supply_inst_ok of each step's supply: the walk's supply part. *)
Theorem ao_whole_context_sim:
  ^(sim ``CFP_Simple VP_AlgebraicOptimization``
     [ssa, ``EVERY o2_label_positions_ok (fn_insts fn)``]
     [``LIST_REL (\fn fn'. ?observed s out.
          fn_pass_step rpolicy (CFP_Simple VP_AlgebraicOptimization) observed s fn out /\
          ir_supply_inst_ok s /\ out.fpo_function = fn')
        C.ctx_functions C'.ctx_functions``] [])
Proof
  cheat
QED

(* rta_pass_correct does not supply it: it is for a context without INVOKE,
   for the name-based transform and up to some common fuel.  Its block
   simulation has to be redone over the step's supply, at equal fuel.
   - fresh names: the step's supply covers the function. *)
Theorem rta_whole_context_sim:
  ^(sim ``CFP_Simple VP_RevertToAssert`` [] [] [])
Proof
  cheat
QED

(* From branch_opt_function_supply_correct.
   - wf_ssa: R8 at the input 45. *)
Theorem bo_whole_context_sim:
  ^(sim ``CFP_Simple VP_BranchOptimization`` [ssa] [] [])
Proof
  cheat
QED

(* cse_function_correct asks for no ALLOCA, DALLOCA or BUMP, which is not a
   fact at the input 33 (R11 starts at 37).  The site facts at every frame
   entry stand in for it, in LoadElimination's form.
   - wf_ssa: R8 at the inputs 33, 52;
   - le_sites_ok: at 33 as LoadElimination's at 16 and 25; at 52 none is
     stated for the whole context, only at a stretch context.
   le_sites_ok reads the static flag through the steps of its trace. *)
Theorem cse_whole_context_sim:
  ^(sim ``CFP_CSE cutoff`` [ssa] []
     [``!stk PG G tn fn inst u.
          frame_reachable_while F (\G tn fn inst u. T) vs C stk PG G tn fn inst u /\
          fn_entry_state fn u ==> le_sites_ok C fn u``])
Proof
  cheat
QED

(* ===== Aborts related more weakly than by equal frames ===== *)

(* From mm_function_correct; its reverts agree on the payload only.
   - wf_ssa, all_reachable: R8 and R7 at the input 42;
   - the calldata bound: a fact of the call context, which every callee
     entry keeps. *)
Theorem mm_whole_context_sim:
  ^(sim ``CFP_MemMerge F`` [ssa, ``all_reachable fn``] []
     [``LENGTH vs.vs_call_ctx.cc_calldata < dimword (:256)``])
Proof
  cheat
QED

(* From ac_transform_function_correct; its aborts agree up to gas readings
   and allocations.
   - wf_ssa: R8 at the input 48;
   - ctx_labels_bound: at the O1 shape dft_ctx_labels_bound, from
     code_layout_valid; the O2 form is owed.  It covers the landed premise:
     an instruction without effects that is no PHI and has a label operand
     is no INVOKE, CODECOPY, terminator or pseudo. *)
Theorem ac_whole_context_sim:
  ^(sim ``CFP_Simple VP_AssertCombiner`` [ssa] []
     [``ctx_labels_bound C vs.vs_labels``])
Proof
  cheat
QED

(* ===== Relations of their own ===== *)

(* From fmp_prune_fn_sim, whose shape premise is o1_fn_shape: the shape here
   is the O2 one, so its proof has to be read at that.  Source and target
   of a call get the same arguments, and the entry function has no
   parameter, so the two entry relations hold at equal states.
   - wf_ssa, canonical_param_prefix: R8 and R12 at the input 55;
   - ctx_invoke_param_arity_ok: every hidden and user parameter index is
     below the number of arguments; at 55 its supplier is owed. *)
Theorem fmp_prune_whole_context_sim:
  ^(sim ``CFP_Simple VP_FmpPrune``
     [``o1_fn_shape_at ShapeO2 C fn``, ssa, ``canonical_param_prefix fn``]
     [``ctx_invoke_param_arity_ok C``] [])
Proof
  cheat
QED

(* m2v_transform_function_correct is for the entry function alone, without
   INVOKE; here every function is rewritten.
   - wf_ssa: R8 at the input 8; m2v_fresh_names_disjoint: the row's
     conjunct that no name starts with alloca_;
   - m2v_promotable_wf, m2v_return_size_bounded: the two rows owed at 8;
   - empty memory, no allocations: o1_initial_state_ok;
   - raw_unit_memory_ok, ptr_discipline_of: src_inv_of F o2_ptr_ok D C vs.
   These last two read the static flag, by the steps of the run and by the
   taint step. *)
Theorem m2v_whole_context_sim:
  ^(sim ``CFP_Simple VP_Mem2Var``
     [ssa, ``m2v_fresh_names_disjoint fn``, ``m2v_promotable_wf fn``,
      ``m2v_return_size_bounded fn``] []
     [``vs.vs_memory = []``, ``vs.vs_allocas = FEMPTY``,
      ``raw_unit_memory_ok C vs``, ``?lo. ptr_discipline_of F o2_ptr_ok lo C vs``])
Proof
  cheat
QED
