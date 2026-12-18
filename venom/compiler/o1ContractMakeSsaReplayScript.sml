(*
 * The O1 dispatcher's MakeSSA step is make_ssa_current_fn run from a
 * supply that covers the function and whose used instruction ids are
 * below its next one (ir_supply_inst_ok), as the per-function MakeSSA
 * lemmas assume.  The dispatcher's supply covers the observed unit but
 * need not have the second property, so the step is replayed from one
 * that has both and gives the same function.
 *)
Theory o1ContractMakeSsaReplay
Ancestors
  makeSsaCurrentPlacementDefs
  o1PassContract makeSsaDefs venomPassSchedule irSupply
  unitShapeDefs unitTransformDefs venomWf venomInst list o1PassLift makeSsaCurrentSim
  makeSsaCurrentUsedInstIds venomFnScheduleRunner venomFnScheduleRunnerProps

Theorem make_ssa_pass_step_replay:
  fn_pass_step rpolicy (CFP_Simple VP_MakeSSA) observed s fn out ==>
  ?t t'. ir_supply_covers_fn t fn /\ ir_supply_inst_ok t /\
    make_ssa_current_fn t fn = (out.fpo_function,t')
Proof
  simp[fn_pass_step_def] >> strip_tac >>
  drule venomFnScheduleRunnerPropsTheory.lookup_unique_function_member >>
  strip_tac >>
  `ir_supply_covers_fn s fn` by
    (gvs[ir_supply_covers_unit_def, ir_supply_covers_fn_def, list_subset_def,
       unit_ir_inst_ids_def, unit_ir_vars_def, unit_ir_labels_def,
       listTheory.EVERY_MEM, listTheory.MEM_FLAT, listTheory.MEM_MAP,
       PULL_EXISTS] >> metis_tac[]) >>
  Cases_on `make_ssa_current_fn s fn` >> gvs[] >>
  drule makeSsaCurrentUsedInstIdsTheory.make_ssa_current_fn_used_inst_ids >>
  disch_then (qspec_then `fn_ir_inst_ids fn` strip_assume_tac) >>
  qexists_tac `s with irs_used_inst_ids := fn_ir_inst_ids fn` >>
  gvs[ir_supply_covers_fn_def, list_subset_def, ir_supply_inst_ok_def,
      listTheory.EVERY_MEM]
QED

(* ===== The stage's functions ===== *)

Theorem make_ssa_stage_functions:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' ==>
  C'.ctx_entry = C.ctx_entry /\
  C'.ctx_global_reserved = C.ctx_global_reserved /\
  LIST_REL (\fn fn'. ?t t'.
    ir_supply_covers_fn t fn /\ ir_supply_inst_ok t /\
    make_ssa_current_fn t fn = (fn',t'))
    C.ctx_functions C'.ctx_functions
Proof
  simp[ctx_pass_stage_def] >> strip_tac >> simp[] >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  rpt strip_tac >> gvs[] >> drule make_ssa_pass_step_replay >> simp[]
QED

(* The n-th output function is MakeSSA's run on the n-th input one, which
   meets the per-function lemmas' premises. *)
Theorem make_ssa_stage_el:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  n < LENGTH C.ctx_functions ==>
  make_ssa_precondition (EL n C.ctx_functions) /\
  fn_inst_wf (EL n C.ctx_functions) /\ wf_function (EL n C.ctx_functions) /\
  first_block_no_preds (EL n C.ctx_functions) /\
  first_block_no_phi (EL n C.ctx_functions) /\
  ?t t'. ir_supply_covers_fn t (EL n C.ctx_functions) /\
    ir_supply_inst_ok t /\
    make_ssa_current_fn t (EL n C.ctx_functions) = (EL n C'.ctx_functions,t')
Proof
  strip_tac >> drule make_ssa_stage_functions >> strip_tac >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by metis_tac[MEM_EL] >>
  `o1_fn_shape C (EL n C.ctx_functions) /\
   make_ssa_precondition (EL n C.ctx_functions)` by
    metis_tac[o1_ctx_shape_def, EVERY_MEM] >>
  gvs[o1_fn_shape_def, LIST_REL_EL_EQN]
QED

Theorem make_ssa_stage_length:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' ==>
  LENGTH C'.ctx_functions = LENGTH C.ctx_functions
Proof
  strip_tac >> drule make_ssa_stage_functions >> strip_tac >>
  imp_res_tac LIST_REL_LENGTH >> simp[]
QED

Theorem make_ssa_stage_bisim:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions ==>
  ctx_bisim C C'
Proof
  strip_tac >> irule fn_bisim_ctx_bisim >>
  drule make_ssa_stage_length >> strip_tac >>
  simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
  drule_all make_ssa_stage_el >> strip_tac >>
  irule make_ssa_current_fn_fn_bisim >> gvs[make_ssa_precondition_def] >>
  metis_tac[]
QED
