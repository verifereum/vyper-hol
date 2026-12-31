Theory concretizeAllocationFree
Ancestors
  ptrStaticDiscipline
  concretizePtrRow
  passTransform
  o1PassContract venomPassDispatcher
  concretizeMemLocDefs concretizeMemLocTransitionProofs
  staticLayoutAllocatorProofs ptrDisciplineEmptyTaint ptrDiscipline
  passSharedDefs passSharedProps passSimulationDefs venomInst list pred_set finite_map
  fmpRestoreEraseProps

(* The map may be partial: a missing entry rewrites to NOP, not ALLOCA.
   Only malformed outputs could leave ALLOCA, and checked items exclude them. *)
Theorem concretize_inst_opcode_property:
  P ASSIGN /\ P NOP /\
  (inst.inst_opcode <> ALLOCA ==> P inst.inst_opcode) /\
  (inst.inst_opcode = ALLOCA ==> ?out. inst.inst_outputs = [out]) ==>
  P (concretize_inst_with_positions positions inst).inst_opcode
Proof
  strip_tac >> Cases_on `inst.inst_opcode = ALLOCA` >>
  gvs[concretize_inst_with_positions_def] >>
  CASE_TAC >> simp[mk_assign_inst_def, mk_nop_inst_def]
QED

Theorem static_alloca_items_single_output:
  static_alloca_items fn = SOME items /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = ALLOCA ==> ?out. inst.inst_outputs = [out]
Proof
  strip_tac >> drule_all static_alloca_items_ALLOCA_exact >>
  strip_tac >>
  gvs[exact_static_alloca_def, exact_static_alloca_size_def, AllCaseEqs()]
QED

Theorem fn_insts_map_instructions:
  fn_insts (function_map_transform (block_map_transform f) fn) =
  MAP f (fn_insts fn)
Proof
  simp[function_map_transform_def, fn_insts_def] >>
  qspec_tac (`fn.fn_blocks`, `blocks`) >> Induct >>
  simp[fn_insts_blocks_def, block_map_transform_def, MAP_APPEND]
QED

Theorem concretize_function_opcode_property:
  static_alloca_items fn = SOME items /\ P ASSIGN /\ P NOP /\
  (!inst. MEM inst (fn_insts fn) /\ inst.inst_opcode <> ALLOCA ==>
          P inst.inst_opcode) ==>
  EVERY (\inst. P inst.inst_opcode)
    (fn_insts (concretize_function_with_positions positions fn))
Proof
  simp[EVERY_MEM, concretize_function_with_positions_def,
       fn_insts_map_instructions, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >>
  irule concretize_inst_opcode_property >> simp[] >>
  metis_tac[static_alloca_items_single_output]
QED

Theorem concretize_function_in_context_opcode_property:
  concretize_function_fuel_in_context fuel ctx reserved fn = SOME fn' /\
  P ASSIGN /\ P NOP /\
  (!inst. MEM inst (fn_insts fn) /\ inst.inst_opcode <> ALLOCA ==>
          P inst.inst_opcode) ==>
  EVERY (\inst. P inst.inst_opcode) (fn_insts fn')
Proof
  simp[concretize_function_fuel_in_context_def] >>
  Cases_on `fn_has_static_layout fn`
  >- (rpt strip_tac >>
      gvs[fn_has_alloca_def, EXISTS_MEM, is_alloca_op_def, EVERY_MEM] >>
      metis_tac[is_alloca_op_def]) >>
  Cases_on `if imported_mems_used ctx fn = [] ==> fn_needs_liveness_allocation fn then
              compute_function_layout_fuel_in_context fuel ctx reserved fn
            else compute_function_layout_eval reserved fn`
  >- simp[] >>
  rpt strip_tac >> gvs[] >>
  `?items. static_alloca_items fn = SOME items` by
    (Cases_on `fn_needs_liveness_allocation fn \/ imported_mems_used ctx fn <> []` >>
     gvs[compute_function_layout_fuel_in_context_def,
         compute_function_layout_eval_def, complete_alloc_positions_def,
         AllCaseEqs()]) >>
  `EVERY (\inst. P inst.inst_opcode)
    (fn_insts (concretize_function_with_positions x.cl_positions fn))` by
    (irule concretize_function_opcode_property >> metis_tac[]) >>
  Cases_on `ctx.ctx_entry = SOME fn.fn_name` >>
  gvs[apply_context_concretize_layout_def, apply_concretize_layout_def,
      fn_insts_def]
QED

Theorem concretize_fn_pass_opcode_property:
  fn_pass_step rpolicy (CFP_Simple VP_ConcretizeMemLoc) observed s fn out /\
  P ASSIGN /\ P NOP /\
  (!inst. MEM inst (fn_insts fn) /\ inst.inst_opcode <> ALLOCA ==>
          P inst.inst_opcode) ==>
  EVERY (\inst. P inst.inst_opcode) (fn_insts out.fpo_function)
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_concretize] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >>
  irule concretize_function_in_context_opcode_property >> metis_tac[]
QED

Theorem no_dalloca_excludes_restore[local]:
  pre_fmp_syntax_ok fn /\ MEM i (fn_insts fn) /\
  EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn) ==>
  i.inst_opcode <> SETFMP
Proof
  strip_tac >> spose_not_then assume_tac >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
  `MEM alloc (fn_insts fn)` by metis_tac[MEM, MEM_FILTER] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem concretize_stage_allocation_free_sources:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc) view C C' /\
  (!fn. MEM fn C.ctx_functions ==> ?P. fn_concretize_ptr_ok P fn) /\ ~ctx_has_dalloca C ==>
  EVERY (\fn. EVERY (\inst. allocation_free_opcode inst.inst_opcode)
                      (fn_insts fn)) C'.ctx_functions
Proof
  simp[ctx_pass_stage_def, LIST_REL_EL_EQN] >> strip_tac >>
  simp[EVERY_EL] >> qx_gen_tac `n` >> strip_tac >>
  `n < LENGTH C.ctx_functions` by simp[] >>
  qpat_x_assum `!n. _ ==> ?observed s out. _`
    (qspec_then `n` mp_tac) >> simp[] >> strip_tac >>
  qabbrev_tac `src = EL n C.ctx_functions` >>
  `MEM src C.ctx_functions` by simp[Abbr `src`, EL_MEM] >>
  qpat_x_assum `!fn. MEM fn C.ctx_functions ==> _`
    (qspec_then `src` mp_tac) >> simp[] >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> DALLOCA) (fn_insts src)` by
    (fs[ctx_has_dalloca_def, EXISTS_MEM, EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\i. allocation_free_opcode i.inst_opcode) (fn_insts out.fpo_function)`
    suffices_by simp[EVERY_EL] >>
  `allocation_free_opcode ASSIGN /\ allocation_free_opcode NOP` by
    simp[allocation_free_opcode_def] >>
  irule concretize_fn_pass_opcode_property >>
  simp[] >>
  qexistsl_tac [`src`, `observed`, `rpolicy`, `s`] >>
  simp[] >> gen_tac >> strip_tac >>
  `inst.inst_opcode <> DALLOCA` by (fs[EVERY_MEM] >> simp[]) >>
  Cases_on `inst.inst_opcode = SETFMP`
  >- (`pre_fmp_syntax_ok src` by
        (qpat_x_assum `fn_concretize_ptr_ok P src`
           (strip_assume_tac o REWRITE_RULE[fn_concretize_ptr_ok_def, fn_static_o2_ptr_ok_def]) >>
         qpat_x_assum `!i. MEM i (fn_insts src) ==> _`
           (qspec_then `inst` mp_tac) >> simp[]) >>
      drule_all no_dalloca_excludes_restore >> simp[]) >>
  drule_all fn_concretize_ptr_ok_non_setfmp >> simp[allocation_free_opcode_def]
QED

Theorem concretize_stage_allocation_free:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc) view C C' /\
  ptr_discipline F lo C vs /\ ~ctx_has_dalloca C ==>
  EVERY (\fn. EVERY (\inst. allocation_free_opcode inst.inst_opcode)
                      (fn_insts fn)) C'.ctx_functions
Proof
  strip_tac >>
  `!fn. MEM fn C.ctx_functions ==> ?P. fn_concretize_ptr_ok P fn` by
    (fs[ptr_discipline_def, EVERY_MEM] >> metis_tac[fn_ptr_ok_concretize_ptr_ok]) >>
  drule_all concretize_stage_allocation_free_sources >> simp[]
QED

Theorem concretize_stage_output_taint:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc) view C C' /\
  ptr_discipline F lo C vs /\ ~ctx_has_dalloca C /\ o1_run_state_ok vs ==>
  taint_within F D C' vs
Proof
  strip_tac >> irule allocation_free_taint_within >> conj_tac
  >- gvs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  irule concretize_stage_allocation_free >> metis_tac[]
QED
