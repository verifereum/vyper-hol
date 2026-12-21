(*
 * Backward progress for FmpLowering's coverage (fmpStageCoverage).  The
 * coverage runs over the target's reachable states, but the stage's step
 * lemmas go forward from a source step that terminates.  These lemmas
 * give that source step from the target's: at a related point the source
 * step does not fail, and a jump's target block can be entered.
 * fmpStageCoverCall does calls, returns and the context entry.
 *
 * TOP-LEVEL:
 *   fmp_stage_src_defined      - source operands are defined at a point
 *   fmp_stage_back_kept        - a kept instruction's source step terminates
 *   fmp_stage_back_fmp_ops     - DALLOCA and RETPC_PARAM never fail
 *   fmp_stage_back_block_entry - a jump's target block can be entered
 *)
Theory fmpStageCoverBack
Ancestors
  fmpStageOpBase fmpStageRel o1PassContract ptrDiscipline contextCodegenRel
  o2UnitShapeDefs o2UnitShapeProps unitTransformDefs passSimulationDefs venomExecSemantics venomState venomInst
  simplifyCfgAvailability o1ContractSimplifyCfgSrcFrame o2PassContract ptrSafeRun
  finite_map words list venomWf venomWfProps
  makeSsaCurrentLockstep makeSsaCurrentPhiBatchRuntime analysisSimProofsBase
  venomExecProofs rich_list
  fmpStageCallArity fmpStageCoverBackParam fmpStageCoverBackKeptOps
  o1PassLift simplifyCfgSimTools contextActiveInstProps contextCodegenRelProps fnBlockBodyHelpers
  venomInstProofs dftGasToListReachBoundary unitShapeDefs stackPlanTypes

Theorem fmp_frame_src_entry:
  o1_ctx_shape_at shape C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  frame_reachable F vs C stk PG G tn fn inst s ==>
  wf_function fn /\ fn_inst_wf fn /\
  ?r. fn_entry_state fn r /\ frame_reach C fn r inst s
Proof
  strip_tac >>
  `!f. MEM f C.ctx_functions ==> wf_function f /\ fn_inst_wf f` by
    (qpat_x_assum `o1_ctx_shape_at _ _` mp_tac >> Cases_on `shape` >>
     simp[o1_ctx_shape_at_def, o1_ctx_shape_def, o1_fn_shape_at_def,
          o1_fn_shape_def, EVERY_MEM]) >>
  `!nm f. lookup_function nm C.ctx_functions = SOME f ==> wf_function f` by
    metis_tac[lookup_function_MEM] >>
  drule frame_reachable_functions_member >> strip_tac >>
  drule_all scfg_frame_reachable_entry_root >> metis_tac[]
QED

Theorem fmp_stage_src_live:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s ==>
  ~s.vs_halted
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO1 C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[fmp_stage_ctx_instance, fmp_stage_context_def, o1_initial_state_ok_def] >>
  drule_all fmp_frame_src_entry >> strip_tac >>
  drule supply_frame_reach_not_halted >> fs[fn_entry_state_def]
QED

Theorem fmp_frame_src_defined:
  o1_ctx_shape_at shape C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  fn_defs_reach_uses fn /\ frame_reachable F vs C stk PG G tn fn inst s /\
  inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands ==>
  IS_SOME (lookup_var v s)
Proof
  strip_tac >>
  drule_all fmp_frame_src_entry >> strip_tac >>
  irule scfg_frame_operand_defined >> metis_tac[]
QED

Theorem fmp_stage_src_defined:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands ==>
  IS_SOME (lookup_var v s)
Proof
  strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `o1_ctx_shape_at ShapeO1 C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
   fn_defs_reach_uses fn` by
    fs[fmp_stage_ctx_def, o1_run_state_ok_def, o1_initial_state_ok_def,
       make_ssa_input_ok_def] >>
  irule fmp_frame_src_defined >> metis_tac[]
QED

(* Why it holds: the target steps the same inst, so shape errors match;
   source Var operands are defined (fmp_stage_src_defined) and labels
   agree.  inst_shape_ok bans DJMP; retpc_shape_ok gives RET operands.
   The value-dependent risk is PARAM's index: fmp_params_rel gives only
   LENGTH s <= LENGTH t.  A callee with a root has the pre-root conjunct
   LENGTH s.vs_params = LENGTH (fn_user_param_insts fn); for a root-less
   callee the source frame's params are the call's args, and the caller's
   lowering checked invoke_raw_input_layout_ok (fmpLowerDefsScript). *)
Theorem fmp_stage_back_kept:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  terminates (step_inst k' C' inst t) ==>
  terminates (step_inst k C inst s)
Proof
  strip_tac >>
  Cases_on `inst.inst_opcode = PARAM`
  >- (`!stk0 PG0 G0 tn0 caller inv st name args callee.
         frame_reachable F vs C stk0 PG0 G0 tn0 caller inv st /\
         active_inst caller inv st /\ inv.inst_opcode = INVOKE /\
         inv.inst_operands = Label name::args /\
         lookup_function name C.ctx_functions = SOME callee ==>
         LENGTH (fn_user_param_insts callee) <= LENGTH args` by
        (rpt strip_tac >>
         rename1 `iv.inst_operands = Label name::args` >>
         `MEM caller C.ctx_functions /\ MEM iv (fn_insts caller)` by
           metis_tac[fmp_stage_frame_facts] >>
         `decode_invoke iv = SOME (name,args)` by simp[decode_invoke_def] >>
         `LENGTH args = LENGTH (fn_user_param_insts callee)` by
           metis_tac[fmp_stage_invoke_arity] >>
         simp[]) >>
      drule_all fmp_stage_back_param_conditional >> simp[]) >>
  `!v. MEM (Var v) inst.inst_operands ==> IS_SOME (lookup_var v s)` by
    (rpt strip_tac >> irule fmp_stage_src_defined >>
     metis_tac[MEM]) >>
  drule_all fmp_stage_back_kept_nonparam >> simp[]
QED

(* Why it holds: inst_wf fixes DALLOCA as [size_op],[out] and
   RETPC_PARAM as [Lit idx],[out]; RETPC_PARAM has no bound check, and
   DALLOCA's operand is defined (fmp_stage_src_defined) and not a Label. *)
Theorem fmp_ops_step_terminates_at:
  inst_wf inst /\ inst_shape_ok_at shape inst /\
  MEM inst.inst_opcode [DALLOCA; RETPC_PARAM] /\
  (!v. MEM (Var v) inst.inst_operands ==> IS_SOME (lookup_var v s)) ==>
  terminates (step_inst k C inst s)
Proof
  strip_tac >>
  fs[MEM] >>
  gvs[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute] >>
  simp[step_inst_non_invoke, step_inst_base_def, terminates_def] >>
  rename1 `inst.inst_operands = [size_op]` >>
  Cases_on `size_op` >> simp[eval_operand_def] >>
  gvs[inst_shape_ok_at_regular_opcode, unitShapeDefsTheory.inst_shape_ok_def,
      unitShapeDefsTheory.label_positions_ok_def,
      stackPlanTypesTheory.is_label_operand_def] >>
  rename1 `inst.inst_operands = [Var v]` >>
  Cases_on `lookup_var v s` >> fs[]
QED

Theorem fmp_stage_back_fmp_ops:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  MEM inst.inst_opcode [DALLOCA; RETPC_PARAM] ==>
  terminates (step_inst k C inst s)
Proof
  strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `venomWf$inst_wf inst` by
    (fs[o1_fn_shape_def, venomWfTheory.fn_inst_wf_def,
        active_inst_def] >> metis_tac[MEM_EL]) >>
  `unitShapeDefs$inst_shape_ok inst` by
    (fs[o1_fn_shape_def, unitShapeDefsTheory.fn_shape_ok_def, EVERY_MEM] >>
     metis_tac[]) >>
  irule (Q.INST [`shape` |-> `ShapeO1`] fmp_ops_step_terminates_at) >>
  simp[] >> rpt strip_tac >>
  `inst.inst_opcode <> PHI` by fs[MEM] >>
  drule_all fmp_stage_src_defined >> simp[]
QED

Theorem fmp_frame_back_block_entry:
  wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\ fn_phis_cover_preds fn /\
  fn_entry_state fn r /\ frame_reach C fn r bi sb /\ active_inst fn bi sb /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  MEM lbl (MAP (\bb. bb.bb_label) fn.fn_blocks) ==>
  ?s1 inst. enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1
Proof
  strip_tac >>
  `is_terminator bi.inst_opcode` by
    (fs[is_terminator_def] >> metis_tac[]) >>
  `~sb.vs_halted` by
    (drule o1PassLiftTheory.supply_frame_reach_not_halted >>
     fs[o1PassLiftTheory.fn_entry_state_def]) >>
  `~(jump_to lbl sb).vs_halted` by simp[jump_to_def] >>
  drule_all lockstep_active_terminator_edge >> strip_tac >>
  drule_all scfg_frame_path_endpoint >> strip_tac >>
  rename1 `scfg_path_defined fn path pred_bb (LENGTH pred_bb.bb_instructions) _` >>
  `?bb. lookup_block lbl fn.fn_blocks = SOME bb` by
    metis_tac[dfAnalyzeProofsTheory.lookup_block_exists] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `?s_phi. eval_phis (jump_to lbl sb) bb.bb_instructions = OK s_phi` by
    (irule current_phi_batch_success_all >> rpt strip_tac >>
     rename1 `MEM phiinst bb.bb_instructions` >>
     `inst_wf phiinst` by
       (fs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
     `phi_well_formed phiinst.inst_operands /\ LENGTH phiinst.inst_outputs = 1` by
       (qpat_x_assum `inst_wf phiinst` mp_tac >> simp[inst_wf_def]) >>
     `?v. MEM (sb.vs_current_bb,v) (phi_pairs phiinst.inst_operands)` by
       (fs[fn_phis_cover_preds_def, jump_to_def] >> metis_tac[]) >>
     drule phi_pairs_resolve_phi_some >> strip_tac >>
     drule_all resolve_phi_well_formed >> strip_tac >>
     qpat_x_assum `op = Var var` SUBST_ALL_TAC >>
     `IS_SOME (lookup_var var (jump_to lbl sb))` by
       (irule scfg_phi_edge_defined >>
        qexistsl_tac [`bb`, `fn`, `phiinst`, `path`, `pred_bb`] >>
        simp[] >>
        `MEM pred_bb fn.fn_blocks /\ pred_bb.bb_label = sb.vs_current_bb` by
          metis_tac[lookup_block_MEM, lookup_block_label] >>
        fs[jump_to_def] >> metis_tac[resolve_phi_pair]) >>
     Cases_on `phiinst.inst_outputs` >> gvs[] >>
     fs[eval_one_phi_def, jump_to_def, eval_operand_def] >>
     qmatch_goalsub_abbrev_tac `lookup_var var state` >>
     Cases_on `lookup_var var state` >> gvs[]) >>
  `enters_block fn (jump_to lbl sb)
     (s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (simp[enters_block_def, jump_to_def] >>
     qexists_tac `s_phi` >> fs[jump_to_def]) >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions` by
    (spose_not_then assume_tac >>
     `phi_prefix_length bb.bb_instructions = LENGTH bb.bb_instructions` by
       (mp_tac (Q.SPEC `bb.bb_instructions` phi_prefix_length_le) >> decide_tac) >>
     mp_tac (Q.SPEC `bb.bb_instructions` phi_prefix_no_terminator) >>
     gvs[bb_well_formed_def, EVERY_MEM] >>
     simp[EXISTS_MEM] >> qexists_tac `LAST bb.bb_instructions` >>
     Cases_on `bb.bb_instructions` >> gvs[MEM_LAST]) >>
  `s_phi.vs_current_bb = lbl` by
    (drule eval_phis_only_updates_vs_vars >>
     disch_then (fn th => once_rewrite_tac[th]) >> simp[jump_to_def]) >>
  qexistsl_tac [`s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions`,
    `EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions`] >>
  simp[active_inst_def] >> qexists_tac `bb` >>
  simp[get_instruction_def]
QED

Theorem fmp_stage_back_block_entry:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn bi sb /\ active_inst fn bi sb /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  MEM lbl (MAP (\bb. bb.bb_label) fn.fn_blocks) ==>
  ?s1 inst. enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1
Proof
  strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `fn_defs_reach_uses fn /\ fn_phis_cover_preds fn` by fs[make_ssa_input_ok_def] >>
  `o1_ctx_shape_at ShapeO1 C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[fmp_stage_ctx_def, o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all fmp_frame_src_entry >> strip_tac >>
  drule_all fmp_frame_back_block_entry >> simp[]
QED

Theorem fmp_source_forward_operands[local]:
  wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\
  fn_entry_state fn r /\ frame_reach C fn r inst s /\ inst_shape_ok_at shape inst /\
  MEM inst.inst_opcode [RETURNDATACOPY; ASSIGN; REVERT] ==>
  inst_wf inst /\ EVERY (\op. IS_SOME (eval_operand op s)) inst.inst_operands
Proof
  strip_tac >>
  `active_inst fn inst s` by metis_tac[frame_reach_active] >>
  `inst_shape_ok inst` by
    (`~MEM inst.inst_opcode [DJMP; OFFSET; CODECOPY; ADD]` by fs[MEM] >>
     fs[inst_shape_ok_at_regular_opcode]) >>
  `~MEM inst.inst_opcode [JMP; JNZ; PHI; INVOKE; ADD; CODECOPY]` by fs[MEM] >>
  `EVERY (\op. ~is_label_operand op) inst.inst_operands` by
    metis_tac[label_positions_ok_other, inst_shape_ok_def] >>
  conj_tac >- metis_tac[active_inst_wf] >>
  `inst.inst_opcode <> PHI` by fs[MEM] >>
  simp[EVERY_MEM] >> Cases >> simp[eval_operand_def] >> rpt strip_tac
  >- (drule_all scfg_frame_operand_defined >> simp[]) >>
  fs[EVERY_MEM] >> res_tac >> gvs[is_label_operand_def]
QED

Theorem fmp_source_forward_suffix[local]:
  !n s inst.
    wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\
    fn_entry_state fn r /\ frame_reach C fn r inst s /\
    EVERY (inst_shape_ok_at shape) (fn_insts fn) /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME inst /\ j = s.vs_inst_idx + n /\
    get_instruction bb j = SOME ri /\ ri.inst_opcode = REVERT /\
    (!i ii. s.vs_inst_idx <= i /\ i < j /\ get_instruction bb i = SOME ii ==>
      MEM ii.inst_opcode [RETURNDATACOPY; ASSIGN]) ==>
    ?reason u. exec_block k C bb s = Abort reason u
Proof
  Induct
  >- (rpt gen_tac >> simp[] >> strip_tac >> gvs[] >>
      `inst_shape_ok_at shape inst` by
        (fs[EVERY_MEM] >> metis_tac[active_inst_mem_fn_insts, frame_reach_active]) >>
      `MEM inst.inst_opcode [RETURNDATACOPY; ASSIGN; REVERT]` by simp[] >>
      drule_all fmp_source_forward_operands >> strip_tac >>
      gvs[inst_wf_def, LENGTH_EQ_NUM_compute, optionTheory.IS_SOME_EXISTS] >>
      simp[Once exec_block_def, step_inst_non_invoke, step_inst_base_opcode_eqs]) >>
  rpt gen_tac >> strip_tac >>
  `s.vs_inst_idx < j` by decide_tac >>
  (Q.SUBGOAL_THEN `MEM inst.inst_opcode [RETURNDATACOPY; ASSIGN]` assume_tac
   >- metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  `inst_shape_ok_at shape inst` by
    (fs[EVERY_MEM] >> metis_tac[active_inst_mem_fn_insts, frame_reach_active]) >>
  (Q.SUBGOAL_THEN `MEM inst.inst_opcode [RETURNDATACOPY; ASSIGN; REVERT]` assume_tac
   >- fs[MEM]) >>
  drule_all fmp_source_forward_operands >> strip_tac >>
  `(?v. step_inst k C inst s = OK v) \/ (?reason v. step_inst k C inst s = Abort reason v)` by
    (fs[MEM] >> gvs[inst_wf_def, LENGTH_EQ_NUM_compute, optionTheory.IS_SOME_EXISTS] >>
     simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >> IF_CASES_TAC >> simp[])
  >~ [`step_inst k C inst s = Abort _ _`] >- simp[Once exec_block_def] >>
  `~is_terminator inst.inst_opcode` by gvs[MEM, is_terminator_def] >>
  drule_all step_preserves_control_flow >> strip_tac >>
  rename1 `step_inst k C inst s = OK v` >>
  qabbrev_tac `next = v with vs_inst_idx := SUC s.vs_inst_idx` >>
  `next.vs_inst_idx <= j /\ j < LENGTH bb.bb_instructions` by
    (fs[Abbr `next`, get_instruction_def, AllCaseEqs()] >> decide_tac) >>
  `lookup_block next.vs_current_bb fn.fn_blocks = SOME bb` by simp[Abbr `next`] >>
  `?ii. get_instruction bb next.vs_inst_idx = SOME ii` by
    (simp[get_instruction_def] >> decide_tac) >>
  `active_inst fn ii next` by metis_tac[lookup_instruction_active] >>
  `frame_reach C fn r ii next` by
    (simp[Abbr `next`] >> irule (cj 2 frame_reach_rules) >> metis_tac[]) >>
  qpat_x_assum `!s inst. _ ==> ?reason u. _` (qspecl_then [`next`, `ii`] mp_tac) >>
  (impl_tac >- (
    simp[] >> rpt strip_tac >> fs[Abbr `next`] >>
    metis_tac[arithmeticTheory.LESS_EQ_TRANS, arithmeticTheory.LESS_EQ_SUC_REFL])) >>
  strip_tac >> simp[Once exec_block_def, Abbr `next`]
QED

Theorem fmp_frame_forward_abort:
  o1_ctx_shape_at shape C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  fn_defs_reach_uses fn /\ frame_reachable F vs C stk PG G tn fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx j ==>
  ?reason u. exec_block k C bb s = Abort reason u
Proof
  strip_tac >>
  `EVERY (inst_shape_ok_at shape) (fn_insts fn)` by
    (drule frame_reachable_functions_member >> strip_tac >>
     `o1_fn_shape_at shape C fn` by
       (Cases_on `shape` >> fs[o1_ctx_shape_at_def, o1_ctx_shape_def, EVERY_MEM]) >>
     `fn_shape_ok_at shape fn` by
       (Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
     fs[fn_shape_ok_at_components]) >>
  drule_all fmp_frame_src_entry >> strip_tac >>
  `active_inst fn inst s` by metis_tac[frame_reach_active] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[active_inst_lookup_distinct, optionTheory.SOME_11] >>
  qpat_assum `revert_forward_pair _ _ _`
    (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >>
  irule fmp_source_forward_suffix >>
  conj_tac >- (
    qexistsl_tac [`j`, `j - s.vs_inst_idx`, `inst2`] >>
    simp[] >> rpt strip_tac >>
    Cases_on `i = s.vs_inst_idx` >> gvs[] >>
    `s.vs_inst_idx < i` by decide_tac >> metis_tac[]) >>
  qexistsl_tac [`fn`, `inst`, `r`, `shape`] >>
  simp[] >> metis_tac[optionTheory.SOME_11]
QED
