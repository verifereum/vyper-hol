(*
 * FmpLowering's O1 pass contract (o1_contract_fmp_lowering).  The step
 * half is fmpStepContract's.  The stage half is assembled here from the
 * stage simulation (fmpStageRunner) and the lowered memory phase
 * (fmpStageCoverage), at the raw input state: the real state with its
 * free-memory pointer fields set to the raw run's fmp.
 *
 * TOP-LEVEL:
 *   fmp_lowering_run_contract_gas - the stage half, row 3 to row 4
 *   o1_contract_fmp_lowering      - the pass contract
 *)
Theory o1ContractFmpLowering
Ancestors
  o1PassContract o1ScheduleDecomp fmpLowerDefs fmpAnalysisDefs
  venomPassDispatcher venomFnScheduleRunner venomPassSchedule
  venomCompilerTypes venomState venomInst o1ComposeSupport fmpStepContract
  fmpStageRunner fmpStageCoverage list
  o1RequestContract fcgDefs ctxLookupAgreeHelpers fmpAnalysisProps
  fmpStageFmpStepsCallAbi ctxSealAgree
  fmpStageRel ptrDiscipline passSimulationDefs

(* The analysis gives an FMP-free function with sealed F/F callees no
   need and no publication. *)
Theorem fmp_info_valid_seal_only[local]:
  fmp_info_valid ctx infos /\ MEM fn ctx.ctx_functions /\
  fn.fn_fmp_signature = NONE /\ no_raw_fmp_ops fn /\
  (!name g. MEM name (fn_invoke_targets fn) /\
     lookup_function name ctx.ctx_functions = SOME g ==>
     g.fn_fmp_signature =
       SOME <| fms_has_fmp_param := F; fms_publishes := F |>) /\
  FLOOKUP infos fn.fn_name = SOME info ==>
  ~info.fi_needs_fmp /\ ~info.fi_publishes_fmp
Proof
  strip_tac >> fs[fmp_info_valid_def] >>
  first_x_assum (qspec_then `fn` mp_tac) >> simp[] >> strip_tac >>
  drule fmp_join_target_info_unneeded >> impl_tac
  >- (rpt strip_tac >>
      gvs[fmp_function_targets_def, AllCaseEqs()] >>
      drule_all fmp_resolve_targets_lookup >> strip_tac >>
      rename1 `lookup_function t ctx.ctx_functions = SOME g` >>
      drule_all fmp_collect_invokes_targets >> strip_tac >>
      `g.fn_fmp_signature =
         SOME <| fms_has_fmp_param := F; fms_publishes := F |>`
        by (qpat_x_assum `!name g. _` (qspecl_then [`t`, `g`] mp_tac) >>
            simp[fn_invoke_targets_def, fcg_scan_function_def]) >>
      `MEM g ctx.ctx_functions /\ g.fn_name = t`
        by metis_tac[lookup_function_MEM, lookup_function_selected_name] >>
      first_x_assum drule >> simp[fmp_info_of_signature_def]) >>
  simp[fmp_direct_info_no_raw, fmp_info_bottom_def]
QED

(* Why: with no FMP opcode the direct info is bottom; every analysed
   target is an INVOKE label, so one of fn_invoke_targets, and resolves
   to a sealed function whose info is its signature's, here bottom; so
   fn's info is bottom, the pass takes the seal-only branch (or fails),
   and the seal writes needs = F, publishes = F. *)
Theorem fmp_lower_function_seal_only:
  fmp_lower_function ctx s fn = SOME (fn',s') /\
  fn.fn_fmp_signature = NONE /\ no_raw_fmp_ops fn /\
  (!name g. MEM name (fn_invoke_targets fn) /\
     lookup_function name ctx.ctx_functions = SOME g ==>
     g.fn_fmp_signature =
       SOME <| fms_has_fmp_param := F; fms_publishes := F |>) ==>
  fn' = fn with fn_fmp_signature :=
          SOME <| fms_has_fmp_param := F; fms_publishes := F |> /\
  s' = s
Proof
  strip_tac >>
  gvs[fmp_lower_function_def, fmp_lower_function_with_info_def,
      AllCaseEqs()] >>
  `MEM fn ctx.ctx_functions`
    by (fs[fmp_lower_input_def] >> metis_tac[lookup_function_MEM]) >>
  drule_all fmp_info_valid_seal_only >> strip_tac >> gvs[] >>
  gvs[fmp_checked_seal_def, fmp_seal_def, AllCaseEqs()] >>
  simp[venomInstTheory.ir_function_component_equality]
QED

(* A callee named by an output function of the stage resolves there. *)
Theorem stage_callee_resolves[local]:
  ctx_pass_stage rpolicy pass view C C' /\ o1_ctx_shape C /\
  MEM fn C.ctx_functions /\ MEM name (fn_invoke_targets fn) ==>
  ?g'. lookup_function name C'.ctx_functions = SOME g'
Proof
  strip_tac >>
  `fn_invoke_ok (ctx_fn_names C) fn`
    by fs[o1_ctx_shape_def, EVERY_MEM, o1_fn_shape_def] >>
  fs[fn_invoke_targets_def, fcg_scan_function_def] >>
  drule get_invoke_targets_mem >> strip_tac >>
  fs[fn_invoke_ok_def] >> first_x_assum drule >> simp[] >> strip_tac >>
  `ctx_fn_names C' = ctx_fn_names C`
    by (fs[ctx_pass_stage_def, ctx_fn_names_def, LIST_REL_EL_EQN] >>
        irule LIST_EQ >> rw[EL_MAP] >>
        first_x_assum (qspec_then `x` mp_tac) >> rw[fn_pass_step_def] >>
        gvs[]) >>
  Cases_on `lookup_function name C'.ctx_functions` >> simp[] >>
  drule lookup_function_not_mem >> gvs[ctx_fn_names_def]
QED

(* One function of the stage, given its callees' outputs are sealed F/F. *)
Theorem fmp_stage_step[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\
  EVERY (\fn. fn.fn_fmp_signature = NONE /\ no_raw_fmp_ops fn)
    C.ctx_functions /\
  i < LENGTH C.ctx_functions /\
  (!name g'. MEM name (fn_invoke_targets (EL i C.ctx_functions)) /\
     lookup_function name C'.ctx_functions = SOME g' ==>
     g'.fn_fmp_signature =
       SOME <| fms_has_fmp_param := F; fms_publishes := F |>) ==>
  EL i C'.ctx_functions =
    EL i C.ctx_functions with fn_fmp_signature :=
      SOME <| fms_has_fmp_param := F; fms_publishes := F |>
Proof
  strip_tac >>
  `MEM (EL i C.ctx_functions) C.ctx_functions` by simp[EL_MEM] >>
  qabbrev_tac `fn = EL i C.ctx_functions` >>
  `!name. MEM name (fn_invoke_targets fn) ==>
          ?g'. lookup_function name C'.ctx_functions = SOME g'`
    by metis_tac[stage_callee_resolves] >>
  `EVERY (\fn. fn.fn_fmp_signature = NONE /\ no_raw_fmp_ops fn)
     C.ctx_functions` by simp[] >>
  fs[ctx_pass_stage_def, LIST_REL_EL_EQN] >>
  first_x_assum drule >> strip_tac >>
  gvs[fn_pass_step_def, AllCaseEqs(), EVERY_MEM] >>
  `fn.fn_fmp_signature = NONE /\ no_raw_fmp_ops fn` by metis_tac[] >>
  drule fmp_lower_function_seal_only >> simp[] >> impl_tac
  >- (rpt strip_tac >>
      `?g'. lookup_function name C'.ctx_functions = SOME g'` by metis_tac[] >>
      fs[o1_walk_view_def, walk_view_def] >>
      first_x_assum drule_all >> strip_tac >> gvs[] >>
      drule fn_steps_from_fn_steps >> strip_tac >>
      drule fmp_call_later_signature >> metis_tac[]) >>
  simp[]
QED

Theorem fmp_lowering_stage_sealed:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\
  EVERY (\fn. fn.fn_fmp_signature = NONE /\ no_raw_fmp_ops fn)
    C.ctx_functions /\
  callee_first names C.ctx_functions ==>
  LIST_REL
    (\fn fn'. fn' = fn with fn_fmp_signature :=
                SOME <| fms_has_fmp_param := F; fms_publishes := F |>)
    C.ctx_functions C'.ctx_functions
Proof
  strip_tac >>
  `LENGTH C'.ctx_functions = LENGTH C.ctx_functions`
    by fs[ctx_pass_stage_def, LIST_REL_EL_EQN] >>
  `!n i. i < LENGTH C.ctx_functions /\
         (case list_index (EL i C.ctx_functions).fn_name names of
            SOME k => k | NONE => 0) = n ==>
         EL i C'.ctx_functions =
           EL i C.ctx_functions with fn_fmp_signature :=
             SOME <| fms_has_fmp_param := F; fms_publishes := F |>`
    suffices_by simp[LIST_REL_EL_EQN] >>
  completeInduct_on `n` >> rpt strip_tac >>
  drule fmp_stage_step >> disch_then irule >> simp[] >> rpt strip_tac >>
  drule venomInstTheory.lookup_function_MEM >> simp[MEM_EL] >> strip_tac >>
  rename1 `g' = EL j C'.ctx_functions` >> gvs[] >>
  `(EL j C.ctx_functions).fn_name = name`
    by (`(EL j C'.ctx_functions).fn_name = name`
          by metis_tac[lookup_function_selected_name] >>
        fs[ctx_pass_stage_def, LIST_REL_EL_EQN] >>
        qpat_x_assum `!n. n < LENGTH C.ctx_functions ==> ?observed s out. _`
          (qspec_then `j` mp_tac) >>
        simp[fn_pass_step_def] >> strip_tac >> gvs[]) >>
  `list_precedes name (EL i C.ctx_functions).fn_name names`
    by (fs[callee_first_def] >> first_x_assum irule >> simp[EL_MEM]) >>
  fs[list_precedes_def] >>
  Cases_on `list_index name names` >> fs[] >>
  Cases_on `list_index (EL i C.ctx_functions).fn_name names` >> fs[] >>
  rename1 `k1 < k2` >>
  first_x_assum (qspec_then `k1` mp_tac) >> simp[] >>
  disch_then (qspec_then `j` mp_tac) >> simp[]
QED

(* Why: the raw state is the real one with fmp in both free-memory pointer
   fields, a raw variant of it; the stage simulation and the lowered
   memory phase hold there, the static layout's end is the input's, which
   FmpLowering keeps, and row 4's function rows carry make_ssa_input_ok. *)
Theorem o1_static_stage_fmp_lowering_fixed:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C C' /\
  o1_pre 3 C C' /\ dead_wf D /\ o1_ctx_shape C /\
  o1_initial_state_ok vs' /\ vs'.vs_fmp = vs'.vs_initial_fmp /\
  code_layout_valid vs' ==>
  raw_variant fmp
    (vs' with <| vs_fmp := fmp; vs_initial_fmp := fmp |>) vs' /\
    (o1_inv D 3 C
       (vs' with <| vs_fmp := fmp; vs_initial_fmp := fmp |>) /\
     fmp_variant_room (SOME fmp) C' vs' ==>
     ctx_sim_fuel I D C C'
       (vs' with <| vs_fmp := fmp; vs_initial_fmp := fmp |>) vs' /\
     ctx_abort_rq D C C'
       (vs' with <| vs_fmp := fmp; vs_initial_fmp := fmp |>) vs' /\
     o1_inv D (SUC 3) C' vs')
Proof
  strip_tac >>
  conj_tac
  >- simp[raw_variant_def, gas_variant_def,
          venom_state_component_equality] >>
  strip_tac >>
  conj_tac >- metis_tac[fmp_lowering_stage_sim_static] >>
  conj_tac >- metis_tac[fmp_lowering_stage_abort_rq_static] >>
  `?eom. max_live_eom C = SOME eom` by
    (qpat_x_assum `o1_inv D 3 C _` mp_tac >>
     simp[o1_inv_def, o1_static_inv_def] >> metis_tac[]) >>
  `mem_inv (lowered_mem_fact eom) C' vs'` by
    metis_tac[fmp_lowering_stage_lowered_mem_static] >>
  `max_live_eom C' = max_live_eom C` by
    (irule ctx_pass_stage_max_live_eom >>
     qexistsl [`CFP_Simple VP_FmpLowering`, `rpolicy`, `o1_walk_view rpolicy 3`] >>
     simp[fn_pass_tag_def, fn_pass_static_layout_effect_def]) >>
  simp[o1_inv_def, o1_lowered_inv_def] >>
  fs[o1_pre_def, EVERY_MEM, o1_fn_row_def]
QED

Theorem fmp_lowering_stage_revert_empty:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C C' /\
  o1_pre 3 C C' /\ dead_wf D /\ o1_ctx_shape C /\
  o1_initial_state_ok vs' /\ vs'.vs_fmp = vs'.vs_initial_fmp /\
  code_layout_valid vs' /\
  o1_inv D 3 C (vs' with <| vs_fmp := fmp; vs_initial_fmp := fmp |>) /\
  fmp_variant_room (SOME fmp) C' vs' /\
  run_context fuel C (vs' with <| vs_fmp := fmp; vs_initial_fmp := fmp |>) =
    Abort Revert_abort s /\
  s.vs_returndata = [] ==>
  ?t. run_context fuel C' vs' = Abort Revert_abort t /\ t.vs_returndata = []
Proof
  strip_tac >>
  `?eom. max_live_eom C = SOME eom` by
    (fs[o1_inv_def, o1_static_inv_def] >> metis_tac[]) >>
  `fmp_stage_ctx rpolicy D C C'
     (vs' with <|vs_fmp := fmp; vs_initial_fmp := fmp|>) vs' fmp eom` by
    simp[fmpStageRelTheory.fmp_stage_ctx_def] >>
  `terminates (run_context fuel C
     (vs' with <|vs_fmp := fmp; vs_initial_fmp := fmp|>))` by
    simp[terminates_def] >>
  drule_all fmp_runner_entry >> strip_tac >>
  Cases_on `run_context fuel C' vs'` >>
  gvs[dead_result_rel_def] >> metis_tac[]
QED


(* An ordinary REVERT reads an untainted source range. Its address may
   relocate, but every byte at the corresponding target range agrees. *)

Theorem fmp_ordinary_revert_read[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode = REVERT /\ ~in_revert_forward fn s /\
  inst.inst_operands = [off; sz] /\
  eval_operand off s = SOME x /\ eval_operand sz s = SOME l ==>
  ?y. eval_operand off t = SOME y /\ eval_operand sz t = SOME l /\
      read_memory (w2n y) (w2n l) t = read_memory (w2n x) (w2n l) s
Proof
  strip_tac >> drule_all fmpStageOpBaseTheory.fmp_stage_frame_facts >> strip_tac >>
  `FDOM G SUBSET fn_pv P fn` by metis_tac[fmpStageOpBaseTheory.fmp_stage_prov_support] >>
  `ptr_use_ok P (fn_pv P fn) inst` by
    (fs[EVERY_MEM, ptrStaticDisciplineTheory.fn_static_ptr_ok_def] >>
     `ptr_use_static_ok P (fn_pv P fn) inst` by metis_tac[] >>
     fs[ptr_use_ok_def, ptrStaticDisciplineTheory.ptr_use_static_ok_def]) >>
  `op_prov G sz = NONE` by
    metis_tac[concretizePtrObservationInterfaceTheory.ptr_terminal_length_prov] >>
  `op_taint tn sz = {} /\ op_taint tn off = {}` by
    (qpat_x_assum `taint_ok _ _ _ _` mp_tac >> simp[taint_ok_def] >>
     strip_tac >>
     conj_tac
     >- (qpat_x_assum `!op. _` (qspec_then `sz` mp_tac) >> simp[]) >>
     qpat_x_assum `!op. _` (qspec_then `off` mp_tac) >> simp[]) >>
  `inst.inst_opcode <> PHI /\ (!v. ~retpc_use_ok inst v)` by
    gvs[unitShapeDefsTheory.retpc_use_ok_def] >>
  `MEM sz inst.inst_operands /\ MEM off inst.inst_operands` by simp[] >>
  `(!v. sz = Var v ==> ~retpc_var fn v) /\
   (!v. off = Var v ==> ~retpc_var fn v)` by
    metis_tac[fmpStageOpSimMemReadsTheory.fmp_mem_operand_non_retpc] >>
  `eval_operand sz t = SOME l` by
    (drule_all fmpStageOpSimMemSupportTheory.fmp_mem_operand_clean >> simp[]) >>
  `?ops. mem_read_ops inst = SOME ops /\ ops.iao_ofst = off` by
    simp[memLocDefsTheory.mem_read_ops_def] >>
  `MEM (w2n x,w2n l) (source_memory_read_ranges inst s)` by
    simp[contextCodegenRelTheory.source_memory_read_ranges_def,
         contextCodegenRelTheory.memory_range_of_operands_def] >>
  drule_all fmpStageOpSimMemSupportTheory.fmp_mem_read_operand_range >> strip_tac >>
  qexists_tac `y` >> simp[] >>
  irule LIST_EQ >> simp[o1LowerDloadRangeTransportTheory.ld_read_memory_length] >>
  rpt strip_tac >>
  `w2n x + x' NOTIN tn.t_mem` by
    (qpat_x_assum `taint_ok _ _ _ _` mp_tac >> simp[taint_ok_def] >> strip_tac >>
     qpat_x_assum `!off len i. _` (qspecl_then [`w2n x`, `w2n l`, `w2n x+x'`] mp_tac) >>
     asm_simp_tac (srw_ss()) [arithmeticTheory.ADD_ASSOC] >> simp[]) >>
  sym_tac >> irule o1LowerDloadRangeTransportTheory.ld_memory_agree_slice_element >>
  simp[] >> qexistsl_tac [`eom`,`tn.t_mem`,`fmp_ld_sites sm`] >>
  gvs[fmp_stage_rel_def] >> metis_tac[]
QED

(* An output-free move of the instruction cursor does not affect operand
   evaluations. At a successful step the backward alias map is exact. *)

Theorem fmp_payload_operand_back[local]:
  step_inst k C i s = OK t /\ step_back_assign i p = SOME old ==>
  eval_operand p t = eval_operand old s
Proof
  strip_tac >> Cases_on `p` >> gvs[contextCodegenRelTheory.step_back_assign_def,
                                  eval_operand_def]
  >- (rename1 `lookup_var v t = _` >> Cases_on `MEM v i.inst_outputs` >>
      gvs[AllCaseEqs()]
      >- (fs[o1LowerDloadJointAssignTheory.ld_assign_success_iff] >>
          gvs[eval_operand_def, lookup_var_def, update_var_def, finite_mapTheory.FLOOKUP_UPDATE]) >>
      simp[eval_operand_def, lookup_var_def] >>
      metis_tac[fnAliasStepTheory.step_inst_ok_non_output_lookup]) >>
  metis_tac[venomExecPropsTheory.step_inst_preserves_labels_always]
QED

Theorem fmp_payload_alias_next[local]:
  get_instruction bb s.vs_inst_idx = SOME i /\ step_inst k C i s = OK t /\
  (!p q. same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
     eval_operand p s = eval_operand q s) ==>
  !p q. same_after_assigns (REVERSE (TAKE (SUC s.vs_inst_idx) bb.bb_instructions)) p q ==>
    eval_operand p (t with vs_inst_idx := SUC s.vs_inst_idx) =
    eval_operand q (t with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  `TAKE (SUC s.vs_inst_idx) bb.bb_instructions =
   SNOC i (TAKE s.vs_inst_idx bb.bb_instructions)` by
    gvs[get_instruction_def, AllCaseEqs(), rich_listTheory.TAKE_SUC_BY_TAKE] >>
  simp[REVERSE_SNOC, instIdxIndepTheory.eval_op_inst_idx] >>
  rpt gen_tac >> Cases_on `p = q` >> simp[contextCodegenRelTheory.same_after_assigns_def] >>
  Cases_on `step_back_assign i p` >> Cases_on `step_back_assign i q` >>
  simp[] >> strip_tac >>
  drule_all fmp_payload_operand_back >> disch_then (fn th => simp[th]) >>
  metis_tac[fmp_payload_operand_back]
QED

Theorem fmp_payload_alias_entry[local]:
  enters_block fn s t /\ lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
  ALL_DISTINCT (fn_labels fn) /\
  same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb.bb_instructions)) p q ==>
  eval_operand p t = eval_operand q t
Proof
  strip_tac >> drule frameHistoryInstructionsTheory.enters_block_entry_index >> strip_tac >>
  `bb' = bb` by
    (qpat_x_assum `lookup_block t.vs_current_bb _ = _` mp_tac >>
     `lookup_block t.vs_current_bb fn.fn_blocks = SOME bb'` by
       (irule venomExecProofsTheory.MEM_lookup_block >> gvs[fn_labels_def]) >> simp[]) >> gvs[] >>
  `EVERY (\i. i.inst_opcode <> ASSIGN)
      (REVERSE (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions))` by
    (simp[rich_listTheory.EVERY_REVERSE, EVERY_MEM] >>
     mp_tac (Q.SPEC `bb.bb_instructions` analysisSimProofsBaseTheory.phi_prefix_all_phi) >>
     simp[EVERY_MEM] >> strip_tac >> rpt strip_tac >> first_x_assum drule >> simp[]) >>
  metis_tac[simplifyCfgFrameRfTheory.scfg_same_after_nonassigns]
QED

Theorem fmp_payload_get_drop[local]:
  DROP k bb.bb_instructions = i::rest ==>
  get_instruction bb k = SOME i /\ DROP (SUC k) bb.bb_instructions = rest
Proof
  strip_tac >> `k < LENGTH bb.bb_instructions` by
    (CCONTR_TAC >> fs[DROP_LENGTH_TOO_LONG]) >>
  drule rich_listTheory.DROP_BY_DROP_SUC >> gvs[get_instruction_def]
QED

Theorem fmp_payload_assign_eval[local]:
  i.inst_opcode = ASSIGN /\ step_inst k C i s = OK t ==>
  !p. eval_operand p t = eval_operand (resolve_block_assigns [i] p) s /\
  t.vs_memory = s.vs_memory
Proof
  strip_tac >>
  qpat_x_assum `step_inst k C i s = OK t` mp_tac >>
  simp[o1LowerDloadJointAssignTheory.ld_assign_success_iff] >> strip_tac >> gvs[] >>
  Cases >> simp[contextCodegenRelTheory.resolve_block_assigns_def, eval_operand_def,
                update_var_def, lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  rw[] >> gvs[eval_operand_def, lookup_var_def]
QED

Theorem fmp_payload_resolve_append[local]:
  !xs ys p. EVERY (\i. i.inst_opcode = ASSIGN /\ LENGTH i.inst_outputs = 1 /\
                      LENGTH i.inst_operands = 1) xs ==>
    resolve_block_assigns (xs ++ ys) p =
    resolve_block_assigns ys (resolve_block_assigns xs p)
Proof
  Induct >> simp[contextCodegenRelTheory.resolve_block_assigns_def] >>
  rpt gen_tac >> strip_tac >> Cases_on `p` >>
  gvs[contextCodegenRelTheory.resolve_block_assigns_def, LENGTH_EQ_NUM_compute] >>
  rw[]
QED

(* Reading operands through any successful ASSIGN suffix may be done at
   the head of the suffix, and none of these instructions change memory. *)

Theorem fmp_payload_assign_tail[local]:
  !mid s. DROP s.vs_inst_idx bb.bb_instructions = mid ++ rev::tail /\
  EVERY (\i. i.inst_opcode = ASSIGN) mid /\ rev.inst_opcode = REVERT /\
  exec_block k C bb s = Abort Revert_abort se ==>
  EVERY (\i. i.inst_opcode = ASSIGN /\ LENGTH i.inst_outputs = 1 /\
             LENGTH i.inst_operands = 1) mid /\
  ?u. step_inst k C rev u = Abort Revert_abort se /\ u.vs_memory = s.vs_memory /\
      !p. eval_operand p u = eval_operand (resolve_block_assigns (REVERSE mid) p) s
Proof
  Induct >- (simp[] >> rpt gen_tac >> strip_tac >> drule fmp_payload_get_drop >> strip_tac >>
             qexists_tac `s` >> simp[contextCodegenRelTheory.resolve_block_assigns_def] >>
             qpat_x_assum `exec_block k C bb s = _` mp_tac >>
             simp[Once venomExecSemanticsTheory.exec_block_def, is_terminator_def, AllCaseEqs()]) >>
  simp[] >> rpt gen_tac >> strip_tac >> drule fmp_payload_get_drop >> strip_tac >>
  qpat_x_assum `exec_block k C bb s = _` mp_tac >>
  simp[Once venomExecSemanticsTheory.exec_block_def, is_terminator_def, AllCaseEqs()] >> strip_tac
  >- (drule_all fmp_payload_assign_eval >> strip_tac >>
      `LENGTH h.inst_outputs = 1 /\ LENGTH h.inst_operands = 1` by
        (qpat_assum `step_inst k C h s = OK _`
           (mp_tac o REWRITE_RULE [o1LowerDloadJointAssignTheory.ld_assign_success_iff]) >>
         simp[o1LowerDloadJointAssignTheory.ld_assign_success_iff] >> rpt strip_tac >> gvs[]) >>
      qpat_x_assum `!s. _` (qspec_then `s'' with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
      simp[] >> strip_tac >> qexists_tac `u` >>
      simp[fmp_payload_resolve_append, rich_listTheory.EVERY_REVERSE,
           instIdxIndepTheory.eval_op_inst_idx]) >>
  gvs[venomExecSemanticsTheory.step_inst_non_invoke, venomExecSemanticsTheory.step_inst_base_opcode_eqs, AllCaseEqs()]
QED

(* An executing forwarding pair returns the slice copied at its head,
   independent of where the head placed it. *)

Theorem fmp_payload_forward_slice[local]:
  revert_forward_pair bb s.vs_inst_idx j /\
  get_instruction bb s.vs_inst_idx = SOME i /\ i.inst_operands = [dst;src;sz] /\
  (!p q. same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
     eval_operand p s = eval_operand q s) /\
  exec_block k C bb s = Abort Revert_abort se ==>
  ?off len. eval_operand src s = SOME off /\ eval_operand sz s = SOME len /\
    se.vs_returndata = TAKE (w2n len) (DROP (w2n off) s.vs_returndata)
Proof
  strip_tac >> drule lowerDloadConfiguredOriginsTheory.revert_forward_pair_split >>
  strip_tac >>
  `DROP s.vs_inst_idx bb.bb_instructions = a::(mid ++ b::post) /\
   TAKE s.vs_inst_idx bb.bb_instructions = pre` by
    (simp[DROP_APPEND, rich_listTheory.TAKE_APPEND] >>
     `LENGTH pre - (LENGTH pre + SUC (LENGTH mid)) = 0` by decide_tac >> simp[]) >>
  drule fmp_payload_get_drop >> strip_tac >> gvs[] >>
  qpat_x_assum `exec_block k C bb s = _` mp_tac >>
  simp[Once venomExecSemanticsTheory.exec_block_def,
       venomExecSemanticsTheory.step_inst_non_invoke, is_terminator_def] >>
  asm_simp_tac (srw_ss()) [venomExecSemanticsTheory.step_inst_base_opcode_eqs] >>
  simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  qabbrev_tac `bs = TAKE (w2n size_val) (DROP (w2n offset) s.vs_returndata)` >>
  qabbrev_tac `copy_state = write_memory_with_expansion (w2n destOffset) bs s` >>
  qspecl_then [`mid`, `copy_state with vs_inst_idx := SUC (LENGTH pre)`]
    mp_tac (Q.INST [`rev` |-> `b`, `tail` |-> `post`] fmp_payload_assign_tail) >>
  simp[] >> strip_tac >>
  `!op. eval_operand op copy_state = eval_operand op s` by
    (Cases >> simp[Abbr `copy_state`, eval_operand_def, lookup_var_def,
                   write_memory_with_expansion_def, write_memory_def]) >>
  `eval_operand p' u = SOME destOffset /\ eval_operand rds' u = SOME size_val` by
    (conj_tac
     >- (qpat_assum `!p. eval_operand p u = _` (qspec_then `p'` mp_tac) >>
         simp[] >> metis_tac[]) >>
     qpat_assum `!p. eval_operand p u = _` (qspec_then `rds'` mp_tac) >>
     simp[] >> metis_tac[]) >>
  `LENGTH bs = w2n size_val` by
    (simp[Abbr `bs`, LENGTH_TAKE, LENGTH_DROP] >> decide_tac) >>
  `read_memory (w2n destOffset) (w2n size_val) u = bs` by
    (qpat_x_assum `LENGTH bs = _` (SUBST1_TAC o SYM) >>
     simp[read_memory_def] >>
     qpat_assum `u.vs_memory = _` (fn th => PURE_REWRITE_TAC [th]) >>
     qspecl_then [`w2n destOffset`, `bs`, `s`] mp_tac memoryReadPropsTheory.read_memory_write_self >>
     simp[read_memory_def, Abbr `copy_state`]) >>
  qpat_x_assum `step_inst k C b u = _` mp_tac >>
  simp[venomExecSemanticsTheory.step_inst_non_invoke,
       venomExecSemanticsTheory.step_inst_base_opcode_eqs, GSYM read_memory_def,
       revert_state_def, set_returndata_def, Abbr `bs`] >>
  strip_tac >> gvs[]
QED

Theorem fmp_payload_forward_read[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode = RETURNDATACOPY /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx j /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  (!p q. same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
     eval_operand p s = eval_operand q s) /\
  (!p q. same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb'.bb_instructions)) p q ==>
     eval_operand p t = eval_operand q t) /\
  exec_block k C bb s = Abort Revert_abort se /\
  exec_block k C' bb' t = Abort Revert_abort te ==>
  te.vs_returndata = se.vs_returndata
Proof
  strip_tac >>
  drule_all fmpStageOpBaseTheory.fmp_stage_frame_facts >> strip_tac >>
  `get_instruction bb' t.vs_inst_idx = SOME inst` by
    (drule_all fmpStageOpFrameForwardFetchTheory.fmp_forward_fetch >>
     strip_tac >> gvs[] >> first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `?j'. revert_forward_pair bb' t.vs_inst_idx j'` by
    (qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [fmp_stage_rel_def]) >> strip_tac >> gvs[] >>
     qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [fmp_frame_rel_def]) >> strip_tac >> gvs[] >>
     drule_all fmpStageCoverMemTheory.fmp_stage_forward_lift >> strip_tac >> gvs[] >>
     metis_tac[]) >>
  `?dst src sz. inst.inst_operands = [dst;src;sz]` by
    (fs[contextCodegenRelTheory.revert_forward_pair_def] >> metis_tac[]) >>
  `in_revert_forward fn s` by
    (simp[contextCodegenRelTheory.in_revert_forward_def,
          contextCodegenRelTheory.revert_forward_at_def] >> metis_tac[]) >>
  drule_all fmpStageOpFrameForwardScalarsTheory.fmp_forward_copy_scalars >>
  strip_tac >>
  `s.vs_returndata = t.vs_returndata` by fs[fmp_stage_rel_def] >>
  drule_all (Q.INST [`C` |-> `C'`, `bb` |-> `bb'`, `s` |-> `t`, `se` |-> `te`]
    fmp_payload_forward_slice) >> strip_tac >>
  qpat_x_assum `exec_block k C' bb' t = _` kall_tac >>
  drule_all fmp_payload_forward_slice >> strip_tac >>
  metis_tac[optionTheory.SOME_11]
QED

Theorem fmp_payload_alias_insts[local]:
  !xs s asms. run_insts k C xs s = OK t /\
    (!p q. same_after_assigns asms p q ==> eval_operand p s = eval_operand q s) ==>
    !p q. same_after_assigns (REVERSE xs ++ asms) p q ==>
          eval_operand p t = eval_operand q t
Proof
  Induct >- simp[analysisSimDefsTheory.run_insts_def] >>
  rpt gen_tac >> simp[analysisSimDefsTheory.run_insts_def, REVERSE_DEF] >>
  Cases_on `step_inst k C h s` >> simp[] >> strip_tac >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
  qpat_x_assum `!s asms. _` (qspecl_then [`v`, `h::asms`] mp_tac) >>
  simp[] >> (impl_tac
    >- (rpt gen_tac >> Cases_on `p = q` >> simp[contextCodegenRelTheory.same_after_assigns_def] >>
        Cases_on `step_back_assign h p` >> Cases_on `step_back_assign h q` >>
        simp[] >> strip_tac >> metis_tac[fmp_payload_operand_back])) >>
  simp[]
QED

Theorem fmp_payload_alias_run[local]:
  fmp_target_run k C' name t n u /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  (!p q. same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb'.bb_instructions)) p q ==>
     eval_operand p t = eval_operand q t) ==>
  !p q. same_after_assigns (REVERSE (TAKE u.vs_inst_idx bb'.bb_instructions)) p q ==>
    eval_operand p u = eval_operand q u
Proof
  strip_tac >> gvs[fmp_target_run_def] >>
  `TAKE (n + t.vs_inst_idx) bb'.bb_instructions =
   TAKE t.vs_inst_idx bb'.bb_instructions ++ TAKE n (DROP t.vs_inst_idx bb'.bb_instructions)` by
    (qspec_then `n` (fn th => pure_once_rewrite_tac[th]) arithmeticTheory.ADD_COMM >>
     simp[TAKE_SUM]) >>
  simp[REVERSE_APPEND, instIdxIndepTheory.eval_op_inst_idx] >>
  qspecl_then [`TAKE n (DROP t.vs_inst_idx bb'.bb_instructions)`, `t`,
              `REVERSE (TAKE t.vs_inst_idx bb'.bb_instructions)`]
    mp_tac (Q.INST [`C` |-> `C'`, `t` |-> `t1`] fmp_payload_alias_insts) >> simp[]
QED

Theorem fmp_payload_nonterminal_revert[local]:
  inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
  step_inst k C inst s = Abort Revert_abort se /\
  step_inst k C' inst t = Abort Revert_abort te ==>
  te.vs_returndata = se.vs_returndata
Proof
  strip_tac >>
  metis_tac[venomExecSemanticsTheory.step_inst_non_invoke,
            passSharedFrameTheory.step_inst_base_abort_returndata]
QED

Theorem fmp_payload_exec_abort_index[local]:
  exec_block k C bb s = Abort Revert_abort se ==>
  s.vs_inst_idx < LENGTH bb.bb_instructions
Proof
  CCONTR_TAC >> fs[] >>
  qpat_x_assum `exec_block k C bb s = _` mp_tac >>
  simp[Once venomExecSemanticsTheory.exec_block_def, get_instruction_def]
QED

Theorem fmp_payload_prefix_abort[local]:
  fmp_target_run k C' name t n u /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  EVERY bb_well_formed fn'.fn_blocks /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  exec_block k C' bb' u = Abort Revert_abort te ==>
  exec_block k C' bb' t = Abort Revert_abort te
Proof
  strip_tac >>
  `t.vs_inst_idx + n < LENGTH bb'.bb_instructions` by
    (drule fmp_payload_exec_abort_index >>
     fs[fmp_target_run_def, arithmeticTheory.ADD_COMM]) >>
  drule_all fmpStageBlockSimCodeTheory.fmp_target_run_exec_block >> simp[]
QED

Theorem fmp_payload_prefix_advance[local]:
  fmp_target_run k C' name t n u /\
  lookup_function name C'.ctx_functions = SOME fn' /\
  EVERY bb_well_formed fn'.fn_blocks /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  (!p q. same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb'.bb_instructions)) p q ==>
     eval_operand p t = eval_operand q t) ==>
  ((!p q. same_after_assigns (REVERSE (TAKE u.vs_inst_idx bb'.bb_instructions)) p q ==>
     eval_operand p u = eval_operand q u) /\
   (!te. exec_block k C' bb' u = Abort Revert_abort te ==>
         exec_block k C' bb' t = Abort Revert_abort te))
Proof
  strip_tac >> conj_tac
  >- (rpt strip_tac >> drule_all fmp_payload_alias_run >> simp[]) >>
  rpt strip_tac >> drule_all fmp_payload_prefix_abort >> simp[]
QED

Theorem fmp_payload_step_advance[local]:
  get_instruction bb s.vs_inst_idx = SOME i /\
  ~is_terminator i.inst_opcode /\ step_inst k C i s = OK u /\
  (!p q. same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
     eval_operand p s = eval_operand q s) ==>
  (!p q. same_after_assigns (REVERSE (TAKE (SUC s.vs_inst_idx) bb.bb_instructions)) p q ==>
     eval_operand p (u with vs_inst_idx := SUC s.vs_inst_idx) =
     eval_operand q (u with vs_inst_idx := SUC s.vs_inst_idx)) /\
  exec_block k C bb s = exec_block k C bb (u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >> conj_tac
  >- (rpt strip_tac >> drule_all fmp_payload_alias_next >> simp[]) >>
  CONV_TAC (LHS_CONV (REWR_CONV venomExecSemanticsTheory.exec_block_def)) >> simp[]
QED

Theorem fmp_payload_source_next[local]:
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ ~s.vs_halted /\
  inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
  step_inst k C inst s = OK s1 /\
  exec_block k C bb (s1 with vs_inst_idx := SUC s.vs_inst_idx) = Abort Revert_abort se ==>
  ?i2. active_inst fn i2 (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
       frame_reachable vs C stk PG (step_prov PG G inst s1)
         (step_taint inst s s1 tn) fn i2 (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
       s1.vs_current_bb = s.vs_current_bb /\ ~s1.vs_halted
Proof
  strip_tac >> drule fmp_payload_exec_abort_index >> simp[] >> strip_tac >>
  drule_all venomInstProofsTheory.step_preserves_control_flow >> strip_tac >>
  drule venomStepPropsTheory.step_inst_ok_halted >> strip_tac >> simp[] >>
  `active_inst fn (EL (SUC s.vs_inst_idx) bb.bb_instructions)
     (s1 with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule contextCodegenRelPropsTheory.lookup_instruction_active >>
     qexists_tac `bb` >> simp[get_instruction_def]) >>
  qexists_tac `EL (SUC s.vs_inst_idx) bb.bb_instructions` >> simp[] >>
  irule frame_reachable_next >> simp[] >> metis_tac[]
QED

Theorem fmp_payload_step_stop[local]:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  exec_block k C bb s = Abort Revert_abort se ==>
  (?s1. step_inst k C inst s = OK s1 /\ ~is_terminator inst.inst_opcode) \/
  step_inst k C inst s = Abort Revert_abort se
Proof
  strip_tac >> qpat_x_assum `exec_block k C bb s = _` mp_tac >>
  simp[Once venomExecSemanticsTheory.exec_block_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem fmp_payload_corridor_entry[local]:
  enters_block fn s t /\ lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
  ALL_DISTINCT (fn_labels fn) /\ revert_forward_pair bb p j ==>
  ~(p < t.vs_inst_idx /\ t.vs_inst_idx <= j)
Proof
  strip_tac >> drule frameHistoryInstructionsTheory.enters_block_entry_index >> strip_tac >>
  `bb' = bb` by
    (qpat_x_assum `lookup_block t.vs_current_bb _ = _` mp_tac >>
     `lookup_block t.vs_current_bb fn.fn_blocks = SOME bb'` by
       (irule venomExecProofsTheory.MEM_lookup_block >> gvs[fn_labels_def]) >> simp[]) >> gvs[] >>
  disj1_tac >> strip_tac >>
  qpat_x_assum `revert_forward_pair _ _ _` (strip_assume_tac o
    REWRITE_RULE [contextCodegenRelTheory.revert_forward_pair_def]) >>
  `EVERY (\i. i.inst_opcode = PHI) (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions)`
    by simp[analysisSimProofsBaseTheory.phi_prefix_all_phi] >>
  fs[EVERY_EL] >> qpat_x_assum `!n. _` (qspec_then `p` mp_tac) >>
  gvs[get_instruction_def, AllCaseEqs(), LENGTH_TAKE, EL_TAKE] >>
  simp[LENGTH_TAKE_EQ] >> decide_tac
QED

Theorem fmp_payload_abort_terminator[local]:
  is_terminator inst.inst_opcode /\ step_inst k C inst s = Abort Revert_abort se ==>
  inst.inst_opcode = REVERT
Proof
  strip_tac >> drule opcodeClassTheory.step_inst_abort_opcodes >> rpt strip_tac >>
  gvs[is_terminator_def, venomExecSemanticsTheory.step_inst_non_invoke,
      venomExecSemanticsTheory.step_inst_base_opcode_eqs, AllCaseEqs()]
QED

Theorem fmp_payload_revert_instruction[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  inst.inst_opcode = REVERT /\ ~in_revert_forward fn s /\
  step_inst k C inst s = Abort Revert_abort se ==>
  ?te. step_inst k C' inst t = Abort Revert_abort te /\
       te.vs_returndata = se.vs_returndata
Proof
  strip_tac >> qpat_x_assum `step_inst k C inst s = _` mp_tac >>
  simp[venomExecSemanticsTheory.step_inst_non_invoke,
       venomExecSemanticsTheory.step_inst_base_opcode_eqs, AllCaseEqs()] >>
  strip_tac >> gvs[] >> drule_all fmp_ordinary_revert_read >> strip_tac >>
  simp[venomExecSemanticsTheory.step_inst_non_invoke,
       venomExecSemanticsTheory.step_inst_base_opcode_eqs, GSYM read_memory_def,
       revert_state_def, set_returndata_def]
QED

Theorem fmp_payload_corridor_position[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  (!p j. revert_forward_pair bb p j ==> ~(p < s.vs_inst_idx /\ s.vs_inst_idx <= j)) ==>
  (in_revert_forward fn s <=> ?j. revert_forward_pair bb s.vs_inst_idx j) /\
  (in_revert_forward fn s ==> inst.inst_opcode = RETURNDATACOPY)
Proof
  strip_tac >>
  `!p j. revert_forward_pair bb p j ==> p < j` by
    simp[contextCodegenRelTheory.revert_forward_pair_def] >>
  `!p. ~revert_forward_pair bb p s.vs_inst_idx` by metis_tac[arithmeticTheory.LESS_EQ_REFL] >>
  `in_revert_forward fn s <=> ?j. revert_forward_pair bb s.vs_inst_idx j` by
    simp[contextCodegenRelTheory.in_revert_forward_def,
         contextCodegenRelTheory.revert_forward_at_def] >>
  simp[] >>
  simp[contextCodegenRelTheory.revert_forward_pair_def] >> metis_tac[optionTheory.SOME_11]
QED

Theorem fmp_payload_block_forward[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\
  fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom F stk PG G tn fn s lo t ts /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx j /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  (!p q. same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
     eval_operand p s = eval_operand q s) /\
  (!p q. same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb'.bb_instructions)) p q ==>
     eval_operand p t = eval_operand q t) /\
  exec_block k C bb s = Abort Revert_abort se ==>
  ?te. exec_block k C' bb' t = Abort Revert_abort te /\
       te.vs_returndata = se.vs_returndata
Proof
  strip_tac >>
  `?r. exec_block k C' bb' t = r /\ dead_result_rel D (Abort Revert_abort se) r` by
    (mp_tac (Q.INST [`r` |-> `Abort Revert_abort se`,
       `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n fmp`]
       fmpStageOpStepsTheory.fmp_stage_revert_forward) >> simp[terminates_def]) >>
  Cases_on `r` >> gvs[dead_result_rel_def] >>
  irule (SIMP_RULE bool_ss [] (Q.INST [`fmp0` |-> `w2n vs'.vs_initial_fmp`,
    `raw0` |-> `w2n fmp`] fmp_payload_forward_read)) >>
  rpt (goal_assum (drule_at Any)) >> metis_tac[]
QED

Theorem fmp_payload_block_terminal[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ is_terminator inst.inst_opcode /\ ~in_revert_forward fn s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  ALL_DISTINCT (fn_labels fn') /\ EVERY bb_well_formed fn'.fn_blocks /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  exec_block k C bb s = Abort Revert_abort se ==>
  ?te. exec_block k C' bb' t = Abort Revert_abort te /\
       te.vs_returndata = se.vs_returndata
Proof
  strip_tac >> drule_all fmp_payload_step_stop >> simp[] >> strip_tac >>
  drule_all fmp_payload_abort_terminator >> strip_tac >>
  drule_all fmpStageFmpStepsTheory.fmp_stage_restore >>
  disch_then (qx_choosel_then [`n1`,`t1`,`lo1`] strip_assume_tac) >>
  `active_inst fn' inst t1` by
    (irule fmpStageOpStepsTheory.fmp_stage_target_inst >> simp[] >>
     rpt conj_tac >> rpt (goal_assum (drule_at Any)) >> simp[]) >>
  `t1.vs_current_bb = t.vs_current_bb` by
    metis_tac[fmpStageRunnerFactsTheory.fmp_stage_rel_lowered] >>
  `get_instruction bb' t1.vs_inst_idx = SOME inst` by
    metis_tac[dftGasToListReachBoundaryTheory.active_inst_lookup_distinct, optionTheory.SOME_11] >>
  drule_all fmp_payload_revert_instruction >> strip_tac >>
  `exec_block k C' bb' t1 = Abort Revert_abort te` by
    metis_tac[blockSimHelpersTheory.exec_block_propagate] >>
  qexists_tac `te` >> simp[] >> irule fmp_payload_prefix_abort >>
  rpt (goal_assum (drule_at Any)) >> metis_tac[]
QED

(* All ordinary continuations use one source step.  The target can take
   a different number of steps, but can reconstruct an abort at the suffix. *)

Theorem fmp_payload_regular_next[local]:
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ ~s.vs_halted /\
  inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
  step_inst k C inst s = OK u /\
  exec_block k C bb s = Abort Revert_abort se /\
  (!p q. same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
     eval_operand p s = eval_operand q s) ==>
  ?i. active_inst fn i (u with vs_inst_idx := SUC s.vs_inst_idx) /\
      frame_reachable vs C stk PG (step_prov PG G inst u) (step_taint inst s u tn)
        fn i (u with vs_inst_idx := SUC s.vs_inst_idx) /\
      u.vs_current_bb = s.vs_current_bb /\ ~u.vs_halted /\
      exec_block k C bb (u with vs_inst_idx := SUC s.vs_inst_idx) = Abort Revert_abort se /\
      (!p q. same_after_assigns (REVERSE (TAKE (SUC s.vs_inst_idx) bb.bb_instructions)) p q ==>
         eval_operand p (u with vs_inst_idx := SUC s.vs_inst_idx) =
         eval_operand q (u with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  strip_tac >> drule_all fmp_payload_step_advance >> strip_tac >>
  `exec_block k C bb (u with vs_inst_idx := SUC s.vs_inst_idx) = Abort Revert_abort se` by metis_tac[] >>
  drule_all fmp_payload_source_next >> strip_tac >> qexists_tac `i2` >> simp[]
QED

(* Equality of the raw and lowered block labels makes the suffix stay in
   the same block, even when the target instruction index advances more. *)

Theorem fmp_payload_suffix_block[local]:
  fmp_stage_rel D C' sm fmp0 raw0 eom R stk PG G tn fn s lo t ts /\
  fmp_stage_rel D C' sm1 fmp0 raw0 eom F stk PG G1 tn1 fn
    (u with vs_inst_idx := n) lo1 t1 ts /\
  u.vs_current_bb = s.vs_current_bb ==>
  t1.vs_current_bb = t.vs_current_bb
Proof
  simp[fmp_stage_rel_def, fmp_frame_rel_def] >> metis_tac[]
QED

Theorem fmp_payload_non_special_step[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ ~is_terminator inst.inst_opcode /\ ~in_revert_forward fn s /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  ALL_DISTINCT (fn_labels fn') /\ lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  exec_block k C bb s = Abort Revert_abort se /\
  (!p q. same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb'.bb_instructions)) p q ==>
     eval_operand p t = eval_operand q t) ==>
  (?te. exec_block k C' bb' t = Abort Revert_abort te /\
        te.vs_returndata = se.vs_returndata) \/
  (?u t1. step_inst k C inst s = OK u /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG (step_prov PG G inst u) (step_taint inst s u tn)
      fn (u with vs_inst_idx := SUC s.vs_inst_idx) lo t1 ts /\
    (!p q. same_after_assigns (REVERSE (TAKE t1.vs_inst_idx bb'.bb_instructions)) p q ==>
      eval_operand p t1 = eval_operand q t1) /\
    exec_block k C' bb' t = exec_block k C' bb' t1)
Proof
  strip_tac >>
  `active_inst fn' inst t` by
    (irule fmpStageOpStepsTheory.fmp_stage_target_inst >> fs[] >> metis_tac[]) >>
  `get_instruction bb' t.vs_inst_idx = SOME inst` by
    metis_tac[dftGasToListReachBoundaryTheory.active_inst_lookup_distinct, optionTheory.SOME_11] >>
  `terminates (step_inst k C inst s)` by
    (drule_all fmp_payload_step_stop >> strip_tac >> simp[terminates_def]) >>
  mp_tac (Q.INST [`r` |-> `step_inst k C inst s`] fmpStageOpStepsTheory.fmp_stage_op_step) >>
  (impl_tac >- simp[]) >> strip_tac >>
  `inst' = inst` by metis_tac[fmpStageBlockSimCodeTheory.active_inst_unique] >>
  pop_assum SUBST_ALL_TAC >>
  `inst.inst_opcode <> INVOKE` by fs[] >>
  qpat_x_assum `step_inst k' C' inst t = r'` mp_tac >>
  `step_inst k' C' inst t = step_inst k C' inst t` by
    simp[venomExecSemanticsTheory.step_inst_non_invoke] >>
  simp[] >> strip_tac >>
  drule_all fmp_payload_step_stop >> strip_tac
  >- (gvs[] >> disj2_tac >> qexists_tac `t1 with vs_inst_idx := SUC t.vs_inst_idx` >> simp[] >>
      drule_all (Q.INST [`C` |-> `C'`, `bb` |-> `bb'`, `s` |-> `t`] fmp_payload_step_advance) >> simp[]) >>
  Cases_on `r'` >> gvs[dead_result_rel_def] >>
  qexists_tac `v` >> conj_tac
  >- metis_tac[blockSimHelpersTheory.exec_block_propagate] >>
  irule fmp_payload_nonterminal_revert >> rpt (goal_assum (drule_at Any)) >> simp[]
QED

Theorem fmp_payload_expanded_step[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\ ~s.vs_halted /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  EVERY bb_well_formed fn'.fn_blocks /\ lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  exec_block k C bb s = Abort Revert_abort se /\
  (!p q. same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb'.bb_instructions)) p q ==>
     eval_operand p t = eval_operand q t) /\
  (inst.inst_opcode = DALLOCA \/ inst.inst_opcode = RETPC_PARAM) ==>
  ?u t1 sm1 lo1. step_inst k C inst s = OK u /\
    fmp_stage_rel D C' sm1 fmp0 raw0 eom F stk PG (step_prov PG G inst u) (step_taint inst s u tn)
      fn (u with vs_inst_idx := SUC s.vs_inst_idx) lo1 t1 ts /\
    (!p q. same_after_assigns (REVERSE (TAKE t1.vs_inst_idx bb'.bb_instructions)) p q ==>
       eval_operand p t1 = eval_operand q t1) /\
    (!te. exec_block k C' bb' t1 = Abort Revert_abort te ==>
          exec_block k C' bb' t = Abort Revert_abort te)
Proof
  rpt gen_tac >> strip_tac >>
  `terminates (step_inst k C inst s)` by
    (drule_all fmp_payload_step_stop >> strip_tac >> simp[terminates_def])
  >~ [`inst.inst_opcode = DALLOCA`]
  >- (drule_all fmpStageFmpStepsTheory.fmp_stage_restore >>
      disch_then (qx_choosel_then [`n1`,`t1`,`lo1`] strip_assume_tac) >>
      qpat_assum `!m. fmp_target_run m _ _ t n1 t1` (qspec_then `k` assume_tac) >>
      drule_all fmp_payload_prefix_advance >> strip_tac >>
      `lookup_block t1.vs_current_bb fn'.fn_blocks = SOME bb'` by
        metis_tac[fmpStageRunnerFactsTheory.fmp_stage_rel_lowered] >>
      mp_tac (Q.INST [`r` |-> `step_inst k C inst s`, `t` |-> `t1`, `lo` |-> `lo1`,
        `sm` |-> `DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < lo1}`]
        fmpStageFmpStepsTheory.fmp_stage_dalloca_step) >>
      (impl_tac >- simp[]) >> strip_tac >>
      qpat_assum `!m. fmp_target_run m _ _ t1 4 _` (qspec_then `k` assume_tac) >>
      drule_all (Q.INST [`t` |-> `t1`] fmp_payload_prefix_advance) >> strip_tac >>
      rpt (goal_assum (drule_at Any)) >> metis_tac[]) >>
  mp_tac (Q.INST [`r` |-> `step_inst k C inst s`] fmpStageFmpStepsTheory.fmp_stage_retpc_step) >>
  (impl_tac >- simp[]) >> strip_tac >>
  qpat_assum `!m. fmp_target_run m _ _ t _ _` (qspec_then `k` assume_tac) >>
  drule_all fmp_payload_prefix_advance >> strip_tac >>
  rpt (goal_assum (drule_at Any)) >> metis_tac[]
QED

Theorem fmp_payload_invoke_step[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode = INVOKE /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  ALL_DISTINCT (fn_labels fn') /\ EVERY bb_well_formed fn'.fn_blocks /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  exec_block k C bb s = Abort Revert_abort se /\
  (!p q. same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb'.bb_instructions)) p q ==>
     eval_operand p t = eval_operand q t) /\
  (!sm lo v i r.
    fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo v ts /\
    active_inst fn' i v /\ step_inst k C inst s = r /\ terminates r ==>
    i.inst_opcode = INVOKE /\
    (!se. r = Abort Revert_abort se ==>
       ?te. step_inst k C' i v = Abort Revert_abort te /\ te.vs_returndata = se.vs_returndata)) ==>
  (?te. exec_block k C' bb' t = Abort Revert_abort te /\
        te.vs_returndata = se.vs_returndata) \/
  (?u t1 sm1 lo1 tn1 i1. step_inst k C inst s = OK u /\
    active_inst fn i1 (u with vs_inst_idx := SUC s.vs_inst_idx) /\
    frame_reachable vs C stk PG (DRESTRICT G (COMPL (set inst.inst_outputs))) tn1 fn
      i1 (u with vs_inst_idx := SUC s.vs_inst_idx) /\
    fmp_stage_rel D C' sm1 fmp0 raw0 eom F stk PG (DRESTRICT G (COMPL (set inst.inst_outputs))) tn1
      fn (u with vs_inst_idx := SUC s.vs_inst_idx) lo1 t1 ts /\
    (!p q. same_after_assigns (REVERSE (TAKE t1.vs_inst_idx bb'.bb_instructions)) p q ==>
       eval_operand p t1 = eval_operand q t1) /\
    (!te. exec_block k C' bb' t1 = Abort Revert_abort te ==>
          exec_block k C' bb' t = Abort Revert_abort te))
Proof
  strip_tac >>
  drule_all fmpStageFmpStepsTheory.fmp_stage_restore >>
  disch_then (qx_choosel_then [`n1`,`t1`,`lo1`] strip_assume_tac) >>
  qpat_assum `!m. fmp_target_run m _ _ t n1 t1` (qspec_then `k` assume_tac) >>
  drule_all fmp_payload_prefix_advance >> strip_tac >>
  drule_all fmpStageBlockSimCodeTheory.fmp_stage_invoke_target >> strip_tac >>
  rename1 `active_inst fn' ivk t1` >>
  `t1.vs_current_bb = t.vs_current_bb` by metis_tac[fmpStageRunnerFactsTheory.fmp_stage_rel_lowered] >>
  `get_instruction bb' t1.vs_inst_idx = SOME ivk` by
    metis_tac[dftGasToListReachBoundaryTheory.active_inst_lookup_distinct, optionTheory.SOME_11] >>
  `terminates (step_inst k C inst s)` by
    (drule_all fmp_payload_step_stop >> strip_tac >> simp[terminates_def]) >>
  qpat_x_assum `!sm lo v i r. _` (qspecl_then
    [`DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < lo1}`,`lo1`,`t1`,`ivk`,
      `step_inst k C inst s`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  drule_all fmp_payload_step_stop >> strip_tac
  >- (mp_tac (Q.INST [`inv` |-> `inst`, `r` |-> `OK s1`, `t` |-> `t1`,
       `inv'` |-> `ivk`, `lo` |-> `lo1`,
       `sm` |-> `DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < lo1}`]
       (SIMP_RULE bool_ss [fmp_invoke_sim_def] (fmpStageRunnerTheory.fmp_stage_invoke_sim
          |> Q.INST [`ivk` |-> `inst`]) |> SPEC_ALL)) >>
      (impl_tac >- gvs[terminates_def]) >> strip_tac >>
      qpat_x_assum `exec_result_CASE (step_inst k C inst s) _ _ _ _ _` mp_tac >>
      qpat_assum `step_inst k C inst s = OK s1` (fn th => PURE_REWRITE_TAC [th]) >>
      simp[] >> strip_tac >>
      `~is_terminator ivk.inst_opcode` by simp[is_terminator_def] >>
      drule_all (Q.INST [`C` |-> `C'`, `bb` |-> `bb'`, `s` |-> `t1`, `i` |-> `ivk`]
        fmp_payload_step_advance) >> strip_tac >>
      disj2_tac >> rpt (goal_assum (drule_at Any)) >> simp[] >> metis_tac[]) >>
  `?te. step_inst k C' ivk t1 = Abort Revert_abort te /\ te.vs_returndata = se.vs_returndata` by fs[] >>
  `exec_block k C' bb' t1 = Abort Revert_abort te` by metis_tac[blockSimHelpersTheory.exec_block_propagate] >>
  disj1_tac >> qexists_tac `te` >> simp[]
QED

(* The induction stops at the opener of a forwarding corridor, not at
   the REVERT that ends it: in that corridor there is no relocatable-read
   obligation for the ordinary memory relation. *)

Theorem fmp_payload_block_ind[local]:
  !m s t sm lo G tn inst.
  m = LENGTH bb.bb_instructions - s.vs_inst_idx /\
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  (!stk PG G tn fn inst s sm lo t ts fn' i r.
    frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
    ~s.vs_halted /\ inst.inst_opcode = INVOKE /\
    fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' i t /\
    step_inst k C inst s = r /\ terminates r ==>
    i.inst_opcode = INVOKE /\
    (!se. r = Abort Revert_abort se ==>
       ?te. step_inst k C' i t = Abort Revert_abort te /\ te.vs_returndata = se.vs_returndata)) /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\ ~s.vs_halted /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  (!p q. same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
     eval_operand p s = eval_operand q s) /\
  (!p q. same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb'.bb_instructions)) p q ==>
     eval_operand p t = eval_operand q t) /\
  (!p j. revert_forward_pair bb p j ==> ~(p < s.vs_inst_idx /\ s.vs_inst_idx <= j)) /\
  exec_block k C bb s = Abort Revert_abort se ==>
  ?te. exec_block k C' bb' t = Abort Revert_abort te /\ te.vs_returndata = se.vs_returndata
Proof
  completeInduct_on `m` >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `m = _` SUBST_ALL_TAC >>
  drule_all fmpStageOpBaseTheory.fmp_stage_frame_facts >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[o1_fn_shape_def, venomWfTheory.wf_function_def] >>
  drule_all fmpStageBlockSimCodeTheory.fmp_stage_target_shape >> strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[dftGasToListReachBoundaryTheory.active_inst_lookup_distinct, optionTheory.SOME_11] >>
  drule_all fmp_payload_corridor_position >> strip_tac >>
  Cases_on `in_revert_forward fn s`
  >- (gvs[] >> irule fmp_payload_block_forward >> rpt (goal_assum (drule_at Any)) >> fs[]) >>
  Cases_on `is_terminator inst.inst_opcode`
  >- (irule fmp_payload_block_terminal >> rpt (goal_assum (drule_at Any)) >> simp[]) >>
  `!u v sm1 lo1 G1 tn1 i1.
     step_inst k C inst s = OK u /\
     frame_reachable vs C stk PG G1 tn1 fn i1 (u with vs_inst_idx := SUC s.vs_inst_idx) /\
     active_inst fn i1 (u with vs_inst_idx := SUC s.vs_inst_idx) /\
     fmp_stage_rel D C' sm1 fmp0 raw0 eom F stk PG G1 tn1 fn
       (u with vs_inst_idx := SUC s.vs_inst_idx) lo1 v ts /\
     (!p q. same_after_assigns (REVERSE (TAKE v.vs_inst_idx bb'.bb_instructions)) p q ==>
        eval_operand p v = eval_operand q v) /\
     (!te. exec_block k C' bb' v = Abort Revert_abort te ==>
           exec_block k C' bb' t = Abort Revert_abort te) ==>
     ?te. exec_block k C' bb' t = Abort Revert_abort te /\ te.vs_returndata = se.vs_returndata` by
    (rpt gen_tac >> strip_tac >>
     drule_all fmp_payload_step_advance >> strip_tac >>
     `u.vs_current_bb = s.vs_current_bb` by metis_tac[venomInstProofsTheory.step_preserves_control_flow] >>
     `~u.vs_halted` by metis_tac[venomStepPropsTheory.step_inst_ok_halted] >>
     `v.vs_current_bb = t.vs_current_bb` by
       (irule fmp_payload_suffix_block >> rpt (goal_assum (drule_at Any)) >> simp[]) >>
     `!j. ~revert_forward_pair bb s.vs_inst_idx j` by metis_tac[] >>
     `!p j. revert_forward_pair bb p j ==> ~(p < SUC s.vs_inst_idx /\ SUC s.vs_inst_idx <= j)` by
       (rpt gen_tac >> strip_tac >> strip_tac >>
        Cases_on `p = s.vs_inst_idx` >- metis_tac[] >>
        `p < s.vs_inst_idx /\ s.vs_inst_idx <= j` by decide_tac >> metis_tac[]) >>
     `exec_block k C bb (u with vs_inst_idx := SUC s.vs_inst_idx) = Abort Revert_abort se` by metis_tac[] >>
     `s.vs_inst_idx < LENGTH bb.bb_instructions` by
       (irule fmp_payload_exec_abort_index >> goal_assum (drule_at Any)) >>
     qpat_x_assum `!m'. m' < _ ==> _`
       (qspec_then `LENGTH bb.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
     (impl_tac >- decide_tac) >>
     disch_then (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`,`v`,`sm1`,`lo1`,`G1`,`tn1`,`i1`] mp_tac) >>
     (impl_tac >- (gvs[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> metis_tac[]) >>
  qpat_x_assum `!m'. m' < _ ==> _` kall_tac >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (`!sm lo v i r.
        fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo v ts /\
        active_inst fn' i v /\ step_inst k C inst s = r /\ terminates r ==>
        i.inst_opcode = INVOKE /\
        (!se. r = Abort Revert_abort se ==>
           ?te. step_inst k C' i v = Abort Revert_abort te /\ te.vs_returndata = se.vs_returndata)` by
       (rpt strip_tac >> first_x_assum $ drule_all_then strip_assume_tac >> fs[]) >>
      drule_all fmp_payload_invoke_step >> strip_tac
      >- metis_tac[] >>
      qpat_assum `!u v sm1 lo1 G1 tn1 i1. _` irule >>
      rpt (goal_assum (drule_at Any)) >> simp[]) >>
  Cases_on `inst.inst_opcode = PHI`
  >- (drule_all fmp_payload_step_stop >> simp[venomExecProofsTheory.step_inst_phi_error]) >>
  Cases_on `inst.inst_opcode = DALLOCA \/ inst.inst_opcode = RETPC_PARAM`
  >- (drule_all fmp_payload_expanded_step >> strip_tac >>
      drule_all fmp_payload_regular_next >> strip_tac >>
      first_x_assum irule >> rpt (goal_assum (drule_at Any)) >> simp[]) >>
  `~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI]` by fs[] >>
  drule_all fmp_payload_non_special_step >> strip_tac
  >- metis_tac[] >>
  drule_all fmp_payload_regular_next >> strip_tac >>
  first_x_assum irule >> rpt (goal_assum (drule_at Any)) >> simp[]
QED

Theorem fmp_payload_block_entry[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  (!stk PG G tn fn inst s sm lo t ts fn' i r.
    frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
    ~s.vs_halted /\ inst.inst_opcode = INVOKE /\
    fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom T stk PG G tn fn s lo t ts /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' i t /\
    step_inst k C inst s = r /\ terminates r ==>
    i.inst_opcode = INVOKE /\
    (!se. r = Abort Revert_abort se ==>
       ?te. step_inst k C' i t = Abort Revert_abort te /\ te.vs_returndata = se.vs_returndata)) /\
  enters_block fn s0 s /\ active_inst fn inst s /\ ~s.vs_halted /\
  frame_reachable vs C stk PG G tn fn inst s /\
  fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom F stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ enters_block fn' t0 tp /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block tp.vs_current_bb fn'.fn_blocks = SOME bb' /\
  t.vs_current_bb = tp.vs_current_bb /\
  (tp = t \/ ?n. fmp_target_run k C' fn.fn_name tp n t) /\
  exec_block k C bb s = Abort Revert_abort se ==>
  ?te. exec_block k C' bb' t = Abort Revert_abort te /\ te.vs_returndata = se.vs_returndata
Proof
  strip_tac >>
  drule_all fmpStageOpBaseTheory.fmp_stage_frame_facts >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[o1_fn_shape_def, venomWfTheory.wf_function_def] >>
  drule_all fmpStageBlockSimCodeTheory.fmp_stage_target_shape >> strip_tac >>
  `!p q. same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
       eval_operand p s = eval_operand q s` by
    (rpt strip_tac >> drule_all fmp_payload_alias_entry >> simp[]) >>
  `!p q. same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb'.bb_instructions)) p q ==>
       eval_operand p t = eval_operand q t` by
    (rpt gen_tac >> strip_tac >>
     `!p q. same_after_assigns (REVERSE (TAKE tp.vs_inst_idx bb'.bb_instructions)) p q ==>
          eval_operand p tp = eval_operand q tp` by
       (rpt strip_tac >> drule_all fmp_payload_alias_entry >> simp[]) >>
     Cases_on `tp = t` >- fs[] >> fs[] >>
     drule_all fmp_payload_alias_run >> simp[]) >>
  `!p j. revert_forward_pair bb p j ==> ~(p < s.vs_inst_idx /\ s.vs_inst_idx <= j)` by
    (rpt gen_tac >> strip_tac >> drule_all fmp_payload_corridor_entry >> simp[]) >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` by metis_tac[] >>
  irule (SIMP_RULE bool_ss [] (Q.INST [`fmp0` |-> `w2n vs'.vs_initial_fmp`,
    `raw0` |-> `w2n fmp`] fmp_payload_block_ind)) >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  goal_assum (drule_at (Pat `fmp_stage_rel _ _ _ _ _ _ F _ _ _ _ _ _ _ _ _`)) >>
  rpt (goal_assum (drule_at Any)) >> rpt conj_tac >>
  first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])
QED

Theorem fmp_lowering_stage_revert_payload:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C C' /\
  o1_pre 3 C C' /\ dead_wf D /\ o1_ctx_shape C /\
  o1_initial_state_ok vs' /\ vs'.vs_fmp = vs'.vs_initial_fmp /\
  code_layout_valid vs' /\
  o1_inv D 3 C (vs' with <| vs_fmp := fmp; vs_initial_fmp := fmp |>) /\
  fmp_variant_room (SOME fmp) C' vs' /\
  run_context fuel C (vs' with <| vs_fmp := fmp; vs_initial_fmp := fmp |>) =
    Abort Revert_abort s ==>
  ?t. run_context fuel C' vs' = Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata
Proof
  strip_tac >>
  `?eom. max_live_eom C = SOME eom` by
    (fs[o1_inv_def, o1_static_inv_def] >> metis_tac[]) >>
  `fmp_stage_ctx rpolicy D C C'
     (vs' with <|vs_fmp := fmp; vs_initial_fmp := fmp|>) vs' fmp eom` by
    simp[fmp_stage_ctx_def] >>
  irule fmpStageRunnerTheory.fmp_runner_entry_payload >>
  rpt (goal_assum (drule_at Any)) >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  irule fmp_payload_block_entry >> rpt (goal_assum (drule_at Any)) >> simp[] >>
  metis_tac[]
QED

Theorem o1_static_stage_fmp_lowering:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C C' /\
  o1_pre 3 C C' /\ dead_wf D /\ o1_ctx_shape C /\
  o1_initial_state_ok vs' /\ vs'.vs_fmp = vs'.vs_initial_fmp /\
  code_layout_valid vs' ==>
  ?vs. raw_variant fmp vs vs' /\
    (o1_inv D 3 C vs /\ fmp_variant_room (SOME fmp) C' vs' ==>
     ctx_sim_fuel I D C C' vs vs' /\ ctx_abort_rq D C C' vs vs' /\
     o1_inv D (SUC 3) C' vs')
Proof
  metis_tac[o1_static_stage_fmp_lowering_fixed]
QED

Theorem fmp_lowering_run_contract_gas:
  o1_run_contract_gas rpolicy D fmp 3
Proof
  `EL 3 o1_fn_passes = CFP_Simple VP_FmpLowering` by EVAL_TAC >>
  simp[o1_run_contract_gas_def, o1_stage_contract_gas_def,
       fmp_variant_def, pass_fuel_def] >>
  rpt gen_tac >> strip_tac >>
  `o1_initial_state_ok vs' /\ vs'.vs_fmp = vs'.vs_initial_fmp /\
   code_layout_valid vs'` by fs[o1_run_state_ok_def] >>
  drule_all o1_static_stage_fmp_lowering >> simp[] >> metis_tac[]
QED

Theorem o1_contract_fmp_lowering:
  o1_step_contract_at 3 rpolicy (CFP_Simple VP_FmpLowering) /\
  o1_run_contract_gas rpolicy D fmp 3
Proof
  simp[fmp_step_contract_at, fmp_lowering_run_contract_gas]
QED
