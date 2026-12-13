Theory o2TransportDropRound
Ancestors
  o2TransportDrop o2RoundDropFixture o2InstanceDropReturn o2InstanceDropReturnFixture
  o2TransportDropStutterTrial o2RemoveUnusedDropRelation o2FramePullbackTrial
  o2TransportDriver o2TransportDropTrial o2RemoveUnusedDropAlloca
  unitShapeDefs ptrDiscipline decodeStopReach decodeAbortDefs contextCodegenRel contextActiveInstProps
  o1LowerDloadOccurrence o1LowerDloadShared o1LowerDloadEnvironment
  o1LowerDloadRelocationKernel o1LowerDloadJointRelation irSupply
  venomWf venomInst venomState venomExecSemantics opcodeClass finite_map list pred_set words

val () = computeLib.temp_set_EVAL_skip boolSyntax.conditional (SOME 1);
val () = computeLib.add_funs [FLOOKUP_EMPTY, FLOOKUP_UPDATE, eval_phis_def,
  phi_prefix_length_def, lookup_block_def, FIND_thm, active_inst_def, enters_block_def];
Theorem trial_context_opaque_use:
  EVERY opaque_use_ok (trial_context T).ctx_functions
Proof
  simp[opaque_use_ok_def, trial_context_def, mk_venom_context_def,
       trial_caller_def, trial_callee_def, mk_raw_function_def, fn_insts_def,
       fn_insts_blocks_def, trial_invoke_def, trial_alloca_def, trial_stop_def,
       trial_return_def, mk_inst_def] >> rpt strip_tac >> gvs[]
QED

Theorem rf_context_drop:
  (rf_context F).ctx_entry = (rf_context T).ctx_entry /\
  LIST_REL unused_alloca_drop (rf_context T).ctx_functions (rf_context F).ctx_functions
Proof
  simp[rf_context_def, mk_venom_context_def, unused_alloca_drop_def] >>
  qexists_tac `\i. i.inst_id = 1` >>
  simp[rf_fn_def, mk_raw_function_def, mk_inst_def] >> rpt strip_tac >> gvs[]
QED

Triviality trial_no_revert_tail:
  ~drop_revert_tail trial_initial (trial_context T) (trial_context F) lo D
    stk PG G tn func inst s stk' PG' G' tn' target j t
Proof
  CCONTR_TAC >> gvs[drop_revert_tail_def, drop_pair_def] >>
  `target = trial_callee \/ target = trial_caller F` by
    (qpat_assum `lookup_function _ _ = SOME target` (mp_tac o MATCH_MP lookup_function_MEM) >>
     simp[trial_context_def, mk_venom_context_def]) >>
  pop_assum strip_assume_tac >>
  gvs[lookup_block_def, FIND_thm, trial_callee_def, trial_caller_def, mk_raw_function_def,
      AllCaseEqs(), revert_forward_pair_def, get_instruction_def] >>
  `b = 0` by decide_tac >>
  gvs[trial_invoke_def, trial_return_def, mk_inst_def]
QED

Triviality trial_source_history:
  frame_reachable_while Q trial_initial (trial_context T) stk PG G tn func i s ==>
  (stk = [] /\ func = trial_caller T /\
    ((i = trial_invoke /\ s = trial_initial /\ PG = [] /\ G = FEMPTY /\ tn = entry_taint) \/
     (i = trial_alloca /\ s = trial_caller_resume) \/
     (i = trial_stop /\ s = trial_allocated with vs_inst_idx := 2))) \/
  (stk = [trial_saved T] /\ PG = [NONE] /\ G = FEMPTY /\ tn = entry_taint /\
   func = trial_callee /\ i = trial_return /\ s = trial_in_callee)
Proof
  mp_tac (BETA_RULE (Q.INST [`Q'` |-> `Q`, `C'` |-> `trial_context T`,
    `vs'` |-> `trial_initial`, `R` |->
    `\stk PG G tn func i s.
     (stk = [] /\ func = trial_caller T /\
       ((i = trial_invoke /\ s = trial_initial /\ PG = [] /\ G = FEMPTY /\ tn = entry_taint) \/
        (i = trial_alloca /\ s = trial_caller_resume) \/
        (i = trial_stop /\ s = trial_allocated with vs_inst_idx := 2))) \/
     (stk = [trial_saved T] /\ PG = [NONE] /\ G = FEMPTY /\ tn = entry_taint /\
      func = trial_callee /\ i = trial_return /\ s = trial_in_callee)`] frame_pullback_rel)) >>
  impl_tac
  >- (simp[pullback_cases_def, pullback_return_case_def] >>
      rpt conj_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
      gvs[trial_context_def, mk_venom_context_def, lookup_function_def, FIND_thm,
          trial_callee_def, trial_caller_def, mk_raw_function_def, fn_entry_label_def] >>
      gvs[trial_invoke_def, trial_alloca_def, trial_stop_def, trial_return_def, mk_inst_def,
          is_terminator_def, step_inst_non_invoke] >>
      rpt (pop_assum mp_tac) >>
      EVAL_TAC >>
      simp[dimword_def, eval_phis_def, phi_prefix_length_def, entry_taint_def,
           eval_operands_def, eval_operand_def, step_inst_base_opcode_eqs,
           EXISTS_OR_THM, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR] >>
      rpt strip_tac >>
      gvs[INDEX_FIND_def, eval_phis_def, phi_prefix_length_def, trial_saved_def,
          op_prov_def, default_internal_call_abi_def, adopt_return_fmp_def, bind_outputs_def]) >>
  disch_then (qspecl_then [`stk`, `PG`, `G`, `tn`, `func`, `i`, `s`] ACCEPT_TAC)
QED

Triviality trial_function_metadata:
  trial_callee.fn_name = "callee" /\
  (trial_caller T).fn_name = "entry" /\
  lookup_function "callee" (trial_context F).ctx_functions = SOME trial_callee /\
  lookup_function "entry" (trial_context F).ctx_functions = SOME (trial_caller F) /\
  fn_ir_vars (trial_caller F) = []
Proof
  EVAL_TAC
QED

Triviality trial_step_return:
  step_inst fuel C trial_return s = IntRet trial_ret s
Proof
  simp[trial_return_def, mk_inst_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
       eval_operands_def, eval_operand_def, trial_ret_def]
QED

Triviality trial_saved_source_fields:
  (trial_saved T).cf_fn = trial_caller T /\
  (trial_saved T).cf_inst = trial_invoke /\
  (trial_saved T).cf_state = trial_initial /\
  (trial_saved T).cf_params = [] /\ (trial_saved T).cf_prov = FEMPTY /\
  (trial_saved T).cf_tvar = FEMPTY /\ trial_invoke.inst_outputs = []
Proof
  simp[trial_saved_def, trial_invoke_def, mk_inst_def]
QED

Triviality trial_target_next:
  drop_control (trial_caller T) (trial_caller F) trial_initial saved /\
  active_inst (trial_caller F) inst
    (merge_callee_state saved s with vs_inst_idx := SUC saved.vs_inst_idx) ==>
  inst = trial_stop
Proof
  simp[drop_control_def, merge_callee_state_def] >>
  strip_tac >>
  `trial_initial.vs_current_bb = "entry" /\ trial_initial.vs_inst_idx = 0` by EVAL_TAC >>
  fs[] >>
  gvs[trial_caller_def, mk_raw_function_def, active_inst_def] >>
  gvs[lookup_block_def, FIND_thm]
QED

Triviality trial_target_resume_inst:
  drop_boundary trial_initial (trial_context T) (trial_context F) 0 D
    [trial_saved T] [NONE] FEMPTY entry_taint trial_callee trial_return
    trial_in_callee s n a [u] B HP H sites [saved] /\
  active_inst (trial_caller F) inst
    (merge_callee_state saved s with vs_inst_idx := SUC saved.vs_inst_idx) ==>
  inst = trial_stop
Proof
  simp[drop_boundary_def, drop_saved_def, trial_saved_source_fields, trial_function_metadata,
       drop_frame_def] >>
  strip_tac >> drule_all trial_target_next >> simp[]
QED

Triviality trial_pop_boundary:
  drop_boundary trial_initial (trial_context T) (trial_context F) 0 D
    [trial_saved T] [NONE] FEMPTY entry_taint trial_callee trial_return
    trial_in_callee s n a [u] B HP H sites [saved] ==>
  drop_boundary trial_initial (trial_context T) (trial_context F) 0 D
    [] [] FEMPTY entry_taint (trial_caller T) trial_alloca trial_caller_resume
    (merge_callee_state saved s with vs_inst_idx := SUC saved.vs_inst_idx)
    n u.of_owner [] (DRESTRICT B {id | FST id <> a}) u.of_params u.of_prov
    (DRESTRICT sites {id | FST id <> a}) []
Proof
  strip_tac >>
  mp_tac (Q.INST [`vs` |-> `trial_initial`, `Q` |-> `trial_return_guard`,
    `C` |-> `trial_context T`, `C'` |-> `trial_context F`, `lo` |-> `0`,
    `f` |-> `trial_saved T`, `stk` |-> `[]`, `PG` |-> `[NONE]`, `G` |-> `FEMPTY`,
    `tn` |-> `entry_taint`, `func` |-> `trial_callee`, `ri` |-> `trial_return`,
    `s` |-> `trial_in_callee`, `t` |-> `s`, `U` |-> `[]`, `ts` |-> `[]`,
    `fuel` |-> `0`, `ret` |-> `trial_ret`, `ret'` |-> `trial_ret`,
    `s1` |-> `trial_initial`, `t1` |-> `merge_callee_state saved s`,
    `next` |-> `trial_alloca`, `caller'` |-> `trial_caller F`,
    `bb` |-> `HD (trial_caller T).fn_blocks`] (SPEC_ALL trial_drop_return_reassembles)) >>
  simp[trial_saved_source_fields, trial_ret_guarded, trial_step_return, trial_drop_resume_eval,
       trial_function_metadata, trial_ret_def, adopt_return_fmp_def, bind_outputs_def] >>
  impl_tac
  >- (simp[trial_return_guard_def, decode_stop_def, in_decode_abort_prefix_def] >>
      EVAL_TAC >> simp[decode_abort_prefix_at_def, pure_decode_run_def, decode_fault_at_def,
                       pure_decode_opcode_def, operand_only_opcode_def]) >>
  simp[trial_caller_resume_def, trial_initial_def, init_venom_state_def, entry_taint_def, DRESTRICT_UNIV]
QED

Triviality trial_source_stop:
  frame_reachable_while trial_return_guard trial_initial (trial_context T)
    [] [] trial_alloca_prov trial_alloca_taint (trial_caller T) trial_stop
    (trial_allocated with vs_inst_idx := 2) /\
  ~decode_stop trial_alloca_prov trial_alloca_taint (trial_caller T)
    (trial_allocated with vs_inst_idx := 2)
Proof
  conj_tac
  >- (mp_tac (Q.SPECL [`trial_return_guard`, `trial_initial`, `trial_context T`, `[]`, `[]`,
        `FEMPTY`, `entry_taint`, `trial_caller T`, `trial_alloca`, `trial_stop`,
        `trial_caller_resume`, `trial_allocated`, `0`] frame_reachable_while_next) >>
      simp[trial_pop_before_skip, trial_drop_alloca_guard, trial_alloca_def, mk_inst_def,
           trial_alloca_prov_def, trial_alloca_taint_def, trial_caller_resume_def, trial_initial_def,
           init_venom_state_def, is_terminator_def, trial_drop_resume_eval]) >>
  simp[decode_stop_def, in_decode_abort_prefix_def] >>
  EVAL_TAC >> simp[decode_abort_prefix_at_def, pure_decode_run_def, decode_fault_at_def,
                   pure_decode_opcode_def, operand_only_opcode_def]
QED

Triviality trial_skip_boundary:
  drop_boundary trial_initial (trial_context T) (trial_context F) 0 D
    [] [] FEMPTY entry_taint (trial_caller T) trial_alloca trial_caller_resume
    t n owner [] B HP H sites [] ==>
  drop_boundary trial_initial (trial_context T) (trial_context F) 0 D
    [] [] trial_alloca_prov trial_alloca_taint (trial_caller T) trial_stop
    (trial_allocated with vs_inst_idx := 2) t n owner []
    (occurrence_sites_step owner B trial_alloca trial_allocated) HP
    (occurrence_step owner HP H trial_alloca trial_allocated) sites []
Proof
  strip_tac >>
  mp_tac (Q.INST [`vs` |-> `trial_initial`, `C` |-> `trial_context T`,
    `C'` |-> `trial_context F`, `lo` |-> `0`, `a` |-> `owner`,
    `stk` |-> `[]`, `U` |-> `[]`, `ts` |-> `[]`, `PG` |-> `[]`, `G` |-> `FEMPTY`,
    `tn` |-> `entry_taint`, `func` |-> `trial_caller T`, `target` |-> `trial_caller F`,
    `inst` |-> `trial_alloca`, `next` |-> `trial_stop`, `amount` |-> `32w`, `out` |-> `"dead"`,
    `s` |-> `trial_caller_resume`, `s1` |-> `trial_allocated`, `fuel` |-> `0`]
    (SPEC_ALL drop_alloca_skip_next)) >>
  simp[trial_drop_resume_eval, trial_alloca_prov_def, trial_alloca_taint_def,
       trial_function_metadata] >>
  impl_tac
  >- (`!i:num. i < 3 <=> i = 0 \/ i = 1 \/ i = 2` by decide_tac >>
      simp[wf_function_def, ssa_form_def, fn_has_entry_def, bb_well_formed_def,
           fn_succs_closed_def, fn_inst_ids_distinct_def] >>
      EVAL_TAC >>
      simp[dimword_def, is_terminator_def, get_successors_def, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR] >>
      rpt strip_tac >> `i < 3` by decide_tac >> gvs[is_terminator_def]) >>
  simp[trial_caller_resume_def, trial_initial_def, init_venom_state_def]
QED

Triviality trial_pop_sites:
  drop_boundary trial_initial (trial_context T) (trial_context F) 0 D
    [] [] FEMPTY entry_taint (trial_caller T) trial_alloca trial_caller_resume
    t n owner [] B HP H sites [] ==> sites = FEMPTY
Proof
  simp[drop_boundary_def, occurrence_annotation_ok_def, occurrence_allocas_ok_def,
       ld_joint_core_def, drop_saved_def] >>
  strip_tac >>
  `trial_caller_resume.vs_allocas = FEMPTY` by EVAL_TAC >>
  `B = FEMPTY` by
    (simp[fmap_eq_flookup, FLOOKUP_EMPTY] >> Cases >>
     rename1 `FLOOKUP B (a,k) = NONE` >>
     Cases_on `a = owner` >> fs[] >>
     Cases_on `FLOOKUP B (a,k)` >> fs[] >>
     `(a,k) IN FDOM B` by fs[FLOOKUP_DEF] >>
     res_tac >> fs[]) >>
  gvs[fmap_eq_flookup, FLOOKUP_EMPTY] >>
  gen_tac >> rename1 `FLOOKUP sites id = NONE` >>
  Cases_on `FLOOKUP sites id` >> simp[] >>
  rename1 `FLOOKUP sites id = SOME site` >>
  PairCases_on `site` >> res_tac >> gvs[]
QED

Triviality trial_alloca_taint_cut:
  trial_alloca_taint.t_stor = {} /\ trial_alloca_taint.t_trans = {} /\
  trial_alloca_taint.t_imm = {} /\
  (!i. dimword (:256) <= i ==> i NOTIN trial_alloca_taint.t_mem)
Proof
  simp[trial_alloca_taint_def, step_taint_def, trial_alloca_def, mk_inst_def,
       entry_taint_def, adopt_reset_def, store_taint_def, imm_taint_def, mem_taint_def,
       written_taint_def, new_site_bytes_def] >>
  simp[trial_caller_resume_def, trial_allocated_def, trial_initial_def, init_venom_state_def,
       update_var_def, FLOOKUP_UPDATE] >>
  simp[dimword_def, AllCaseEqs()]
QED

Triviality trial_post_ghosts:
  drop_ghosts 0 (dyn_floor (trial_context T) trial_initial) sites trial_callee HP H
    [NONE] FEMPTY entry_taint PG G tn ==>
  drop_ghosts 0 (dyn_floor (trial_context T) trial_initial) FEMPTY (trial_caller F)
    HP' H' [] trial_alloca_prov trial_alloca_taint [] FEMPTY (tn with t_var := FEMPTY)
Proof
  `dyn_floor (trial_context T) trial_initial = dimword (:256)` by
    (simp[dyn_floor_def, ctx_has_dalloca_def] >> EVAL_TAC) >>
  simp[drop_ghosts_def, trial_function_metadata, DRESTRICT_IS_FEMPTY,
       FLOOKUP_EMPTY, trial_alloca_taint_cut, entry_taint_def]
QED

Theorem trial_return_case:
  !D. pullback_return_case trial_return_guard (trial_context F)
        (pullback_or_stopped trial_return_guard trial_initial (trial_context T)
           (drop_rel trial_initial (trial_context T) (trial_context F) 0 D))
Proof
  simp[pullback_return_case_def, pullback_or_stopped_def, trial_return_guard_def,
       pullback_at_def, drop_rel_def, trial_no_revert_tail] >>
  rpt strip_tac >> gvs[] >>
  drule trial_source_history >> strip_tac >> gvs[] >>
  fs[drop_pair_def, drop_saved_frames_def] >>
  Cases_on `stk` >> gvs[] >>
  Cases_on `U` >> gvs[] >>
  gvs[trial_saved_source_fields, trial_function_metadata, trial_step_return] >>
  `f.cf_params = [] /\ f.cf_prov = FEMPTY /\ f.cf_tvar = FEMPTY` by
    (fs[drop_ghosts_def, trial_function_metadata, entry_taint_def] >>
     metis_tac[FLOOKUP_EXT, FLOOKUP_EMPTY]) >>
  gvs[trial_ret_def, adopt_return_fmp_def, bind_outputs_def] >>
  imp_res_tac trial_target_resume_inst >>
  gvs[] >>
  imp_res_tac trial_pop_boundary >>
  imp_res_tac trial_pop_sites >>
  imp_res_tac trial_skip_boundary >>
  disj1_tac >>
  qexistsl_tac [`[]`, `[]`, `trial_alloca_prov`, `trial_alloca_taint`, `trial_caller T`,
    `trial_allocated with vs_inst_idx := 2`] >>
  simp[trial_source_stop, trial_function_metadata] >>
  qexistsl_tac [`n`, `h.of_owner`,
    `occurrence_sites_step h.of_owner (DRESTRICT B {id | FST id <> a}) trial_alloca trial_allocated`,
    `h.of_params`, `occurrence_step h.of_owner h.of_params h.of_prov trial_alloca trial_allocated`,
    `FEMPTY`] >>
  gvs[] >>
  qpat_assum `drop_ghosts _ _ _ trial_callee _ _ _ _ _ _ _ _`
    (irule o MATCH_MP trial_post_ghosts)
QED
