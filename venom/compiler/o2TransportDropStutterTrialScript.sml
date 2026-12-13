Theory o2TransportDropStutterTrial
Ancestors
  o2TransportDropTrial o2RemoveUnusedDropAlloca o2RemoveUnusedDropRelation
  o2FramePullbackTrial o1PassContract o1LowerDloadOccurrence
  o1LowerDloadEnvironment o1LowerDloadJointRelation o1LowerDloadRelocationKernel
  o1LowerDloadShared ptrDiscipline contextCodegenRel decodeAbortDefs
  venomWf venomState venomInst venomExecSemantics finite_map list pred_set words

val drop_general_return_goal = ``
  !C C' vs lo D Q Q'.
    Q = (\G tn fn i s. ~decode_stop G tn fn s) /\
    Q' = (\G tn fn i s. ~decode_stop G tn fn s) /\
    o1_run_state_ok vs /\ dead_wf D /\
    venom_wf C /\ venom_wf C' /\
    EVERY wf_ssa C.ctx_functions /\ EVERY wf_ssa C'.ctx_functions /\
    o1_inv D 2 C vs /\ fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
    (!f. MEM f C.ctx_functions ==>
       ?f'. lookup_function f.fn_name C'.ctx_functions = SOME f' /\
            unused_alloca_drop f f') ==>
    pullback_return_case Q' C' (pullback_at Q vs C (drop_trial_pair vs C C' lo D))
``;

val () = if type_of drop_general_return_goal = type_of boolSyntax.T then ()
  else raise Fail "Expected a proposition";

Definition trial_return_guard_def:
  trial_return_guard G tn fn (i:instruction) s <=> ~decode_stop G tn fn s
End

Definition trial_invoke_def:
  trial_invoke = mk_inst 0 INVOKE [Label "callee"; Lit 0w] []
End

Definition trial_alloca_def:
  trial_alloca = mk_inst 1 ALLOCA [Lit 32w] ["dead"]
End

Definition trial_stop_def:
  trial_stop = mk_inst 2 STOP [] []
End

Definition trial_return_def:
  trial_return = mk_inst 3 RET [Lit 0w] []
End

Definition trial_caller_def:
  trial_caller source = mk_raw_function "entry"
    [<|bb_label := "entry"; bb_instructions :=
      if source then [trial_invoke; trial_alloca; trial_stop] else [trial_invoke; trial_stop]|>]
End

Definition trial_callee_def:
  trial_callee = mk_raw_function "callee"
    [<|bb_label := "callee"; bb_instructions := [trial_return]|>]
End

Definition trial_context_def:
  trial_context source = mk_venom_context [trial_callee; trial_caller source] (SOME "entry")
End

Definition trial_initial_def:
  trial_initial = init_venom_state "entry"
End

Definition trial_saved_def:
  trial_saved source =
    <|cf_fn := trial_caller source; cf_inst := trial_invoke; cf_state := trial_initial;
      cf_params := []; cf_prov := FEMPTY; cf_tvar := FEMPTY|>
End

Definition trial_in_callee_def:
  trial_in_callee = THE (setup_callee trial_callee [0w] trial_initial)
End

Definition trial_ret_def:
  trial_ret = <|iret_values := []; iret_adopt_fmp := NONE|>
End

Definition trial_caller_resume_def:
  trial_caller_resume = trial_initial with vs_inst_idx := 1
End

Definition trial_allocated_def:
  trial_allocated = (update_var "dead" 0w trial_caller_resume) with
    <|vs_allocas := FEMPTY |+ (1, (0,32)); vs_alloca_next := 32|>
End

val () = computeLib.temp_set_EVAL_skip boolSyntax.conditional (SOME 1);
val () = computeLib.add_funs [FLOOKUP_EMPTY, FLOOKUP_UPDATE, eval_phis_def,
  phi_prefix_length_def, lookup_block_def, FIND_thm, active_inst_def, enters_block_def];

Theorem trial_drop_resume_eval:
  active_inst (trial_caller T) trial_alloca trial_caller_resume /\
  ~MEM trial_alloca (fn_insts (trial_caller F)) /\
  active_inst (trial_caller F) trial_stop trial_caller_resume /\
  step_inst 0 (trial_context T) trial_return trial_in_callee = IntRet trial_ret trial_in_callee /\
  step_inst 0 (trial_context F) trial_return trial_in_callee = IntRet trial_ret trial_in_callee /\
  bind_outputs [] trial_ret.iret_values
    (adopt_return_fmp trial_ret (merge_callee_state trial_initial trial_in_callee)) =
    SOME trial_initial /\
  step_inst 0 (trial_context T) trial_alloca trial_caller_resume = OK trial_allocated /\
  active_inst (trial_caller T) trial_stop (trial_allocated with vs_inst_idx := 2)
Proof
  EVAL_TAC >> simp[dimword_def, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM]
QED

Theorem trial_drop_alloca_guard:
  !G tn. trial_return_guard G tn (trial_caller T) trial_alloca trial_caller_resume
Proof
  simp[trial_return_guard_def, decode_stop_def, in_decode_abort_prefix_def] >>
  EVAL_TAC >> simp[decode_abort_prefix_at_def, pure_decode_run_def, decode_fault_at_def,
    pure_decode_opcode_def, operand_only_opcode_def]
QED

Triviality trial_has_entry:
  !src.
  (trial_context src).ctx_entry = SOME "entry" /\
  lookup_function "entry" (trial_context src).ctx_functions = SOME (trial_caller src) /\
  fn_entry_label (trial_caller src) = SOME "entry" /\
  enters_block (trial_caller src)
    (trial_initial with <|vs_prev_bb := NONE; vs_current_bb := "entry"; vs_inst_idx := 0|>)
    trial_initial /\ active_inst (trial_caller src) trial_invoke trial_initial
Proof
  Cases >> EVAL_TAC >>
  simp[eval_phis_def, phi_prefix_length_def, EXISTS_OR_THM, LEFT_AND_OVER_OR,
       RIGHT_AND_OVER_OR]
QED

Triviality trial_call_setup:
  !src.
  trial_invoke.inst_opcode = INVOKE /\
  decode_invoke trial_invoke = SOME ("callee",[Lit 0w]) /\
  lookup_function "callee" (trial_context src).ctx_functions = SOME trial_callee /\
  eval_operands [Lit 0w] trial_initial = SOME [0w] /\
  setup_callee trial_callee [0w] trial_initial = SOME trial_in_callee /\
  enters_block trial_callee trial_in_callee trial_in_callee /\
  active_inst trial_callee trial_return trial_in_callee /\
  trial_return_guard FEMPTY entry_taint (trial_caller src) trial_invoke trial_initial /\
  trial_return_guard FEMPTY entry_taint trial_callee trial_return trial_in_callee
Proof
  Cases >>
  simp[trial_return_guard_def, decode_stop_def, in_decode_abort_prefix_def] >>
  EVAL_TAC >> simp[eval_phis_def, phi_prefix_length_def, decode_abort_prefix_at_def,
    pure_decode_run_def, decode_fault_at_def, pure_decode_opcode_def, operand_only_opcode_def]
QED

Triviality trial_entry_guarded:
  !src. frame_reachable_while trial_return_guard trial_initial (trial_context src)
    [] [] FEMPTY entry_taint (trial_caller src) trial_invoke trial_initial
Proof
  gen_tac >>
  mp_tac (Q.SPECL [`trial_return_guard`,`trial_initial`,`trial_context src`,
    `"entry"`,`trial_caller src`,`"entry"`,`trial_invoke`,`trial_initial`]
    frame_reachable_while_entry) >>
  simp[trial_has_entry]
QED

Theorem trial_ret_guarded:
  !src. frame_reachable_while trial_return_guard trial_initial (trial_context src)
    [trial_saved src] [NONE] FEMPTY entry_taint trial_callee trial_return trial_in_callee
Proof
  gen_tac >>
  mp_tac (Q.SPECL [`trial_return_guard`, `trial_initial`, `trial_context src`, `[]`, `[]`,
    `FEMPTY`, `entry_taint`, `trial_caller src`, `trial_invoke`, `trial_initial`,
    `"callee"`, `[Lit 0w]`, `trial_callee`, `[0w]`, `trial_in_callee`, `trial_in_callee`,
    `trial_return`] frame_reachable_while_call) >>
  simp[trial_entry_guarded, trial_has_entry, trial_call_setup, trial_saved_def,
       op_prov_def, entry_taint_def]
QED

Definition trial_owner_def:
  trial_owner = <|of_owner := 0; of_prov := FEMPTY; of_params := []|>
End

Triviality trial_ret_occurs:
  occ_frame_reachable trial_initial (trial_context T)
    [trial_saved T] [NONE] FEMPTY entry_taint trial_callee trial_return trial_in_callee
    2 1 [trial_owner] FEMPTY [NONE] FEMPTY
Proof
  `occ_frame_reachable trial_initial (trial_context T) [] [] FEMPTY
     entry_taint (trial_caller T) trial_invoke trial_initial 1 0 [] FEMPTY [] FEMPTY` by
    (mp_tac (Q.SPECL [`trial_initial`,`trial_context T`,`"entry"`,`trial_caller T`,
       `"entry"`,`trial_invoke`,`trial_initial`] occ_frame_reachable_entry) >>
     simp[trial_has_entry]) >>
  mp_tac (Q.SPECL [`trial_initial`, `trial_context T`, `[]`, `[]`,
    `FEMPTY`, `entry_taint`, `trial_caller T`, `trial_invoke`, `trial_initial`,
    `"callee"`, `[Lit 0w]`, `trial_callee`, `[0w]`, `trial_in_callee`, `trial_in_callee`,
    `trial_return`, `1`, `0`, `[]`, `FEMPTY`, `[]`, `FEMPTY`] occ_frame_reachable_call) >>
  simp[trial_has_entry, trial_call_setup, trial_saved_def, trial_owner_def,
       op_prov_def, entry_taint_def]
QED

Triviality trial_actual_filter:
  unused_alloca_drop (trial_caller T) (trial_caller F) /\
  unused_alloca_drop trial_callee trial_callee
Proof
  simp[unused_alloca_drop_def] >> conj_tac
  >- (qexists_tac `\i. i = trial_alloca` >>
      simp[trial_caller_def, mk_raw_function_def, trial_alloca_def, trial_invoke_def,
           trial_stop_def, mk_inst_def, instruction_component_equality] >>
      rpt strip_tac >> gvs[]) >>
  qexists_tac `\i. F` >> simp[trial_callee_def, mk_raw_function_def]
QED

Triviality trial_lookup[simp]:
  trial_callee.fn_name = "callee" /\
  (trial_caller T).fn_name = "entry" /\
  (trial_caller F).fn_name = "entry" /\
  lookup_function "entry" (trial_context F).ctx_functions = SOME (trial_caller F) /\
  lookup_function "callee" (trial_context F).ctx_functions = SOME trial_callee
Proof
  EVAL_TAC
QED

Triviality trial_drop_controls[simp]:
  drop_control trial_callee trial_callee trial_in_callee trial_in_callee /\
  drop_control (trial_caller T) (trial_caller F) trial_initial trial_initial
Proof
  simp[drop_control_def, lookup_block_def, FIND_thm, trial_caller_def, trial_callee_def,
       trial_in_callee_def, trial_initial_def, init_venom_state_def, setup_callee_def,
       mk_raw_function_def, fn_insts_def, fn_insts_blocks_def] >>
  EVAL_TAC >> simp[]
QED

Theorem trial_ret_has_boundary:
  !D. drop_boundary trial_initial (trial_context T) (trial_context F) 0 D
    [trial_saved T] [NONE] FEMPTY entry_taint trial_callee trial_return
    trial_in_callee trial_in_callee 2 1 [trial_owner] FEMPTY [NONE] FEMPTY FEMPTY
    [trial_initial]
Proof
  gen_tac >>
  simp[drop_boundary_def, trial_ret_occurs, trial_actual_filter, drop_saved_def,
       occurrence_annotation_ok_def, occurrence_saved_ok_def, occurrence_allocas_ok_def,
       occurrence_env_ok_def, occurrence_param_ok_def, trial_owner_def, trial_saved_def,
       ld_joint_core_def, ld_env_initial, ld_memory_agree_empty, ld_shared_agree_refl,
       ld_dyn_agree_def, ld_joint_geometry_def, ld_dyn_floor_ok_def,
       ld_joint_local_fields_def, drop_frame_def, ld_joint_allocas_def,
       ld_params_initial, ld_params_agree_def, ld_value_agree_identity] >>
  EVAL_TAC >> simp[dimword_def, ld_value_agree_def, word_agree_except_def]
QED

Theorem trial_pop_before_skip:
  !D.
  frame_reachable_while trial_return_guard trial_initial (trial_context T)
    [] [] FEMPTY entry_taint (trial_caller T) trial_alloca trial_caller_resume /\
  drop_boundary trial_initial (trial_context T) (trial_context F) 0 D
    [] [] FEMPTY entry_taint (trial_caller T) trial_alloca
    trial_caller_resume trial_caller_resume 2 0 [] FEMPTY [] FEMPTY FEMPTY []
Proof
  gen_tac >>
  mp_tac (Q.INST [`vs` |-> `trial_initial`, `Q` |-> `trial_return_guard`,
    `C` |-> `trial_context T`, `C'` |-> `trial_context F`, `lo` |-> `0`,
    `f` |-> `trial_saved T`, `stk` |-> `[]`, `PG` |-> `[NONE]`, `G` |-> `FEMPTY`,
    `tn` |-> `entry_taint`, `func` |-> `trial_callee`, `ri` |-> `trial_return`,
    `s` |-> `trial_in_callee`, `t` |-> `trial_in_callee`, `n` |-> `2`, `a` |-> `1`,
    `u` |-> `trial_owner`, `U` |-> `[]`, `B` |-> `FEMPTY`, `HP` |-> `[NONE]`,
    `H` |-> `FEMPTY`, `sites` |-> `FEMPTY`, `saved` |-> `trial_initial`, `ts` |-> `[]`,
    `fuel` |-> `0`, `ret` |-> `trial_ret`, `ret'` |-> `trial_ret`,
    `s1` |-> `trial_initial`, `t1` |-> `trial_initial`, `next` |-> `trial_alloca`,
    `caller'` |-> `trial_caller F`,
    `bb` |-> `HD (trial_caller T).fn_blocks`] (SPEC_ALL trial_drop_return_reassembles)) >>
  simp[trial_ret_has_boundary, trial_ret_guarded, trial_call_setup] >>
  impl_tac
  >- (simp[trial_saved_def, trial_ret_def, trial_return_def,
       trial_caller_resume_def, trial_invoke_def, adopt_return_fmp_def] >>
      EVAL_TAC >> simp[EXISTS_OR_THM, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR]) >>
  simp[trial_saved_def, trial_caller_resume_def, trial_owner_def, trial_initial_def,
       init_venom_state_def, entry_taint_def]
QED

Theorem trial_target_pop:
  frame_reachable_while trial_return_guard trial_initial (trial_context F)
    [] [] FEMPTY entry_taint (trial_caller F) trial_stop trial_caller_resume
Proof
  mp_tac (Q.SPECL [`trial_return_guard`, `trial_initial`, `trial_context F`, `trial_saved F`,
    `[]`, `[NONE]`, `FEMPTY`, `entry_taint`, `trial_callee`, `trial_return`,
    `trial_in_callee`, `trial_ret`, `trial_in_callee`, `trial_initial`, `trial_stop`, `0`]
    frame_reachable_while_ret) >>
  simp[trial_ret_guarded, trial_call_setup, trial_drop_resume_eval,
       trial_saved_def, trial_invoke_def, mk_inst_def, trial_caller_resume_def,
       trial_initial_def, init_venom_state_def, entry_taint_def] >>
  EVAL_TAC >> simp[]
QED

Triviality trial_caller_wf:
  wf_function (trial_caller T) /\ ssa_form (trial_caller T)
Proof
  `!i:num. i < 3 <=> i = 0 \/ i = 1 \/ i = 2` by decide_tac >>
  simp[wf_function_def, ssa_form_def, fn_has_entry_def, bb_well_formed_def,
       fn_succs_closed_def, fn_inst_ids_distinct_def] >>
  EVAL_TAC >>
  simp[is_terminator_def, get_successors_def, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR] >>
  rpt strip_tac >>
  `i < 3` by decide_tac >> gvs[is_terminator_def]
QED

Definition trial_alloca_prov_def:
  trial_alloca_prov = step_prov [] FEMPTY trial_alloca trial_allocated
End

Definition trial_alloca_taint_def:
  trial_alloca_taint = step_taint trial_alloca trial_caller_resume trial_allocated entry_taint
End

Theorem trial_drop_return_stutters:
  !D.
  frame_reachable_while trial_return_guard trial_initial (trial_context F)
    [] [] FEMPTY entry_taint (trial_caller F) trial_stop trial_caller_resume /\
  pullback_at trial_return_guard trial_initial (trial_context T)
    (drop_trial_pair trial_initial (trial_context T) (trial_context F) 0 D)
    [] [] FEMPTY entry_taint (trial_caller F) trial_stop trial_caller_resume
Proof
  simp[trial_target_pop, pullback_at_def] >> gen_tac >>
  qexistsl_tac [`[]`, `[]`, `trial_alloca_prov`, `trial_alloca_taint`,
    `trial_caller T`, `trial_stop`, `trial_allocated with vs_inst_idx := 2`] >>
  simp[drop_trial_pair_def, trial_drop_resume_eval] >>
  conj_tac
  >- (mp_tac (Q.SPECL [`trial_return_guard`, `trial_initial`, `trial_context T`, `[]`, `[]`,
        `FEMPTY`, `entry_taint`, `trial_caller T`, `trial_alloca`, `trial_stop`,
        `trial_caller_resume`, `trial_allocated`, `0`] frame_reachable_while_next) >>
      simp[trial_pop_before_skip, trial_drop_alloca_guard, trial_alloca_def, mk_inst_def,
           trial_alloca_prov_def, trial_alloca_taint_def, trial_caller_resume_def, trial_initial_def,
           init_venom_state_def, is_terminator_def, trial_drop_resume_eval]) >>
  qexistsl_tac [`2`, `0`, `[]`, `occurrence_sites_step 0 FEMPTY trial_alloca trial_allocated`,
    `[]`, `occurrence_step 0 [] FEMPTY trial_alloca trial_allocated`, `FEMPTY`] >>
  mp_tac (Q.INST [`vs` |-> `trial_initial`, `C` |-> `trial_context T`,
    `C'` |-> `trial_context F`, `lo` |-> `0`, `n` |-> `2`, `a` |-> `0`,
    `stk` |-> `[]`, `U` |-> `[]`, `ts` |-> `[]`, `PG` |-> `[]`, `G` |-> `FEMPTY`,
    `B` |-> `FEMPTY`, `HP` |-> `[]`, `H` |-> `FEMPTY`, `sites` |-> `FEMPTY`,
    `tn` |-> `entry_taint`, `func` |-> `trial_caller T`, `target` |-> `trial_caller F`,
    `inst` |-> `trial_alloca`, `next` |-> `trial_stop`, `amount` |-> `32w`, `out` |-> `"dead"`,
    `s` |-> `trial_caller_resume`, `t` |-> `trial_caller_resume`, `s1` |-> `trial_allocated`,
    `fuel` |-> `0`] (SPEC_ALL drop_alloca_skip_next)) >>
  simp[trial_pop_before_skip, trial_caller_wf, trial_drop_resume_eval,
       trial_alloca_prov_def, trial_alloca_taint_def] >>
  impl_tac
  >- (simp[trial_alloca_def, trial_allocated_def, mk_inst_def, dimword_def] >>
      EVAL_TAC >> simp[]) >>
  simp[trial_caller_resume_def, trial_initial_def, init_venom_state_def]
QED

Theorem trial_drop_pop_metadata:
  (trial_saved F).cf_fn = trial_caller F /\
  (trial_saved F).cf_inst = trial_invoke /\
  (trial_saved F).cf_state = (trial_saved T).cf_state /\
  (trial_saved F).cf_params = (trial_saved T).cf_params /\
  DRESTRICT (trial_saved F).cf_prov (COMPL (set (trial_saved F).cf_inst.inst_outputs)) = FEMPTY /\
  (entry_taint with t_var :=
    DRESTRICT (trial_saved F).cf_tvar (COMPL (set (trial_saved F).cf_inst.inst_outputs))) =
  entry_taint
Proof
  simp[trial_saved_def, trial_invoke_def, mk_inst_def, entry_taint_def]
QED

Theorem trial_drop_ret_pullback:
  !D. pullback_at trial_return_guard trial_initial (trial_context T)
    (drop_trial_pair trial_initial (trial_context T) (trial_context F) 0 D)
    [trial_saved F] [NONE] FEMPTY entry_taint trial_callee trial_return trial_in_callee
Proof
  gen_tac >> simp[pullback_at_def] >>
  qexistsl_tac [`[trial_saved T]`, `[NONE]`, `FEMPTY`, `entry_taint`,
    `trial_callee`, `trial_return`, `trial_in_callee`] >>
  simp[trial_ret_guarded, drop_trial_pair_def, trial_call_setup] >>
  qexistsl_tac [`2`, `1`, `[trial_owner]`, `FEMPTY`, `[NONE]`, `FEMPTY`, `FEMPTY`] >>
  `(trial_saved F).cf_state = trial_initial` by simp[trial_saved_def] >>
  simp[trial_ret_has_boundary]
QED
