Theory o2TransportKeepLoopTrial
Ancestors
  o2TransportKeepTrial o1PassContract passSimulationDefs ptrDiscipline contextCodegenRel venomExecSemantics
  venomState venomInst stateFrame removeUnusedDefs list finite_map While

Definition loop_target_def:
  loop_target = remove_unused_function_with remove_unused_keep_alloca_op loop_source
End

Definition loop_jump_def:
  loop_jump = mk_inst 2 JMP [Label "body"] []
End

val () = computeLib.temp_set_EVAL_skip boolSyntax.conditional (SOME 1);
val () = computeLib.add_funs
  [WHILE, OWHILE_THM, FUNION_FEMPTY_1, FUNION_FEMPTY_2, FUNION_FUPDATE_1,
   FLOOKUP_FUNION, FLOOKUP_UPDATE, FLOOKUP_EMPTY];

Triviality loop_target_code:
  loop_target = mk_raw_function "entry"
    [<|bb_label := "entry"; bb_instructions := [mk_inst 0 JMP [Label "body"] []]|>;
     <|bb_label := "body"; bb_instructions := [loop_jump]|>]
Proof
  EVAL_TAC
QED

Theorem keep_loop_round:
  !s t fuel.
    keep_frame_agrees ["dead"] s t /\
    s.vs_current_bb = "body" /\ s.vs_inst_idx = 0 /\ t.vs_inst_idx = 0 ==>
    active_inst loop_source (mk_inst 1 MLOAD [Lit 0w] ["dead"]) s /\
    active_inst loop_source loop_jump
      (next_inst (update_var "dead" (mload 0 s) s)) /\
    active_inst loop_target loop_jump t /\
    step_inst fuel (mk_venom_context [loop_source] (SOME "entry")) loop_jump
      (next_inst (update_var "dead" (mload 0 s) s)) =
      OK (jump_to "body" (update_var "dead" (mload 0 s) s)) /\
    step_inst fuel (mk_venom_context [loop_target] (SOME "entry")) loop_jump t =
      OK (jump_to "body" t) /\
    enters_block loop_source (jump_to "body" (update_var "dead" (mload 0 s) s))
      (jump_to "body" (update_var "dead" (mload 0 s) s)) /\
    enters_block loop_target (jump_to "body" t) (jump_to "body" t) /\
    keep_frame_agrees ["dead"] (jump_to "body" (update_var "dead" (mload 0 s) s))
      (jump_to "body" t)
Proof
  rpt strip_tac >>
  gvs[loop_target_code, active_inst_def, loop_source_def, loop_jump_def,
      keep_frame_agrees_def, keep_gas_frame_def, execution_frame_def,
      enters_block_def, eval_phis_def, phi_prefix_length_def, next_inst_def,
      jump_to_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE,
      step_inst_non_invoke, step_inst_base_opcode_eqs, mk_inst_def,
      mk_raw_function_def, lookup_block_def, FIND_thm, EXISTS_OR_THM,
      LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR]
QED

Theorem keep_loop_reachable_round:
  frame_reachable_while (\_ _ _ _ _. T) vs
    (mk_venom_context [loop_source] (SOME "entry")) [] [] G tn
    loop_source (mk_inst 1 MLOAD [Lit 0w] ["dead"]) s /\
  frame_reachable_while (\_ _ _ _ _. T) vs
    (mk_venom_context [loop_target] (SOME "entry")) [] [] G' tn'
    loop_target loop_jump t /\
  keep_frame_agrees ["dead"] s t /\ ~s.vs_halted /\ ~t.vs_halted /\
  s.vs_current_bb = "body" /\ s.vs_inst_idx = 0 /\ t.vs_inst_idx = 0 ==>
  ?G1 tn1 G2 tn2.
    frame_reachable_while (\_ _ _ _ _. T) vs
      (mk_venom_context [loop_source] (SOME "entry")) [] [] G1 tn1
      loop_source (mk_inst 1 MLOAD [Lit 0w] ["dead"])
      (jump_to "body" (update_var "dead" (mload 0 s) s)) /\
    frame_reachable_while (\_ _ _ _ _. T) vs
      (mk_venom_context [loop_target] (SOME "entry")) [] [] G2 tn2
      loop_target loop_jump (jump_to "body" t) /\
    keep_frame_agrees ["dead"]
      (jump_to "body" (update_var "dead" (mload 0 s) s)) (jump_to "body" t)
Proof
  strip_tac >> drule_all keep_loop_round >>
  disch_then (qspec_then `0` strip_assume_tac) >>
  qabbrev_tac `ld = mk_inst 1 MLOAD [Lit 0w] ["dead"]` >>
  qabbrev_tac `s1 = update_var "dead" (mload 0 s) s` >>
  qabbrev_tac `C = mk_venom_context [loop_source] (SOME "entry")` >>
  qabbrev_tac `C' = mk_venom_context [loop_target] (SOME "entry")` >>
  qabbrev_tac `s2 = jump_to "body" s1` >>
  qabbrev_tac `t2 = jump_to "body" t` >>
  qabbrev_tac `Gd = step_prov [] G ld s1` >>
  qabbrev_tac `tnd = step_taint ld s s1 tn` >>
  `s1.vs_inst_idx = s.vs_inst_idx` by simp[Abbr `s1`, update_var_def] >>
  `frame_reachable_while (\_ _ _ _ _. T) vs C [] [] Gd tnd
      loop_source loop_jump (next_inst s1)` by
    (simp[Abbr `Gd`, Abbr `tnd`, next_inst_def] >>
     mp_tac (Q.SPECL [`\_ _ _ _ _. T`,`vs`,`C`,`[]`,`[]`,
       `G`,`tn`,`loop_source`,`ld`,`loop_jump`,`s`,`s1`,`0`]
       frame_reachable_while_next) >>
     gvs[Abbr `ld`, Abbr `s1`, keep_loop_deleted_step, mk_inst_def, next_inst_def,
         update_var_def, is_terminator_def]) >>
  `active_inst loop_source ld s2 /\ active_inst loop_target loop_jump t2` by
    simp[Abbr `ld`, Abbr `s2`, Abbr `t2`, jump_to_def, loop_target_code,
         active_inst_def, loop_source_def, mk_raw_function_def, mk_inst_def,
         LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM] >>
  qexistsl_tac [`entry_prov loop_source s2 Gd`,`entry_taint_vars loop_source s2 tnd`,
                `entry_prov loop_target t2 G'`,`entry_taint_vars loop_target t2 tn'`] >>
  simp[] >> conj_tac
  >- (mp_tac (Q.SPECL [`\_ _ _ _ _. T`,`vs`,`C`,`[]`,`[]`,`Gd`,`tnd`,
       `loop_source`,`loop_jump`,`ld`,`next_inst s1`,`s2`,`s2`,`0`]
       frame_reachable_while_block) >>
      simp[loop_jump_def, mk_inst_def, is_terminator_def, Abbr `s2`,
           Abbr `s1`, jump_to_def, update_var_def] >>
      fs[loop_jump_def, mk_inst_def, jump_to_def, update_var_def]) >>
  mp_tac (Q.SPECL [`\_ _ _ _ _. T`,`vs`,`C'`,`[]`,`[]`,`G'`,`tn'`,
      `loop_target`,`loop_jump`,`loop_jump`,`t`,`t2`,`t2`,`0`]
      frame_reachable_while_block) >>
  gvs[loop_jump_def, mk_inst_def, is_terminator_def, Abbr `t2`, jump_to_def]
QED

Triviality keep_loop_entry:
  (f = loop_source \/ f = loop_target) ==>
  frame_reachable_while (\_ _ _ _ _. T) keep_initial
    (mk_venom_context [f] (SOME "entry"))
    [] [] FEMPTY entry_taint f (mk_inst 0 JMP [Label "body"] []) keep_initial
Proof
  strip_tac >>
  irule (Q.INST [`name` |-> `"entry"`, `lbl` |-> `"entry"`]
          (SPEC_ALL frame_reachable_while_entry)) >>
  gvs[loop_target_code, loop_source_def, mk_raw_function_def, fn_entry_label_def, entry_block_def,
      mk_venom_context_def, lookup_function_def, lookup_block_def, FIND_thm,
      enters_block_def, active_inst_def, keep_initial_def, init_venom_state_def,
      eval_phis_def, phi_prefix_length_def, mk_inst_def, LEFT_AND_OVER_OR,
      RIGHT_AND_OVER_OR, EXISTS_OR_THM]
QED

Theorem keep_loop_body_reachable:
  frame_reachable_while (\_ _ _ _ _. T) keep_initial
    (mk_venom_context [loop_source] (SOME "entry")) [] [] FEMPTY entry_taint
    loop_source (mk_inst 1 MLOAD [Lit 0w] ["dead"]) (jump_to "body" keep_initial) /\
  frame_reachable_while (\_ _ _ _ _. T) keep_initial
    (mk_venom_context [loop_target] (SOME "entry")) [] [] FEMPTY entry_taint
    loop_target loop_jump (jump_to "body" keep_initial)
Proof
  conj_tac
  >- (mp_tac (Q.SPECL [`\_ _ _ _ _. T`,`keep_initial`,
      `mk_venom_context [loop_source] (SOME "entry")`,`[]`,`[]`,`FEMPTY`,`entry_taint`,
      `loop_source`,`mk_inst 0 JMP [Label "body"] []`,`mk_inst 1 MLOAD [Lit 0w] ["dead"]`,
      `keep_initial`,`jump_to "body" keep_initial`,`jump_to "body" keep_initial`,`0`]
      frame_reachable_while_block) >>
      simp[keep_loop_entry, enters_block_def, active_inst_def] >>
      EVAL_TAC >> simp[eval_phis_def, phi_prefix_length_def]) >>
  mp_tac (Q.SPECL [`\_ _ _ _ _. T`,`keep_initial`,
    `mk_venom_context [loop_target] (SOME "entry")`,`[]`,`[]`,`FEMPTY`,`entry_taint`,
    `loop_target`,`mk_inst 0 JMP [Label "body"] []`,`loop_jump`,
    `keep_initial`,`jump_to "body" keep_initial`,`jump_to "body" keep_initial`,`0`]
    frame_reachable_while_block) >>
  simp[keep_loop_entry, enters_block_def, active_inst_def, loop_target_code] >>
  EVAL_TAC >> simp[eval_phis_def, phi_prefix_length_def]
QED

Triviality loop_source_blocks:
  !fuel ctx s.
  ~s.vs_halted /\ MEM s.vs_current_bb ["entry";"body"] ==>
  run_blocks fuel ctx loop_source s = Error "out of fuel"
Proof
  Induct
  >- simp[Once run_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  simp[run_blocks_unfold, loop_source_def, lookup_block_def, FIND_thm,
       mk_raw_function_def] >>
  gvs[] >>
  simp[run_block_def, eval_phis_def, phi_prefix_length_def, mk_inst_def] >>
  simp[Once exec_block_def, get_instruction_def, step_inst_non_invoke,
       step_inst_base_opcode_eqs, exec_read1_def, eval_operand_def,
       is_terminator_def, update_var_def, jump_to_def] >>
  simp[Once exec_block_def, get_instruction_def, step_inst_non_invoke,
       step_inst_base_opcode_eqs, is_terminator_def, jump_to_def] >>
  first_x_assum (irule o REWRITE_RULE [loop_source_def, mk_raw_function_def, mk_inst_def]) >> simp[]
QED

Triviality loop_source_entry_selection[simp]:
  lookup_function "entry" [loop_source] = SOME loop_source /\
  fn_entry_label loop_source = SOME "entry"
Proof
  EVAL_TAC
QED

Theorem keep_loop_simulation:
  !D. ctx_sim_fuel I D (mk_venom_context [loop_source] (SOME "entry"))
    (mk_venom_context [loop_target] (SOME "entry")) keep_initial keep_initial
Proof
  simp[ctx_sim_fuel_def] >> rpt gen_tac >>
  `run_context fuel (mk_venom_context [loop_source] (SOME "entry")) keep_initial =
     run_blocks fuel (mk_venom_context [loop_source] (SOME "entry")) loop_source keep_initial` by
    simp[run_context_def, run_function_def, mk_venom_context_def,
         keep_initial_def, init_venom_state_def] >>
  simp[loop_source_blocks, keep_initial_def, init_venom_state_def, terminates_def]
QED
