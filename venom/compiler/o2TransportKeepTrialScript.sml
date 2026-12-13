Theory o2TransportKeepTrial
Ancestors
  o2FramePullbackTrial o1PassContract ptrDiscipline contextCodegenRel stateFrame removeUnusedDefs removeUnusedProofs
  venomExecSemantics venomState venomInst venomEffects
  passSimulationDefs unitTransformDefs stateEquiv crossBlockSimProofs words
  While list finite_map

Definition keep_caller_def:
  keep_caller = mk_raw_function "entry"
    [<|bb_label := "entry"; bb_instructions :=
       [mk_inst 0 GAS [] ["dead"];
        mk_inst 1 INVOKE [Label "callee"; Lit 0w] ["result"];
        mk_inst 2 ASSERT [Var "result"] [];
        mk_inst 3 STOP [] []]|>]
End

Definition keep_callee_def:
  keep_callee = mk_raw_function "callee"
    [<|bb_label := "callee"; bb_instructions :=
       [mk_inst 4 RETPC_PARAM [Lit 0w] ["pc"];
        mk_inst 5 GAS [] ["live"];
        mk_inst 6 RET [Var "live"; Var "pc"] []]|>]
End

Definition keep_source_def:
  keep_source = mk_venom_context [keep_callee;keep_caller] (SOME "entry")
End

Definition keep_target_def:
  keep_target = remove_unused_context_with remove_unused_keep_alloca_op keep_source
End

Definition keep_initial_def:
  keep_initial = init_venom_state "entry" with vs_gas_readings := [7w]
End

Definition keep_witness_def:
  keep_witness = keep_initial with vs_gas_readings := [99w;7w]
End

Definition keep_gas_frame_def:
  keep_gas_frame s = execution_frame (s with vs_gas_readings := [])
End

Definition keep_frame_agrees_def:
  keep_frame_agrees eliminated s t <=>
    keep_gas_frame s = keep_gas_frame t /\
    s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
    !v. ~MEM v eliminated ==> lookup_var v s = lookup_var v t
End

val () = computeLib.temp_set_EVAL_skip boolSyntax.conditional (SOME 1);
val () = computeLib.add_funs
  [WHILE, OWHILE_THM, numTheory.NOT_SUC, prim_recTheory.PRE, FUNION_FEMPTY_1, FUNION_FEMPTY_2, FUNION_FUPDATE_1,
   FLOOKUP_FUNION, FLOOKUP_UPDATE, FLOOKUP_EMPTY];

Theorem keep_program_ids:
  MAP (\bb. MAP (\i. i.inst_id) bb.bb_instructions)
    (FLAT (MAP (\f. f.fn_blocks) keep_target.ctx_functions)) =
  [[4;5;6];[1;2;3]]
Proof
  EVAL_TAC
QED

Theorem keep_target_code:
  keep_target =
    mk_venom_context
      [keep_callee; keep_caller with fn_blocks :=
        [<|bb_label := "entry"; bb_instructions :=
           [mk_inst 1 INVOKE [Label "callee"; Lit 0w] ["result"];
            mk_inst 2 ASSERT [Var "result"] []; mk_inst 3 STOP [] []]|>]]
      (SOME "entry")
Proof
  EVAL_TAC
QED

Triviality keep_word_check[simp,compute]:
  7 MOD dimword (:256) = 7 /\ 99 MOD dimword (:256) = 99
Proof
  simp[wordsTheory.dimword_def]
QED

Definition keep_final_def:
  keep_final src =
    (update_var "result" 7w
      (if src then update_var "dead" 99w (init_venom_state "entry")
       else init_venom_state "entry")) with
      <|vs_halted := T; vs_inst_idx := if src then 3 else 2|>
End

Triviality keep_runs:
  (!fuel. run_context (SUC (SUC fuel)) keep_source keep_witness = Halt (keep_final T) /\
          run_context (SUC (SUC fuel)) keep_target keep_initial = Halt (keep_final F)) /\
  ~terminates (run_context 0 keep_source keep_witness) /\
  ~terminates (run_context 1 keep_source keep_witness)
Proof
  simp[keep_target_code] >> EVAL_TAC >> simp[]
QED

Theorem keep_gas_simulation:
  gas_variant keep_witness keep_initial /\
  (!D. ctx_sim_fuel I D keep_source keep_target keep_witness keep_initial)
Proof
  conj_tac >- simp[gas_variant_def, keep_witness_def, keep_initial_def] >>
  rw[ctx_sim_fuel_def] >>
  Cases_on `fuel` >> fs[keep_runs] >>
  rename1 `SUC fuel` >> Cases_on `fuel` >> fs[keep_runs] >>
  irule unit_result_rel_dead_result_rel >>
  EVAL_TAC
QED

Definition loop_source_def:
  loop_source = mk_raw_function "entry"
    [<|bb_label := "entry"; bb_instructions :=
       [mk_inst 0 JMP [Label "body"] []]|>;
     <|bb_label := "body"; bb_instructions :=
       [mk_inst 1 MLOAD [Lit 0w] ["dead"];
        mk_inst 2 JMP [Label "body"] []]|>]
End

Theorem keep_loop_ids:
  MAP (\bb. MAP (\i. i.inst_id) bb.bb_instructions)
      (remove_unused_function_with remove_unused_keep_alloca_op loop_source).fn_blocks = [[0];[2]]
Proof
  EVAL_TAC
QED

Theorem keep_loop_deleted_step:
  !s fuel ctx.
    step_inst fuel ctx (mk_inst 1 MLOAD [Lit 0w] ["dead"]) s =
       OK (update_var "dead" (mload 0 s) s) /\
    keep_frame_agrees ["dead"] (update_var "dead" (mload 0 s) s) s
Proof
  simp[step_inst_non_invoke, mk_inst_def, step_inst_base_opcode_eqs,
       exec_read1_def, eval_operand_def, update_var_def, lookup_var_def,
       FLOOKUP_UPDATE, keep_frame_agrees_def, keep_gas_frame_def, execution_frame_def]
QED

Theorem keep_gas_deleted_step:
  !ctx fuel.
    step_inst fuel ctx (mk_inst 0 GAS [] ["dead"]) keep_witness =
      OK (update_var "dead" 99w keep_initial) /\
    keep_frame_agrees ["dead"] (update_var "dead" 99w keep_initial) keep_initial
Proof
  simp[step_inst_non_invoke, mk_inst_def, step_inst_base_opcode_eqs, exec_gas_def,
       keep_initial_def, keep_witness_def, keep_frame_agrees_def, keep_gas_frame_def,
       execution_frame_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED
