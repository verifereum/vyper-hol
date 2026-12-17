Theory dftCreateRowsJointExample
Ancestors
  dftCreateHaltBlockProbe frameJointTrace frameJointTransition frameOriginHistory
  contextCodegenRel staticAbortDefs venomInst venomState finite_map list words

val root = ``probe_initial T``;
val fn0 = ``probe_fn probe_d``;
val ctx = ``probe_ctx ^fn0``;
val block = ``probe_bb probe_d``;
val inst = ``HD probe_d``;
val state = ``^root with <|vs_prev_bb := NONE; vs_current_bb := "entry"; vs_inst_idx := 0|>``;
val config = ``JointConfig [] [] FEMPTY entry_taint ^fn0 ^inst ^state [] FEMPTY []
  [OriginInitial ^state; OriginObserve (OriginSnapshot ^fn0 [] FEMPTY FEMPTY ^inst ^state)]``;

Definition joint_create_example_premises_def:
  joint_create_example_premises <=>
    joint_trace ^root ^ctx ^config [] [] ^config /\
    0 <= LENGTH ([] : origin_event option list) /\
    EL 0 [^config] = ^config /\
    ALL_DISTINCT (fn_labels ^fn0) /\
    active_inst ^fn0 ^inst ^state /\
    MEM (^inst).inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]
End

Theorem joint_create_example_active[local]:
  active_inst ^fn0 ^inst ^state
Proof
  rewrite_tac[active_inst_def] >> qexists_tac `^block` >> EVAL_TAC
QED

Theorem joint_create_example_enters[local]:
  enters_block ^fn0 ^state ^state
Proof
  rewrite_tac[enters_block_def] >> qexistsl_tac [`^block`, `^state`] >> EVAL_TAC
QED

Theorem joint_create_example_premises:
  joint_create_example_premises = T
Proof
  simp[joint_create_example_premises_def, joint_trace_def, joint_chain_def,
    joint_create_example_active] >>
  rpt conj_tac
  >- (irule joint_initial_rules >>
      simp[joint_create_example_active, joint_create_example_enters] >>
      conj_tac >- EVAL_TAC >>
      qexists_tac `"entry"` >> EVAL_TAC) >>
  EVAL_TAC
QED

Theorem joint_create_example_static_prefix[local]:
  in_static_abort_prefix ^fn0 ^state
Proof
  rewrite_tac[in_static_abort_prefix_def, static_abort_at_def] >>
  conj_tac >- EVAL_TAC >>
  qexists_tac `^block` >> conj_tac >- EVAL_TAC >>
  qexists_tac `0` >> EVAL_TAC >> simp[]
QED

Theorem joint_create_example_old:
  (joint_create_example_premises ==> ~in_static_abort_prefix ^fn0 ^state) = F
Proof
  simp[joint_create_example_premises, joint_create_example_static_prefix]
QED

Theorem joint_create_example_new:
  (joint_create_example_premises ==> ~in_static_abort_prefix ^fn0 ^state \/
   ((^state).vs_call_ctx.cc_static /\ MEM (^inst).inst_opcode [CREATE; CREATE2])) = T
Proof
  simp[joint_create_example_premises, joint_create_example_static_prefix] >> EVAL_TAC
QED
