Theory concretizePtrForwardingBoundary
Ancestors
  concretizeAssignProps concretizeStepStructure concretizeStepShape
  concretizeStepRetpc concretizeStageShape contextCodegenRel
  concretizeMemLocDefs passSharedDefs passTransform venomInst list rich_list finite_map arithmetic

Theorem ptr_forwarding_step_back:
  step_back_assign i op = SOME op' ==>
  step_back_assign (concretize_inst_with_positions p i) op = SOME op'
Proof
  Cases_on `i.inst_opcode = ALLOCA`
  >- (Cases_on `i.inst_outputs` >>
      simp[concretize_inst_with_positions_def] >>
      rename1 `i.inst_outputs = out::rest` >>
      Cases_on `rest` >> simp[concretize_inst_with_positions_def] >>
      Cases_on `FLOOKUP p (Allocation i.inst_id)` >>
      Cases_on `op` >>
      gvs[step_back_assign_def, mk_assign_inst_def, mk_nop_inst_def,
          AllCaseEqs()]) >>
  simp[concretize_positions_unchanged]
QED

Triviality ptr_forwarding_same_after_rewrite:
  !xs x y. same_after_assigns xs x y ==>
  same_after_assigns (MAP (concretize_inst_with_positions p) xs) x y
Proof
  Induct_on `xs` >- simp[same_after_assigns_def] >>
  rpt gen_tac >> Cases_on `x = y` >> simp[same_after_assigns_def] >>
  Cases_on `step_back_assign h x` >> Cases_on `step_back_assign h y` >>
  simp[] >> strip_tac >> imp_res_tac ptr_forwarding_step_back >> simp[]
QED

(* Backward order: the latest copy causes two unequal operands to meet;
   an earlier allocation must then be irrelevant, present or missing. *)
Theorem ptr_forwarding_alloca_prefix_eval:
  same_after_assigns
    [<|inst_id := 2; inst_opcode := ASSIGN;
        inst_operands := [Var "a"]; inst_outputs := ["b"]; inst_error_msg := NONE; inst_alloc_pin := NONE|>;
     <|inst_id := 1; inst_opcode := ALLOCA;
        inst_operands := [Lit 32w]; inst_outputs := ["a"]; inst_error_msg := NONE; inst_alloc_pin := NONE|>]
    (Var "b") (Var "a") /\
  same_after_assigns
    (FILTER (\i. i.inst_opcode <> NOP)
      (MAP (concretize_inst_with_positions (FEMPTY |+ (Allocation 1,64)))
        [<|inst_id := 2; inst_opcode := ASSIGN;
            inst_operands := [Var "a"]; inst_outputs := ["b"]; inst_error_msg := NONE; inst_alloc_pin := NONE|>;
         <|inst_id := 1; inst_opcode := ALLOCA;
            inst_operands := [Lit 32w]; inst_outputs := ["a"]; inst_error_msg := NONE; inst_alloc_pin := NONE|>]))
    (Var "b") (Var "a") /\
  same_after_assigns
    (FILTER (\i. i.inst_opcode <> NOP)
      (MAP (concretize_inst_with_positions FEMPTY)
        [<|inst_id := 2; inst_opcode := ASSIGN;
            inst_operands := [Var "a"]; inst_outputs := ["b"]; inst_error_msg := NONE; inst_alloc_pin := NONE|>;
         <|inst_id := 1; inst_opcode := ALLOCA;
            inst_operands := [Lit 32w]; inst_outputs := ["a"]; inst_error_msg := NONE; inst_alloc_pin := NONE|>]))
    (Var "b") (Var "a")
Proof
  EVAL_TAC
QED

Theorem ptr_forwarding_nop_prefix_eval:
  same_after_assigns
    [<|inst_id := 3; inst_opcode := NOP;
        inst_operands := []; inst_outputs := []; inst_error_msg := NONE; inst_alloc_pin := NONE|>;
     <|inst_id := 2; inst_opcode := ASSIGN;
        inst_operands := [Var "a"]; inst_outputs := ["b"]; inst_error_msg := NONE; inst_alloc_pin := NONE|>]
    (Var "b") (Var "a") /\
  same_after_assigns
    (FILTER (\i. i.inst_opcode <> NOP)
      (MAP (concretize_inst_with_positions FEMPTY)
        [<|inst_id := 3; inst_opcode := NOP;
            inst_operands := []; inst_outputs := []; inst_error_msg := NONE; inst_alloc_pin := NONE|>;
         <|inst_id := 2; inst_opcode := ASSIGN;
            inst_operands := [Var "a"]; inst_outputs := ["b"]; inst_error_msg := NONE; inst_alloc_pin := NONE|>]))
    (Var "b") (Var "a")
Proof
  EVAL_TAC
QED

Theorem ptr_forwarding_overwritten_alloca_eval:
  same_after_assigns
    [<|inst_id := 3; inst_opcode := ASSIGN;
        inst_operands := [Var "a"]; inst_outputs := ["b"]; inst_error_msg := NONE; inst_alloc_pin := NONE|>;
     <|inst_id := 2; inst_opcode := ASSIGN;
        inst_operands := [Lit 0w]; inst_outputs := ["a"]; inst_error_msg := NONE; inst_alloc_pin := NONE|>;
     <|inst_id := 1; inst_opcode := ALLOCA;
        inst_operands := [Lit 32w]; inst_outputs := ["a"]; inst_error_msg := NONE; inst_alloc_pin := NONE|>]
    (Var "b") (Lit 0w) /\
  same_after_assigns
    (FILTER (\i. i.inst_opcode <> NOP)
      (MAP (concretize_inst_with_positions (FEMPTY |+ (Allocation 1,64)))
        [<|inst_id := 3; inst_opcode := ASSIGN;
            inst_operands := [Var "a"]; inst_outputs := ["b"]; inst_error_msg := NONE; inst_alloc_pin := NONE|>;
         <|inst_id := 2; inst_opcode := ASSIGN;
            inst_operands := [Lit 0w]; inst_outputs := ["a"]; inst_error_msg := NONE; inst_alloc_pin := NONE|>;
         <|inst_id := 1; inst_opcode := ALLOCA;
            inst_operands := [Lit 32w]; inst_outputs := ["a"]; inst_error_msg := NONE; inst_alloc_pin := NONE|>]))
    (Var "b") (Lit 0w)
Proof
  EVAL_TAC
QED

Triviality ptr_forwarding_map_assign_interval:
  !xs. EVERY (\i. i.inst_opcode = ASSIGN) xs ==>
  MAP (concretize_inst_with_positions p) xs = xs
Proof
  Induct >> simp[] >> rpt strip_tac >> simp[concretize_positions_unchanged]
QED

Triviality ptr_forwarding_pair_rewrite:
  revert_forward_pair bb i j ==>
  revert_forward_pair (block_map_transform (concretize_inst_with_positions p) bb) i j
Proof
  simp[revert_forward_pair_def, get_instruction_def, block_map_transform_def, EL_MAP] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac strip_assume_tac)) >>
  conj_tac
  >- (rpt strip_tac >> gvs[] >>
      `k < LENGTH bb.bb_instructions` by decide_tac >>
      `(EL k bb.bb_instructions).inst_opcode = ASSIGN` by metis_tac[] >>
      simp[concretize_positions_unchanged]) >>
  `MAP (concretize_inst_with_positions p)
      (TAKE (j - SUC i) (DROP (SUC i) bb.bb_instructions)) =
    TAKE (j - SUC i) (DROP (SUC i) bb.bb_instructions)` by
    (irule ptr_forwarding_map_assign_interval >>
     simp[EVERY_EL, LENGTH_TAKE, LENGTH_DROP, EL_TAKE, EL_DROP] >>
     rpt strip_tac >> rename1 `k < _` >>
     `i < k + SUC i /\ k + SUC i < j /\
       k + SUC i < LENGTH bb.bb_instructions` by decide_tac >>
     metis_tac[]) >>
  simp[concretize_positions_unchanged, GSYM MAP_TAKE, GSYM MAP_DROP,
       GSYM MAP_REVERSE, ptr_forwarding_same_after_rewrite]
QED

Theorem ptr_forwarding_at_rewrite:
  revert_forward_at bb k ==>
  revert_forward_at (block_map_transform (concretize_inst_with_positions p) bb) k
Proof
  simp[revert_forward_at_def] >> metis_tac[ptr_forwarding_pair_rewrite]
QED
