Theory functionInlinerSiteReachReturnRoute
Ancestors
  functionInlinerDefs functionInlinerSiteLayout venomInst venomExecSemantics
  list rich_list arithmetic indexedLists

(* Fetch the exact copy or final jump from a rewritten return suffix.
   Instruction ids may have been renumbered, so compare executable fields. *)
Theorem inl_reach_return_suffix_fetch:
  MEM i.inst_opcode [RET; RETFMP] /\ i.inst_operands = ops ++ [pc] /\
  EVERY (\a. ~is_label_op a) ops /\
  MAP inline_inst_fields (DROP idx bb.bb_instructions) =
    MAP inline_inst_fields (FST (rewrite_inline_inst args outs r i n)) /\
  k <= LENGTH ops /\ get_instruction bb (idx + k) = SOME j ==>
  (if k < LENGTH ops then
     j.inst_opcode = ASSIGN /\ j.inst_operands = [EL k ops] /\
     j.inst_outputs = [EL k outs]
   else j.inst_opcode = JMP /\ j.inst_operands = [Label r] /\ j.inst_outputs = [])
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `~is_param_opcode i.inst_opcode` by fs[is_param_opcode_def] >>
  qabbrev_tac `copies = MAPi (\q a. <|inst_id := 0; inst_opcode := ASSIGN;
        inst_operands := [a]; inst_outputs := [EL q outs];
        inst_error_msg := NONE; inst_alloc_pin := NONE|>) ops` >>
  qabbrev_tac `jump = i with <|inst_opcode := JMP; inst_operands := [Label r]; inst_outputs := []|>` >>
  `FILTER (\a. ~is_label_op a) ops = ops` by simp[FILTER_EQ_ID] >>
  `FST (rewrite_inline_inst args outs r i n) = copies ++ [jump]` by
    (fs[MEM] >> simp[rewrite_inline_inst_def, LET_THM, Abbr`copies`, Abbr`jump`,
        TAKE_LENGTH_APPEND, FILTER_EQ_ID]) >>
  `LENGTH copies = LENGTH ops` by simp[Abbr`copies`] >>
  `k < LENGTH (DROP idx bb.bb_instructions)` by
    (qpat_assum `MAP inline_inst_fields _ = _` (mp_tac o AP_TERM ``LENGTH: (opcode # operand list # string list # string option) list -> num``) >>
     simp[] >> decide_tac) >>
  `k < LENGTH (copies ++ [jump])` by simp[] >>
  `inline_inst_fields j = inline_inst_fields (EL k (copies ++ [jump]))` by
    (qpat_x_assum `MAP inline_inst_fields _ = _`
       (mp_tac o Q.AP_TERM `EL k`) >>
     fs[get_instruction_def, AllCaseEqs(), EL_MAP, listTheory.EL_DROP, ADD_COMM]) >>
  `~(k < LENGTH ops) ==> k = LENGTH ops` by decide_tac >>
  Cases_on `k < LENGTH ops` >>
  fs[inline_inst_fields_def, EL_APPEND_EQN, Abbr`copies`, Abbr`jump`, EL_MAPi]
QED
