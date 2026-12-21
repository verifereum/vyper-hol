Theory firstRepeatDretCfg
Ancestors
  firstRepeatDretOrigins firstRepeatCarry firstRepeatCfg firstRepeatPhi o1MakeSsaCfg
  dretDesugarProofs dretDesugarDefs venomInst venomWf unitShapeDefs
  irSupply venomState list rich_list pair

val dret_legal = ``\i. i.inst_opcode = DRET ==> EVERY dret_value_operand i.inst_operands``;

Triviality replacement_tail:
  replace_dret_inst s cursor i = SOME (res,s') ==>
  res <> [] /\ (LAST res).inst_opcode = RETFMP
Proof
  rw[replace_dret_inst_def, AllCaseEqs()] >>
  simp[APPEND_eq_NIL, LAST_APPEND_NOT_NIL, mk_inst_def]
QED

Triviality successor_labels:
  MAP THE (FILTER IS_SOME (MAP get_label ops)) = operand_ir_labels ops
Proof
  Induct_on `ops` >> simp[operand_ir_labels_def] >>
  Cases_on `h` >> simp[get_label_def, operand_ir_labels_def]
QED

Triviality legal_replacement_succs:
  EVERY dret_value_operand i.inst_operands /\ dret_value_operand cursor /\
  replace_dret_inst s cursor i = SOME (res,s') ==>
  get_successors (LAST res) = get_successors i
Proof
  strip_tac >>
  drule dret_value_operands_no_labels >> strip_tac >>
  drule_all replace_dret_inst_labels >> simp[inst_ir_labels_def] >> strip_tac >>
  drule replacement_tail >> strip_tac >>
  `operand_ir_labels (LAST res).inst_operands = []` by
    (drule LAST_MEM >> strip_tac >>
     fs[FLAT_EQ_NIL, EVERY_MEM, MEM_MAP, PULL_EXISTS, inst_ir_labels_def]) >>
  simp[get_successors_def, successor_labels]
QED

Triviality dret_insts_last:
  !insts s res s'. EVERY ^dret_legal insts /\ dret_value_operand cursor /\
    dret_desugar_insts s cursor insts = SOME (res,s') ==>
    (res = [] <=> insts = []) /\
    (insts <> [] ==> get_successors (LAST res) = get_successors (LAST insts) /\
       ((LAST res).inst_opcode = (LAST insts).inst_opcode \/
        (LAST res).inst_opcode = RETFMP))
Proof
  Induct >> simp[dret_desugar_insts_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = DRET` >> gvs[dret_desugar_insts_def, AllCaseEqs()] >>
  first_x_assum drule_all >> strip_tac >>
  Cases_on `insts = []` >> gvs[LAST_APPEND_NOT_NIL, LAST_DEF] >>
  drule replacement_tail >> strip_tac >> simp[] >>
  drule_all legal_replacement_succs >> simp[]
QED

Triviality insert_nonempty[simp]:
  insert_after_last_param new insts <> []
Proof
  Cases_on `insts` >> rw[insert_after_last_param_def]
QED

Triviality insert_keeps_last:
  !insts. insts <> [] /\ ~is_param_opcode (LAST insts).inst_opcode ==>
  LAST (insert_after_last_param new insts) = LAST insts
Proof
  Induct >> simp[insert_after_last_param_def] >>
  Cases_on `insts` >> simp[] >> rw[] >> fs[LAST_DEF]
QED

Triviality dret_blocks_cfg:
  !bbs s res s'.
    EVERY (\bb. bb_well_formed bb /\ EVERY ^dret_legal bb.bb_instructions) bbs /\
    dret_value_operand cursor /\ dret_desugar_blocks s cursor bbs = SOME (res,s') ==>
    MAP (\bb. (bb.bb_label,bb_succs bb)) res =
      MAP (\bb. (bb.bb_label,bb_succs bb)) bbs /\
    EVERY (\bb. bb.bb_instructions <> [] /\
      is_terminator (LAST bb.bb_instructions).inst_opcode) res
Proof
  Induct >> simp[dret_desugar_blocks_def] >> rpt gen_tac >> strip_tac >>
  gvs[AllCaseEqs(), bb_well_formed_def] >>
  first_x_assum drule_all >> strip_tac >>
  drule_all (BETA_RULE dret_insts_last) >> strip_tac >>
  Cases_on `h.bb_instructions` >> gvs[] >>
  Cases_on `insts` >> gvs[bb_succs_def, is_terminator_def]
QED

Triviality dret_function_cfg:
  wf_function fn /\ dret_desugar_function target s fn = SOME (out,s') ==>
  fn_labels out = fn_labels fn /\ fn_cfg_edge out = fn_cfg_edge fn
Proof
  strip_tac >> gvs[dret_desugar_function_def, AllCaseEqs()] >>
  rename1 `dret_desugar_blocks _ (Var entry) (first::rest) = SOME (first'::rest',_)` >>
  `EVERY (\bb. bb_well_formed bb /\ EVERY ^dret_legal bb.bb_instructions) (first::rest)` by
    (gvs[wf_function_def, dret_desugar_input_def, fn_insts_def,
         MEM_fn_insts_blocks_iff, EVERY_MEM] >> metis_tac[]) >>
  `dret_value_operand (Var entry)` by simp[dret_value_operand_def] >>
  drule_all (BETA_RULE dret_blocks_cfg) >> simp[] >> strip_tac >>
  `~is_param_opcode (LAST first'.bb_instructions).inst_opcode` by
    (Cases_on `(LAST first'.bb_instructions).inst_opcode` >>
     gvs[is_param_opcode_def, is_terminator_def]) >>
  `!new. bb_succs (first' with bb_instructions :=
          insert_after_last_param new first'.bb_instructions) = bb_succs first'` by
    (gen_tac >> drule_all insert_keeps_last >> disch_then (qspec_then `new` assume_tac) >>
     Cases_on `first'.bb_instructions` >>
     Cases_on `insert_after_last_param new first'.bb_instructions` >>
     gvs[bb_succs_def]) >>
  conj_tac
  >- (qpat_x_assum `MAP _ rest' = MAP _ rest`
        (mp_tac o Q.AP_TERM `MAP FST`) >>
      simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF]) >>
  irule cfg_blocks_edges >> simp[]
QED

Theorem dret_desugar_first_repeat_carry:
  wf_function fn /\ ir_supply_inst_ok supply /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\ fn_first_repeat_preds_bounded fn /\
  dret_desugar_function target supply fn = SOME (out,supply') ==>
  fn_first_repeat_preds_bounded out /\ fn_first_repeat_phis_non_degenerate out
Proof
  strip_tac >> drule_all dret_function_cfg >> strip_tac >>
  drule_all dret_desugar_no_phi >> strip_tac >>
  irule fn_first_repeat_carry >> qexists_tac `fn` >> simp[wf_function_def] >>
  fs[wf_function_def, fn_first_repeat_phis_non_degenerate_def, fn_insts_def,
     MEM_fn_insts_blocks_iff, EVERY_MEM] >>
  metis_tac[]
QED
