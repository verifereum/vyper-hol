Theory firstRepeatMem2Var
Ancestors
  firstRepeatCarry firstRepeatCfg firstRepeatPhi o1MakeSsaCfg
  mem2varDefs irSupply venomInst venomWf list rich_list

Triviality promote_inst_carry:
  m2v_promote_inst_supply pvar ao sz s i = (out,s') ==>
  out <> [] /\ get_successors (LAST out) = get_successors i /\
  (!j. MEM j out /\ j.inst_opcode = PHI ==> j = i)
Proof
  simp[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  rpt CASE_TAC >> strip_tac >>
  gvs[fresh_inst_id_def, LAST_DEF, get_successors_def, is_terminator_def] >> rpt strip_tac >> gvs[]
QED

Triviality rewrite_inst_carry:
  m2v_rewrite_inst_supply promos s i = (out,s') ==>
  out <> [] /\ get_successors (LAST out) = get_successors i /\
  (!j. MEM j out /\ j.inst_opcode = PHI ==> j = i)
Proof
  simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[LAST_DEF]
  >- (strip_tac >> gvs[LAST_DEF]) >>
  PairCases_on `x` >> simp[] >> metis_tac[promote_inst_carry]
QED

Triviality rewrite_insts_carry:
  !xs s ys s'.
    m2v_rewrite_insts_supply promos s xs = (ys,s') ==>
    (ys = [] <=> xs = []) /\
    (xs <> [] ==> get_successors (LAST ys) = get_successors (LAST xs)) /\
    (!j. MEM j ys /\ j.inst_opcode = PHI ==> MEM j xs)
Proof
  Induct >> simp[m2v_rewrite_insts_supply_def] >> rpt gen_tac >>
  Cases_on `m2v_rewrite_inst_supply promos s h` >>
  rename1 `m2v_rewrite_inst_supply promos s h = (chunk,s1)` >>
  Cases_on `m2v_rewrite_insts_supply promos s1 xs` >>
  strip_tac >> gvs[] >>
  drule rewrite_inst_carry >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  Cases_on `xs = []` >> gvs[LAST_DEF, LAST_APPEND_NOT_NIL, MEM_APPEND] >> metis_tac[]
QED

Triviality rewrite_blocks_carry:
  !bbs s bbs' s'.
    m2v_rewrite_blocks_supply promos s bbs = (bbs',s') ==>
    MAP (\bb. (bb.bb_label,bb_succs bb)) bbs' =
      MAP (\bb. (bb.bb_label,bb_succs bb)) bbs /\
    (!bb' i. MEM bb' bbs' /\ MEM i bb'.bb_instructions /\ i.inst_opcode = PHI ==>
     ?bb. MEM bb bbs /\ bb.bb_label = bb'.bb_label /\ MEM i bb.bb_instructions)
Proof
  Induct >> simp[m2v_rewrite_blocks_supply_def] >> rpt gen_tac >>
  Cases_on `m2v_rewrite_insts_supply promos s h.bb_instructions` >>
  rename1 `m2v_rewrite_insts_supply promos s h.bb_instructions = (insts,s1)` >>
  Cases_on `m2v_rewrite_blocks_supply promos s1 bbs` >>
  strip_tac >> gvs[] >>
  first_x_assum drule >> strip_tac >>
  drule rewrite_insts_carry >> strip_tac >>
  `bb_succs (h with bb_instructions := insts) = bb_succs h` by
    (Cases_on `h.bb_instructions` >> Cases_on `insts` >> gvs[bb_succs_def]) >>
  simp[] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem mem2var_first_repeat_carry:
  ALL_DISTINCT (fn_labels fn) /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn /\
  m2v_transform_function_supply s fn = SOME (fn',s') ==>
  fn_first_repeat_preds_bounded fn' /\ fn_first_repeat_phis_non_degenerate fn'
Proof
  simp[m2v_transform_function_supply_def, m2v_transform_function_supply_checked_def,
       m2v_transform_function_supply_raw_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule rewrite_blocks_carry >> strip_tac >>
  `fn_cfg_edge (fn with fn_blocks := bbs) = fn_cfg_edge fn` by
    (irule cfg_blocks_edges >> simp[]) >>
  `MAP (\bb. bb.bb_label) bbs = fn_labels fn` by
    (qpat_x_assum `block_succs_map bbs = _`
       (mp_tac o AP_TERM ``MAP FST : (string # string list) list -> string list``) >>
     simp[MAP_MAP_o, combinTheory.o_DEF, fn_labels_def]) >>
  irule fn_first_repeat_carry >> qexists_tac `fn` >>
  simp[fn_labels_def] >> metis_tac[]
QED
