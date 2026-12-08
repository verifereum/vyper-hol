Theory lowerDloadReadWindowTrial
Ancestors
  readWindowTransportTrial lowerDloadDefs
  lowerDloadSupplySegment o1ContractLowerDload decodeAbortDefs
  venomFnScheduleRunner venomInst venomExecProofs irSupply list rich_list arithmetic

Triviality lower_dload_segment_old_output:
  lower_dload_inst_supply s inst = (code,s') /\
  MEM v s.irs_used_vars /\ MEM j code /\ MEM v j.inst_outputs ==>
  MEM v inst.inst_outputs
Proof
  Cases_on `inst.inst_opcode = DLOAD`
  >- (gvs[lower_dload_inst_supply_def, AllCaseEqs(), fresh_inst_id_def] >>
      rpt strip_tac >> imp_res_tac fresh_ir_var_contract >> gvs[]) >>
  Cases_on `inst.inst_opcode = DLOADBYTES`
  >- (gvs[lower_dload_inst_supply_def, AllCaseEqs(), fresh_inst_id_def] >>
      rpt strip_tac >> imp_res_tac fresh_ir_var_contract >> gvs[]) >>
  simp[lower_dload_inst_supply_def] >> rpt strip_tac >> gvs[]
QED

Triviality lower_dload_prefix_suc:
  i < LENGTH xs /\
  lower_dload_insts_supply s (TAKE i xs) = (pre,a) /\
  lower_dload_inst_supply a (EL i xs) = (code,b) ==>
  lower_dload_insts_supply s (TAKE (SUC i) xs) = (pre ++ code,b)
Proof
  strip_tac >> simp[TAKE_SUC_BY_TAKE, SNOC_APPEND] >>
  irule lower_dload_insts_supply_append_forward >>
  qexists_tac `a` >> simp[lower_dload_insts_supply_def]
QED

Triviality lower_dload_prefix_strict:
  !j i. i < j /\ j <= LENGTH xs ==>
  LENGTH (FST (lower_dload_insts_supply s (TAKE i xs))) <
  LENGTH (FST (lower_dload_insts_supply s (TAKE j xs)))
Proof
  Induct >- simp[] >> rpt gen_tac >> strip_tac >>
  `j < LENGTH xs` by decide_tac >>
  Cases_on `lower_dload_insts_supply s (TAKE j xs)` >>
  rename1 `lower_dload_insts_supply s (TAKE j xs) = (pre,a)` >>
  Cases_on `lower_dload_inst_supply a (EL j xs)` >>
  rename1 `lower_dload_inst_supply a (EL j xs) = (code,b)` >>
  drule_all lower_dload_prefix_suc >> strip_tac >>
  `code <> []` by metis_tac[lower_dload_inst_supply_nonempty] >>
  `0 < LENGTH code` by (Cases_on `code` >> gvs[]) >>
  Cases_on `i = j` >- (gvs[] >> decide_tac) >>
  `i < j /\ j <= LENGTH xs` by decide_tac >>
  first_x_assum drule_all >> simp[]
QED

Triviality lower_dload_ready_position:
  lower_dload_insts_supply s xs = (ys,s') /\ i < LENGTH xs /\
  (pure_decode_opcode (EL i xs).inst_opcode \/
   MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) /\
  pos = (\j. LENGTH (FST (lower_dload_insts_supply s (TAKE j xs)))) ==>
  pos i < LENGTH ys /\ EL (pos i) ys = EL i xs /\ pos (SUC i) = SUC (pos i)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `lower_dload_insts_supply s (TAKE i xs)` >>
  rename1 `lower_dload_insts_supply s (TAKE i xs) = (pre,a)` >>
  `lower_dload_inst_supply a (EL i xs) = ([EL i xs],a)` by
    (irule lower_dload_inst_supply_special >>
     gvs[pure_decode_opcode_def, operand_only_opcode_def]) >>
  drule_all lower_dload_prefix_suc >> strip_tac >>
  Cases_on `lower_dload_insts_supply a (DROP (SUC i) xs)` >>
  rename1 `lower_dload_insts_supply a (DROP (SUC i) xs) = (tail,b)` >>
  mp_tac (Q.SPECL [`TAKE (SUC i) xs`, `s`, `pre ++ [EL i xs]`, `a`,
                   `DROP (SUC i) xs`, `tail`, `b`]
    lower_dload_insts_supply_append_forward) >>
  simp[TAKE_DROP] >> strip_tac >>
  gvs[EL_APPEND_EQN, LENGTH_APPEND]
QED

Triviality lower_dload_no_write_interval:
  lower_dload_insts_supply s xs = (ys,s') /\ lo <= hi /\ hi < LENGTH xs /\
  MEM v s.irs_used_vars /\ ~writes_between xs v lo hi /\
  pos = (\j. LENGTH (FST (lower_dload_insts_supply s (TAKE j xs)))) ==>
  ~writes_between ys v (pos lo) (pos hi)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  PURE_REWRITE_TAC [writes_between_def] >> strip_tac >>
  drule_all lower_dload_insts_supply_position >>
  disch_then (qx_choosel_then [`pre`, `src`, `post`, `before`, `qi`, `code`, `qn`, `after`, `j`]
    strip_assume_tac) >>
  rename1 `EL t ys = EL j code` >>
  qabbrev_tac `i = LENGTH pre` >>
  `i < LENGTH xs /\ TAKE i xs = pre /\ EL i xs = src` by
    simp[Abbr `i`, EL_APPEND2, TAKE_LENGTH_APPEND] >>
  qpat_x_assum `xs = _` kall_tac >>
  `pos i = LENGTH before /\ pos (SUC i) = LENGTH before + LENGTH code` by
    (mp_tac (Q.INST [`a` |-> `qi`, `b` |-> `qn`, `pre` |-> `before`] lower_dload_prefix_suc) >> simp[]) >>
  `!a b. a < b /\ b <= LENGTH xs ==> pos a < pos b` by
    (rpt strip_tac >> simp[lower_dload_prefix_strict]) >>
  `pos i <= t /\ t < pos (SUC i)` by decide_tac >>
  `lo <= i` by
    (CCONTR_TAC >> `SUC i <= lo /\ SUC i <= LENGTH xs` by decide_tac >>
     `lo <= LENGTH xs` by decide_tac >>
     `pos (SUC i) <= pos lo` by metis_tac[LESS_OR_EQ] >>
     decide_tac) >>
  `i < hi` by
    (CCONTR_TAC >> `hi <= i /\ i <= LENGTH xs` by decide_tac >>
     `pos hi <= pos i` by metis_tac[LESS_OR_EQ] >> decide_tac) >>
  `MEM v qi.irs_used_vars /\ MEM (EL j code) code` by
    metis_tac[lower_dload_insts_supply_reserved_operand, EL_MEM] >>
  `MEM v src.inst_outputs` by metis_tac[lower_dload_segment_old_output] >>
  qpat_x_assum `~writes_between xs v lo hi` mp_tac >>
  PURE_REWRITE_TAC [writes_between_def, NOT_CLAUSES] >>
  metis_tac[]
QED

Triviality lower_dload_insts_read_window:
  lower_dload_insts_supply s xs = (ys,s') /\
  (!i v. i < LENGTH xs /\ MEM (Var v) (EL i xs).inst_operands ==>
         MEM v s.irs_used_vars) /\
  read_window_anchored xs k m ==>
  read_window_anchored ys
    (LENGTH (FST (lower_dload_insts_supply s (TAKE k xs))))
    (LENGTH (FST (lower_dload_insts_supply s (TAKE m xs))))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `pos = \j. LENGTH (FST (lower_dload_insts_supply s (TAKE j xs)))` >>
  `pos = (\j. LENGTH (FST (lower_dload_insts_supply s (TAKE j xs))))` by
    fs[markerTheory.Abbrev_def] >>
  `read_window_anchored ys (pos k) (pos m)` suffices_by simp[Abbr `pos`] >>
  mp_tac (Q.INST [
      `ready` |-> `\i. i < LENGTH xs /\
        (pure_decode_opcode (EL i xs).inst_opcode \/
         MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])`,
      `protected` |-> `s.irs_used_vars`] read_window_kept_positions) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- simp[]
      >- (rpt strip_tac >>
          qpat_assum `pos = _` (fn th => PURE_REWRITE_TAC [th]) >>
          CONV_TAC (DEPTH_CONV BETA_CONV) >>
          irule lower_dload_prefix_strict >> decide_tac)
      >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> mp_tac lower_dload_ready_position >>
          impl_tac >- (rpt conj_tac >> metis_tac[]) >> disch_then ACCEPT_TAC)
      >- (rpt strip_tac >> metis_tac[])
      >> rpt gen_tac >> strip_tac >> mp_tac lower_dload_no_write_interval >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Triviality lower_dload_blocks_read_window:
  !bbs s bbs' s' bb.
    lower_dload_blocks_supply s bbs = (bbs',s') /\
    lookup_block lbl bbs = SOME bb /\
    (!b i v. MEM b bbs /\ i < LENGTH b.bb_instructions /\
             MEM (Var v) (EL i b.bb_instructions).inst_operands ==>
             MEM v s.irs_used_vars) /\
    read_window_anchored bb.bb_instructions k m ==>
    ?bb' n a b. lookup_block lbl bbs' = SOME bb' /\
      n < LENGTH bbs /\ EL n bbs = bb /\
      a = SND (lower_dload_blocks_supply s (TAKE n bbs)) /\
      lower_dload_insts_supply a bb.bb_instructions = (bb'.bb_instructions,b) /\
      read_window_anchored bb'.bb_instructions
        (LENGTH (FST (lower_dload_insts_supply a (TAKE k bb.bb_instructions))))
        (LENGTH (FST (lower_dload_insts_supply a (TAKE m bb.bb_instructions))))
Proof
  Induct >- simp[lookup_block_def, FIND_thm] >>
  rpt gen_tac >>
  simp[Once lower_dload_blocks_supply_def, lower_dload_block_supply_def,
       AllCaseEqs(), lookup_block_def, FIND_thm] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `h.bb_label = lbl` >> gvs[]
  >- (qexistsl_tac [`bb with bb_instructions := insts`, `0`, `s1`] >>
      simp[FIND_thm, lower_dload_blocks_supply_def] >> irule lower_dload_insts_read_window >> metis_tac[]) >>
  simp[FIND_thm] >>
  drule (cj 1 lower_dload_insts_supply_reserved_operand) >> strip_tac >>
  rename1 `lower_dload_blocks_supply s1 bbs = (target,s')` >>
  qpat_x_assum `!s bbs' s' bb. _` (qspecl_then [`s1`, `target`, `s'`, `bb`] mp_tac) >>
  simp[lookup_block_def] >>
  impl_tac >- metis_tac[] >>
  disch_then (qx_choosel_then [`bb'`, `n`, `b`] strip_assume_tac) >>
  qexistsl_tac [`bb'`, `SUC n`, `b`] >>
  Cases_on `lower_dload_blocks_supply s1 (TAKE n bbs)` >>
  fs[lower_dload_blocks_supply_def, lower_dload_block_supply_def, AllCaseEqs()]
QED

Theorem lower_dload_function_supply_read_window_anchored:
  ir_supply_covers_fn s fn /\ lower_dload_function_supply s fn = (fn',s') /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ read_window_anchored bb.bb_instructions k m ==>
  ?bb' n a b. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    n < LENGTH fn.fn_blocks /\ EL n fn.fn_blocks = bb /\
    a = SND (lower_dload_blocks_supply s (TAKE n fn.fn_blocks)) /\
    lower_dload_insts_supply a bb.bb_instructions = (bb'.bb_instructions,b) /\
    read_window_anchored bb'.bb_instructions
      (LENGTH (FST (lower_dload_insts_supply a (TAKE k bb.bb_instructions))))
      (LENGTH (FST (lower_dload_insts_supply a (TAKE m bb.bb_instructions))))
Proof
  simp[lower_dload_function_supply_def, AllCaseEqs()] >> strip_tac >>
  gvs[] >>
  mp_tac (Q.SPECL [`fn.fn_blocks`, `s`, `bbs`, `s'`, `bb`]
    lower_dload_blocks_read_window) >>
  simp[] >> disch_then irule >> rpt strip_tac >>
  fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >>
  qpat_assum `!x. MEM x (fn_ir_vars fn) ==> _` irule >>
  simp[fn_ir_vars_def, block_ir_vars_def, inst_ir_vars_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[operand_var_in_inst_uses, EL_MEM]
QED
