Theory dftGasAheadDefs
Ancestors
  dftGasOracleDefs venomEffects venomState venomInst rich_list list arithmetic

Definition gas_ahead_agree_def:
  gas_ahead_agree orc p d fn t <=>
    !bb m.
      lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
      t.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\
      (EL m bb.bb_instructions).inst_opcode = GAS /\
      EVERY (\i. i.inst_opcode <> INVOKE)
        (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)) ==>
      orc (p, d, (EL m bb.bb_instructions).inst_id) =
      case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                   (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions))))
                t.vs_gas_readings of
        [] => 0w
      | r :: _ => r
End

Definition gas_pad_def:
  gas_pad orc p d bb t =
    MAP (\i. orc (p,d,i.inst_id))
      (DROP (LENGTH t.vs_gas_readings)
        (FILTER (\i. i.inst_opcode = GAS)
          (FST (SPLITP (\i. i.inst_opcode = INVOKE)
                  (DROP t.vs_inst_idx bb.bb_instructions)))))
End

Definition gas_ahead_agree_upto_def:
  gas_ahead_agree_upto orc p d fn t n <=>
    !bb m.
      lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
      t.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\
      (EL m bb.bb_instructions).inst_opcode = GAS /\
      EVERY (\i. i.inst_opcode <> INVOKE)
        (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)) /\
      EVERY (\i. Eff_MEMORY NOTIN write_effects i.inst_opcode)
        (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)) /\
      LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2])
        (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions))) <= n ==>
      orc (p, d, (EL m bb.bb_instructions).inst_id) =
      case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                   (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions))))
                t.vs_gas_readings of
        [] => 0w
      | r :: _ => r
End

Theorem gas_ahead_agree_upto_bridge:
  !orc p d fn t n.
    gas_ahead_agree orc p d fn t ==> gas_ahead_agree_upto orc p d fn t n
Proof
  simp[gas_ahead_agree_def, gas_ahead_agree_upto_def] >> metis_tac[]
QED

Theorem gas_ahead_agree_upto_next:
  gas_ahead_agree_upto orc p d fn s n /\
  s'.vs_current_bb = s.vs_current_bb /\ s'.vs_inst_idx = SUC s.vs_inst_idx /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  i.inst_opcode <> INVOKE /\ Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  (if MEM i.inst_opcode [CREATE; CREATE2] then SUC n' = n else n' = n) /\
  s'.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings ==>
  gas_ahead_agree_upto orc p d fn s' n'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `gas_ahead_agree_upto _ _ _ _ _ _` (assume_tac o REWRITE_RULE [gas_ahead_agree_upto_def]) >>
  rw[gas_ahead_agree_upto_def] >>
  `s.vs_inst_idx < m /\ s.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >>
  `EL s.vs_inst_idx bb.bb_instructions = i` by gvs[get_instruction_def] >>
  `TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb.bb_instructions) =
    i :: TAKE (m - SUC s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)` by
    (`m - s.vs_inst_idx = SUC (m - SUC s.vs_inst_idx)` by decide_tac >>
     `s.vs_inst_idx + 1 = SUC s.vs_inst_idx` by decide_tac >>
     simp[Once DROP_EL_CONS, TAKE_def]) >>
  qpat_x_assum `!bb m. _` (qspecl_then [`bb`, `m`] mp_tac) >>
  Cases_on `MEM i.inst_opcode [CREATE; CREATE2]` >> Cases_on `i.inst_opcode = GAS` >>
  full_simp_tac (srw_ss()) [DROP_DROP_T, MEM, GSYM SUC_ONE_ADD] >>
  impl_tac >- decide_tac >> simp[GSYM ADD1]
QED

Theorem gas_pad_agree:
  (!bb' m.
     lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
     t.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
     (EL m bb'.bb_instructions).inst_opcode = GAS /\
     EVERY (\i. i.inst_opcode <> INVOKE)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions)) /\
     LENGTH (FILTER (\i. i.inst_opcode = GAS)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))) <
       LENGTH t.vs_gas_readings ==>
     (orc : (num # num) list # num # num -> 256 word) (p,d,(EL m bb'.bb_instructions).inst_id) =
     case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                  (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))))
               t.vs_gas_readings of
       [] => 0w
     | r :: _ => r) /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb ==>
  gas_ahead_agree orc p d fn'
    (t with <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb t;
              vs_outcomes := os|>)
Proof
  simp[gas_ahead_agree_def] >> strip_tac >>
  qx_gen_tac `m` >> strip_tac >>
  qabbrev_tac `rest = DROP t.vs_inst_idx bb.bb_instructions` >>
  qabbrev_tac `j = m - t.vs_inst_idx` >>
  qabbrev_tac `ng = LENGTH (FILTER (\i. i.inst_opcode = GAS) (TAKE j rest))` >>
  Cases_on `ng < LENGTH t.vs_gas_readings`
  >- (first_x_assum (qspecl_then [`bb`, `m`] mp_tac) >>
      impl_tac >- simp[Abbr `ng`, Abbr `j`, Abbr `rest`] >>
      disch_then (fn th => ONCE_REWRITE_TAC[th]) >>
      simp[Abbr `ng`, Abbr `j`, Abbr `rest`, DROP_APPEND1] >>
      Cases_on `DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
        (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)))) t.vs_gas_readings` >>
      fs[DROP_EQ_NIL]) >>
  `LENGTH t.vs_gas_readings <= ng` by decide_tac >>
  `j < LENGTH rest /\ EL j rest = EL m bb.bb_instructions` by
    (simp[Abbr `rest`, Abbr `j`, EL_DROP, LENGTH_DROP] >>
     `m - t.vs_inst_idx + t.vs_inst_idx = m` by decide_tac >> fs[]) >>
  `~EXISTS (\i. i.inst_opcode = INVOKE) (TAKE j rest)` by
    (qpat_x_assum `EVERY _ (TAKE j rest)` mp_tac >> simp[EVERY_MEM, EXISTS_MEM]) >>
  `rest = TAKE j rest ++ EL j rest :: DROP (SUC j) rest` by
    metis_tac[DROP_EL_CONS, TAKE_DROP, ADD1] >>
  `?gasTail. FILTER (\i. i.inst_opcode = GAS)
      (FST (SPLITP (\i. i.inst_opcode = INVOKE) rest)) =
     FILTER (\i. i.inst_opcode = GAS) (TAKE j rest) ++ EL j rest :: gasTail` by
    (qpat_assum `rest = _` (fn th => CONV_TAC (BINDER_CONV (LAND_CONV (ONCE_REWRITE_CONV [th])))) >>
     simp[SPLITP_APPEND, SPLITP, FILTER_APPEND] >>
     Cases_on `SPLITP (\i. i.inst_opcode = INVOKE) (DROP (SUC j) rest)` >> simp[]) >>
  qpat_x_assum `rest = _` kall_tac >>
  simp[gas_pad_def, MAP_DROP, DROP_APPEND2, DROP_DROP_T] >>
  `ng - LENGTH t.vs_gas_readings + LENGTH t.vs_gas_readings = ng` by decide_tac >>
  asm_rewrite_tac[] >> simp[DROP_APPEND2]
QED
