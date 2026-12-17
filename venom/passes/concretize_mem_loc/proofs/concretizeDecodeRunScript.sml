Theory concretizeDecodeRun
Ancestors
  dftDecodePairedRead ptrDiscipline decodeAbortDefs venomInst venomState venomExecSemantics
  finite_map pred_set words list rich_list arithmetic

Theorem decode_layout_move_bounds:
  (!v b sz tag. FLOOKUP G v = SOME (b,sz) /\ tags v = SOME tag ==>
    target tag b sz = b \/ target tag b sz + sz < 2 ** 254) /\
  (!u v b sz. FLOOKUP G u = SOME (b,sz) /\ FLOOKUP G v = SOME (b,sz) /\
    0 < sz ==> tags u = tags v) /\
  move = (\v. case tags v of NONE => FST (THE (FLOOKUP G v))
    | SOME tag => target tag (FST (THE (FLOOKUP G v))) (SND (THE (FLOOKUP G v)))) ==>
  (!v. tags v = NONE ==> move v = FST (THE (FLOOKUP G v))) /\
  (!v b sz. FLOOKUP G v = SOME (b,sz) ==>
    (move v = b \/ move v + sz < dimword (:256)) /\
    (b + sz < 2 ** 254 ==> move v + sz < 2 ** 254)) /\
  (!u v b sz. FLOOKUP G u = SOME (b,sz) /\ FLOOKUP G v = SOME (b,sz) /\
    0 < sz ==> move u = move v)
Proof
  strip_tac >> conj_tac >- simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >> Cases_on `tags v` >> simp[] >>
      rename1 `tags v = SOME tag` >>
      `target tag b sz = b \/ target tag b sz + sz < 2 ** 254` by metis_tac[] >>
      gvs[wordsTheory.dimword_def] >> decide_tac) >>
  rpt strip_tac >> `tags u = tags v` by metis_tac[] >> simp[]
QED

Theorem pure_decode_run_unchanged_prefix:
  !code s. pure_decode_run code s ==>
    ?prefix tail.
      code = prefix ++ tail /\ pure_decode_run prefix s /\
      EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
       pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
       i.inst_opcode = NOP) prefix
Proof
  rpt strip_tac >> drule pure_decode_run_first_fault_prefix >> strip_tac >>
  qexistsl_tac [`TAKE (SUC i) code`, `DROP (SUC i) code`] >>
  simp[EVERY_EL, EL_TAKE] >>
  gen_tac >> strip_tac >>
  rename1 `j < _` >> Cases_on `j = i`
  >- gvs[decode_fault_at_def] >>
  `j < i` by decide_tac >> metis_tac[]
QED

Theorem decode_relocated_pure_run[local]:
  pure_decode_run code t /\
  (!prefix tail. code = prefix ++ tail /\
     EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
       pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
       i.inst_opcode = NOP) prefix ==>
     ?tail'. DROP t.vs_inst_idx bb'.bb_instructions = prefix ++ tail') ==>
  pure_decode_run (DROP t.vs_inst_idx bb'.bb_instructions) t
Proof
  strip_tac >> drule pure_decode_run_unchanged_prefix >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  gvs[] >> metis_tac[decodeAbortDefsTheory.pure_decode_run_append]
QED

Theorem decode_stop_relocated_pure_run:
  decode_stop G tn fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  ~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  (!v b sz. FLOOKUP G v = SOME (b,sz) ==>
    (reloc v = b \/ reloc v + sz < dimword (:256)) /\
    (b + sz < 2 ** 254 ==> reloc v + sz < 2 ** 254)) /\
  (!u v b sz. FLOOKUP G u = SOME (b,sz) /\ FLOOKUP G v = SOME (b,sz) /\
    0 < sz ==> reloc u = reloc v) /\
  (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
    lookup_var v t = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
  (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==>
    IS_SOME (lookup_var v t)) /\
  t.vs_labels = s.vs_labels /\ t.vs_call_ctx = s.vs_call_ctx /\
  t.vs_returndata = s.vs_returndata /\ t.vs_code = s.vs_code /\
  t.vs_data_section = s.vs_data_section /\
  (!prefix tail. DROP s.vs_inst_idx bb.bb_instructions = prefix ++ tail /\
     EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
       pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
       i.inst_opcode = NOP) prefix ==>
     ?tail'. DROP t.vs_inst_idx bb'.bb_instructions = prefix ++ tail') ==>
  pure_decode_run (DROP t.vs_inst_idx bb'.bb_instructions) t
Proof
  strip_tac >>
  qpat_x_assum `decode_stop _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [decode_stop_def, decode_prefix_reloc_ok_def]) >>
  gvs[] >>
  qpat_x_assum `!reloc t. _` (qspecl_then [`reloc`, `t`] mp_tac) >>
  fs[get_instruction_def, Excl "EXP"] >> strip_tac >>
  irule decode_relocated_pure_run >>
  qexists_tac `DROP s.vs_inst_idx bb.bb_instructions` >>
  simp[Excl "EXP"]
QED

Theorem decode_stop_relocated_read_window:
  decode_stop G tn fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  (!v b sz. FLOOKUP G v = SOME (b,sz) ==>
    (reloc v = b \/ reloc v + sz < dimword (:256)) /\
    (b + sz < 2 ** 254 ==> reloc v + sz < 2 ** 254)) /\
  (!u v b sz. FLOOKUP G u = SOME (b,sz) /\ FLOOKUP G v = SOME (b,sz) /\
    0 < sz ==> reloc u = reloc v) /\
  (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
    lookup_var v t = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
  (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v t)) /\
  t.vs_labels = s.vs_labels /\ t.vs_call_ctx = s.vs_call_ctx /\
  t.vs_returndata = s.vs_returndata /\ t.vs_code = s.vs_code /\
  t.vs_data_section = s.vs_data_section /\
  (!prefix tail. DROP s.vs_inst_idx bb.bb_instructions = prefix ++ tail /\
     EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
       pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
       i.inst_opcode = NOP) prefix ==>
     ?tail'. DROP t.vs_inst_idx bb'.bb_instructions = prefix ++ tail') ==>
  ?m t' out.
    read_window_anchored bb.bb_instructions s.vs_inst_idx m /\
    get_instruction bb' t.vs_inst_idx = SOME inst /\
    step_inst_base inst t = OK t' /\ inst.inst_outputs = [out] /\
    !v. pure_decode_run (TAKE (m - s.vs_inst_idx) (DROP (SUC t.vs_inst_idx) bb'.bb_instructions))
      (update_var out v t' with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  qpat_x_assum `decode_stop _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [decode_stop_def, decode_prefix_reloc_ok_def]) >>
  gvs[] >>
  qpat_x_assum `!reloc t. _` (qspecl_then [`reloc`,`t`] mp_tac) >>
  simp[Excl "EXP"] >> fs[get_instruction_def, Excl "EXP"] >> strip_tac >>
  qabbrev_tac `win = TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)` >>
  drule rich_listTheory.DROP_EL_CONS >> strip_tac >>
  `DROP s.vs_inst_idx bb.bb_instructions =
    EL s.vs_inst_idx bb.bb_instructions::(win ++
      DROP (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions))` by
    simp[Abbr `win`, ADD1, listTheory.TAKE_DROP] >>
  `EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
       pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
       i.inst_opcode = NOP)
    (EL s.vs_inst_idx bb.bb_instructions::win)` by
    (simp[] >> drule anchored_window_opcodes >> fs[Abbr `win`, EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `!prefix tail. _ ==> ?tail'. _`
    (qspecl_then [`EL s.vs_inst_idx bb.bb_instructions::win`,
      `DROP (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)`]
      (mp_tac o REWRITE_RULE [APPEND])) >>
  (impl_tac >- fs[MEM]) >> strip_tac >>
  `t.vs_inst_idx < LENGTH bb'.bb_instructions` by
    (CCONTR_TAC >> fs[DROP_LENGTH_TOO_LONG, NOT_LESS]) >>
  qpat_assum `t.vs_inst_idx < LENGTH bb'.bb_instructions`
    (strip_assume_tac o MATCH_MP rich_listTheory.DROP_EL_CONS) >>
  gvs[GSYM ADD1] >>
  `LENGTH win = m - s.vs_inst_idx` by
    (fs[Abbr `win`, read_window_anchored_def] >> simp[] >> decide_tac) >>
  qexists_tac `m` >> simp[] >>
  qpat_assum `LENGTH win = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  simp[listTheory.TAKE_APPEND1, TAKE_LENGTH_TOO_LONG]
QED

Theorem decode_stop_relocated_aligned:
  decode_stop G tn fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  get_instruction bbt kt = SOME inst /\
  (!m. read_window_anchored bb.bb_instructions s.vs_inst_idx m ==>
       read_window_anchored bbt.bb_instructions kt (kt + (m - s.vs_inst_idx))) /\
  (!prefix tail. DROP s.vs_inst_idx bb.bb_instructions = prefix ++ tail /\
     EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
       pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
       i.inst_opcode = NOP) prefix ==>
     ?tail'. DROP kt bbt.bb_instructions = prefix ++ tail') /\
  (!v b sz. FLOOKUP G v = SOME (b,sz) ==>
    (move v = b \/ move v + sz < dimword (:256)) /\
    (b + sz < 2 ** 254 ==> move v + sz < 2 ** 254)) /\
  (!u v b sz. FLOOKUP G u = SOME (b,sz) /\ FLOOKUP G v = SOME (b,sz) /\
    0 < sz ==> move u = move v) /\
  (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
    lookup_var v t = OPTION_MAP (reloc_var_val G move v) (lookup_var v s)) /\
  (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v t)) /\
  t.vs_labels = s.vs_labels /\ t.vs_call_ctx = s.vs_call_ctx /\
  t.vs_returndata = s.vs_returndata /\ t.vs_code = s.vs_code /\
  t.vs_data_section = s.vs_data_section ==>
  if kt < LENGTH bbt.bb_instructions /\
     MEM (EL kt bbt.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]
  then ?m t' out.
    read_window_anchored bbt.bb_instructions kt m /\
    step_inst_base (EL kt bbt.bb_instructions) t = OK t' /\
    (EL kt bbt.bb_instructions).inst_outputs = [out] /\
    !v. pure_decode_run (TAKE (m - kt)
          (DROP (SUC kt) bbt.bb_instructions))
        (update_var out v t' with vs_inst_idx := SUC t.vs_inst_idx)
  else pure_decode_run (DROP kt bbt.bb_instructions) t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `kt < LENGTH bbt.bb_instructions /\ EL kt bbt.bb_instructions = inst` by
    fs[get_instruction_def] >>
  qabbrev_tac `bt = bbt with bb_instructions :=
    REPLICATE t.vs_inst_idx inst ++ DROP kt bbt.bb_instructions` >>
  `!prefix tail. DROP s.vs_inst_idx bb.bb_instructions = prefix ++ tail /\
     EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
       pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
       i.inst_opcode = NOP) prefix ==>
     ?tail'. DROP t.vs_inst_idx bt.bb_instructions = prefix ++ tail'` by
    simp[Abbr `bt`, rich_listTheory.DROP_APPEND] >>
  Cases_on `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` >> asm_rewrite_tac[]
  >- (`MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` by metis_tac[MEM] >>
      mp_tac (Q.INST [`reloc` |-> `move`, `bb'` |-> `bt`] decode_stop_relocated_read_window) >>
      (impl_tac >- fs[]) >> strip_tac >>
      `DROP (SUC t.vs_inst_idx) bt.bb_instructions =
       DROP (SUC kt) bbt.bb_instructions` by
        simp[Abbr `bt`, DROP_DROP, ADD1, rich_listTheory.DROP_APPEND] >>
      `read_window_anchored bbt.bb_instructions kt
        (kt + (m - s.vs_inst_idx))` by metis_tac[] >>
      qexistsl_tac [`kt + (m - s.vs_inst_idx)`,`t'`,`out`] >>
      qpat_assum `EL kt bbt.bb_instructions = inst` SUBST1_TAC >>
      simp[] >>
      qpat_assum `DROP (SUC t.vs_inst_idx) bt.bb_instructions = _`
        (pure_once_rewrite_tac o single o SYM) >>
      first_assum ACCEPT_TAC) >>
  `~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` by metis_tac[MEM] >>
  mp_tac (Q.INST [`reloc` |-> `move`, `bb'` |-> `bt`]
        decode_stop_relocated_pure_run) >>
  (impl_tac >- simp[]) >>
  simp[Abbr `bt`, rich_listTheory.DROP_APPEND]
QED
