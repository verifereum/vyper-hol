Theory concretizeDecodeRun
Ancestors
  ptrDiscipline decodeAbortDefs venomInst venomState venomExecSemantics
  finite_map pred_set words list rich_list arithmetic

Theorem pure_decode_run_append[local]:
  !code st tail. pure_decode_run code st ==> pure_decode_run (code ++ tail) st
Proof
  Induct >> simp[Once pure_decode_run_def] >>
  rpt gen_tac >> simp[Once pure_decode_run_def] >>
  simp[Once pure_decode_run_def] >> metis_tac[]
QED

Theorem pure_decode_run_unchanged_prefix:
  !code s. pure_decode_run code s ==>
    ?prefix tail.
      code = prefix ++ tail /\ pure_decode_run prefix s /\
      EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
       pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) prefix
Proof
  Induct >- simp[Once pure_decode_run_def] >>
  rpt gen_tac >> disch_tac >> Cases_on `decode_fault_at h s`
  >- (qexistsl_tac [`[h]`, `code`] >>
      simp[Once pure_decode_run_def] >> fs[decode_fault_at_def]) >>
  qpat_x_assum `pure_decode_run (_::_) _` mp_tac >>
  simp[Once pure_decode_run_def] >>
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  first_x_assum drule >> strip_tac >>
  qexistsl_tac [`h::prefix`, `tail`] >>
  simp[Once pure_decode_run_def] >>
  fs[pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]
QED

Theorem decode_relocated_pure_run[local]:
  pure_decode_run code t /\
  (!prefix tail. code = prefix ++ tail /\
     EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
       pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) prefix ==>
     ?tail'. DROP t.vs_inst_idx bb'.bb_instructions = prefix ++ tail') ==>
  pure_decode_run (DROP t.vs_inst_idx bb'.bb_instructions) t
Proof
  strip_tac >> drule pure_decode_run_unchanged_prefix >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  gvs[] >> metis_tac[pure_decode_run_append]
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
       pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) prefix ==>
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

Theorem decode_read_window_pure[local]:
  read_window_anchored insts k m ==>
  EVERY (\i. pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT)
    (TAKE (m - k) (DROP (SUC k) insts))
Proof
  rw[read_window_anchored_def, EVERY_EL] >>
  `m - k <= LENGTH (DROP (SUC k) insts)` by (simp[] >> decide_tac) >>
  `n < m - k` by fs[] >>
  `k < n + SUC k /\ n + SUC k <= m /\ n + SUC k < LENGTH insts` by decide_tac >>
  simp[EL_TAKE, EL_DROP]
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
       pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) prefix ==>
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
       pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT)
    (EL s.vs_inst_idx bb.bb_instructions::win)` by
    (simp[] >> drule decode_read_window_pure >> fs[Abbr `win`, EVERY_MEM] >> metis_tac[]) >>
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
