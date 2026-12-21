Theory dftCreateHaltWindowSteps
Ancestors
  dftRunRel dftCorrectness venomExecSemantics venomEffects venomInst venomState
  venomWf dftGasOracleDefs dftScheduleOrder dftShape dftStructural dftDefs
  o1PassContract passSharedDefs venomExecProofs finite_map pred_set rich_list list arithmetic
  instIdxIndep contextCodegenRel unitMemInv o1ContractCfgNorm
  decodeAbortDefs readWindowTransport blockPrefixEquiv
Libs
  stepInstBaseLib

Theorem create_halt_window_empty_write_ok:
  inst_wf i /\ ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode /\
  i.inst_opcode <> INVOKE /\ Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  write_effects i.inst_opcode = empty_effects /\
  ~MEM i.inst_opcode [CREATE; CREATE2] /\ ~is_alloca_op i.inst_opcode /\
  ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
  (!op. MEM op i.inst_operands ==> ?v. eval_operand op s = SOME v) ==>
  ?u. step_inst_base i s = OK u
Proof
  strip_tac >> Cases_on `i.inst_opcode` >>
  fs[is_terminator_def, is_pseudo_def, is_alloca_op_def, write_effects_def,
     empty_effects_def, all_effects_def] >>
  fs[inst_wf_def] >>
  with_opcode_clause simp >>
  gvs[LENGTH_EQ_NUM_compute, DISJ_IMP_THM, FORALL_AND_THM] >>
  gvs[exec_pure1_def, exec_pure2_def, exec_pure3_def,
      exec_read0_def, exec_read1_def, exec_gas_def, AllCaseEqs()] >>
  Cases_on `s.vs_gas_readings` >> simp[]
QED

Theorem create_halt_window_output_nonpseudo:
  dft_fn_rel fn fn' /\ fn' = dft_fn fn /\ MEM bb fn'.fn_blocks /\
  bb.bb_instructions = front ++ obs::(ws ++ back) /\
  ~is_pseudo obs.inst_opcode ==>
  EVERY (\i. ~is_pseudo i.inst_opcode) (obs::ws)
Proof
  strip_tac >>
  `fn_pseudos_prefix fn'` by
    metis_tac[dft_fn_rel_def, dft_fn_pseudos_prefix] >>
  `pseudos_prefix bb` by metis_tac[fn_pseudos_prefix_def] >>
  simp[listTheory.EVERY_EL] >> rpt strip_tac >>
  qpat_x_assum `pseudos_prefix bb` mp_tac >> simp[pseudos_prefix_def] >>
  qexistsl_tac [`LENGTH front`, `LENGTH front + SUC n`] >>
  simp[EL_APPEND_EQN]
QED


Triviality window_source_value_label:
  from_block bi i /\ MEM (Label l) i.inst_operands /\
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> CODECOPY /\
  ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode ==>
  ?a. MEM a bi /\ MEM (Label l) a.inst_operands /\
      a.inst_opcode <> INVOKE /\ a.inst_opcode <> CODECOPY /\
      ~is_terminator a.inst_opcode /\ ~is_pseudo a.inst_opcode
Proof
  rw[from_block_def] >> gvs[]
  >- (qexists_tac `i` >> simp[]) >>
  qexists_tac `j` >> gvs[dftShapeTheory.flip_operands_operand_mem,
                           flip_operands_is_terminator] >>
  gvs[is_flippable_def, is_comparator_def] >>
  Cases_on `j.inst_opcode` >> gvs[is_commutative_def]
QED

Theorem create_halt_window_labels_bound:
  ctx_labels_bound C initial.vs_labels /\ MEM fn C.ctx_functions /\
  dft_fn_rel fn fn' /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  bb'.bb_instructions = front ++ ws ++ c::back /\
  ev_reachable orc initial C' p d fn' inst
    (t with vs_gas_readings := initial.vs_gas_readings) /\
  EVERY (\i. ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode /\
              i.inst_opcode <> INVOKE /\
              Eff_MEMORY NOTIN write_effects i.inst_opcode) ws /\
  MEM c.inst_opcode [CREATE; CREATE2] ==>
  !i l. MEM i (ws ++ [c]) /\ MEM (Label l) i.inst_operands ==>
        l IN FDOM ((t with vs_outcomes := TAKE n t.vs_outcomes).vs_labels)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> simp[] >>
  `t.vs_labels = initial.vs_labels` by
    (drule ev_reachable_labels >> simp[]) >>
  `i.inst_opcode <> INVOKE /\ i.inst_opcode <> CODECOPY /\
   ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode` by
    (Cases_on `MEM i ws`
     >- (qpat_x_assum `EVERY _ ws` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
         disch_then (qspec_then `i` mp_tac) >> simp[] >>
         Cases_on `i.inst_opcode = CODECOPY` >> simp[write_effects_def])
     >> gvs[MEM_APPEND, is_pseudo_def, is_terminator_def]) >>
  `MEM i bb'.bb_instructions` by (simp[MEM_APPEND] >> fs[MEM_APPEND]) >>
  qpat_x_assum `bb'.bb_instructions = front ++ ws ++ c::back` kall_tac >>
  drule_all dft_fn_rel_lookup_order >>
  simp[dftScheduleOrderTheory.dft_block_rel_def] >> strip_tac >>
  `from_block bb.bb_instructions i` by
    (qpat_x_assum `MEM i bb'.bb_instructions` mp_tac >>
     simp[MEM_APPEND, MEM_FILTER] >> fs[EVERY_MEM]) >>
  drule_all window_source_value_label >> strip_tac >>
  `MEM a (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >>
     metis_tac[venomExecProofsTheory.lookup_block_MEM]) >>
  fs[ctx_labels_bound_def] >> metis_tac[]
QED


Theorem create_halt_window_empty_write_frame:
  ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode /\
  ~is_alloca_op i.inst_opcode /\ inst_wf i /\ write_effects i.inst_opcode = empty_effects /\
  step_inst_base i s = OK u ==>
  u with <|vs_vars := s.vs_vars; vs_gas_readings := s.vs_gas_readings|> = s /\
  set i.inst_outputs SUBSET FDOM u.vs_vars /\
  !v. ~MEM v i.inst_outputs ==> lookup_var v u = lookup_var v s
Proof
  strip_tac >> Cases_on `i.inst_opcode` >>
  gvs[is_terminator_def, is_pseudo_def, is_alloca_op_def,
      write_effects_def, empty_effects_def, all_effects_def] >>
  fs[inst_wf_def] >>
  with_opcode_clause fs >>
  gvs[exec_pure1_def, exec_pure2_def, exec_pure3_def, exec_read0_def,
      exec_read1_def, exec_gas_def, AllCaseEqs()] >>
  gvs[update_var_def, lookup_var_def, FLOOKUP_UPDATE, SUBSET_DEF] >>
  simp[venom_state_component_equality] >>
  Cases_on `s.vs_gas_readings` >>
  gvs[update_var_def, lookup_var_def, FLOOKUP_UPDATE, SUBSET_DEF,
      venom_state_component_equality]
QED


Theorem create_halt_window_create_abort:
  MEM i.inst_opcode [CREATE; CREATE2] /\
  s.vs_call_ctx = r.vs_call_ctx /\ s.vs_outcomes = r.vs_outcomes /\
  (!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op r) ==>
  ((?u. step_inst_base i s = Abort ExHalt_abort u) <=>
   (?u. step_inst_base i r = Abort ExHalt_abort u))
Proof
  strip_tac >>
  `eval_operands i.inst_operands s = eval_operands i.inst_operands r` by
    metis_tac[venomStateTheory.eval_operands_agree] >>
  fs[MEM] >> gvs[] >>
  with_opcode_clause simp >>
  simp[exec_create_abort_iff] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[exec_create_abort_iff, FORALL_AND_THM, DISJ_IMP_THM]
QED


Theorem create_halt_window_clean_operands:
  s.vs_labels = r.vs_labels /\
  (!v. v NOTIN dirty ==> lookup_var v s = lookup_var v r) /\
  DISJOINT (set (inst_uses i)) dirty ==>
  !op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op r
Proof
  strip_tac >> Cases >> simp[eval_operand_def] >>
  strip_tac >> first_x_assum irule >>
  fs[DISJOINT_DEF, EXTENSION] >>
  metis_tac[operand_var_in_inst_uses]
QED

Theorem create_halt_window_memory_fact:
  s.vs_initial_fmp = r.vs_initial_fmp /\ s.vs_current_bb = r.vs_current_bb /\
  s.vs_inst_idx = j /\ s.vs_call_entry_fmp = r.vs_call_entry_fmp /\
  (!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op r) /\
  (decode_read_at fn i (r with vs_inst_idx := j) ==> decode_read_at fn i s) /\
  lowered_mem_fact eom C fn i (r with vs_inst_idx := j) ==>
  lowered_mem_fact eom C fn i s
Proof
  strip_tac >>
  `inst_mem_ranges i s = inst_mem_ranges i (r with vs_inst_idx := j)` by
    (irule supply_inst_mem_ranges_cong >> simp[eval_op_inst_idx]) >>
  gvs[lowered_mem_fact_def, lowered_mem_ok_def, in_revert_forward_def]
QED

Triviality clean_decode_operands:
  s.vs_labels = t.vs_labels /\
  (!v. MEM (Var v) i.inst_operands ==> lookup_var v s = lookup_var v t) ==>
  !op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t
Proof
  strip_tac >> Cases >> simp[eval_operand_def]
QED

Triviality clean_decode_step:
  pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT] ==>
  (!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t) /\
  step_inst_base i s = OK u ==>
  (i.inst_opcode = ASSERT /\ u = s /\ step_inst_base i t = OK t) \/
  ?out r r'. i.inst_outputs = [out] /\ u = update_var out r s /\
    step_inst_base i t = OK (update_var out r' t) /\
    (~MEM i.inst_opcode [MLOAD; ILOAD; SHA3] ==> r' = r)
Proof
  disch_then assume_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`i'` |-> `i`, `u` |-> `s`, `u1` |-> `u`]
    decode_window_step_operand_values) >>
  impl_tac >- (simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
               fs[MEM_EL] >> metis_tac[]) >>
  strip_tac
  >- (disj1_tac >> simp[]) >>
  disj2_tac >> qexistsl_tac [`out`, `r`, `r'`] >> fs[] >>
  metis_tac[]
QED

Triviality pure_decode_clean_live_ins:
  !xs s t.
    s.vs_labels = t.vs_labels /\ EVERY inst_wf xs /\
    (!a i b v. xs = a ++ i::b /\ MEM (Var v) i.inst_operands /\
       ~EXISTS (\h. MEM v h.inst_outputs) a ==> lookup_var v s = lookup_var v t) /\
    pure_decode_run xs s ==> pure_decode_run xs t
Proof
  Induct >- simp[pure_decode_run_def] >>
  rpt gen_tac >> strip_tac >> fs[EVERY_DEF] >>
  `!op. MEM op h.inst_operands ==> eval_operand op s = eval_operand op t` by
    (mp_tac (Q.INST [`i` |-> `h`] clean_decode_operands) >> simp[] >>
     impl_tac >- (rpt strip_tac >>
       qpat_x_assum `!a i b v. h::xs = _ /\ _ ==> _`
         (qspecl_then [`[]:instruction list`, `h`, `xs`, `v`] mp_tac) >> simp[]) >>
     simp[]) >>
  qpat_x_assum `pure_decode_run (h::xs) s` mp_tac >>
  simp_tac std_ss [Once pure_decode_run_def] >>
  disch_then (DISJ_CASES_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac strip_assume_tac))
  >- (simp[Once pure_decode_run_def, decode_fault_at_def] >>
      fs[decode_fault_at_def] >> metis_tac[MEM]) >>
  Cases_on `h.inst_opcode = NOP`
  >- (`h.inst_operands = [] /\ h.inst_outputs = []` by
        fs[pure_decode_opcode_def, operand_only_opcode_def] >>
      `s' = s` by fs[step_inst_base_opcode_eqs] >>
      simp[Once pure_decode_run_def, step_inst_base_opcode_eqs] >>
      disj2_tac >> first_x_assum irule >>
      qexists_tac `s with vs_inst_idx := SUC s.vs_inst_idx` >>
      simp[lookup_var_set_inst_idx] >> rpt strip_tac >>
      qpat_x_assum `!a i b v. h::xs = _ /\ _ ==> _`
         (qspecl_then [`h::a`, `i`, `b`, `v`] mp_tac) >>
      fs[]) >>
  `~MEM h.inst_opcode [MLOAD; ILOAD; SHA3]` by
    fs[pure_decode_opcode_def, operand_only_opcode_def] >>
  mp_tac (Q.INST [`i` |-> `h`, `u` |-> `s'`] clean_decode_step) >>
  simp[] >> impl_tac >- fs[] >> disch_then strip_assume_tac >>
  simp[Once pure_decode_run_def]
  >- (disj2_tac >> first_x_assum irule >>
      qexists_tac `s with vs_inst_idx := SUC s.vs_inst_idx` >>
      `h.inst_outputs = []` by fs[inst_wf_def] >>
      simp[lookup_var_set_inst_idx] >> rpt strip_tac >>
      qpat_x_assum `!a i b v. h::xs = _ /\ _ ==> _`
         (qspecl_then [`h::a`, `i`, `b`, `v`] mp_tac) >>
      fs[] >> metis_tac[]) >>
  disj2_tac >> first_x_assum irule >>
  qpat_assum `pure_decode_run xs _` (exists_tac o rand o concl) >>
  simp[lookup_var_set_inst_idx, update_var_def] >> rpt strip_tac >>
  Cases_on `v = out` >> simp[lookup_var_def, FLOOKUP_UPDATE] >>
  qpat_x_assum `!a i b v. h::xs = _ /\ _ ==> _`
     (qspecl_then [`h::a`, `i`, `b`, `v`] mp_tac) >>
  fs[lookup_var_def]
QED

Theorem create_halt_window_decode_witness:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  s.vs_inst_idx = r.vs_inst_idx /\ s.vs_labels = r.vs_labels /\
  (!v. v NOTIN dirty ==> lookup_var v s = lookup_var v r) /\
  MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\ i.inst_outputs = [out] /\
  step_inst_base i r = OK ru /\ step_inst_base i s = OK su /\
  read_window_anchored bb.bb_instructions r.vs_inst_idx m /\
  EVERY inst_wf (TAKE (m - r.vs_inst_idx) (DROP (SUC r.vs_inst_idx) bb.bb_instructions)) /\
  (!w. pure_decode_run
      (TAKE (m - r.vs_inst_idx) (DROP (SUC r.vs_inst_idx) bb.bb_instructions))
      (update_var out w ru with vs_inst_idx := SUC r.vs_inst_idx)) /\
  (!p v. r.vs_inst_idx < p /\ p <= m /\
     MEM (Var v) (EL p bb.bb_instructions).inst_operands /\
     ~(?q. r.vs_inst_idx <= q /\ q < p /\
           MEM v (EL q bb.bb_instructions).inst_outputs) ==> v NOTIN dirty) ==>
  decode_read_at fn i s
Proof
  strip_tac >>
  drule_all_then (fn th => ONCE_REWRITE_TAC [th]) decode_read_at_window >>
  simp[] >> qexists_tac `m` >> simp[] >>
  `?w. ru = update_var out w r` by metis_tac[decode_read_step_result] >>
  `?w. su = update_var out w s` by metis_tac[decode_read_step_result] >>
  gen_tac >> rename1 `pure_decode_run _ (update_var out word su with vs_inst_idx := _)` >>
  irule pure_decode_clean_live_ins >> simp[] >>
  qexists_tac `update_var out word ru with vs_inst_idx := SUC r.vs_inst_idx` >>
  simp[lookup_var_set_inst_idx, update_var_def] >>
  rpt strip_tac >>
  Cases_on `v = out` >> simp[lookup_var_def, FLOOKUP_UPDATE] >>
  qabbrev_tac `k = r.vs_inst_idx` >>
  qabbrev_tac `p = SUC k + LENGTH a` >>
  `p <= m /\ p < LENGTH bb.bb_instructions` by
    (qpat_x_assum `TAKE _ _ = a ++ [i'] ++ b` (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
     fs[Abbr `p`, read_window_anchored_def, LENGTH_TAKE, LENGTH_DROP] >> decide_tac) >>
  `EL p bb.bb_instructions = i'` by
    (qpat_x_assum `TAKE _ _ = a ++ [i'] ++ b` (mp_tac o Q.AP_TERM `EL (LENGTH (a:instruction list)):instruction list -> instruction`) >>
     simp[EL_APPEND_EQN, Abbr `p`] >>
     rw[EL_TAKE, EL_DROP, ADD_COMM]) >>
  `~(?q. k <= q /\ q < p /\ MEM v (EL q bb.bb_instructions).inst_outputs)` by
    (spose_not_then strip_assume_tac >>
     Cases_on `q = k`
     >- (`EL k bb.bb_instructions = i` by fs[get_instruction_def] >> gvs[]) >>
     `q - SUC k < LENGTH a /\ (q - SUC k) + SUC k = q` by
       (fs[Abbr `p`] >> decide_tac) >>
     `EL (q - SUC k) a = EL q bb.bb_instructions` by
       (qpat_x_assum `TAKE _ _ = a ++ [i'] ++ b`
          (mp_tac o Q.AP_TERM `EL (q - SUC k):instruction list -> instruction`) >>
        simp[EL_APPEND_EQN] >> rw[EL_TAKE, EL_DROP]) >>
     `MEM (EL (q - SUC k) a) a` by (simp[MEM_EL] >> metis_tac[]) >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `!p v. _ ==> v NOTIN dirty`
    (qspecl_then [`p`, `v`] mp_tac) >>
  simp[] >> impl_tac >- (fs[Abbr `p`] >> decide_tac) >> fs[lookup_var_def] >> metis_tac[]
QED
