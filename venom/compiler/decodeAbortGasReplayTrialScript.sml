Theory decodeAbortGasReplayTrial
Ancestors
  decodeAbortDefs dftGasOracleDefs venomExecSemantics
  venomState venomInst venomEffects finite_map list rich_list
  dftGasFromListUnion dftGasFromListTraceDefs dftGasFromListTraceNames
  dftGasFromListTracePrefix dftGasFromListReadings dftPacketNativeContinuation
  requestCutNativeAbortVisit sorting arithmetic

Definition decode_read_trial_fn_def:
  decode_read_trial_fn addr =
    mk_raw_function "entry"
      [<|bb_label := "entry";
         bb_instructions :=
           [mk_inst 0 MLOAD [Lit addr] ["loaded"];
            mk_inst 1 GAS [] ["reading"];
            mk_inst 2 ASSERT [Lit 0w] [];
            mk_inst 3 STOP [] []]|>]
End

Definition decode_read_trial_ctx_def:
  decode_read_trial_ctx addr =
    mk_venom_context [decode_read_trial_fn addr] (SOME "entry")
End

Theorem decode_read_trial_excluded:
  ~in_decode_abort_prefix (decode_read_trial_fn addr)
    (s with <|vs_current_bb := "entry"; vs_inst_idx := 0|>)
Proof
  simp[in_decode_abort_prefix_def, decode_read_trial_fn_def,
       mk_raw_function_def, lookup_block_def, FIND_thm, decode_abort_run_def,
       decode_fault_at_def, decode_prefix_opcode_def, mk_inst_def,
       step_inst_base_opcode_eqs, exec_read1_def, eval_operand_def]
QED

val entry_simps =
  [decode_read_trial_ctx_def, decode_read_trial_fn_def, mk_venom_context_def,
   mk_raw_function_def, lookup_block_def, lookup_function_def, FIND_thm,
   fn_entry_label_def, entry_block_def, eval_phis_def, phi_prefix_length_def,
   mk_inst_def];

val instruction_simps =
  [get_instruction_def, step_inst_base_opcode_eqs, exec_read1_def,
   eval_operand_def, is_terminator_def, mk_inst_def];

Triviality trial_native_abort:
  ?post.
    run_context 1 (decode_read_trial_ctx addr)
      (s with vs_gas_readings := reading::rest) = Abort Revert_abort post /\
    lookup_var "reading" post = SOME reading /\ post.vs_returndata = []
Proof
  simp (run_context_def :: run_function_def :: entry_simps) >>
  simp (Once run_blocks_def :: entry_simps) >>
  ntac 3 (simp (Once exec_block_def :: step_inst_non_invoke ::
               exec_gas_def :: instruction_simps)) >>
  simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE, revert_state_def,
       set_returndata_def]
QED

Triviality trial_oracle_abort:
  ?post.
    ev_context orc 1 (decode_read_trial_ctx addr) s = Abort Revert_abort post /\
    lookup_var "reading" post = SOME (orc ([],1,1))
Proof
  simp (ev_context_def :: ev_function_def :: entry_simps) >>
  simp (Once ev_blocks_def :: entry_simps) >>
  ntac 3 (simp (Once ev_block_def :: Once ev_step_def ::
               ev_gas_def :: instruction_simps)) >>
  simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE, revert_state_def,
       set_returndata_def]
QED

Triviality gas_variant_lookup:
  gas_variant s t ==> lookup_var name s = lookup_var name t
Proof
  simp[o1PassContractTheory.gas_variant_def] >> disch_then SUBST1_TAC >> simp[lookup_var_def]
QED

Theorem decode_read_trial_excluded_no_shared_oracle:
  reading7 <> reading8 ==>
  ~in_decode_abort_prefix (decode_read_trial_fn addr)
    (s with <|vs_current_bb := "entry"; vs_inst_idx := 0|>) /\
  ~(?orc.
    (!fuel. gas_res_rel
      (run_context fuel (decode_read_trial_ctx addr)
        (s with vs_gas_readings := [reading7] ++ [0w]))
      (ev_context orc fuel (decode_read_trial_ctx addr)
        (s with vs_gas_readings := [reading8]))) /\
    (!fuel. gas_res_rel
      (run_context fuel (decode_read_trial_ctx addr)
        (s with vs_gas_readings := [reading8]))
      (ev_context orc fuel (decode_read_trial_ctx addr)
        (s with vs_gas_readings := [reading8]))))
Proof
  simp[decode_read_trial_excluded] >> strip_tac >> CCONTR_TAC >> gvs[] >>
  qpat_x_assum `!fuel. gas_res_rel _ _` (qspec_then `1` assume_tac) >>
  qpat_x_assum `!fuel. gas_res_rel _ _` (qspec_then `1` assume_tac) >>
  qspecl_then [`addr`, `s`, `reading7`, `[0w]`] strip_assume_tac
    (Q.GENL [`addr`, `s`, `reading`, `rest`] trial_native_abort) >>
  qspecl_then [`addr`, `s`, `reading8`, `[]`] strip_assume_tac
    (Q.GENL [`addr`, `s`, `reading`, `rest`] trial_native_abort) >>
  qspecl_then [`addr`, `s with vs_gas_readings := [reading8]`, `orc`]
    strip_assume_tac (Q.GENL [`addr`, `s`, `orc`] trial_oracle_abort) >>
  fs[gas_res_rel_def] >> metis_tac[gas_variant_lookup, optionTheory.SOME_11]
QED

Triviality decode_read_writes_output:
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ inst.inst_outputs = [out] /\
  step_inst_base inst s = OK u ==>
  ?value. u = update_var out value s
Proof
  simp[] >> strip_tac >>
  gvs[step_inst_base_opcode_eqs, exec_read1_def, AllCaseEqs()] >> metis_tac[]
QED

Triviality decode_abort_run_next:
  decode_abort_run (inst::rest) s /\ ~decode_fault_at inst s ==>
  decode_prefix_opcode inst.inst_opcode /\
  ?u. step_inst_base inst s = OK u /\
      decode_abort_run rest (u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  simp[Once decode_abort_run_def] >>
  strip_tac >> simp[] >>
  Cases_on `inst.inst_outputs = [] \/ ~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (gvs[] >> metis_tac[]) >>
  gvs[] >>
  qmatch_goalsub_rename_tac `post with vs_inst_idx := _` >>
  `?value. post = update_var out value s` by
    (irule decode_read_writes_output >> qexists_tac `inst` >> simp[]) >>
  gvs[] >> first_x_assum (qspec_then `value` mp_tac) >> simp[update_var_def]
QED

Triviality decode_fault_step:
  decode_fault_at inst s ==>
  inst.inst_opcode = ASSERT /\
  step_inst_base inst s = Abort Revert_abort (revert_state (set_returndata [] s))
Proof
  rw[decode_fault_at_def, step_inst_base_opcode_eqs] >> gvs[]
QED

Triviality decode_prefix_trace_block:
  !todo s.
    DROP s.vs_inst_idx bb.bb_instructions = todo /\ decode_abort_run todo s ==>
    ?pre i t.
      trace_block p d fuel C fn bb s = pre ++ [((p,d,i.inst_id),fn,i,t)] /\
      trace_gas (trace_block p d fuel C fn bb s) = [] /\
      decode_fault_at i t
Proof
  Induct >- simp[decode_abort_run_def] >> qx_genl_tac [`inst`,`s`] >>
  strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME inst /\
    DROP (SUC s.vs_inst_idx) bb.bb_instructions = todo` by
    (`s.vs_inst_idx < LENGTH bb.bb_instructions` by
       (CCONTR_TAC >> metis_tac[DROP_EQ_NIL, NOT_CONS_NIL, arithmeticTheory.NOT_LESS]) >>
     drule DROP_CONS_EL >> strip_tac >> fs[get_instruction_def]) >>
  drule trace_block_visit >> disch_then assume_tac >>
  Cases_on `decode_fault_at inst s`
  >- (drule decode_fault_step >> strip_tac >>
      qexistsl [`[]`,`inst`,`s`] >>
      fs[step_inst_non_invoke, trace_step_noninvoke, visit_gas_def]) >>
  drule_all decode_abort_run_next >> strip_tac >>
  `inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS /\
    ~is_terminator inst.inst_opcode` by
    (fs[decode_prefix_opcode_def] >>
     strip_tac >> fs[write_effects_def, all_effects_def, empty_effects_def]) >>
  first_x_assum (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp[] >> strip_tac >>
  qexistsl [`((p,d,inst.inst_id),fn,inst,s)::pre`,`i`,`t`] >>
  qpat_x_assum `trace_gas (trace_block _ _ _ _ _ _ _) = []` mp_tac >>
  simp[step_inst_non_invoke, trace_step_noninvoke, visit_gas_def]
QED

Triviality abort_visit_finishes_trace:
  ALL_DISTINCT (MAP FST (head ++ [visit:list_visit] ++ rest)) /\
  head ++ [visit] ++ rest = pre ++ [visit] ==>
  rest = []
Proof
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
  strip_tac >> namedCases_on `rest` ["", "rest_head rest_tail"] >> simp[] >>
  `LAST (rest_head::rest_tail) = visit` by
    (qpat_assum `_ = pre ++ [visit]` (mp_tac o Q.AP_TERM `LAST`) >> simp[]) >>
  `MEM (FST visit) (MAP FST (rest_head::rest_tail))` by
    (simp[MEM_MAP] >> qexists_tac `visit` >>
     mp_tac (Q.ISPECL [`rest_head:list_visit`,`rest_tail:list_visit list`] MEM_LAST) >> simp[]) >>
  fs[ALL_DISTINCT_APPEND]
QED

Triviality recorded_at_native_terminal:
  (!n. trace_context n C s = trace_blocks [] 0 n C root entry) /\
  (!err. run_blocks fuel C root entry <> Error err) ==>
  !k w. recorded C s k w <=>
    MEM (k,w) (trace_gas (trace_blocks [] 0 fuel C root entry))
Proof
  strip_tac >>
  qpat_assum `!n. trace_context n C s = _`
    (fn th => pure_rewrite_tac[recorded_def, th]) >>
  rpt gen_tac >> eq_tac >- (
    strip_tac >> Cases_on `n <= fuel`
    >- (`?extra. trace_blocks [] 0 fuel C root entry =
          trace_blocks [] 0 n C root entry ++ extra` by
          (irule (cj 3 trace_prefix) >> simp[]) >>
        qpat_assum `trace_blocks [] 0 fuel C root entry =
            trace_blocks [] 0 n C root entry ++ _` SUBST1_TAC >>
        simp_tac bool_ss [trace_gas_append, MEM_APPEND] >>
        disj1_tac >> first_assum ACCEPT_TAC) >>
    `trace_blocks [] 0 n C root entry = trace_blocks [] 0 fuel C root entry` by
      (irule (cj 3 trace_stable) >> simp[]) >>
    qpat_x_assum `MEM (k,w) _` mp_tac >>
    qpat_assum `trace_blocks [] 0 n C root entry = _`
      (fn th => pure_rewrite_tac[th]) >> simp[]) >>
  strip_tac >> qexists_tac `fuel` >> first_assum ACCEPT_TAC
QED

Theorem decode_prefix_recorded_before:
  C.ctx_entry = SOME nm /\ lookup_function nm C.ctx_functions = SOME root /\
  fn_entry_label root = SOME lbl /\
  entry = s with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|> /\
  EVERY (\f. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
              f.fn_blocks) C.ctx_functions /\
  trace_blocks [] 0 fuel7 C root entry =
    before ++ ((p,d,inst.inst_id),fn,inst,u)::after /\
  in_decode_abort_prefix fn u ==>
  !k w. recorded C s k w <=> MEM (k,w) (trace_gas before)
Proof
  strip_tac >>
  qabbrev_tac `visits = trace_blocks [] 0 fuel7 C root entry` >>
  `LENGTH before < LENGTH visits /\
    EL (LENGTH before) visits = ((p,d,inst.inst_id),fn,inst,u)` by
    simp[EL_APPEND2] >>
  mp_tac (Q.SPECL [`[]`,`0`,`fuel7`,`C`,`root`,`entry`,`LENGTH (before:list_visit list)`,
                   `p`,`d`,`inst.inst_id`,`fn`,`inst`,`u`]
    native_trace_blocks_continuation) >>
  qpat_assum `Abbrev (visits = _)`
    (fn th => simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th),
                   EL_APPEND2, DROP_LENGTH_APPEND]) >>
  disch_then (qx_choosel_then [`bt`,`rest`] strip_assume_tac) >>
  fs[in_decode_abort_prefix_def] >>
  `?pre i t.
    trace_block p d (fuel7-d) C fn bt u = pre ++ [((p,d,i.inst_id),fn,i,t)] /\
    trace_gas (trace_block p d (fuel7-d) C fn bt u) = [] /\ decode_fault_at i t` by
    (irule decode_prefix_trace_block >> metis_tac[optionTheory.SOME_11]) >>
  `visits = before ++ (trace_block p d (fuel7-d) C fn bt u ++ rest)` by
    (qpat_assum `visits = before ++ [_] ++ after` SUBST1_TAC >>
     pure_rewrite_tac[APPEND, GSYM APPEND_ASSOC] >> asm_rewrite_tac[]) >>
  `visits = (before ++ pre) ++ ([((p,d,i.inst_id),fn,i,t)] ++ rest)` by
    (qpat_assum `visits = before ++ (trace_block _ _ _ _ _ _ _ ++ _)` SUBST1_TAC >>
     simp[APPEND_ASSOC]) >>
  `MEM ((p,d,i.inst_id),fn,i,t) (trace_blocks [] 0 fuel7 C root entry)` by
    (qpat_assum `Abbrev (visits = _)`
       (fn th => simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])) >>
  drule decode_fault_step >> strip_tac >>
  `i.inst_opcode <> INVOKE` by simp[] >>
  drule_all (cj 3 native_trace_primitive_abort) >>
  qpat_assum `Abbrev (visits = _)`
    (fn th => pure_once_rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (qx_choose_then `full_pre` assume_tac)) >>
  `MEM root C.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  qpat_assum `EVERY _ C.ctx_functions`
    (mp_tac o REWRITE_RULE [Once EVERY_MEM]) >>
  disch_then (qspec_then `root` mp_tac) >> simp[] >> strip_tac >>
  `ALL_DISTINCT (MAP FST visits)` by
    (mp_tac (Q.SPECL [`[]`,`0`,`fuel7`,`C`,`root`,`entry`] (cj 3 trace_names_distinct)) >>
     simp[Abbr `visits`]) >>
  `rest = []` by
    (irule abort_visit_finishes_trace >>
     qexistsl [`before ++ pre`,`full_pre`,`((p,d,i.inst_id),fn,i,t)`] >>
     metis_tac[APPEND_ASSOC]) >>
  `trace_gas visits = trace_gas before` by
    (qpat_assum `visits = before ++ (trace_block _ _ _ _ _ _ _ ++ _)` SUBST1_TAC >>
     pure_rewrite_tac[trace_gas_append] >>
     asm_rewrite_tac[trace_gas_nil, APPEND_NIL]) >>
  `!n. trace_context n C s = trace_blocks [] 0 n C root entry` by
    simp[trace_context_def, trace_function_def] >>
  `!k w. recorded C s k w <=> MEM (k,w) (trace_gas visits)` by
    (qpat_assum `Abbrev (visits = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     match_mp_tac recorded_at_native_terminal >> simp_tac bool_ss [] >>
     rpt conj_tac >- first_assum ACCEPT_TAC >>
     simp[]) >>
  qpat_assum `trace_gas visits = trace_gas before` (SUBST1_TAC o SYM) >>
  first_assum ACCEPT_TAC
QED

Triviality packet_recordings_agree:
  ALL_DISTINCT (keys:gas_event list) /\ LENGTH keys = LENGTH (slots:bytes32 option list) /\
  PERM (MAP (\(key,slot). (key,THE slot))
    (FILTER (\(key,slot). IS_SOME slot) (ZIP (keys,slots)))) obs /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w) slots raw /\
  MEM (k,w7) (ZIP (TAKE n keys,TAKE n raw)) /\ n <= LENGTH keys /\
  MEM (k,w8) obs ==>
  w7 = w8
Proof
  strip_tac >>
  `MEM (k,SOME w8) (ZIP (keys,slots))` by
    (drule sortingTheory.PERM_MEM_EQ >>
     disch_then (qspec_then `(k,w8)` mp_tac) >>
     simp[MEM_MAP,MEM_FILTER,pairTheory.EXISTS_PROD] >>
     strip_tac >> rename1 `IS_SOME slot` >> Cases_on `slot` >> gvs[]) >>
  qpat_x_assum `MEM (k,SOME w8) _` mp_tac >>
  qpat_x_assum `MEM (k,w7) _` mp_tac >>
  `n <= LENGTH raw` by gvs[LIST_REL_EL_EQN] >>
  simp[MEM_ZIP, LENGTH_TAKE_EQ, EL_TAKE] >>
  disch_then (qx_choose_then `i` strip_assume_tac) >>
  disch_then (qx_choose_then `j` strip_assume_tac) >>
  qpat_x_assum `_ = EL i (TAKE n keys)` mp_tac >>
  qpat_x_assum `w7 = EL i (TAKE n raw)` mp_tac >>
  simp[EL_TAKE] >> rpt strip_tac >>
  `i < LENGTH keys /\ j < LENGTH keys` by decide_tac >>
  `i = j` by metis_tac[ALL_DISTINCT_EL_IMP] >>
  qpat_assum `LIST_REL _ slots raw` (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (qspec_then `j` mp_tac)) >>
  qpat_assum `SOME w8 = EL j slots` (SUBST1_TAC o SYM) >>
  qpat_assum `i = j` SUBST1_TAC >> simp[]
QED

(* The entry and cut equations are the native traces from the packet.
   The target decode premise includes the scheduled-window guard. *)
Theorem decode_read_stop_recordings_agree:
  C7.ctx_entry = SOME nm /\ C8.ctx_entry = SOME nm /\
  lookup_function nm C7.ctx_functions = SOME root_sf /\
  lookup_function nm C8.ctx_functions = SOME root_tf /\
  fn_entry_label root_sf = SOME lbl /\ fn_entry_label root_tf = SOME lbl /\
  entry = vs0 with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|> /\
  EVERY (\f. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
                 f.fn_blocks) C7.ctx_functions /\
  EVERY (\f. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
                 f.fn_blocks) C8.ctx_functions /\
  trace_blocks [] 0 fuel7 C7 root_sf (entry with vs_gas_readings := raw ++ [0w]) =
    before7 ++ ((p,d,inst.inst_id),fn7,inst,s7)::after7 /\
  trace_blocks [] 0 N C8 root_tf entry =
    before8 ++ ((p,d,inst.inst_id),fn8,inst,s8)::after8 /\
  in_decode_abort_prefix fn7 s7 /\ in_decode_abort_prefix fn8 s8 /\
  ALL_DISTINCT Kroot /\ LENGTH Kroot = LENGTH raw_slots /\
  Kroot = Kcut ++ kr /\
  PERM (MAP (\(key,slot). (key,THE slot))
    (FILTER (\(key,slot). IS_SOME slot) (ZIP (Kroot,raw_slots)))) (trace_gas before8) /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw /\
  trace_gas before7 = ZIP (Kcut,TAKE (LENGTH Kcut) raw) ==>
  !k w7 w8.
    recorded C7 (vs0 with vs_gas_readings := raw ++ [0w]) k w7 /\
    recorded C8 vs0 k w8 ==> w7 = w8
Proof
  strip_tac >>
  `(entry with vs_gas_readings := raw ++ [0w]) =
    ((vs0 with vs_gas_readings := raw ++ [0w]) with
      <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)` by simp[] >>
  mp_tac (Q.INST [`C` |-> `C7`, `s` |-> `vs0 with vs_gas_readings := raw ++ [0w]`,
    `entry` |-> `entry with vs_gas_readings := raw ++ [0w]`, `root` |-> `root_sf`,
    `fn` |-> `fn7`, `u` |-> `s7`, `before` |-> `before7`,
    `after` |-> `after7`] decode_prefix_recorded_before) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  drule_all (Q.INST [`C` |-> `C8`] decode_prefix_recorded_before) >> strip_tac >>
  rpt strip_tac >>
  `MEM (k,w7) (trace_gas before7) /\ MEM (k,w8) (trace_gas before8)` by
    (conj_tac
     >- (qpat_assum `!k w. recorded C7 _ k w <=> _`
           (irule o iffLR o Q.SPECL [`k`,`w7`]) >> first_assum ACCEPT_TAC) >>
     qpat_assum `!k w. recorded C8 _ k w <=> _`
       (irule o iffLR o Q.SPECL [`k`,`w8`]) >> first_assum ACCEPT_TAC) >>
  irule packet_recordings_agree >>
  qexistsl [`k`,`Kroot`,`LENGTH Kcut`,`trace_gas before8`,`raw`,`raw_slots`] >>
  qpat_x_assum `Kroot = Kcut ++ kr` SUBST_ALL_TAC >> fs[TAKE_LENGTH_APPEND] >>
  qpat_assum `trace_gas before7 = _` (SUBST1_TAC o SYM) >>
  first_assum ACCEPT_TAC
QED
