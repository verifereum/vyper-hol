Theory dftCreateHaltWindow
Ancestors
  dftCreateHaltWindowSteps createHaltDefs createHaltRun dftGasAheadDefs dftGasInvFlexibleTrace
  dftGasSimLocalBoundary dftBlockSim passSharedFrame stateEquiv stateFrame
  requestCutOracleReplay venomCallOracleDefs dftGasOracleDefs
  o1PassContract venomRunBounded instIdxIndep venomExecSemantics venomInst venomState venomEffects
  decodeAbortDefs unitMemInv o1ContractCfgNorm contextCodegenRel
  venomWf venomExecProofs venomInstProofs1 venomVarDomain oracleExecProps finite_map pred_set list rich_list arithmetic
Libs
  stepInstBaseLib

Triviality window_defined_operands:
  (!v. MEM v (inst_uses i) ==> v IN FDOM s.vs_vars) /\
  (!l. MEM (Label l) i.inst_operands ==> l IN FDOM s.vs_labels) ==>
  !op. MEM op i.inst_operands ==> ?v. eval_operand op s = SOME v
Proof
  strip_tac >> Cases >> simp[eval_operand_def, lookup_var_def] >>
  metis_tac[operand_var_in_inst_uses, FDOM_FLOOKUP]
QED

Triviality window_assert_no_error:
  inst_wf i /\ MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
  (!op. MEM op i.inst_operands ==> ?v. eval_operand op s = SOME v) ==>
  !msg. step_inst_base i s <> Error msg
Proof
  simp[] >> strip_tac >> gvs[inst_wf_def] >> with_opcode_clause simp >>
  gvs[LENGTH_EQ_NUM_compute, AllCaseEqs()]
QED

Triviality window_gas_next:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  bb.bb_instructions = front ++ i::rest /\ s.vs_inst_idx = LENGTH front /\
  i.inst_opcode <> INVOKE /\ Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  (MEM i.inst_opcode [CREATE; CREATE2] ==> 0 < n) /\
  gas_ahead_agree_upto orc p d fn s n /\
  u.vs_current_bb = s.vs_current_bb /\ u.vs_inst_idx = SUC s.vs_inst_idx /\
  u.vs_gas_readings = (if i.inst_opcode = GAS then DROP 1 s.vs_gas_readings
                       else s.vs_gas_readings) ==>
  gas_ahead_agree_upto orc p d fn u
    (n - LENGTH (FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2]) [i]))
Proof
  strip_tac >> simp[gas_ahead_agree_upto_def] >> rpt strip_tac >>
  `m - LENGTH front = SUC (m - SUC (LENGTH front))` by decide_tac >>
  `s.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\
   (EL m bb.bb_instructions).inst_opcode = GAS` by
    (asm_simp_tac bool_ss [LENGTH_APPEND, LENGTH] >> decide_tac) >>
  `DROP (SUC (LENGTH front)) (front ++ i::rest) = rest` by
    simp[DROP_APPEND2, ADD1] >>
  qpat_assum `DROP (SUC (LENGTH front)) (front ++ i::rest) = rest`
    (fn th => RULE_ASSUM_TAC (PURE_ONCE_REWRITE_RULE [th]) >> assume_tac th) >>
  `TAKE (m - s.vs_inst_idx) (DROP s.vs_inst_idx bb.bb_instructions) =
     i :: TAKE (m - SUC (LENGTH front)) rest` by
    (qpat_assum `bb.bb_instructions = _` (fn bl =>
       qpat_assum `s.vs_inst_idx = _` (fn ix =>
         qpat_assum `m - LENGTH front = _` (fn diff =>
           PURE_REWRITE_TAC [bl, ix, diff, DROP_LENGTH_APPEND, TAKE_def]))) >>
     simp[]) >>
  qpat_x_assum `gas_ahead_agree_upto orc p d fn s n`
    (qspecl_then [`bb`, `m`] mp_tac o REWRITE_RULE [gas_ahead_agree_upto_def]) >>
  impl_tac >-
    (qpat_assum `TAKE (m - s.vs_inst_idx) _ = _`
       (fn th => PURE_REWRITE_TAC [th, EVERY_DEF]) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     Cases_on `i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2` >> fs[] >> decide_tac) >>
  qpat_assum `TAKE (m - s.vs_inst_idx) _ = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `DROP (SUC (LENGTH front)) (front ++ i::rest) = rest`
    (fn th => PURE_REWRITE_TAC [th]) >>
  Cases_on `i.inst_opcode = GAS` >>
  fs[DROP_DROP_T, ADD1, DROP_APPEND2] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]
QED

Triviality window_reference_cut:
  h.inst_opcode <> INVOKE /\
  inv_ev_ftrace orc p d C (FILTER kept [h]) r q ==>
  !xs t. inv_ev_ftrace orc p d C (FILTER kept (h::xs)) r t <=>
         inv_ev_ftrace orc p d C (FILTER kept xs) q t
Proof
  strip_tac >> rpt gen_tac >> Cases_on `kept h` >> fs[Once inv_ev_ftrace_def] >>
  fs[Once inv_ev_ftrace_def] >>
  `!fuel'. ev_step orc p d fuel' C h r = OK u` by
    (gen_tac >>
     irule EQ_TRANS >> goal_assum (drule_at Any) >>
     simp[inv_ev_noninvoke_fuel]) >>
  simp[] >> metis_tac[]
QED

Triviality window_step_gas_list:
  step_inst_base h s = OK u ==>
  u.vs_gas_readings = (if h.inst_opcode = GAS then DROP 1 s.vs_gas_readings
                       else s.vs_gas_readings)
Proof
  strip_tac >> IF_CASES_TAC
  >- (with_opcode_clause fs >> Cases_on `s.vs_gas_readings` >>
      gvs[exec_gas_def, AllCaseEqs()]) >>
  metis_tac[step_inst_base_gas_readings]
QED

Triviality window_memory_read_output:
  inst_wf i /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  write_effects i.inst_opcode = empty_effects /\
  ~MEM i.inst_opcode [CREATE; CREATE2] /\ Eff_MEMORY IN read_effects i.inst_opcode ==>
  ?out. i.inst_outputs = [out]
Proof
  strip_tac >> Cases_on `i.inst_opcode` >>
  gvs[read_effects_def, all_effects_def, empty_effects_def] >>
  gvs[write_effects_def, all_effects_def, empty_effects_def, is_terminator_def] >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute]
QED

Triviality window_uses_dirty_noop:
  inst_wf i /\ ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode /\
  write_effects i.inst_opcode = empty_effects /\
  ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\ i.inst_outputs = [] ==>
  i.inst_opcode = NOP
Proof
  strip_tac >> Cases_on `i.inst_opcode` >>
  gvs[is_terminator_def, is_pseudo_def] >>
  gvs[write_effects_def, empty_effects_def, all_effects_def] >>
  gvs[inst_wf_def]
QED

Triviality window_kept_step:
  inst_wf i /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  (!v. v NOTIN dirty ==> lookup_var v s = lookup_var v r) /\
  (i.inst_opcode <> NOP ==> !v. MEM (Var v) i.inst_operands ==> v NOTIN dirty) /\
  s with <|vs_vars := r.vs_vars; vs_inst_idx := r.vs_inst_idx;
           vs_outcomes := r.vs_outcomes; vs_gas_readings := r.vs_gas_readings|> = r /\
  s.vs_outcomes = TAKE n r.vs_outcomes /\
  (MEM i.inst_opcode [CREATE; CREATE2] ==> 0 < n) /\
  (i.inst_opcode = GAS ==>
     orc (p,d,i.inst_id) = case s.vs_gas_readings of [] => 0w | h::tl => h) /\
  ev_step orc p d fuel C i r = OK ru ==>
  ?su. step_inst_base i s = OK su /\
       (!v. v NOTIN dirty ==> lookup_var v su = lookup_var v ru) /\
       su with <|vs_vars := ru.vs_vars; vs_inst_idx := ru.vs_inst_idx;
                 vs_outcomes := ru.vs_outcomes; vs_gas_readings := ru.vs_gas_readings|> = ru /\
       su.vs_outcomes =
         TAKE (n - LENGTH (FILTER (\j. MEM j.inst_opcode [CREATE; CREATE2]) [i]))
              ru.vs_outcomes
Proof
  strip_tac >> Cases_on `i.inst_opcode = NOP`
  >- (gvs[ev_step_ordinary, step_inst_non_invoke] >>
      gvs[step_inst_base_opcode_eqs])
  >- (
  Cases_on `i.inst_opcode = GAS`
  >- (mp_tac (Q.INST [`s` |-> `r`] ev_step_gas_shape) >> simp[] >>
      strip_tac >>
      `step_inst_base i s =
       OK (update_var out (case s.vs_gas_readings of [] => 0w | h::tl => h)
               (s with vs_gas_readings := DROP 1 s.vs_gas_readings))` by
        metis_tac[step_inst_non_invoke, step_inst_gas_single] >>
      gvs[update_var_def, lookup_var_def, FLOOKUP_UPDATE, venom_state_fupdcanon] >>
      qpat_x_assum `s with <|vs_vars := _; vs_inst_idx := _; vs_outcomes := _;
                              vs_gas_readings := _|> = r`
         (mp_tac o REWRITE_RULE [venom_state_component_equality]) >>
      simp[venom_state_component_equality])
  >- (
  `step_inst_base i r = OK ru` by gvs[ev_step_ordinary, step_inst_non_invoke] >>
  qabbrev_tac `sr = s with <|vs_inst_idx := r.vs_inst_idx;
                      vs_gas_readings := r.vs_gas_readings; vs_outcomes := r.vs_outcomes|>` >>
  `state_equiv dirty r sr` by
    (qpat_x_assum `s with <|vs_vars := _; vs_inst_idx := _; vs_outcomes := _;
                              vs_gas_readings := _|> = r`
       (mp_tac o Q.AP_TERM `state_frame:venom_state -> venom_state`) >>
     simp[state_equiv_frame, Abbr `sr`, lookup_var_def, state_frame_def,
          venom_state_fupdcanon] >> rpt strip_tac >> fs[lookup_var_def] >> metis_tac[]) >>
  `?q. step_inst_base i sr = OK q /\ state_equiv dirty ru q` by
    (mp_tac (Q.SPECL [`0`, `C`, `i`, `r`, `ru`, `sr`, `dirty`]
       step_inst_transfer_via_equiv) >>
     simp[step_inst_non_invoke]) >>
  `step_inst_base i (sr with <|vs_gas_readings := s.vs_gas_readings;
                              vs_inst_idx := s.vs_inst_idx|>) =
     OK (q with <|vs_gas_readings := s.vs_gas_readings;
                  vs_inst_idx := s.vs_inst_idx|>)` by
    (`step_inst 0 C i sr = OK q` by simp[step_inst_non_invoke] >>
     drule_all step_inst_ok_non_gas_oracle >>
     simp[step_inst_non_invoke] >> strip_tac >>
     simp[step_inst_inst_idx_indep, exec_result_map_def]) >>
  qabbrev_tac `t = s with vs_outcomes := r.vs_outcomes` >>
  qabbrev_tac `u = q with <|vs_gas_readings := s.vs_gas_readings;
                           vs_inst_idx := s.vs_inst_idx|>` >>
  `t = sr with <|vs_gas_readings := s.vs_gas_readings; vs_inst_idx := s.vs_inst_idx|>` by
      simp[Abbr `t`, Abbr `sr`, venom_state_component_equality] >>
  `step_inst_base i t = OK u` by metis_tac[] >>
  qabbrev_tac `m = n - LENGTH (FILTER (\j. MEM j.inst_opcode [CREATE; CREATE2]) [i])` >>
  `s = t with vs_outcomes := TAKE n t.vs_outcomes` by
    simp[Abbr `t`, venom_state_component_equality] >>
  `step_inst_base i s = OK (u with vs_outcomes := TAKE m u.vs_outcomes)` by
    (Cases_on `MEM i.inst_opcode [CREATE; CREATE2]`
     >- (Cases_on `n` >> fs[Abbr `m`, MEM] >>
         metis_tac[halt_create_clip_ok]) >>
     fs[Abbr `m`, MEM] >> metis_tac[halt_plain_clip_ok]) >>
  qexists_tac `u with vs_outcomes := TAKE m u.vs_outcomes` >>
  qpat_x_assum `state_equiv dirty ru q` (strip_assume_tac o
    REWRITE_RULE [state_equiv_frame, state_frame_eq_reconstruct]) >>
  qpat_assum `step_inst_base i s = OK _` (fn th => rewrite_tac [th]) >>
  qpat_x_assum `ru with vs_vars := q.vs_vars = q` mp_tac >>
  qpat_x_assum `!v. v NOTIN dirty ==> lookup_var v ru = lookup_var v q` mp_tac >>
  simp[NoAsms, Abbr `u`, lookup_var_def, venom_state_component_equality] >>
  metis_tac[]))
QED

Triviality window_decode_witness_wf:
  read_window_anchored (front ++ h::(ws ++ c::back)) (LENGTH front) m /\
  MEM c.inst_opcode [CREATE; CREATE2] /\ EVERY inst_wf ws ==>
  EVERY inst_wf (TAKE (m - LENGTH front) (DROP (SUC (LENGTH front))
    (front ++ h::(ws ++ c::back))))
Proof
  strip_tac >>
  `EL (SUC (LENGTH front) + LENGTH ws) (front ++ h::(ws ++ c::back)) = c` by
    (`SUC (LENGTH front) + LENGTH ws - LENGTH front = SUC (LENGTH ws)` by decide_tac >>
     `~(SUC (LENGTH front) + LENGTH ws < LENGTH front)` by decide_tac >>
     simp[EL_APPEND_EQN, EL_CONS]) >>
  `m < SUC (LENGTH front) + LENGTH ws` by
    (CCONTR_TAC >>
     qpat_x_assum `read_window_anchored _ _ _`
        (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
     first_x_assum (qspec_then `SUC (LENGTH front) + LENGTH ws` mp_tac) >>
     `LENGTH front < SUC (LENGTH front) + LENGTH ws /\
      SUC (LENGTH front) + LENGTH ws <= m` by decide_tac >>
     simp[pure_decode_opcode_def, operand_only_opcode_def] >> fs[]) >>
  `m - LENGTH front <= LENGTH ws` by decide_tac >>
  simp[DROP_APPEND2, TAKE_APPEND1, EVERY_TAKE, ADD1]
QED

Theorem create_size_ok_agree:
  (!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t) ==>
  (inst_create_size_ok i s <=> inst_create_size_ok i t)
Proof
  rw[inst_create_size_ok_def, EQ_IMP_THM] >> metis_tac[MEM]
QED

Triviality create_ok_size:
  step_inst_base i s = OK u ==> inst_create_size_ok i s
Proof
  simp[inst_create_size_ok_def] >> rpt strip_tac >>
  gvs[step_inst_base_opcode_eqs, AllCaseEqs(), exec_create_def]
QED

Theorem create_halt_run_window_size:
  !ws front s r tv n.
    (!i. kept i <=> ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
                 DISJOINT (set i.inst_outputs) dirty) /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    bb.bb_instructions = front ++ ws ++ c :: back /\
    s.vs_inst_idx = LENGTH front /\ j = LENGTH front + LENGTH ws /\
    tv SUBSET dirty /\
    (!v. v NOTIN dirty ==> lookup_var v s = lookup_var v r) /\
    s with <|vs_vars := r.vs_vars; vs_inst_idx := r.vs_inst_idx;
             vs_outcomes := r.vs_outcomes;
             vs_gas_readings := r.vs_gas_readings|> = r /\
    s.vs_outcomes = TAKE n r.vs_outcomes /\
    LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ws) <= n /\
    gas_ahead_agree_upto orc p d fn s n /\
    EVERY (\i. inst_wf i /\ ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode /\
               i.inst_opcode <> INVOKE /\
               Eff_MEMORY NOTIN write_effects i.inst_opcode) ws /\
    EVERY (\i. ~DISJOINT (set i.inst_outputs) dirty \/
               ~DISJOINT (set (inst_uses i)) dirty ==>
               set i.inst_outputs SUBSET dirty /\
               write_effects i.inst_opcode = empty_effects /\
               ~MEM i.inst_opcode [CREATE; CREATE2] /\
               ~is_alloca_op i.inst_opcode) ws /\
    (!a i b v. ws ++ [c] = a ++ i :: b /\ MEM v (inst_uses i) ==>
       v IN FDOM s.vs_vars \/ EXISTS (\x. MEM v x.inst_outputs) a) /\
    (!i l. MEM i (ws ++ [c]) /\ MEM (Label l) i.inst_operands ==>
           l IN FDOM s.vs_labels) /\
    (!a i b ra cut. ws = a ++ i :: b /\ kept i /\
       Eff_MEMORY IN read_effects i.inst_opcode /\
       inv_ev_ftrace orc p d C (FILTER kept a) r ra /\
       cut = (ra with vs_inst_idx := LENGTH front + LENGTH a) ==>
       in_revert_forward fn cut \/
       EVERY (\(off,len). len = 0 \/ off + len <= eom \/
                         w2n cut.vs_initial_fmp <= off) (inst_mem_ranges i cut) \/
       (MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
        ?m u out. read_window_anchored bb.bb_instructions cut.vs_inst_idx m /\
          step_inst_base i cut = OK u /\ i.inst_outputs = [out] /\
          (!w. pure_decode_run
            (TAKE (m - cut.vs_inst_idx) (DROP (SUC cut.vs_inst_idx) bb.bb_instructions))
            (update_var out w u with vs_inst_idx := SUC cut.vs_inst_idx)) /\
          (!p v. cut.vs_inst_idx < p /\ p <= m /\
             MEM (Var v) (EL p bb.bb_instructions).inst_operands /\
             ~(?q. cut.vs_inst_idx <= q /\ q < p /\
                   MEM v (EL q bb.bb_instructions).inst_outputs) ==>
             v NOTIN dirty))) /\
    MEM c.inst_opcode [CREATE; CREATE2] /\ DISJOINT (set (inst_uses c)) dirty /\
    (?rc. inv_ev_ftrace orc p d C (FILTER kept ws) r rc /\
          lowered_mem_fact eom C' fn c (rc with vs_inst_idx := j) /\
          (~oversized fn ==> inst_create_size_ok c rc) /\
          ?u. step_inst_base c
                (rc with vs_outcomes :=
                   TAKE (n - LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ws))
                        rc.vs_outcomes) = Abort ExHalt_abort u) ==>
    create_halt_run
      (\fn i u. lowered_mem_fact eom C' fn i u /\ (oversized fn \/ inst_create_size_ok i u)) fn bb j tv s
Proof
  Induct
  >- (simp[inv_ev_ftrace_def] >> rpt strip_tac >>
      `s.vs_labels = r.vs_labels /\ s.vs_call_ctx = r.vs_call_ctx /\
       s.vs_current_bb = r.vs_current_bb /\ s.vs_initial_fmp = r.vs_initial_fmp /\
       s.vs_call_entry_fmp = r.vs_call_entry_fmp` by
        (qpat_x_assum `_ = r` (mp_tac o REWRITE_RULE [venom_state_component_equality]) >>
         simp[]) >>
      `!op. MEM op c.inst_operands ==> eval_operand op s = eval_operand op r` by
        (metis_tac[create_halt_window_clean_operands]) >>
      `lowered_mem_fact eom C' fn c s` by
        (irule create_halt_window_memory_fact >>
         qexistsl_tac [`j`, `r`] >>
         gvs[decode_read_at_def]) >>
      `?u. step_inst_base c s = Abort ExHalt_abort u` by
        (`!op. MEM op c.inst_operands ==>
           eval_operand op s = eval_operand op (r with vs_outcomes := TAKE n r.vs_outcomes)` by
           (rpt strip_tac >>
            `eval_operand op (r with vs_outcomes := TAKE n r.vs_outcomes) =
             eval_operand op r` by
              (Cases_on `op` >> simp[eval_operand_def, lookup_var_def]) >>
            metis_tac[]) >>
         mp_tac (Q.INST [`i` |-> `c`, `r` |-> `r with vs_outcomes := TAKE n r.vs_outcomes`]
                    create_halt_window_create_abort) >>
         simp[] >> fs[]) >>
      `oversized fn \/ inst_create_size_ok c s` by
        metis_tac[create_size_ok_agree] >>
      simp[Once create_halt_run_def, get_instruction_def, EL_APPEND_EQN, block_step_def] >>
      fs[SUBSET_DEF, DISJOINT_DEF, EXTENSION] >>
      metis_tac[operand_var_in_inst_uses]) >>
  rpt strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME h` by
    simp[get_instruction_def, EL_APPEND_EQN] >>
  `!op. MEM op h.inst_operands ==> ?v. eval_operand op s = SOME v` by
    (match_mp_tac (Q.INST [`i` |-> `h`] window_defined_operands) >>
     simp[] >> conj_tac
     >- (gen_tac >> strip_tac >>
         qpat_x_assum `!a i b v. _`
           (qspecl_then [`[]:instruction list`, `h`, `ws ++ [c]`, `v`] mp_tac) >>
         simp[]) >>
     metis_tac[MEM_APPEND, MEM]) >>
  `!u q tv'.
     u.vs_inst_idx = SUC s.vs_inst_idx /\ tv' SUBSET dirty /\
     u.vs_current_bb = s.vs_current_bb /\ u.vs_labels = s.vs_labels /\
     FDOM s.vs_vars UNION set h.inst_outputs SUBSET FDOM u.vs_vars /\
     (!v. v NOTIN dirty ==> lookup_var v u = lookup_var v q) /\
     u with <|vs_vars := q.vs_vars; vs_inst_idx := q.vs_inst_idx;
              vs_outcomes := q.vs_outcomes; vs_gas_readings := q.vs_gas_readings|> = q /\
     u.vs_outcomes =
       TAKE (n - LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) [h]))
            q.vs_outcomes /\
     gas_ahead_agree_upto orc p d fn u
       (n - LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) [h])) /\
     inv_ev_ftrace orc p d C (FILTER kept [h]) r q ==>
     create_halt_run
      (\fn i u. lowered_mem_fact eom C' fn i u /\ (oversized fn \/ inst_create_size_ok i u)) fn bb j tv' u` by
    (qx_gen_tac `su` >> qx_gen_tac `q` >> qx_gen_tac `tv'` >> strip_tac >>
     `h.inst_opcode <> INVOKE` by fs[] >>
     qpat_assum `inv_ev_ftrace orc p d C (FILTER kept [h]) r q`
       (fn tr => qpat_assum `h.inst_opcode <> INVOKE`
          (fn ni => assume_tac (MATCH_MP window_reference_cut (CONJ ni tr)))) >>
     qpat_x_assum `!front s r tv n. _`
       (qspecl_then [`front ++ [h]`, `su`, `q`, `tv'`,
           `n - LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) [h])`] mp_tac) >>
     impl_tac >- (
       rewrite_tac[GSYM APPEND_ASSOC, APPEND, LENGTH_APPEND, LENGTH] >>
       simp[ADD1] >>
       rpt conj_tac
       >- (qpat_x_assum `LENGTH (FILTER _ (h::ws)) <= n` mp_tac >>
           simp[] >> IF_CASES_TAC >> simp[] >> decide_tac)
       >- fs[]
       >- fs[]
       >- (rpt gen_tac >> strip_tac >>
           qpat_x_assum `!a i b v. _` (qspecl_then [`h::a`, `i`, `b`, `v`] mp_tac) >>
           simp[] >> fs[SUBSET_DEF] >> metis_tac[])
       >- (fs[MEM_APPEND, MEM] >> metis_tac[])
       >- (rpt gen_tac >> strip_tac >>
           qpat_x_assum `!a i b ra cut. _`
             (qspecl_then [`h::a`, `i`, `b`, `ra`,
               `ra with vs_inst_idx := LENGTH front + LENGTH (h::a)`] mp_tac) >>
           `inv_ev_ftrace orc p d C (FILTER kept (h::a)) r ra` by
              (asm_simp_tac bool_ss []) >>
           simp[ADD1])
       >> qpat_assum `inv_ev_ftrace orc p d C (FILTER kept (h::ws)) r _`
          (exists_tac o rand o concl) >>
       `n - LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) [h]) -
            LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ws) =
        n - LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) (h::ws))` by
          (simp[] >> IF_CASES_TAC >> simp[] >> decide_tac) >>
       conj_tac >- (FULL_SIMP_TAC bool_ss []) >>
       conj_tac >- (qpat_x_assum `lowered_mem_fact _ _ _ _ _` mp_tac >> simp[ADD1, ADD_COMM]) >>
       conj_tac >- first_assum ACCEPT_TAC >>
       qpat_x_assum `step_inst_base c _ = Abort ExHalt_abort _`
          (fn th => qexists_tac `^(rand (rand (concl th)))` >> mp_tac th) >>
       simp[] >> IF_CASES_TAC >> simp[ADD1]) >>
     simp[]) >>
  `s.vs_inst_idx <> j` by (fs[] >> decide_tac) >>
  `inst_wf h /\ ~is_terminator h.inst_opcode /\ ~is_pseudo h.inst_opcode /\
   h.inst_opcode <> INVOKE /\ Eff_MEMORY NOTIN write_effects h.inst_opcode` by fs[] >>
  `MEM h.inst_opcode [CREATE; CREATE2] ==> 0 < n` by
    (strip_tac >> Cases_on `n` >> fs[]) >>
  Cases_on `MEM h.inst_opcode [ASSERT; ASSERT_UNREACHABLE]`
  >- (`~kept h /\ h.inst_outputs = [] /\ h.inst_opcode <> INVOKE /\
       h.inst_opcode <> GAS /\ ~MEM h.inst_opcode [CREATE; CREATE2] /\ inst_wf h` by
         (qpat_assum `!i. kept i <=> _` (qspec_then `h` assume_tac) >>
          qpat_x_assum `MEM h.inst_opcode [ASSERT; ASSERT_UNREACHABLE]`
            (strip_assume_tac o REWRITE_RULE [MEM]) >>
          gvs[inst_wf_def]) >>
      `!e. step_inst_base h s <> Error e` by metis_tac[window_assert_no_error] >>
      `create_halt_run
      (\fn i u. lowered_mem_fact eom C' fn i u /\ (oversized fn \/ inst_create_size_ok i u)) fn bb j tv (next_inst s)` by
        (qpat_x_assum `!u q tv'. _`
           (qspecl_then [`next_inst s`, `r`, `tv`] mp_tac) >>
         impl_tac >- (
           qpat_assum `s with <|vs_vars := _; vs_inst_idx := _; vs_outcomes := _;
                                  vs_gas_readings := _|> = r`
              (fn th => simp[next_inst_def, venom_state_fupdcanon, th,
                             inv_ev_ftrace_def, lookup_var_def, ADD1]) >>
           conj_tac >- (qpat_x_assum `!v. v NOTIN dirty ==> _` mp_tac >>
                        simp[lookup_var_def]) >>
           mp_tac (Q.INST [`i` |-> `h`, `rest` |-> `ws ++ c::back`,
                           `u` |-> `next_inst s`]
             (INST_TYPE [alpha |-> ``:(num # num) list``, beta |-> ``:num``] window_gas_next)) >>
           simp[next_inst_def, ADD1]) >>
         simp[]) >>
      simp[Once create_halt_run_def, block_step_def] >>
      Cases_on `step_inst_base h s` >> fs[]) >>
  Cases_on `~kept h`
  >- (
  `set h.inst_outputs SUBSET dirty /\ write_effects h.inst_opcode = empty_effects /\
   ~MEM h.inst_opcode [CREATE; CREATE2] /\ ~is_alloca_op h.inst_opcode` by
    (`~DISJOINT (set h.inst_outputs) dirty` by
       (qpat_assum `!i. kept i <=> _` (qspec_then `h` mp_tac) >> simp[]) >>
     fs[]) >>
  `?su. step_inst_base h s = OK su` by
    (irule create_halt_window_empty_write_ok >> simp[]) >>
  drule_all create_halt_window_empty_write_frame >> strip_tac >>
  drule window_step_gas_list >> strip_tac >>
  `FDOM s.vs_vars SUBSET FDOM su.vs_vars` by
    (irule step_inst_vars_grow >> qexistsl_tac [`C`, `0`, `h`] >>
     simp[step_inst_non_invoke]) >>
  `!z tv'. z with vs_vars := su.vs_vars = su /\ tv' SUBSET dirty /\
           FDOM su.vs_vars SUBSET FDOM z.vs_vars /\
           (!v. v NOTIN dirty ==> lookup_var v z = lookup_var v su) ==>
           create_halt_run
      (\fn i u. lowered_mem_fact eom C' fn i u /\ (oversized fn \/ inst_create_size_ok i u)) fn bb j tv' (next_inst z)` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `!u q tv'. _` (qspecl_then [`next_inst z`, `r`, `tv'`] mp_tac) >>
     impl_tac >- (
       `su.vs_inst_idx = s.vs_inst_idx /\ su.vs_current_bb = s.vs_current_bb /\
        su.vs_labels = s.vs_labels /\ su.vs_outcomes = s.vs_outcomes` by
         (qpat_x_assum `su with <|vs_vars := _; vs_gas_readings := _|> = s`
            (mp_tac o REWRITE_RULE [venom_state_component_equality]) >>
          simp[]) >>
       `z.vs_inst_idx = su.vs_inst_idx /\ z.vs_current_bb = su.vs_current_bb /\
        z.vs_labels = su.vs_labels /\ z.vs_outcomes = su.vs_outcomes /\
        z.vs_gas_readings = su.vs_gas_readings` by
         (qpat_x_assum `z with vs_vars := su.vs_vars = su`
            (mp_tac o REWRITE_RULE [venom_state_component_equality]) >> simp[]) >>
       simp[next_inst_def, ADD1, inv_ev_ftrace_def] >>
       rpt conj_tac
       >- (fs[SUBSET_DEF] >> metis_tac[])
       >- (simp[lookup_var_def] >>
           fs[lookup_var_def, SUBSET_DEF] >>
           metis_tac[])
       >- (rpt strip_tac >> fs[lookup_var_def, SUBSET_DEF] >> metis_tac[])
       >- (qpat_x_assum `su with <|vs_vars := _; vs_gas_readings := _|> = s`
             (mp_tac o REWRITE_RULE [venom_state_component_equality]) >>
           qpat_x_assum `z with vs_vars := su.vs_vars = su`
             (mp_tac o REWRITE_RULE [venom_state_component_equality]) >>
           qpat_x_assum `_ = r` (mp_tac o REWRITE_RULE [venom_state_component_equality]) >>
           simp[venom_state_component_equality] >> rpt strip_tac >> gvs[]) >>
       mp_tac (Q.INST [`i` |-> `h`, `rest` |-> `ws ++ c::back`,
                       `u` |-> `next_inst z`]
         (INST_TYPE [alpha |-> ``:(num # num) list``, beta |-> ``:num``] window_gas_next)) >>
       simp[next_inst_def, ADD1]) >> simp[]) >>
  `h.inst_opcode <> ASSERT /\ h.inst_opcode <> ASSERT_UNREACHABLE /\
   h.inst_opcode <> CREATE /\ h.inst_opcode <> CREATE2` by fs[MEM] >>
  simp[Once create_halt_run_def, block_step_def] >>
  `inst_create_size_ok h s` by simp[inst_create_size_ok_def] >>
  Cases_on `Eff_MEMORY IN read_effects h.inst_opcode /\
            ~lowered_mem_fact eom C' fn h s`
  >- (`?out. h.inst_outputs = [out]` by
        (irule window_memory_read_output >> fs[]) >>
      simp[] >>
      gen_tac >>
      `update_var out w (next_inst su) = next_inst (update_var out w su)` by
         simp[next_inst_def, update_var_def, venom_state_fupdcanon] >>
      asm_simp_tac bool_ss [] >>
      qpat_x_assum `!z tv'. _ ==> create_halt_run _ _ _ _ _ _`
        (qspecl_then [`update_var out w su`, `out INSERT tv`] mp_tac) >>
      simp[SUBSET_DEF, update_var_def, lookup_var_def, FLOOKUP_UPDATE,
           venom_state_component_equality] >> fs[SUBSET_DEF] >> metis_tac[]) >>
  simp[] >>
  qabbrev_tac `tv' = if ?x. MEM (Var x) h.inst_operands /\ x IN tv
                     then tv UNION set h.inst_outputs else tv` >>
  qpat_x_assum `!z ts. _ ==> create_halt_run _ _ _ _ _ _`
    (qspecl_then [`su`, `tv'`] mp_tac) >>
  simp[venom_state_component_equality, Abbr `tv'`, UNION_SUBSET] >>
  Cases_on `?x. MEM (Var x) h.inst_operands /\ x IN tv` >> simp[]) >>
  `kept h` by fs[] >>
  `DISJOINT (set h.inst_outputs) dirty` by metis_tac[] >>
  `~DISJOINT (set (inst_uses h)) dirty ==>
   h.inst_opcode = NOP /\ h.inst_outputs = []` by
    (strip_tac >>
     `set h.inst_outputs SUBSET dirty /\ write_effects h.inst_opcode = empty_effects` by
       fs[] >>
     `h.inst_outputs = []` by
       (Cases_on `h.inst_outputs` >> fs[DISJOINT_DEF, SUBSET_DEF, EXTENSION] >>
        metis_tac[]) >>
     simp[] >> irule window_uses_dirty_noop >> simp[]) >>
  `!v. MEM (Var v) h.inst_operands /\ v IN tv ==> h.inst_opcode = NOP` by
    (rpt strip_tac >> qpat_x_assum `~DISJOINT (set (inst_uses h)) dirty ==> _` mp_tac >>
     fs[DISJOINT_DEF, SUBSET_DEF, EXTENSION] >> metis_tac[operand_var_in_inst_uses]) >>
  `h.inst_opcode <> NOP ==> !v. MEM (Var v) h.inst_operands ==> v NOTIN dirty` by
    (Cases_on `DISJOINT (set (inst_uses h)) dirty` >>
     fs[DISJOINT_DEF, EXTENSION] >> metis_tac[operand_var_in_inst_uses]) >>
  `h.inst_opcode = GAS ==>
     orc (p,d,h.inst_id) = case s.vs_gas_readings of [] => 0w | v::tl => v` by
    (strip_tac >>
     qpat_assum `gas_ahead_agree_upto orc p d fn s n`
       (mp_tac o REWRITE_RULE [gas_ahead_agree_upto_def]) >>
     disch_then (qspecl_then [`bb`, `s.vs_inst_idx`] mp_tac) >>
     simp[EL_APPEND_EQN]) >>
  `?fuel ru. ev_step orc p d fuel C h r = OK ru` by
    (qpat_assum `inv_ev_ftrace orc p d C (FILTER kept (h::ws)) r _` mp_tac >>
     qpat_assum `kept h` (fn th => simp[NoAsms, th]) >>
     simp[Once inv_ev_ftrace_def] >> strip_tac >>
     goal_assum (drule_at Any) >> simp[]) >>
  `?su. step_inst_base h s = OK su /\
        (!v. v NOTIN dirty ==> lookup_var v su = lookup_var v ru) /\
        su with <|vs_vars := ru.vs_vars; vs_inst_idx := ru.vs_inst_idx;
                  vs_outcomes := ru.vs_outcomes; vs_gas_readings := ru.vs_gas_readings|> = ru /\
        su.vs_outcomes =
          TAKE (n - LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) [h]))
               ru.vs_outcomes` by
     (mp_tac (Q.INST [`i` |-> `h`] window_kept_step) >> simp[]) >>
  `Eff_MEMORY IN read_effects h.inst_opcode ==> lowered_mem_fact eom C' fn h s` by
    (strip_tac >>
     `DISJOINT (set (inst_uses h)) dirty` by
       (spose_not_then assume_tac >>
        `h.inst_opcode = NOP` by metis_tac[] >>
        fs[read_effects_def, empty_effects_def]) >>
     `s.vs_labels = r.vs_labels /\ s.vs_current_bb = r.vs_current_bb /\
      s.vs_initial_fmp = r.vs_initial_fmp /\ s.vs_call_entry_fmp = r.vs_call_entry_fmp` by
       (qpat_assum `s with <|vs_vars := _; vs_inst_idx := _; vs_outcomes := _;
                              vs_gas_readings := _|> = r`
          (mp_tac o REWRITE_RULE [venom_state_component_equality]) >> simp[]) >>
     `!op. MEM op h.inst_operands ==> eval_operand op s = eval_operand op r` by
       metis_tac[create_halt_window_clean_operands] >>
     qabbrev_tac `cut = r with vs_inst_idx := LENGTH front` >>
     `cut.vs_inst_idx = s.vs_inst_idx /\ cut.vs_labels = s.vs_labels /\
      cut.vs_current_bb = s.vs_current_bb /\ cut.vs_initial_fmp = s.vs_initial_fmp /\
      cut.vs_call_entry_fmp = s.vs_call_entry_fmp /\
      (!v. v NOTIN dirty ==> lookup_var v s = lookup_var v cut)` by
       simp[Abbr `cut`, lookup_var_def] >>
     qpat_x_assum `!a i b ra cut. _`
       (qspecl_then [`[]:instruction list`, `h`, `ws`, `r`, `cut`] mp_tac) >>
     `cut = (r with vs_inst_idx := LENGTH front)` by simp[Abbr `cut`] >>
     PURE_REWRITE_TAC [APPEND, LENGTH, FILTER, ADD_0, inv_ev_ftrace_def] >>
     impl_tac >- (rpt conj_tac >> (REFL_TAC ORELSE first_assum ACCEPT_TAC)) >>
     qpat_x_assum `cut = _` kall_tac >>
     disch_then strip_assume_tac
     >- (PURE_REWRITE_TAC [lowered_mem_fact_def, lowered_mem_ok_def] >>
         disj1_tac >>
         qpat_assum `in_revert_forward fn cut`
           (mp_tac o PURE_REWRITE_RULE [in_revert_forward_def]) >>
         PURE_REWRITE_TAC [in_revert_forward_def] >>
         MAP_EVERY (fn pat => qpat_assum pat (fn th => PURE_REWRITE_TAC [th]))
           [`cut.vs_inst_idx = s.vs_inst_idx`, `cut.vs_current_bb = s.vs_current_bb`] >>
         DISCH_THEN ACCEPT_TAC)
     >- (`inst_mem_ranges h s = inst_mem_ranges h cut` by
           (irule supply_inst_mem_ranges_cong >> simp[Abbr `cut`, eval_op_inst_idx]) >>
         PURE_REWRITE_TAC [lowered_mem_fact_def, lowered_mem_ok_def] >>
         disj2_tac >> disj2_tac >>
         qpat_assum `cut.vs_initial_fmp = s.vs_initial_fmp`
           (fn th => PURE_REWRITE_TAC [GSYM th]) >>
         qpat_assum `inst_mem_ranges h s = _` (fn th => PURE_REWRITE_TAC [th]) >>
         first_assum ACCEPT_TAC) >>
     `EVERY inst_wf (TAKE (m - cut.vs_inst_idx) (DROP (SUC cut.vs_inst_idx) bb.bb_instructions))` by
       (`EVERY inst_wf ws` by
          (qpat_assum `EVERY (\i. inst_wf i /\ _) (h::ws)` mp_tac >>
           simp_tac (srw_ss()) [EVERY_MEM] >> metis_tac[]) >>
        `cut.vs_inst_idx = LENGTH front` by metis_tac[] >>
        `bb.bb_instructions = front ++ h::(ws ++ c::back)` by
          (qpat_assum `bb.bb_instructions = _`
             (ACCEPT_TAC o PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND])) >>
        qpat_assum `bb.bb_instructions = front ++ h::(ws ++ c::back)`
          (fn bl => qpat_assum `cut.vs_inst_idx = LENGTH front`
            (fn ix =>
              PURE_REWRITE_TAC [bl, ix] >>
              match_mp_tac window_decode_witness_wf >>
              qpat_assum `read_window_anchored _ cut.vs_inst_idx m`
                (assume_tac o PURE_REWRITE_RULE [bl, ix]))) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     rename1 `step_inst_base h cut = OK read_ref` >>
     `decode_read_at fn h s` by
       (match_mp_tac (Q.INST [`i` |-> `h`, `r` |-> `cut`, `ru` |-> `read_ref`]
          create_halt_window_decode_witness) >>
        rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE (sym_tac >> first_assum ACCEPT_TAC))) >>
     simp[lowered_mem_fact_def, lowered_mem_ok_def]) >>
  `(MEM h.inst_opcode [CREATE; CREATE2] \/ write_effects h.inst_opcode <> empty_effects) ==>
   ~(?v. MEM (Var v) h.inst_operands /\ v IN tv)` by
    (strip_tac >> spose_not_then strip_assume_tac >>
     `h.inst_opcode = NOP` by metis_tac[] >>
     fs[write_effects_def]) >>
  `create_halt_run
      (\fn i u. lowered_mem_fact eom C' fn i u /\ (oversized fn \/ inst_create_size_ok i u)) fn bb j tv (next_inst su)` by
    (qpat_x_assum `!u q tv'. _`
       (qspecl_then [`next_inst su`, `ru with vs_inst_idx := SUC r.vs_inst_idx`, `tv`] mp_tac) >>
     `su.vs_current_bb = s.vs_current_bb /\ su.vs_labels = s.vs_labels` by
       (drule_all step_inst_base_preserves_all >> simp[]) >>
     `su.vs_inst_idx = s.vs_inst_idx` by metis_tac[step_inst_base_preserves_inst_idx] >>
     `FDOM su.vs_vars = FDOM s.vs_vars UNION set h.inst_outputs` by
       (irule step_inst_base_fdom >>
        simp[] >> CCONTR_TAC >> fs[is_pseudo_def]) >>
     `gas_ahead_agree_upto orc p d fn (next_inst su)
        (n - LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) [h]))` by
       (drule window_step_gas_list >> strip_tac >>
        mp_tac (Q.INST [`i` |-> `h`, `rest` |-> `ws ++ c::back`,
                        `u` |-> `next_inst su`]
          (INST_TYPE [alpha |-> ``:(num # num) list``, beta |-> ``:num``] window_gas_next)) >>
        simp[next_inst_def, ADD1]) >>
     `(next_inst su) with <|vs_vars := ru.vs_vars; vs_inst_idx := SUC r.vs_inst_idx;
                             vs_outcomes := ru.vs_outcomes; vs_gas_readings := ru.vs_gas_readings|> =
       ru with vs_inst_idx := SUC r.vs_inst_idx` by
       (qpat_assum `su with <|vs_vars := _; vs_inst_idx := _; vs_outcomes := _;
                              vs_gas_readings := _|> = ru`
          (mp_tac o REWRITE_RULE [venom_state_component_equality]) >>
        simp[next_inst_def, venom_state_component_equality]) >>
     impl_tac
     >- (`inv_ev_ftrace orc p d C (FILTER kept [h]) r
            (ru with vs_inst_idx := SUC r.vs_inst_idx)` by
           (simp[] >> simp[Once inv_ev_ftrace_def] >>
            goal_assum (drule_at Any) >> simp[inv_ev_ftrace_def]) >>
         simp[] >>
         fs[next_inst_def, lookup_var_def, ADD1]) >>
     simp[]) >>
  `(if ?v. MEM (Var v) h.inst_operands /\ v IN tv
     then tv UNION set h.inst_outputs else tv) = tv` by
    (IF_CASES_TAC >> simp[] >>
     `h.inst_opcode = NOP` by metis_tac[] >>
     `h.inst_outputs = []` by fs[inst_wf_def] >> simp[]) >>
  `MEM h.inst_opcode [CREATE; CREATE2] ==> lowered_mem_fact eom C' fn h s` by
    (simp[MEM] >> strip_tac >> fs[read_effects_def, all_effects_def]) >>
  `~(Eff_MEMORY IN read_effects h.inst_opcode /\ ~lowered_mem_fact eom C' fn h s)` by
    metis_tac[] >>
  `inst_create_size_ok h s` by metis_tac[create_ok_size] >>
  simp[Once create_halt_run_def, block_step_def] >>
  Cases_on `MEM h.inst_opcode [CREATE; CREATE2]` >> fs[MEM] >>
  qpat_x_assum `create_halt_run _ _ _ j tv (next_inst su)` mp_tac >>
  simp[]
QED

Theorem create_halt_run_window:
  !ws front s r tv n.
    (!i. kept i <=> ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
                 DISJOINT (set i.inst_outputs) dirty) /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    bb.bb_instructions = front ++ ws ++ c :: back /\
    s.vs_inst_idx = LENGTH front /\ j = LENGTH front + LENGTH ws /\
    tv SUBSET dirty /\
    (!v. v NOTIN dirty ==> lookup_var v s = lookup_var v r) /\
    s with <|vs_vars := r.vs_vars; vs_inst_idx := r.vs_inst_idx;
             vs_outcomes := r.vs_outcomes;
             vs_gas_readings := r.vs_gas_readings|> = r /\
    s.vs_outcomes = TAKE n r.vs_outcomes /\
    LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ws) <= n /\
    gas_ahead_agree_upto orc p d fn s n /\
    EVERY (\i. inst_wf i /\ ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode /\
               i.inst_opcode <> INVOKE /\
               Eff_MEMORY NOTIN write_effects i.inst_opcode) ws /\
    EVERY (\i. ~DISJOINT (set i.inst_outputs) dirty \/
               ~DISJOINT (set (inst_uses i)) dirty ==>
               set i.inst_outputs SUBSET dirty /\
               write_effects i.inst_opcode = empty_effects /\
               ~MEM i.inst_opcode [CREATE; CREATE2] /\
               ~is_alloca_op i.inst_opcode) ws /\
    (!a i b v. ws ++ [c] = a ++ i :: b /\ MEM v (inst_uses i) ==>
       v IN FDOM s.vs_vars \/ EXISTS (\x. MEM v x.inst_outputs) a) /\
    (!i l. MEM i (ws ++ [c]) /\ MEM (Label l) i.inst_operands ==>
           l IN FDOM s.vs_labels) /\
    (!a i b ra cut. ws = a ++ i :: b /\ kept i /\
       Eff_MEMORY IN read_effects i.inst_opcode /\
       inv_ev_ftrace orc p d C (FILTER kept a) r ra /\
       cut = (ra with vs_inst_idx := LENGTH front + LENGTH a) ==>
       in_revert_forward fn cut \/
       EVERY (\(off,len). len = 0 \/ off + len <= eom \/
                         w2n cut.vs_initial_fmp <= off) (inst_mem_ranges i cut) \/
       (MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
        ?m u out. read_window_anchored bb.bb_instructions cut.vs_inst_idx m /\
          step_inst_base i cut = OK u /\ i.inst_outputs = [out] /\
          (!w. pure_decode_run
            (TAKE (m - cut.vs_inst_idx) (DROP (SUC cut.vs_inst_idx) bb.bb_instructions))
            (update_var out w u with vs_inst_idx := SUC cut.vs_inst_idx)) /\
          (!p v. cut.vs_inst_idx < p /\ p <= m /\
             MEM (Var v) (EL p bb.bb_instructions).inst_operands /\
             ~(?q. cut.vs_inst_idx <= q /\ q < p /\
                   MEM v (EL q bb.bb_instructions).inst_outputs) ==>
             v NOTIN dirty))) /\
    MEM c.inst_opcode [CREATE; CREATE2] /\ DISJOINT (set (inst_uses c)) dirty /\
    (?rc. inv_ev_ftrace orc p d C (FILTER kept ws) r rc /\
          lowered_mem_fact eom C' fn c (rc with vs_inst_idx := j) /\
          ?u. step_inst_base c
                (rc with vs_outcomes :=
                   TAKE (n - LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ws))
                        rc.vs_outcomes) = Abort ExHalt_abort u) ==>
    create_halt_run (lowered_mem_fact eom C') fn bb j tv s
Proof
  mp_tac (Q.INST [`oversized` |-> `\f:ir_function. T`] create_halt_run_window_size) >>
  simp[] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED
