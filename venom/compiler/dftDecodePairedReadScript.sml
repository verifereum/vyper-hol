Theory dftDecodePairedRead
Ancestors
  o2PassContract o2UnitShapeDefs dftPacketShapeFacts
  dftReadWindowFault decodeAbortDefs
  dftGasInvExtraction dftGasInvTraceOrder dftGasInvReachSlice dftGasInvTerminalReach
  dftGasInvCrossingProbe dftGasInvFlexibleTrace dftGasInvPrefixRun dftRunRel
  dftGasInvFuel dftGasInvResidualTrace dftGasPrefixProvider dftGasOracleDefs dftGasInvInversion
  dftGasInvSSAProbe dftLifting dftShape decodeStopReach[qualified]
  dftScheduleOrder dftStructural sorting
  dftReadWindowPreserve dftCorrectness o1PassContract venomWf venomExecProps
  gasOracleReplay stateEquiv venomPipelineRunnerProps
  venomExecSemantics venomState venomInst venomEffects dftDefs dftSsaPreserve
  list rich_list arithmetic

Theorem read_window_first_fault:
  read_window_anchored bi k m /\
  pure_decode_run (TAKE (m - k) (DROP (SUC k) bi)) s ==>
  ?p states. k < p /\ p <= m /\ read_window_anchored bi k p /\
    states 0 = s /\
    (!j. j < p - SUC k ==>
      ?u. step_inst_base (EL (SUC k + j) bi) (states j) = OK u /\
          states (SUC j) = (u with vs_inst_idx := SUC (states j).vs_inst_idx)) /\
    decode_fault_at (EL p bi) (states (p - SUC k)) /\
    step_inst_base (EL p bi) (states (p - SUC k)) =
      Abort Revert_abort (revert_state (set_returndata [] (states (p - SUC k))))
Proof
  strip_tac >> drule pure_decode_run_first_fault_prefix >> strip_tac >>
  `i < m - k /\ i < LENGTH (DROP (SUC k) bi)` by
    fs[LENGTH_TAKE_EQ, MIN_DEF, AllCaseEqs()] >>
  qabbrev_tac `p = SUC k + i` >>
  `k < p /\ p <= m /\ p - SUC k = i` by fs[Abbr `p`] >>
  `decode_fault_at (EL p bi) (states i)` by
    fs[EL_TAKE, EL_DROP, Abbr `p`] >>
  `(EL p bi).inst_opcode = ASSERT` by fs[decode_fault_at_def] >>
  qexistsl_tac [`p`, `states`] >> simp[] >>
  conj_tac >- metis_tac[read_window_anchored_assert_prefix] >>
  conj_tac
  >- (gen_tac >> strip_tac >>
      `j < m - k /\ j < LENGTH (DROP (SUC k) bi) /\
       SUC k + j < LENGTH bi` by (fs[LENGTH_DROP] >> decide_tac) >>
      first_x_assum (qspec_then `j` mp_tac) >>
      simp[EL_TAKE, EL_DROP, ADD_COMM]) >>
  fs[decode_fault_at_def, step_inst_base_opcode_eqs]
QED

Triviality read_assert_pair_at_target_cut:
  dft_fn_rel sf (dft_fn sf) /\
  lookup_block name sf.fn_blocks = SOME bb /\
  lookup_block name (dft_fn sf).fn_blocks = SOME bt /\
  read_window_anchored bb.bb_instructions k m /\
  kT < LENGTH bt.bb_instructions /\
  EL kT bt.bb_instructions = EL k bb.bb_instructions ==>
  ?j. j < LENGTH bt.bb_instructions /\
      EL j bt.bb_instructions = EL m bb.bb_instructions /\
      (j < kT \/ read_window_anchored bt.bb_instructions kT j)
Proof
  strip_tac >>
  `wf_function sf /\ wf_ssa sf /\ fn_inst_wf sf` by metis_tac[dft_fn_rel_def] >>
  drule_all dft_fn_read_assert_pair >>
  disch_then (qx_choosel_then [`i`, `j`] (map_every assume_tac o CONJUNCTS)) >>
  `MEM bt (dft_fn sf).fn_blocks` by metis_tac[lookup_block_MEM] >>
  `dft_inv (dft_fn sf).fn_blocks` by (irule dft_fn_dft_inv >> simp[]) >>
  `ALL_DISTINCT (MAP (\ins. ins.inst_id) bt.bb_instructions)` by
    (fs[dft_inv_def, EVERY_MEM] >> metis_tac[]) >>
  `i = kT` by
    metis_tac[id_position_distinct] >>
  qexists_tac `j` >> gvs[]
QED

Triviality decode_read_at_cut:
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  EL s.vs_inst_idx bb.bb_instructions = obs /\
  MEM obs.inst_opcode [MLOAD; ILOAD; SHA3] ==>
  (decode_read_at func obs s <=>
   ?m u out. read_window_anchored bb.bb_instructions s.vs_inst_idx m /\
      step_inst_base obs s = OK u /\ obs.inst_outputs = [out] /\
      !v. pure_decode_run
            (TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
            (update_var out v u with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME obs` by simp[get_instruction_def] >>
  drule_all decode_read_at_window >> simp[]
QED

Triviality fixed_trace_fuel_extend:
  !xs s t. inv_ev_trace orc p d fuel C xs s t ==>
    !extra. inv_ev_trace orc p d (fuel + extra) C xs s t
Proof
  Induct >> simp[inv_ev_trace_def] >> rpt strip_tac >>
  `ev_step orc p d (fuel + extra) C h s = OK u` by
    (irule ev_step_fuel_extend >> simp[]) >>
  qexists_tac `u` >> once_rewrite_tac[ADD_COMM] >> simp[]
QED

Triviality flexible_trace_fixed:
  !xs s t. inv_ev_ftrace orc p d C xs s t ==>
    ?fuel. inv_ev_trace orc p d fuel C xs s t
Proof
  Induct >> simp[inv_ev_ftrace_def, inv_ev_trace_def] >> rpt strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >>
  rename1 `ev_step orc p d head_fuel C h s = OK u` >>
  rename1 `inv_ev_trace orc p d tail_fuel C xs _ t` >>
  qexists_tac `head_fuel + tail_fuel` >>
  `ev_step orc p d (head_fuel + tail_fuel) C h s = OK u` by
    (irule ev_step_fuel_extend >> simp[]) >>
  `inv_ev_trace orc p d (tail_fuel + head_fuel) C xs
     (u with vs_inst_idx := SUC s.vs_inst_idx) t` by
    (irule fixed_trace_fuel_extend >> simp[]) >>
  metis_tac[ADD_COMM]
QED

Theorem dft_reordered_successful_prefix_at_cut:
  ALL_DISTINCT (preS ++ a::postS) /\
  PERM (preS ++ a::postS) (preT ++ a::postT) /\
  (!x y. id_before (preS ++ a::postS) x y /\ id_before (preT ++ a::postT) y x ==>
     dft_gas_swap_pair x y /\ inst_wf x /\ inst_wf y) /\
  inv_ev_ftrace orc p d C preS s sS /\
  inv_ev_ftrace orc p d C (preT ++ [a]) s sT ==>
  ?fuel u. ev_step orc p d fuel C a sS = OK u
Proof
  strip_tac >>
  qpat_assum `inv_ev_ftrace orc p d C preS s sS`
    (qx_choose_then `fuelS` assume_tac o MATCH_MP (SPEC_ALL flexible_trace_fixed)) >>
  qpat_assum `inv_ev_ftrace orc p d C (preT ++ [a]) s sT`
    (qx_choose_then `fuelT` assume_tac o MATCH_MP (SPEC_ALL flexible_trace_fixed)) >>
  qexists_tac `fuelS + fuelT` >>
  mp_tac (Q.INST [`before` |-> `preT`, `z` |-> `a`, `after` |-> `postT`,
    `done` |-> `preS`, `later` |-> `postS`, `orc` |-> `orc`, `p` |-> `p`,
    `d` |-> `d`, `b` |-> `fuelS + fuelT`, `C'` |-> `C`, `s0` |-> `s`,
    `u` |-> `sT`, `v` |-> `sS`] reordered_successful_cut_frontier_step) >>
  impl_tac
  >- (rpt conj_tac >>
      metis_tac[ALL_DISTINCT_PERM, PERM_SYM, dft_gas_swap_pair_sym,
                fixed_trace_fuel_extend, ADD_COMM]) >>
  simp[]
QED

Triviality decode_read_substituted_step:
  MEM obs.inst_opcode [MLOAD; ILOAD; SHA3] /\
  obs.inst_outputs = [out] /\ step_inst_base obs s = OK u ==>
  ev_step orc p d fuel C
    (obs with <| inst_opcode := ASSIGN; inst_operands := [Lit v] |>) s =
    OK (update_var out v u)
Proof
  simp[MEM] >> strip_tac >>
  gvs[ev_step_def, step_inst_base_opcode_eqs, exec_read1_def, AllCaseEqs(),
      eval_operand_def, update_var_def, finite_mapTheory.FUPDATE_EQ]
QED

Triviality decode_opcode_ftrace_step:
  (pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
    i.inst_opcode = NOP /\ i.inst_operands = [] /\ i.inst_outputs = []) /\
  step_inst_base i s = OK u ==>
  ~is_terminator i.inst_opcode /\ ev_step orc p d fuel C i s = OK u
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`op` |-> `i.inst_opcode`] decodeStopReachTheory.decode_opcode_silent) >>
  impl_tac >- metis_tac[] >>
  simp[ev_step_def]
QED

Triviality decode_successful_steps_ftrace:
  !xs n states. n <= LENGTH xs /\
    (!j. j < n ==>
      (pure_decode_opcode (EL j xs).inst_opcode \/ (EL j xs).inst_opcode = ASSERT \/
    (EL j xs).inst_opcode = NOP /\ (EL j xs).inst_operands = [] /\ (EL j xs).inst_outputs = []) /\
      ?u. step_inst_base (EL j xs) (states j) = OK u /\
          states (SUC j) = (u with vs_inst_idx := SUC (states j).vs_inst_idx)) ==>
    inv_ev_ftrace orc p d C (TAKE n xs) (states 0) (states n)
Proof
  Induct >> simp[inv_ev_ftrace_def] >>
  Cases_on `n` >> simp[TAKE, inv_ev_ftrace_def] >>
  rpt strip_tac >>
  rename1 `n <= LENGTH xs` >>
  qpat_assum `!j. j < SUC n ==> _`
    (qspec_then `0` (fn th =>
      let val pair = SIMP_RULE (srw_ss()) [] th
      in assume_tac (CONJUNCT1 pair) >> strip_assume_tac (CONJUNCT2 pair) end)) >>
  drule_all decode_opcode_ftrace_step >> strip_tac >>
  qexistsl_tac [`0`, `u`] >> PURE_ASM_REWRITE_TAC [] >> simp[] >>
  qpat_assum `states 1 = _` (SUBST1_TAC o SYM) >>
  qpat_assum `!n states. _` (qspecl_then [`n`, `states o SUC`] mp_tac) >>
  PURE_REWRITE_TAC [combinTheory.o_THM, GSYM ONE] >>
  disch_then irule >> simp[] >>
  gen_tac >> strip_tac >>
  qpat_assum `!j. j < SUC n ==> _`
    (qspec_then `SUC j` (irule o REWRITE_RULE [EL, HD, TL, LESS_MONO_EQ])) >>
  first_assum ACCEPT_TAC
QED

Triviality read_substitution_preserves_swap:
  dft_gas_swap_pair x y /\ x.inst_outputs = [out] ==>
  dft_gas_swap_pair (x with <| inst_opcode := ASSIGN; inst_operands := [Lit v] |>) y /\
  inst_wf (x with <| inst_opcode := ASSIGN; inst_operands := [Lit v] |>)
Proof
  simp[dft_gas_swap_pair_def, inst_defs_def, inst_uses_def, operand_vars_def,
       operand_var_def, effects_independent_def, read_effects_def, write_effects_def,
       empty_effects_def, dft_abort_compatible_def, dft_abort_kind_def,
       is_terminator_def, is_alloca_op_def, is_pseudo_def, inst_wf_def] >>
  strip_tac >> gvs[]
QED

Triviality map_read_substitution:
  ~MEM obs front /\ ~MEM obs back ==>
  MAP (\i. if i = obs then readv else i) (front ++ obs::back) =
  front ++ readv::back
Proof
  simp[MAP_APPEND] >> strip_tac >>
  `MAP (\i. if i = obs then readv else i) front = front /\
   MAP (\i. if i = obs then readv else i) back = back` by
    (rpt conj_tac >>
     CONV_TAC (RHS_CONV (ONCE_REWRITE_CONV [GSYM MAP_ID])) >>
     simp[NoAsms, MAP_EQ_f] >> metis_tac[]) >> simp[]
QED

Triviality read_substitution_preserves_inversions:
  ALL_DISTINCT (MAP (\i. i.inst_id) source) /\ PERM source target /\ obs.inst_outputs = [out] /\
  readv = obs with <| inst_opcode := ASSIGN; inst_operands := [Lit v] |> /\
  f = (\i. if i = obs then readv else i) /\
  (!x y. id_before source x y /\ id_before target y x ==>
     dft_gas_swap_pair x y /\ inst_wf x /\ inst_wf y) ==>
  ALL_DISTINCT (MAP f source) /\ PERM (MAP f source) (MAP f target) /\
  (!x y. id_before (MAP f source) x y /\ id_before (MAP f target) y x ==>
     dft_gas_swap_pair x y /\ inst_wf x /\ inst_wf y)
Proof
  strip_tac >>
  `!i. (f i).inst_id = i.inst_id` by (gen_tac >> Cases_on `i = obs` >> simp[]) >>
  `MAP (\i. i.inst_id) (MAP f source) = MAP (\i. i.inst_id) source` by
    (PURE_REWRITE_TAC [MAP_MAP_o] >> simp[combinTheory.o_DEF, NoAsms] >>
     irule MAP_CONG >> simp[]) >>
  conj_tac >- metis_tac[ALL_DISTINCT_MAP] >>
  conj_tac >- metis_tac[PERM_MAP] >>
  rpt gen_tac >> strip_tac >>
  `?a b. MEM a source /\ MEM b source /\ x = f a /\ y = f b /\
         id_before source a b /\ id_before target b a` by
    (qpat_x_assum `id_before (MAP f source) x y` mp_tac >>
     qpat_x_assum `id_before (MAP f target) y x` mp_tac >>
     simp[NoAsms, id_before_def, LENGTH_MAP] >> rpt strip_tac >>
     rename1 `EL s_left (MAP f source) = x` >>
     rename1 `EL s_right (MAP f source) = y` >>
     rename1 `EL t_left (MAP f target) = y` >>
     rename1 `EL t_right (MAP f target) = x` >>
     `s_left < LENGTH source /\ t_left < LENGTH target` by decide_tac >>
     map_every (fn q => qpat_assum q
       (assume_tac o Q.ISPEC `f:instruction -> instruction` o MATCH_MP (SPEC_ALL EL_MAP)))
       [`s_left < LENGTH source`, `s_right < LENGTH source`,
        `t_left < LENGTH target`, `t_right < LENGTH target`] >>
     `f (EL s_left source) = x /\ f (EL s_right source) = y /\
      f (EL t_left target) = y /\ f (EL t_right target) = x` by metis_tac[] >>
     `MEM (EL s_left source) source /\ MEM (EL s_right source) source /\
      MEM (EL t_left target) source /\ MEM (EL t_right target) source` by
       (imp_res_tac PERM_MEM_EQ >> rpt conj_tac >> metis_tac[EL_MEM]) >>
     `EL s_left source = EL t_right target /\ EL s_right source = EL t_left target` by
       metis_tac[all_distinct_map_mem_inj] >>
     qexistsl_tac [`EL s_left source`, `EL s_right source`] >> simp[EL_MAP] >>
     metis_tac[]) >>
  `a <> b` by (irule id_before_distinct_endpoints >>
    qexists_tac `source` >> simp[] >> metis_tac[ALL_DISTINCT_MAP]) >>
  `dft_gas_swap_pair a b /\ inst_wf a /\ inst_wf b` by metis_tac[] >>
  Cases_on `a = obs` >> Cases_on `b = obs` >> gvs[] >>
  metis_tac[read_substitution_preserves_swap, dft_gas_swap_pair_sym]
QED

Triviality decode_available_step:
  inst_wf i /\
  (pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
    i.inst_opcode = NOP /\ i.inst_operands = [] /\ i.inst_outputs = []) /\
  (!op. MEM op i.inst_operands ==> IS_SOME (eval_operand op s)) ==>
  decode_fault_at i s \/ ?u. step_inst_base i s = OK u
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `i.inst_opcode = ASSERT`
  >- (fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
      fs[decode_fault_at_def, step_inst_base_opcode_eqs, AllCaseEqs()] >>
      qpat_x_assum `!op. _` (qspec_then `h` mp_tac) >>
      Cases_on `eval_operand h s` >> simp[]) >>
  Cases_on `i.inst_opcode = NOP`
  >- simp[step_inst_base_opcode_eqs] >>
  disj2_tac >>
  `~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> ALLOCA /\
    i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE /\
    opcode_fail_class i.inst_opcode = NoFail /\ ~dft_swap_runtime_error_opcode i.inst_opcode` by
    (fs[pure_decode_opcode_def, operand_only_opcode_def, MEM] >>
     simp[is_pseudo_def, is_terminator_def, opcode_fail_class_def, dft_swap_runtime_error_opcode_def]) >>
  mp_tac (Q.INST [`inst` |-> `i`, `s` |-> `s`] inv_oracle_nofail_total) >>
  simp[ev_step_def] >> metis_tac[optionTheory.IS_SOME_EXISTS]
QED

Triviality decode_window_remaining_fault_or_trace:
  !xs rest s. wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
    EVERY inst_wf bb.bb_instructions /\ dft_remaining_inv fn bb (xs ++ rest) s /\
    EVERY (\i. pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
    i.inst_opcode = NOP /\ i.inst_operands = [] /\ i.inst_outputs = []) xs ==>
    pure_decode_run xs s \/ ?t. inv_ev_ftrace orc p d C xs s t
Proof
  Induct >> simp[inv_ev_ftrace_def, pure_decode_run_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `~is_terminator h.inst_opcode /\ h.inst_opcode <> INVOKE /\ h.inst_opcode <> CODECOPY` by
    (fs[pure_decode_opcode_def, operand_only_opcode_def, MEM] >> simp[is_terminator_def]) >>
  `inst_wf h` by
    (qpat_assum `dft_remaining_inv fn bb _ s` (mp_tac o REWRITE_RULE [dft_remaining_inv_def]) >>
     simp[EVERY_MEM] >> strip_tac >>
     qpat_assum `EVERY inst_wf bb.bb_instructions`
       (mp_tac o Q.SPEC `h` o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
  `!op. MEM op h.inst_operands ==> IS_SOME (eval_operand op s)` by
    metis_tac[inv_remaining_head_operands] >>
  `decode_fault_at h s \/ ?u. step_inst_base h s = OK u` by
    (irule decode_available_step >> simp[]) >>
  simp[] >>
  drule_all decode_opcode_ftrace_step >> strip_tac >>
  `dft_remaining_inv fn bb (xs ++ rest) (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule (SRULE [] (Q.INST [`pre` |-> `[]`] inv_remaining_ev_step)) >>
     simp[] >> metis_tac[]) >>
  first_x_assum (qspecl_then [`rest`, `u with vs_inst_idx := SUC s.vs_inst_idx`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Triviality flip_source_label:
  is_flippable i.inst_opcode ==>
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> CODECOPY
Proof
  Cases_on `i.inst_opcode` >>
  simp[is_flippable_def, is_commutative_def, passSharedDefsTheory.is_comparator_def]
QED

Triviality decode_target_entry_ready:
  tf = dft_fn sf /\ dft_fn_rel sf tf /\
  dftScheduleOrder$dft_block_rel bb bt /\
  bb.bb_instructions = ps ++ src /\ bt.bb_instructions = ps ++ tgt /\
  EVERY (\i. is_pseudo i.inst_opcode) ps /\
  EVERY (from_block bb.bb_instructions) tgt /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bt.bb_instructions) /\
  dft_remaining_inv sf bb src s ==>
  dft_remaining_inv tf bt tgt s
Proof
  strip_tac >>
  `bt.bb_label = bb.bb_label` by metis_tac[dftScheduleOrderTheory.dft_block_rel_def] >>
  `EVERY (\i. ~is_pseudo i.inst_opcode) tgt` by
    (fs[EVERY_MEM, from_block_def] >> metis_tac[dftStructuralTheory.flip_operands_is_pseudo]) >>
  `ALL_DISTINCT tgt` by
    (qpat_x_assum `ALL_DISTINCT (MAP _ bt.bb_instructions)` mp_tac >>
     simp[MAP_APPEND, ALL_DISTINCT_APPEND] >> metis_tac[ALL_DISTINCT_MAP]) >>
  `strict_dom_vars_defined tf s` by
    metis_tac[native_dft_strict_dom_transport, dft_remaining_inv_def] >>
  qpat_x_assum `dft_remaining_inv sf bb src s` (strip_assume_tac o REWRITE_RULE [dft_remaining_inv_def]) >>
  simp[dft_remaining_inv_def] >> rpt conj_tac
  >- (fs[EVERY_MEM] >> simp[EVERY_MEM])
  >- metis_tac[dftRunRelTheory.id_before_append_right, dftSsaPreserveTheory.id_before_map, MAP_APPEND]
  >- (rpt strip_tac >> `MEM d ps` by fs[] >>
      fs[EVERY_MEM] >> metis_tac[MEM_APPEND])
  >> rpt strip_tac >>
  `MEM i tgt` by (fs[EVERY_MEM] >> metis_tac[MEM_APPEND]) >>
  qpat_assum `EVERY (from_block _) tgt` (mp_tac o Q.SPEC `i` o REWRITE_RULE [EVERY_MEM]) >>
  simp[Once from_block_def] >> rpt strip_tac
  >- metis_tac[MEM_APPEND] >>
  metis_tac[dftStructuralTheory.flip_operands_is_terminator, dftShapeTheory.flip_operands_operand_mem, flip_source_label, MEM_APPEND]
QED

Triviality decode_target_schedule_shape:
  o1_ctx_shape_at shape C /\ MEM sf C.ctx_functions /\ tf = dft_fn sf /\ dft_fn_rel sf tf ==>
  wf_function tf /\ fn_inst_wf tf /\ wf_ssa tf
Proof
  strip_tac >>
  `EVERY (inst_shape_ok_at shape) (fn_insts sf)` by
    metis_tac[inv_source_inst_shape_at] >>
  `wf_ssa sf /\ wf_function sf /\ fn_inst_wf sf /\ fn_pseudos_prefix sf /\
   LIST_REL dftScheduleOrder$dft_block_rel sf.fn_blocks tf.fn_blocks` by fs[dft_fn_rel_def] >>
  rpt conj_tac
  >- metis_tac[dft_fn_wf_function_at]
  >- metis_tac[dft_fn_inst_wf_at] >>
  `tf = sf with fn_blocks := tf.fn_blocks` by (gvs[dft_fn_def] >> pairarg_tac >> simp[]) >>
  qpat_assum `tf = sf with fn_blocks := _` (fn th => ONCE_REWRITE_TAC [th]) >>
  metis_tac[dft_block_rel_wf_ssa]
QED

Triviality decode_remaining_after_read:
  wf_function fn /\ EVERY inst_wf bb.bb_instructions /\
  dft_remaining_inv fn bb (pre ++ obs::post) s0 /\
  ALL_DISTINCT (pre ++ obs::post) /\ inv_ev_ftrace orc p d C pre s0 s /\
  MEM obs.inst_opcode [MLOAD; ILOAD; SHA3] /\ obs.inst_outputs = [out] /\
  step_inst_base obs s = OK u ==>
  dft_remaining_inv fn bb post (update_var out v u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  `ALL_DISTINCT pre /\ EVERY (\i. MEM i (pre ++ obs::post)) pre` by
    fs[ALL_DISTINCT_APPEND, EVERY_MEM] >>
  drule_all inv_ftrace_remaining >>
  `FILTER (\i. ~MEM i pre) (pre ++ obs::post) = obs::post` by
    (fs[ALL_DISTINCT_APPEND] >>
     `FILTER (\i. ~MEM i pre) pre = [] /\ ~MEM obs pre /\
      FILTER (\i. ~MEM i pre) post = post` by
       (simp[FILTER_EQ_NIL, FILTER_EQ_ID, EVERY_MEM] >> metis_tac[]) >>
     simp[FILTER_APPEND_DISTRIB]) >>
  PURE_ASM_REWRITE_TAC [] >> strip_tac >>
  `obs.inst_opcode <> PHI /\ ~is_terminator obs.inst_opcode /\
    ev_step orc p d 0 C obs s = OK u` by
    (fs[MEM] >> simp[is_terminator_def, ev_step_def]) >>
  `dft_remaining_inv fn bb post (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule (SRULE [] (Q.INST [`pre` |-> `[]`] inv_remaining_ev_step)) >>
     metis_tac[]) >>
  `inst_wf obs` by fs[dft_remaining_inv_def, EVERY_MEM] >>
  drule_all inv_ev_step_availability >> strip_tac >>
  qpat_x_assum `dft_remaining_inv fn bb post _` mp_tac >>
  simp[dft_remaining_inv_def, venomWfPropsTheory.strict_dom_vars_defined_def,
       update_var_def, finite_mapTheory.FDOM_FUPDATE] >>
  metis_tac[pred_setTheory.IN_INSERT, pred_setTheory.IN_UNION]
QED

Triviality map_instruction_ids_unique:
  !xs ys bi. ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
    EVERY (\i. MEM i bi) xs /\ EVERY (\i. MEM i bi) ys /\
    MAP (\i. i.inst_id) xs = MAP (\i. i.inst_id) ys ==> xs = ys
Proof
  Induct >> Cases_on `ys` >> simp[] >> rpt strip_tac >>
  metis_tac[all_distinct_map_mem_inj]
QED

Theorem anchored_window_opcodes:
  read_window_anchored bi k j ==>
  EVERY (\i. pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
    i.inst_opcode = NOP /\ i.inst_operands = [] /\ i.inst_outputs = [])
    (TAKE (j - k) (DROP (SUC k) bi))
Proof
  simp[read_window_anchored_def, EVERY_EL, LENGTH_TAKE_EQ, LENGTH_DROP] >>
  rpt strip_tac >>
  `n < j - k /\ n + SUC k < LENGTH bi /\ k < n + SUC k /\ n + SUC k <= j` by
    (fs[arithmeticTheory.MIN_DEF] >> decide_tac) >>
  simp[EL_TAKE, EL_DROP] >> metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem dft_paired_cut_decode_read_transfer_at:
  o1_ctx_shape_at shape C /\ MEM sf C.ctx_functions /\ tf = dft_fn sf /\ dft_fn_rel sf tf /\
  lookup_block name sf.fn_blocks = SOME bb /\ lookup_block name tf.fn_blocks = SOME bt /\
  bb.bb_instructions = ps ++ (srcpre ++ obs::srcpost) /\
  bt.bb_instructions = ps ++ (scheduled ++ targetobs::targetpost) /\
  EVERY (\i. is_pseudo i.inst_opcode) ps /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  EVERY (inst_shape_ok_at shape) bb.bb_instructions /\ MEM bb sf.fn_blocks /\
  targetobs.inst_id = obs.inst_id /\ targetobs = obs /\
  sT.vs_current_bb = name /\ sT.vs_inst_idx = LENGTH ps + LENGTH scheduled /\
  dft_remaining_inv sf bb (srcpre ++ obs::srcpost) s0 /\
  s0.vs_inst_idx = LENGTH ps /\ inv_ev_prefix orc p d C bb (LENGTH srcpre) s0 sS /\
  inv_ev_ftrace orc p d C scheduled s0 sT /\ decode_read_at sf obs sS ==>
  decode_read_at tf obs sT
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all inv_lookup_scheduled_observation_normalize_at >> strip_tac >>
  `MEM obs.inst_opcode [MLOAD; ILOAD; SHA3]` by
    qpat_assum `decode_read_at sf obs sS`
      (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [decode_read_at_def]) >>
  `inv_memory_observation obs.inst_opcode` by fs[inv_memory_observation_def] >>
  drule_all inv_lookup_normalized_observation_success_at >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `sS.vs_current_bb = name` by
    (drule_then assume_tac inv_ev_prefix_ftrace >>
     metis_tac[dftGasInvFlexibleTraceTheory.inv_ev_ftrace_current_bb]) >>
  `sS.vs_inst_idx < LENGTH bb.bb_instructions /\
   EL sS.vs_inst_idx bb.bb_instructions = obs` by simp[EL_APPEND_EQN] >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  `sT.vs_inst_idx < LENGTH bt.bb_instructions /\
   EL sT.vs_inst_idx bt.bb_instructions = obs` by simp[EL_APPEND_EQN] >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  `lookup_block sS.vs_current_bb sf.fn_blocks = SOME bb /\
   lookup_block sT.vs_current_bb tf.fn_blocks = SOME bt` by metis_tac[] >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`s` |-> `sS`, `func` |-> `sf`, `bb` |-> `bb`, `obs` |-> `obs`]
    decode_read_at_cut) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (fn th =>
    qpat_x_assum `decode_read_at sf obs sS` (strip_assume_tac o MATCH_MP (iffLR th))) >>
  mp_tac (Q.INST [`s` |-> `sT`, `func` |-> `tf`, `bb` |-> `bt`, `obs` |-> `obs`]
    decode_read_at_cut) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (fn th => PURE_REWRITE_TAC [th]) >>
  `?uT. step_inst_base obs sT = OK uT` by metis_tac[decode_read_step_ok] >>
  pop_assum strip_assume_tac >>
  rename1 `step_inst_base obs sT = OK uT` >>
  `!v. ?j. read_window_anchored bt.bb_instructions sT.vs_inst_idx j /\
           pure_decode_run
             (TAKE (j - sT.vs_inst_idx) (DROP (SUC sT.vs_inst_idx) bt.bb_instructions))
             (update_var out v uT with vs_inst_idx := SUC sT.vs_inst_idx)`
    suffices_by
    (strip_tac >>
     mp_tac (BETA_RULE
       (Q.ISPEC `\v. update_var out v uT with vs_inst_idx := SUC (sT:venom_state).vs_inst_idx`
          (Q.GEN `start` (Q.INST [`bi` |-> `(bt:basic_block).bb_instructions`,
                                `k` |-> `(sT:venom_state).vs_inst_idx`]
                 read_window_uniform_faulting_prefix)))) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qx_choose_then `lastT` strip_assume_tac) >>
     qexistsl_tac [`lastT`, `uT`, `out`] >> PURE_ASM_REWRITE_TAC [] >> simp[]) >>
  gen_tac >>
  qpat_assum `!v. pure_decode_run _ _` (qspec_then `v` assume_tac) >>
  drule_all read_window_first_fault >> strip_tac >>
  rename1 `read_window_anchored bb.bb_instructions sS.vs_inst_idx fault` >>
  qabbrev_tac `n = fault - SUC sS.vs_inst_idx` >>
  `inv_ev_ftrace orc p d C (TAKE n (DROP (SUC sS.vs_inst_idx) bb.bb_instructions))
       (states 0) (states n)` by
    (irule decode_successful_steps_ftrace >>
     qpat_assum `read_window_anchored bb.bb_instructions sS.vs_inst_idx fault`
       (mp_tac o REWRITE_RULE [read_window_anchored_def]) >>
     strip_tac >> conj_tac
     >~ [`_ <= LENGTH _`] >- (simp[NoAsms, LENGTH_DROP, Abbr `n`] >> decide_tac) >>
     gen_tac >> strip_tac >>
     `SUC sS.vs_inst_idx + j < LENGTH bb.bb_instructions /\
      sS.vs_inst_idx < SUC sS.vs_inst_idx + j /\ SUC sS.vs_inst_idx + j <= fault` by
       (qpat_assum `fault < LENGTH bb.bb_instructions` mp_tac >>
        qpat_assum `j < _` mp_tac >>
        simp[NoAsms, Abbr `n`] >> decide_tac) >>
     `j + SUC sS.vs_inst_idx < LENGTH bb.bb_instructions` by metis_tac[ADD_COMM] >>
     `EL j (DROP (SUC sS.vs_inst_idx) bb.bb_instructions) =
      EL (SUC sS.vs_inst_idx + j) bb.bb_instructions` by metis_tac[EL_DROP, ADD_COMM] >>
     qpat_assum `EL j (DROP _ _) = _` (fn th => PURE_REWRITE_TAC [th]) >>
     conj_tac
     >- (qpat_assum `sS.vs_inst_idx < SUC sS.vs_inst_idx + j` (fn lo =>
          qpat_assum `SUC sS.vs_inst_idx + j <= fault` (fn hi =>
            qpat_assum `!p. sS.vs_inst_idx < p /\ p <= fault ==> _`
              (qspec_then `SUC sS.vs_inst_idx + j`
                (ACCEPT_TAC o CONJUNCT1 o C MP (CONJ lo hi)))))) >>
     qpat_assum `!j. j < n ==> _` (qspec_then `j` irule) >>
     first_assum ACCEPT_TAC) >>
  qabbrev_tac `readv = obs with <| inst_opcode := ASSIGN; inst_operands := [Lit v] |>` >>
  `inv_ev_ftrace orc p d C (srcpre ++ readv::
        TAKE n (DROP (SUC sS.vs_inst_idx) bb.bb_instructions)) s0 (states n)` by
    (simp[inv_ev_ftrace_append] >>
     qexists_tac `sS` >> conj_tac
     >- (qpat_assum `inv_ev_prefix orc p d C bb (LENGTH srcpre) s0 sS`
          (mp_tac o MATCH_MP (SPEC_ALL inv_ev_prefix_ftrace)) >>
         PURE_ASM_REWRITE_TAC [] >> simp[NoAsms, DROP_APPEND2, TAKE_APPEND1]) >>
     simp[Once inv_ev_ftrace_def, Abbr `readv`, is_terminator_def] >>
     qexistsl_tac [`0`, `update_var out v u`] >>
     conj_tac >- (irule decode_read_substituted_step >> simp[]) >>
     qpat_x_assum `inv_ev_ftrace orc p d C _ (states 0) (states n)` mp_tac >>
     PURE_ASM_REWRITE_TAC [] >> simp[NoAsms]) >>
  `?j. j < LENGTH bt.bb_instructions /\
       EL j bt.bb_instructions = EL fault bb.bb_instructions /\
       (j < sT.vs_inst_idx \/ read_window_anchored bt.bb_instructions sT.vs_inst_idx j)`
    by (irule read_assert_pair_at_target_cut >> conj_tac >- first_assum ACCEPT_TAC >>
        conj_tac >- (qexistsl_tac [`name`, `sf`] >> metis_tac[]) >>
        qexists_tac `sS.vs_inst_idx` >> metis_tac[]) >>
  qabbrev_tac `assertion = EL fault bb.bb_instructions` >>
  `assertion.inst_opcode = ASSERT` by fs[decode_fault_at_def] >>
  `fault < LENGTH bb.bb_instructions` by metis_tac[read_window_anchored_def] >>
  `DROP (SUC sS.vs_inst_idx) bb.bb_instructions = srcpost` by
    (`bb.bb_instructions = (ps ++ srcpre ++ [obs]) ++ srcpost` by simp[APPEND_ASSOC] >>
     `SUC sS.vs_inst_idx = LENGTH (ps ++ srcpre ++ [obs])` by simp[] >>
     PURE_ASM_REWRITE_TAC [] >> simp[DROP_APPEND2]) >>
  `inv_ev_ftrace orc p d C (srcpre ++ readv::TAKE n srcpost) s0 (states n)` by
    (qpat_x_assum `inv_ev_ftrace orc p d C (srcpre ++ readv::TAKE n _) s0 (states n)` mp_tac >>
     PURE_ASM_REWRITE_TAC [] >> simp[NoAsms]) >>
  `n + SUC sS.vs_inst_idx = fault` by
    (qpat_assum `sS.vs_inst_idx < fault` mp_tac >> simp[NoAsms, Abbr `n`]) >>
  `n < LENGTH srcpost` by
    (qpat_assum `DROP (SUC sS.vs_inst_idx) bb.bb_instructions = srcpost`
       (mp_tac o AP_TERM (Parse.Term `LENGTH : instruction list -> num`)) >>
     PURE_REWRITE_TAC [LENGTH_DROP] >> decide_tac) >>
  `EL n srcpost = assertion` by metis_tac[EL_DROP, markerTheory.Abbrev_def] >>
  `MEM assertion srcpost` by metis_tac[EL_MEM] >>
  `assertion <> obs` by (strip_tac >> fs[]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (srcpre ++ obs::srcpost))` by
    (`ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
       metis_tac[dft_fn_rel_def, dftWfTheory.wf_fn_block_inst_ids_distinct] >>
     qpat_x_assum `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` mp_tac >>
     PURE_ASM_REWRITE_TAC [] >> simp[NoAsms, MAP_APPEND, ALL_DISTINCT_APPEND]) >>
  `!x y. id_before (srcpre ++ obs::srcpost) x y /\ id_before (originals ++ obs::later) y x ==>
         dft_gas_swap_pair x y /\ inst_wf x /\ inst_wf y` by
    (rpt gen_tac >> strip_tac >> drule_all (SRULE [] (Q.INST [`source_tail` |-> `[]:instruction list`,
       `target_tail` |-> `[]:num list`] inv_lookup_slice_swap)) >>
     disch_then ACCEPT_TAC) >>
  `ALL_DISTINCT (srcpre ++ readv::srcpost) /\
   PERM (srcpre ++ readv::srcpost) (originals ++ readv::later) /\
   (!x y. id_before (srcpre ++ readv::srcpost) x y /\ id_before (originals ++ readv::later) y x ==>
         dft_gas_swap_pair x y /\ inst_wf x /\ inst_wf y)` by
    (mp_tac (Q.INST [`source` |-> `srcpre ++ obs::srcpost`,
                    `target` |-> `originals ++ obs::later`,
                    `obs` |-> `obs`, `readv` |-> `readv`, `out` |-> `out`, `v` |-> `v`,
                    `f` |-> `\i. if i = obs then readv else i`]
       read_substitution_preserves_inversions) >>
     CONV_TAC (DEPTH_CONV BETA_CONV) >>
     `ALL_DISTINCT (originals ++ obs::later)` by metis_tac[ALL_DISTINCT_PERM] >>
     `~MEM obs srcpre /\ ~MEM obs srcpost /\ ~MEM obs originals /\ ~MEM obs later` by
       (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
     simp[map_read_substitution] >> metis_tac[PERM_SYM]) >>
  TRY (qpat_assum `j < sT.vs_inst_idx` (K (irule FALSITY)))
  >~ [`F`] >-
   (`LENGTH originals = LENGTH scheduled` by
      (qpat_assum `inv_ev_ftrace orc p d C originals s0 sT`
         (mp_tac o MATCH_MP (SPEC_ALL inv_ev_ftrace_idx)) >>
       qpat_assum `inv_ev_ftrace orc p d C scheduled s0 sT`
         (mp_tac o MATCH_MP (SPEC_ALL inv_ev_ftrace_idx)) >> simp[]) >>
    `LENGTH ps <= j` by
      (spose_not_then assume_tac >>
       `j < LENGTH ps` by decide_tac >>
       `EL j ps = assertion` by
         (qpat_x_assum `EL j bt.bb_instructions = assertion` mp_tac >>
          simp[EL_APPEND_EQN]) >>
       `is_pseudo assertion.inst_opcode` by
         (qpat_assum `EVERY (\i. is_pseudo i.inst_opcode) ps`
            (mp_tac o Q.SPEC `j` o REWRITE_RULE [EVERY_EL]) >> simp[]) >>
       qpat_x_assum `is_pseudo assertion.inst_opcode` mp_tac >>
       PURE_ASM_REWRITE_TAC [is_pseudo_def] >> simp[NoAsms]) >>
    qabbrev_tac `k = j - LENGTH ps` >>
    `k < LENGTH originals` by (simp[Abbr `k`] >> decide_tac) >>
    `EL k originals = assertion` by
      (`EL k originals IN set (srcpre ++ obs::srcpost)` by
          metis_tac[EL_MEM, MEM_APPEND, PERM_MEM_EQ] >>
       `(EL k originals).inst_id = assertion.inst_id` by
         (qpat_assum `MAP (\i. i.inst_id) bt.bb_instructions = _`
           (mp_tac o AP_TERM (Parse.Term `EL j : num list -> num`)) >>
          simp[EL_APPEND_EQN, EL_MAP, GSYM markerTheory.Abbrev_def]) >>
       metis_tac[all_distinct_map_mem_inj, MEM_APPEND, MEM]) >>
    `originals ++ readv::later =
        TAKE k originals ++ assertion::(DROP (SUC k) originals ++ readv::later)` by
      (qpat_assum `k < LENGTH originals` (mp_tac o MATCH_MP (SPEC_ALL list_split_at_EL)) >>
       simp[APPEND_ASSOC] >> metis_tac[APPEND_ASSOC, APPEND]) >>
    `?t. inv_ev_ftrace orc p d C (TAKE k originals ++ [assertion]) s0 t` by
      (`originals = (TAKE k originals ++ [assertion]) ++ DROP (SUC k) originals` by
         metis_tac[list_split_at_EL, APPEND, APPEND_ASSOC] >>
       qpat_x_assum `inv_ev_ftrace orc p d C originals s0 sT` mp_tac >>
       qpat_assum `originals = (TAKE k originals ++ [assertion]) ++ _`
         (fn th => ONCE_REWRITE_TAC [th]) >>
       PURE_REWRITE_TAC [inv_ev_ftrace_append] >> metis_tac[]) >>
    `srcpre ++ readv::srcpost =
        (srcpre ++ readv::TAKE n srcpost) ++ assertion::DROP (SUC n) srcpost` by
      metis_tac[list_split_at_EL, APPEND, APPEND_ASSOC] >>
    `?fuel u. ev_step orc p d fuel C assertion (states n) = OK u` by
      (mp_tac (Q.INST [`preS` |-> `srcpre ++ readv::TAKE n srcpost`,
                      `postS` |-> `DROP (SUC n) srcpost`, `a` |-> `assertion`,
                      `preT` |-> `TAKE k originals`,
                      `postT` |-> `DROP (SUC k) originals ++ readv::later`,
                      `sS` |-> `(states : num -> venom_state) n`, `sT` |-> `t`, `s` |-> `s0`,
                      `orc` |-> `orc`, `p` |-> `p`, `d` |-> `d`, `C` |-> `C`]
          dft_reordered_successful_prefix_at_cut) >>
       qpat_x_assum `srcpre ++ readv::srcpost = _`
         (fn th => PURE_REWRITE_TAC [SYM th]) >>
       qpat_x_assum `originals ++ readv::later = _`
         (fn th => PURE_REWRITE_TAC [SYM th]) >>
       impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
       disch_then ACCEPT_TAC) >>
    qpat_x_assum `ev_step orc p d _ C assertion (states n) = OK _` mp_tac >>
    simp[ev_step_def]) >>
  qexists_tac `j` >> conj_tac >- first_assum ACCEPT_TAC >>
  `wf_function tf /\ fn_inst_wf tf /\ wf_ssa tf` by
    (drule_all decode_target_schedule_shape >> simp[]) >>
  `MEM bt tf.fn_blocks` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
  `EVERY inst_wf bt.bb_instructions` by metis_tac[fn_inst_wf_def, EVERY_MEM] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bt.bb_instructions)` by
    metis_tac[dftWfTheory.wf_fn_block_inst_ids_distinct] >>
  `ALL_DISTINCT (scheduled ++ obs::targetpost)` by
    (`ALL_DISTINCT (MAP (\i. i.inst_id) (scheduled ++ obs::targetpost))` by
       (qpat_assum `ALL_DISTINCT (MAP _ bt.bb_instructions)` mp_tac >>
        qpat_assum `bt.bb_instructions = ps ++ _` (fn th => PURE_REWRITE_TAC [th]) >>
        PURE_ASM_REWRITE_TAC [MAP_APPEND] >> simp[ALL_DISTINCT_APPEND]) >>
     metis_tac[ALL_DISTINCT_MAP]) >>
  `dftScheduleOrder$dft_block_rel bb bt` by metis_tac[dft_fn_rel_lookup_order] >>
  `EVERY (from_block bb.bb_instructions) (scheduled ++ obs::targetpost)` by
    (`FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions = ps` by
       (`FILTER (\i. is_pseudo i.inst_opcode) ps = ps /\
         FILTER (\i. is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) = []` by
          (simp[FILTER_EQ_ID, FILTER_EQ_NIL, EVERY_MEM] >> fs[EVERY_MEM]) >>
        PURE_ASM_REWRITE_TAC [FILTER_APPEND_DISTRIB, APPEND_NIL] >> REFL_TAC) >>
     qpat_assum `dftScheduleOrder$dft_block_rel bb bt`
       (mp_tac o REWRITE_RULE [dftScheduleOrderTheory.dft_block_rel_def]) >>
     simp[] >> metis_tac[]) >>
  `dft_remaining_inv tf bt (scheduled ++ obs::targetpost) s0` by
    (irule decode_target_entry_ready >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`bb`, `ps`, `sf`, `srcpre ++ obs::srcpost`] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> PURE_ASM_REWRITE_TAC [] >> REFL_TAC) >>
  `dft_remaining_inv tf bt targetpost (update_var out v uT with vs_inst_idx := SUC sT.vs_inst_idx)` by
    (irule decode_remaining_after_read >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qexistsl_tac [`C`, `d`, `obs`, `orc`, `p`, `scheduled`, `s0`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `DROP (SUC sT.vs_inst_idx) bt.bb_instructions = targetpost` by
    (`bt.bb_instructions = (ps ++ scheduled ++ [obs]) ++ targetpost` by simp[APPEND_ASSOC] >>
     `SUC sT.vs_inst_idx = LENGTH (ps ++ scheduled ++ [obs])` by simp[] >>
     PURE_ASM_REWRITE_TAC [] >> simp[DROP_APPEND2]) >>
  qabbrev_tac `len = j - sT.vs_inst_idx` >>
  qabbrev_tac `startT = update_var out v uT with vs_inst_idx := SUC sT.vs_inst_idx` >>
  `EVERY (\i. pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
    i.inst_opcode = NOP /\ i.inst_operands = [] /\ i.inst_outputs = [])
           (TAKE len targetpost)` by
    (qpat_assum `read_window_anchored bt.bb_instructions sT.vs_inst_idx j`
       (mp_tac o MATCH_MP anchored_window_opcodes) >>
     qpat_assum `DROP (SUC sT.vs_inst_idx) bt.bb_instructions = targetpost`
       (fn th => simp[NoAsms, th, Abbr `len`]) >> simp[NoAsms]) >>
  `pure_decode_run (TAKE len targetpost) startT \/
       ?t. inv_ev_ftrace orc p d C (TAKE len targetpost) startT t` by
    (mp_tac (Q.INST [`fn` |-> `tf`, `bb` |-> `bt`, `orc` |-> `orc`, `p` |-> `p`,
         `d` |-> `d`, `C` |-> `C`] decode_window_remaining_fault_or_trace) >>
     disch_then (qspecl_then [`TAKE len targetpost`, `DROP len targetpost`, `startT`] mp_tac) >>
     PURE_REWRITE_TAC [TAKE_DROP] >> impl_tac
     >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  pop_assum strip_assume_tac
  >- (qpat_assum `pure_decode_run (TAKE len targetpost) startT` mp_tac >>
      qpat_assum `DROP (SUC sT.vs_inst_idx) bt.bb_instructions = targetpost`
        (fn th => simp[NoAsms, th, Abbr `len`, Abbr `startT`])) >>
  `MAP (\i. i.inst_id) later = MAP (\i. i.inst_id) targetpost` by
    (qpat_x_assum `MAP _ bt.bb_instructions = _` mp_tac >>
     simp[MAP_APPEND] >> strip_tac >>
     `LENGTH originals = LENGTH scheduled` by
       (qpat_assum `inv_ev_ftrace orc p d C originals s0 sT`
          (mp_tac o MATCH_MP (SPEC_ALL inv_ev_ftrace_idx)) >>
        qpat_assum `inv_ev_ftrace orc p d C scheduled s0 sT`
          (mp_tac o MATCH_MP (SPEC_ALL inv_ev_ftrace_idx)) >> simp[]) >>
     qpat_x_assum `MAP _ scheduled ++ [_] ++ _ = _`
       (mp_tac o AP_TERM (Parse.Term `DROP (LENGTH (scheduled : instruction list)) : num list -> num list`)) >>
     `LENGTH scheduled - (LENGTH scheduled + 1) = 0` by decide_tac >>
     simp[DROP_APPEND, GSYM MAP_DROP] >> `DROP (LENGTH scheduled) originals = []` by metis_tac[DROP_LENGTH_NIL] >> simp[]) >>
  `EVERY (from_block bb.bb_instructions) (TAKE len targetpost)` by
    (qpat_x_assum `EVERY (from_block _) (scheduled ++ obs::targetpost)` mp_tac >>
     simp[EVERY_APPEND] >> metis_tac[EVERY_TAKE]) >>
  drule_all inv_ftrace_original_representatives >> strip_tac >>
  rename1 `inv_ev_ftrace orc p d C normalized startT t` >>
  `EVERY (\i. MEM i bb.bb_instructions) later` by
    (qpat_assum `PERM (originals ++ obs::later) _` (mp_tac o MATCH_MP PERM_MEM_EQ) >>
     qpat_assum `bb.bb_instructions = ps ++ _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[NoAsms, EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[dft_fn_rel_def, dftWfTheory.wf_fn_block_inst_ids_distinct] >>
  `normalized = TAKE len later` by
    (irule map_instruction_ids_unique >> conj_tac
     >- simp[MAP_TAKE] >>
     qexists_tac `bb.bb_instructions` >>
     `EVERY (\i. MEM i bb.bb_instructions) (TAKE len later)` by metis_tac[EVERY_TAKE] >>
     fs[EVERY_MEM]) >>
  `len <> 0 /\ len <= LENGTH targetpost` by
    (qpat_assum `read_window_anchored bt.bb_instructions sT.vs_inst_idx j`
       (mp_tac o REWRITE_RULE [read_window_anchored_def]) >>
     qpat_assum `DROP (SUC sT.vs_inst_idx) bt.bb_instructions = targetpost`
       (mp_tac o AP_TERM (Parse.Term `LENGTH : instruction list -> num`)) >>
     simp[NoAsms, LENGTH_DROP, Abbr `len`] >> decide_tac) >>
  `LENGTH later = LENGTH targetpost` by metis_tac[LENGTH_MAP] >>
  qabbrev_tac `k = PRE len` >>
  `k < LENGTH later /\ k < LENGTH targetpost /\ len = SUC k /\
    k + SUC sT.vs_inst_idx = j` by
    (simp[Abbr `k`, Abbr `len`] >> decide_tac) >>
  `EL k targetpost = assertion` by metis_tac[EL_DROP] >>
  `EL k later = assertion` by
    (`(EL k later).inst_id = assertion.inst_id` by
       (qpat_assum `MAP (\i. i.inst_id) later = MAP (\i. i.inst_id) targetpost`
         (mp_tac o AP_TERM (Parse.Term `EL k : num list -> num`)) >> simp[EL_MAP]) >>
     irule (Q.ISPEC `\(i:instruction). i.inst_id` all_distinct_map_mem_inj) >>
     conj_tac >- simp[] >> qexists_tac `bb.bb_instructions` >>
     `MEM (EL k later) bb.bb_instructions` by
       (qpat_assum `EVERY (\i. MEM i bb.bb_instructions) later`
         (mp_tac o Q.SPEC `EL k later` o REWRITE_RULE [EVERY_MEM]) >> simp[EL_MEM]) >>
     simp[EL_MEM]) >>
  `TAKE len later = TAKE k later ++ [assertion]` by
    (qpat_assum `len = SUC k` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[TAKE_SUC_BY_TAKE, SNOC_APPEND]) >>
  `inv_ev_ftrace orc p d C ((originals ++ readv::TAKE k later) ++ [assertion]) s0 t` by
    (`(originals ++ readv::TAKE k later) ++ [assertion] =
        originals ++ readv::TAKE len later` by simp[APPEND_ASSOC] >>
     qpat_assum `(originals ++ readv::TAKE k later) ++ [assertion] = _`
       (fn th => PURE_REWRITE_TAC [th]) >>
     simp[inv_ev_ftrace_append] >> qexists_tac `sT` >>
     conj_tac >- first_assum ACCEPT_TAC >>
     simp[Once inv_ev_ftrace_def, is_terminator_def, Abbr `readv`] >>
     qexistsl_tac [`0`, `update_var out v uT`] >>
     conj_tac >- (irule decode_read_substituted_step >> simp[]) >>
     qpat_x_assum `inv_ev_ftrace orc p d C normalized startT t` mp_tac >>
     simp[Abbr `startT`]) >>
  `originals ++ readv::later =
      (originals ++ readv::TAKE k later) ++ assertion::DROP (SUC k) later` by
    metis_tac[list_split_at_EL, APPEND, APPEND_ASSOC] >>
  `srcpre ++ readv::srcpost =
      (srcpre ++ readv::TAKE n srcpost) ++ assertion::DROP (SUC n) srcpost` by
    metis_tac[list_split_at_EL, APPEND, APPEND_ASSOC] >>
  `?fuel u. ev_step orc p d fuel C assertion (states n) = OK u` by
    (mp_tac (Q.INST [`preS` |-> `srcpre ++ readv::TAKE n srcpost`,
                    `postS` |-> `DROP (SUC n) srcpost`, `a` |-> `assertion`,
                    `preT` |-> `originals ++ readv::TAKE k later`,
                    `postT` |-> `DROP (SUC k) later`,
                    `sS` |-> `(states : num -> venom_state) n`, `sT` |-> `t`, `s` |-> `s0`,
                    `orc` |-> `orc`, `p` |-> `p`, `d` |-> `d`, `C` |-> `C`]
        dft_reordered_successful_prefix_at_cut) >>
     qpat_x_assum `srcpre ++ readv::srcpost = _`
       (fn th => PURE_REWRITE_TAC [SYM th]) >>
     qpat_x_assum `originals ++ readv::later = _`
       (fn th => PURE_REWRITE_TAC [SYM th]) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  qpat_x_assum `ev_step orc p d _ C assertion (states n) = OK _` mp_tac >>
  simp[ev_step_def]
QED

Theorem dft_paired_cut_decode_read_transfer:
  o1_ctx_shape C /\ MEM sf C.ctx_functions /\ tf = dft_fn sf /\ dft_fn_rel sf tf /\
  lookup_block name sf.fn_blocks = SOME bb /\ lookup_block name tf.fn_blocks = SOME bt /\
  bb.bb_instructions = ps ++ (srcpre ++ obs::srcpost) /\
  bt.bb_instructions = ps ++ (scheduled ++ targetobs::targetpost) /\
  EVERY (\i. is_pseudo i.inst_opcode) ps /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\ MEM bb sf.fn_blocks /\
  targetobs.inst_id = obs.inst_id /\ targetobs = obs /\
  sT.vs_current_bb = name /\ sT.vs_inst_idx = LENGTH ps + LENGTH scheduled /\
  dft_remaining_inv sf bb (srcpre ++ obs::srcpost) s0 /\
  s0.vs_inst_idx = LENGTH ps /\ inv_ev_prefix orc p d C bb (LENGTH srcpre) s0 sS /\
  inv_ev_ftrace orc p d C scheduled s0 sT /\ decode_read_at sf obs sS ==>
  decode_read_at tf obs sT
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1, inst_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] dft_paired_cut_decode_read_transfer_at))
QED

Triviality inv_ftrace_scheduled_representatives:
  !originals scheduled s t.
    ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
    EVERY (\i. MEM i bi) originals /\ EVERY (dftStructural$from_block bi) scheduled /\
    MAP (\i. i.inst_id) scheduled = MAP (\i. i.inst_id) originals /\
    inv_ev_ftrace orc p d ctx originals s t ==>
    inv_ev_ftrace orc p d ctx scheduled s t
Proof
  Induct >> Cases_on `scheduled` >> simp[] >>
  rpt gen_tac >> strip_tac >>
  rename1 `from_block bi target` >> rename1 `MEM original bi` >>
  `target = original \/ (target = flip_operands original /\ is_flippable original.inst_opcode)` by
    (qpat_x_assum `from_block bi target` mp_tac >>
     simp[dftStructuralTheory.from_block_def] >> strip_tac >>
     gvs[dftStructuralTheory.flip_operands_inst_id] >>
     metis_tac[dftCorrectnessTheory.all_distinct_map_mem_inj]) >>
  gvs[inv_ev_ftrace_def] >> metis_tac[inv_ev_flip_step, inv_ev_flip_nonterminator]
QED

Theorem inv_static_observation_decode_read_at:
  o1_ctx_shape_at shape C /\ MEM fn C.ctx_functions /\ dft_fn_rel fn (dft_fn fn) /\
  lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s0.vs_current_bb (dft_fn fn).fn_blocks = SOME bb' /\
  s0.vs_current_bb = t.vs_current_bb /\ s0.vs_inst_idx = LENGTH pseudos /\
  MEM bb fn.fn_blocks /\ bb.bb_instructions = pseudos ++ (srcpre ++ inst::srcpost) /\
  EVERY (inst_shape_ok_at shape) bb.bb_instructions /\
  EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ inst::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ inst::later) /\
  sorting$PERM (consumed ++ inst::later) (srcpre ++ inst::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ inst::srcpost) s0 /\
  inv_ev_ftrace orc p d C consumed s0 t /\ t.vs_inst_idx = LENGTH pseudos + LENGTH consumed /\
  inv_ev_prefix orc p d C bb (LENGTH srcpre) s0 sS /\
  decode_read_at fn inst sS ==>
  decode_read_at (dft_fn fn) inst t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[dft_fn_rel_def, dftWfTheory.wf_fn_block_inst_ids_distinct] >>
  `FILTER (\i. is_pseudo i.inst_opcode) pseudos = pseudos /\
   FILTER (\i. is_pseudo i.inst_opcode) (srcpre ++ inst::srcpost) = []` by
    (simp[FILTER_EQ_ID, FILTER_EQ_NIL] >> fs[EVERY_MEM]) >>
  `FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions = pseudos` by
    (qpat_assum `bb.bb_instructions = _` (fn th => PURE_REWRITE_TAC [th]) >>
     PURE_ASM_REWRITE_TAC [FILTER_APPEND_DISTRIB, APPEND_NIL] >> REFL_TAC) >>
  drule_all dft_fn_rel_lookup_order >>
  disch_then (strip_assume_tac o REWRITE_RULE [dftScheduleOrderTheory.dft_block_rel_def]) >>
  rename1 `EVERY (from_block bb.bb_instructions) targetbody` >>
  `MAP (\i. i.inst_id) targetbody = MAP (\i. i.inst_id) (consumed ++ inst::later)` by fs[] >>
  `?scheduled targetobs targetpost. targetbody = scheduled ++ targetobs::targetpost /\
     MAP (\i. i.inst_id) scheduled = MAP (\i. i.inst_id) consumed /\
     targetobs.inst_id = inst.inst_id` by
    (qpat_x_assum `MAP _ targetbody = _` mp_tac >>
     PURE_REWRITE_TAC [MAP_APPEND, MAP] >> simp[MAP_EQ_APPEND] >>
     strip_tac >>
     qpat_x_assum `_::_ = MAP _ _` (mp_tac o SYM) >>
     simp[MAP_EQ_CONS] >> strip_tac >>
     rename1 `targetbody = cutpre ++ cutrest` >>
     rename1 `cutrest = cutinst::cutpost` >>
     qexistsl_tac [`cutpre`, `cutinst`, `cutpost`] >> fs[]) >>
  `LENGTH scheduled = LENGTH consumed` by
    (qpat_assum `MAP _ scheduled = MAP _ consumed` (mp_tac o AP_TERM ``LENGTH:num list -> num``) >>
     simp[]) >>
  `targetobs = inst` by
    (irule dftScheduleOrderTheory.from_block_nonflippable_identity >>
     conj_tac
     >- fs[decodeAbortDefsTheory.decode_read_at_def, dftDefsTheory.is_flippable_def,
           venomEffectsTheory.is_commutative_def, passSharedDefsTheory.is_comparator_def] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `bb.bb_instructions` >> fs[EVERY_APPEND, MEM_APPEND]) >>
  `EVERY (\i. MEM i bb.bb_instructions) consumed` by
    (simp[EVERY_MEM] >> gen_tac >> strip_tac >>
     qpat_assum `sorting$PERM (consumed ++ _) _` (mp_tac o MATCH_MP sortingTheory.PERM_MEM_EQ) >>
     disch_then (qspec_then `i` mp_tac) >>
     simp[MEM_APPEND] >> metis_tac[]) >>
  `inv_ev_ftrace orc p d C scheduled s0 t` by
    (irule inv_ftrace_scheduled_representatives >>
     qexistsl_tac [`bb.bb_instructions`, `consumed`] >> fs[EVERY_APPEND]) >>
  irule dft_paired_cut_decode_read_transfer_at >>
  qexistsl_tac [`C`, `bb`, `bb'`, `d`, `t.vs_current_bb`, `orc`, `p`, `pseudos`,
    `s0`, `sS`, `scheduled`, `fn`, `shape`, `srcpost`, `srcpre`, `inst`, `targetpost`] >> fs[]
QED

Theorem inv_static_observation_decode_read:
  o1_ctx_shape C /\ MEM fn C.ctx_functions /\ dft_fn_rel fn (dft_fn fn) /\
  lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s0.vs_current_bb (dft_fn fn).fn_blocks = SOME bb' /\
  s0.vs_current_bb = t.vs_current_bb /\ s0.vs_inst_idx = LENGTH pseudos /\
  MEM bb fn.fn_blocks /\ bb.bb_instructions = pseudos ++ (srcpre ++ inst::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ inst::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ inst::later) /\
  sorting$PERM (consumed ++ inst::later) (srcpre ++ inst::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ inst::srcpost) s0 /\
  inv_ev_ftrace orc p d C consumed s0 t /\ t.vs_inst_idx = LENGTH pseudos + LENGTH consumed /\
  inv_ev_prefix orc p d C bb (LENGTH srcpre) s0 sS /\
  decode_read_at fn inst sS ==>
  decode_read_at (dft_fn fn) inst t
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1, inst_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inv_static_observation_decode_read_at))
QED
