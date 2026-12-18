(*
 * DFT's facts toward its O1 stage simulation, in the gas form.
 *
 * Each function of C' is dft_fn of its function in C (ctx_pass_stage_dft).
 * Under the run's pre (fallible instructions kept in order) and row 7
 * (SSA, no ALLOCA), each is a DFT schedule in the sense of dftRunRel
 * (dft_fn_rel), so:
 *   - DFT may move a GAS read past another GAS read or an INVOKE, so C'
 *     consumes the gas readings in another order than C.  The run of C'
 *     from vs' fixes the readings each GAS instruction gets; C, run from
 *     the gas variant of vs' holding those readings in C's order, takes
 *     the same path, ends alike, and every state C' reaches has a
 *     counterpart C reaches, which carries the memory invariant to C'
 *     (dft_ctx_sim_gas_oracle);
 *   - the schedule is SSA (dft_block_rel_wf_ssa), for row 8.
 * An instruction reading a label as a value (LowerDload's
 * ADD [_; Label "code_end"]) has it bound by code_layout_valid
 * (dft_ctx_labels_bound), so it cannot error where the original did not.
 *)
Theory dftContractGas
Ancestors
  o1CtxShapeProps dftGasRequestRel decodeAbortProps
  dftGasOracleFromList dftGasOracleToList dftGasOracleSim dftGasOracleInv
  dftGasOracleDefs venomRetProps contextRawReachable ptrDiscipline passSimulationDefs
  o1ContractCfgNorm gasOracleReplay dftWf dftCorrectnessFinal stackPlanGen contextCodegenRel
  o1DftStep dftSsaPreserve dftRunRel dftScheduleOrder dftDefs o1PassLift
  o1PassContract unitMemInv unitShapeDefs lowerDloadDefs venomPassDispatcher
  dftStaticEventAbort dftStaticFuel dftStaticTransport dftFrontEquiv finite_map
  venomExecSemantics venomWf venomInst venomState list
  dftGasAheadDefs[qualified,ignore_grammar] dftCreateHaltCore[qualified,ignore_grammar]
  dftGasInvMemoryRanges[qualified,ignore_grammar] dftGasInvTerminalReach[qualified,ignore_grammar]
  dftGasInvOracleFrame[qualified,ignore_grammar] dftGasToListReachBoundary[qualified,ignore_grammar]
  dftGasToListAbort[qualified,ignore_grammar] dftGasSimLocalBoundary[qualified,ignore_grammar]
  genBlockSim[qualified,ignore_grammar] dftGasPadZeros[qualified,ignore_grammar]
  createHaltZeroUnpad[qualified,ignore_grammar] createSizeExit[qualified,ignore_grammar]
  createHaltDefs[qualified,ignore_grammar] words[qualified,ignore_grammar] rich_list[qualified,ignore_grammar]

Theorem ctx_pass_stage_dft:
  ctx_pass_stage rpolicy (CFP_Simple VP_DFT) view C C' ==>
  C'.ctx_entry = C.ctx_entry /\
  C'.ctx_global_reserved = C.ctx_global_reserved /\
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions
Proof
  rw[ctx_pass_stage_def] >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  rw[fn_pass_step_def] >> gvs[]
QED

(* label_positions_ok leaves one value use of a label outside jumps,
   PHIs, INVOKE and CODECOPY: LowerDload's ADD [_; Label "code_end"],
   which code_layout_valid binds. *)
Triviality label_positions_value_label:
  label_positions_ok inst /\ MEM (Label l) inst.inst_operands /\
  inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> CODECOPY /\
  ~is_terminator inst.inst_opcode /\ ~is_pseudo inst.inst_opcode ==>
  l = "code_end"
Proof
  rpt strip_tac >> fs[label_positions_ok_def] >>
  Cases_on `inst.inst_opcode` >>
  gvs[is_terminator_def, is_pseudo_def, EVERY_MEM] >>
  res_tac >> fs[stackPlanTypesTheory.is_label_operand_def] >>
  (* only ADD [op; Label "code_end"] is left *)
  Cases_on `inst.inst_operands` >> gvs[] >>
  Cases_on `t` >> gvs[stackPlanTypesTheory.is_label_operand_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[stackPlanTypesTheory.is_label_operand_def] >>
  first_x_assum (qspec_then `Label l` mp_tac) >>
  simp[stackPlanTypesTheory.is_label_operand_def]
QED

Theorem dft_ctx_labels_bound:
  o1_ctx_shape C /\ code_layout_valid vs ==> ctx_labels_bound C vs.vs_labels
Proof
  rw[ctx_labels_bound_def] >>
  `o1_fn_shape C fn` by fs[o1_ctx_shape_def, EVERY_MEM] >>
  `inst_shape_ok inst` by fs[o1_fn_shape_def, fn_shape_ok_def, EVERY_MEM] >>
  `l = "code_end"` by
    (fs[inst_shape_ok_def] >> metis_tac[label_positions_value_label]) >>
  gvs[code_layout_valid_def, finite_mapTheory.FLOOKUP_DEF]
QED

Theorem dft_fn_rel_stage:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  o1_ctx_shape C /\
  EVERY (\fn. wf_ssa fn /\ EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn))
    C.ctx_functions /\
  EVERY fn_pseudos_prefix C.ctx_functions /\
  LIST_REL dft_fallible_order_kept C.ctx_functions C'.ctx_functions ==>
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions
Proof
  rw[LIST_REL_EL_EQN] >>
  `EL n C'.ctx_functions = dft_fn (EL n C.ctx_functions) /\
   dft_fallible_order_kept (EL n C.ctx_functions) (EL n C'.ctx_functions)`
    by metis_tac[] >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by metis_tac[EL_MEM] >>
  qabbrev_tac `f = EL n C.ctx_functions` >>
  `o1_fn_shape C f /\ wf_ssa f /\ EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts f) /\
   fn_pseudos_prefix f` by
    (fs[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[]) >>
  `wf_function f /\ fn_inst_wf f` by fs[o1_fn_shape_def] >>
  drule_all dftScheduleOrderTheory.dft_fn_block_rel >> strip_tac >>
  gvs[dft_fn_rel_def]
QED

(* ===== Assembly helpers ===== *)

Theorem dft_ctx_block_ids_distinct:
  !fs gs. LIST_REL dft_fn_rel fs gs ==>
  EVERY (\fn. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
                fn.fn_blocks) gs
Proof
  Induct_on `LIST_REL` >> rw[] >> rename1 `dft_fn_rel f g` >>
  rw[EVERY_MEM] >> rename1 `MEM bb' g.fn_blocks` >>
  `LIST_REL dftScheduleOrder$dft_block_rel f.fn_blocks g.fn_blocks /\
   wf_function f` by fs[dft_fn_rel_def] >>
  `?bb. MEM bb f.fn_blocks /\ dftScheduleOrder$dft_block_rel bb bb'` by
    (fs[LIST_REL_EL_EQN, MEM_EL] >> metis_tac[]) >>
  metis_tac[wf_fn_block_inst_ids_distinct, dft_block_rel_ids_distinct]
QED

Theorem dft_ctx_functions_map:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions ==>
  C'.ctx_functions = MAP dft_fn C.ctx_functions
Proof
  rw[LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP]
QED

Theorem dft_fn_name_eom[simp]:
  (dft_fn fn).fn_name = fn.fn_name /\ (dft_fn fn).fn_eom = fn.fn_eom
Proof
  simp[dft_fn_def] >> pairarg_tac >> simp[]
QED

Theorem collect_fn_eoms_dft:
  !fs. collect_fn_eoms (MAP dft_fn fs) = collect_fn_eoms fs
Proof
  Induct >> simp[collect_fn_eoms_def]
QED

Theorem dead_result_rel_halt_readings[local]:
  dead_result_rel D (Halt s) (Halt (s with vs_gas_readings := w))
Proof
  simp[dead_result_rel_def, accounts_agree_except_def,
       transient_agree_except_def, imms_agree_except_def,
       storage_agree_except_def, word_agree_except_def,
       vfmStateTheory.account_state_component_equality] >>
  irule EVERY2_refl >>
  simp[request_agree_except_def, accounts_agree_except_def,
       transient_agree_except_def, storage_agree_except_def,
       word_agree_except_def, vfmStateTheory.account_state_component_equality,
       extCallOracleTheory.call_request_component_equality]
QED

Theorem dead_result_rel_gas_halt:
  gas_variant a c /\ gas_variant b c ==> dead_result_rel D (Halt a) (Halt b)
Proof
  rw[gas_variant_def] >>
  `b = a with vs_gas_readings := b.vs_gas_readings` by
    fs[venom_state_component_equality] >>
  pop_assum SUBST1_TAC >> simp[dead_result_rel_halt_readings]
QED

Theorem gas_dft_dead_result:
  gas_res_rel r e /\ dft_res_rel e e' /\ gas_res_rel r' e' /\
  terminates r /\ (!v t. r <> IntRet v t) /\ (!t. r <> OK t) ==>
  dead_result_rel D r r'
Proof
  Cases_on `r` >> Cases_on `e` >>
  simp[gas_res_rel_def, terminates_def, dft_res_rel_def] >>
  rpt strip_tac >> gvs[] >>
  Cases_on `r'` >> gvs[gas_res_rel_def]
  >~ [`dead_result_rel _ (Halt _) (Halt _)`]
  >- metis_tac[dead_result_rel_gas_halt] >>
  gvs[dead_result_rel_def]
QED

Theorem o1_ctx_shape_wf_functions:
  o1_ctx_shape C ==> EVERY wf_function C.ctx_functions
Proof
  rw[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM]
QED

(* dft_fn keeps wf_function on o1-shaped functions (dft_fn_wf_function). *)
Theorem dft_ctx_wf_functions:
  o1_ctx_shape C /\ C'.ctx_functions = MAP dft_fn C.ctx_functions ==>
  EVERY wf_function C'.ctx_functions
Proof
  rw[EVERY_MEM, MEM_MAP] >> irule dftLiftingTheory.dft_fn_wf_function >>
  gvs[o1_ctx_shape_def, EVERY_MEM] >> first_x_assum drule >>
  simp[o1_fn_shape_def, fn_shape_ok_def, EVERY_MEM]
QED

(* Replay the target list's oracle in source order, with both reachability lifts. *)
Theorem dft_ctx_gas_replay_witness:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  o1_ctx_shape C ==>
  ?orc rds. FINITE {e | orc e <> 0w} /\
    (!fuel. gas_res_rel (run_context fuel C' s) (ev_context orc fuel C' s)) /\
    (!fn inst t. raw_reachable s C' fn inst t ==>
      ?p d. ev_reachable orc s C' p d fn inst
        (t with vs_gas_readings := s.vs_gas_readings) /\
        gas_ahead_agree orc p d fn t) /\
    (!fuel. gas_res_rel (run_context fuel C (s with vs_gas_readings := rds))
      (ev_context orc fuel C s)) /\
    (!p d fn inst t. ev_reachable orc s C p d fn inst t ==>
      ?ws. raw_reachable (s with vs_gas_readings := rds) C fn inst
        (t with vs_gas_readings := ws))
Proof
  strip_tac >>
  `C'.ctx_functions = MAP dft_fn C.ctx_functions` by
    metis_tac[dft_ctx_functions_map] >>
  drule dft_ctx_block_ids_distinct >> strip_tac >>
  drule_all o1_ctx_shape_wf_functions >> strip_tac >>
  drule_all dft_ctx_wf_functions >> strip_tac >>
  mp_tac (Q.INST [`ctx` |-> `C'`, `s` |-> `s`] gas_oracle_from_list) >>
  (impl_tac >- simp[]) >> strip_tac >>
  mp_tac (Q.INST [`ctx` |-> `C`, `s` |-> `s`] gas_oracle_to_list) >>
  (impl_tac >- simp[]) >> strip_tac >>
  rename1 `run_context _ C (s with vs_gas_readings := rds)` >>
  qexistsl [`orc`, `rds`] >> asm_rewrite_tac[]
QED

Theorem gas_res_rel_terminates:
  gas_res_rel r e /\ terminates r ==> terminates e
Proof
  Cases_on `r` >> Cases_on `e` >> simp[gas_res_rel_def, terminates_def]
QED

Theorem static_mem_ok_gas_readings[simp]:
  static_mem_ok eom ctx fn inst (t with vs_gas_readings := ws) <=>
  static_mem_ok eom ctx fn inst t
Proof
  `inst_mem_ranges inst (t with vs_gas_readings := ws) = inst_mem_ranges inst t` by
    (irule supply_inst_mem_ranges_cong >> simp[]) >>
  simp[static_mem_ok_def, unitTransformDefsTheory.dalloca_no_wrap_def, in_revert_forward_def,
       decode_read_at_gas_readings]
QED

Theorem lowered_mem_fact_gas_readings[simp]:
  lowered_mem_fact eom ctx fn inst (t with vs_gas_readings := ws) <=>
  lowered_mem_fact eom ctx fn inst t
Proof
  `inst_mem_ranges inst (t with vs_gas_readings := ws) = inst_mem_ranges inst t` by
    (irule supply_inst_mem_ranges_cong >> simp[]) >>
  simp[lowered_mem_fact_def, lowered_mem_ok_def, in_revert_forward_def,
       decode_read_at_gas_readings]
QED

Triviality dft_source_create_stop:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_run_state_ok s /\
  (!p d fn inst u. ev_reachable orc s C p d fn inst u ==>
     lowered_mem_fact eom C fn inst u) /\
  ev_reachable orc s C' p d fn' inst t /\ ~lowered_mem_fact eom C' fn' inst t ==>
  ?fn p d x st. ev_reachable orc s C p d fn x st /\
    MEM x.inst_opcode [CREATE; CREATE2] /\
    step_inst_base x st = Abort ExHalt_abort (halt_state (set_returndata [] st))
Proof
  strip_tac >>
  drule_all dftCreateHaltCoreTheory.halt_bad_fact_is_observation >> strip_tac >>
  Cases_on `inst.inst_opcode = DRET`
  >- (drule_all dftGasInvTerminalReachTheory.inv_reachable_dret_exact >> strip_tac >>
      `active_inst fn inst t /\ active_inst fn' inst t` by
        metis_tac[Once ev_reachable_cases] >>
      `lowered_mem_fact eom C fn inst t` by metis_tac[] >>
      `~decode_read_at fn inst t` by
        (strip_tac >> drule decodeAbortDefsTheory.decode_read_at_opcode >> simp[]) >>
      metis_tac[dftCreateHaltCoreTheory.halt_observation_paired_fact]) >>
  drule_all inv_reachable_memory_observation_decode_or_create_halt >>
  disch_then (qx_choosel_then [`fn`,`bb`,`bb'`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `(?sS. ev_reachable _ _ _ _ _ _ _ _ /\ _) \/ _`
    (DISJ_CASES_THEN2
       (qx_choose_then `sS` (map_every assume_tac o CONJUNCTS))
       (qx_choosel_then [`create`,`sH`,`m`] (map_every assume_tac o CONJUNCTS)))
  >- (`active_inst fn inst sS /\ active_inst fn' inst t` by
        metis_tac[Once ev_reachable_cases] >>
      `inst_mem_ranges inst sS = inst_mem_ranges inst t` by
        metis_tac[dftGasInvMemoryRangesTheory.inv_non_dret_ranges_cong] >>
      `lowered_mem_fact eom C fn inst sS` by metis_tac[] >>
      metis_tac[dftCreateHaltCoreTheory.halt_observation_paired_fact]) >>
  qexistsl_tac [`fn`,`p`,`d`,`create`,`sH`] >>
  `create.inst_opcode <> GAS /\ create.inst_opcode <> INVOKE` by fs[MEM] >>
  fs[dftGasSimLocalBoundaryTheory.ev_step_ordinary, step_inst_non_invoke]
QED

Overload oversized_create_abort[local] = ``createSizeExit$oversized_create_abort``
Overload create_halt_exempt[local] = ``createHaltDefs$create_halt_exempt``

Triviality dft_create_abort_cause:
  MEM fn C.ctx_functions /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME x /\
  MEM x.inst_opcode [CREATE; CREATE2] /\ ~s.vs_call_ctx.cc_static /\
  step_inst_base x s = Abort ExHalt_abort (halt_state (set_returndata [] s)) /\
  gas_variant u (halt_state (set_returndata [] s)) ==>
  oversized_create_abort C (Abort ExHalt_abort u) \/
  u.vs_outcomes = [] /\ ~u.vs_call_ctx.cc_static /\
  ?fn bb inst. MEM fn C.ctx_functions /\
    lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb u.vs_inst_idx = SOME inst /\
    MEM inst.inst_opcode [CREATE; CREATE2]
Proof
  strip_tac >>
  `u = (halt_state (set_returndata [] s)) with vs_gas_readings := u.vs_gas_readings` by
    fs[gas_variant_def, venom_state_component_equality] >>
  `step_inst 0 C x s = Abort ExHalt_abort (halt_state (set_returndata [] s))` by
    (`x.inst_opcode <> INVOKE` by fs[MEM] >> simp[step_inst_non_invoke]) >>
  `u.vs_outcomes = s.vs_outcomes /\ u.vs_call_ctx = s.vs_call_ctx /\
    u.vs_current_bb = s.vs_current_bb /\ u.vs_inst_idx = s.vs_inst_idx /\
    !op. eval_operand op u = eval_operand op s` by
    (qpat_assum `u = _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[halt_state_def, set_returndata_def] >>
     Cases >> simp[halt_state_def, set_returndata_def, eval_operand_def, lookup_var_def]) >>
  Cases_on `s.vs_outcomes = []`
  >- (DISJ2_TAC >> simp[] >> qexistsl_tac [`fn`,`bb`,`x`] >> fs[MEM]) >>
  DISJ1_TAC >>
  Cases_on `x.inst_opcode = CREATE`
  >- (drule_all genBlockSimTheory.step_inst_create_abort >> strip_tac >>
      simp[createSizeExitTheory.oversized_create_abort_def] >>
      qexistsl_tac [`fn`,`bb`,`x`,`val_op`,`off_op`,`sz_op`,`Lit 0w`,`sz`] >> fs[]) >>
  `x.inst_opcode = CREATE2` by fs[MEM] >>
  drule_all genBlockSimTheory.step_inst_create2_abort >> strip_tac >>
  simp[createSizeExitTheory.oversized_create_abort_def] >>
  qexistsl_tac [`fn`,`bb`,`x`,`val_op`,`off_op`,`sz_op`,`salt_op`,`sz`] >> fs[]
QED

Theorem dft_replay_source_create_halt:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C vs'.vs_labels /\ o1_run_state_ok vs' /\
  (!p d fn inst u. ev_reachable orc vs' C p d fn inst u ==>
     lowered_mem_fact eom C fn inst u) /\
  ev_reachable orc vs' C' p d targetFn inst t /\ ~lowered_mem_fact eom C' targetFn inst t /\
  (!fuel. gas_res_rel (run_context fuel C (vs' with vs_gas_readings := rds))
                     (ev_context orc fuel C vs')) ==>
  !n. terminates (run_context n C (vs' with vs_gas_readings := rds)) ==>
    ?u. run_context n C (vs' with vs_gas_readings := rds) = Abort ExHalt_abort u /\
      (oversized_create_abort C (Abort ExHalt_abort u) \/
       u.vs_outcomes = [] /\ ~u.vs_call_ctx.cc_static /\
       ?fn bb inst. MEM fn C.ctx_functions /\
         lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
         get_instruction bb u.vs_inst_idx = SOME inst /\
         MEM inst.inst_opcode [CREATE; CREATE2])
Proof
  strip_tac >>
  drule_all dft_source_create_stop >>
  disch_then (qx_choosel_then [`f`,`p0`,`d0`,`create`,`st`] strip_assume_tac) >>
  `EVERY wf_function C.ctx_functions` by metis_tac[o1_ctx_shape_wf_functions] >>
  `create.inst_opcode <> GAS` by fs[MEM] >>
  `create.inst_opcode <> INVOKE` by fs[MEM] >>
  `!fuel. terminates (ev_context orc fuel C vs') ==>
    ev_context orc fuel C vs' = Abort ExHalt_abort (halt_state (set_returndata [] st))` by
    (mp_tac (Q.INST [`ctx` |-> `C`, `s` |-> `vs'`, `fn` |-> `f`, `p` |-> `p0`,
       `d` |-> `d0`, `inst` |-> `create`, `t` |-> `st`, `a` |-> `ExHalt_abort`,
       `u` |-> `halt_state (set_returndata [] st)`] dftGasToListAbortTheory.ev_reachable_primitive_abort) >>
     simp[]) >>
  `MEM f C.ctx_functions` by metis_tac[dftGasToListReachBoundaryTheory.ev_reachable_function_member] >>
  `~st.vs_call_ctx.cc_static` by
    (fs[o1_run_state_ok_def] >> metis_tac[dftGasInvOracleFrameTheory.inv_ev_reachable_nonstatic]) >>
  `active_inst f create st` by metis_tac[Once ev_reachable_cases] >>
  `wf_function f` by metis_tac[EVERY_MEM] >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  drule_all dftGasToListReachBoundaryTheory.active_inst_lookup_distinct >> strip_tac >>
  gen_tac >> strip_tac >>
  `terminates (ev_context orc n C vs')` by metis_tac[gas_res_rel_terminates] >>
  qpat_x_assum `!n. terminates (ev_context _ n _ _) ==> _` (qspec_then `n` mp_tac) >>
  simp[] >> strip_tac >>
  qpat_x_assum `!fuel. gas_res_rel (run_context fuel C _) _` (qspec_then `n` mp_tac) >>
  simp[gas_res_rel_abort] >> disch_then (qx_choose_then `u` strip_assume_tac) >>
  qexists_tac `u` >> simp[] >>
  mp_tac (Q.INST [`fn` |-> `f`, `s` |-> `st`, `x` |-> `create`] dft_create_abort_cause) >>
  simp[MEM]
QED

Theorem dft_create_exempt_unpad:
  gas_ahead_agree (orc : (num # num) list # num # num -> 256 word) p d fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  create_halt_exempt (lowered_mem_fact eom C) fn
    (s with vs_gas_readings := s.vs_gas_readings ++ gas_pad orc p d bb s) ==>
  create_halt_exempt (lowered_mem_fact eom C) fn s
Proof
  strip_tac >> drule_all dftGasPadZerosTheory.gas_pad_zeros >> strip_tac >>
  fs[createHaltDefsTheory.create_halt_exempt_def] >>
  qexists_tac `j` >>
  irule createHaltZeroUnpadTheory.create_halt_run_zero_unpad >> conj_tac >- simp[] >>
  qexists_tac `LENGTH (dftGasAheadDefs$gas_pad orc p d bb s)` >>
  qpat_assum `dftGasAheadDefs$gas_pad orc p d bb s = _` (fn pad =>
    qpat_assum `createHaltDefs$create_halt_run _ _ _ _ _ _`
      (ACCEPT_TAC o PURE_ONCE_REWRITE_RULE [pad]))
QED

(* Revert bytes are a separate observation from dft_res_rel.  First
   preserve them under scheduling, then under context transport, and
   finally compose the two observations by induction on fuel. *)

Theorem ev_suffix_swap_revert_payload:
  dft_gas_swap_pair x y /\ inst_wf x /\ inst_wf y /\
  ~(x.inst_outputs = [] /\ read_effects x.inst_opcode = empty_effects /\
    write_effects x.inst_opcode = empty_effects) /\
  (y.inst_opcode <> INVOKE /\ (s.vs_call_ctx.cc_static \/ y.inst_opcode <> CODECOPY) ==>
   !op. MEM op y.inst_operands ==> ?v. eval_operand op s = SOME v) /\
  ev_suffix orc p d fuel C (x::y::tail) s = Abort Revert_abort t ==>
  ?u. ev_suffix orc p d fuel C (y::x::tail) s = Abort Revert_abort u /\
      u.vs_returndata = t.vs_returndata
Proof
  strip_tac >>
  `~is_terminator x.inst_opcode /\ ~is_terminator y.inst_opcode` by
    gvs[dft_gas_swap_pair_def] >>
  `dft_gas_swap_pair y x` by metis_tac[dft_gas_swap_pair_sym] >>
  Cases_on `ev_step orc p d fuel C x s`
  >- (rename1 `ev_step orc p d fuel C x s = OK sx` >>
      Cases_on `ev_step orc p d fuel C y (sx with vs_inst_idx := SUC s.vs_inst_idx)`
      >- (drule_all dftGasSimSwapTheory.ev_suffix_pair_success >>
          disch_then (qspec_then `tail` assume_tac) >> metis_tac[])
      >- gvs[dftGasSimBoundaryTheory.ev_suffix_def]
      >- (gvs[dftGasSimBoundaryTheory.ev_suffix_def] >>
          Cases_on `y.inst_opcode = INVOKE`
          >- (`ev_step orc p d fuel C y sx = Abort Revert_abort t` by
                (qpat_x_assum `ev_step _ _ _ _ _ y (_ with vs_inst_idx := _) = _` mp_tac >>
                 simp[dftGasSimInvokeFrameTheory.ev_step_invoke_inst_idx] >>
                 Cases_on `ev_step orc p d fuel C y sx` >> simp[]) >>
              `ev_step orc p d fuel C y s = Abort Revert_abort t` by
                metis_tac[dftGasSimSwapStopTheory.ev_invoke_partner_stopping, exec_result_distinct] >> simp[]) >>
          `t.vs_returndata = []` by metis_tac[dftGasSimLocalBoundaryTheory.ev_step_noninvoke_abort_empty] >>
          `?u. ev_step orc p d fuel C y sx = Abort Revert_abort u` by
            metis_tac[dftGasSimLocalBoundaryTheory.ev_step_nonterminator_abort_idx_iff] >>
          `?u. ev_step orc p d fuel C y s = Abort Revert_abort u` by
            metis_tac[dftGasSimSwapStopTheory.ev_pair_abort_iff] >>
          simp[] >> metis_tac[dftGasSimLocalBoundaryTheory.ev_step_noninvoke_abort_empty])
      >- metis_tac[dftGasSimLocalBoundaryTheory.ev_step_nonterminator_no_intret] >>
      gvs[dftGasSimBoundaryTheory.ev_suffix_def])
  >- gvs[dftGasSimBoundaryTheory.ev_suffix_def]
  >- (gvs[dftGasSimBoundaryTheory.ev_suffix_def] >>
      `?u. ev_suffix orc p d fuel C (y::x::tail) s = Abort Revert_abort u` by
        (Cases_on `s.vs_call_ctx.cc_static`
         >- (drule_at (Pat `ev_step _ _ _ _ _ _ _ = _`)
               (Q.INST [`y` |-> `y`, `tail` |-> `tail`] ev_suffix_first_abort_static) >>
             simp[] >> metis_tac[])
         >- (drule_at (Pat `ev_step _ _ _ _ _ _ _ = _`)
               (Q.INST [`y` |-> `y`, `tail` |-> `tail`]
                 dftGasSimSwapStopTheory.ev_suffix_first_abort) >>
             simp[] >> metis_tac[])) >>
      fs[dftGasSimBoundaryTheory.ev_suffix_def] >>
      Cases_on `x.inst_opcode = INVOKE`
      >- (Cases_on `ev_step orc p d fuel C y s` >> gvs[]
          >- (rename1 `ev_step orc p d fuel C y s = OK sy` >>
              `ev_step orc p d fuel C x sy = Abort Revert_abort t` by
                metis_tac[dftGasSimSwapStopTheory.ev_invoke_partner_stopping, exec_result_distinct] >>
              `ev_step orc p d fuel C x
                 (sy with vs_inst_idx := SUC s.vs_inst_idx) = Abort Revert_abort t` by
                metis_tac[dftGasSimInvokeFrameTheory.ev_step_invoke_inst_idx_non_ok,
                          exec_result_distinct] >> gvs[]) >>
          metis_tac[dftGasSimSwapStopTheory.ev_invoke_partner_no_abort]) >>
      `t.vs_returndata = []` by metis_tac[dftGasSimLocalBoundaryTheory.ev_step_noninvoke_abort_empty] >>
      `y.inst_opcode <> INVOKE` by metis_tac[dftGasSimSwapStopTheory.ev_invoke_partner_no_abort] >>
      Cases_on `ev_step orc p d fuel C y s` >> gvs[]
      >- (rename1 `ev_step orc p d fuel C y s = OK sy` >>
          Cases_on `ev_step orc p d fuel C x
            (sy with vs_inst_idx := SUC s.vs_inst_idx)` >> gvs[]
          >- metis_tac[dftGasSimSwapTheory.ev_indexed_pair_success, exec_result_distinct] >>
          metis_tac[dftGasSimLocalBoundaryTheory.ev_step_noninvoke_abort_empty]) >>
      metis_tac[dftGasSimLocalBoundaryTheory.ev_step_noninvoke_abort_empty])
  >- metis_tac[dftGasSimLocalBoundaryTheory.ev_step_nonterminator_no_intret] >>
  gvs[dftGasSimBoundaryTheory.ev_suffix_def]
QED

Theorem ev_suffix_cons_revert_payload:
  (!u t. ev_step orc p d fuel C h s = OK u /\
    ev_suffix orc p d fuel C xs (u with vs_inst_idx := SUC s.vs_inst_idx) =
      Abort Revert_abort t ==>
    ?v. ev_suffix orc p d fuel C ys (u with vs_inst_idx := SUC s.vs_inst_idx) =
      Abort Revert_abort v /\ v.vs_returndata = t.vs_returndata) /\
  ev_suffix orc p d fuel C (h::xs) s = Abort Revert_abort t ==>
  ?v. ev_suffix orc p d fuel C (h::ys) s = Abort Revert_abort v /\
      v.vs_returndata = t.vs_returndata
Proof
  strip_tac >> Cases_on `ev_step orc p d fuel C h s` >>
  gvs[dftGasSimBoundaryTheory.ev_suffix_def] >> Cases_on `is_terminator h.inst_opcode` >> gvs[] >>
  Cases_on `v.vs_halted` >> gvs[] >> metis_tac[]
QED

Theorem ev_extract_head_revert_payload:
  !pre s t.
  wf_ssa fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  EVERY inst_wf bb.bb_instructions /\
  EVERY (\i. ~is_alloca_op i.inst_opcode) bb.bb_instructions /\
  dft_remaining_inv fn bb (pre ++ y::post) s /\
  (s.vs_call_ctx.cc_static ==> !i l. MEM i bb.bb_instructions /\
    i.inst_opcode = CODECOPY /\ MEM (Label l) i.inst_operands ==>
    l IN FDOM s.vs_labels) /\
  EVERY (\x. MEM x bb.bb_instructions /\ MEM y bb.bb_instructions /\
    ~is_pseudo x.inst_opcode /\ ~is_pseudo y.inst_opcode /\
    id_before (MAP (\i. i.inst_id) bb.bb_instructions) x.inst_id y.inst_id /\
    ~dft_must_order x y /\ dft_abort_compatible x.inst_opcode y.inst_opcode) pre /\
  ev_suffix orc p d fuel C (pre ++ y::post) s = Abort Revert_abort t ==>
  ?u. ev_suffix orc p d fuel C (y::(pre ++ post)) s = Abort Revert_abort u /\
      u.vs_returndata = t.vs_returndata
Proof
  Induct >- simp[] >> rpt gen_tac >> strip_tac >>
  `dft_gas_swap_pair h y /\ inst_wf h /\ inst_wf y /\
   ~(h.inst_outputs = [] /\ read_effects h.inst_opcode = empty_effects /\
     write_effects h.inst_opcode = empty_effects)` by
    (irule dft_crossing_swap_pair >> fs[] >> metis_tac[]) >>
  `(!v. MEM (Var v) y.inst_operands ==> v IN FDOM s.vs_vars) /\
   (y.inst_opcode <> INVOKE /\ y.inst_opcode <> CODECOPY ==>
    !l. MEM (Label l) y.inst_operands ==> l IN FDOM s.vs_labels)` by
    (irule dft_remaining_inv_ready >> qexistsl_tac [`bb`, `fn`, `post`, `h::pre`] >>
     simp[] >> fs[EVERY_MEM] >> metis_tac[]) >>
  `?u. ev_suffix orc p d fuel C (h::y::(pre ++ post)) s = Abort Revert_abort u /\
       u.vs_returndata = t.vs_returndata` by
    (irule ev_suffix_cons_revert_payload >>
     qexists_tac `pre ++ y::post` >> fs[APPEND] >> rpt strip_tac >>
     `~is_terminator h.inst_opcode` by gvs[dft_gas_swap_pair_def] >>
     `u.vs_call_ctx = s.vs_call_ctx /\ u.vs_labels = s.vs_labels` by
       (drule ev_step_labels >> drule dftGasSimInvariantTheory.ev_step_call_ctx >> simp[]) >>
     `dft_remaining_inv fn bb (pre ++ y::post)
       (u with vs_inst_idx := SUC s.vs_inst_idx)` by
       (drule_at (Pat `ev_step _ _ _ _ _ _ _ = OK _`) dftGasSimInvariantTheory.ev_remaining_inv_step >>
        disch_then (qspecl_then [`[]`, `pre ++ y::post`] mp_tac) >> simp[] >>
        disch_then (qspecl_then [`fn`, `bb`] mp_tac) >> fs[APPEND]) >>
     first_x_assum irule >> fs[] >> first_assum ACCEPT_TAC) >>
  qpat_assum `u.vs_returndata = t.vs_returndata` (SUBST1_TAC o SYM) >>
  pure_rewrite_tac[APPEND] >> irule ev_suffix_swap_revert_payload >>
  fs[] >> rpt strip_tac >> irule dft_swap_operand_defined >>
  simp[] >> Cases_on `y.inst_opcode = CODECOPY` >> gvs[] >> metis_tac[]
QED

Theorem ev_head_bubbles_revert_payload:
  !todo scheduled.
  dft_head_bubbles
    (\x y. MEM x bb.bb_instructions /\ MEM y bb.bb_instructions /\
      ~is_pseudo x.inst_opcode /\ ~is_pseudo y.inst_opcode /\
      id_before (MAP (\i. i.inst_id) bb.bb_instructions) x.inst_id y.inst_id /\
      ~dft_must_order x y /\ dft_abort_compatible x.inst_opcode y.inst_opcode)
    todo scheduled ==>
  !s t. wf_ssa fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
    EVERY inst_wf bb.bb_instructions /\
    EVERY (\i. ~is_alloca_op i.inst_opcode) bb.bb_instructions /\
    dft_remaining_inv fn bb todo s /\
    (s.vs_call_ctx.cc_static ==> !i l. MEM i bb.bb_instructions /\
      i.inst_opcode = CODECOPY /\ MEM (Label l) i.inst_operands ==>
      l IN FDOM s.vs_labels) /\
    ev_suffix orc p d fuel C todo s = Abort Revert_abort t ==>
    ?u. ev_suffix orc p d fuel C scheduled s = Abort Revert_abort u /\
        u.vs_returndata = t.vs_returndata
Proof
  ho_match_mp_tac dft_head_bubbles_ind >> conj_tac
  >- simp[] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `ev_suffix orc p d fuel C (y::rest) s` >>
  Cases_on `is_terminator y.inst_opcode`
  >- (`pre = []` by (Cases_on `pre` >> fs[dft_must_order_def]) >> gvs[] >>
      `post = []` by metis_tac[dft_remaining_inv_terminal] >> gvs[] >>
      gvs[dftGasSimBoundaryTheory.ev_suffix_def] >> metis_tac[]) >>
  `?u. ev_suffix orc p d fuel C (y::(pre ++ post)) s = Abort Revert_abort u /\
       u.vs_returndata = t.vs_returndata` by
    (irule ev_extract_head_revert_payload >> metis_tac[]) >>
  qpat_assum `u.vs_returndata = t.vs_returndata` (SUBST1_TAC o SYM) >>
  irule ev_suffix_cons_revert_payload >>
  qexists_tac `pre ++ post` >> simp[] >> rpt strip_tac >>
  `u'.vs_call_ctx = s.vs_call_ctx /\ u'.vs_labels = s.vs_labels` by
    (drule ev_step_labels >> drule dftGasSimInvariantTheory.ev_step_call_ctx >> simp[]) >>
  `dft_remaining_inv fn bb (pre ++ post)
    (u' with vs_inst_idx := SUC s.vs_inst_idx)` by
    (drule_at (Pat `ev_step _ _ _ _ _ _ _ = OK _`) dftGasSimInvariantTheory.ev_remaining_inv_step >>
     disch_then (qspecl_then [`pre`, `post`, `fn`, `bb`] mp_tac) >> simp[]) >>
  first_x_assum irule >> simp[] >> first_assum ACCEPT_TAC
QED

Theorem dft_exec_prefix_revert_payload:
  EVERY (\i. ~is_terminator i.inst_opcode) pre /\
  (!u t. FOLDR (dft_exec_cons fuel C) OK pre s = OK u /\
    k u = Abort Revert_abort t ==>
    ?v. k' u = Abort Revert_abort v /\ v.vs_returndata = t.vs_returndata) /\
  FOLDR (dft_exec_cons fuel C) k pre s = Abort Revert_abort t ==>
  ?v. FOLDR (dft_exec_cons fuel C) k' pre s = Abort Revert_abort v /\
      v.vs_returndata = t.vs_returndata
Proof
  strip_tac >>
  qpat_x_assum `FOLDR _ k _ _ = _` mp_tac >>
  simp[Once dft_exec_prefix_continue] >>
  Cases_on `FOLDR (dft_exec_cons fuel C) OK pre s` >> gvs[] >>
  simp[Once dft_exec_prefix_continue] >> metis_tac[]
QED

Theorem ev_block_schedule_revert_payload:
  wf_ssa fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  EVERY inst_wf bb.bb_instructions /\
  EVERY (\i. ~is_alloca_op i.inst_opcode) bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  dftScheduleOrder$dft_block_rel bb bb' /\ pseudos_prefix bb /\
  bb.bb_label = s.vs_current_bb /\ strict_dom_vars_defined fn s /\
  (s.vs_call_ctx.cc_static ==> !i l. MEM i bb.bb_instructions /\
    i.inst_opcode = CODECOPY /\ MEM (Label l) i.inst_operands ==>
    l IN FDOM s.vs_labels) /\
  (!i l. MEM i bb.bb_instructions /\ ~is_pseudo i.inst_opcode /\
    ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
    i.inst_opcode <> CODECOPY /\ MEM (Label l) i.inst_operands ==>
    l IN FDOM s.vs_labels) /\
  (!x y. MEM x bb.bb_instructions /\ MEM y bb.bb_instructions /\
    ~dft_abort_compatible x.inst_opcode y.inst_opcode /\
    id_before (MAP (\i. i.inst_id) bb.bb_instructions) x.inst_id y.inst_id ==>
    id_before (MAP (\i. i.inst_id) bb'.bb_instructions) x.inst_id y.inst_id) /\
  (case eval_phis s bb.bb_instructions of
     OK u => ev_block orc p d fuel C bb
       (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)
   | Error e => Error e) = Abort Revert_abort t ==>
  ?v. (case eval_phis s bb'.bb_instructions of
     OK u => ev_block orc p d fuel C bb'
       (u with vs_inst_idx := phi_prefix_length bb'.bb_instructions)
   | Error e => Error e) = Abort Revert_abort v /\ v.vs_returndata = t.vs_returndata
Proof
  strip_tac >> drule_all dft_block_head_bubbles >> strip_tac >>
  rename1 `bb'.bb_instructions = FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions ++ scheduled_body` >>
  `bb.bb_instructions = FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions ++
     FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions` by
    (ho_match_mp_tac prefix_filter_partition >> fs[pseudos_prefix_def]) >>
  qmatch_asmsub_abbrev_tac `bb'.bb_instructions = pre ++ scheduled_body` >>
  qabbrev_tac `xs = FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions` >>
  `EVERY (from_block bb.bb_instructions) scheduled_body` by fs[dftScheduleOrderTheory.dft_block_rel_def] >>
  `EVERY (\i. ~is_pseudo i.inst_opcode) scheduled_body` by
    (fs[EVERY_MEM, dftStructuralTheory.from_block_def] >>
     metis_tac[dftStructuralTheory.flip_operands_is_pseudo]) >>
  `EVERY (\i. ~is_pseudo i.inst_opcode) xs /\
   EVERY (\i. is_pseudo i.inst_opcode) pre` by
    simp[Abbr `xs`, Abbr `pre`, EVERY_MEM, MEM_FILTER] >>
  `EVERY (\i. MEM i bb.bb_instructions) norm` by
    (qpat_x_assum `PERM _ norm` (mp_tac o MATCH_MP sortingTheory.PERM_MEM_EQ) >>
     simp[EVERY_MEM, MEM_FILTER] >> metis_tac[]) >>
  `!t. ev_suffix orc p d fuel C norm t = ev_suffix orc p d fuel C scheduled_body t` by
    (gen_tac >> irule dftGasSimScheduleTheory.ev_normalized_suffix_eq >>
     conj_tac >- (qexists_tac `bb.bb_instructions` >> simp[]) >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (DROP (phi_prefix_length pre) pre)` by
    (irule rich_listTheory.EVERY_DROP >> fs[Abbr `pre`, EVERY_MEM, MEM_FILTER] >>
     rpt strip_tac >> Cases_on `i.inst_opcode` >> gvs[is_pseudo_def, is_terminator_def]) >>
  `!b rest. b.bb_instructions = pre ++ rest /\
    EVERY (\i. ~is_pseudo i.inst_opcode) rest ==>
    (case eval_phis s b.bb_instructions of
       OK u => ev_block orc p d fuel C b
         (u with vs_inst_idx := phi_prefix_length b.bb_instructions)
     | Error e => Error e) =
    (case eval_phis s pre of
       OK u => FOLDR (dft_exec_cons fuel C) (ev_suffix orc p d fuel C rest)
         (DROP (phi_prefix_length pre) pre)
         (u with vs_inst_idx := phi_prefix_length pre)
     | Error e => Error e)` by
    (rpt strip_tac >> irule dftGasSimScheduleTheory.ev_block_prefix >> simp[]) >>
  qpat_assum `!b rest. _` (qspecl_then [`bb`, `xs`] mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (fn th => qpat_x_assum `_ = Abort Revert_abort t` mp_tac >>
    rewrite_tac[th] >> disch_tac) >>
  qpat_assum `!b rest. _` (qspecl_then [`bb'`, `scheduled_body`] mp_tac) >>
  (impl_tac >- simp[]) >> disch_then SUBST1_TAC >>
  qspecl_then [`s`, `pre`] strip_assume_tac eval_phis_ok_or_error_defs >>
  qpat_x_assum `_ = Abort Revert_abort t` mp_tac >> simp[] >> disch_tac >>
  irule dft_exec_prefix_revert_payload >> simp[] >>
  qexists_tac `ev_suffix orc p d fuel C xs` >> simp[] >> rpt strip_tac >>
  `u.vs_call_ctx = s.vs_call_ctx /\ u.vs_labels = s.vs_labels` by
    (drule_all dft_prefix_call_ctx >> drule dft_eval_phis_call_ctx >>
     drule_all dftAvailabilityTheory.dft_prefix_frame >>
     drule venomExecPropsTheory.eval_phis_preserves_labels >> simp[]) >>
  `dft_remaining_inv fn bb xs u` by
    (simp[Abbr `xs`] >> irule dft_remaining_inv_initialized >>
     conj_tac >- simp[] >> conj_tac >- simp[] >>
     qexistsl_tac [`C`, `fuel`, `s`, `s'`] >>
     fs[Abbr `pre`] >> metis_tac[]) >>
  metis_tac[ev_head_bubbles_revert_payload]
QED

(* Changing the context can affect a step only at INVOKE. Its Abort case
   returns the callee state directly, without merging it into the caller. *)

Theorem ev_step_context_rel_revert_payload:
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  (!name fn fn' t path depth a.
    lookup_function name C.ctx_functions = SOME fn /\
    lookup_function name C'.ctx_functions = SOME fn' /\
    fn_entry_label fn = SOME t.vs_current_bb /\
    strict_dom_vars_defined fn t /\ ctx_labels_bound C t.vs_labels /\
    (t.vs_call_ctx.cc_static ==> !f i l. MEM f C.ctx_functions /\
      MEM i (fn_insts f) /\ i.inst_opcode = CODECOPY /\
      MEM (Label l) i.inst_operands ==> l IN FDOM t.vs_labels) /\
    ev_blocks orc path depth fuel C fn t = Abort Revert_abort a ==>
    ?b. ev_blocks orc path depth fuel C' fn' t = Abort Revert_abort b /\
        b.vs_returndata = a.vs_returndata) /\
  ctx_labels_bound C s.vs_labels /\
  (s.vs_call_ctx.cc_static ==> !f i l. MEM f C.ctx_functions /\
    MEM i (fn_insts f) /\ i.inst_opcode = CODECOPY /\
    MEM (Label l) i.inst_operands ==> l IN FDOM s.vs_labels) /\
  ev_step orc p d fuel C i s = Abort Revert_abort a ==>
  ?b. ev_step orc p d fuel C' i s = Abort Revert_abort b /\
      b.vs_returndata = a.vs_returndata
Proof
  strip_tac >>
  qpat_x_assum `ev_step orc p d fuel C i s = _` mp_tac >>
  Cases_on `i.inst_opcode = INVOKE` >-
    (simp[Ntimes ev_step_def 2] >>
     Cases_on `decode_invoke i` >> simp[] >>
     rename1 `decode_invoke i = SOME pair` >> PairCases_on `pair` >> simp[] >>
     drule dft_fn_rel_lookup_function >> disch_then (qspec_then `pair0` mp_tac) >>
     Cases_on `lookup_function pair0 C.ctx_functions` >>
     Cases_on `lookup_function pair0 C'.ctx_functions` >>
     simp[optionTheory.OPTREL_def] >> strip_tac >> rename1 `dft_fn_rel callee callee'` >>
     `!args. setup_callee callee' args s = setup_callee callee args s` by
       metis_tac[dft_fn_rel_setup_callee] >>
     simp[] >> Cases_on `eval_operands pair1 s` >> simp[] >>
     rename1 `eval_operands pair1 s = SOME args` >>
     Cases_on `setup_callee callee args s` >> simp[] >>
     rename1 `setup_callee callee args s = SOME t` >>
     drule calleeTransportTheory.setup_callee_shared_fields >> strip_tac >>
     `fn_entry_label callee = SOME t.vs_current_bb /\
      strict_dom_vars_defined callee t /\ ctx_labels_bound C t.vs_labels` by
       metis_tac[dft_setup_callee_entry, dftGasSimInvariantTheory.ev_setup_callee_dominators] >>
     Cases_on `ev_blocks orc ((d,i.inst_id)::p) d fuel C callee t` >>
     simp[AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
     qpat_assum `!name fn fn' t path depth a. _`
       (qspecl_then [`pair0`, `callee`, `callee'`, `t`, `(d,i.inst_id)::p`, `d`, `a`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  simp[ev_step_def] >> metis_tac[]
QED

Theorem ev_suffix_context_rel_revert_payload:
  (!i t. ctx_labels_bound C t.vs_labels /\
    (t.vs_call_ctx.cc_static ==> !f i l. MEM f C.ctx_functions /\
      MEM i (fn_insts f) /\ i.inst_opcode = CODECOPY /\
      MEM (Label l) i.inst_operands ==> l IN FDOM t.vs_labels) /\
    terminates (ev_step orc p d fuel C i t) ==>
    dft_res_rel (ev_step orc p d fuel C i t) (ev_step orc p d fuel C' i t) /\
    (!a. ev_step orc p d fuel C i t = Abort Revert_abort a ==>
         ?b. ev_step orc p d fuel C' i t = Abort Revert_abort b /\
             b.vs_returndata = a.vs_returndata)) ==>
  !xs s. ctx_labels_bound C s.vs_labels /\
  (s.vs_call_ctx.cc_static ==> !f i l. MEM f C.ctx_functions /\
    MEM i (fn_insts f) /\ i.inst_opcode = CODECOPY /\
    MEM (Label l) i.inst_operands ==> l IN FDOM s.vs_labels) /\
    terminates (ev_suffix orc p d fuel C xs s) ==>
  dft_res_rel (ev_suffix orc p d fuel C xs s)
              (ev_suffix orc p d fuel C' xs s) /\
  (!a. ev_suffix orc p d fuel C xs s = Abort Revert_abort a ==>
       ?b. ev_suffix orc p d fuel C' xs s = Abort Revert_abort b /\
           b.vs_returndata = a.vs_returndata)
Proof
  strip_tac >> Induct >- simp[dftGasSimBoundaryTheory.ev_suffix_def] >>
  rpt gen_tac >> strip_tac >>
  `terminates (ev_step orc p d fuel C h s)` by
    (qpat_x_assum `terminates (ev_suffix _ _ _ _ _ _ _)` mp_tac >>
     simp[Once dftGasSimBoundaryTheory.ev_suffix_def] >>
     Cases_on `ev_step orc p d fuel C h s` >> simp[terminates_def]) >>
  `dft_res_rel (ev_step orc p d fuel C h s) (ev_step orc p d fuel C' h s) /\
   (!a. ev_step orc p d fuel C h s = Abort Revert_abort a ==>
        ?b. ev_step orc p d fuel C' h s = Abort Revert_abort b /\
            b.vs_returndata = a.vs_returndata)` by
    (qpat_assum `!i t. _` (qspecl_then [`h`, `s`] mp_tac) >> simp[] >> metis_tac[]) >>
  Cases_on `ev_step orc p d fuel C h s` >>
  Cases_on `ev_step orc p d fuel C' h s` >>
  gvs[dft_res_rel_def] >> simp[dftGasSimBoundaryTheory.ev_suffix_def, dft_res_rel_def] >>
  Cases_on `is_terminator h.inst_opcode`
  >- (Cases_on `v.vs_halted` >> simp[]) >>
  simp[] >> first_x_assum irule >>
  simp[] >> drule_then assume_tac ev_step_labels >>
  drule_then assume_tac dftGasSimInvariantTheory.ev_step_call_ctx >>
  gvs[Once dftGasSimBoundaryTheory.ev_suffix_def] >> first_assum ACCEPT_TAC
QED

Theorem ev_block_context_rel_revert_payload:
  (!i t. ctx_labels_bound C t.vs_labels /\
    (t.vs_call_ctx.cc_static ==> !f i l. MEM f C.ctx_functions /\
      MEM i (fn_insts f) /\ i.inst_opcode = CODECOPY /\
      MEM (Label l) i.inst_operands ==> l IN FDOM t.vs_labels) /\
    terminates (ev_step orc p d fuel C i t) ==>
    dft_res_rel (ev_step orc p d fuel C i t) (ev_step orc p d fuel C' i t) /\
    (!a. ev_step orc p d fuel C i t = Abort Revert_abort a ==>
         ?b. ev_step orc p d fuel C' i t = Abort Revert_abort b /\
             b.vs_returndata = a.vs_returndata)) /\
  ctx_labels_bound C s.vs_labels /\
  (s.vs_call_ctx.cc_static ==> !f i l. MEM f C.ctx_functions /\
    MEM i (fn_insts f) /\ i.inst_opcode = CODECOPY /\
    MEM (Label l) i.inst_operands ==> l IN FDOM s.vs_labels) /\
  terminates (ev_block orc p d fuel C bb s) ==>
  dft_res_rel (ev_block orc p d fuel C bb s) (ev_block orc p d fuel C' bb s) /\
  (!a. ev_block orc p d fuel C bb s = Abort Revert_abort a ==>
       ?b. ev_block orc p d fuel C' bb s = Abort Revert_abort b /\
           b.vs_returndata = a.vs_returndata)
Proof
  strip_tac >>
  `!D. ev_block orc p d fuel D bb s =
    ev_suffix orc p d fuel D (DROP s.vs_inst_idx bb.bb_instructions) s` by
    (gen_tac >> sym_tac >> irule dftGasSimBoundaryTheory.ev_suffix_block >> simp[]) >>
  gvs[] >> irule ev_suffix_context_rel_revert_payload >> simp[] >> conj_tac >> first_assum ACCEPT_TAC
QED

Theorem ev_frame_schedule_revert_payload:
  dft_fn_rel fn fn' /\ MEM fn C.ctx_functions /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb fn'.fn_blocks = SOME bb' /\
  strict_dom_vars_defined fn s /\ ctx_labels_bound C s.vs_labels /\
  (s.vs_call_ctx.cc_static ==> !f i l. MEM f C.ctx_functions /\
    MEM i (fn_insts f) /\ i.inst_opcode = CODECOPY /\
    MEM (Label l) i.inst_operands ==> l IN FDOM s.vs_labels) /\
  (case eval_phis s bb.bb_instructions of
     OK u => ev_block orc p d fuel D bb
       (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)
   | Error e => Error e) = Abort Revert_abort a ==>
  ?b. (case eval_phis s bb'.bb_instructions of
     OK u => ev_block orc p d fuel D bb'
       (u with vs_inst_idx := phi_prefix_length bb'.bb_instructions)
   | Error e => Error e) = Abort Revert_abort b /\ b.vs_returndata = a.vs_returndata
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
  drule_all dft_fn_rel_lookup_order >> strip_tac >>
  irule ev_block_schedule_revert_payload >>
  qexistsl_tac [`bb`, `fn`] >>
  gvs[dft_fn_rel_def, fn_inst_wf_def, fn_pseudos_prefix_def] >>
  rpt conj_tac
  >- (rpt strip_tac >> gvs[ctx_labels_bound_def] >>
      metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM])
  >- metis_tac[wf_fn_block_inst_ids_distinct]
  >- (rpt strip_tac >> metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM])
  >- (gvs[EVERY_MEM, unitLabelMapIdentityTheory.fn_insts_MEM] >> metis_tac[]) >>
  gvs[EVERY_MEM, unitLabelMapIdentityTheory.fn_insts_MEM] >> rpt strip_tac >>
  Cases_on `i.inst_opcode` >> gvs[is_alloca_op_def] >> metis_tac[]
QED

Theorem ev_blocks_frame_sim_revert_payload:
  !fuel p d C C' fn fn' s.
    LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
    LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
    o1_ctx_shape C /\ MEM fn C.ctx_functions /\ fn' = dft_fn fn /\
    dft_fn_rel fn fn' /\ strict_dom_vars_defined fn s /\
    fn_reachable fn s.vs_current_bb /\ ctx_labels_bound C s.vs_labels /\
    (s.vs_call_ctx.cc_static ==> !f i l. MEM f C.ctx_functions /\
      MEM i (fn_insts f) /\ i.inst_opcode = CODECOPY /\
      MEM (Label l) i.inst_operands ==> l IN FDOM s.vs_labels) /\
    terminates (ev_blocks orc p d fuel C fn s) ==>
    dft_res_rel (ev_blocks orc p d fuel C fn s)
                (ev_blocks orc p d fuel C' fn' s) /\
    (!a. ev_blocks orc p d fuel C fn s = Abort Revert_abort a ==>
         ?b. ev_blocks orc p d fuel C' fn' s = Abort Revert_abort b /\
             b.vs_returndata = a.vs_returndata)
Proof
  Induct >- simp[Once ev_blocks_def, terminates_def] >>
  rpt gen_tac >> strip_tac >> conj_tac
  >- (Cases_on `s.vs_call_ctx.cc_static`
      >- (irule ev_blocks_frame_sim_ready >> gvs[] >> first_assum ACCEPT_TAC)
      >- (irule dftGasSimFuelTheory.ev_blocks_frame_sim >> simp[])) >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >-
    (qpat_x_assum `terminates _` mp_tac >>
     simp[Once ev_blocks_def, terminates_def]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `OPTREL dftScheduleOrder$dft_block_rel (SOME bb)
      (lookup_block s.vs_current_bb fn'.fn_blocks)` by
    (gvs[dft_fn_rel_def] >> metis_tac[dft_block_rel_lookup_block]) >>
  Cases_on `lookup_block s.vs_current_bb fn'.fn_blocks` >> gvs[optionTheory.OPTREL_def] >>
  rename1 `dftScheduleOrder$dft_block_rel bb bb'` >>
  suspend "callee"
QED

Resume ev_blocks_frame_sim_revert_payload[callee]:
  `!name callee callee' t path depth.
    lookup_function name C.ctx_functions = SOME callee /\
    lookup_function name C'.ctx_functions = SOME callee' /\
    fn_entry_label callee = SOME t.vs_current_bb /\
    strict_dom_vars_defined callee t /\ ctx_labels_bound C t.vs_labels /\
    (t.vs_call_ctx.cc_static ==> !f i l. MEM f C.ctx_functions /\
      MEM i (fn_insts f) /\ i.inst_opcode = CODECOPY /\
      MEM (Label l) i.inst_operands ==> l IN FDOM t.vs_labels) /\
    terminates (ev_blocks orc path depth fuel C callee t) ==>
    dft_res_rel (ev_blocks orc path depth fuel C callee t)
                (ev_blocks orc path depth fuel C' callee' t) /\
    (!a. ev_blocks orc path depth fuel C callee t = Abort Revert_abort a ==>
         ?b. ev_blocks orc path depth fuel C' callee' t = Abort Revert_abort b /\
             b.vs_returndata = a.vs_returndata)` by
    (rpt gen_tac >> strip_tac >>
     `callee' = dft_fn callee` by
       (qpat_assum `LIST_REL (\fn fn'. fn' = dft_fn fn) _ _`
          (mp_tac o MATCH_MP (SRULE[GSYM AND_IMP_INTRO] list_rel_lookup_function)) >>
        (impl_tac >- (simp[] >> gen_tac >> simp[dft_fn_def] >> pairarg_tac >> simp[])) >>
        disch_then (qspec_then `name` mp_tac) >> simp[optionTheory.OPTREL_def]) >>
     `dft_fn_rel callee callee'` by
       (drule dft_fn_rel_lookup_function >>
        disch_then (qspec_then `name` mp_tac) >> simp[optionTheory.OPTREL_def]) >>
     gvs[] >> first_x_assum irule >> simp[fn_reachable_def] >>
     metis_tac[lookup_function_MEM]) >>
  `!i t. ctx_labels_bound C t.vs_labels /\
    (t.vs_call_ctx.cc_static ==> !f i l. MEM f C.ctx_functions /\
      MEM i (fn_insts f) /\ i.inst_opcode = CODECOPY /\
      MEM (Label l) i.inst_operands ==> l IN FDOM t.vs_labels) /\
    terminates (ev_step orc p (SUC d) fuel C i t) ==>
    dft_res_rel (ev_step orc p (SUC d) fuel C i t)
                (ev_step orc p (SUC d) fuel C' i t) /\
    (!a. ev_step orc p (SUC d) fuel C i t = Abort Revert_abort a ==>
         ?b. ev_step orc p (SUC d) fuel C' i t = Abort Revert_abort b /\
             b.vs_returndata = a.vs_returndata)` by
    (rpt gen_tac >> strip_tac >> conj_tac
     >- (Cases_on `t.vs_call_ctx.cc_static`
         >- (irule ev_step_context_rel_ready >> simp[] >> metis_tac[])
         >- (irule dftGasSimTransportTheory.ev_step_context_rel >> simp[] >> metis_tac[])) >>
     rpt strip_tac >> irule ev_step_context_rel_revert_payload >>
     simp[] >> qexists_tac `C` >> asm_rewrite_tac[] >>
     rpt strip_tac >>
     rename1 `ev_blocks orc path depth fuel C callee u = Abort Revert_abort abort_s` >>
     `terminates (ev_blocks orc path depth fuel C callee u)` by simp[terminates_def] >>
     qpat_assum `!name callee callee' t path depth. _` (drule_all_then strip_assume_tac) >>
     simp[]) >>
  qpat_x_assum `!name callee callee' t path depth. _` kall_tac >>
  suspend "entry"
QED

Resume ev_blocks_frame_sim_revert_payload[entry]:
  reverse (qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac
    eval_phis_ok_or_error_defs)
  >- (qpat_x_assum `terminates _` mp_tac >>
      simp[Once ev_blocks_def, terminates_def]) >>
  rename1 `eval_phis s bb.bb_instructions = OK u` >>
  `terminates (ev_block orc p (SUC d) fuel C bb
    (u with vs_inst_idx := phi_prefix_length bb.bb_instructions))` by
    (qpat_x_assum `terminates _` mp_tac >>
     simp[Once ev_blocks_def] >>
     Cases_on `ev_block orc p (SUC d) fuel C bb
       (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
     simp[terminates_def]) >>
  `u.vs_call_ctx = s.vs_call_ctx /\ u.vs_labels = s.vs_labels` by
    (drule venomExecPropsTheory.eval_phis_preserves_labels >>
     drule dft_eval_phis_call_ctx >> simp[]) >>
  `dft_res_rel
     (ev_block orc p (SUC d) fuel C bb
       (u with vs_inst_idx := phi_prefix_length bb.bb_instructions))
     (ev_block orc p (SUC d) fuel C' bb
       (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)) /\
   (!a. ev_block orc p (SUC d) fuel C bb
       (u with vs_inst_idx := phi_prefix_length bb.bb_instructions) = Abort Revert_abort a ==>
     ?b. ev_block orc p (SUC d) fuel C' bb
       (u with vs_inst_idx := phi_prefix_length bb.bb_instructions) = Abort Revert_abort b /\
       b.vs_returndata = a.vs_returndata)` by
    (irule ev_block_context_rel_revert_payload >> gvs[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!i t. _` kall_tac >>
  suspend "continuation"
QED

Resume ev_blocks_frame_sim_revert_payload[continuation]:
  `dft_res_rel
    (case eval_phis s bb.bb_instructions of
       OK v => ev_block orc p (SUC d) fuel C' bb
         (v with vs_inst_idx := phi_prefix_length bb.bb_instructions)
     | Error e => Error e)
    (case eval_phis s bb'.bb_instructions of
       OK v => ev_block orc p (SUC d) fuel C' bb'
         (v with vs_inst_idx := phi_prefix_length bb'.bb_instructions)
     | Error e => Error e)` by
    (Cases_on `s.vs_call_ctx.cc_static`
     >- (irule ev_frame_schedule_ready >> metis_tac[])
     >- (irule dftGasSimFuelTheory.ev_frame_schedule >> metis_tac[])) >>
  gvs[] >>
  qmatch_asmsub_abbrev_tac `dft_res_rel _ scheduled` >>
  `!a. ev_block orc p (SUC d) fuel C' bb
       (u with vs_inst_idx := phi_prefix_length bb.bb_instructions) = Abort Revert_abort a ==>
       ?b. scheduled = Abort Revert_abort b /\ b.vs_returndata = a.vs_returndata` by
    (rpt strip_tac >> simp[Abbr `scheduled`] >>
     irule ev_frame_schedule_revert_payload >>
     qexistsl_tac [`C`, `bb`, `fn`, `dft_fn fn`] >> simp[] >>
     first_assum ACCEPT_TAC) >>
  `ev_blocks orc p d (SUC fuel) C' (dft_fn fn) s =
    case scheduled of
      OK t => if t.vs_halted then Halt t
              else ev_blocks orc p (SUC d) fuel C' (dft_fn fn) t
    | other => other` by
    (simp[Once ev_blocks_def, Abbr `scheduled`] >>
     qspecl_then [`s`, `bb'.bb_instructions`] strip_assume_tac
       eval_phis_ok_or_error_defs >> simp[]) >>
  pop_assum SUBST1_TAC >>
  simp[Once ev_blocks_def] >>
  Cases_on `ev_block orc p (SUC d) fuel C bb
    (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  Cases_on `ev_block orc p (SUC d) fuel C' bb
    (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  Cases_on `scheduled` >> gvs[dft_res_rel_def, terminates_def] >>
  rename1 `ev_block _ _ _ _ C bb _ = OK t` >>
  Cases_on `t.vs_halted` >- simp[] >> simp[] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
  `wf_function fn /\ EVERY inst_wf bb.bb_instructions` by
    (gvs[dft_fn_rel_def, fn_inst_wf_def, EVERY_MEM, unitLabelMapIdentityTheory.fn_insts_MEM] >> metis_tac[]) >>
  `t.vs_call_ctx = s.vs_call_ctx` by
    (drule dftGasSimInvariantTheory.ev_block_call_ctx >> simp[]) >>
  `strict_dom_vars_defined fn t /\ fn_reachable fn t.vs_current_bb /\
   ctx_labels_bound C t.vs_labels /\
   (t.vs_call_ctx.cc_static ==> !f i l. MEM f C.ctx_functions /\
     MEM i (fn_insts f) /\ i.inst_opcode = CODECOPY /\
     MEM (Label l) i.inst_operands ==> l IN FDOM t.vs_labels)` by
    (Cases_on `s.vs_call_ctx.cc_static`
     >- (fs[] >> irule ev_block_entry_frame_inv_ready >> metis_tac[])
     >- (fs[] >> metis_tac[dftGasSimFrameBoundaryTheory.ev_block_entry_frame_inv])) >>
  suspend "recursive_tail"
QED

Resume ev_blocks_frame_sim_revert_payload[recursive_tail]:
  rule_assum_tac (PURE_REWRITE_RULE [GSYM terminates_def]) >>
  `terminates (ev_blocks orc p (SUC d) fuel C fn t)` by
    (qpat_x_assum `terminates (ev_blocks _ _ _ (SUC _) _ _ _)` mp_tac >>
     simp[Once ev_blocks_def]) >>
  first_x_assum (drule_all_then strip_assume_tac) >> simp[]
QED

Finalise ev_blocks_frame_sim_revert_payload

Theorem ev_function_frame_sim_revert_payload:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  o1_ctx_shape C /\ MEM fn C.ctx_functions /\ fn' = dft_fn fn /\
  dft_fn_rel fn fn' /\ ctx_labels_bound C s.vs_labels /\
  (s.vs_call_ctx.cc_static ==> !f i l. MEM f C.ctx_functions /\
    MEM i (fn_insts f) /\ i.inst_opcode = CODECOPY /\
    MEM (Label l) i.inst_operands ==> l IN FDOM s.vs_labels) /\
  terminates (ev_function orc fuel C fn s) ==>
  dft_res_rel (ev_function orc fuel C fn s) (ev_function orc fuel C' fn' s) /\
  (!a. ev_function orc fuel C fn s = Abort Revert_abort a ==>
       ?b. ev_function orc fuel C' fn' s = Abort Revert_abort b /\
           b.vs_returndata = a.vs_returndata)
Proof
  strip_tac >>
  `fn_entry_label fn' = fn_entry_label fn` by metis_tac[dft_fn_rel_entry_label] >>
  Cases_on `fn_entry_label fn` >-
    (qpat_x_assum `terminates _` mp_tac >> simp[ev_function_def, terminates_def]) >>
  rename1 `fn_entry_label fn = SOME lbl` >>
  simp[ev_function_def] >> irule ev_blocks_frame_sim_revert_payload >>
  simp[fn_reachable_def] >>
  qpat_x_assum `terminates _` mp_tac >> simp[ev_function_def] >>
  strip_tac >> conj_tac >- metis_tac[] >>
  gvs[] >> irule venomWfPropsTheory.strict_dom_vars_defined_entry >> simp[]
QED

Theorem dft_ev_context_revert_payload:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\
  (s.vs_call_ctx.cc_static ==> !f i l. MEM f C.ctx_functions /\
    MEM i (fn_insts f) /\ i.inst_opcode = CODECOPY /\
    MEM (Label l) i.inst_operands ==> l IN FDOM s.vs_labels) /\
  ev_context orc fuel C s = Abort Revert_abort a ==>
  ?b. ev_context orc fuel C' s = Abort Revert_abort b /\
      b.vs_returndata = a.vs_returndata
Proof
  strip_tac >> drule dft_ctx_functions_map >> strip_tac >>
  `!f. (dft_fn f).fn_name = f.fn_name` by
    (gen_tac >> simp[dft_fn_def] >> pairarg_tac >> simp[]) >>
  qpat_x_assum `ev_context _ _ _ _ = _` mp_tac >> simp[ev_context_def] >>
  Cases_on `C.ctx_entry` >> simp[] >>
  rename1 `lookup_function nm C.ctx_functions` >>
  Cases_on `lookup_function nm C.ctx_functions` >> simp[lookup_function_map] >>
  rename1 `lookup_function nm C.ctx_functions = SOME fn` >>
  strip_tac >> drule lookup_function_MEM >> strip_tac >>
  `dft_fn_rel fn (dft_fn fn)` by
    (qpat_x_assum `LIST_REL dft_fn_rel _ _` mp_tac >>
     simp[LIST_REL_EL_EQN, EL_MAP] >> metis_tac[MEM_EL]) >>
  `terminates (ev_function orc fuel C fn (s with vs_prev_bb := NONE))` by
    simp[terminates_def] >>
  drule_at (Pat `terminates _`) ev_function_frame_sim_revert_payload >>
  disch_then (qspec_then `dft_fn fn` mp_tac) >>
  simp[] >> metis_tac[]
QED

(* The witness vs holds the readings C' consumes from vs', reordered to
   the order C reads them in.  Through the oracle semantics
   (dftGasOracleDefs): gas_oracle_from_list turns the run of C' from vs'
   into an oracle run, gas_oracle_to_list turns the oracle run of C into a
   list run from vs' with readings W, and the two oracle runs agree
   (dft_ev_context_sim) and carry the memory fact (dft_ev_lowered_inv); vs
   is vs' with readings W and fuel' is fuel.  The entry function returns
   no internal value (o1_fn_shape; venomRetProps' run_context_not_int_ret),
   so the context's run never ends in IntRet.  lowered_mem_fact reads
   operands, memory ranges and vs_initial_fmp, not vs_gas_readings, and
   dft_fn keeps fn_eom, so max_live_eom C' = max_live_eom C. *)
Theorem dft_ctx_sim_gas_oracle:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ C'.ctx_global_reserved = C.ctx_global_reserved /\
  o1_ctx_shape C /\
  ctx_labels_bound C vs'.vs_labels /\ o1_run_state_ok vs' ==>
  ?vs orc. gas_variant vs vs' /\ ctx_sim_fuel I D C C' vs vs' /\
       (!fuel s. run_context fuel C vs = Abort Revert_abort s ==>
          ?t. run_context fuel C' vs' = Abort Revert_abort t /\
              t.vs_returndata = s.vs_returndata) /\
       (o1_lowered_inv C vs ==> o1_lowered_inv C' vs') /\
       (!fn inst t. raw_reachable vs' C' fn inst t ==>
         ?p d. ev_reachable orc vs' C' p d fn inst
           (t with vs_gas_readings := vs'.vs_gas_readings)) /\
       (!p d fn inst t. ev_reachable orc vs' C p d fn inst t ==>
         ?ws. raw_reachable vs C fn inst (t with vs_gas_readings := ws))
Proof
  strip_tac >>
  drule dft_ctx_functions_map >> strip_tac >>
  drule_all dft_ctx_gas_replay_witness >>
  disch_then (qspec_then `vs'`
    (qx_choosel_then [`orc`, `rds`] strip_assume_tac)) >>
  qexistsl_tac [`vs' with vs_gas_readings := rds`,`orc`] >>
  conj_tac >- simp[gas_variant_def, venom_state_component_equality] >>
  conj_tac
  >- (rw[ctx_sim_fuel_def] >>
      irule gas_dft_dead_result >>
      simp[run_context_not_ok, o1_ctx_shape_no_intret] >>
      qexistsl [`ev_context orc fuel C vs'`, `ev_context orc fuel C' vs'`] >>
      simp[] >> irule dft_ev_context_sim >> simp[] >>
      metis_tac[gas_res_rel_terminates]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `!fuel. gas_res_rel (run_context fuel C _) _`
        (qspec_then `fuel` mp_tac) >>
      simp[gas_res_rel_abort] >> strip_tac >>
      rename1 `ev_context orc fuel C vs' = Abort Revert_abort source` >>
      `?target. ev_context orc fuel C' vs' = Abort Revert_abort target /\
                target.vs_returndata = source.vs_returndata` by
        (irule dft_ev_context_revert_payload >> simp[] >>
         qexists_tac `C` >> gvs[o1_run_state_ok_def]) >>
      qpat_x_assum `!fuel. gas_res_rel (run_context fuel C' _) _`
        (qspec_then `fuel` mp_tac) >>
      simp[gas_res_rel_abort] >> strip_tac >>
      rename1 `run_context fuel C' vs' = Abort Revert_abort post` >>
      qexists_tac `post` >>
      fs[gas_variant_def, venom_state_component_equality]) >>
  reverse conj_tac
  >- (reverse conj_tac >- first_assum ACCEPT_TAC >>
      rpt strip_tac >>
      qpat_assum `!fn inst t. raw_reachable vs' C' fn inst t ==> _` drule >>
      strip_tac >> metis_tac[]) >>
  rw[o1_lowered_inv_def] >> qexists_tac `eom` >>
  conj_tac >- gvs[max_live_eom_def, collect_fn_eoms_dft] >>
  gvs[mem_inv_raw_reachable] >>
  `!p d fn inst t. ev_reachable orc vs' C p d fn inst t ==>
     lowered_mem_fact eom C fn inst t` by
    (rpt strip_tac >> first_x_assum drule >> strip_tac >>
     first_x_assum drule >> simp[]) >>
  `!p d fn inst t. ev_reachable orc vs' C' p d fn inst t ==>
     lowered_mem_fact eom C' fn inst t` by
    (mp_tac (Q.INST [`s:venom_state` |-> `vs'`] dft_ev_lowered_inv) >>
     simp[] >> impl_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  conj_tac
  >- (simp[lookup_function_map, dft_fn_entry_label] >> metis_tac[]) >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  first_x_assum drule >> simp[]
QED

Theorem dft_ctx_sim_gas_oracle_excuse:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ C'.ctx_global_reserved = C.ctx_global_reserved /\
  o1_ctx_shape C /\
  ctx_labels_bound C vs'.vs_labels /\ o1_run_state_ok vs' ==>
  ?vs orc. gas_variant vs vs' /\ ctx_sim_fuel I D C C' vs vs' /\
       (!fuel s. run_context fuel C vs = Abort Revert_abort s ==>
          ?t. run_context fuel C' vs' = Abort Revert_abort t /\
              t.vs_returndata = s.vs_returndata) /\
       (o1_lowered_inv C vs ==>
          o1_lowered_inv C' vs' \/
          ((?eom. max_live_eom C' = SOME eom /\
             mem_inv (\ctx fn inst s. create_halt_exempt (lowered_mem_fact eom ctx) fn s \/
                                      lowered_mem_fact eom ctx fn inst s) C' vs') /\
           !n. terminates (run_context n C vs) ==>
               ?u. run_context n C vs = Abort ExHalt_abort u /\
                 (oversized_create_abort C (Abort ExHalt_abort u) \/
                  u.vs_outcomes = [] /\ ~u.vs_call_ctx.cc_static /\
                  ?fn bb inst. MEM fn C.ctx_functions /\
                    lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
                    get_instruction bb u.vs_inst_idx = SOME inst /\
                    MEM inst.inst_opcode [CREATE; CREATE2]))) /\
       (!fn inst t. raw_reachable vs' C' fn inst t ==>
         ?p d. ev_reachable orc vs' C' p d fn inst
           (t with vs_gas_readings := vs'.vs_gas_readings)) /\
       (!p d fn inst t. ev_reachable orc vs' C p d fn inst t ==>
         ?ws. raw_reachable vs C fn inst (t with vs_gas_readings := ws))
Proof
  strip_tac >>
  drule dft_ctx_functions_map >> strip_tac >>
  drule_all dft_ctx_gas_replay_witness >>
  disch_then (qspec_then `vs'`
    (qx_choosel_then [`orc`, `rds`] strip_assume_tac)) >>
  qexistsl_tac [`vs' with vs_gas_readings := rds`,`orc`] >>
  conj_tac >- simp[gas_variant_def, venom_state_component_equality] >>
  conj_tac
  >- (rw[ctx_sim_fuel_def] >>
      irule gas_dft_dead_result >>
      simp[run_context_not_ok, o1_ctx_shape_no_intret] >>
      qexistsl [`ev_context orc fuel C vs'`, `ev_context orc fuel C' vs'`] >>
      simp[] >> irule dft_ev_context_sim >> simp[] >>
      metis_tac[gas_res_rel_terminates]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `!fuel. gas_res_rel (run_context fuel C _) _`
        (qspec_then `fuel` mp_tac) >>
      simp[gas_res_rel_abort] >> strip_tac >>
      rename1 `ev_context orc fuel C vs' = Abort Revert_abort source` >>
      `?target. ev_context orc fuel C' vs' = Abort Revert_abort target /\
                target.vs_returndata = source.vs_returndata` by
        (irule dft_ev_context_revert_payload >> simp[] >>
         qexists_tac `C` >> gvs[o1_run_state_ok_def]) >>
      qpat_x_assum `!fuel. gas_res_rel (run_context fuel C' _) _`
        (qspec_then `fuel` mp_tac) >>
      simp[gas_res_rel_abort] >> strip_tac >>
      rename1 `run_context fuel C' vs' = Abort Revert_abort post` >>
      qexists_tac `post` >>
      fs[gas_variant_def, venom_state_component_equality]) >>
  reverse conj_tac
  >- (reverse conj_tac >- first_assum ACCEPT_TAC >>
      rpt strip_tac >>
      qpat_assum `!fn inst t. raw_reachable vs' C' fn inst t ==> _` drule >>
      strip_tac >> metis_tac[]) >>
  rewrite_tac[o1_lowered_inv_def] >> strip_tac >>
  `max_live_eom C' = SOME eom` by fs[max_live_eom_def, collect_fn_eoms_dft] >>
  `!p d fn inst t. ev_reachable orc vs' C p d fn inst t ==>
     lowered_mem_fact eom C fn inst t` by
    (rpt strip_tac >>
     qpat_assum `!p d fn inst t. ev_reachable _ _ C p d fn inst t ==> _` drule >>
     strip_tac >>
     qpat_assum `mem_inv (lowered_mem_fact eom) C _`
       (strip_assume_tac o PURE_REWRITE_RULE [mem_inv_raw_reachable]) >>
     qpat_assum `raw_reachable _ C fn inst (t with vs_gas_readings := ws)` (fn reach =>
       qpat_assum `!fn inst t. raw_reachable _ C fn inst t ==> _`
         (ACCEPT_TAC o REWRITE_RULE [lowered_mem_fact_gas_readings] o
          (fn mem => MATCH_MP mem reach)))) >>
  `?name fn lbl. C'.ctx_entry = SOME name /\
     lookup_function name C'.ctx_functions = SOME fn /\ fn_entry_label fn = SOME lbl` by
    (qpat_assum `mem_inv (lowered_mem_fact eom) C _`
       (strip_assume_tac o PURE_REWRITE_RULE [mem_inv_raw_reachable]) >>
     rename1 `lookup_function name C.ctx_functions = SOME sourceFn` >>
     qexistsl_tac [`name`, `dft_fn sourceFn`, `lbl`] >>
     simp[lookup_function_map,dft_fn_entry_label]) >>
  Cases_on `!fn inst t. raw_reachable vs' C' fn inst t ==> lowered_mem_fact eom C' fn inst t`
  >- (DISJ1_TAC >> qexists_tac `eom` >> simp[mem_inv_raw_reachable] >> metis_tac[]) >>
  DISJ2_TAC >> conj_tac
  >- (qexists_tac `eom` >> conj_tac >- first_assum ACCEPT_TAC >>
      PURE_REWRITE_TAC [mem_inv_raw_reachable] >> BETA_TAC >>
      conj_tac >- metis_tac[] >>
      rpt gen_tac >> strip_tac >>
      rename1 `raw_reachable vs' C' targetFn inst t` >>
      Cases_on `lowered_mem_fact eom C' targetFn inst t` >> simp[] >>
      qpat_assum `!fn inst t. raw_reachable vs' C' fn inst t ==> _` drule >>
      disch_then (qx_choosel_then [`p`,`d`] strip_assume_tac) >>
      qabbrev_tac `k = LENGTH t.vs_requests + LENGTH t.vs_outcomes` >>
      `LENGTH t.vs_requests <= k /\ k - LENGTH t.vs_requests = LENGTH t.vs_outcomes` by
        simp[Abbr `k`] >>
      mp_tac (Q.INST [`s` |-> `vs'`, `fn'` |-> `targetFn`]
        dftCreateHaltCoreTheory.dft_create_halt_core) >>
      impl_tac >- (fs[o1_run_state_ok_def,dftGasAheadDefsTheory.gas_ahead_agree_def] >> metis_tac[]) >>
      disch_then (qx_choose_then `bb` strip_assume_tac) >>
      `t with <|vs_gas_readings := t.vs_gas_readings ++ dftGasAheadDefs$gas_pad orc p d bb t;
                vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|> =
       t with vs_gas_readings := t.vs_gas_readings ++ dftGasAheadDefs$gas_pad orc p d bb t` by
        simp[venom_state_component_equality] >>
      fs[] >> drule_all_then ACCEPT_TAC dft_create_exempt_unpad) >>
  qpat_x_assum `~(!fn inst t. raw_reachable _ _ _ _ _ ==> _)` mp_tac >>
  simp[NOT_FORALL_THM] >> strip_tac >>
  rename1 `raw_reachable vs' C' targetFn inst t` >>
  qpat_assum `!fn inst t. raw_reachable vs' C' fn inst t ==> _` drule >>
  disch_then (qx_choosel_then [`p`,`d`] strip_assume_tac) >>
  mp_tac (Q.INST [`t` |-> `t with vs_gas_readings := vs'.vs_gas_readings`]
    dft_replay_source_create_halt) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  simp[MEM]
QED

Theorem dft_out_wf_ssa:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions ==>
  EVERY wf_ssa C'.ctx_functions
Proof
  rw[LIST_REL_EL_EQN, EVERY_EL] >>
  `EL n C'.ctx_functions = dft_fn (EL n C.ctx_functions) /\
   dft_fn_rel (EL n C.ctx_functions) (EL n C'.ctx_functions)` by metis_tac[] >>
  qabbrev_tac `f = EL n C.ctx_functions` >>
  gvs[dft_fn_rel_def] >>
  `dft_fn f = f with fn_blocks := (dft_fn f).fn_blocks` by
    (rewrite_tac[dft_fn_def, LET_THM] >>
     CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) >> simp[]) >>
  pop_assum (fn th => ONCE_REWRITE_TAC[th]) >>
  irule dftSsaPreserveTheory.dft_block_rel_wf_ssa >> simp[]
QED
