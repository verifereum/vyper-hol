Theory dftCreateHaltedPositions
Ancestors
  dftCreateWalkReference dftCrossedCreateFields dftCreateHaltPrefix dftCreateHaltSchedule
  createHaltRun createHaltRunPin createHaltRunUnclip createHaltDefs dftGasAheadDefs
  dftGasInvInversion dftGasInvTraceOrder dftGasInvFlexibleTrace dftGasInvCreateCrossing
  dftGasInvPrefixReach dftGasToListReachBoundary dftGasRequestObservation dftGasOracleDefs
  dftGasInvCallBoundary concretizeLayoutRequestRelations jointRequestCut
  dftLifting[qualified] dftRunRel dftWf dftScheduleOrder dftStructural dftCorrectness
  dftDefs passSharedDefs
  o1PassContract o2PassContract unitShapeDefs contextCodegenRel lowerDloadPtrCreateInterfaces
  venomExecSemantics venomExecProofs venomInstProofs1 venomState venomInst venomWf
  venomEffects venomCallOracleDefs oracleExecProps extCallOracle vfmConstants
  arithmetic list rich_list sorting pred_set words

Overload create_at[local] = ``\i. MEM i.inst_opcode [CREATE; CREATE2]``

Triviality halted_target_wf:
  dft_fn_rel fn fn' /\ fn' = dft_fn fn /\ o1_ctx_shape C /\ MEM fn C.ctx_functions /\
  lookup_block name fn'.fn_blocks = SOME bb' ==>
  EVERY inst_wf bb'.bb_instructions
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY inst_shape_ok (fn_insts fn)` by
    (qpat_assum `o1_ctx_shape C` mp_tac >>
     PURE_REWRITE_TAC[o1_ctx_shape_def, o1_fn_shape_def, fn_shape_ok_def, EVERY_MEM] >>
     metis_tac[]) >>
  `fn_inst_wf fn'` by
    (gvs[] >> irule dftLiftingTheory.dft_fn_inst_wf >> gvs[dft_fn_rel_def]) >>
  qpat_x_assum `fn_inst_wf fn'` mp_tac >>
  simp[fn_inst_wf_def, EVERY_MEM] >> metis_tac[lookup_block_MEM]
QED

Triviality halted_terminal_create:
  !tv s. EVERY inst_wf bb.bb_instructions /\ create_halt_run M fn bb j tv s ==>
  j < LENGTH bb.bb_instructions /\ create_at (EL j bb.bb_instructions)
Proof
  gen_tac >> gen_tac >> qid_spec_tac `tv` >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt (gen_tac ORELSE disch_then (map_every assume_tac o CONJUNCTS)) >>
  drule_then (qx_choose_then `i` assume_tac) pin_run_fetch >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i` by
    gvs[get_instruction_def, AllCaseEqs()] >>
  Cases_on `s.vs_inst_idx = j`
  >- (drule_all pin_run_terminal >> gvs[]) >>
  `?u ts. u.vs_inst_idx = SUC s.vs_inst_idx /\ create_halt_run M fn bb j ts u` by
    (Cases_on `MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]`
     >- (drule_all pin_run_assert >> strip_tac >>
         qexistsl_tac [`next_inst s`, `tv`] >> simp[next_inst_def]) >>
     drule_all pin_run_plain >> strip_tac >>
     metis_tac[block_step_increments_idx]) >>
  first_x_assum (qspec_then `u.vs_inst_idx` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspec_then `u` mp_tac) >> simp[] >>
  disch_then (qspec_then `ts` mp_tac) >> simp[]
QED

Triviality halted_target_from_block:
  dftScheduleOrder$dft_block_rel bb bb' /\ MEM c bb'.bb_instructions ==>
  ?y. MEM y bb.bb_instructions /\ (c = y \/ (c = flip_operands y /\ is_flippable y.inst_opcode))
Proof
  simp[dftScheduleOrderTheory.dft_block_rel_def, EVERY_MEM, from_block_def] >>
  strip_tac >>
  qpat_x_assum `MEM c bb'.bb_instructions` mp_tac >>
  asm_simp_tac (srw_ss()) [MEM_APPEND, MEM_FILTER] >> metis_tac[]
QED

Triviality halted_same_create:
  dftScheduleOrder$dft_block_rel bb bb' /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM x bb.bb_instructions /\ create_at x /\
  MEM c bb'.bb_instructions /\ c.inst_id = x.inst_id ==> c = x
Proof
  strip_tac >> drule_all halted_target_from_block >> strip_tac >>
  `y.inst_id = x.inst_id` by gvs[flip_operands_inst_id] >>
  `y = x` by metis_tac[all_distinct_map_mem_inj] >>
  gvs[is_flippable_def, is_commutative_def, is_comparator_def]
QED

Triviality halted_target_create_mem:
  dftScheduleOrder$dft_block_rel bb bb' /\ MEM c bb'.bb_instructions /\ create_at c ==>
  MEM c bb.bb_instructions
Proof
  strip_tac >> drule_all halted_target_from_block >> strip_tac >> gvs[] >>
  drule create_halt_flip_fields >> fs[]
QED

Triviality halted_success_outcome:
  create_at i /\ step_inst_base i s = OK u ==>
  s.vs_outcomes <> [] /\ ?rq. u.vs_requests = s.vs_requests ++ [rq]
Proof
  strip_tac >>
  `ev_step orc p d 0 C i s = OK u` by fs[MEM, ev_step_def] >>
  drule_all inv_ev_create_request_step >> strip_tac >> simp[] >>
  spose_not_then assume_tac >>
  qpat_x_assum `step_inst_base i s = OK u` mp_tac >>
  fs[MEM] >> simp[step_inst_base_opcode_eqs, exec_create_def, AllCaseEqs(),
                   consume_create_outcome_eq, take_outcome_def]
QED

Triviality halted_success_size:
  create_at i /\ eval_operand (EL 2 i.inst_operands) s = SOME SZ /\
  step_inst_base i s = OK u ==> w2n SZ <= 2 * max_code_size
Proof
  simp[MEM] >> rpt strip_tac >>
  gvs[step_inst_base_opcode_eqs, dload_exec_create_success_iff, AllCaseEqs()]
QED

Triviality halted_abort_size:
  create_at i /\ ~s.vs_call_ctx.cc_static /\
  eval_operand (EL 2 i.inst_operands) s = SOME SZ /\
  step_inst_base i s = Abort ExHalt_abort u ==>
  w2n SZ > 2 * max_code_size \/ s.vs_outcomes = []
Proof
  simp[MEM] >> rpt strip_tac >>
  gvs[step_inst_base_opcode_eqs, AllCaseEqs(), exec_create_abort_iff]
QED

Triviality halted_create_size_operand:
  create_at i /\ inst_wf i ==> MEM (EL 2 i.inst_operands) i.inst_operands
Proof
  strip_tac >> irule EL_MEM >> gvs[inst_wf_def, MEM]
QED

Overload retained_requests[local] =
  ``\s r. !u. (r = OK u \/ ?ret. r = IntRet ret u) ==> s.vs_requests <<= u.vs_requests``

Triviality halted_event_requests_prefix:
  (!orc p d f C i s. retained_requests s (ev_step orc p d f C i s)) /\
  (!orc p d f C bb s. retained_requests s (ev_block orc p d f C bb s)) /\
  (!orc p d f C fn s. retained_requests s (ev_blocks orc p d f C fn s))
Proof
  BETA_TAC >> ho_match_mp_tac ev_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block" >>
  suspend "blocks"
QED

Resume halted_event_requests_prefix[step]:
  rpt gen_tac >> strip_tac >> gen_tac >>
  rename1 `ev_step orc p d fuel ctx inst s = OK u` >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (once_rewrite_tac[ev_step_def] >>
      simp[AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
      drule_all_then assume_tac (Q.ISPEC `\s:venom_state. s.vs_requests` bind_outputs_preserves
        |> SIMP_RULE (srw_ss()) [update_var_def]) >>
      gvs[adopt_return_fmp_def, merge_callee_state_def, setup_callee_def, AllCaseEqs()]) >>
  disch_then (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
  >- metis_tac[ev_step_requests_prefix] >>
  Cases_on `inst.inst_opcode = GAS`
  >- gvs[ev_step_def, ev_gas_def, AllCaseEqs()] >>
  `step_inst fuel ctx inst s = IntRet ret u` by
    gvs[ev_step_def, step_inst_non_invoke] >>
  drule step_inst_intret_requests >> simp[]
QED

Resume halted_event_requests_prefix[block]:
  rpt gen_tac >> strip_tac >> gen_tac >>
  once_rewrite_tac[ev_block_def] >> simp[AllCaseEqs()] >> rpt strip_tac >>
  gvs[] >> metis_tac[isPREFIX_TRANS]
QED

Resume halted_event_requests_prefix[blocks]:
  rpt gen_tac >> strip_tac >> gen_tac >>
  rename1 `ev_blocks _ _ _ fuel _ fn s = OK _` >>
  Cases_on `fuel` >> once_rewrite_tac[ev_blocks_def] >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
  simp[AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  drule eval_phis_requests >> strip_tac >> gvs[] >> metis_tac[isPREFIX_TRANS]
QED

Finalise halted_event_requests_prefix[local]

Theorem halted_ftrace_requests_prefix:
  !xs s u. inv_ev_ftrace orc p d C xs s u ==> s.vs_requests <<= u.vs_requests
Proof
  Induct >> simp[inv_ev_ftrace_def] >> rpt strip_tac >>
  first_x_assum drule >>
  simp[] >> metis_tac[halted_event_requests_prefix, isPREFIX_TRANS]
QED

Theorem halted_positions:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  ~s.vs_call_ctx.cc_static /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t /\ LENGTH t.vs_requests <= k ==>
     lowered_mem_fact eom C fn inst t) /\
  ev_reachable orc s C' p d fn' inst (t with vs_gas_readings := s.vs_gas_readings) /\
  (!bb' m.
     lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
     t.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
     (EL m bb'.bb_instructions).inst_opcode = GAS /\
     EVERY (\i. i.inst_opcode <> INVOKE)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions)) /\
     LENGTH (FILTER (\i. i.inst_opcode = GAS)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))) <
       LENGTH t.vs_gas_readings ==>
     orc (p,d,(EL m bb'.bb_instructions).inst_id) =
     case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                  (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))))
               t.vs_gas_readings of
       [] => 0w
     | r :: _ => r) /\
  LENGTH t.vs_requests <= k /\ ~lowered_mem_fact eom C' fn' inst t /\
  tOracle = t with vs_gas_readings := s.vs_gas_readings /\
  ev_reachable orc s C' p d fn' inst tOracle /\
  inst_mem_ranges inst tOracle = inst_mem_ranges inst t /\
  (in_revert_forward fn' tOracle <=> in_revert_forward fn' t) /\
  tOracle.vs_initial_fmp = t.vs_initial_fmp /\
  ~lowered_mem_fact eom C' fn' inst tOracle /\
  o1_run_state_ok s /\ inv_memory_observation inst.inst_opcode /\
  MEM fn C.ctx_functions /\ fn' = dft_fn fn /\ dft_fn_rel fn fn' /\
  ev_reachable orc s C p d fn startinst s0 /\
  lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s0.vs_current_bb fn'.fn_blocks = SOME bb' /\
  s0.vs_current_bb = tOracle.vs_current_bb /\
  s0.vs_inst_idx = LENGTH pseudos /\ MEM bb fn.fn_blocks /\
  bb.bb_instructions = pseudos ++ (srcpre ++ inst::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ inst::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ inst::later) /\
  ALL_DISTINCT (srcpre ++ inst::srcpost) /\
  PERM (consumed ++ inst::later) (srcpre ++ inst::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ inst::srcpost) s0 /\
  inv_ev_ftrace orc p d C consumed s0 tOracle /\
  tOracle.vs_inst_idx = LENGTH pseudos + LENGTH consumed /\
  ~s0.vs_call_ctx.cc_static /\
  EVERY (\x. dft_gas_swap_pair inst x /\ inst_wf x) (FILTER (\i. ~MEM i consumed) srcpre) /\
  EVERY (\x. dft_gas_swap_pair inst x /\ inst_wf x) (FILTER (\i. MEM i consumed) srcpost) /\
  srcpre = pre ++ x::post /\ ~MEM x consumed /\ MEM x.inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C pre s0 sX /\ step_inst_base x sX = Abort ExHalt_abort w /\
  wf_function fn /\
  bb.bb_instructions = pseudos ++ (pre ++ x::(post ++ inst::srcpost)) /\
  ev_reachable orc s C p d fn x sX /\
  create_halt_run
    (\fn i st. lowered_mem_fact eom C' fn i st /\
       (st.vs_inst_idx = j ==>
          st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
    fn' bb' j {}
    (t with <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb' t;
              vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>) ==>
  LENGTH RQ <= k /\
  !c. EL j bb'.bb_instructions = c ==>
    (c.inst_id = x.inst_id /\ RQ = sX.vs_requests /\
     (w2n SZ > 2 * max_code_size \/
      LENGTH t.vs_outcomes <= LENGTH RQ - LENGTH t.vs_requests)) \/
    (MEM x.inst_id (MAP (\i. i.inst_id) (DROP (SUC j) bb'.bb_instructions)) /\
     MEM c pre /\ LENGTH RQ = k /\
     isPREFIX RQ sX.vs_requests /\ SUC k <= LENGTH sX.vs_requests /\
     ?sc u. ev_reachable orc s C p d fn c sc /\ sc.vs_requests = RQ /\
            step_inst_base c sc = OK u /\ LENGTH u.vs_requests = SUC k)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all halted_target_wf >> strip_tac >>
  drule_all halted_terminal_create >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all dft_fn_rel_lookup_order >> disch_then (assume_tac o CONJUNCT1) >>
  drule_all inv_lookup_block_contract >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[wf_fn_block_inst_ids_distinct] >>
  `tOracle.vs_inst_idx <= j` by
    (qpat_x_assum `tOracle = _` SUBST_ALL_TAC >>
     drule createHaltRunTheory.create_halt_run_index_le >> simp[NoAsms]) >>
  `MEM x bb.bb_instructions /\ MEM x (inst::later)` by suspend "source_member" >>
  `?jx. tOracle.vs_inst_idx <= jx /\ jx < LENGTH bb'.bb_instructions /\
        EL jx bb'.bb_instructions = x` by suspend "source_index" >>
  `!jy. tOracle.vs_inst_idx <= jy /\ jy <= j /\ create_at (EL jy bb'.bb_instructions) ==>
     ?ry. inv_ev_ftrace orc p d C
       (FILTER (\i. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE])
         (TAKE (jy - tOracle.vs_inst_idx) (DROP tOracle.vs_inst_idx bb'.bb_instructions)))
       tOracle ry /\ LENGTH ry.vs_requests <= k /\
     ry.vs_outcomes = DROP (LENGTH ry.vs_requests - LENGTH t.vs_requests) t.vs_outcomes /\
     (jy < j ==> ?u. step_inst_base (EL jy bb'.bb_instructions) ry = OK u) /\
     (jy = j ==> ry.vs_requests = RQ /\
         eval_operand (EL 2 (EL jy bb'.bb_instructions).inst_operands) ry = SOME SZ) /\
     (jy = j /\ w2n SZ <= 2 * max_code_size /\ ~ry.vs_call_ctx.cc_static ==>
        LENGTH ry.vs_requests = k \/ ry.vs_outcomes = [])` by
    (qx_gen_tac `jy` >> disch_then (map_every assume_tac o CONJUNCTS) >>
     mp_tac (Q.INST [`M` |-> `lowered_mem_fact eom C'`, `jy` |-> `jy`]
       walk_reference_create_prefix) >>
     BETA_TAC >> asm_rewrite_tac[]) >>
  qpat_assum `!jy. tOracle.vs_inst_idx <= jy /\ _ ==> _` (qspec_then `j` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `rj` (map_every assume_tac o CONJUNCTS)) >>
  `LENGTH RQ <= k` by fs[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> disch_then assume_tac >>
  `rj.vs_requests = RQ /\ eval_operand (EL 2 c.inst_operands) rj = SOME SZ` by fs[] >>
  `create_at c /\ MEM c bb'.bb_instructions` by
    (conj_tac >- metis_tac[] >>
     qpat_assum `EL j bb'.bb_instructions = c` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
     simp[NoAsms, EL_MEM, ASSUME ``j < LENGTH bb'.bb_instructions``]) >>
  `MEM c bb.bb_instructions` by metis_tac[halted_target_create_mem] >>
  `!ypre y ypost sy jy ry.
      srcpre = ypre ++ y::ypost /\ ~MEM y consumed /\ create_at y /\
      inv_ev_ftrace orc p d C ypre s0 sy /\
      EL jy bb'.bb_instructions = y /\ tOracle.vs_inst_idx <= jy /\
      jy < LENGTH bb'.bb_instructions /\
      inv_ev_ftrace orc p d C
       (FILTER (\i. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE])
         (TAKE (jy - tOracle.vs_inst_idx) (DROP tOracle.vs_inst_idx bb'.bb_instructions)))
       tOracle ry ==>
      ry.vs_call_ctx = sy.vs_call_ctx /\
      (!op. MEM op y.inst_operands ==> eval_operand op ry = eval_operand op sy) /\
      ry.vs_requests = sy.vs_requests /\ ry.vs_outcomes = sy.vs_outcomes` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_x_assum `bb.bb_instructions = pseudos ++ (pre ++ x::(post ++ inst::srcpost))` kall_tac >>
     mp_tac crossed_create_fields >> asm_rewrite_tac[] >> strip_tac >> simp[]) >>
  `!sy. inv_ev_ftrace orc p d C pre s0 sy ==> ~sy.vs_call_ctx.cc_static` by
    metis_tac[inv_ftrace_call_ctx] >>
  Cases_on `jx < j` >- suspend "earlier" >>
  Cases_on `jx = j` >- suspend "at_stop" >>
  suspend "later"
QED

Resume halted_positions[source_member]:
  `MEM x (srcpre ++ inst::srcpost)` by simp[MEM_APPEND] >>
  `MEM x (consumed ++ inst::later)` by metis_tac[PERM_MEM_EQ] >>
  fs[MEM_APPEND] >> metis_tac[MEM_APPEND]
QED

Resume halted_positions[source_index]:
  `MEM x.inst_id
    (MAP (\i. i.inst_id) (DROP tOracle.vs_inst_idx bb'.bb_instructions))` by
    (rewrite_tac[MAP_DROP] >>
     qpat_assum `MAP _ bb'.bb_instructions = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     qpat_assum `tOracle.vs_inst_idx = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     fs[MAP_APPEND, DROP_APPEND2, MEM_MAP] >>
     metis_tac[]) >>
  pop_assum (mp_tac o REWRITE_RULE [MEM_EL, LENGTH_MAP]) >> strip_tac >>
  rename1 `n < LENGTH (DROP tOracle.vs_inst_idx bb'.bb_instructions)` >>
  qexists_tac `tOracle.vs_inst_idx + n` >>
  `tOracle.vs_inst_idx + n < LENGTH bb'.bb_instructions` by (fs[LENGTH_DROP] >> decide_tac) >>
  conj_tac >- decide_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  MATCH_MP_TAC (Q.INST [`bb` |-> `bb`, `bb'` |-> `bb'`] halted_same_create) >>
  fs[EL_DROP, EL_MAP, EL_MEM, ADD_COMM]
QED

Resume halted_positions[earlier]:
  qpat_assum `!jy. tOracle.vs_inst_idx <= jy /\ _ ==> _` (qspec_then `jx` mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >> decide_tac) >>
  disch_then (qx_choose_then `rx` (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `!ypre y ypost sy jy ry. _`
    (qspecl_then [`pre`, `x`, `post`, `sX`, `jx`, `rx`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?u. step_inst_base x rx = OK u` by metis_tac[] >>
  `?u. step_inst_base x rx = Abort ExHalt_abort u` by
    (MATCH_MP_TAC (Q.INST [`s` |-> `sX`] create_halt_clip_exhalt) >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  fs[]
QED

Resume halted_positions[at_stop]:
  disj1_tac >>
  `c = x` by metis_tac[] >>
  qpat_assum `!ypre y ypost sy jy ry. _`
    (qspecl_then [`pre`, `x`, `post`, `sX`, `j`, `rj`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM (EL 2 x.inst_operands) x.inst_operands` by
    (irule halted_create_size_operand >> asm_rewrite_tac[] >> metis_tac[EVERY_MEM]) >>
  `eval_operand (EL 2 x.inst_operands) sX = SOME SZ` by metis_tac[] >>
  `~sX.vs_call_ctx.cc_static` by metis_tac[] >>
  drule_all halted_abort_size >> gvs[]
QED

Resume halted_positions[later]:
  disj2_tac >>
  `SUC j <= jx` by decide_tac >>
  `MEM x.inst_id (MAP (\i. i.inst_id) (DROP (SUC j) bb'.bb_instructions))` by
    (PURE_REWRITE_TAC[MAP_DROP, MEM_DROP] >> qexists_tac `jx - SUC j` >>
     `jx - SUC j + SUC j = jx` by decide_tac >>
     pop_assum SUBST1_TAC >>
     qpat_x_assum `MAP _ bb'.bb_instructions = _` kall_tac >> simp[EL_MAP]) >>
  `MEM c pre` by suspend "create_order" >>
  `~MEM c consumed` by suspend "unconsumed" >>
  `?cpre rest tail. pre = cpre ++ c::rest /\ srcpre = cpre ++ c::tail` by
    (qpat_assum `MEM c pre` (qx_choosel_then [`l1`, `l2`] assume_tac o REWRITE_RULE[MEM_SPLIT]) >>
     qexistsl_tac [`l1`, `l2`, `l2 ++ x::post`] >>
     asm_rewrite_tac[] >> simp[GSYM APPEND_ASSOC]) >>
  `?sc z. inv_ev_ftrace orc p d C cpre s0 sc /\
     (?fuel. ev_step orc p d fuel C c sc = OK z) /\
     inv_ev_ftrace orc p d C rest (z with vs_inst_idx := SUC sc.vs_inst_idx) sX` by
    (qpat_assum `inv_ev_ftrace _ _ _ _ pre s0 sX` mp_tac >>
     qpat_assum `pre = cpre ++ c::rest` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     PURE_ONCE_REWRITE_TAC[inv_ev_ftrace_append] >> strip_tac >>
     qpat_x_assum `inv_ev_ftrace _ _ _ _ (c::rest) _ _`
       (strip_assume_tac o ONCE_REWRITE_RULE [inv_ev_ftrace_def]) >>
     metis_tac[]) >>
  qpat_assum `!ypre y ypost sy jy ry. _`
    (qspecl_then [`cpre`, `c`, `tail`, `sc`, `j`, `rj`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `step_inst_base c sc = OK z` by
    (qpat_assum `ev_step _ _ _ _ _ c sc = _` mp_tac >>
     qpat_assum `create_at c` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[MEM] >> strip_tac >> simp[ev_step_def]) >>
  `sc.vs_requests = RQ /\ ~sc.vs_call_ctx.cc_static` by metis_tac[inv_ftrace_call_ctx] >>
  `MEM (EL 2 c.inst_operands) c.inst_operands` by
    (irule halted_create_size_operand >> asm_rewrite_tac[] >> metis_tac[EVERY_MEM]) >>
  `eval_operand (EL 2 c.inst_operands) sc = SOME SZ` by metis_tac[] >>
  `w2n SZ <= 2 * max_code_size` by suspend "success_size" >>
  drule_all halted_success_outcome >> strip_tac >>
  `~rj.vs_call_ctx.cc_static /\ rj.vs_outcomes <> []` by asm_rewrite_tac[] >>
  `LENGTH RQ = k` by
    (qpat_assum `j = j /\ _ /\ _ ==> LENGTH rj.vs_requests = k \/ _` mp_tac >>
     qpat_assum `rj.vs_requests = RQ` (fn th => PURE_ONCE_REWRITE_TAC[th]) >>
     simp[]) >>
  `LENGTH z.vs_requests = SUC k` by
    (qpat_assum `z.vs_requests = sc.vs_requests ++ [rq]` (fn th => PURE_ONCE_REWRITE_TAC[th]) >>
     simp[ADD1]) >>
  `ev_reachable orc s C p d fn c sc` by suspend "source_reach" >>
  suspend "request_prefix"
QED

Resume halted_positions[create_order]:
  spose_not_then assume_tac >>
  `c <> x` by
    (mp_tac (Q.SPECL [`j`, `jx`] (Q.ISPEC
      `MAP (\i. i.inst_id) bb'.bb_instructions` ALL_DISTINCT_EL_IMP)) >>
     simp[EL_MAP] >> metis_tac[]) >>
  `~is_pseudo x.inst_opcode /\ ~is_pseudo c.inst_opcode` by
    (qpat_assum `create_at x` mp_tac >> qpat_assum `create_at c` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[MEM] >> rpt strip_tac >> gvs[is_pseudo_def]) >>
  `~MEM c pseudos` by
    (qpat_assum `EVERY _ pseudos` (mp_tac o Q.SPEC `c` o REWRITE_RULE [EVERY_MEM]) >>
     simp[]) >>
  `MEM c (post ++ inst::srcpost)` by
    (qpat_x_assum `MEM c bb.bb_instructions` mp_tac >>
     qpat_assum `bb.bb_instructions = pseudos ++ (pre ++ x::(post ++ inst::srcpost))`
       (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[MEM_APPEND]) >>
  `id_before bb.bb_instructions x c` by
    (qpat_assum `bb.bb_instructions = pseudos ++ (pre ++ x::(post ++ inst::srcpost))`
       (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[dftSsaPreserveTheory.id_before_append, id_before_cons]) >>
  `id_before (MAP (\i. i.inst_id) bb.bb_instructions) x.inst_id c.inst_id` by
    metis_tac[dftSsaPreserveTheory.id_before_map] >>
  `id_before (MAP (\i. i.inst_id) bb'.bb_instructions) c.inst_id x.inst_id` by
    (PURE_REWRITE_TAC[id_before_def, LENGTH_MAP] >> qexistsl_tac [`j`, `jx`] >>
     qpat_x_assum `MAP _ bb'.bb_instructions = _` kall_tac >> simp[EL_MAP] >> decide_tac) >>
  drule_all inv_lookup_inversion_swap >> metis_tac[create_halt_swap_after_create]
QED

Resume halted_positions[unconsumed]:
  spose_not_then assume_tac >>
  `?jc. jc < tOracle.vs_inst_idx /\ jc < LENGTH bb'.bb_instructions /\
         (EL jc bb'.bb_instructions).inst_id = c.inst_id` by suspend "consumed_index" >>
  mp_tac (Q.SPECL [`j`, `jc`] (Q.ISPEC
    `MAP (\i. i.inst_id) bb'.bb_instructions` ALL_DISTINCT_EL_IMP)) >>
  simp[EL_MAP] >> decide_tac
QED

Resume halted_positions[consumed_index]:
  qpat_assum `MEM c consumed` (mp_tac o REWRITE_RULE [MEM_EL]) >> strip_tac >>
  rename1 `n < LENGTH consumed` >>
  qexists_tac `LENGTH pseudos + n` >>
  conj_tac >- decide_tac >>
  `LENGTH pseudos + n < LENGTH bb'.bb_instructions` by decide_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `EL (LENGTH pseudos + n) (MAP (\i. i.inst_id) bb'.bb_instructions) = c.inst_id` by
    (qpat_assum `MAP _ bb'.bb_instructions = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[GSYM MAP_APPEND, EL_APPEND_EQN, EL_MAP] >> fs[EL_APPEND_EQN]) >>
  qpat_x_assum `EL _ (MAP _ bb'.bb_instructions) = c.inst_id` mp_tac >>
  qpat_x_assum `MAP _ bb'.bb_instructions = _` kall_tac >>
  asm_simp_tac bool_ss [EL_MAP]
QED

Resume halted_positions[success_size]:
  drule_all halted_success_size >> simp[]
QED

Resume halted_positions[source_reach]:
  `bb.bb_instructions = pseudos ++ (cpre ++ c::(tail ++ inst::srcpost))` by
    (qpat_assum `bb.bb_instructions = pseudos ++ (srcpre ++ inst::srcpost)`
       (fn th => PURE_ONCE_REWRITE_TAC[th]) >>
     qpat_assum `srcpre = cpre ++ c::tail` (fn th => PURE_ONCE_REWRITE_TAC[th]) >>
     simp[GSYM APPEND_ASSOC]) >>
  qpat_x_assum `bb.bb_instructions = pseudos ++ (pre ++ x::(post ++ inst::srcpost))` kall_tac >>
  qpat_x_assum `bb.bb_instructions = pseudos ++ (srcpre ++ inst::srcpost)` kall_tac >>
  `inv_ev_prefix orc p d C bb (LENGTH cpre) s0 sc` by
    (irule (iffLR inv_ev_ftrace_slice) >>
     conj_tac >- (qexistsl_tac [`pseudos`, `c::(tail ++ inst::srcpost)`] >> simp[APPEND_ASSOC]) >>
     first_assum ACCEPT_TAC) >>
  `sc.vs_inst_idx = LENGTH pseudos + LENGTH cpre` by metis_tac[inv_ev_ftrace_idx] >>
  `get_instruction bb sc.vs_inst_idx = SOME c` by simp[get_instruction_def, EL_APPEND_EQN] >>
  `active_inst fn startinst s0` by
    (qpat_assum `ev_reachable orc s C p d fn startinst s0` mp_tac >>
     rewrite_tac[Once ev_reachable_cases] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `get_instruction bb s0.vs_inst_idx = SOME startinst` by
    (drule_all active_inst_lookup_distinct >>
     disch_then (qx_choose_then `b0` strip_assume_tac) >>
     `b0 = bb` by metis_tac[optionTheory.SOME_11] >> metis_tac[]) >>
  `bb.bb_label = s0.vs_current_bb` by metis_tac[lookup_block_label] >>
  irule inv_ev_prefix_reachable >>
  qexistsl_tac [`bb`, `startinst`, `LENGTH cpre`, `s0`] >> simp[]
QED

Resume halted_positions[request_prefix]:
  `z.vs_requests <<= sX.vs_requests` by
    (qpat_assum `inv_ev_ftrace _ _ _ _ rest _ sX` (mp_tac o MATCH_MP halted_ftrace_requests_prefix) >>
     simp[NoAsms]) >>
  `RQ <<= z.vs_requests` by
    (qpat_assum `z.vs_requests = sc.vs_requests ++ [rq]`
       (fn th => PURE_ONCE_REWRITE_TAC[th]) >>
     simp[IS_PREFIX_APPEND]) >>
  `RQ <<= sX.vs_requests` by metis_tac[isPREFIX_TRANS] >>
  `SUC k <= LENGTH sX.vs_requests` by metis_tac[IS_PREFIX_LENGTH] >>
  asm_rewrite_tac[] >> qexistsl_tac [`sc`, `z`] >> asm_rewrite_tac[]
QED

Finalise halted_positions


Triviality halted_window_id_distinct:
  !xs:num list. !j key n. ALL_DISTINCT xs /\ j < LENGTH xs /\ MEM key (DROP (SUC j) xs) ==>
  EL j xs <> key /\ ~MEM key (TAKE (j - n) (DROP n xs))
Proof
  rpt gen_tac >> simp[MEM_DROP] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (qx_choose_then `a` strip_assume_tac))) >>
  qpat_x_assum `key = EL _ xs` SUBST_ALL_TAC >>
  conj_tac
  >- (mp_tac (Q.SPECL [`j`, `a + SUC j`] (Q.ISPEC `xs:num list` ALL_DISTINCT_EL_IMP)) >>
      simp[] >> decide_tac) >>
  simp[MEM_EL, LENGTH_TAKE, LENGTH_DROP] >>
  qx_gen_tac `b` >> rpt strip_tac >>
  `b < j - n /\ b + n < j /\ b + n < LENGTH xs` by (fs[MIN_DEF] >> decide_tac) >>
  qpat_x_assum `EL _ xs = EL b _` mp_tac >>
  simp[EL_TAKE, EL_DROP, ADD_COMM] >> strip_tac >>
  mp_tac (Q.SPECL [`b + n`, `a + SUC j`] (Q.ISPEC `xs:num list` ALL_DISTINCT_EL_IMP)) >>
  simp[ADD_COMM] >> decide_tac
QED

Theorem halted_stop_tie:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  ~s.vs_call_ctx.cc_static /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t /\ LENGTH t.vs_requests <= k ==>
     lowered_mem_fact eom C fn inst t) /\
  ev_reachable orc s C' p d fn' inst (t with vs_gas_readings := s.vs_gas_readings) /\
  (!bb' m.
     lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
     t.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
     (EL m bb'.bb_instructions).inst_opcode = GAS /\
     EVERY (\i. i.inst_opcode <> INVOKE)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions)) /\
     LENGTH (FILTER (\i. i.inst_opcode = GAS)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))) <
       LENGTH t.vs_gas_readings ==>
     orc (p,d,(EL m bb'.bb_instructions).inst_id) =
     case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                  (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))))
               t.vs_gas_readings of
       [] => 0w
     | r :: _ => r) /\
  LENGTH t.vs_requests <= k /\ ~lowered_mem_fact eom C' fn' inst t /\
  tOracle = t with vs_gas_readings := s.vs_gas_readings /\
  ev_reachable orc s C' p d fn' inst tOracle /\
  inst_mem_ranges inst tOracle = inst_mem_ranges inst t /\
  (in_revert_forward fn' tOracle <=> in_revert_forward fn' t) /\
  tOracle.vs_initial_fmp = t.vs_initial_fmp /\
  ~lowered_mem_fact eom C' fn' inst tOracle /\
  o1_run_state_ok s /\ inv_memory_observation inst.inst_opcode /\
  MEM fn C.ctx_functions /\ fn' = dft_fn fn /\ dft_fn_rel fn fn' /\
  ev_reachable orc s C p d fn startinst s0 /\
  lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s0.vs_current_bb fn'.fn_blocks = SOME bb' /\
  s0.vs_current_bb = tOracle.vs_current_bb /\
  s0.vs_inst_idx = LENGTH pseudos /\ MEM bb fn.fn_blocks /\
  bb.bb_instructions = pseudos ++ (srcpre ++ inst::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ inst::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ inst::later) /\
  ALL_DISTINCT (srcpre ++ inst::srcpost) /\
  PERM (consumed ++ inst::later) (srcpre ++ inst::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ inst::srcpost) s0 /\
  inv_ev_ftrace orc p d C consumed s0 tOracle /\
  tOracle.vs_inst_idx = LENGTH pseudos + LENGTH consumed /\
  ~s0.vs_call_ctx.cc_static /\
  EVERY (\x. dft_gas_swap_pair inst x /\ inst_wf x) (FILTER (\i. ~MEM i consumed) srcpre) /\
  EVERY (\x. dft_gas_swap_pair inst x /\ inst_wf x) (FILTER (\i. MEM i consumed) srcpost) /\
  srcpre = pre ++ x::post /\ ~MEM x consumed /\ MEM x.inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C pre s0 sX /\ step_inst_base x sX = Abort ExHalt_abort w /\
  wf_function fn /\
  bb.bb_instructions = pseudos ++ (pre ++ x::(post ++ inst::srcpost)) /\
  ev_reachable orc s C p d fn x sX /\
  create_halt_run
    (\fn i st. lowered_mem_fact eom C' fn i st /\
       (st.vs_inst_idx = j ==>
          st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
    fn' bb' j {}
    (t with <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb' t;
              vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>) /\
  w2n SZ <= 2 * max_code_size /\
  k - LENGTH t.vs_requests < LENGTH t.vs_outcomes ==>
  isPREFIX RQ sX.vs_requests /\
  !c.
    EL j bb'.bb_instructions = c ==>
    (c.inst_id = x.inst_id ==> F) /\
    (MEM x.inst_id (MAP (\i. i.inst_id)
       (TAKE (j - tOracle.vs_inst_idx) (DROP tOracle.vs_inst_idx bb'.bb_instructions))) ==> F) /\
    (MEM x.inst_id (MAP (\i. i.inst_id) (DROP (SUC j) bb'.bb_instructions)) ==>
       ?sc u. MEM c pre /\ ev_reachable orc s C p d fn c sc /\
              LENGTH sc.vs_requests = k /\ step_inst_base c sc = OK u /\
              k < LENGTH u.vs_requests)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac halted_positions >> impl_tac >- (asm_rewrite_tac[] >> simp[APPEND_ASSOC]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (qspec_then `EL j bb'.bb_instructions` mp_tac)) >>
  asm_rewrite_tac[] >>
  disch_then (DISJ_CASES_THEN (map_every assume_tac o CONJUNCTS))
  >- (CCONTR_TAC >>
      qpat_x_assum `w2n SZ > _ \/ _` (DISJ_CASES_THEN assume_tac) >> decide_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> disch_then (SUBST1_TAC o SYM) >>
  drule_all halted_target_wf >> strip_tac >>
  drule_all halted_terminal_create >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all inv_lookup_block_contract >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.SPECL [`MAP (\i:instruction. i.inst_id) bb'.bb_instructions`,
                   `j`, `x.inst_id`, `tOracle.vs_inst_idx`] halted_window_id_distinct) >>
  qpat_x_assum `MAP _ bb'.bb_instructions = _` kall_tac >>
  simp[GSYM MAP_DROP, GSYM MAP_TAKE, EL_MAP] >>
  strip_tac >> asm_rewrite_tac[] >>
  qpat_x_assum `?sc u. ev_reachable _ _ _ _ _ _ _ sc /\ _`
    (qx_choosel_then [`sc`, `u`] strip_assume_tac) >>
  qexistsl_tac [`sc`, `u`] >> simp[]
QED


Theorem halted_request_bound:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  ~s.vs_call_ctx.cc_static /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t /\ LENGTH t.vs_requests <= k ==>
     lowered_mem_fact eom C fn inst t) /\
  ev_reachable orc s C' p d fn' inst (t with vs_gas_readings := s.vs_gas_readings) /\
  (!bb' m.
     lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
     t.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
     (EL m bb'.bb_instructions).inst_opcode = GAS /\
     EVERY (\i. i.inst_opcode <> INVOKE)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions)) /\
     LENGTH (FILTER (\i. i.inst_opcode = GAS)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))) <
       LENGTH t.vs_gas_readings ==>
     orc (p,d,(EL m bb'.bb_instructions).inst_id) =
     case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                  (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))))
               t.vs_gas_readings of
       [] => 0w
     | r :: _ => r) /\
  LENGTH t.vs_requests <= k /\ ~lowered_mem_fact eom C' fn' inst t /\
  tOracle = t with vs_gas_readings := s.vs_gas_readings /\
  ev_reachable orc s C' p d fn' inst tOracle /\
  inst_mem_ranges inst tOracle = inst_mem_ranges inst t /\
  (in_revert_forward fn' tOracle <=> in_revert_forward fn' t) /\
  tOracle.vs_initial_fmp = t.vs_initial_fmp /\
  ~lowered_mem_fact eom C' fn' inst tOracle /\
  o1_run_state_ok s /\ inv_memory_observation inst.inst_opcode /\
  MEM fn C.ctx_functions /\ fn' = dft_fn fn /\ dft_fn_rel fn fn' /\
  ev_reachable orc s C p d fn startinst s0 /\
  lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s0.vs_current_bb fn'.fn_blocks = SOME bb' /\
  s0.vs_current_bb = tOracle.vs_current_bb /\
  s0.vs_inst_idx = LENGTH pseudos /\ MEM bb fn.fn_blocks /\
  bb.bb_instructions = pseudos ++ (srcpre ++ inst::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ inst::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ inst::later) /\
  ALL_DISTINCT (srcpre ++ inst::srcpost) /\
  PERM (consumed ++ inst::later) (srcpre ++ inst::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ inst::srcpost) s0 /\
  inv_ev_ftrace orc p d C consumed s0 tOracle /\
  tOracle.vs_inst_idx = LENGTH pseudos + LENGTH consumed /\
  ~s0.vs_call_ctx.cc_static /\
  EVERY (\x. dft_gas_swap_pair inst x /\ inst_wf x) (FILTER (\i. ~MEM i consumed) srcpre) /\
  EVERY (\x. dft_gas_swap_pair inst x /\ inst_wf x) (FILTER (\i. MEM i consumed) srcpost) /\
  srcpre = pre ++ x::post /\ ~MEM x consumed /\ MEM x.inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C pre s0 sX /\ step_inst_base x sX = Abort ExHalt_abort w /\
  wf_function fn /\
  bb.bb_instructions = pseudos ++ (pre ++ x::(post ++ inst::srcpost)) /\
  ev_reachable orc s C p d fn x sX /\
  create_halt_run
    (\fn i st. lowered_mem_fact eom C' fn i st /\
       (st.vs_inst_idx = j ==>
          st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
    fn' bb' j {}
    (t with <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb' t;
              vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>) ==>
  ?fn1 i sS. ev_reachable orc s C p d fn1 i sS /\
             LENGTH sS.vs_requests <= k /\ isPREFIX RQ sS.vs_requests
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac halted_positions >> impl_tac >- (asm_rewrite_tac[] >> simp[APPEND_ASSOC]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (qspec_then `EL j bb'.bb_instructions` mp_tac)) >>
  asm_rewrite_tac[] >>
  disch_then (DISJ_CASES_THEN (map_every assume_tac o CONJUNCTS))
  >- (qexistsl_tac [`fn`, `x`, `sX`] >> fs[]) >>
  qpat_x_assum `?sc u. ev_reachable _ _ _ _ _ _ _ sc /\ _`
    (qx_choosel_then [`sc`, `u`] strip_assume_tac) >>
  qexistsl_tac [`fn`, `EL j bb'.bb_instructions`, `sc`] >> simp[]
QED


Theorem halted_real_walk:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  ~s.vs_call_ctx.cc_static /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t /\ LENGTH t.vs_requests <= k ==>
     lowered_mem_fact eom C fn inst t) /\
  ev_reachable orc s C' p d fn' inst (t with vs_gas_readings := s.vs_gas_readings) /\
  (!bb' m.
     lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
     t.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
     (EL m bb'.bb_instructions).inst_opcode = GAS /\
     EVERY (\i. i.inst_opcode <> INVOKE)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions)) /\
     LENGTH (FILTER (\i. i.inst_opcode = GAS)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))) <
       LENGTH t.vs_gas_readings ==>
     orc (p,d,(EL m bb'.bb_instructions).inst_id) =
     case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                  (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))))
               t.vs_gas_readings of
       [] => 0w
     | r :: _ => r) /\
  LENGTH t.vs_requests <= k /\ ~lowered_mem_fact eom C' fn' inst t /\
  tOracle = t with vs_gas_readings := s.vs_gas_readings /\
  ev_reachable orc s C' p d fn' inst tOracle /\
  inst_mem_ranges inst tOracle = inst_mem_ranges inst t /\
  (in_revert_forward fn' tOracle <=> in_revert_forward fn' t) /\
  tOracle.vs_initial_fmp = t.vs_initial_fmp /\
  ~lowered_mem_fact eom C' fn' inst tOracle /\
  o1_run_state_ok s /\ inv_memory_observation inst.inst_opcode /\
  MEM fn C.ctx_functions /\ fn' = dft_fn fn /\ dft_fn_rel fn fn' /\
  ev_reachable orc s C p d fn startinst s0 /\
  lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s0.vs_current_bb fn'.fn_blocks = SOME bb' /\
  s0.vs_current_bb = tOracle.vs_current_bb /\
  s0.vs_inst_idx = LENGTH pseudos /\ MEM bb fn.fn_blocks /\
  bb.bb_instructions = pseudos ++ (srcpre ++ inst::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ inst::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ inst::later) /\
  ALL_DISTINCT (srcpre ++ inst::srcpost) /\
  PERM (consumed ++ inst::later) (srcpre ++ inst::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ inst::srcpost) s0 /\
  inv_ev_ftrace orc p d C consumed s0 tOracle /\
  tOracle.vs_inst_idx = LENGTH pseudos + LENGTH consumed /\
  ~s0.vs_call_ctx.cc_static /\
  EVERY (\x. dft_gas_swap_pair inst x /\ inst_wf x) (FILTER (\i. ~MEM i consumed) srcpre) /\
  EVERY (\x. dft_gas_swap_pair inst x /\ inst_wf x) (FILTER (\i. MEM i consumed) srcpost) /\
  srcpre = pre ++ x::post /\ ~MEM x consumed /\ MEM x.inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C pre s0 sX /\ step_inst_base x sX = Abort ExHalt_abort w /\
  wf_function fn /\
  bb.bb_instructions = pseudos ++ (pre ++ x::(post ++ inst::srcpost)) /\
  ev_reachable orc s C p d fn x sX /\
  create_halt_run
    (\fn i st. lowered_mem_fact eom C' fn i st /\
       (st.vs_inst_idx = j ==>
          st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
    fn' bb' j {}
    (t with <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb' t;
              vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>) /\
  k = LENGTH sX.vs_requests ==>
  RQ = sX.vs_requests /\
  create_halt_run
    (\fn i st. lowered_mem_fact eom C' fn i st /\
       (st.vs_inst_idx = j ==>
          st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
    fn' bb' j {}
    (t with vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb' t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac halted_positions >> impl_tac >- (asm_rewrite_tac[] >> simp[APPEND_ASSOC]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (qspec_then `EL j bb'.bb_instructions` mp_tac)) >>
  asm_rewrite_tac[] >>
  disch_then (DISJ_CASES_THEN (map_every assume_tac o CONJUNCTS))
  >| [ALL_TAC, fs[]] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  drule_all halted_target_wf >> strip_tac >>
  MATCH_MP_TAC (Q.INST
    [`M` |-> `lowered_mem_fact eom C'`, `n` |-> `k - LENGTH t.vs_requests`] walk_clip_real) >>
  BETA_TAC >>
  qpat_x_assum `create_halt_run _ fn' bb' j {} _` mp_tac >>
  qpat_x_assum `w2n SZ > _ \/ _` mp_tac >>
  simp[lowered_mem_fact_outcomes, venom_state_fupdcanon] >>
  metis_tac[]
QED
