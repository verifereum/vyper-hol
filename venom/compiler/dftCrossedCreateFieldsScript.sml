Theory dftCrossedCreateFields
Ancestors
  dftCreatePrefixFields dftCreateHaltPrefix dftCreateHaltSchedule dftCreateHaltReference
  dftGasInvTraceOrder dftGasInvInversion dftGasInvFlexibleTrace dftGasOracleDefs
  dftGasInvOracleExchange dftGasSimInvokeFrame dftGasSimLocalBoundary
  dftRunRel dftWf dftScheduleOrder dftSsaPreserve
  venomExecSemantics venomInst venomState instIdxIndep unitShapeDefs list rich_list sorting arithmetic

Overload keep_nonassert[local] =
  ``\i. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]``

Overload source_instruction[local] =
  ``\i a. a = i \/ (a = flip_operands i /\ is_flippable i.inst_opcode)``

Triviality crossed_filter_asserts:
  !xs s t n.
    inv_ev_ftrace orc p d C xs s t ==>
    inv_ev_ftrace orc p d C (FILTER keep_nonassert xs)
      (s with vs_inst_idx := n)
      (t with vs_inst_idx := n + LENGTH (FILTER keep_nonassert xs))
Proof
  Induct >> simp[inv_ev_ftrace_def, GSYM ADD1, venom_state_fupdcanon] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `MEM h.inst_opcode [ASSERT; ASSERT_UNREACHABLE]`
  >- (`u = s` by
        (qpat_x_assum `ev_step orc p d fuel C h s = OK u` mp_tac >>
         gvs[MEM, ev_step_ordinary, step_inst_non_invoke] >>
         simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
      first_x_assum (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`, `t`, `n`] mp_tac) >>
      gvs[MEM, venom_state_fupdcanon]) >>
  fs[MEM] >> simp[Once inv_ev_ftrace_def] >>
  `ev_step orc p d fuel C h (s with vs_inst_idx := n) = OK (u with vs_inst_idx := n)` by
    (Cases_on `h.inst_opcode = INVOKE` >> simp[ev_step_invoke_inst_idx] >>
     metis_tac[inv_ev_noninvoke_ok_idx]) >>
  goal_assum (drule_at Any) >>
  simp[venom_state_fupdcanon] >>
  first_x_assum (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`, `t`, `SUC n`] mp_tac) >>
  simp[venom_state_fupdcanon, ADD_CLAUSES]
QED

Triviality crossed_unflip_prefix:
  !xs ys s t.
    LIST_REL source_instruction xs ys /\
    inv_ev_ftrace orc p d C (FILTER keep_nonassert ys) s t ==>
    inv_ev_ftrace orc p d C (FILTER keep_nonassert xs) s t
Proof
  Induct >> Cases_on `ys` >> simp[] >> rpt gen_tac >> strip_tac >>
  `keep_nonassert h <=> keep_nonassert h'` by
    (gvs[] >> drule create_halt_flip_fields >> simp[] >> metis_tac[]) >>
  Cases_on `keep_nonassert h` >> fs[] >>
  gvs[inv_ev_ftrace_flip, Once inv_ev_ftrace_def] >>
  simp[Once inv_ev_ftrace_def] >> metis_tac[]
QED

Theorem crossed_create_prefix_comparison:
  ALL_DISTINCT (sp ++ y::ss) /\ PERM (tp ++ y::ts) (sp ++ y::ss) /\
  (!i z. id_before (sp ++ y::ss) i z /\ id_before (tp ++ y::ts) z i ==>
         dft_gas_swap_pair i z /\ inst_wf i /\ inst_wf z) /\
  MEM y.inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C (FILTER keep sp) s0 sy /\
  inv_ev_ftrace orc p d C (FILTER keep tp) s0 ry ==>
  ry.vs_call_ctx = sy.vs_call_ctx /\
  (!op. MEM op y.inst_operands ==> eval_operand op ry = eval_operand op sy) /\
  ry.vs_requests = sy.vs_requests /\ ry.vs_outcomes = sy.vs_outcomes /\
  ry.vs_memory = sy.vs_memory /\ ry.vs_accounts = sy.vs_accounts /\
  ry.vs_transient = sy.vs_transient
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ALL_DISTINCT (tp ++ y::ts)` by metis_tac[ALL_DISTINCT_PERM] >>
  `ALL_DISTINCT sp /\ ALL_DISTINCT tp /\ ~MEM y sp /\ ~MEM y tp` by
    (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  qabbrev_tac `common = FILTER (\i. keep i /\ MEM i sp) tp` >>
  qabbrev_tac `se = FILTER (\i. keep i /\ ~MEM i tp) sp` >>
  qabbrev_tac `te = FILTER (\i. keep i /\ ~MEM i sp) tp` >>
  `ALL_DISTINCT (common ++ se) /\ ALL_DISTINCT (common ++ te)` by
    simp[Abbr `common`, Abbr `se`, Abbr `te`, ALL_DISTINCT_APPEND,
         FILTER_ALL_DISTINCT, MEM_FILTER] >>
  `PERM (FILTER keep sp) (common ++ se) /\ PERM (FILTER keep tp) (common ++ te)` by
    (conj_tac >> irule PERM_ALL_DISTINCT >>
     simp[FILTER_ALL_DISTINCT, Abbr `common`, Abbr `se`, Abbr `te`,
          ALL_DISTINCT_APPEND, MEM_APPEND, MEM_FILTER] >> metis_tac[]) >>
  `inv_ev_ftrace orc p d C (common ++ se) s0 sy` by suspend "source" >>
  `inv_ev_ftrace orc p d C (common ++ te) s0 ry` by suspend "target" >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ (common ++ se) _ _`
    (qx_choose_then `m` strip_assume_tac o REWRITE_RULE [inv_ev_ftrace_append]) >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ (common ++ te) _ _`
    (qx_choose_then `m'` strip_assume_tac o REWRITE_RULE [inv_ev_ftrace_append]) >>
  `m = m'` by metis_tac[create_halt_ftrace_unique] >>
  qpat_x_assum `m = m'` SUBST_ALL_TAC >>
  `EVERY (\i. dft_gas_swap_pair y i /\ inst_wf i) se /\
   EVERY (\i. dft_gas_swap_pair y i /\ inst_wf i) te` by suspend "crossings" >>
  mp_tac (Q.SPECL [`se`,`m'`,`sy`] (Q.INST [`ctx` |-> `C`] inv_ev_trailing_trace_frame)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.SPECL [`te`,`m'`,`ry`] (Q.INST [`ctx` |-> `C`] inv_ev_trailing_trace_frame)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `EVERY (\i. dft_gas_swap_pair y i) se /\ EVERY (\i. dft_gas_swap_pair y i) te` by fs[EVERY_MEM] >>
  mp_tac (Q.INST [`c` |-> `y`, `xs` |-> `se`, `s` |-> `m'`, `t` |-> `sy`]
    create_swap_crossed_fields) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.INST [`c` |-> `y`, `xs` |-> `te`, `s` |-> `m'`, `t` |-> `ry`]
    create_swap_crossed_fields) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  asm_rewrite_tac[] >> metis_tac[inv_ftrace_call_ctx]
QED

Resume crossed_create_prefix_comparison[source]:
  irule inv_ftrace_source_sort >> conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `FILTER keep sp` >> simp[] >>
  rpt gen_tac >> strip_tac >>
  `id_before sp z x` by metis_tac[dftRunRelTheory.dft_id_before_filter] >>
  `id_before (tp ++ y::ts) x z` by
    (qpat_x_assum `id_before (common ++ se) x z` mp_tac >>
     simp[id_before_append, Abbr `common`, Abbr `se`, MEM_FILTER] >>
     rpt strip_tac
     >- metis_tac[dftRunRelTheory.dft_id_before_filter, id_before_append]
     >- metis_tac[dftRunRelTheory.dft_id_before_filter, id_before_asym] >>
     `MEM z (tp ++ y::ts)` by metis_tac[PERM_MEM_EQ, id_before_mem, MEM_APPEND] >>
     metis_tac[id_before_append, MEM_APPEND, MEM]) >>
  metis_tac[id_before_append, dft_gas_swap_pair_sym]
QED

Resume crossed_create_prefix_comparison[target]:
  irule inv_ftrace_source_sort >> conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `FILTER keep tp` >> simp[] >>
  rpt gen_tac >> strip_tac >>
  `id_before tp z x` by metis_tac[dftRunRelTheory.dft_id_before_filter] >>
  `MEM x sp /\ ~MEM z sp` by
    (qpat_x_assum `id_before (common ++ te) x z` mp_tac >>
     simp[id_before_append, Abbr `common`, Abbr `te`, MEM_FILTER] >>
     metis_tac[dftRunRelTheory.dft_id_before_filter, id_before_asym]) >>
  `MEM z (sp ++ y::ss)` by metis_tac[PERM_MEM_EQ, id_before_mem, MEM_APPEND] >>
  metis_tac[id_before_append, MEM_APPEND, MEM]
QED

Resume crossed_create_prefix_comparison[crossings]:
  simp[EVERY_MEM, Abbr `se`, Abbr `te`, MEM_FILTER] >> conj_tac >>
  gen_tac >> strip_tac
  >- (`MEM i (tp ++ y::ts)` by metis_tac[PERM_MEM_EQ, MEM_APPEND] >>
      `id_before (sp ++ y::ss) i y /\ id_before (tp ++ y::ts) y i` by
        (simp[id_before_append, id_before_cons] >> fs[MEM_APPEND] >> metis_tac[]) >>
      metis_tac[dft_gas_swap_pair_sym]) >>
  `MEM i (sp ++ y::ss)` by metis_tac[PERM_MEM_EQ, MEM_APPEND] >>
  `id_before (sp ++ y::ss) y i /\ id_before (tp ++ y::ts) i y` by
    (simp[id_before_append, id_before_cons] >> fs[MEM_APPEND] >> metis_tac[]) >>
  metis_tac[]
QED

Finalise crossed_create_prefix_comparison[local]

Triviality crossed_create_schedule_slice:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ source /\
  EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
  EVERY (\i. ~is_pseudo i.inst_opcode) source /\
  MAP (\i. i.inst_id) bb'.bb_instructions = MAP (\i. i.inst_id) (pseudos ++ target) /\
  PERM target source /\ target = consumed ++ (a ++ y::b) /\
  (EL jy bb'.bb_instructions).inst_id = y.inst_id /\ jy < LENGTH bb'.bb_instructions ==>
  jy = LENGTH pseudos + LENGTH consumed + LENGTH a /\
  LIST_REL source_instruction a
    (TAKE (jy - (LENGTH pseudos + LENGTH consumed))
      (DROP (LENGTH pseudos + LENGTH consumed) bb'.bb_instructions))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac inv_lookup_block_contract >>
  `jy = LENGTH pseudos + LENGTH consumed + LENGTH a` by suspend "index" >>
  drule_all_then (mp_tac o CONJUNCT1) dft_fn_rel_lookup_order >>
  PURE_REWRITE_TAC [dft_block_rel_def] >> strip_tac >>
  rename1 `bb'.bb_instructions = _ ++ scheduled` >>
  `FILTER (\i. is_pseudo i.inst_opcode) pseudos = pseudos /\
   FILTER (\i. is_pseudo i.inst_opcode) source = []` by
    simp[FILTER_EQ_NIL, FILTER_EQ_ID] >>
  `bb'.bb_instructions = pseudos ++ scheduled` by
    (qpat_assum `bb'.bb_instructions = _` mp_tac >> simp[FILTER_APPEND_DISTRIB]) >>
  `MAP (\i. i.inst_id) scheduled = MAP (\i. i.inst_id) target` by
    (qpat_x_assum `MAP _ bb'.bb_instructions = _` mp_tac >>
     simp[MAP_APPEND]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[dft_fn_rel_def, wf_fn_block_inst_ids_distinct] >>
  `EVERY (\i. MEM i bb.bb_instructions) target` by
    (qpat_assum `PERM target source` (mp_tac o MATCH_MP PERM_MEM_EQ) >>
     simp[EVERY_MEM, MEM_APPEND] >> metis_tac[]) >>
  `LIST_REL source_instruction target scheduled` by
    (irule create_halt_reference_instruction_pairs >> conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `bb.bb_instructions` >> asm_rewrite_tac[]) >>
  qpat_x_assum `LIST_REL _ target scheduled`
    (mp_tac o Q.SPEC `LENGTH (a:instruction list)` o MATCH_MP LIST_REL_TAKE o
      Q.SPEC `LENGTH (consumed:instruction list)` o MATCH_MP LIST_REL_DROP) >>
  `DROP (LENGTH pseudos + LENGTH consumed) bb'.bb_instructions =
    DROP (LENGTH consumed) scheduled` by
    (simp[DROP_APPEND2]) >>
  qpat_assum `DROP _ bb'.bb_instructions = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  asm_simp_tac bool_ss [DROP_LENGTH_APPEND, TAKE_LENGTH_APPEND, ADD_SUB2]
QED

Resume crossed_create_schedule_slice[index]:
  `LENGTH bb'.bb_instructions = LENGTH pseudos + LENGTH target` by
    (qpat_assum `MAP _ bb'.bb_instructions = _`
       (mp_tac o AP_TERM ``LENGTH : num list -> num``) >> simp[]) >>
  `LENGTH pseudos + LENGTH consumed + LENGTH a < LENGTH bb'.bb_instructions` by
    (simp[] >> decide_tac) >>
  `EL (LENGTH pseudos + LENGTH consumed + LENGTH a)
      (MAP (\i. i.inst_id) bb'.bb_instructions) = y.inst_id` by
    (qpat_assum `MAP _ bb'.bb_instructions = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[MAP_APPEND, EL_APPEND_EQN] >> decide_tac) >>
  qpat_x_assum `LENGTH bb'.bb_instructions = _` kall_tac >>
  qpat_x_assum `MAP _ bb'.bb_instructions = _` kall_tac >>
  mp_tac (Q.SPECL [`jy`, `LENGTH (pseudos:instruction list) +
    LENGTH (consumed:instruction list) + LENGTH (a:instruction list)`]
    (Q.ISPEC `MAP (\i. i.inst_id) bb'.bb_instructions` ALL_DISTINCT_EL_IMP)) >>
  impl_tac >- asm_simp_tac bool_ss [LENGTH_MAP] >>
  simp[EL_MAP]
QED

Finalise crossed_create_schedule_slice[local]

Theorem crossed_create_fields:
  dft_fn_rel fn fn' /\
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
  inv_memory_observation inst.inst_opcode /\
  srcpre = ypre ++ y::ypost /\ ~MEM y consumed /\ MEM y.inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C ypre s0 sy /\
  (EL jy bb'.bb_instructions).inst_id = y.inst_id /\
  tOracle.vs_inst_idx <= jy /\ jy < LENGTH bb'.bb_instructions /\
  inv_ev_ftrace orc p d C
    (FILTER (\i. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE])
       (TAKE (jy - tOracle.vs_inst_idx) (DROP tOracle.vs_inst_idx bb'.bb_instructions)))
    tOracle ry ==>
  ry.vs_call_ctx = sy.vs_call_ctx /\
  (!op. MEM op y.inst_operands ==> eval_operand op ry = eval_operand op sy) /\
  ry.vs_requests = sy.vs_requests /\ ry.vs_outcomes = sy.vs_outcomes /\
  ry.vs_accounts = sy.vs_accounts /\ ry.vs_transient = sy.vs_transient /\
  (!off sz. read_memory off sz ry = read_memory off sz sy)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `source = srcpre ++ inst::srcpost` >>
  qabbrev_tac `target = consumed ++ inst::later` >>
  `source = ypre ++ y::(ypost ++ inst::srcpost)` by
    (simp[Abbr `source`] >> PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >> REFL_TAC) >>
  `MEM y (inst::later)` by
    (`MEM y source` by simp[MEM_APPEND] >>
     `MEM y target` by metis_tac[PERM_MEM_EQ] >>
     qpat_assum `MEM y target` mp_tac >> simp[Abbr `target`, MEM_APPEND, DISJ_IMP_THM] >> metis_tac[MEM_APPEND, MEM]) >>
  qpat_x_assum `MEM y (inst::later)`
    (qx_choosel_then [`a`,`b`] assume_tac o MATCH_MP (iffLR MEM_SPLIT)) >>
  `target = consumed ++ (a ++ y::b)` by simp[Abbr `target`] >>
  `MAP (\i. i.inst_id) bb'.bb_instructions = MAP (\i. i.inst_id) (pseudos ++ target)` by
    simp[MAP_APPEND, Abbr `target`] >>
  `!i z. id_before source i z /\ id_before target z i ==>
         dft_gas_swap_pair i z /\ inst_wf i /\ inst_wf z` by
    (mp_tac (Q.INST [`ps` |-> `pseudos`, `name` |-> `s0.vs_current_bb`]
       create_halt_schedule_swaps) >>
     impl_tac >- asm_rewrite_tac[] >> simp[]) >>
  drule_all_then strip_assume_tac crossed_create_schedule_slice >>
  `inv_ev_ftrace orc p d C (FILTER keep_nonassert a) tOracle ry` by
    (irule crossed_unflip_prefix >>
     qexists_tac `TAKE (jy - tOracle.vs_inst_idx) (DROP tOracle.vs_inst_idx bb'.bb_instructions)` >>
     conj_tac >-
       (qpat_assum `tOracle.vs_inst_idx = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
        first_assum ACCEPT_TAC) >>
     first_assum ACCEPT_TAC) >>
  `inv_ev_ftrace orc p d C (consumed ++ FILTER keep_nonassert a) s0 ry` by
    (PURE_REWRITE_TAC [inv_ev_ftrace_append] >> qexists_tac `tOracle` >> asm_rewrite_tac[]) >>
  `(s0 with vs_inst_idx := s0.vs_inst_idx) = s0` by simp[] >>
  mp_tac (Q.SPECL [`ypre`,`s0`,`sy`,`s0.vs_inst_idx`] crossed_filter_asserts) >>
  impl_tac >- asm_rewrite_tac[] >> asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.SPECL [`consumed ++ FILTER keep_nonassert a`,`s0`,`ry`,`s0.vs_inst_idx`]
    crossed_filter_asserts) >>
  impl_tac >- asm_rewrite_tac[] >>
  simp[FILTER_APPEND_DISTRIB, FILTER_FILTER] >> strip_tac >>
  `inv_ev_ftrace orc p d C (FILTER keep_nonassert (consumed ++ a)) s0
    (ry with vs_inst_idx := s0.vs_inst_idx + LENGTH (FILTER keep_nonassert (consumed ++ a)))` by
    simp[FILTER_APPEND_DISTRIB] >>
  mp_tac (Q.INST [`sp` |-> `ypre`, `ss` |-> `ypost ++ inst::srcpost`,
    `tp` |-> `consumed ++ a`, `ts` |-> `b`, `keep` |-> `keep_nonassert`,
    `sy` |-> `sy with vs_inst_idx := s0.vs_inst_idx + LENGTH (FILTER keep_nonassert ypre)`,
    `ry` |-> `ry with vs_inst_idx := s0.vs_inst_idx + LENGTH (FILTER keep_nonassert (consumed ++ a))`]
    crossed_create_prefix_comparison) >>
  impl_tac >- suspend "prefix" >>
  simp[eval_op_inst_idx, FILTER_APPEND_DISTRIB, read_memory_def]
QED

Resume crossed_create_fields[prefix]:
  BETA_TAC >>
  qpat_assum `source = ypre ++ y::_` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  `target = (consumed ++ a) ++ y::b` by asm_simp_tac bool_ss [GSYM APPEND_ASSOC] >>
  qpat_assum `target = (consumed ++ a) ++ y::b` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  asm_rewrite_tac[]
QED

Finalise crossed_create_fields
