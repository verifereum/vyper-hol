Theory dftPacketEarlierGas
Ancestors
  dftPacketReservedGas dftPacketObservedGasHead dftFinitePacket dftPacketWindowTrace
  dftPacketNativeContinuation dftGasFromListTraceContinuation dftGasFromListTraceDefs
  dftContractGas dftGasAheadDefs gasCount oracleExecProps opcodeClass o1PassContract codegenRel
  unitMemInv contextCodegenRel venomInst venomState venomWf venomExecSemantics
  venomExecProofs venomInstProofs1 frameJointTransition finite_map alist list rich_list arithmetic pair words

Triviality trace_visit_functions:
  (!p d fuel C fn i s. MEM fn C.ctx_functions ==>
    EVERY (\v. MEM (FST (SND v)) C.ctx_functions) (trace_step p d fuel C fn i s)) /\
  (!p d fuel C fn bb s. MEM fn C.ctx_functions ==>
    EVERY (\v. MEM (FST (SND v)) C.ctx_functions) (trace_block p d fuel C fn bb s)) /\
  (!p d fuel C fn s. MEM fn C.ctx_functions ==>
    EVERY (\v. MEM (FST (SND v)) C.ctx_functions) (trace_blocks p d fuel C fn s))
Proof
  ho_match_mp_tac trace_defs_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      Cases_on `i.inst_opcode = INVOKE` >> simp[Once (cj 1 trace_defs)] >>
      Cases_on `decode_invoke i` >> simp[] >>
      rename1 `decode_invoke i = SOME call` >> PairCases_on `call` >>
      Cases_on `lookup_function call0 C.ctx_functions` >> simp[] >>
      Cases_on `eval_operands call1 s` >> simp[] >>
      Cases_on `setup_callee x x' s` >> gvs[] >> metis_tac[lookup_function_MEM])
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      Cases_on `get_instruction bb s.vs_inst_idx` >> simp[Once (cj 2 trace_defs)] >>
      rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
      Cases_on `step_inst fuel C i s` >> simp[] >>
      Cases_on `is_terminator i.inst_opcode` >> gvs[]) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  namedCases_on `fuel` ["", "left"] >> simp[Once (cj 3 trace_defs)] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  Cases_on `eval_phis s bb.bb_instructions` >> simp[] >>
  rename1 `eval_phis _ _ = OK sp` >>
  Cases_on `run_block_non_phis left C bb
    (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  simp[] >> rename1 `run_block_non_phis _ _ _ _ = OK u` >> Cases_on `u.vs_halted` >> gvs[]
QED

Triviality earlier_trace_next:
  R = trace_blocks [] 0 N C root start /\ SUC h < LENGTH R /\
  EL h R = ((p,d,i.inst_id),fn,i,t) /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
  SUC t.vs_inst_idx < LENGTH bb.bb_instructions /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode ==>
  ?u. step_inst_base i t = OK u /\
      EL (SUC h) R =
        ((p,d,(EL (SUC t.vs_inst_idx) bb.bb_instructions).inst_id),fn,
         EL (SUC t.vs_inst_idx) bb.bb_instructions,u with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >> `h < LENGTH R` by decide_tac >>
  `?rest. get_instruction bb t.vs_inst_idx = SOME i /\
    DROP h R = trace_block p d (N-d) C fn bb t ++ rest` by
    (mp_tac (Q.SPECL [`[]`,`0`,`N`,`C`,`root`,`start`,`h`,`p`,`d`,`i.inst_id`,`fn`,`i`,`t`]
       native_trace_blocks_continuation) >> simp[] >> metis_tac[]) >>
  `?u. step_inst_base i t = OK u` by
    (Cases_on `step_inst_base i t` >> simp[]
     >~ [`step_inst_base i t = IntRet _ _`]
     >- (drule_then strip_assume_tac step_inst_base_intret_opcodes >> gvs[is_terminator_def]) >>
     mp_tac (Q.SPECL [`[]`,`0`,`N`,`C`,`root`,`start`,`h`,`p`,`d`,`fn`,`i`,`t`,`step_inst_base i t`]
       (cj 3 focus_stopped_nonreturning_suffix_with_error)) >>
     qpat_assum `R = trace_blocks _ _ _ _ _ _` (fn th => PURE_REWRITE_TAC [SYM th]) >>
     (impl_tac >- fs[step_inst_non_invoke]) >>
     disch_then (mp_tac o Q.AP_TERM `LENGTH` o CONJUNCT2) >>
     qpat_assum `i.inst_opcode <> INVOKE` (fn th =>
       simp_tac (srw_ss()) [th, trace_step_noninvoke, LENGTH_DROP]) >> decide_tac) >>
  qexists_tac `u` >> conj_tac >- first_assum ACCEPT_TAC >>
  `trace_block p d (N-d) C fn bb t = ((p,d,i.inst_id),fn,i,t)::
     trace_block p d (N-d) C fn bb (u with vs_inst_idx := SUC t.vs_inst_idx)` by
    (drule_then (fn th => once_rewrite_tac[th]) trace_block_visit >>
     simp[trace_step_noninvoke, step_inst_non_invoke]) >>
  `get_instruction bb (SUC t.vs_inst_idx) =
    SOME (EL (SUC t.vs_inst_idx) bb.bb_instructions)` by simp[get_instruction_def] >>
  `EL 1 (DROP h R) = EL (SUC h) R` by
    (`1 + h = SUC h` by decide_tac >>
     qspecl_then [`1`,`h`,`R`] mp_tac EL_DROP >>
     pop_assum (fn th => PURE_REWRITE_TAC[th]) >> metis_tac[]) >>
  pop_assum (fn th => rewrite_tac[GSYM th]) >>
  qpat_assum `DROP h R = _` SUBST1_TAC >>
  qpat_assum `trace_block p d (N-d) C fn bb t = _` SUBST1_TAC >>
  PURE_ONCE_REWRITE_TAC [cj 2 trace_defs] >> simp[]
QED

Triviality trace_instruction_at:
  R = trace_blocks [] 0 N C root start /\ h < LENGTH R /\
  EL h R = ((p,d,i.inst_id),fn,i,t) /\ lookup_block t.vs_current_bb fn.fn_blocks = SOME bb ==>
  get_instruction bb t.vs_inst_idx = SOME i
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`[]`,`0`,`N`,`C`,`root`,`start`,`h`,`p`,`d`,`i.inst_id`,`fn`,`i`,`t`]
    native_trace_blocks_continuation) >> simp[] >> metis_tac[]
QED

Overload window_agrees[local] =
  ``\orc p d fn t. !bb m.
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    t.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\
    (EL m bb.bb_instructions).inst_opcode = GAS /\
    EVERY (\i. i.inst_opcode <> INVOKE)
      (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)) /\
    LENGTH (FILTER (\i. i.inst_opcode = GAS)
      (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions))) <
      LENGTH t.vs_gas_readings ==>
    orc (p,d,(EL m bb.bb_instructions).inst_id) =
    case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                 (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions))))
              t.vs_gas_readings of
      [] => 0w
    | r :: _ => r``

Triviality observed_trace_gas:
  R = trace_blocks [] 0 N C root start /\ h < j /\ j < LENGTH R /\
  EL h R = ((p,d,i.inst_id),fn,i,t) /\ i.inst_opcode = GAS /\
  obs = trace_gas (TAKE j R) /\ LENGTH obs <= LENGTH start.vs_gas_readings /\
  ALL_DISTINCT (MAP FST obs) ==>
  ALOOKUP obs (p,d,i.inst_id) = SOME (HD t.vs_gas_readings)
Proof
  strip_tac >>
  `EL h (TAKE j R) = ((p,d,i.inst_id),fn,i,t)` by simp[EL_TAKE] >>
  `MEM ((p,d,i.inst_id),fn,i,t) (TAKE j R)` by
    (rewrite_tac[MEM_EL] >> qexists_tac `h` >> `j <= LENGTH R` by decide_tac >> simp[LENGTH_TAKE_EQ]) >>
  drule_all_then strip_assume_tac dft_packet_observed_gas_head >>
  irule ALOOKUP_ALL_DISTINCT_MEM >> simp[]
QED

Triviality window_agrees_before:
  R = trace_blocks [] 0 N C root start /\ MEM root C.ctx_functions /\
  EVERY wf_function C.ctx_functions /\ j < LENGTH R /\
  obs = trace_gas (TAKE j R) /\ LENGTH obs <= LENGTH start.vs_gas_readings /\
  ALL_DISTINCT (MAP FST obs) /\
  orc = (\key. case ALOOKUP (obs ++ extra) key of NONE => 0w | SOME w => w) /\
  (!i t. EL j R = ((p,d,i.inst_id),fn,i,t) ==> window_agrees orc p d fn t) ==>
  !h i t. h <= j /\ EL h R = ((p,d,i.inst_id),fn,i,t) ==>
  window_agrees orc p d fn t
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> BETA_TAC >> rpt gen_tac >>
  qpat_x_assum `h <= j` mp_tac >>
  qpat_x_assum `EL h R = _` mp_tac >>
  qid_spec_tac `i` >> qid_spec_tac `h` >> qid_spec_tac `t` >>
  completeInduct_on `m - t.vs_inst_idx` >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  qpat_x_assum `lookup_block _ _ = _ /\ _` strip_assume_tac >>
  Cases_on `h = j`
  >- (qpat_assum `!i t. _` (qspecl_then [`i`,`t`] mp_tac) >>
      disch_then (mp_tac o BETA_RULE) >> fs[] >> metis_tac[]) >>
  `h < j /\ h < LENGTH R /\ SUC h < LENGTH R` by decide_tac >>
  `get_instruction bb t.vs_inst_idx = SOME i` by metis_tac[trace_instruction_at] >>
  `i = EL t.vs_inst_idx bb.bb_instructions` by fs[get_instruction_def] >>
  Cases_on `m = t.vs_inst_idx`
  >- (`i.inst_opcode = GAS` by metis_tac[] >>
      drule_all_then assume_tac observed_trace_gas >>
      qpat_x_assum `orc = _` SUBST1_TAC >>
      Cases_on `t.vs_gas_readings` >> gvs[ALOOKUP_APPEND]) >>
  `SUC t.vs_inst_idx <= m /\ SUC t.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >>
  `DROP t.vs_inst_idx bb.bb_instructions = i :: DROP (SUC t.vs_inst_idx) bb.bb_instructions` by
    (`t.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >> simp[DROP_CONS_EL]) >>
  `m - t.vs_inst_idx = SUC (m - SUC t.vs_inst_idx)` by decide_tac >>
  `i.inst_opcode <> INVOKE /\
    EVERY (\i. i.inst_opcode <> INVOKE)
      (TAKE (m - SUC t.vs_inst_idx) (DROP (SUC t.vs_inst_idx) bb.bb_instructions))` by fs[] >>
  `MEM (EL h R) R` by simp[EL_MEM] >>
  `MEM fn C.ctx_functions` by
    (qspecl_then [`[]`,`0`,`N`,`C`,`root`,`start`] mp_tac (cj 3 trace_visit_functions) >>
     qpat_assum `R = _` (fn th => PURE_REWRITE_TAC[SYM th]) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (mp_tac o Q.SPEC `EL h R` o REWRITE_RULE[EVERY_MEM]) >>
     qpat_assum `MEM (EL h R) R` (fn th => PURE_REWRITE_TAC[th]) >>
     qpat_assum `EL h R = _` (fn th => PURE_REWRITE_TAC[th]) >> simp[]) >>
  `~is_terminator i.inst_opcode` by
    (`bb_well_formed bb` by
       (fs[EVERY_MEM, wf_function_def] >> metis_tac[lookup_block_MEM]) >>
     qpat_x_assum `bb_well_formed _` mp_tac >> simp[bb_well_formed_def] >>
     strip_tac >> strip_tac >>
     qpat_x_assum `!i. _ ==> _` (qspec_then `t.vs_inst_idx` mp_tac) >>
     impl_tac >- simp[] >> decide_tac) >>
  drule_all_then strip_assume_tac earlier_trace_next >>
  `u.vs_current_bb = t.vs_current_bb` by
    (drule_all_then strip_assume_tac venomInstProofs1Theory.step_inst_base_preserves_all >> simp[]) >>
  `u.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) t.vs_gas_readings` by
    (qspecl_then [`0`,`C`,`i`,`t`] mp_tac (cj 1 gas_count_suffix) >>
     simp[gas_count_suffix_def, Once gas_count_step_def, step_inst_non_invoke]) >>
  qabbrev_tac `next = u with vs_inst_idx := SUC t.vs_inst_idx` >>
  `next.vs_inst_idx = SUC t.vs_inst_idx /\ next.vs_current_bb = t.vs_current_bb /\
    next.vs_gas_readings = u.vs_gas_readings` by simp[Abbr `next`] >>
  qabbrev_tac `cnt = LENGTH (FILTER (\i. i.inst_opcode = GAS)
      (TAKE (m - SUC t.vs_inst_idx) (DROP (SUC t.vs_inst_idx) bb.bb_instructions)))` >>
  qabbrev_tac `cost = if i.inst_opcode = GAS then (1:num) else 0` >>
  `LENGTH (FILTER (\i. i.inst_opcode = GAS)
      (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions))) =
    cnt + cost` by
    (qpat_assum `m - t.vs_inst_idx = _` (fn th => PURE_REWRITE_TAC[th]) >>
     qpat_assum `DROP t.vs_inst_idx _ = _` (fn th => PURE_REWRITE_TAC[th]) >>
     Cases_on `i.inst_opcode = GAS` >> pop_assum (fn th =>
       simp_tac (srw_ss()) [th, Abbr `cnt`, Abbr `cost`, ADD1])) >>
  `cnt + cost < LENGTH t.vs_gas_readings` by metis_tac[] >>
  `next.vs_gas_readings = DROP cost t.vs_gas_readings` by
    simp[Abbr `cost`] >>
  `cnt < LENGTH next.vs_gas_readings` by
    (qpat_assum `next.vs_gas_readings = DROP cost _` (fn th => PURE_REWRITE_TAC[th]) >>
     rewrite_tac[LENGTH_DROP] >> decide_tac) >>
  qpat_x_assum `!k. k < _ ==> _` (qspec_then `m - next.vs_inst_idx` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspecl_then [`m`,`next`] mp_tac) >>
  impl_tac >- REFL_TAC >>
  disch_then (qspecl_then [`SUC h`,`EL (SUC t.vs_inst_idx) bb.bb_instructions`] mp_tac) >>
  `SUC h <= j` by decide_tac >>
  `EL (SUC h) R =
    ((p,d,(EL (SUC t.vs_inst_idx) bb.bb_instructions).inst_id),fn,
      EL (SUC t.vs_inst_idx) bb.bb_instructions,next)` by fs[Abbr `next`] >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `next.vs_inst_idx = _` (fn th => PURE_REWRITE_TAC[th]) >>
  qpat_assum `next.vs_current_bb = _` (fn th => PURE_REWRITE_TAC[th]) >>
  qpat_assum `Abbrev (cnt = _)` (fn th => PURE_REWRITE_TAC[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `next.vs_gas_readings = DROP cost _` (fn th => PURE_REWRITE_TAC[th]) >>
  qpat_assum `LENGTH (FILTER _ (TAKE (m - t.vs_inst_idx) _)) = _`
    (fn th => PURE_REWRITE_TAC[th]) >>
  simp[DROP_DROP_T, ADD_COMM]
QED

Triviality pseudo_lowered_mem_fact:
  is_pseudo i.inst_opcode ==> lowered_mem_fact eom C fn i s
Proof
  Cases_on `i.inst_opcode` >>
  simp[is_pseudo_def, lowered_mem_fact_def, lowered_mem_ok_def, inst_mem_ranges_def,
       source_memory_read_ranges_def, source_memory_write_ranges_def]
QED

Theorem focus_trace_gas_agree_any_stop:
  dft_focus_packet_rel N C7 C8 root_sf root_tf root_entry (j,obs)
    acts blocks calls ms_tab es_tab ks_tab rooted_eval p d
    (JointConfig stk PG G tn fn inst s oms om hs h) raw_slots sites unused /\
  FLOOKUP blocks (p,d) =
    SOME (bb,bt,ps,xs,ys,sched,in_state,h0,body_entry,pos,OK s,F,NONE) /\
  keys = FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab ([],e))))
    (FST (SND (SND (SND (SND (THE (FLOOKUP acts [])))))))) /\
  wkeys = FILTER (\key. MEM key keys)
        (MAP (\i. (p,d,i.inst_id))
          (FILTER (\i. i.inst_opcode = GAS)
            (FST (SPLITP (\i. i.inst_opcode = INVOKE) (DROP pos ys))))) /\
  n = MIN (LENGTH wkeys) (LENGTH unused) /\
  resv = ZIP (TAKE n wkeys,TAKE n unused) /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
    (MAP (ALOOKUP (obs ++ resv)) keys) raw /\
  orc = (\key. case ALOOKUP (obs ++ ZIP (keys,raw)) key of
                 NONE => 0w | SOME w => w) /\
  ix < j /\
  EL ix (dftGasFromListTraceDefs$trace_blocks [] 0 N C8 root_tf root_entry) =
    ((p',d',inst'.inst_id),fn',inst',t) /\
  ~lowered_mem_fact eom C8 fn' inst' t ==>
  !bb' m.
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    t.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
    (EL m bb'.bb_instructions).inst_opcode = GAS /\
    EVERY (\i. i.inst_opcode <> INVOKE)
      (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions)) /\
    LENGTH (FILTER (\i. i.inst_opcode = GAS)
      (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))) <
      LENGTH t.vs_gas_readings ==>
    orc (p',d',(EL m bb'.bb_instructions).inst_id) =
    case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                 (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))))
              t.vs_gas_readings of
      [] => 0w
    | r :: _ => r
Proof
  disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  qabbrev_tac `R = trace_blocks [] 0 N C8 root_tf root_entry` >>
  `j < LENGTH R /\ EL j R = ((p,d,inst.inst_id),fn,inst,s) /\
    obs = trace_gas (TAKE j R) /\ LENGTH obs <= LENGTH root_entry.vs_gas_readings /\
    ALL_DISTINCT (MAP FST obs) /\ o1_ctx_shape C8 /\ MEM root_tf C8.ctx_functions /\
    LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bt /\
    bt.bb_instructions = ps ++ ys /\ EVERY (\x. is_pseudo x.inst_opcode) ps /\
    (body_entry = NONE ==> s.vs_inst_idx < LENGTH ps)` by
    (qhdtm_x_assum `dft_focus_packet_rel`
       (strip_assume_tac o REWRITE_RULE[dft_focus_packet_rel_def]) >>
     qpat_x_assum `!a e bb bt ps xs ys row_order in_state h0 body_entry count front closed brest.
       FLOOKUP blocks (a,e) = _ ==> _` drule >>
     strip_tac >>
     map_every (fn pat => qpat_x_assum pat mp_tac)
       [`Abbrev (R = _)`, `JointConfig _ _ _ _ _ _ _ _ _ _ _ = _`,
        `FLOOKUP blocks (p,d) = SOME (bb,bt,ps,xs,ys,_,_,_,_,_,_,_,_)`,
        `FLOOKUP blocks (p,d) = _`, `lookup_block st.vs_current_bb _.fn_blocks = _`,
        `bt'.bb_instructions = _`, `EVERY _ ps'`,
        `case _ of NONE => phi_prefix_length _ <= _ /\ _ | SOME _ => _`,
        `(j,obs) = _`,
        `ALL_DISTINCT (MAP FST obs')`, `LENGTH obs' <= _`, `obs' = trace_gas _`,
        `EL j' _ = _`, `j' < LENGTH _`, `LIST_REL dft_fn_rel _ _`,
        `o1_ctx_shape C8`, `lookup_function _ C8.ctx_functions = SOME root_tf`] >>
     POP_ASSUM_LIST (K all_tac) >> rpt disch_tac >> gvs[markerTheory.Abbrev_def] >>
     conj_tac >- metis_tac[lookup_function_MEM] >> Cases_on `body_entry` >> fs[]) >>
  `EL ix R = ((p',d',inst'.inst_id),fn',inst',t)` by simp[Abbr `R`] >>
  `body_entry = NONE ==> (p',d') <> (p,d)` by
    (strip_tac >> strip_tac >> gvs[] >>
     drule_then assume_tac dft_ctx_block_ids_distinct >>
     `EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)) root_tf.fn_blocks` by
       (qpat_assum `EVERY _ C8.ctx_functions`
          (mp_tac o Q.SPEC `root_tf` o REWRITE_RULE[Once EVERY_MEM]) >> simp[]) >>
     qspecl_then [`[]`,`0`,`N`,`C8`,`root_tf`,`root_entry`] mp_tac
       (cj 3 trace_visit_cursor_order) >>
     qpat_assum `Abbrev (R = _)` (fn th =>
       PURE_REWRITE_TAC[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`ix`,`j`] mp_tac) >> simp[] >> rpt strip_tac >>
     `ix < LENGTH R` by decide_tac >>
     `get_instruction bt t.vs_inst_idx = SOME inst'` by
       (irule trace_instruction_at >> qexistsl_tac [`C8`,`N`,`R`,`d`,`fn'`,`ix`,`p`,`root_tf`,`root_entry`] >>
        simp[Abbr `R`]) >>
     `t.vs_inst_idx < LENGTH ps` by decide_tac >>
     `inst' = EL t.vs_inst_idx ps` by
       (qpat_x_assum `get_instruction bt _ = _` mp_tac >>
        simp[get_instruction_def, EL_APPEND1]) >>
     `MEM inst' ps` by simp[EL_MEM] >>
     fs[EVERY_MEM] >> metis_tac[pseudo_lowered_mem_fact]) >>
  `!i u. EL j R = ((p',d',i.inst_id),fn',i,u) ==> window_agrees orc p' d' fn' u` by
    (rpt gen_tac >> strip_tac >>
     `p' = p /\ d' = d /\ fn' = fn /\ u = s` by
       (qpat_assum `EL j R = ((p,d,_),fn,inst,s)` mp_tac >> simp[]) >>
     pop_assum (MAP_EVERY SUBST_ALL_TAC o CONJUNCTS) >>
     Cases_on `body_entry` >- fs[] >>
     rename1 `FLOOKUP blocks (p,d) = SOME (bb,bt,ps,xs,ys,sched,in_state,h0,SOME entry,pos,OK s,F,NONE)` >> PairCases_on `entry` >>
     map_every (fn pat => qpat_assum pat (fn th => PURE_REWRITE_TAC[th]))
       [`p' = p`, `d' = d`, `fn' = fn`] >>
     mp_tac (Q.INST [`be` |-> `entry0`, `hbe` |-> `entry1`] reserved_gas_agree_readings) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     BETA_TAC >> disch_then ACCEPT_TAC) >>
  `EVERY wf_function C8.ctx_functions` by simp[o1_ctx_shape_wf_functions] >>
  `ix <= j` by decide_tac >>
  mp_tac (Q.INST [`C` |-> `C8`, `root` |-> `root_tf`, `start` |-> `root_entry`,
    `p` |-> `p'`, `d` |-> `d'`, `fn` |-> `fn'`,
    `extra` |-> `ZIP (keys,raw)`] window_agrees_before) >>
  impl_tac
  >- (conj_tac >- simp[Abbr `R`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`ix`,`inst'`,`t`] mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
